module

public import Unanimity.Main

/-!
# ReLU networks
-/

@[expose] public section

open scoped Classical RealInnerProductSpace Topology
open Set Filter

namespace UnanimousPreferences

/-! ## Compact spaces of parameters -/

/-- The weights and biases of an affine layer, as points of a cube. -/
abbrev LayerCube (m n : ℕ) (W : ℝ) :=
  (Fin n → Fin m → Icc (-W) W) × (Fin n → Icc (-W) W)

/-- The layer with the given weights and biases. -/
def LayerCube.toLayer {m n : ℕ} {W : ℝ} (A : LayerCube m n W) : AffineLayer m n :=
  ⟨fun i j ↦ (A.1 i j).val, fun i ↦ (A.2 i).val⟩

theorem LayerCube.bounded {m n : ℕ} {W : ℝ} (A : LayerCube m n W) : A.toLayer.Bounded W :=
  ⟨fun i j ↦ abs_le.mpr (A.1 i j).2, fun i ↦ abs_le.mpr (A.2 i).2⟩

theorem exists_toLayer {m n : ℕ} {W : ℝ} {A : AffineLayer m n} (hA : A.Bounded W) :
    ∃ B : LayerCube m n W, B.toLayer = A :=
  ⟨(fun i j ↦ ⟨A.weight i j, abs_le.mp (hA.1 i j)⟩, fun i ↦ ⟨A.bias i, abs_le.mp (hA.2 i)⟩), rfl⟩

theorem continuous_layer {m n : ℕ} {W : ℝ} {X : Type*} [TopologicalSpace X]
    {A : X → LayerCube m n W} {z : X → Fin m → ℝ} (hA : Continuous A) (hz : Continuous z) :
    Continuous fun x ↦ (A x).toLayer.eval (z x) := by
  unfold AffineLayer.eval LayerCube.toLayer
  fun_prop

theorem continuous_foldl {P S X : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [TopologicalSpace X] (step : S → P → S) (hstep : Continuous fun q : S × P ↦ step q.1 q.2) :
    ∀ (L : ℕ) (A : X → Fin L → P) (z : X → S), Continuous A → Continuous z →
      Continuous fun x ↦ (List.ofFn (A x)).foldl step (z x)
  | 0, A, z, _, hz => by simpa using hz
  | L + 1, A, z, hA, hz => by
    simp only [List.ofFn_succ, List.foldl_cons]
    exact continuous_foldl step hstep L (fun x i ↦ A x i.succ) (fun x ↦ step (z x) (A x 0))
      (by fun_prop) (hstep.comp (hz.prodMk (by fun_prop : Continuous fun x ↦ A x 0)))

variable {d : ℕ} {L w : ℕ+}

/-- The parameters of a ReLU network, as points of a cube. -/
abbrev ReLUCube (d : ℕ) (L w : ℕ+) (W : ℝ) :=
  LayerCube d w W × (Fin ((L : ℕ) - 1) → LayerCube w w W) × LayerCube w 1 W

/-- The network with the given parameters. -/
def ReLUCube.toNet {W : ℝ} (A : ReLUCube d L w W) : ReLUNet d L w :=
  ⟨A.1.toLayer, fun i ↦ (A.2.1 i).toLayer, A.2.2.toLayer⟩

theorem range_toNet (W : ℝ) :
    Set.range (fun A : ReLUCube d L w W ↦ A.toNet.reward) = boundedReLU d L w W := by
  ext f
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨A.toNet, ⟨A.1.bounded, fun i ↦ (A.2.1 i).bounded, A.2.2.bounded⟩, rfl⟩
  · rintro ⟨⟨N₁, N₂, N₃⟩, ⟨h1, h2, h3⟩, rfl⟩
    obtain ⟨A₁, rfl⟩ := exists_toLayer h1
    choose A₂ hA₂ using fun i ↦ exists_toLayer (h2 i)
    obtain ⟨A₃, rfl⟩ := exists_toLayer h3
    obtain rfl : (fun i ↦ (A₂ i).toLayer) = N₂ := funext hA₂
    exact ⟨(A₁, A₂, A₃), rfl⟩

theorem continuous_reward (W : ℝ) :
    Continuous fun q : ReLUCube d L w W × Point d ↦ q.1.toNet.reward q.2 := by
  have hrelu : ∀ {m n : ℕ} {X : Type _} [TopologicalSpace X]
      {A : X → LayerCube m n W} {z : X → Fin m → ℝ}, Continuous A → Continuous z →
      Continuous fun x ↦ (A x).toLayer.relu (z x) := by
    intro m n X _ A z hA hz
    have h1 := continuous_layer hA hz
    unfold AffineLayer.relu
    exact continuous_pi fun i ↦ continuous_const.max ((continuous_apply i).comp h1)
  have h1 : Continuous fun q : ReLUCube d L w W × Point d ↦
      q.1.1.toLayer.relu (fun i ↦ q.2 i) := hrelu (by fun_prop) (by fun_prop)
  have h2 := continuous_foldl (fun (u : Fin w → ℝ) (A : LayerCube w w W) ↦ A.toLayer.relu u)
    (hrelu continuous_snd continuous_fst) ((L : ℕ) - 1)
    (fun q : ReLUCube d L w W × Point d ↦ q.1.2.1) _ (by fun_prop) h1
  have h3 := continuous_layer (A := fun q : ReLUCube d L w W × Point d ↦ q.1.2.2) (by fun_prop) h2
  have h4 := (continuous_apply (0 : Fin 1)).comp h3
  refine h4.congr fun q ↦ ?_
  simp only [Function.comp_apply, ReLUNet.reward, ReLUCube.toNet]
  congr 1
  have h5 : (List.ofFn fun i ↦ (q.1.2.1 i).toLayer) =
      (List.ofFn q.1.2.1).map LayerCube.toLayer := by rw [List.map_ofFn]; rfl
  rw [h5, List.foldl_map]

/-! ## A network that passes on one coordinate -/

/-- All units pass on `W` times the first unit of the layer before. -/
def passLayer (m n : ℕ) (W : ℝ) : AffineLayer m n :=
  ⟨fun _ j ↦ if (j : ℕ) = 0 then W else 0, fun _ ↦ 0⟩

theorem passLayer_eval {m n : ℕ} (hm : 0 < m) (W : ℝ) (z : Fin m → ℝ) (i : Fin n) :
    (passLayer m n W).eval z i = W * z ⟨0, hm⟩ := by
  unfold AffineLayer.eval passLayer
  rw [Finset.sum_eq_single ⟨0, hm⟩]
  · simp
  · intro j _ hj
    have : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [this]
  · simp

/-- The network `x ↦ W ^ (L + 1) * max 0 x₁`. -/
def passNet (d : ℕ) (L w : ℕ+) (W : ℝ) : ReLUNet d L w :=
  ⟨passLayer d w W, fun _ ↦ passLayer w w W, passLayer w 1 W⟩

theorem passNet_bounded {W₀ W : ℝ} (h0 : 0 ≤ W₀) (h : W₀ ≤ W) :
    (passNet d L w W₀).Bounded W := by
  have h1 : ∀ m n : ℕ, (passLayer m n W₀).Bounded W := fun m n ↦
    ⟨fun i j ↦ by
      simp only [passLayer]; split_ifs
      · rwa [abs_of_nonneg h0]
      · rw [abs_zero]; linarith,
     fun i ↦ by simp only [passLayer, abs_zero]; linarith⟩
  exact ⟨h1 _ _, fun _ ↦ h1 _ _, h1 _ _⟩

theorem passNet_reward (hd : 0 < d) {W : ℝ} (hW : 0 ≤ W) (x : Point d) :
    (passNet d L w W).reward x = W ^ ((L : ℕ) + 1) * max 0 (x ⟨0, hd⟩) := by
  have h1 : ∀ (k : ℕ) (c : ℝ), 0 ≤ c → (List.ofFn fun _ : Fin k ↦ passLayer w w W).foldl
      (fun u A ↦ A.relu u) (fun _ ↦ c) = fun _ ↦ W ^ k * c := by
    intro k
    induction k with
    | zero => intro c _; simp
    | succ k ih =>
      intro c hc
      have h2 : (passLayer w w W).relu (fun _ ↦ c) = fun _ ↦ W * c := by
        funext i
        rw [AffineLayer.relu, passLayer_eval w.pos, max_eq_right (mul_nonneg hW hc)]
      rw [List.ofFn_succ, List.foldl_cons, h2, ih _ (mul_nonneg hW hc)]
      funext i; ring
  have h2 : (passLayer d w W).relu (fun i ↦ x i) = fun _ ↦ W * max 0 (x ⟨0, hd⟩) := by
    funext i
    rw [AffineLayer.relu, passLayer_eval hd, mul_max_of_nonneg _ _ hW, mul_zero]
  simp only [ReLUNet.reward, passNet]
  rw [h2, h1 _ _ (mul_nonneg hW (le_max_left _ _)), passLayer_eval w.pos]
  have h3 : (L : ℕ) + 1 = ((L : ℕ) - 1) + 1 + 1 := by have := L.pos; omega
  rw [h3]; ring

/-- ReLU networks of fixed depth and width: for every weight bound `W > 0` there is an example with
four candidates and one voter. -/
theorem bounded_relu_four_candidates
    {d : ℕ} (hd : 2 ≤ d) (L w : ℕ+)
    {W : ℝ} (hW : 0 < W)
    {ℓ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ℓ)
    (hslope : 0 < deriv ℓ 0) :
    FourCandidateExample ℓ (boundedReLU d L w W) := by
  have h0 : 0 < d := by omega
  obtain ⟨A, hA⟩ : (passNet d L w W).reward ∈
      Set.range (fun A : ReLUCube d L w W ↦ A.toNet.reward) := by
    rw [range_toNet]; exact ⟨_, passNet_bounded hW.le le_rfl, rfl⟩
  rw [← range_toNet]
  refine fourCandidateExample (by simpa using hd) _ (continuous_reward W) A
    ⟨0, EuclideanSpace.single ⟨0, h0⟩ 1, ?_⟩ hconv hslope
  change (fun A : ReLUCube d L w W ↦ A.toNet.reward) A _ ≠
    (fun A : ReLUCube d L w W ↦ A.toNet.reward) A _
  rw [hA, passNet_reward h0 hW.le, passNet_reward h0 hW.le]
  simpa using (pow_pos hW ((L : ℕ) + 1)).ne

/-! ## Networks on a line -/

/-- Suppose that for every `f` there are at most `N` breakpoints on the segment such that between them
the sets `{f - g > c}` are convex. Then the comparisons with `g` have finite dimension. -/
theorem finiteThresholdDimension_of_breaks {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b : E} (hab : a ≠ b) {F : Set (E → ℝ)} {g : E → ℝ} (N : ℕ)
    (h : ∀ f ∈ F, ∃ T : Finset ℝ, T.card ≤ N ∧ ∀ c s x t, 0 ≤ s → s < x → x < t → t ≤ 1 →
      (∀ τ ∈ T, ¬ (s < τ ∧ τ < t)) →
      c < f (a + s • (b - a)) - g (a + s • (b - a)) →
      c < f (a + t • (b - a)) - g (a + t • (b - a)) →
      c < f (a + x • (b - a)) - g (a + x • (b - a))) :
    FiniteThresholdDimension (segment ℝ a b) F g := by
  refine ⟨2 * N + 3, fun A hA hAs ↦ ?_⟩
  have hu : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hinj : Function.Injective fun s : ℝ ↦ a + s • (b - a) := fun s t hst ↦
    smul_left_injective ℝ hu (add_left_cancel hst)
  -- the parameters of the points, in increasing order
  set q : ℝ → E := fun s ↦ a + s • (b - a)
  set A' : Finset ℝ := A.preimage q hinj.injOn with hA'
  have himg : A'.image q = A := by
    rw [hA', Finset.image_preimage]
    refine Finset.filter_true_of_mem fun y hy ↦ ?_
    have := hAs hy
    rw [segment_eq_image'] at this
    obtain ⟨t, -, ht⟩ := this
    exact ⟨t, ht⟩
  have hcard : A'.card = 2 * N + 3 := by
    rw [← hA, ← himg, Finset.card_image_of_injective _ hinj]
  have h01 : ∀ s ∈ A', 0 ≤ s ∧ s ≤ 1 := by
    intro s hs
    have h1 : q s ∈ A := Finset.mem_preimage.mp hs
    have h2 := hAs h1
    rw [segment_eq_image'] at h2
    obtain ⟨t, ht, hts⟩ := h2
    rw [← hinj hts]; exact ht
  set τ := A'.orderEmbOfFin hcard
  have hτ : ∀ i, τ i ∈ A' := fun i ↦ A'.orderEmbOfFin_mem hcard i
  refine ⟨(Finset.univ.filter fun i : Fin (2 * N + 3) ↦ (i : ℕ) % 2 = 0).image fun i ↦ q (τ i),
    ?_, fun f hf c heq ↦ ?_⟩
  · intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_preimage.mp (hτ i)
  obtain ⟨T, hT, hconv⟩ := h f hf
  have hiff : ∀ i, c < f (q (τ i)) - g (q (τ i)) ↔ (i : ℕ) % 2 = 0 := by
    intro i
    have h1 : q (τ i) ∈ A := Finset.mem_preimage.mp (hτ i)
    have h2 : c < f (q (τ i)) - g (q (τ i)) ↔ q (τ i) ∈ A.filter (fun x ↦ f x - g x > c) := by
      simp [h1]
    rw [h2, heq]
    simp only [Finset.mem_image, Finset.mem_filter_univ]
    constructor
    · rintro ⟨j, hj, hij⟩
      rwa [← τ.injective (hinj hij)]
    · exact fun hi ↦ ⟨i, hi, rfl⟩
  -- one of the `N + 1` intervals between points with even index contains no breakpoint
  have hfree : ∃ k : Fin (N + 1), ∀ σ ∈ T, ¬ (τ ⟨2 * k, by omega⟩ < σ ∧ σ < τ ⟨2 * k + 2, by omega⟩) := by
    by_contra hno
    push Not at hno
    choose σ hσT hσ1 hσ2 using hno
    have hinjσ : Function.Injective σ := by
      have hmono : StrictMono σ := by
        intro k l hkl
        have h1 : τ ⟨2 * k + 2, by omega⟩ ≤ τ ⟨2 * l, by omega⟩ :=
          τ.monotone (by rw [Fin.mk_le_mk]; have : (k : ℕ) < l := hkl; omega)
        exact (hσ2 k).trans_le (h1.trans (hσ1 l).le)
      exact hmono.injective
    have h2 : (Finset.univ.image σ).card ≤ T.card := Finset.card_le_card fun y hy ↦ by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
      exact hσT k
    rw [Finset.card_image_of_injective _ hinjσ, Finset.card_univ, Fintype.card_fin] at h2
    omega
  obtain ⟨k, hk⟩ := hfree
  have h1 := hconv c (τ ⟨2 * k, by omega⟩) (τ ⟨2 * k + 1, by omega⟩) (τ ⟨2 * k + 2, by omega⟩)
    (h01 _ (hτ _)).1 (τ.strictMono (by rw [Fin.mk_lt_mk]; omega))
    (τ.strictMono (by rw [Fin.mk_lt_mk]; omega)) (h01 _ (hτ _)).2 hk
    ((hiff _).mpr (by simp)) ((hiff _).mpr (by simp))
  have h2 := (hiff _).mp h1
  simp at h2

/-- Between at most `N` breakpoints, the vector `φ` is one of at most `K` affine functions. -/
def IsPiecewiseAffine (N K : ℕ) {m : ℕ} (φ : ℝ → Fin m → ℝ) : Prop :=
  ∃ T : Finset ℝ, T.card ≤ N ∧ ∃ P : Finset ((Fin m → ℝ) × (Fin m → ℝ)), P.card ≤ K ∧
    ∀ s t, s < t → (∀ τ ∈ T, ¬ (s < τ ∧ τ < t)) →
      ∃ p ∈ P, ∀ x ∈ Icc s t, ∀ i, φ x i = p.1 i * x + p.2 i

theorem IsPiecewiseAffine.eval {N K m n : ℕ} {φ : ℝ → Fin m → ℝ} (h : IsPiecewiseAffine N K φ)
    (A : AffineLayer m n) : IsPiecewiseAffine N K fun x ↦ A.eval (φ x) := by
  obtain ⟨T, hT, P, hP, h⟩ := h
  refine ⟨T, hT, P.image fun p ↦ (fun i ↦ ∑ j, A.weight i j * p.1 j,
    fun i ↦ ∑ j, A.weight i j * p.2 j + A.bias i), Finset.card_image_le.trans hP,
    fun s t hst hfree ↦ ?_⟩
  obtain ⟨p, hp, hφ⟩ := h s t hst hfree
  refine ⟨_, Finset.mem_image_of_mem _ hp, fun x hx i ↦ ?_⟩
  simp only [AffineLayer.eval, hφ x hx, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  rw [add_assoc]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem IsPiecewiseAffine.relu {N K m : ℕ} {φ : ℝ → Fin m → ℝ} (h : IsPiecewiseAffine N K φ) :
    IsPiecewiseAffine (N + K * m) (K * 2 ^ m) fun x i ↦ max 0 (φ x i) := by
  obtain ⟨T, hT, P, hP, h⟩ := h
  refine ⟨T ∪ (P ×ˢ Finset.univ).image fun q ↦ -q.1.2 q.2 / q.1.1 q.2, ?_,
    (P ×ˢ (Finset.univ : Finset (Finset (Fin m)))).image fun q ↦
      (fun i ↦ if i ∈ q.2 then q.1.1 i else 0, fun i ↦ if i ∈ q.2 then q.1.2 i else 0), ?_,
    fun s t hst hfree ↦ ?_⟩
  · refine (Finset.card_union_le _ _).trans (add_le_add hT (Finset.card_image_le.trans ?_))
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    gcongr
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    gcongr
  obtain ⟨p, hp, hφ⟩ := h s t hst fun τ hτ ↦ hfree τ (Finset.mem_union_left _ hτ)
  set mid := (s + t) / 2 with hmid
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product hp (Finset.mem_univ
    (Finset.univ.filter fun i ↦ 0 < p.1 i * mid + p.2 i))), fun x hx i ↦ ?_⟩
  have hz := hfree (-p.2 i / p.1 i) (Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(p, i), Finset.mem_product.mpr ⟨hp, Finset.mem_univ i⟩, rfl⟩))
  simp only [hφ x hx i, Finset.mem_filter_univ]
  -- an affine function without a zero inside the interval has a constant sign
  have hsign : ∀ y ∈ Icc s t, ∀ α β : ℝ, ¬ (s < -β / α ∧ -β / α < t) → 0 < α * mid + β →
      0 ≤ α * y + β := by
    intro y hy α β hno hpos
    by_contra hneg
    push Not at hneg
    apply hno
    rcases lt_trichotomy α 0 with hα | hα | hα
    · constructor
      · rw [lt_div_iff_of_neg hα]; nlinarith [hy.1, hy.2]
      · rw [div_lt_iff_of_neg hα]; nlinarith [hy.1, hy.2]
    · rw [hα] at hneg hpos; linarith
    · constructor
      · rw [lt_div_iff₀ hα]; nlinarith [hy.1, hy.2]
      · rw [div_lt_iff₀ hα]; nlinarith [hy.1, hy.2]
  split_ifs with hpos
  · exact max_eq_right (hsign x hx _ _ hz hpos)
  · rw [zero_mul, zero_add]
    push Not at hpos
    refine max_eq_left ?_
    rcases hpos.lt_or_eq with h1 | h1
    · have := hsign x hx (-p.1 i) (-p.2 i) (by rwa [neg_div_neg_eq]) (by linarith)
      linarith
    · -- zero in the middle: the function vanishes identically
      by_cases hα : p.1 i = 0
      · rw [hα] at h1 ⊢; linarith
      · exact absurd ⟨by rw [show -p.2 i / p.1 i = mid by field_simp; linarith]; linarith,
          by rw [show -p.2 i / p.1 i = mid by field_simp; linarith]; linarith⟩ hz

/-- A bound for the numbers of breakpoints and affine functions, for all networks at once. -/
theorem exists_piecewise_bound (d : ℕ) (L w : ℕ+) : ∃ N K : ℕ, ∀ (M : ReLUNet d L w)
    (a u : Point d), IsPiecewiseAffine N K fun s (_ : Fin 1) ↦ M.reward (a + s • u) := by
  have hfold : ∀ (k N K : ℕ), ∃ N' K' : ℕ, ∀ (A : Fin k → AffineLayer w w) (φ : ℝ → Fin w → ℝ),
      IsPiecewiseAffine N K φ →
      IsPiecewiseAffine N' K' fun x ↦ (List.ofFn A).foldl (fun u A ↦ A.relu u) (φ x) := by
    intro k
    induction k with
    | zero => exact fun N K ↦ ⟨N, K, fun A φ h ↦ by simpa using h⟩
    | succ k ih =>
      intro N K
      obtain ⟨N', K', h'⟩ := ih (N + K * w) (K * 2 ^ (w : ℕ))
      refine ⟨N', K', fun A φ h ↦ ?_⟩
      simp only [List.ofFn_succ, List.foldl_cons]
      exact h' _ _ (h.eval (A 0)).relu
  obtain ⟨N, K, h⟩ := hfold ((L : ℕ) - 1) (0 + 1 * w) (1 * 2 ^ (w : ℕ))
  refine ⟨N, K, fun M a u ↦ ?_⟩
  have h0 : IsPiecewiseAffine 0 1 fun s (i : Fin d) ↦ (a + s • u) i :=
    ⟨∅, by simp, {(fun i ↦ u i, fun i ↦ a i)}, by simp, fun s t _ _ ↦
      ⟨_, Finset.mem_singleton_self _, fun x _ i ↦ by simp; ring⟩⟩
  have h1 := (h M.hidden _ (h0.eval M.first).relu).eval M.output
  obtain ⟨T, hT, P, hP, h2⟩ := h1
  refine ⟨T, hT, P, hP, fun s t hst hfree ↦ ?_⟩
  obtain ⟨p, hp, hφ⟩ := h2 s t hst hfree
  refine ⟨p, hp, fun x hx i ↦ ?_⟩
  rw [Subsingleton.elim i 0]
  exact hφ x hx 0

/-- ReLU networks of fixed depth and width, without a bound on the weights: one example with three
voters works for all weight bounds `W ≥ W₀` at the same time, and also for unbounded weights. -/
theorem relu_three_voters_all_bounds
    {d : ℕ} (hd : 2 ≤ d) (L w : ℕ+)
    {W₀ : ℝ} (hW₀ : 0 < W₀)
    {ℓ : ℝ → ℝ} (hℓ : LossAssumptions ℓ) :
    ∃ (C : Finset (Point d)) (V : Fin 3 → Point d),
      2 ≤ C.card ∧ StrictPreferences C V ∧ MajorityIsLinear C V ∧
      (∀ W : ℝ, W₀ ≤ W → ForcesReversal ℓ C V (boundedReLU d L w W) 1) ∧
      ForcesReversal ℓ C V
        (Set.range (fun N : ReLUNet d L w ↦ N.reward)) 1 := by
  have h0 : 0 < d := by omega
  obtain ⟨S, hS, H⟩ := reversal_of_isReference hℓ
  set ω := W₀ ^ ((L : ℕ) + 1) with hω
  have hω0 : 0 < ω := by positivity
  set r := (S + 1) / ω with hr
  have hr0 : 0 < r := by positivity
  have hrω : ω * r = S + 1 := by rw [hr]; field_simp
  set g : Point d → ℝ := (passNet d L w W₀).reward with hgdef
  have hg : ∀ x, g x = ω * max 0 (x ⟨0, h0⟩) := passNet_reward h0 hW₀.le
  set b : Point d := EuclideanSpace.single ⟨0, h0⟩ r with hb
  have hb0 : b ⟨0, h0⟩ = r := by simp [hb]
  have hgline : ∀ s : ℝ, 0 ≤ s → g (0 + s • (b - 0)) = ω * r * s := fun s hs ↦ by
    rw [hg]
    simp only [sub_zero, zero_add, PiLp.smul_apply, hb0, smul_eq_mul]
    rw [max_eq_right (by positivity)]; ring
  obtain ⟨N, K, hNK⟩ := exists_piecewise_bound d L w
  have href : IsReference univ (Set.range fun N : ReLUNet d L w ↦ N.reward) g 0 b := by
    refine ⟨⟨_, rfl⟩, ?_, ?_, subset_univ _, Or.inl ?_, ?_⟩
    · have h1 : Continuous g := by
        have h2 : g = fun x : Point d ↦ ω * max 0 (x ⟨0, h0⟩) := funext hg
        rw [h2]; fun_prop
      exact h1.continuousOn
    · intro h
      have : r = 0 := by rw [← hb0, ← h]; simp
      linarith
    · intro s hs t ht hst
      have e : ∀ t : ℝ, (1 - t) • (0 : Point d) + t • b = 0 + t • (b - 0) := fun t ↦ by simp
      simp only [e]
      rw [hgline s hs.1, hgline t ht.1]
      exact mul_lt_mul_of_pos_left hst (by positivity)
    · refine finiteThresholdDimension_of_breaks (fun h ↦ ?_) N ?_
      · have : r = 0 := by rw [← hb0, ← h]; simp
        linarith
      rintro _ ⟨M, rfl⟩
      obtain ⟨T, hT, P, -, hP⟩ := hNK M 0 (b - 0)
      refine ⟨T, hT, fun c s x t hs hsx hxt ht hfree h1 h2 ↦ ?_⟩
      obtain ⟨p, -, hp⟩ := hP s t (hsx.trans hxt) hfree
      have e1 := hp s ⟨le_rfl, (hsx.trans hxt).le⟩ 0
      have e2 := hp t ⟨(hsx.trans hxt).le, le_rfl⟩ 0
      have e3 := hp x ⟨hsx.le, hxt.le⟩ 0
      rw [hgline _ (by linarith)] at h1 h2 ⊢
      simp only at e1 e2 e3 h1 h2 ⊢
      rw [e1] at h1
      rw [e2] at h2
      rw [e3]
      have h3 := mul_lt_mul_of_pos_right h1 (sub_pos.mpr hxt)
      have h4 := mul_lt_mul_of_pos_right h2 (sub_pos.mpr hsx)
      have h5 : c * (t - s) < (p.1 0 * x + p.2 0 - ω * r * x) * (t - s) := by nlinarith
      exact lt_of_mul_lt_mul_right h5 (by linarith)
  obtain ⟨C, k, V, -, h2, h3, h4, h5, h6⟩ := H (Point d) (by simpa using hd) univ isOpen_univ _ g 0 b
    href
  have hgb : S < |g b - g 0| := by
    rw [hg, hg, hb0, max_eq_right hr0.le]
    simp only [PiLp.zero_apply, max_self, mul_zero, sub_zero, hrω]
    rw [abs_of_pos (by linarith)]; linarith
  obtain rfl := h3 hgb
  refine ⟨C, V, h2, h4, h5, fun W hW ↦ ?_, ?_⟩
  · rintro f ⟨M, -, rfl⟩ hf
    exact h6 _ ⟨M, rfl⟩ (hf g ⟨_, passNet_bounded hW₀.le hW, rfl⟩)
  · rintro f ⟨M, rfl⟩ hf
    exact h6 _ ⟨M, rfl⟩ (hf g ⟨_, rfl⟩)

end UnanimousPreferences
