module

public import Unanimity.Defs
public import TauCeti.Analysis.Fourier.Kronecker

/-!
# A bounded analytic activation without the impossibility
-/

@[expose] public section

open scoped Classical RealInnerProductSpace Topology
open Set Filter

namespace UnanimousPreferences

/-- For some `u`, the numbers `exp ⟪u, x⟫` with `x ∈ D` satisfy no integer relation. -/
theorem exists_nonresonant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (D : Finset E) :
    ∃ u : E, ∀ k : D → ℤ, ∑ x, (k x : ℝ) * Real.exp ⟪u, (x : E)⟫ = 0 → k = 0 := by
  set G : (D → ℤ) → E → ℝ := fun k u ↦ ∑ x, (k x : ℝ) * Real.exp ⟪u, (x : E)⟫ with hG
  have han : ∀ k, AnalyticOnNhd ℝ (G k) univ := fun k u _ ↦ by
    refine Finset.analyticAt_fun_sum _ fun x _ ↦ analyticAt_const.mul (AnalyticAt.rexp ?_)
    have : (fun u : E ↦ ⟪u, (x : E)⟫) = fun u ↦ innerSL ℝ (x : E) u := by
      funext u; rw [innerSL_apply_apply, real_inner_comm]
    rw [this]
    exact (innerSL ℝ (x : E)).analyticAt u
  -- exponentials with different exponents are linearly independent
  have hne : ∀ k, k ≠ 0 → ∃ u, G k u ≠ 0 := by
    intro k hk
    by_contra! h0
    set χ : D → (Multiplicative E →* ℝ) := fun x ↦
      { toFun := fun u ↦ Real.exp ⟪u.toAdd, (x : E)⟫
        map_one' := by simp
        map_mul' := fun u v ↦ by simp [inner_add_left, Real.exp_add] } with hχ
    have hinj : Function.Injective χ := by
      intro x y hxy
      apply Subtype.ext
      have h1 := DFunLike.congr_fun hxy (Multiplicative.ofAdd ((x : E) - y))
      have h2 : ⟪(x : E) - y, (x : E)⟫ = ⟪(x : E) - y, (y : E)⟫ := Real.exp_injective h1
      rw [← sub_eq_zero, ← inner_sub_right] at h2
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h2)
    have hli := (linearIndependent_monoidHom (Multiplicative E) ℝ).comp χ hinj
    have h3 := Fintype.linearIndependent_iff.mp hli (fun x ↦ (k x : ℝ)) (by
      funext u
      simpa [hG, hχ] using h0 u.toAdd)
    exact hk (funext fun x ↦ by exact_mod_cast h3 x)
  have hdense : Dense (⋂ k : {k : D → ℤ // k ≠ 0}, {u | G k u ≠ 0}) := by
    refine dense_iInter_of_isOpen (fun k ↦ ?_) fun k ↦ ?_
    · exact isOpen_ne_fun (continuousOn_univ.mp (han k).continuousOn) continuous_const
    · refine dense_iff_inter_open.mpr fun U hU ⟨z, hz⟩ ↦ ?_
      by_contra hno
      have h0 : ∀ u ∈ U, G k u = 0 := fun u hu ↦ by
        by_contra h
        exact hno ⟨u, hu, h⟩
      obtain ⟨u, hu⟩ := hne k k.2
      exact hu ((han k).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (mem_univ z) (Filter.eventually_of_mem (hU.mem_nhds hz) h0) (mem_univ u))
  obtain ⟨u, hu⟩ := hdense.nonempty
  refine ⟨u, fun k hk ↦ ?_⟩
  by_contra h
  exact mem_iInter.mp hu ⟨k, h⟩ hk

/-- A nonresonant line on a torus is dense already for positive times. -/
theorem exists_pos_time {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 < p) {ν : ι → ℝ}
    (hν : ∀ k : ι → ℤ, ∑ i, (k i : ℝ) * ν i = 0 → k = 0) {U : Set (ι → AddCircle p)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ t > 0, (fun i ↦ ((ν i * t : ℝ) : AddCircle p)) ∈ U := by
  have : Fact (0 < p) := ⟨hp⟩
  have hcover : (univ : Set (ι → AddCircle p)) ⊆
      ⋃ t : ℝ, {z | (fun i ↦ z i + ((ν i * t : ℝ) : AddCircle p)) ∈ U} := by
    intro z _
    choose θ hθ using fun i ↦ QuotientAddGroup.mk_surjective (z i)
    obtain ⟨t, ht⟩ := ((TauCeti.AddCircle.denseRange_coe_add_mul_iff hp.ne' θ ν).mpr
      hν).exists_mem_open hU hne
    refine mem_iUnion.mpr ⟨t, ?_⟩
    have h1 : (fun i ↦ z i + ((ν i * t : ℝ) : AddCircle p)) =
        fun i ↦ ((θ i + ν i * t : ℝ) : AddCircle p) := funext fun i ↦ by
      rw [← hθ i, AddCircle.coe_add]
    change _ ∈ U
    rwa [h1]
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover _
    (fun t ↦ hU.preimage (by fun_prop)) hcover
  obtain ⟨B, hB⟩ := T.bddBelow
  set t₀ := |B| + 1
  obtain ⟨t, ht, h⟩ := mem_iUnion₂.mp (hT (mem_univ fun i ↦ ((ν i * t₀ : ℝ) : AddCircle p)))
  refine ⟨t₀ + t, ?_, ?_⟩
  · have := hB ht
    have := neg_abs_le B
    simp only [t₀]; linarith
  · have h' : (fun i ↦ ((ν i * t₀ : ℝ) : AddCircle p) + ((ν i * t : ℝ) : AddCircle p)) ∈ U := h
    have h1 : (fun i ↦ ((ν i * (t₀ + t) : ℝ) : AddCircle p)) =
        fun i ↦ ((ν i * t₀ : ℝ) : AddCircle p) + ((ν i * t : ℝ) : AddCircle p) := funext fun i ↦ by
      rw [← AddCircle.coe_add, mul_add]
    rwa [h1]

/-- On finitely many points the networks approximate all values in `[-ρ, ρ]`. -/
theorem exists_sineExp {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (D : Finset (Point d)) {q : Point d → ℝ}
    (hq : ∀ x, q x ∈ Icc (-ρ) ρ) {O : Point d → Set ℝ} (hO : ∀ x ∈ D, IsOpen (O x) ∧ q x ∈ O x) :
    ∃ (u : Point d) (t : ℝ), ∀ x ∈ D, sineExpReward ρ u t x ∈ O x := by
  obtain ⟨u, hu⟩ := exists_nonresonant D
  set U : Set (D → AddCircle (2 * Real.pi)) :=
    ⋂ x : D, {z | ρ * Real.Angle.sin (z x) ∈ O x} with hUdef
  have hU : IsOpen U := isOpen_iInter_of_finite fun x ↦ (hO x x.2).1.preimage
    (continuous_const.mul (Real.Angle.continuous_sin.comp (continuous_apply x)))
  have hne : U.Nonempty := by
    refine ⟨fun x ↦ ((Real.arcsin (q x / ρ) : ℝ) : Real.Angle), mem_iInter.mpr fun x ↦ ?_⟩
    have h1 := hq x
    change ρ * Real.Angle.sin ((Real.arcsin (q x / ρ) : ℝ) : Real.Angle) ∈ O x
    rw [Real.Angle.sin_coe, Real.sin_arcsin (by rw [le_div_iff₀ hρ]; linarith [h1.1])
      (by rw [div_le_one hρ]; exact h1.2), mul_div_cancel₀ _ hρ.ne']
    exact (hO x x.2).2
  obtain ⟨t, ht, h⟩ := exists_pos_time Real.two_pi_pos hu hU hne
  refine ⟨u, Real.log t, fun x hx ↦ ?_⟩
  have h1 : ρ * Real.Angle.sin ((Real.exp ⟪u, x⟫ * t : ℝ) : Real.Angle) ∈ O x :=
    mem_iInter.mp h ⟨x, hx⟩
  rw [Real.Angle.sin_coe] at h1
  rwa [sineExpReward, Real.exp_add, Real.exp_log ht]

section Swap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : ℕ}

/-- If all voters prefer `b` to `a` and `a` has the larger score, then exchanging the two scores
makes the loss smaller. -/
theorem loss_swap_lt [DecidableEq E] {ℓ : ℝ → ℝ} {ρ : ℝ} (hmono : StrictMonoOn ℓ (Icc (-(2 * ρ)) (2 * ρ)))
    {C : Finset E} {V : Fin M → E} (hM : 0 < M) {q : E → ℝ} (hq : ∀ x, q x ∈ Icc (-ρ) ρ)
    {a b : E} (ha : a ∈ C) (hb : b ∈ C) (hab : AllPrefer V a b) (hlt : q b < q a) :
    loss ℓ C V (fun x ↦ q (Equiv.swap a b x)) < loss ℓ C V q := by
  set σ := Equiv.swap a b with hσ
  have hdiff : ∀ x y, q x - q y ∈ Icc (-(2 * ρ)) (2 * ρ) := fun x y ↦ by
    have h1 := hq x; have h2 := hq y
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hσC : ∀ x, x ∈ C ↔ σ x ∈ C := fun x ↦ by
    by_cases h1 : x = a
    · subst h1; simp [hσ, ha, hb]
    by_cases h2 : x = b
    · subst h2; simp [hσ, ha, hb]
    · rw [hσ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
  have hv : ⟪V i, a⟫ < ⟪V i, b⟫ := hab i
  set P : E → E → Prop := Prefers (V i) with hP
  have hform : ∀ f : E → ℝ, ∑ p ∈ (C.product C).filter (fun p ↦ P p.1 p.2), ℓ (f p.1 - f p.2) =
      ∑ p ∈ C ×ˢ C, if P p.1 p.2 then ℓ (f p.1 - f p.2) else 0 := fun f ↦ Finset.sum_filter _ _
  have hswap : ∀ T : E × E → ℝ, ∑ p ∈ C ×ˢ C, T p = ∑ p ∈ C ×ˢ C, T (σ p.1, σ p.2) := fun T ↦
    (Finset.sum_equiv (σ.prodCongr σ) (fun p ↦ by simp [← hσC]) fun p _ ↦ rfl).symm
  refine (hform fun x ↦ q (σ x)).trans_lt (lt_of_lt_of_eq ?_ (hform q).symm)
  suffices h : ∑ p ∈ C ×ˢ C, ((if P p.1 p.2 then ℓ (q (σ p.1) - q (σ p.2)) else 0) +
      (if P (σ p.1) (σ p.2) then ℓ (q p.1 - q p.2) else 0)) <
      ∑ p ∈ C ×ˢ C, ((if P p.1 p.2 then ℓ (q p.1 - q p.2) else 0) +
      (if P (σ p.1) (σ p.2) then ℓ (q (σ p.1) - q (σ p.2)) else 0)) by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
    have h1 := hswap fun p ↦ if P p.1 p.2 then ℓ (q (σ p.1) - q (σ p.2)) else 0
    have h2 := hswap fun p ↦ if P p.1 p.2 then ℓ (q p.1 - q p.2) else 0
    have hinv : ∀ x, σ (σ x) = x := fun x ↦ by simp [hσ]
    simp only [hinv] at h1 h2
    linarith
  have key : ∀ x y, (if P x y then ℓ (q (σ x) - q (σ y)) else 0) +
      (if P (σ x) (σ y) then ℓ (q x - q y) else 0) ≤
      (if P x y then ℓ (q x - q y) else 0) +
      (if P (σ x) (σ y) then ℓ (q (σ x) - q (σ y)) else 0) := by
    intro x y
    -- either `(x, y)` gains the preference and the loss decreases, or the other way round
    have h1 : (P x y → P (σ x) (σ y)) ∧ ℓ (q x - q y) ≤ ℓ (q (σ x) - q (σ y)) ∨
        (P (σ x) (σ y) → P x y) ∧ ℓ (q (σ x) - q (σ y)) ≤ ℓ (q x - q y) := by
      have hm : ∀ x y x' y', q x - q y ≤ q x' - q y' → ℓ (q x - q y) ≤ ℓ (q x' - q y') :=
        fun x y x' y' h ↦ hmono.monotoneOn (hdiff _ _) (hdiff _ _) h
      by_cases hxy : x = y
      · subst hxy; left; exact ⟨fun h ↦ absurd h (lt_irrefl _), by simp⟩
      simp only [hP, Prefers]
      by_cases hxa : x = a
      · subst hxa
        by_cases hyb : y = b
        · subst hyb
          right
          rw [hσ, Equiv.swap_apply_left, Equiv.swap_apply_right]
          exact ⟨fun _ ↦ hv, hm _ _ _ _ (by linarith)⟩
        · right
          rw [hσ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hxy) hyb]
          exact ⟨fun h ↦ hv.trans h, hm _ _ _ _ (by linarith)⟩
      by_cases hxb : x = b
      · subst hxb
        by_cases hya : y = a
        · subst hya
          left
          rw [hσ, Equiv.swap_apply_left, Equiv.swap_apply_right]
          exact ⟨fun _ ↦ hv, hm _ _ _ _ (by linarith)⟩
        · left
          rw [hσ, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hya (Ne.symm hxy)]
          exact ⟨fun h ↦ hv.trans h, hm _ _ _ _ (by linarith)⟩
      rw [hσ, Equiv.swap_apply_of_ne_of_ne hxa hxb]
      by_cases hya : y = a
      · subst hya
        left
        rw [Equiv.swap_apply_left]
        exact ⟨fun h ↦ h.trans hv, hm _ _ _ _ (by linarith)⟩
      by_cases hyb : y = b
      · subst hyb
        right
        rw [Equiv.swap_apply_right]
        exact ⟨fun h ↦ h.trans hv, hm _ _ _ _ (by linarith)⟩
      rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
      exact Or.inl ⟨id, le_rfl⟩
    rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> by_cases h3 : P x y <;> by_cases h4 : P (σ x) (σ y) <;>
      simp only [h3, h4, ite_true, ite_false] <;> first | linarith | exact absurd (h1 h3) h4 |
        exact absurd (h1 h4) h3
  refine Finset.sum_lt_sum (fun p _ ↦ key p.1 p.2) ⟨(a, b), Finset.mk_mem_product ha hb, ?_⟩
  have e1 : P a b := hv
  have e2 : ¬ P b a := hv.not_gt
  simp only [hσ, Equiv.swap_apply_left, Equiv.swap_apply_right, e1, e2, ite_true, ite_false, add_zero]
  exact hmono (hdiff _ _) (hdiff _ _) (by linarith)

theorem continuousOn_loss {ℓ : ℝ → ℝ} {ρ : ℝ} (hcont : ContinuousOn ℓ (Icc (-(2 * ρ)) (2 * ρ)))
    (C : Finset E) (V : Fin M → E) :
    ContinuousOn (loss ℓ C V) (univ.pi fun _ ↦ Icc (-ρ) ρ) := by
  refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun p _ ↦
    hcont.comp (by fun_prop) fun q hq ↦ ?_
  have h1 := hq p.1 (mem_univ _); have h2 := hq p.2 (mem_univ _)
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Swap

/-- Some condition on the family is needed. Let `ℓ` be continuous and strictly increasing on
`[-2ρ, 2ρ]`; the loss assumptions imply this for small `ρ`. For all candidates and at least one
voter there are networks of this kind that respect every unanimous preference and have losses as
close to the infimum as we like. -/
theorem sine_exp_respects_unanimity
    {M : ℕ} {ℓ : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hcont : ContinuousOn ℓ (Set.Icc (-(2 * ρ)) (2 * ρ)))
    (hmono : StrictMonoOn ℓ (Set.Icc (-(2 * ρ)) (2 * ρ)))
    {d : ℕ} (C : Finset (Point d))
    (V : Fin M → Point d) (hM : 0 < M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (u : Point d) (t : ℝ),
      (∀ a ∈ C, ∀ b ∈ C, AllPrefer V a b →
        sineExpReward ρ u t a < sineExpReward ρ u t b) ∧
      ∀ (u' : Point d) (t' : ℝ),
        loss ℓ C V (sineExpReward ρ u t) ≤
          loss ℓ C V (sineExpReward ρ u' t') + δ := by
  set K : Set (Point d → ℝ) := univ.pi fun _ ↦ Icc (-ρ) ρ with hK
  have hLc := continuousOn_loss hcont C V
  have hnet : ∀ u t, sineExpReward (d := d) ρ u t ∈ K := fun u t x _ ↦ by
    have h1 := Real.neg_one_le_sin (Real.exp (⟪u, x⟫ + t))
    have h2 := Real.sin_le_one (Real.exp (⟪u, x⟫ + t))
    simp only [sineExpReward]
    constructor <;> nlinarith
  obtain ⟨q, hqK, hqmin⟩ := (isCompact_univ_pi fun _ : Point d ↦ isCompact_Icc
    (a := -ρ) (b := ρ)).exists_isMinOn ⟨0, fun _ _ ↦ ⟨by simp [hρ.le], hρ.le⟩⟩ hLc
  have hq : ∀ x, q x ∈ Icc (-ρ) ρ := fun x ↦ hqK x (mem_univ x)
  -- the best scores respect unanimous preferences weakly
  have hweak : ∀ a ∈ C, ∀ b ∈ C, AllPrefer V a b → q a ≤ q b := by
    intro a ha b hb hab
    by_contra h
    push Not at h
    have hmem : (fun x ↦ q (Equiv.swap a b x)) ∈ K := fun x _ ↦ hq (Equiv.swap a b x)
    exact (loss_swap_lt hmono hM hq ha hb hab h).not_ge (hqmin hmem)
  -- move them towards scores that respect these preferences strictly
  set e : Point d → ℝ := fun x ↦ ρ * (2 / Real.pi) * Real.arctan (∑ i, ⟪V i, x⟫) with he
  have hc : 0 < ρ * (2 / Real.pi) := mul_pos hρ (div_pos two_pos Real.pi_pos)
  have heK : ∀ x, e x ∈ Icc (-ρ) ρ := fun x ↦ by
    have h1 := Real.neg_pi_div_two_lt_arctan (∑ i, ⟪V i, x⟫)
    have h2 := Real.arctan_lt_pi_div_two (∑ i, ⟪V i, x⟫)
    have h3 : ρ * (2 / Real.pi) * (Real.pi / 2) = ρ := by field_simp
    simp only [he]
    constructor <;> nlinarith
  have hstrict : ∀ a b, AllPrefer V a b → e a < e b := fun a b hab ↦ by
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    exact mul_lt_mul_of_pos_left (Real.arctan_strictMono
      (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hab i)) hc
  set γ : ℝ → Point d → ℝ := fun η x ↦ (1 - η) * q x + η * e x with hγ
  have hγK : ∀ η ∈ Icc (0 : ℝ) 1, γ η ∈ K := fun η hη x _ ↦
    (convex_Icc (-ρ) ρ) (hq x) (heK x) (sub_nonneg.mpr hη.2) hη.1 (by ring)
  have hγ0 : γ 0 = q := by funext x; simp [hγ]
  have hlim : Tendsto (fun η ↦ loss ℓ C V (γ η)) (𝓝[>] 0) (𝓝 (loss ℓ C V q)) := by
    have h1 : ContinuousOn (fun η ↦ loss ℓ C V (γ η)) (Icc 0 1) :=
      hLc.comp (by fun_prop) hγK
    have h2 := (h1 0 ⟨le_rfl, zero_le_one⟩).tendsto
    rw [hγ0] at h2
    exact h2.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
  obtain ⟨η, hη1, hη⟩ := ((hlim.eventually (gt_mem_nhds (by linarith :
    loss ℓ C V q < loss ℓ C V q + δ))).and (Ioc_mem_nhdsGT zero_lt_one)).exists
  -- networks close enough to these scores
  obtain ⟨O, hO, hOK⟩ := (continuousOn_iff'.mp hLc) (Iio (loss ℓ C V q + δ)) isOpen_Iio
  set R : Set (Point d → ℝ) := O ∩ ⋂ p ∈ (C ×ˢ C).filter (fun p ↦ AllPrefer V p.1 p.2),
    {f | f p.1 < f p.2} with hR
  have hRo : IsOpen R := hO.inter (isOpen_biInter_finset fun p _ ↦
    isOpen_lt (continuous_apply _) (continuous_apply _))
  have hγR : γ η ∈ R := by
    refine ⟨?_, mem_iInter₂.mpr fun p hp ↦ ?_⟩
    · have : γ η ∈ (loss ℓ C V) ⁻¹' Iio (loss ℓ C V q + δ) ∩ K := ⟨hη1, hγK η ⟨hη.1.le, hη.2⟩⟩
      rw [hOK] at this
      exact this.1
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp h1
      have h3 := hweak _ ha _ hb h2
      have h4 := mul_lt_mul_of_pos_left (hstrict _ _ h2) hη.1
      have h5 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hη.2)
      exact add_lt_add_of_le_of_lt h5 h4
  obtain ⟨D, O', hO', hsub⟩ := isOpen_pi_iff.mp hRo _ hγR
  obtain ⟨u, t, hut⟩ := exists_sineExp hρ D (fun x ↦ hγK η ⟨hη.1.le, hη.2⟩ x (mem_univ x)) hO'
  have hmem : sineExpReward ρ u t ∈ R := hsub fun x hx ↦ hut x hx
  refine ⟨u, t, fun a ha b hb hab ↦ ?_, fun u' t' ↦ ?_⟩
  · exact mem_iInter₂.mp hmem.2 (a, b) (Finset.mem_filter.mpr ⟨Finset.mk_mem_product ha hb, hab⟩)
  · have h1 : sineExpReward ρ u t ∈ O ∩ K := ⟨hmem.1, hnet u t⟩
    rw [← hOK] at h1
    have h2 : loss ℓ C V (sineExpReward ρ u t) < loss ℓ C V q + δ := h1.1
    have h3 : loss ℓ C V q ≤ loss ℓ C V (sineExpReward ρ u' t') := hqmin (hnet u' t')
    linarith

end UnanimousPreferences
