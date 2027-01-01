module

public import Unanimity.Defs
import Unanimity.Loss

/-!
# Four candidates and one voter
-/

@[expose] public section

open scoped Classical RealInnerProductSpace Topology
open Set Filter

universe u

namespace UnanimousPreferences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exists_orthogonal [FiniteDimensional ℝ E] (hd : 2 ≤ Module.finrank ℝ E) (z : E) :
    ∃ e : E, ‖e‖ = 1 ∧ ⟪z, e⟫ = 0 := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ z)
  have h2 : Module.finrank ℝ (ℝ ∙ z) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℝ) ({z} : Set E)
  have h3 : 0 < Module.finrank ℝ (ℝ ∙ z)ᗮ := by omega
  obtain ⟨w, hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp h3
  have hw' : (w : E) ≠ 0 := by simpa using hw
  refine ⟨‖(w : E)‖⁻¹ • (w : E), norm_smul_inv_norm hw', ?_⟩
  rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2, mul_zero]

/-- The loss for one voter and four candidates in the order `a, b, y, x`. -/
theorem loss_four [DecidableEq E] (ℓ : ℝ → ℝ) {a b y x v : E} (h1 : Prefers v a b) (h2 : Prefers v b y)
    (h3 : Prefers v y x) (f : E → ℝ) :
    loss ℓ {a, b, y, x} ![v] f =
      ℓ (f a - f b) + ℓ (f a - f y) + ℓ (f a - f x) + ℓ (f b - f y) + ℓ (f b - f x) +
        ℓ (f y - f x) := by
  unfold Prefers at *
  have h4 := h1.trans h2
  have h5 := h2.trans h3
  have h6 := h4.trans h3
  have hne : ∀ {p q : E}, ⟪v, p⟫ < ⟪v, q⟫ → p ≠ q := fun h e ↦ by rw [e] at h; exact lt_irrefl _ h
  have hprod : ∀ C : Finset E, C.product C = C ×ˢ C := fun _ ↦ rfl
  simp only [loss, Prefers, hprod, Finset.sum_filter, Finset.sum_product, Finset.univ_unique,
    Finset.sum_singleton, Matrix.cons_val_fin_one]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    hne h1, hne h2, hne h3, hne h4, hne h5, hne h6, or_self, not_false_eq_true, h1, h2, h3, h4, h5,
    h6, lt_irrefl, not_lt.mpr h1.le, not_lt.mpr h2.le, not_lt.mpr h3.le, not_lt.mpr h4.le,
    not_lt.mpr h5.le, not_lt.mpr h6.le, ite_true, ite_false]
  ring

/-- A small increase from `x` to `y` lowers the loss of the order `x, x, y, x`. -/
theorem exists_gain {ℓ : ℝ → ℝ} (hslope : 0 < deriv ℓ 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 * ℓ (-s) + ℓ s < 3 * ℓ 0 := by
  have hd : HasDerivAt ℓ (deriv ℓ 0) 0 :=
    (differentiableAt_of_deriv_ne_zero hslope.ne').hasDerivAt
  have h1 : HasDerivAt (fun s ↦ ℓ (-s)) (-deriv ℓ 0) 0 := by
    have h2 : HasDerivAt ℓ (deriv ℓ 0) (-(0 : ℝ)) := by simpa using hd
    simpa [Function.comp_def] using h2.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have h2 := (h1.const_mul 2).add hd
  have h3 := h2.tendsto_slope_zero_right
  have h4 := h3.eventually_lt_const (u := 0) (by linarith)
  filter_upwards [h4, self_mem_nhdsWithin] with s hs hs0
  have hs0' : 0 < s := hs0
  simp only [zero_add, smul_eq_mul, Pi.add_apply, neg_zero] at hs
  have := neg_of_mul_neg_right hs (inv_pos.mpr hs0').le
  linarith

/-- Four candidates suffice to force the same reversal for every parameter
whose loss is within a positive tolerance of the reference loss or better. -/
theorem compact_reversal [FiniteDimensional ℝ E]
    (hd : 2 ≤ Module.finrank ℝ E) [DecidableEq E]
    {X : Set E} (hopen : IsOpen X) (hconn : IsConnected X)
    {Θ : Type u} [TopologicalSpace Θ] [CompactSpace Θ]
    (f : Θ → E → ℝ)
    (hf : Continuous (fun z : Θ × X ↦ f z.1 z.2.val))
    (θ₀ : Θ)
    (hnonconstant : ∃ a ∈ X, ∃ b ∈ X, f θ₀ a ≠ f θ₀ b)
    {ℓ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ℓ)
    (hslope : 0 < deriv ℓ 0) :
    ∃ a ∈ X, ∃ b ∈ X, ∃ y ∈ X, ∃ x ∈ X, ∃ v : E,
      Prefers v a b ∧ Prefers v b y ∧ Prefers v y x ∧
      ∃ η > (0 : ℝ), ∀ θ : Θ,
        loss ℓ {a, b, y, x} ![v] (f θ) ≤
          loss ℓ {a, b, y, x} ![v] (f θ₀) + η →
        f θ x < f θ y := by
  have hdiff : DifferentiableAt ℝ ℓ 0 := differentiableAt_of_deriv_ne_zero hslope.ne'
  have hℓc : Continuous ℓ := continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  set c := deriv ℓ 0
  have htan : ∀ t, ℓ 0 + c * t ≤ ℓ t := fun t ↦ by
    simpa using tangent_le hconv hdiff t
  -- two points of `X` with a small difference of the reference reward
  obtain ⟨x, hx, q, hq, hxq⟩ : ∃ x ∈ X, ∃ q ∈ X, f θ₀ x < f θ₀ q := by
    obtain ⟨a, ha, b, hb, hab⟩ := hnonconstant
    rcases hab.lt_or_gt with h | h
    · exact ⟨a, ha, b, hb, h⟩
    · exact ⟨b, hb, a, ha, h⟩
  have hg : ContinuousOn (f θ₀) X := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.comp (by fun_prop : Continuous fun z : X ↦ (θ₀, z))
  obtain ⟨s, hs1, hs2, hs0⟩ := ((exists_gain hslope).and ((eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds (sub_pos.mpr hxq))).and self_mem_nhdsWithin)).exists
  have hs0' : 0 < s := hs0
  obtain ⟨y, hy, hys⟩ : f θ₀ x + s ∈ f θ₀ '' X :=
    hconn.isPreconnected.intermediate_value hx hq hg ⟨by linarith, by linarith⟩
  set γ := 3 * ℓ 0 - (2 * ℓ (-s) + ℓ s) with hγ
  have hγ0 : 0 < γ := by linarith
  -- the loss of the reference when two rewards tend to the one of `x`
  have hlim : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), ℓ (p.1 - p.2) + ℓ (p.1 - s) + ℓ p.1 + ℓ (p.2 - s) + ℓ p.2 +
      ℓ s < 6 * ℓ 0 - γ / 2 := by
    have h1 : Continuous fun p : ℝ × ℝ ↦
        ℓ (p.1 - p.2) + ℓ (p.1 - s) + ℓ p.1 + ℓ (p.2 - s) + ℓ p.2 + ℓ s := by fun_prop
    refine h1.continuousAt.eventually_lt_const ?_
    simp only [sub_zero, zero_sub]
    linarith
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hlim
  set ω := min ε (γ / (16 * c))
  have hω : 0 < ω := lt_min hε (by positivity)
  have hωc : 4 * c * ω ≤ γ / 4 := by
    have h1 : ω ≤ γ / (16 * c) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  -- all networks are almost constant near `x`
  have hunif : ∀ᶠ z in 𝓝 x, z ∈ X ∧ ∀ θ, |f θ z - f θ x| < ω := by
    have h1 : ∀ᶠ z : X in 𝓝 ⟨x, hx⟩, ∀ θ ∈ (univ : Set Θ), |f θ z - f θ x| < ω := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun θ _ ↦ ?_
      have h2 : Continuous fun p : X × Θ ↦ |f p.2 p.1 - f p.2 x| := by
        have h3 : Continuous fun p : X × Θ ↦ f p.2 p.1 := hf.comp (by fun_prop : Continuous
          fun p : X × Θ ↦ (p.2, p.1))
        have h4 : Continuous fun p : X × Θ ↦ f p.2 x := hf.comp (by fun_prop : Continuous
          fun p : X × Θ ↦ (p.2, (⟨x, hx⟩ : X)))
        exact (h3.sub h4).abs
      exact h2.continuousAt.eventually_lt_const (by simpa using hω)
    rw [nhds_subtype_eq_comap, eventually_comap] at h1
    filter_upwards [h1, hopen.mem_nhds hx] with z hz hzX
    exact ⟨hzX, fun θ ↦ hz ⟨z, hzX⟩ rfl θ (mem_univ _)⟩
  obtain ⟨e, he, hye⟩ := exists_orthogonal hd (y - x)
  have hline : ∀ r : ℝ, Tendsto (fun t : ℝ ↦ x - (r * t) • e) (𝓝[>] 0) (𝓝 x) := fun r ↦ by
    have h1 : Continuous fun t : ℝ ↦ x - (r * t) • e := by fun_prop
    have h2 := h1.tendsto 0
    simp only [mul_zero, zero_smul, sub_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨ha, ha'⟩, ⟨hb, hb'⟩, ht0⟩ := (((hline 2).eventually hunif).and
    (((hline 1).eventually hunif).and self_mem_nhdsWithin)).exists
  have ht : 0 < t := ht0
  have hyx : y ≠ x := fun h ↦ by rw [h] at hys; linarith
  have hn : 0 < ‖y - x‖ ^ 2 := by have := norm_pos_iff.mpr (sub_ne_zero.mpr hyx); positivity
  set a := x - (2 * t) • e
  set b := x - (1 * t) • e
  set v := e - (t / (2 * ‖y - x‖ ^ 2)) • (y - x)
  have hve : ⟪v, e⟫ = 1 := by
    rw [inner_sub_left, inner_smul_left, hye, real_inner_self_eq_norm_sq, he]; simp
  have hvy : ⟪v, y⟫ = ⟪v, x⟫ - t / 2 := by
    have h1 : ⟪v, y - x⟫ = -(t / 2) := by
      have h2 : ⟪e, y - x⟫ = 0 := by rw [real_inner_comm]; exact hye
      have h3 : t / (2 * ‖y - x‖ ^ 2) * ‖y - x‖ ^ 2 = t / 2 := by
        have h4 : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx)
        field_simp
      rw [inner_sub_left, h2, real_inner_smul_left, real_inner_self_eq_norm_sq, h3]; ring
    rw [inner_sub_right] at h1; linarith
  have hva : ⟪v, a⟫ = ⟪v, x⟫ - 2 * t := by
    rw [inner_sub_right, inner_smul_right, hve, mul_one]
  have hvb : ⟪v, b⟫ = ⟪v, x⟫ - t := by
    rw [inner_sub_right, inner_smul_right, hve]; ring
  have p1 : Prefers v a b := by unfold Prefers; linarith
  have p2 : Prefers v b y := by unfold Prefers; linarith
  have p3 : Prefers v y x := by unfold Prefers; linarith
  refine ⟨a, ha, b, hb, y, hy, x, hx, v, p1, p2, p3, γ / 8, by positivity, fun θ hθ ↦ ?_⟩
  rw [loss_four ℓ p1 p2 p3, loss_four ℓ p1 p2 p3] at hθ
  have h0 := @hball (f θ₀ a - f θ₀ x, f θ₀ b - f θ₀ x) (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact max_lt ((ha' θ₀).trans_le (min_le_left _ _)) ((hb' θ₀).trans_le (min_le_left _ _)))
  have e1 : f θ₀ a - f θ₀ x - (f θ₀ b - f θ₀ x) = f θ₀ a - f θ₀ b := by ring
  have e2 : f θ₀ a - f θ₀ x - s = f θ₀ a - f θ₀ y := by rw [hys]; ring
  have e3 : f θ₀ b - f θ₀ x - s = f θ₀ b - f θ₀ y := by rw [hys]; ring
  have e4 : f θ₀ y - f θ₀ x = s := by rw [hys]; ring
  simp only [e1, e2, e3] at h0
  rw [e4] at hθ
  have t1 := htan (f θ a - f θ b)
  have t2 := htan (f θ a - f θ y)
  have t3 := htan (f θ a - f θ x)
  have t4 := htan (f θ b - f θ y)
  have t5 := htan (f θ b - f θ x)
  have t6 := htan (f θ y - f θ x)
  have g1 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (ha' θ).le) hslope.le
  have g2 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hb' θ).le) hslope.le
  have key : 0 < c * (f θ y - f θ x) := by
    simp only [mul_sub] at t1 t2 t3 t4 t5 t6 g1 g2 ⊢
    linarith
  exact sub_pos.mp ((pos_iff_pos_of_mul_pos key).mp hslope)

/-- A compact family of continuous rewards that are not all constant has a four-candidate
example. -/
theorem fourCandidateExample [FiniteDimensional ℝ E] (hd : 2 ≤ Module.finrank ℝ E)
    {Θ : Type u} [TopologicalSpace Θ] [CompactSpace Θ] (f : Θ → E → ℝ)
    (hf : Continuous (fun z : Θ × E ↦ f z.1 z.2)) (θ₀ : Θ) (hne : ∃ a b, f θ₀ a ≠ f θ₀ b)
    {ℓ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ℓ) (hslope : 0 < deriv ℓ 0) :
    FourCandidateExample ℓ (Set.range f) := by
  obtain ⟨p, q, hpq⟩ := hne
  obtain ⟨a, -, b, -, y, -, x, -, v, h1, h2, h3, η, hη, H⟩ := compact_reversal hd isOpen_univ
    isConnected_univ f (hf.comp (by fun_prop : Continuous fun z : Θ × (univ : Set E) ↦
      (z.1, z.2.val))) θ₀ ⟨p, mem_univ _, q, mem_univ _, hpq⟩ hconv hslope
  have hℓc : Continuous ℓ := continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  have hne : ∀ {p q : E}, Prefers v p q → p ≠ q := fun h e ↦ by
    rw [e] at h; exact lt_irrefl _ h
  have h4 : Prefers v a y := lt_trans h1 h2
  have h5 : Prefers v b x := lt_trans h2 h3
  have h6 : Prefers v a x := lt_trans h4 h3
  refine ⟨{a, b, y, x}, v, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair (hne h3)]
    · simp [hne h2, hne h5]
    · simp [hne h1, hne h4, hne h6]
  · intro i c hc c' hc' hcc'
    have : (![v] : Fin 1 → E) i = v := by simp
    rw [this]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hc'
    rcases hc with rfl | rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hcc' | (left; assumption) | (right; assumption)
  · have h7 : ∀ z, Continuous fun θ ↦ f θ z := fun z ↦
      hf.comp (by fun_prop : Continuous fun θ : Θ ↦ (θ, z))
    have h8 : Continuous fun θ ↦ loss ℓ {a, b, y, x} ![v] (f θ) := by
      unfold loss
      exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun p _ ↦
        hℓc.comp ((h7 _).sub (h7 _))
    obtain ⟨θ, -, hθ⟩ := isCompact_univ.exists_isMinOn ⟨θ₀, mem_univ _⟩ h8.continuousOn
    refine ⟨f θ, ⟨θ, rfl⟩, ?_, y, by simp, x, by simp, h3, η, hη, ?_⟩
    · rintro _ ⟨θ', rfl⟩
      exact hθ (mem_univ θ')
    · rintro _ ⟨θ', rfl⟩ hθ'
      exact H θ' (hθ'.trans (by gcongr; exact hθ (mem_univ θ₀)))

end UnanimousPreferences
