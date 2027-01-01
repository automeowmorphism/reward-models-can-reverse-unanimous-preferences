module

public import Unanimity.Scores
import TauCeti.Analysis.Convex.ContinuousFDeriv

/-!
# The loss of a pair for `k + 1` voters against `k`
-/

@[expose] public section

open Set

namespace UnanimousPreferences

/-- The loss of a pair about which `k + 1` voters disagree with `k` voters. -/
noncomputable def pairLoss (ℓ : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ := (k + 1) * ℓ t + k * ℓ (-t)

/-- Its derivative. -/
noncomputable def pairSlope (ℓ : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (k + 1) * deriv ℓ t - k * deriv ℓ (-t)

variable {ℓ : ℝ → ℝ}

theorem strictMono_deriv (hc : StrictConvexOn ℝ univ ℓ) (hd : Differentiable ℝ ℓ) :
    StrictMono (deriv ℓ) :=
  strictMonoOn_univ.mp (hc.strictMonoOn_deriv fun x _ ↦ hd x)

theorem continuous_deriv (hc : StrictConvexOn ℝ univ ℓ) (hd : Differentiable ℝ ℓ) :
    Continuous (deriv ℓ) := by
  have h1 : Continuous (fderiv ℝ ℓ) := continuousOn_univ.mp
    (hc.convexOn.continuousOn_fderiv isOpen_univ hd.differentiableOn)
  exact (h1.clm_apply continuous_const).congr fun x ↦ rfl

theorem tangent_le (hc : ConvexOn ℝ univ ℓ) {z : ℝ} (hd : DifferentiableAt ℝ ℓ z) (y : ℝ) :
    ℓ z + deriv ℓ z * (y - z) ≤ ℓ y := by
  rcases lt_trichotomy y z with h | h | h
  · have := hc.slope_le_deriv (mem_univ y) (mem_univ z) h hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith
  · simp [h]
  · have := hc.deriv_le_slope (mem_univ z) (mem_univ y) h hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith

theorem isPairLoss (hc : StrictConvexOn ℝ univ ℓ) (hb : BddBelow (range ℓ))
    (hd : Differentiable ℝ ℓ) (h0 : 0 < deriv ℓ 0) {k : ℕ} (hk : 1 ≤ k) :
    IsPairLoss (pairLoss ℓ k) (pairSlope ℓ k) := by
  have hmono := strictMono_deriv hc hd
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : ∀ y z, ℓ z + deriv ℓ z * (y - z) ≤ ℓ y := fun y z ↦ tangent_le hc.convexOn (hd z) y
  obtain ⟨m', hm'⟩ := hb
  set m := min m' 0
  have hm : ∀ t, m ≤ ℓ t := fun t ↦ (min_le_left _ _).trans (hm' ⟨t, rfl⟩)
  have hm0 : m ≤ 0 := min_le_right _ _
  refine ⟨fun t ↦ ?_, fun a b hab ↦ ?_, ?_, ?_, fun y z ↦ ?_, ?_, fun C ↦ ?_⟩
  · have h1 : HasDerivAt (fun t ↦ ℓ (-t)) (-deriv ℓ (-t)) t := by
      simpa [Function.comp_def] using (hd (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
    refine (((hd t).hasDerivAt.const_mul ((k : ℝ) + 1)).add (h1.const_mul (k : ℝ))).congr_deriv ?_
    unfold pairSlope; ring
  · have h1 := mul_lt_mul_of_pos_left (hmono hab) (show (0 : ℝ) < k + 1 by linarith)
    have h2 := mul_lt_mul_of_pos_left (hmono (neg_lt_neg hab)) (show (0 : ℝ) < k by linarith)
    unfold pairSlope; linarith
  · have h1 := continuous_deriv hc hd
    unfold pairSlope; fun_prop
  · unfold pairSlope; rw [neg_zero]; linarith
  · have h1 := mul_le_mul_of_nonneg_left (ht y z) (show (0 : ℝ) ≤ k + 1 by linarith)
    have h2 := mul_le_mul_of_nonneg_left (ht (-y) (-z)) (show (0 : ℝ) ≤ k by linarith)
    unfold pairLoss pairSlope; linarith
  · refine ⟨(k + 1) * m + k * m, fun t ↦ ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (hm t) (show (0 : ℝ) ≤ k + 1 by linarith)
    have h2 := mul_le_mul_of_nonneg_left (hm (-t)) (show (0 : ℝ) ≤ k by linarith)
    unfold pairLoss; linarith
  · set K := |C| + |ℓ 0| * (k + 1) + (k + 1) * |m| + 1
    have hK : 0 < K := by positivity
    refine ⟨K / deriv ℓ 0, by positivity, fun t hD ↦ ?_⟩
    rw [div_le_iff₀ h0] at hD
    have a1 := neg_abs_le (ℓ 0)
    have a2 := neg_abs_le m
    have a3 := le_abs_self C
    have a4 := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ k + 1 by linarith)
    have a5 := mul_le_mul_of_nonneg_left a2 (show (0 : ℝ) ≤ k + 1 by linarith)
    have hkey : ∀ s : ℝ, 0 ≤ s → K ≤ s * deriv ℓ 0 → ∀ a b : ℝ, a = k ∨ a = k + 1 →
        b = k ∨ b = k + 1 → C < a * ℓ s + b * ℓ (-s) := by
      intro s hs hKs a b ha hb
      have h1 := ht s 0
      have h2 := hm (-s)
      have ha1 : 1 ≤ a := by rcases ha with rfl | rfl <;> linarith
      have ha2 : a ≤ k + 1 := by rcases ha with rfl | rfl <;> linarith
      have hb1 : 1 ≤ b := by rcases hb with rfl | rfl <;> linarith
      have hb2 : b ≤ k + 1 := by rcases hb with rfl | rfl <;> linarith
      have h3 : a * (ℓ 0 + deriv ℓ 0 * (s - 0)) ≤ a * ℓ s :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h4 : b * m ≤ b * ℓ (-s) := mul_le_mul_of_nonneg_left h2 (by linarith)
      have h5 : (k + 1) * m ≤ b * m := mul_le_mul_of_nonpos_right hb2 hm0
      have h6 : -(|ℓ 0| * (k + 1)) ≤ a * ℓ 0 := by
        have h7 : a * (-|ℓ 0|) ≤ a * ℓ 0 := mul_le_mul_of_nonneg_left a1 (by linarith)
        have h8 : a * |ℓ 0| ≤ (k + 1) * |ℓ 0| := mul_le_mul_of_nonneg_right ha2 (abs_nonneg _)
        linarith
      have h9 : s * deriv ℓ 0 ≤ a * (s * deriv ℓ 0) :=
        le_mul_of_one_le_left (mul_nonneg hs h0.le) ha1
      have h10 : a * (ℓ 0 + deriv ℓ 0 * (s - 0)) = a * ℓ 0 + a * (s * deriv ℓ 0) := by ring
      simp only [K] at hKs
      linarith
    unfold pairLoss
    rcases le_total 0 t with h1 | h1
    · rw [abs_of_nonneg h1] at hD
      exact hkey t h1 hD _ _ (Or.inr rfl) (Or.inl rfl)
    · rw [abs_of_nonpos h1] at hD
      have := hkey (-t) (by linarith) hD k (k + 1) (Or.inl rfl) (Or.inr rfl)
      rw [neg_neg] at this
      linarith

/-- With many voters the ideal scores have an arbitrarily small range. -/
theorem exists_range_lt (hc : StrictConvexOn ℝ univ ℓ) (hb : BddBelow (range ℓ))
    (hd : Differentiable ℝ ℓ) (h0 : 0 < deriv ℓ 0) {R : ℝ} (hR : 0 < R) :
    ∃ k ≥ 1, ∀ (n : ℕ) (r : Fin (n + 1) → ℝ), IsIdeal (pairLoss ℓ k) (pairSlope ℓ k) r →
      r (Fin.last n) - r 0 < R := by
  have hmono := strictMono_deriv hc hd
  have h1 : 0 < deriv ℓ (R / 2) - deriv ℓ (-(R / 2)) := sub_pos.mpr (hmono (by linarith))
  obtain ⟨k, hk⟩ := exists_nat_ge
    ((deriv ℓ 0 + deriv ℓ (-(R / 2))) / (deriv ℓ (R / 2) - deriv ℓ (-(R / 2))))
  rw [div_le_iff₀ h1] at hk
  refine ⟨k + 1, by omega, fun n r hr ↦ ?_⟩
  have h2 := (isPairLoss hc hb hd h0 (show 1 ≤ k + 1 by omega)).range_lt (T := R / 2)
    (by linarith) (by
      simp only [pairSlope, neg_zero, neg_neg]
      push_cast
      linarith) hr
  linarith

end UnanimousPreferences
