module

public import Mathlib

/-!
# The ideal scores

A loss `h` on the differences of the scores of `n` ordered candidates has a minimiser that is
strictly increasing, with a range that does not depend on `n`, and with a positive fraction of the
scores in every interval. Scores with a loss close to the minimum are close to it, up to a constant.
-/

@[expose] public section

open Finset

namespace UnanimousPreferences

/-- The properties of the averaged pair loss `h` with derivative `h'` that the proof uses. -/
structure IsPairLoss (h h' : ℝ → ℝ) : Prop where
  hasDerivAt : ∀ t, HasDerivAt h (h' t) t
  strictMono : StrictMono h'
  continuous : Continuous h'
  pos : 0 < h' 0
  tangent : ∀ y z, h z + h' z * (y - z) ≤ h y
  bddBelow : ∃ m, ∀ t, m ≤ h t
  coercive : ∀ C, ∃ D > 0, ∀ t, D ≤ |t| → C < h t

/-- The total loss of the scores `q`, summed over the pairs `i < j`. -/
noncomputable def pairSum (h : ℝ → ℝ) {n : ℕ} (q : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then h (q i - q j) else 0

/-- The derivative of the total loss in the score of `i` is the sum over `k` of these terms. -/
noncomputable def force (h' : ℝ → ℝ) {n : ℕ} (r : Fin n → ℝ) (i k : Fin n) : ℝ :=
  if i < k then h' (r i - r k) else if k < i then -h' (r k - r i) else 0

/-- Scores that minimise the total loss. -/
structure IsIdeal (h h' : ℝ → ℝ) {n : ℕ} (r : Fin n → ℝ) : Prop where
  le : ∀ q : Fin n → ℝ, pairSum h r ≤ pairSum h q
  force_eq_zero : ∀ i, ∑ k, force h' r i k = 0
  strictMono : StrictMono r

theorem sum_pair_eq_sum_force (h' : ℝ → ℝ) {n : ℕ} (r δ : Fin n → ℝ) :
    ∑ i, ∑ j, (if i < j then h' (r i - r j) * (δ i - δ j) else 0) =
      ∑ i, δ i * ∑ k, force h' r i k := by
  have h1 : ∑ i, ∑ j, (if i < j then h' (r i - r j) * (δ i - δ j) else 0) =
      ∑ i, ∑ j, (if i < j then h' (r i - r j) * δ i else 0) -
        ∑ i, ∑ j, (if i < j then h' (r i - r j) * δ j else 0) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [h1, sum_comm (f := fun i j ↦ if i < j then h' (r i - r j) * δ j else 0),
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  unfold force
  rcases lt_trichotomy i k with hik | hik | hik
  · simp [hik, not_lt.mpr hik.le, mul_comm]
  · simp [hik]
  · simp [hik, not_lt.mpr hik.le, mul_comm]

namespace IsPairLoss

variable {h h' : ℝ → ℝ} (H : IsPairLoss h h')
include H

theorem continuous_h : Continuous h :=
  continuous_iff_continuousAt.mpr fun t ↦ (H.hasDerivAt t).continuousAt

theorem continuous_pairSum (n : ℕ) : Continuous (pairSum h : (Fin n → ℝ) → ℝ) := by
  unfold pairSum
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  split_ifs
  · exact H.continuous_h.comp (by fun_prop)
  · exact continuous_const

omit H in
/-- One pair is at most the total loss minus a lower bound for the others. -/
theorem le_pairSum {m : ℝ} (hm : ∀ t, m ≤ h t) (hm0 : m ≤ 0) {n : ℕ} (q : Fin n → ℝ)
    {i j : Fin n} (hij : i < j) : h (q i - q j) + n * n * m ≤ pairSum h q := by
  unfold pairSum
  have h1 : ∀ a b : Fin n, (if a = i ∧ b = j then h (q i - q j) else 0) + m ≤
      if a < b then h (q a - q b) else 0 := by
    intro a b
    by_cases hab : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := hab
      simp [hij, hm0]
    · rw [ite_eq_right hab]
      split_ifs
      · simpa using hm _
      · simpa using hm0
  calc h (q i - q j) + n * n * m
      = ∑ a : Fin n, ∑ b : Fin n, ((if a = i ∧ b = j then h (q i - q j) else 0) + m) := by
        simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1
        · simp [ite_and]
        · ring
    _ ≤ _ := sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ h1 a b

theorem exists_min (n : ℕ) : ∃ r : Fin (n + 1) → ℝ, ∀ q : Fin (n + 1) → ℝ,
    pairSum h r ≤ pairSum h q := by
  obtain ⟨m', hm'⟩ := H.bddBelow
  set m := min m' 0
  have hm : ∀ t, m ≤ h t := fun t ↦ (min_le_left _ _).trans (hm' t)
  have hm0 : m ≤ 0 := min_le_right _ _
  set N : ℝ := ((n + 1 : ℕ) : ℝ)
  obtain ⟨D, hD, hD'⟩ := H.coercive (pairSum h (0 : Fin (n + 1) → ℝ) - N * N * m)
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin (n + 1) ↦ Set.Icc (-D) D) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨r, -, hr⟩ := hK.exists_isMinOn ⟨0, fun _ _ ↦ by simp [hD.le]⟩
    (H.continuous_pairSum (n + 1)).continuousOn
  have h0 : pairSum h r ≤ pairSum h (0 : Fin (n + 1) → ℝ) := hr fun _ _ ↦ by simp [hD.le]
  refine ⟨r, fun q ↦ ?_⟩
  have hq : pairSum h q = pairSum h fun i ↦ q i - q 0 := by simp [pairSum]
  rw [hq]
  by_cases hq' : ∀ i, |q i - q 0| ≤ D
  · exact hr fun i _ ↦ abs_le.mp (hq' i)
  · push Not at hq'
    obtain ⟨j, hj⟩ := hq'
    have hj0 : 0 < j := Fin.pos_iff_ne_zero.mpr fun hj0 ↦ by
      subst hj0; simp at hj; linarith
    have h1 := le_pairSum hm hm0 (fun i ↦ q i - q 0) hj0
    have h2 := hD' ((q 0 - q 0) - (q j - q 0)) (by rw [abs_sub_comm]; simpa using hj.le)
    linarith

theorem force_eq_zero {n : ℕ} {r : Fin n → ℝ} (hr : ∀ q : Fin n → ℝ, pairSum h r ≤ pairSum h q) (i : Fin n) :
    ∑ k, force h' r i k = 0 := by
  have key : ∀ δ : Fin n → ℝ, ∑ i, δ i * ∑ k, force h' r i k = 0 := by
    intro δ
    rw [← sum_pair_eq_sum_force]
    have hd : HasDerivAt (fun t : ℝ ↦ pairSum h fun i ↦ r i + t * δ i)
        (∑ i, ∑ j, (if i < j then h' (r i - r j) * (δ i - δ j) else 0)) 0 := by
      unfold pairSum
      refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
      split_ifs
      · have h1 : HasDerivAt (fun t : ℝ ↦ (r i + t * δ i) - (r j + t * δ j)) (δ i - δ j) 0 := by
          have := (((hasDerivAt_id (0 : ℝ)).mul_const (δ i)).const_add (r i)).sub
            (((hasDerivAt_id (0 : ℝ)).mul_const (δ j)).const_add (r j))
          refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
          simp
        have h2 := H.hasDerivAt ((r i + 0 * δ i) - (r j + 0 * δ j))
        have h3 := h2.comp (0 : ℝ) h1
        simpa [Function.comp_def] using h3
      · exact hasDerivAt_const _ _
    refine IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun t ↦ ?_) hd
    simpa using hr fun i ↦ r i + t * δ i
  simpa [Pi.single_apply] using key (Pi.single i 1)

theorem strictMono_of_force {n : ℕ} {r : Fin (n + 1) → ℝ}
    (hr : ∀ i, ∑ k, force h' r i k = 0) : StrictMono r := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  by_contra hle
  push Not at hle
  set a := i.castSucc
  set b := i.succ
  have hab : a < b := Fin.castSucc_lt_succ
  have hk : ∀ k : Fin (n + 1), k ≤ a ∨ b ≤ k := fun k ↦ by
    simp only [a, b, Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega
  have h0 : ∑ k, (force h' r a k - force h' r b k) = 0 := by
    rw [sum_sub_distrib, hr, hr, sub_zero]
  have hterm : ∀ k ∈ univ, 0 ≤ force h' r a k - force h' r b k := by
    intro k _
    rcases hk k with hk | hk
    · rcases hk.eq_or_lt with hk | hk
      · rw [hk]
        have : 0 < h' (r a - r b) := H.pos.trans_le (H.strictMono.monotone (by linarith))
        simp [force, hab, not_lt.mpr hab.le, this.le]
      · have := H.strictMono.monotone (show r k - r a ≤ r k - r b by linarith)
        simp [force, hk, hk.trans hab, not_lt.mpr hk.le, not_lt.mpr (hk.trans hab).le, this]
    · rcases hk.eq_or_lt with hk | hk
      · rw [← hk]
        have : 0 < h' (r a - r b) := H.pos.trans_le (H.strictMono.monotone (by linarith))
        simp [force, hab, this.le]
      · have := H.strictMono.monotone (show r b - r k ≤ r a - r k by linarith)
        simp [force, hk, hab.trans hk, this]
  have hb := (sum_eq_zero_iff_of_nonneg hterm).mp h0 b (mem_univ _)
  have : 0 < h' (r a - r b) := H.pos.trans_le (H.strictMono.monotone (by linarith))
  simp [force, hab] at hb
  linarith

theorem exists_isIdeal (n : ℕ) : ∃ r : Fin (n + 1) → ℝ, IsIdeal h h' r := by
  obtain ⟨r, hr⟩ := H.exists_min n
  exact ⟨r, hr, H.force_eq_zero hr, H.strictMono_of_force (H.force_eq_zero hr)⟩

/-- The scores have a range of at least `t₀`. -/
theorem exists_le_range : ∃ t₀ > 0, ∀ (n : ℕ) (r : Fin (n + 2) → ℝ), IsIdeal h h' r →
    t₀ ≤ r (Fin.last _) - r 0 := by
  have h1 : ∀ᶠ t in nhds (0 : ℝ), 0 < h' t := H.continuous.continuousAt.eventually_const_lt H.pos
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h1
  refine ⟨ε / 2, by positivity, fun n r hr ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hterm : ∀ k ∈ univ, 0 ≤ force h' r 0 k := by
    intro k _
    unfold force
    split_ifs with h1 h2
    · have h3 := hr.strictMono.monotone (Fin.le_last k)
      have h4 := hr.strictMono h1
      exact (hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).le
    · exact absurd h2 (Fin.not_lt_zero k)
    · exact le_rfl
  have := (sum_eq_zero_iff_of_nonneg hterm).mp (hr.force_eq_zero 0) (Fin.last _) (mem_univ _)
  have hl : (0 : Fin (n + 2)) < Fin.last _ := Fin.last_pos
  have h4 := hr.strictMono hl
  simp only [force, hl, ite_true] at this
  have h5 := hball (y := r 0 - r (Fin.last _))
    (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  linarith

/-- Many scores are close to the first one. -/
theorem near_first {n : ℕ} {r : Fin (n + 1) → ℝ} (hr : IsIdeal h h' r) {T : ℝ} (hT : 0 < T) :
    0 < h' 0 * #{k | r k - r 0 < T} + h' (-T) * ((n + 1 : ℕ) - #{k | r k - r 0 < T}) := by
  have h1 : ∑ k, force h' r 0 k < ∑ k, if r k - r 0 < T then h' 0 else h' (-T) := by
    refine sum_lt_sum (fun k _ ↦ ?_) ⟨0, mem_univ _, by simp [force, hT, H.pos]⟩
    rcases (Fin.zero_le k).eq_or_lt with hk | hk
    · rw [← hk]; simp [force, hT, H.pos.le]
    · have := hr.strictMono hk
      simp only [force, hk, ite_true]
      split_ifs with h2
      · exact H.strictMono.monotone (by linarith)
      · exact H.strictMono.monotone (by linarith)
  rw [hr.force_eq_zero, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h1
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n + 1))))
    (fun k ↦ r k - r 0 < T)
  rw [card_univ, Fintype.card_fin] at h2
  have h3 : ((n + 1 : ℕ) : ℝ) = #{k | r k - r 0 < T} + #{k | ¬ r k - r 0 < T} := by
    exact_mod_cast h2.symm
  rw [h3]; linarith

/-- Many scores are close to the last one. -/
theorem near_last {n : ℕ} {r : Fin (n + 1) → ℝ} (hr : IsIdeal h h' r) {T : ℝ} (hT : 0 < T) :
    0 < h' 0 * #{k | r (Fin.last n) - r k < T} +
      h' (-T) * ((n + 1 : ℕ) - #{k | r (Fin.last n) - r k < T}) := by
  have h1 : ∑ k, -force h' r (Fin.last n) k <
      ∑ k, if r (Fin.last n) - r k < T then h' 0 else h' (-T) := by
    refine sum_lt_sum (fun k _ ↦ ?_) ⟨Fin.last n, mem_univ _, by simp [force, hT, H.pos]⟩
    rcases (Fin.le_last k).eq_or_lt with hk | hk
    · rw [hk]; simp [force, hT, H.pos.le]
    · have := hr.strictMono hk
      simp only [force, hk, not_lt.mpr hk.le, ite_true, ite_false, neg_neg]
      split_ifs with h2
      · exact H.strictMono.monotone (by linarith)
      · exact H.strictMono.monotone (by linarith)
  rw [sum_neg_distrib, hr.force_eq_zero, sum_ite, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at h1
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n + 1))))
    (fun k ↦ r (Fin.last n) - r k < T)
  rw [card_univ, Fintype.card_fin] at h2
  have h3 : ((n + 1 : ℕ) : ℝ) = #{k | r (Fin.last n) - r k < T} +
      #{k | ¬ r (Fin.last n) - r k < T} := by exact_mod_cast h2.symm
  rw [h3]; linarith

/-- If the slope at `-T` is at least as steep as at `0`, the range is less than `2 T`. -/
theorem range_lt {T : ℝ} (hT : 0 < T) (hT' : h' 0 + h' (-T) ≤ 0) {n : ℕ} {r : Fin (n + 1) → ℝ}
    (hr : IsIdeal h h' r) : r (Fin.last n) - r 0 < 2 * T := by
  have h1 := H.near_first hr hT
  have h2 := H.near_last hr hT
  set A : Finset (Fin (n + 1)) := {k | r k - r 0 < T}
  set C : Finset (Fin (n + 1)) := {k | r (Fin.last n) - r k < T}
  have hp := H.pos
  have hA : (#A : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (card_le_univ A).trans_eq (by simp)
  have hC : (#C : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (card_le_univ C).trans_eq (by simp)
  have hA2 : ((n + 1 : ℕ) : ℝ) < 2 * #A := by nlinarith
  have hC2 : ((n + 1 : ℕ) : ℝ) < 2 * #C := by nlinarith
  have hAC : ¬ Disjoint A C := by
    intro hd
    have h3 := (card_union_of_disjoint hd).symm.trans_le (card_le_univ _)
    rw [Fintype.card_fin] at h3
    have : (#A : ℝ) + #C ≤ (n + 1 : ℕ) := by exact_mod_cast h3
    linarith
  obtain ⟨k, hkA, hkC⟩ := not_disjoint_iff.mp hAC
  simp only [A, C, mem_filter_univ] at hkA hkC
  linarith

theorem exists_neg : ∃ T > 0, h' (-T) < 0 := by
  obtain ⟨D, hD, hD'⟩ := H.coercive (h 0)
  refine ⟨D, hD, ?_⟩
  have h1 := H.tangent 0 (-D)
  have h2 := hD' (-D) (by rw [abs_neg]; exact le_abs_self D)
  by_contra h3
  push Not at h3
  nlinarith

omit H in
theorem pairSum_sub_const (m : ℝ) {n : ℕ} (q : Fin n → ℝ) :
    pairSum (fun t ↦ h t - m) q = pairSum h q - pairSum (fun _ ↦ m) q := by
  unfold pairSum
  simp_rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- The range of the ideal scores is bounded independently of their number. -/
theorem exists_range_le : ∃ S > 0, ∀ (n : ℕ) (r : Fin (n + 1) → ℝ), IsIdeal h h' r →
    r (Fin.last n) - r 0 ≤ S := by
  obtain ⟨m, hm⟩ := H.bddBelow
  obtain ⟨T, hT, hT'⟩ := H.exists_neg
  have hp := H.pos
  set κ := -h' (-T) with hκ
  have hκ0 : 0 < κ := by linarith
  set τ := κ / (κ + h' 0) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτκ : τ * (κ + h' 0) = κ := by rw [hτ]; field_simp
  obtain ⟨D, hD, hD'⟩ := H.coercive (m + (h 0 - m + 1) / τ ^ 2)
  refine ⟨2 * T + D, by positivity, fun n r hr ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 := H.near_first hr hT
  have h2 := H.near_last hr hT
  set A : Finset (Fin (n + 1)) := {k | r k - r 0 < T} with hAdef
  set C : Finset (Fin (n + 1)) := {k | r (Fin.last n) - r k < T} with hCdef
  set N : ℝ := ((n + 1 : ℕ) : ℝ)
  have hN : 0 < N := by positivity
  have hA : τ * N < #A := by
    have h3 : κ * N < (κ + h' 0) * #A := by
      have e : h' (-T) = -κ := by rw [hκ, neg_neg]
      rw [e] at h1 h2
      linarith
    have : (κ + h' 0) * (τ * N) < (κ + h' 0) * #A := by
      rwa [← mul_assoc, mul_comm _ τ, hτκ]
    exact lt_of_mul_lt_mul_left this (by positivity)
  have hC : τ * N < #C := by
    have h3 : κ * N < (κ + h' 0) * #C := by
      have e : h' (-T) = -κ := by rw [hκ, neg_neg]
      rw [e] at h1 h2
      linarith
    have : (κ + h' 0) * (τ * N) < (κ + h' 0) * #C := by
      rwa [← mul_assoc, mul_comm _ τ, hτκ]
    exact lt_of_mul_lt_mul_left this (by positivity)
  have hhm : 0 ≤ h 0 - m := by linarith [hm 0]
  have hup : pairSum (fun t ↦ h t - m) r ≤ N * N * (h 0 - m) := by
    have h3 : pairSum (fun t ↦ h t - m) r ≤ pairSum (fun t ↦ h t - m) (0 : Fin (n + 1) → ℝ) := by
      rw [pairSum_sub_const, pairSum_sub_const]
      have := hr.le 0
      simp only [pairSum] at *
      linarith
    refine h3.trans ?_
    calc pairSum (fun t ↦ h t - m) (0 : Fin (n + 1) → ℝ)
        ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1), (h 0 - m) := by
          refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
          split_ifs
          · simp
          · exact hhm
      _ = _ := by simp [N]; ring
  have hlow : #A * (#C * ((h 0 - m + 1) / τ ^ 2)) ≤ pairSum (fun t ↦ h t - m) r := by
    calc (#A : ℝ) * (#C * ((h 0 - m + 1) / τ ^ 2))
        = ∑ i, ∑ j, if i ∈ A then (if j ∈ C then (h 0 - m + 1) / τ ^ 2 else 0) else 0 := by
          have e1 : ∀ i, (∑ j, if i ∈ A then (if j ∈ C then (h 0 - m + 1) / τ ^ 2 else 0) else 0) =
              if i ∈ A then #C * ((h 0 - m + 1) / τ ^ 2) else 0 := by
            intro i
            split_ifs <;> simp [sum_ite_mem]
          rw [sum_congr rfl fun i _ ↦ e1 i, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
          have h0 : (0 : ℝ) ≤ if i < j then h (r i - r j) - m else 0 := by
            split_ifs
            · linarith [hm (r i - r j)]
            · exact le_rfl
          split_ifs with hi hj hij hij
          · simp only [hAdef, hCdef, mem_filter_univ] at hi hj
            have := hD' (r i - r j) (by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _))
            linarith
          · simp only [hAdef, hCdef, mem_filter_univ] at hi hj
            have := hr.strictMono.monotone (not_lt.mp hij)
            linarith
          · simpa [hij] using h0
          · exact le_rfl
          · simp [*]
          · exact le_rfl
  have h5 : N * N * (h 0 - m + 1) < #A * (#C * ((h 0 - m + 1) / τ ^ 2)) := by
    have h6 : (τ * N) * (τ * N) < #A * #C :=
      mul_lt_mul'' hA hC (by positivity) (by positivity)
    have h7 : 0 < (h 0 - m + 1) / τ ^ 2 := by positivity
    calc N * N * (h 0 - m + 1) = (τ * N) * (τ * N) * ((h 0 - m + 1) / τ ^ 2) := by
          field_simp
      _ < #A * #C * ((h 0 - m + 1) / τ ^ 2) := mul_lt_mul_of_pos_right h6 h7
      _ = _ := by ring
  nlinarith

/-- Two scores at distance at least `γ` have a positive fraction of the scores between them. -/
theorem exists_card_Icc {γ : ℝ} (hγ : 0 < γ) : ∃ ρ > (0 : ℝ), ∀ (n : ℕ) (r : Fin (n + 1) → ℝ),
    IsIdeal h h' r → ∀ i j, i < j → γ ≤ r j - r i → ρ * (n + 1 : ℕ) ≤ #(Icc i j) := by
  obtain ⟨S, hS, hS'⟩ := H.exists_range_le
  have hp := H.pos
  obtain ⟨z₀, -, hz₀⟩ := (isCompact_Icc (a := -S) (b := (0 : ℝ))).exists_isMinOn
    ⟨0, by simp [hS.le]⟩ (f := fun z ↦ h' (z + γ) - h' z)
    ((H.continuous.comp (by fun_prop)).sub H.continuous).continuousOn
  set μ := h' (z₀ + γ) - h' z₀
  have hμ : 0 < μ := sub_pos.mpr (H.strictMono (by linarith))
  have hz : ∀ z, -S ≤ z → z ≤ 0 → μ ≤ h' (z + γ) - h' z := fun z h1 h2 ↦ hz₀ ⟨h1, h2⟩
  refine ⟨μ / (2 * h' 0 + μ), by positivity, fun n r hr i j hij hγ' ↦ ?_⟩
  have hle : ∀ a b : Fin (n + 1), a ≤ b → r a - r b ≤ 0 ∧ -S ≤ r a - r b := fun a b hab ↦ by
    have h1 := hr.strictMono.monotone hab
    have h2 := hr.strictMono.monotone (Fin.zero_le a)
    have h3 := hr.strictMono.monotone (Fin.le_last b)
    have h4 := hS' n r hr
    constructor <;> linarith
  have hneg : ∀ t ≤ 0, h' t ≤ h' 0 := fun t ht ↦ H.strictMono.monotone ht
  have h0 : ∑ k, (force h' r i k - force h' r j k) = 0 := by
    rw [sum_sub_distrib, hr.force_eq_zero, hr.force_eq_zero, sub_zero]
  have h1 : ∑ k, (force h' r i k - force h' r j k) ≤
      ∑ k, if k ∈ Icc i j then 2 * h' 0 else -μ := by
    refine sum_le_sum fun k _ ↦ ?_
    rcases lt_trichotomy k i with hk | hk | hk
    · have h2 := hz (r k - r j) (hle _ _ (hk.trans hij).le).2 (hle _ _ (hk.trans hij).le).1
      have h3 := H.strictMono.monotone (show r k - r j + γ ≤ r k - r i by linarith)
      simp only [force, hk, hk.trans hij, not_lt.mpr hk.le, not_lt.mpr (hk.trans hij).le, mem_Icc,
        not_le.mpr hk, false_and, ite_true, ite_false]
      linarith
    · rw [hk]
      have h2 := hneg _ (hle _ _ hij.le).1
      simp only [force, hij, not_lt.mpr hij.le, lt_irrefl, mem_Icc, le_refl, hij.le, and_self,
        ite_true, ite_false]
      linarith
    · rcases lt_trichotomy k j with hkj | hkj | hkj
      · have h2 := hneg _ (hle _ _ hk.le).1
        have h3 := hneg _ (hle _ _ hkj.le).1
        simp only [force, hk, hkj, not_lt.mpr hkj.le, mem_Icc, hk.le, hkj.le, and_self,
          ite_true, ite_false]
        linarith
      · rw [hkj]
        have h2 := hneg _ (hle _ _ hij.le).1
        simp only [force, hij, lt_irrefl, mem_Icc, le_refl, hij.le, and_self,
          ite_true, ite_false]
        linarith
      · have h2 := hz (r i - r k) (hle _ _ hk.le).2 (hle _ _ hk.le).1
        have h3 := H.strictMono.monotone (show r i - r k + γ ≤ r j - r k by linarith)
        simp only [force, hk, hkj, mem_Icc, not_le.mpr hkj, and_false, ite_true, ite_false]
        linarith
  rw [h0, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h1
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n + 1))))
    (fun k ↦ k ∈ Icc i j)
  rw [card_univ, Fintype.card_fin] at h2
  have h3 : ((n + 1 : ℕ) : ℝ) = #{k | k ∈ Icc i j} + #{k | k ∉ Icc i j} := by
    exact_mod_cast h2.symm
  have h4 : ({k | k ∈ Icc i j} : Finset (Fin (n + 1))) = Icc i j := by ext; simp
  rw [h4] at h1 h3
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), h3]
  linarith

/-- Every interval in the range contains a positive fraction of the scores. -/
theorem exists_card_between {γ : ℝ} (hγ : 0 < γ) : ∃ ρ > (0 : ℝ), ∃ n₀, ∀ n ≥ n₀,
    ∀ r : Fin (n + 1) → ℝ, IsIdeal h h' r → ∀ y, r 0 ≤ y → y + γ ≤ r (Fin.last n) →
      ρ * (n + 1 : ℕ) ≤ #{k | y < r k ∧ r k < y + γ} := by
  obtain ⟨ρ, hρ, hρ'⟩ := H.exists_card_Icc hγ
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (4 / ρ)
  refine ⟨ρ / 2, by positivity, n₀, fun n hn r hr y hy hy' ↦ ?_⟩
  have hA : ({k | r k ≤ y} : Finset (Fin (n + 1))).Nonempty := ⟨0, by simpa using hy⟩
  have hC : ({k | y + γ ≤ r k} : Finset (Fin (n + 1))).Nonempty := ⟨Fin.last n, by simpa using hy'⟩
  set i := max' _ hA
  set j := min' _ hC
  have hi : r i ≤ y := by simpa using max'_mem _ hA
  have hj : y + γ ≤ r j := by simpa using min'_mem _ hC
  have hij : i < j := hr.strictMono.lt_iff_lt.mp (by linarith)
  have h1 := hρ' n r hr i j hij (by linarith)
  have h2 : Ioo i j ⊆ ({k | y < r k ∧ r k < y + γ} : Finset (Fin (n + 1))) := by
    intro k hk
    rw [mem_Ioo] at hk
    simp only [mem_filter_univ]
    constructor
    · by_contra h3
      exact absurd (le_max' _ k (by simpa using h3)) (not_le.mpr hk.1)
    · by_contra h3
      exact absurd (min'_le _ k (by simpa using h3)) (not_le.mpr hk.2)
  have h3 := card_le_card h2
  have h4 : #(Icc i j) ≤ #(Ioo i j) + 2 := by
    have e : Icc i j ⊆ insert i (insert j (Ioo i j)) := fun k hk ↦ by
      simp only [mem_insert, mem_Ioo, mem_Icc] at *
      rcases hk.1.eq_or_lt with h | h
      · exact Or.inl h.symm
      · rcases hk.2.eq_or_lt with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr ⟨h, h'⟩)
    exact (card_le_card e).trans ((card_insert_le _ _).trans (by grind [card_insert_le]))
  have h5 : (#(Icc i j) : ℝ) ≤ #{k | y < r k ∧ r k < y + γ} + 2 := by exact_mod_cast h4.trans (by omega)
  have h6 : 4 / ρ ≤ ((n + 1 : ℕ) : ℝ) := hn₀.trans (by exact_mod_cast le_trans hn (Nat.le_succ n))
  rw [div_le_iff₀ hρ] at h6
  linarith

omit H in
theorem sum_symm {n : ℕ} (c : Fin n → Fin n → ℝ) (hc : ∀ i j, c i j = c j i)
    (hc0 : ∀ i, c i i = 0) :
    ∑ i, ∑ j, c i j = 2 * ∑ i, ∑ j, if i < j then c i j else 0 := by
  have h1 : ∀ i j, c i j = (if i < j then c i j else 0) + if j < i then c j i else 0 := by
    intro i j
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, not_lt.mpr hij.le]
    · simp [hij, hc0]
    · simp [hij, not_lt.mpr hij.le, hc i j]
  calc ∑ i, ∑ j, c i j
      = ∑ i, ∑ j, ((if i < j then c i j else 0) + if j < i then c j i else 0) :=
        sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ h1 i j
    _ = _ := by
        simp_rw [sum_add_distrib]
        rw [sum_comm (f := fun i j ↦ if j < i then c j i else 0)]
        ring

/-- Scores with a loss close to the minimum differ from the ideal scores by almost the same
constant at all but a few places. -/
theorem exists_rigid {η : ℝ} (hη : 0 < η) : ∃ β > 0, ∀ (n : ℕ) (r : Fin (n + 1) → ℝ),
    IsIdeal h h' r → ∀ (q : Fin (n + 1) → ℝ) (Δ : ℝ), pairSum h q ≤ pairSum h r + Δ →
      ∃ κ, β * (n + 1 : ℕ) * #{i | η ≤ |q i - r i - κ|} ≤ 2 * Δ := by
  obtain ⟨S, hS, hS'⟩ := H.exists_range_le
  have hB : ∀ ε, ε ≠ 0 → ∃ β > 0, ∀ z, -S ≤ z → z ≤ 0 → β ≤ h (z + ε) - h z - h' z * ε := by
    intro ε hε
    obtain ⟨z₀, -, hz₀⟩ := (isCompact_Icc (a := -S) (b := (0 : ℝ))).exists_isMinOn
      ⟨0, by simp [hS.le]⟩ (f := fun z ↦ h (z + ε) - h z - h' z * ε)
      (((H.continuous_h.comp (by fun_prop)).sub H.continuous_h).sub
        (H.continuous.mul continuous_const)).continuousOn
    refine ⟨h (z₀ + ε) - h z₀ - h' z₀ * ε, ?_, fun z h1 h2 ↦ hz₀ ⟨h1, h2⟩⟩
    have h1 := H.tangent (z₀ + ε) (z₀ + ε / 2)
    have h2 := H.tangent (z₀ + ε / 2) z₀
    have h3 : 0 < (h' (z₀ + ε / 2) - h' z₀) * (ε / 2) := by
      rcases hε.lt_or_gt with h4 | h4
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr (H.strictMono (by linarith))) (by linarith)
      · exact mul_pos (sub_pos.mpr (H.strictMono (by linarith))) (by linarith)
    nlinarith
  obtain ⟨β₁, hβ₁, hβ₁'⟩ := hB η hη.ne'
  obtain ⟨β₂, hβ₂, hβ₂'⟩ := hB (-η) (neg_ne_zero.mpr hη.ne')
  set β := min β₁ β₂
  have hβ : 0 < β := lt_min hβ₁ hβ₂
  have hfar : ∀ y z, -S ≤ z → z ≤ 0 → η ≤ |y - z| → β ≤ h y - h z - h' z * (y - z) := by
    intro y z h1 h2 h3
    rcases le_abs.mp h3 with h4 | h4
    · have h5 := hβ₁' z h1 h2
      have h6 := H.tangent y (z + η)
      have h7 := H.strictMono.monotone (show z ≤ z + η by linarith)
      have h8 : 0 ≤ (h' (z + η) - h' z) * (y - z - η) := mul_nonneg (by linarith) (by linarith)
      have h9 : β ≤ β₁ := min_le_left _ _
      nlinarith
    · have h5 := hβ₂' z h1 h2
      have h6 := H.tangent y (z + -η)
      have h7 := H.strictMono.monotone (show z + -η ≤ z by linarith)
      have h8 : 0 ≤ (h' z - h' (z + -η)) * (z - η - y) := mul_nonneg (by linarith) (by linarith)
      have h9 : β ≤ β₂ := min_le_right _ _
      nlinarith
  refine ⟨β, hβ, fun n r hr q Δ hq ↦ ?_⟩
  set δ : Fin (n + 1) → ℝ := fun i ↦ q i - r i
  set c : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j ↦ if η ≤ |δ i - δ j| then 1 else 0
  have h1 : β * ∑ i, ∑ j, (if i < j then c i j else 0) ≤ Δ := by
    have h2 : ∑ i, ∑ j, (if i < j then h' (r i - r j) * (δ i - δ j) else 0) = 0 := by
      rw [sum_pair_eq_sum_force]; simp [hr.force_eq_zero]
    calc β * ∑ i, ∑ j, (if i < j then c i j else 0)
        = ∑ i, ∑ j, (if i < j then β * c i j else 0) := by
          simp only [mul_sum, mul_ite, mul_zero]
      _ ≤ ∑ i, ∑ j, ((if i < j then h (q i - q j) else 0) - (if i < j then h (r i - r j) else 0)
            - (if i < j then h' (r i - r j) * (δ i - δ j) else 0)) := by
          refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
          split_ifs with hij
          · have e : δ i - δ j = (q i - q j) - (r i - r j) := by simp only [δ]; ring
            by_cases hb : η ≤ |δ i - δ j|
            · simp only [c, hb, ite_true, mul_one]
              rw [e] at hb ⊢
              have h3 := hr.strictMono.monotone hij.le
              have h4 := hr.strictMono.monotone (Fin.zero_le i)
              have h5 := hr.strictMono.monotone (Fin.le_last j)
              have h6 := hS' n r hr
              exact hfar _ _ (by linarith) (by linarith) hb
            · simp only [c, hb, ite_false, mul_zero]
              rw [e]
              linarith [H.tangent (q i - q j) (r i - r j)]
          · simp
      _ = pairSum h q - pairSum h r := by
          simp only [sum_sub_distrib, h2, pairSum, sub_zero]
      _ ≤ Δ := by linarith
  have hs := sum_symm c (fun i j ↦ by simp only [c]; rw [abs_sub_comm])
    (fun i ↦ by simp [c, hη])
  set N : ℝ := ((n + 1 : ℕ) : ℝ)
  have hN : 0 < N := by positivity
  obtain ⟨i₀, -, hi₀⟩ := exists_le_of_sum_le (s := univ) (f := fun i ↦ ∑ j, c i j)
    (g := fun _ ↦ (∑ i, ∑ j, c i j) / N) ⟨0, mem_univ _⟩ (by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact (mul_div_cancel₀ _ hN.ne').ge)
  refine ⟨δ i₀, ?_⟩
  have h7 : (#{i | η ≤ |q i - r i - δ i₀|} : ℝ) = ∑ j, c i₀ j := by
    simp only [c, sum_boole]
    congr 3
    ext i
    rw [abs_sub_comm]
  rw [h7]
  rw [le_div_iff₀ hN] at hi₀
  nlinarith

end IsPairLoss

end UnanimousPreferences
