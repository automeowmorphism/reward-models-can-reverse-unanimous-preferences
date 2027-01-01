module

public import Unanimity.Election
import Unanimity.Compact

/-!
# A reference on a segment forces a reversal

The candidates `c i` lie near the segment, the candidates `P j` on it. For `c i` the coordinates
are `s = S i` along the segment and `Y = B (S i)`, for `P j` they are `s = Y = z j`. The voters
have the values `Λ Y - s` and `- Λ Y - s`.
-/

@[expose] public section

open scoped Classical RealInnerProductSpace Topology
open Set Filter

namespace UnanimousPreferences

/-- Points `z j` such that for every set `J` there are points `a j`, above `z j` for `j ∈ J` and
below it otherwise, and an increasing function `B` close to the identity that maps `a j` to `z j`. -/
theorem exists_distortion {s₁ s₂ : ℝ} (hs : s₁ < s₂) (m : ℕ) :
    ∃ (z : Fin m → ℝ) (ε : ℝ), Function.Injective z ∧ 0 < ε ∧
      (∀ j, s₁ < z j - 2 * ε ∧ z j + 2 * ε < s₂) ∧
      ∀ J : Set (Fin m), ∃ (a : Fin m → ℝ) (B : ℝ → ℝ),
        (∀ t t', t ≤ t' → (t' - t) / 2 ≤ B t' - B t) ∧
        ∀ j, (j ∈ J → a j = z j + ε) ∧ (j ∉ J → a j = z j - ε) ∧ B (a j) = z j ∧
          ∀ t, |t - a j| ≤ ε / 10 → 3 * |B t - z j| < |t - z j| := by
  set G := (s₂ - s₁) / (m + 1) with hG
  have hG0 : 0 < G := div_pos (by linarith) (by positivity)
  have hGm : (m + 1) * G = s₂ - s₁ := by rw [hG]; field_simp
  set ε := G / (4 * (m + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεm : 4 * (m + 1) * ε = G := by rw [hε]; field_simp
  have hεG : 4 * ε ≤ G := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hz : ∀ i j : Fin m, i ≠ j → G ≤ |(s₁ + (i + 1) * G) - (s₁ + (j + 1) * G)| := by
    intro i j hij
    have e : (s₁ + ((i : ℝ) + 1) * G) - (s₁ + (j + 1) * G) = ((i : ℝ) - j) * G := by ring
    rw [e, abs_mul, abs_of_pos hG0]
    have h1 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
      have h2 : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 := by
        intro h; exact hij (Fin.ext (by omega))
      exact_mod_cast Int.one_le_abs h2
    nlinarith
  refine ⟨fun j ↦ s₁ + (j + 1) * G, ε, ?_, hε0, fun j ↦ ?_, fun J ↦ ?_⟩
  · intro i j hij
    by_contra hne
    have := hz i j hne
    simp only at hij
    rw [hij, sub_self, abs_zero] at this
    linarith
  · have h1 : ((j : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast j.2
    have h2 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    have h3 := mul_le_mul_of_nonneg_right h1 hG0.le
    have h4 := mul_nonneg h2 hG0.le
    constructor <;> nlinarith
  · set z : Fin m → ℝ := fun j ↦ s₁ + (j + 1) * G
    set e : Fin m → ℝ := fun j ↦ if j ∈ J then -ε else ε with he
    have hea : ∀ j, |e j| = ε := fun j ↦ by
      simp only [he]; split_ifs <;> simp [abs_of_pos hε0]
    set a : Fin m → ℝ := fun j ↦ z j - e j
    set τ : Fin m → ℝ → ℝ := fun j t ↦ max 0 (1 - |t - a j| / (G / 2))
    set B : ℝ → ℝ := fun t ↦ t + ∑ j, e j * τ j t
    have hτ : ∀ j t t', |τ j t - τ j t'| ≤ |t - t'| / (G / 2) := by
      intro j t t'
      refine (abs_max_sub_max_le_abs (1 - |t - a j| / (G / 2)) (1 - |t' - a j| / (G / 2)) 0
        |>.trans' ?_).trans ?_
      · simp only [τ, max_comm (0 : ℝ)]; exact le_rfl
      rw [abs_sub_comm t t', show 1 - |t - a j| / (G / 2) - (1 - |t' - a j| / (G / 2)) =
        (|t' - a j| - |t - a j|) / (G / 2) by ring, abs_div, abs_of_pos (half_pos hG0)]
      refine div_le_div_of_nonneg_right ?_ (half_pos hG0).le
      have h := abs_abs_sub_abs_le_abs_sub (t' - a j) (t - a j)
      rwa [sub_sub_sub_cancel_right] at h
    have hlip : ∀ t t', |(B t - B t') - (t - t')| ≤ |t - t'| / 2 := by
      intro t t'
      have e1 : (B t - B t') - (t - t') = ∑ j, e j * (τ j t - τ j t') := by
        simp only [B, mul_sub, Finset.sum_sub_distrib]; ring
      rw [e1]
      calc |∑ j, e j * (τ j t - τ j t')| ≤ ∑ j, |e j * (τ j t - τ j t')| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin m, ε * (|t - t'| / (G / 2)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, hea]
            exact mul_le_mul_of_nonneg_left (hτ j t t') hε0.le
        _ = (m * ε / G) * (2 * |t - t'|) := by simp; field_simp
        _ ≤ (1 / 4) * (2 * |t - t'|) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ hG0]; linarith
        _ = _ := by ring
    have hBa : ∀ j, B (a j) = z j := by
      intro j
      have h1 : ∑ i, e i * τ i (a j) = e j := by
        rw [Finset.sum_eq_single j]
        · simp [τ]
        · intro i _ hij
          have h2 : G / 2 ≤ |a j - a i| := by
            have h3 := hz j i (Ne.symm hij)
            have h4 : z j - z i = (a j - a i) + (e j - e i) := by simp only [a]; ring
            have h5 := abs_add_le (a j - a i) (e j - e i)
            have h6 := abs_sub (e j) (e i)
            rw [hea, hea] at h6
            rw [← h4] at h5
            simp only [z] at h5
            linarith
          have h3 : τ i (a j) = 0 := by
            simp only [τ]
            exact max_eq_left (by rw [sub_nonpos, le_div_iff₀ (by positivity)]; linarith)
          rw [h3, mul_zero]
        · simp
      simp only [B, h1, a]; ring
    refine ⟨a, B, fun t t' htt' ↦ ?_, fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_, hBa j, fun t ht ↦ ?_⟩⟩
    · have := (abs_le.mp (hlip t' t)).1
      rw [abs_of_nonneg (sub_nonneg.mpr htt')] at this
      linarith
    · simp only [a, he, hj, ite_true]; ring
    · simp only [a, he, hj, ite_false]
    · have h1 := hlip t (a j)
      rw [hBa] at h1
      have h2 : |B t - z j| ≤ 3 / 2 * |t - a j| := by
        have h3 := abs_add_le ((B t - z j) - (t - a j)) (t - a j)
        rw [sub_add_cancel] at h3
        linarith
      have h4 : ε ≤ |t - z j| + |t - a j| := by
        have h5 := abs_sub (t - z j) (t - a j)
        rw [show t - z j - (t - a j) = - e j by simp only [a]; ring, abs_neg, hea] at h5
        exact h5
      linarith

theorem exists_pos_forall_le {ι : Type*} [Finite ι] (h : ι → ℝ) (hh : ∀ i, 0 < h i) :
    ∃ b > 0, ∀ i, b ≤ h i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i ↦ isEmptyElim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min h
    exact ⟨h i, hh i, hi⟩

/-- A slope for which no voter is indifferent between a `c i` and a `P j`. -/
theorem exists_slope {ι κ : Type*} [Finite ι] [Finite κ] (S Y : ι → ℝ) (z : κ → ℝ)
    (h : ∀ i j, Y i = z j → S i ≠ z j) :
    ∃ Λ : ℝ, 2 < Λ ∧ Λ < 3 ∧ ∀ i j, Λ * (Y i - z j) ≠ S i - z j ∧ Λ * (Y i - z j) ≠ -(S i - z j) := by
  have hfin : (⋃ p : ι × κ, ({(S p.1 - z p.2) / (Y p.1 - z p.2),
      -(S p.1 - z p.2) / (Y p.1 - z p.2)} : Set ℝ)).Finite :=
    Set.finite_iUnion fun p ↦ (Set.finite_singleton _).insert _
  obtain ⟨Λ, ⟨h2, h3⟩, hΛ⟩ := ((Set.Ioo_infinite (show (2 : ℝ) < 3 by norm_num)).sdiff hfin).nonempty
  refine ⟨Λ, h2, h3, fun i j ↦ ?_⟩
  simp only [mem_iUnion, mem_insert_iff, mem_singleton_iff, not_exists, not_or, Prod.forall] at hΛ
  obtain ⟨h4, h5⟩ := hΛ i j
  by_cases hY : Y i = z j
  · have := sub_ne_zero.mpr (h i j hY)
    rw [hY, sub_self, mul_zero]
    exact ⟨this.symm, (neg_ne_zero.mpr this).symm⟩
  · have hY' := sub_ne_zero.mpr hY
    exact ⟨fun h ↦ h4 (by rw [← h]; field_simp), fun h ↦ h5 (by rw [← h]; field_simp)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem reversal_core [FiniteDimensional ℝ E] (hd : 2 ≤ Module.finrank ℝ E) {ℓ : ℝ → ℝ}
    (hℓ : LossAssumptions ℓ) {X : Set E} (hX : IsOpen X) {F : Set (E → ℝ)} {g : E → ℝ}
    {p u : E} (hu : u ≠ 0) (hseg : ∀ s ∈ Icc (0 : ℝ) 1, p + s • u ∈ X) (hgc : ContinuousOn g X)
    (hgm : StrictMonoOn (fun s : ℝ ↦ g (p + s • u)) (Icc 0 1)) {m : ℕ}
    (hm : ∀ z : Fin m → ℝ, Function.Injective z → (∀ j, z j ∈ Icc (0 : ℝ) 1) →
      ∃ J : Set (Fin m), ∀ f ∈ F, ∀ c : ℝ,
        ¬ ∀ j, j ∈ J ↔ c < f (p + z j • u) - g (p + z j • u))
    {k : ℕ} (hk : 1 ≤ k) {R : ℝ}
    (hR : ∀ (n : ℕ) (r : Fin (n + 1) → ℝ), IsIdeal (pairLoss ℓ k) (pairSlope ℓ k) r →
      r (Fin.last n) - r 0 ≤ R)
    (hRg : R < g (p + u) - g p) :
    ∃ (C : Finset E) (v w : E), (C : Set E) ⊆ X ∧ 2 ≤ C.card ∧
      StrictPreferences C (twoKinds k v w) ∧ MajorityIsLinear C (twoKinds k v w) ∧
      ∀ f ∈ F, loss ℓ C (twoKinds k v w) f ≤ loss ℓ C (twoKinds k v w) g + 1 →
        ReversesUnanimousPair C (twoKinds k v w) f := by
  obtain ⟨hc, hb, hdiff, h0⟩ := hℓ
  have H := isPairLoss hc hb hdiff h0 hk
  have hℓc : Continuous ℓ := hdiff.continuous
  set φ : ℝ → ℝ := fun s ↦ g (p + s • u) with hφ
  have hφc : ContinuousOn φ (Icc 0 1) := hgc.comp (by fun_prop) hseg
  have hφ0 : φ 0 = g p := by simp [hφ]
  have hφ1 : φ 1 = g (p + u) := by simp [hφ]
  rw [← hφ0, ← hφ1] at hRg
  obtain ⟨t₀, ht₀, ht₀'⟩ := H.exists_le_range
  have hRt : t₀ ≤ R := by
    obtain ⟨r, hr⟩ := H.exists_isIdeal 1
    exact (ht₀' 0 r hr).trans (hR 1 r hr)
  -- the interval for the special candidates
  obtain ⟨s₁, ⟨hs₁0, hs₁1⟩, hs₁⟩ : φ 0 + (φ 1 - φ 0 - R) / 2 ∈ φ '' Ioo 0 1 :=
    intermediate_value_Ioo zero_le_one hφc ⟨by linarith, by linarith⟩
  have hs₁R : φ s₁ + R < φ 1 := by linarith
  obtain ⟨s₂, ⟨hs₁₂, hs₂1⟩, hs₂⟩ : φ s₁ + t₀ / 2 ∈ φ '' Ioo s₁ 1 :=
    intermediate_value_Ioo hs₁1.le (hφc.mono (Icc_subset_Icc hs₁0.le le_rfl))
      ⟨by linarith, by linarith⟩
  obtain ⟨z, ε, hzinj, hε, hz, hdist⟩ := exists_distortion hs₁₂ m
  have hz01 : ∀ j, z j ∈ Icc (0 : ℝ) 1 := fun j ↦
    ⟨by linarith [(hz j).1], by linarith [(hz j).2]⟩
  obtain ⟨J, hJ⟩ := hm z hzinj hz01
  obtain ⟨a, B, hB, ha⟩ := hdist J
  have hamem : ∀ j, s₁ < a j - ε / 10 ∧ a j + ε / 10 < s₂ := fun j ↦ by
    by_cases hj : j ∈ J
    · rw [(ha j).1 hj]; constructor <;> linarith [hz j]
    · rw [(ha j).2.1 hj]; constructor <;> linarith [hz j]
  -- the margins
  obtain ⟨b, hb0, hbz⟩ := exists_pos_forall_le
    (fun j : Fin m ↦ min (φ (z j + ε / 2) - φ (z j)) (φ (z j) - φ (z j - ε / 2))) (fun j ↦ by
      have h1 := hz j
      exact lt_min (sub_pos.mpr (hgm (hz01 j) ⟨by linarith, by linarith⟩ (by linarith)))
        (sub_pos.mpr (hgm ⟨by linarith, by linarith⟩ (hz01 j) (by linarith))))
  obtain ⟨γ, hγ, hγa⟩ := exists_pos_forall_le
    (fun j : Fin m ↦ φ (a j + ε / 10) - φ (a j - ε / 10)) (fun j ↦ by
      have h1 := hamem j
      exact sub_pos.mpr (hgm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)))
  obtain ⟨β, hβ, hrig⟩ := H.exists_rigid hb0
  obtain ⟨ρ, hρ, n₀, hcount⟩ := H.exists_card_between hγ
  -- bounds for the loss of one pair
  obtain ⟨A, hA⟩ := hb
  have hA' : ∀ t, A ≤ ℓ t := fun t ↦ hA ⟨t, rfl⟩
  set Q := φ 1 - φ 0 + 2
  have hQ : 0 < Q := by linarith
  obtain ⟨U, hU⟩ := (isCompact_Icc (a := -Q) (b := Q)).bddAbove_image hℓc.continuousOn
  have hU' : ∀ t, |t| ≤ Q → ℓ t ≤ U := fun t ht ↦ hU ⟨t, abs_le.mp ht, rfl⟩
  set D := U - A
  have hD : 0 ≤ D := by linarith [hA' 0, hU' 0 (by simpa using hQ.le)]
  set K := (2 * k + 1) * ((2 * m + m * m) * D)
  have hK : 0 ≤ K := by positivity
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (2 * (K + 2) / (β * ρ))
  set n := max (max n₀ n₁) 1
  have hn0 : n₀ ≤ n := (le_max_left _ _).trans (le_max_left _ _)
  have hn1 : n₁ ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hn2 : 1 ≤ n := le_max_right _ _
  set N : ℝ := ((n + 1 : ℕ) : ℝ)
  have hN1 : 1 ≤ N := by simp only [N]; exact_mod_cast Nat.le_add_left 1 n
  have hN : 2 * (K + 2) < β * ρ * N := by
    have h1 : (n₁ : ℝ) ≤ N := by simp only [N]; exact_mod_cast hn1.trans (Nat.le_succ n)
    rw [div_lt_iff₀ (by positivity)] at hn₁
    have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ β * ρ by positivity)
    linarith
  -- the ideal scores and their places on the segment
  obtain ⟨r, hr⟩ := H.exists_isIdeal n
  have hrR := hR n r hr
  have hrt : t₀ ≤ r (Fin.last n) - r 0 := by
    obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    revert r
    rw [hn']
    intro r hr _
    exact ht₀' n' r hr
  have hS : ∀ i, ∃ s ∈ Icc s₁ 1, φ s = φ s₁ + (r i - r 0) := by
    intro i
    have h1 := hr.strictMono.monotone (Fin.zero_le i)
    have h2 := hr.strictMono.monotone (Fin.le_last i)
    exact intermediate_value_Icc hs₁1.le (hφc.mono (Icc_subset_Icc hs₁0.le le_rfl))
      ⟨by linarith, by linarith⟩
  choose S hSmem hSφ using hS
  have hS01 : ∀ i, S i ∈ Icc (0 : ℝ) 1 := fun i ↦ ⟨hs₁0.le.trans (hSmem i).1, (hSmem i).2⟩
  have hSmono : StrictMono S := fun i j hij ↦ by
    rw [← hgm.lt_iff_lt (hS01 i) (hS01 j)]
    change φ (S i) < φ (S j)
    rw [hSφ, hSφ]; linarith [hr.strictMono hij]
  have hBmono : ∀ i j, i < j → 0 < S j - S i ∧ (S j - S i) / 2 ≤ B (S j) - B (S i) :=
    fun i j hij ↦ ⟨sub_pos.mpr (hSmono hij), hB _ _ (hSmono hij).le⟩
  -- the voters
  have hne : ∀ i j, B (S i) = z j → S i ≠ z j := by
    intro i j h1 h2
    have h3 := (ha j).2.2.1
    have h4 : S i = a j := by
      rcases le_total (S i) (a j) with h | h
      · linarith [hB _ _ h]
      · linarith [hB _ _ h]
    by_cases hj : j ∈ J
    · linarith [(ha j).1 hj]
    · linarith [(ha j).2.1 hj]
  obtain ⟨Λ, hΛ2, hΛ3, hΛ⟩ := exists_slope S (fun i ↦ B (S i)) z hne
  obtain ⟨e, he, hue⟩ := exists_orthogonal hd u
  have hu2 : 0 < ‖u‖ ^ 2 := by have := norm_pos_iff.mpr hu; positivity
  set c : ℝ → Fin (n + 1) → E := fun t i ↦ p + S i • u + (t * (S i - B (S i))) • e with hcdef
  have hclim : ∀ i, Tendsto (fun t ↦ c t i) (𝓝[>] 0) (𝓝 (p + S i • u)) := fun i ↦ by
    have h1 : Continuous fun t ↦ c t i := by simp only [hcdef]; fun_prop
    have h2 := h1.tendsto 0
    simp only [hcdef, zero_mul, zero_smul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hglim : ∀ i, Tendsto (fun t ↦ g (c t i)) (𝓝[>] 0) (𝓝 (φ (S i))) := fun i ↦
    ((hgc.continuousAt (hX.mem_nhds (hseg _ (hS01 i)))).tendsto).comp (hclim i)
  have hsum : Tendsto (fun t ↦ pairSum (pairLoss ℓ k) fun i ↦ g (c t i)) (𝓝[>] 0)
      (𝓝 (pairSum (pairLoss ℓ k) r)) := by
    have h1 := ((H.continuous_pairSum (n + 1)).tendsto fun i ↦ φ (S i)).comp
      (tendsto_pi_nhds.mpr hglim)
    have h2 : pairSum (pairLoss ℓ k) (fun i ↦ φ (S i)) = pairSum (pairLoss ℓ k) r := by
      simp only [pairSum, hSφ]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show φ s₁ + (r i - r 0) - (φ s₁ + (r j - r 0)) = r i - r j by ring]
    rw [h2] at h1
    exact h1
  obtain ⟨t, ⟨ht1, ht2, ht3⟩, ht0⟩ := (((eventually_all.mpr fun i ↦
    (hclim i).eventually (hX.mem_nhds (hseg _ (hS01 i)))).and
    ((eventually_all.mpr fun i ↦ (hglim i).eventually (Metric.ball_mem_nhds _ one_pos)).and
    (hsum.eventually_lt_const (lt_add_one _)))).and self_mem_nhdsWithin).exists
  have ht : 0 < t := ht0
  set P : Fin m → E := fun j ↦ p + z j • u
  set v : E := ((Λ - 1) / ‖u‖ ^ 2) • u - (Λ / t) • e with hv
  set w : E := (-(Λ + 1) / ‖u‖ ^ 2) • u + (Λ / t) • e with hw
  have hin : ∀ (α β s y : ℝ), ⟪(α / ‖u‖ ^ 2) • u + (β / t) • e, p + s • u + (t * y) • e⟫ =
      ⟪(α / ‖u‖ ^ 2) • u + (β / t) • e, p⟫ + (α * s + β * y) := by
    intro α β s y
    have hue' : ⟪e, u⟫ = 0 := by rw [real_inner_comm]; exact hue
    simp only [inner_add_right, inner_add_left, real_inner_smul_left, real_inner_smul_right, hue,
      hue', real_inner_self_eq_norm_sq, he]
    field_simp
    ring
  have hv' : v = ((Λ - 1) / ‖u‖ ^ 2) • u + (-Λ / t) • e := by
    rw [hv, neg_div, neg_smul, sub_eq_add_neg]
  have hPin : ∀ j, P j = p + z j • u + (t * 0) • e := fun j ↦ by simp [P]
  have vc : ∀ i, ⟪v, c t i⟫ = ⟪v, p⟫ + (Λ * B (S i) - S i) := fun i ↦ by
    rw [hv', hcdef]; simp only [hin]; ring
  have wc : ∀ i, ⟪w, c t i⟫ = ⟪w, p⟫ + (-Λ * B (S i) - S i) := fun i ↦ by
    rw [hw, hcdef]; simp only [hin]; ring
  have vP : ∀ j, ⟪v, P j⟫ = ⟪v, p⟫ + (Λ * z j - z j) := fun j ↦ by
    rw [hv', hPin, hin]; ring
  have wP : ∀ j, ⟪w, P j⟫ = ⟪w, p⟫ + (-Λ * z j - z j) := fun j ↦ by
    rw [hw, hPin, hin]; ring
  have hvc : ∀ i j, Prefers v (c t i) (c t j) ↔ i < j := by
    have h1 : StrictMono fun i ↦ ⟪v, c t i⟫ := fun i j hij ↦ by
      obtain ⟨h2, h3⟩ := hBmono i j hij
      simp only [vc]
      nlinarith
    exact fun i j ↦ h1.lt_iff_lt
  have hwc : ∀ i j, Prefers w (c t i) (c t j) ↔ j < i := by
    have h1 : StrictAnti fun i ↦ ⟪w, c t i⟫ := fun i j hij ↦ by
      obtain ⟨h2, h3⟩ := hBmono i j hij
      simp only [wc]
      nlinarith
    exact fun i j ↦ h1.lt_iff_gt
  set x : Fin (n + 1) ⊕ Fin m → E := Sum.elim (c t) P
  have hlt : ∀ {a b : ℝ}, a ≠ b → a < b ∨ b < a := fun h ↦ h.lt_or_gt
  have hstrictv : ∀ α β, α ≠ β → Prefers v (x α) (x β) ∨ Prefers v (x β) (x α) := by
    rintro (i | i) (j | j) hij
    · exact (hvc i j).or (hvc j i) |>.mpr (lt_or_gt_of_ne fun h ↦ hij (by rw [h]))
    · refine hlt ?_
      simp only [x, Sum.elim_inl, Sum.elim_inr, vc, vP]
      intro h; exact (hΛ i j).1 (by linarith)
    · refine hlt ?_
      simp only [x, Sum.elim_inl, Sum.elim_inr, vc, vP]
      intro h; exact (hΛ j i).1 (by linarith)
    · refine hlt ?_
      simp only [x, Sum.elim_inr, vP]
      intro h
      have h1 : (Λ - 1) * (z i - z j) = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · linarith
      · exact hij (by rw [hzinj (sub_eq_zero.mp h2)])
  have hstrictw : ∀ α β, α ≠ β → Prefers w (x α) (x β) ∨ Prefers w (x β) (x α) := by
    rintro (i | i) (j | j) hij
    · exact (hwc i j).or (hwc j i) |>.mpr (lt_or_gt_of_ne fun h ↦ hij (by rw [h])).symm
    · refine hlt ?_
      simp only [x, Sum.elim_inl, Sum.elim_inr, wc, wP]
      intro h; exact (hΛ i j).2 (by linarith)
    · refine hlt ?_
      simp only [x, Sum.elim_inl, Sum.elim_inr, wc, wP]
      intro h; exact (hΛ j i).2 (by linarith)
    · refine hlt ?_
      simp only [x, Sum.elim_inr, wP]
      intro h
      have h1 : (Λ + 1) * (z i - z j) = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · linarith
      · exact hij (by rw [hzinj (sub_eq_zero.mp h2)])
  have hxinj : Function.Injective x := by
    intro α β hαβ
    by_contra hne
    rcases hstrictv α β hne with h | h
    · rw [hαβ] at h; exact lt_irrefl _ h
    · rw [hαβ] at h; exact lt_irrefl _ h
  refine ⟨Finset.univ.image x, v, w, ?_, ?_, strictPreferences_twoKinds k hstrictv hstrictw,
    majorityIsLinear_twoKinds _ k ?_, fun f hf hle ↦ ?_⟩
  · intro y hy
    simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hy
    obtain ⟨i | j, rfl⟩ := hy
    · exact ht1 i
    · exact hseg _ (hz01 j)
  · rw [Finset.card_image_of_injective _ hxinj, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin]
    omega
  · intro a ha b hb hab
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.mp hb
    exact hstrictv α β fun h ↦ hab (by rw [h])
  -- the conclusion
  by_contra hrev
  have hrespect : ∀ α β, Prefers v (x α) (x β) → Prefers w (x α) (x β) → f (x α) ≤ f (x β) := by
    intro α β h1 h2
    by_contra h3
    exact hrev ⟨x α, Finset.mem_image_of_mem _ (Finset.mem_univ _), x β,
      Finset.mem_image_of_mem _ (Finset.mem_univ _), allPrefer_twoKinds h1 h2, not_le.mp h3⟩
  have hgx : ∀ α, φ 0 - 1 ≤ g (x α) ∧ g (x α) ≤ φ 1 + 1 := by
    have h0' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rintro (i | j)
    · have h1 := abs_lt.mp (Metric.mem_ball.mp (ht2 i))
      have h2 := hgm.monotoneOn h0' (hS01 i) (hS01 i).1
      have h3 := hgm.monotoneOn (hS01 i) h1' (hS01 i).2
      change φ 0 ≤ φ (S i) at h2
      change φ (S i) ≤ φ 1 at h3
      simp only [x, Sum.elim_inl]
      constructor <;> linarith [h1.1, h1.2]
    · have h2 := hgm.monotoneOn h0' (hz01 j) (hz01 j).1
      have h3 := hgm.monotoneOn (hz01 j) h1' (hz01 j).2
      change φ 0 ≤ φ (z j) at h2
      change φ (z j) ≤ φ 1 at h3
      change φ 0 - 1 ≤ φ (z j) ∧ φ (z j) ≤ φ 1 + 1
      constructor <;> linarith
  have hgU : ∀ α β, ℓ (g (x α) - g (x β)) ≤ A + D := fun α β ↦ by
    have h1 : ℓ (g (x α) - g (x β)) ≤ U := hU' _ (abs_le.mpr
      ⟨by linarith [(hgx α).1, (hgx β).2], by linarith [(hgx α).2, (hgx β).1]⟩)
    linarith
  have hq : pairSum (pairLoss ℓ k) (fun i ↦ f (c t i)) ≤ pairSum (pairLoss ℓ k) r + (K + 2) * N := by
    rw [loss_image ℓ hxinj, loss_image ℓ hxinj, sum_twoKinds k v w fun v ↦ voterLoss ℓ x v f,
      sum_twoKinds k v w fun v ↦ voterLoss ℓ x v g] at hle
    have h1 := voterLoss_sum_le (c t) P v f g hD hA' hgU
    have h2 := voterLoss_sum_le (c t) P w f g hD hA' hgU
    have h3 := sum_disagree ℓ k (c t) hvc hwc f
    have h4 := sum_disagree ℓ k (c t) hvc hwc g
    have h5 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ k + 1 by positivity)
    have h6 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ k by positivity)
    have h7 : (2 * m * N + m * m) * D ≤ ((2 * m + m * m) * D) * N := by
      have h8 : (m * m * D : ℝ) * 1 ≤ m * m * D * N :=
        mul_le_mul_of_nonneg_left hN1 (by positivity)
      linarith
    have h9 := mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ 2 * k + 1 by positivity)
    simp only [K]
    change _ ≤ _
    simp only [N] at *
    linarith
  obtain ⟨κ, hκ⟩ := hrig n r hr (fun i ↦ f (c t i)) _ hq
  have hfew : (Finset.card {i | b ≤ |f (c t i) - r i - κ|} : ℝ) < ρ * N := by
    by_contra h
    push Not at h
    have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ β * N by positivity)
    have h2 := mul_lt_mul_of_pos_right hN (show 0 < N by positivity)
    linarith
  -- one unexceptional candidate for each `j`
  have hgood : ∀ j, ∃ i, |S i - a j| ≤ ε / 10 ∧ |f (c t i) - r i - κ| < b := by
    intro j
    obtain ⟨h1, h2⟩ := hamem j
    have hm1 : a j - ε / 10 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hm2 : a j + ε / 10 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h3 : φ s₁ ≤ φ (a j - ε / 10) := hgm.monotoneOn ⟨hs₁0.le, hs₁1.le⟩ hm1 h1.le
    have h4 : φ (a j + ε / 10) ≤ φ s₂ :=
      hgm.monotoneOn hm2 ⟨by linarith, hs₂1.le⟩ h2.le
    have h5 := hγa j
    have h6 := hcount n hn0 r hr (φ (a j - ε / 10) - φ s₁ + r 0) (by linarith) (by linarith)
    have h7 : (Finset.card {i | b ≤ |f (c t i) - r i - κ|}) <
        Finset.card {i | φ (a j - ε / 10) - φ s₁ + r 0 < r i ∧
          r i < φ (a j - ε / 10) - φ s₁ + r 0 + γ} := by
      exact_mod_cast hfew.trans_le h6
    obtain ⟨i, hi1, hi2⟩ := Finset.exists_mem_notMem_of_card_lt_card h7
    simp only [Finset.mem_filter_univ, not_le] at hi1 hi2
    refine ⟨i, ?_, hi2⟩
    have h8 := hSφ i
    have h9 : φ (a j - ε / 10) < φ (S i) := by linarith [hi1.1]
    have h10 : φ (S i) < φ (a j + ε / 10) := by linarith [hi1.2]
    have h11 := (hgm.lt_iff_lt hm1 (hS01 i)).mp h9
    have h12 := (hgm.lt_iff_lt (hS01 i) hm2).mp h10
    rw [abs_le]; constructor <;> linarith
  refine hJ f hf (κ - φ s₁ + r 0) fun j ↦ ?_
  obtain ⟨i, hi, hi'⟩ := hgood j
  have hcone := (ha j).2.2.2 _ hi
  have h1 := abs_lt.mp hi'
  have h2 := hSφ i
  have h3 := abs_le.mp hi
  have hbj := hbz j
  have h4 := hbj.trans (min_le_left _ _)
  have h5 := hbj.trans (min_le_right _ _)
  have h6 := hz j
  have hgP : g (p + z j • u) = φ (z j) := rfl
  have hΛY : |Λ * (B (S i) - z j)| < |S i - z j| := by
    rw [abs_mul, abs_of_pos (by linarith)]
    exact (mul_le_mul_of_nonneg_right hΛ3.le (abs_nonneg _)).trans_lt hcone
  have key : j ∈ J → κ - φ s₁ + r 0 < f (p + z j • u) - g (p + z j • u) := by
    intro hj
    have h7 := (ha j).1 hj
    have h8 : z j + ε / 2 ≤ S i := by linarith [h3.1]
    have h9 : φ (z j + ε / 2) ≤ φ (S i) :=
      hgm.monotoneOn ⟨by linarith, by linarith⟩ (hS01 i) h8
    rw [abs_of_pos (show 0 < S i - z j by linarith), abs_lt] at hΛY
    have h10 : f (c t i) ≤ f (P j) := hrespect (.inl i) (.inr j)
      (by simp only [Prefers, x, Sum.elim_inl, Sum.elim_inr, vc, vP]; linarith [hΛY.2])
      (by simp only [Prefers, x, Sum.elim_inl, Sum.elim_inr, wc, wP]; linarith [hΛY.1])
    change f (c t i) ≤ f (p + z j • u) at h10
    rw [hgP]
    linarith [h1.1]
  have key' : j ∉ J → f (p + z j • u) - g (p + z j • u) < κ - φ s₁ + r 0 := by
    intro hj
    have h7 := (ha j).2.1 hj
    have h8 : S i ≤ z j - ε / 2 := by linarith [h3.2]
    have h9 : φ (S i) ≤ φ (z j - ε / 2) :=
      hgm.monotoneOn (hS01 i) ⟨by linarith, by linarith⟩ h8
    rw [abs_of_neg (show S i - z j < 0 by linarith), abs_lt] at hΛY
    have h10 : f (P j) ≤ f (c t i) := hrespect (.inr j) (.inl i)
      (by simp only [Prefers, x, Sum.elim_inl, Sum.elim_inr, vc, vP]; linarith [hΛY.1])
      (by simp only [Prefers, x, Sum.elim_inl, Sum.elim_inr, wc, wP]; linarith [hΛY.2])
    change f (p + z j • u) ≤ f (c t i) at h10
    rw [hgP]
    linarith [h1.2]
  exact ⟨key, fun h ↦ by_contra fun hj ↦ lt_asymm h (key' hj)⟩

end UnanimousPreferences
