module

public import Unanimity.Compact
public import Unanimity.Reference

/-!
# The two general theorems
-/

@[expose] public section

open scoped Classical RealInnerProductSpace Topology
open Set Filter

universe u

namespace UnanimousPreferences

/-- A compact family of continuous rewards that contains a reward `f θ₀` which is not constant. There
are four candidates and a voter with the order `a, b, y, x`, from worst to best, such that every
reward in the family whose loss is at most the loss of `f θ₀` plus some `η > 0` puts `y` above
`x`. -/
theorem compact_family_reversal
    {d : ℕ} (hd : 2 ≤ d)
    {X : Set (Point d)} (hopen : IsOpen X) (hconn : IsConnected X)
    {Θ : Type u} [TopologicalSpace Θ] [CompactSpace Θ]
    (f : Θ → Point d → ℝ)
    (hf : Continuous (fun z : Θ × X ↦ f z.1 z.2.val))
    (θ₀ : Θ)
    (hnonconstant : ∃ a ∈ X, ∃ b ∈ X, f θ₀ a ≠ f θ₀ b)
    {ℓ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ℓ)
    (hslope : 0 < deriv ℓ 0) :
    ∃ a ∈ X, ∃ b ∈ X, ∃ y ∈ X, ∃ x ∈ X, ∃ v : Point d,
      Prefers v a b ∧ Prefers v b y ∧ Prefers v y x ∧
      ∃ η > (0 : ℝ), ∀ θ : Θ,
        loss ℓ {a, b, y, x} ![v] (f θ) ≤
          loss ℓ {a, b, y, x} ![v] (f θ₀) + η →
        f θ x < f θ y :=
  compact_reversal (by simpa using hd) hopen hconn f hf θ₀ hnonconstant hconv hslope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `reversal_core` for a segment on which the reference increases, with the condition of the
statement file. -/
theorem reversal_of_strictMono [FiniteDimensional ℝ E] (hd : 2 ≤ Module.finrank ℝ E) {ℓ : ℝ → ℝ}
    (hℓ : LossAssumptions ℓ) {X : Set E} (hX : IsOpen X) {F : Set (E → ℝ)} {g : E → ℝ} {a b : E}
    (hab : a ≠ b) (hseg : segment ℝ a b ⊆ X) (hgc : ContinuousOn g X)
    (hgm : StrictMonoOn (fun t : ℝ ↦ g ((1 - t) • a + t • b)) (Icc 0 1))
    (hm : FiniteThresholdDimension (segment ℝ a b) F g) {k : ℕ} (hk : 1 ≤ k) {R : ℝ}
    (hR : ∀ (n : ℕ) (r : Fin (n + 1) → ℝ), IsIdeal (pairLoss ℓ k) (pairSlope ℓ k) r →
      r (Fin.last n) - r 0 ≤ R) (hRg : R < g b - g a) :
    ∃ (C : Finset E) (V : Fin (2 * k + 1) → E), (C : Set E) ⊆ X ∧ 2 ≤ C.card ∧
      StrictPreferences C V ∧ MajorityIsLinear C V ∧
      ∀ f ∈ F, loss ℓ C V f ≤ loss ℓ C V g + 1 → ReversesUnanimousPair C V f := by
  have e : ∀ t : ℝ, (1 - t) • a + t • b = a + t • (b - a) := fun t ↦ by module
  simp only [e] at hgm
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, a + t • (b - a) ∈ segment ℝ a b := fun t ht ↦ by
    rw [segment_eq_image']; exact ⟨t, ht, rfl⟩
  have hu : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  obtain ⟨m, hm⟩ := hm
  obtain ⟨C, v, w, h1, h2, h3, h4, h5⟩ := reversal_core (F := F) hd hℓ hX hu
    (fun s hs ↦ hseg (hmem s hs)) hgc hgm (m := m) (fun z hz hz01 ↦ by
      have hinj : Function.Injective fun j ↦ a + z j • (b - a) := fun i j hij ↦
        hz (smul_left_injective ℝ hu (add_left_cancel hij))
      obtain ⟨B, hB, hB'⟩ := hm (Finset.univ.image fun j ↦ a + z j • (b - a))
        (by rw [Finset.card_image_of_injective _ hinj]; simp) (by
          intro y hy
          simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hy
          obtain ⟨j, rfl⟩ := hy
          exact hmem _ (hz01 j))
      refine ⟨{j | a + z j • (b - a) ∈ B}, fun f hf c h ↦ hB' f hf c ?_⟩
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, hy⟩
        exact (h j).mpr hy
      · intro hy
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hB hy)
        exact ⟨⟨j, rfl⟩, (h j).mp hy⟩) hk hR (by simpa using hRg)
  exact ⟨C, _, h1, h2, h3, h4, h5⟩

/-- The general theorem in a space of any finite dimension at least two. -/
theorem reversal_of_isReference {ℓ : ℝ → ℝ} (hℓ : LossAssumptions ℓ) :
    ∃ S > (0 : ℝ), ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E], 2 ≤ Module.finrank ℝ E → ∀ X : Set E, IsOpen X →
      ∀ (F : Set (E → ℝ)) (g : E → ℝ) (a b : E), IsReference X F g a b →
        ∃ (C : Finset E) (k : ℕ) (V : Fin (2 * k + 1) → E),
          (C : Set E) ⊆ X ∧ 2 ≤ C.card ∧ (S < |g b - g a| → k = 1) ∧
          StrictPreferences C V ∧ MajorityIsLinear C V ∧
          ∀ f ∈ F, loss ℓ C V f ≤ loss ℓ C V g + 1 → ReversesUnanimousPair C V f := by
  obtain ⟨S, hS, hS'⟩ := (isPairLoss hℓ.strictlyConvex hℓ.boundedBelow hℓ.differentiable
    hℓ.positiveSlope le_rfl).exists_range_le
  refine ⟨S, hS, fun E _ _ _ hd X hX F g a b hg ↦ ?_⟩
  -- we may assume that the reference increases from `a` to `b`
  wlog hmono : StrictMonoOn (fun t : ℝ ↦ g ((1 - t) • a + t • b)) (Icc 0 1) generalizing a b
  · have hanti := hg.monotone.resolve_left hmono
    have e : ∀ t : ℝ, (1 - t) • b + t • a = (1 - (1 - t)) • a + (1 - t) • b := fun t ↦ by module
    have h1 : StrictMonoOn (fun t : ℝ ↦ g ((1 - t) • b + t • a)) (Icc 0 1) := by
      intro s hs t ht hst
      simp only [e]
      exact hanti ⟨by linarith [ht.2], by linarith [ht.1]⟩
        ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)
    have := this b a ⟨hg.mem, hg.continuousOn, hg.ne.symm, by
      rw [segment_symm]; exact hg.segment_subset, Or.inl h1, by
      rw [segment_symm]; exact hg.dimension⟩ h1
    rwa [abs_sub_comm] at this
  have hlt : g a < g b := by
    have := hmono (a := 0) (b := 1) (by simp) (by simp) one_pos
    simpa using this
  rw [abs_of_pos (sub_pos.mpr hlt)]
  by_cases hrange : S < g b - g a
  · obtain ⟨C, V, h1, h2, h3, h4, h5⟩ := reversal_of_strictMono hd hℓ hX hg.ne hg.segment_subset
      hg.continuousOn hmono hg.dimension le_rfl hS' hrange
    exact ⟨C, 1, V, h1, h2, fun _ ↦ rfl, h3, h4, h5⟩
  · obtain ⟨k, hk, hR⟩ := exists_range_lt hℓ.strictlyConvex hℓ.boundedBelow hℓ.differentiable
      hℓ.positiveSlope (R := (g b - g a) / 2) (by linarith)
    obtain ⟨C, V, h1, h2, h3, h4, h5⟩ := reversal_of_strictMono hd hℓ hX hg.ne hg.segment_subset
      hg.continuousOn hmono hg.dimension hk (fun n r hr ↦ (hR n r hr).le) (by linarith)
    exact ⟨C, k, V, h1, h2, fun h ↦ absurd h hrange, h3, h4, h5⟩

/-- If `g` is a reference for `F`, there are finitely many candidates and an odd number of voters such
that every reward in `F` with a loss at most the loss of `g` plus `1` reverses a unanimous pair.
Three voters are enough if the range of `g` on the segment is larger than a number `S` that depends
only on `ℓ`. -/
theorem reference_forces_reversal
    {ℓ : ℝ → ℝ} (hℓ : LossAssumptions ℓ) :
    ∃ S > (0 : ℝ),
      ∀ d : ℕ, 2 ≤ d →
      ∀ X : Set (Point d), IsOpen X →
      ∀ (F : Set (Point d → ℝ)) (g : Point d → ℝ) (a b : Point d),
        IsReference X F g a b →
        ∃ (C : Finset (Point d)) (M : ℕ) (V : Fin M → Point d),
          (C : Set (Point d)) ⊆ X ∧ 2 ≤ C.card ∧
          0 < M ∧ Odd M ∧
          (S < |g b - g a| → M = 3) ∧
          StrictPreferences C V ∧ MajorityIsLinear C V ∧
          ∀ f ∈ F, loss ℓ C V f ≤ loss ℓ C V g + 1 →
            ReversesUnanimousPair C V f := by
  obtain ⟨S, hS, H⟩ := reversal_of_isReference hℓ
  refine ⟨S, hS, fun d hd X hX F g a b hg ↦ ?_⟩
  obtain ⟨C, k, V, h1, h2, h3, h4⟩ := H (Point d) (by simpa using hd) X hX F g a b hg
  exact ⟨C, 2 * k + 1, V, h1, h2, by omega, ⟨k, rfl⟩, fun h ↦ by rw [h3 h], h4⟩

end UnanimousPreferences
