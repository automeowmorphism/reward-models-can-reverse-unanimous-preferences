module

public import Unanimity.Defs
public import Unanimity.Loss

/-!
# Elections with two kinds of voters
-/

@[expose] public section

open scoped Classical RealInnerProductSpace
open Finset

namespace UnanimousPreferences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `k + 1` voters `v` and `k` voters `w`. -/
noncomputable def twoKinds (k : ℕ) (v w : E) (i : Fin (2 * k + 1)) : E :=
  if (i : ℕ) < k + 1 then v else w

theorem card_first (k : ℕ) :
    #{i : Fin (2 * k + 1) | (i : ℕ) < k + 1} = k + 1 := by
  rw [Fin.card_filter_val_lt]; omega

theorem card_second (k : ℕ) :
    #{i : Fin (2 * k + 1) | ¬ (i : ℕ) < k + 1} = k := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * k + 1))))
    (fun i ↦ (i : ℕ) < k + 1)
  rw [card_first, card_univ, Fintype.card_fin] at h1
  omega

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem sum_twoKinds (k : ℕ) (v w : E) (F : E → ℝ) :
    ∑ i, F (twoKinds k v w i) = (k + 1) * F v + k * F w := by
  simp only [twoKinds, apply_ite F, sum_ite, sum_const, card_first, card_second, nsmul_eq_mul]
  push_cast; ring

theorem allPrefer_twoKinds {k : ℕ} {v w a b : E} (h1 : Prefers v a b) (h2 : Prefers w a b) :
    AllPrefer (twoKinds k v w) a b := by
  intro i
  unfold twoKinds
  split_ifs <;> assumption

/-- The loss of one voter `v` for candidates given by an index type. -/
noncomputable def voterLoss {ι : Type*} [Fintype ι] (ℓ : ℝ → ℝ) (x : ι → E) (v : E)
    (f : E → ℝ) : ℝ :=
  ∑ α, ∑ β, if Prefers v (x α) (x β) then ℓ (f (x α) - f (x β)) else 0

theorem loss_image {ι : Type*} [Fintype ι] (ℓ : ℝ → ℝ) {x : ι → E} (hx : Function.Injective x)
    {M : ℕ} (V : Fin M → E) (f : E → ℝ) :
    loss ℓ (univ.image x) V f = ∑ i, voterLoss ℓ x (V i) f := by
  unfold loss voterLoss
  refine sum_congr rfl fun i _ ↦ ?_
  have hprod : ∀ C : Finset E, C.product C = C ×ˢ C := fun _ ↦ rfl
  rw [hprod, sum_filter, sum_product, sum_image hx.injOn]
  exact sum_congr rfl fun α _ ↦ by rw [sum_image hx.injOn]

/-- The loss of the pairs of ordered candidates about which the two kinds disagree. -/
theorem sum_disagree {N : ℕ} (ℓ : ℝ → ℝ) (k : ℕ) (c : Fin N → E) {v w : E}
    (hv : ∀ i j, Prefers v (c i) (c j) ↔ i < j) (hw : ∀ i j, Prefers w (c i) (c j) ↔ j < i)
    (f : E → ℝ) :
    (k + 1) * voterLoss ℓ c v f + k * voterLoss ℓ c w f =
      pairSum (pairLoss ℓ k) fun i ↦ f (c i) := by
  unfold voterLoss pairSum pairLoss
  simp only [hv, hw]
  rw [sum_comm (f := fun α β ↦ if β < α then ℓ (f (c α) - f (c β)) else 0), mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [neg_sub]
  · ring

/-- The difference of the losses of `f` and `g` for one voter, when there are `N` candidates of the
first and `m` of the second group and the losses of all pairs are between `A` and `A + D`. -/
theorem voterLoss_sum_le {N m : ℕ} {ℓ : ℝ → ℝ} (c : Fin N → E) (P : Fin m → E) (v : E)
    (f g : E → ℝ) {A D : ℝ} (hD : 0 ≤ D) (hf : ∀ t, A ≤ ℓ t)
    (hg : ∀ α β : Fin N ⊕ Fin m,
      ℓ (g (Sum.elim c P α) - g (Sum.elim c P β)) ≤ A + D) :
    voterLoss ℓ c v f - voterLoss ℓ c v g ≤
      voterLoss ℓ (Sum.elim c P) v f - voterLoss ℓ (Sum.elim c P) v g + (2 * m * N + m * m) * D := by
  set x := Sum.elim c P
  set T : (E → ℝ) → Fin N ⊕ Fin m → Fin N ⊕ Fin m → ℝ := fun f α β ↦
    if Prefers v (x α) (x β) then ℓ (f (x α) - f (x β)) else 0
  have hT : ∀ α β, T g α β - T f α β ≤ D := by
    intro α β
    simp only [T]
    split_ifs
    · linarith [hf (f (x α) - f (x β)), hg α β]
    · simpa using hD
  have hsplit : ∀ f, voterLoss ℓ x v f = voterLoss ℓ c v f +
      (∑ i, ∑ j, T f (.inl i) (.inr j) + ∑ i, ∑ j, T f (.inr i) (.inl j) +
        ∑ i, ∑ j, T f (.inr i) (.inr j)) := by
    intro f
    have e1 : voterLoss ℓ x v f = ∑ α, ∑ β, T f α β := rfl
    have e2 : voterLoss ℓ c v f = ∑ i, ∑ j, T f (.inl i) (.inl j) := rfl
    rw [e1, e2, Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type, sum_add_distrib]
    ring
  have hb : ∀ {a b : ℕ} (s : Fin a → Fin N ⊕ Fin m) (t : Fin b → Fin N ⊕ Fin m),
      ∑ i, ∑ j, T g (s i) (t j) - ∑ i, ∑ j, T f (s i) (t j) ≤ a * b * D := by
    intro a b s t
    simp only [← sum_sub_distrib]
    calc ∑ i, ∑ j, (T g (s i) (t j) - T f (s i) (t j)) ≤ ∑ _i : Fin a, ∑ _j : Fin b, D :=
          sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hT _ _
      _ = _ := by simp; ring
  rw [hsplit f, hsplit g]
  have b1 := hb (Sum.inl : Fin N → Fin N ⊕ Fin m) (Sum.inr : Fin m → Fin N ⊕ Fin m)
  have b2 := hb (Sum.inr : Fin m → Fin N ⊕ Fin m) (Sum.inl : Fin N → Fin N ⊕ Fin m)
  have b3 := hb (Sum.inr : Fin m → Fin N ⊕ Fin m) (Sum.inr : Fin m → Fin N ⊕ Fin m)
  linarith

/-- No voter is indifferent if neither kind is. -/
theorem strictPreferences_twoKinds {ι : Type*} [Fintype ι] {x : ι → E} (k : ℕ) {v w : E}
    (hv : ∀ α β, α ≠ β → Prefers v (x α) (x β) ∨ Prefers v (x β) (x α))
    (hw : ∀ α β, α ≠ β → Prefers w (x α) (x β) ∨ Prefers w (x β) (x α)) :
    StrictPreferences (univ.image x) (twoKinds k v w) := by
  intro i a ha b hb hab
  obtain ⟨α, -, rfl⟩ := mem_image.mp ha
  obtain ⟨β, -, rfl⟩ := mem_image.mp hb
  have hαβ : α ≠ β := fun h ↦ hab (by rw [h])
  unfold twoKinds
  split_ifs
  · exact hv α β hαβ
  · exact hw α β hαβ

/-- The strict majority order is the order of the larger group. -/
theorem majorityIsLinear_twoKinds (C : Finset E) (k : ℕ) {v w : E}
    (hv : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Prefers v a b ∨ Prefers v b a) :
    MajorityIsLinear C (twoKinds k v w) := by
  have hinj : Function.Injective fun a : C ↦ ⟪v, (a : E)⟫ := by
    intro a b hab
    by_contra hne
    rcases hv a a.2 b b.2 (fun h ↦ hne (Subtype.ext h)) with h | h
    · exact absurd hab h.ne
    · exact absurd hab h.ne'
  refine ⟨LinearOrder.lift' _ hinj, fun a b ↦ ?_⟩
  change Prefers v a b ↔ _
  have hsub1 : ∀ {p : Fin (2 * k + 1) → Prop},
      (∀ i : Fin (2 * k + 1), (i : ℕ) < k + 1 → p i) → k + 1 ≤ #{i | p i} := fun {p} h ↦ by
    refine (card_first k).ge.trans (card_le_card fun i hi ↦ ?_)
    simpa using h i (by simpa using hi)
  constructor
  · intro h
    have := @hsub1 (fun i ↦ Prefers (twoKinds k v w i) a b) (fun i hi ↦ by
      simp only [twoKinds, hi, ite_true]; exact h)
    omega
  · intro h
    by_contra hn
    have : #{i | Prefers (twoKinds k v w i) (a : E) b} ≤ k := by
      refine (card_le_card fun i hi ↦ ?_).trans_eq (card_second k)
      simp only [mem_filter_univ] at hi ⊢
      intro hi'
      simp only [twoKinds, hi', ite_true] at hi
      exact hn hi
    omega

end UnanimousPreferences
