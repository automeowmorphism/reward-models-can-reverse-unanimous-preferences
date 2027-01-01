module

public import Unanimity.ReLU

/-!
# Transformers with bounded weights
-/

@[expose] public section

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1000

open scoped Classical RealInnerProductSpace Topology
open Set Filter

namespace UnanimousPreferences

variable {n p : ℕ} {s : TransformerShape} {W ε : ℝ} {X : Type*} [TopologicalSpace X]

/-- The layer with the given parameters, with its bound. -/
def LayerCube.toBounded {m n : ℕ} (A : LayerCube m n W) : BoundedLayer m n W :=
  ⟨A.toLayer, A.bounded⟩

/-- The parameters of a layer normalisation. -/
abbrev NormCube (p : ℕ) (W : ℝ) := (Fin p → Icc (-W) W) × (Fin p → Icc (-W) W)

/-- The layer normalisation with the given parameters. -/
def NormCube.toNorm (N : NormCube p W) : LayerNorm p W := ⟨N.1, N.2⟩

/-- The parameters of an attention head. -/
abbrev HeadCube (p : ℕ) (s : TransformerShape) (W : ℝ) :=
  LayerCube p s.keyDim W × LayerCube p s.keyDim W × LayerCube p s.valueDim W ×
    (Fin p → Fin s.valueDim → Icc (-W) W)

/-- The attention head with the given parameters. -/
def HeadCube.toHead (H : HeadCube p s W) : AttentionHead p s W :=
  ⟨H.1.toBounded, H.2.1.toBounded, H.2.2.1.toBounded, H.2.2.2⟩

/-- The parameters of a block. -/
abbrev BlockCube (p : ℕ) (s : TransformerShape) (W : ℝ) :=
  NormCube p W × (Fin s.heads → HeadCube p s W) × (Fin p → Icc (-W) W) × NormCube p W ×
    LayerCube p s.mlpWidth W × LayerCube s.mlpWidth p W

/-- The block with the given parameters. -/
def BlockCube.toBlock (B : BlockCube p s W) : TransformerBlock p s W :=
  ⟨B.1.toNorm, fun a ↦ (B.2.1 a).toHead, B.2.2.1, B.2.2.2.1.toNorm, B.2.2.2.2.1.toBounded,
    B.2.2.2.2.2.toBounded⟩

/-- The parameters of a transformer. -/
abbrev TransformerCube (p : ℕ) (s : TransformerShape) (W : ℝ) :=
  (Fin s.blocks → BlockCube p s W) × NormCube p W × (Fin p → Icc (-W) W)

/-- The transformer with the given parameters. -/
def TransformerCube.toTransformer (T : TransformerCube p s W) : Transformer p s W :=
  ⟨fun i ↦ (T.1 i).toBlock, T.2.1.toNorm, T.2.2⟩

theorem toBounded_surjective {m n : ℕ} :
    Function.Surjective (LayerCube.toBounded : LayerCube m n W → BoundedLayer m n W) :=
  fun A ↦ (exists_toLayer A.2).imp fun _ h ↦ Subtype.ext h

theorem toHead_surjective :
    Function.Surjective (HeadCube.toHead : HeadCube p s W → AttentionHead p s W) := by
  rintro ⟨q, k, v, o⟩
  obtain ⟨q, rfl⟩ := toBounded_surjective q
  obtain ⟨k, rfl⟩ := toBounded_surjective k
  obtain ⟨v, rfl⟩ := toBounded_surjective v
  exact ⟨(q, k, v, o), rfl⟩

theorem toBlock_surjective :
    Function.Surjective (BlockCube.toBlock : BlockCube p s W → TransformerBlock p s W) := by
  rintro ⟨N₁, H, b, N₂, A₁, A₂⟩
  choose H' hH using fun a ↦ toHead_surjective (H a)
  obtain rfl : (fun a ↦ (H' a).toHead) = H := funext hH
  obtain ⟨A₁, rfl⟩ := toBounded_surjective A₁
  obtain ⟨A₂, rfl⟩ := toBounded_surjective A₂
  exact ⟨((N₁.1, N₁.2), H', b, (N₂.1, N₂.2), A₁, A₂), rfl⟩

theorem toTransformer_surjective :
    Function.Surjective (TransformerCube.toTransformer : TransformerCube p s W → _) := by
  rintro ⟨B, N, r⟩
  choose B' hB using fun a ↦ toBlock_surjective (B a)
  obtain rfl : (fun a ↦ (B' a).toBlock) = B := funext hB
  exact ⟨(B', (N.1, N.2), r), rfl⟩

theorem continuous_norm (hε : 0 < ε) {N : X → NormCube p W} {z : X → Fin p → ℝ}
    (hN : Continuous N) (hz : Continuous z) :
    Continuous fun x ↦ (N x).toNorm.eval ε (z x) := by
  unfold LayerNorm.eval NormCube.toNorm
  refine continuous_pi fun j ↦ ?_
  refine Continuous.add (Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop)
    fun x ↦ ?_)) (by fun_prop)
  have : 0 ≤ (∑ j, (z x j - (∑ j, z x j) / (p : ℝ)) ^ 2) / (p : ℝ) := by positivity
  exact (Real.sqrt_pos.mpr (by linarith)).ne'

theorem continuous_head {H : X → HeadCube p s W} {z : X → Fin n → Fin p → ℝ}
    (hH : Continuous H) (hz : Continuous z) (i : Fin n) :
    Continuous fun x ↦ (H x).toHead.eval (z x) i := by
  have hq : Continuous fun x ↦ (H x).1.toLayer.eval (z x i) :=
    continuous_layer (by fun_prop) (by fun_prop)
  have hk (j : Fin n) : Continuous fun x ↦ (H x).2.1.toLayer.eval (z x j) :=
    continuous_layer (by fun_prop) (by fun_prop)
  have hv (j : Fin n) : Continuous fun x ↦ (H x).2.2.1.toLayer.eval (z x j) :=
    continuous_layer (by fun_prop) (by fun_prop)
  have ho : Continuous fun x ↦ (H x).2.2.2 := by fun_prop
  have hscore (j : Fin n) : Continuous fun x ↦
      (∑ r, (H x).1.toLayer.eval (z x i) r * (H x).2.1.toLayer.eval (z x j) r) /
        Real.sqrt (s.keyDim : ℕ) :=
    (continuous_finsetSum _ fun r _ ↦ ((continuous_apply r).comp hq).mul
      ((continuous_apply r).comp (hk j))).div_const _
  have hα (j : Fin n) := (Real.continuous_exp.comp (hscore j)).div
    (continuous_finsetSum Finset.univ fun l _ ↦ Real.continuous_exp.comp (hscore l))
    fun x ↦ (Finset.sum_pos (fun l _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩).ne'
  refine continuous_pi fun k ↦ continuous_finsetSum _ fun r _ ↦ Continuous.mul ?_ ?_
  · exact continuous_subtypeVal.comp ((continuous_apply r).comp ((continuous_apply k).comp ho))
  · exact continuous_finsetSum _ fun j _ ↦ (hα j).mul ((continuous_apply r).comp (hv j))

theorem continuous_block (hε : 0 < ε) {σ : ℝ → ℝ} (hσ : Continuous σ) {B : X → BlockCube p s W}
    {z : X → Fin n → Fin p → ℝ} (hB : Continuous B) (hz : Continuous z) :
    Continuous fun x ↦ (B x).toBlock.eval ε σ (z x) := by
  have h1 : Continuous fun x ↦ fun i ↦ (B x).1.toNorm.eval ε (z x i) :=
    continuous_pi fun i ↦ continuous_norm hε (by fun_prop) (by fun_prop)
  have h2 (i : Fin n) (a : Fin s.heads) : Continuous fun x ↦
      ((B x).2.1 a).toHead.eval (fun i ↦ (B x).1.toNorm.eval ε (z x i)) i :=
    continuous_head (by fun_prop) h1 i
  have h3 (i : Fin n) : Continuous fun x ↦ z x i +
      (∑ a, ((B x).2.1 a).toHead.eval (fun i ↦ (B x).1.toNorm.eval ε (z x i)) i) +
        fun j ↦ ((B x).2.2.1 j).val :=
    (((continuous_apply i).comp hz).add (continuous_finsetSum _ fun a _ ↦ h2 i a)).add
      (by fun_prop)
  refine continuous_pi fun i ↦ (h3 i).add ?_
  have h4 := continuous_layer (A := fun x ↦ (B x).2.2.2.2.1) (by fun_prop)
    (continuous_norm hε (N := fun x ↦ (B x).2.2.2.1) (by fun_prop) (h3 i))
  exact continuous_layer (A := fun x ↦ (B x).2.2.2.2.2) (by fun_prop)
    (continuous_pi fun j ↦ hσ.comp ((continuous_apply j).comp h4))

theorem continuous_transformer (hn : 0 < n) (hε : 0 < ε) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous fun q : TransformerCube p s W × EuclideanSpace ℝ (Fin n × Fin p) ↦
      q.1.toTransformer.reward hn ε σ q.2 := by
  have h1 := continuous_foldl (fun (z : Fin n → Fin p → ℝ) (B : BlockCube p s W) ↦
      B.toBlock.eval ε σ z) (continuous_block hε hσ continuous_snd continuous_fst) s.blocks
    (fun q : TransformerCube p s W × EuclideanSpace ℝ (Fin n × Fin p) ↦ q.1.1)
    (fun q i j ↦ q.2 (i, j)) (by fun_prop) (by fun_prop)
  have h2 := continuous_norm hε
    (N := fun q : TransformerCube p s W × EuclideanSpace ℝ (Fin n × Fin p) ↦ q.1.2.1)
    (by fun_prop) ((continuous_apply (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n)).comp h1)
  have h3 : Continuous fun q : TransformerCube p s W × EuclideanSpace ℝ (Fin n × Fin p) ↦
    ∑ j, (q.1.2.2 j).val * _ := continuous_finsetSum _ fun j _ ↦
      (by fun_prop : Continuous fun q : TransformerCube p s W × EuclideanSpace ℝ (Fin n × Fin p) ↦
        (q.1.2.2 j).val).mul ((continuous_apply j).comp h2)
  refine h3.congr fun q ↦ ?_
  have h5 : (List.ofFn fun i ↦ (q.1.1 i).toBlock) = (List.ofFn q.1.1).map BlockCube.toBlock := by
    rw [List.map_ofFn]; rfl
  simp only [Transformer.reward, TransformerCube.toTransformer, h5, List.foldl_map,
    Function.comp_apply]

/-- With all weights zero, a block returns its input. -/
theorem zero_block_eval (B : TransformerBlock p s W) (σ : ℝ → ℝ)
    (h1 : ∀ a k r, ((B.head a).project k r).val = 0) (h2 : ∀ j, (B.attentionBias j).val = 0)
    (h3 : ∀ i j, B.contract.val.weight i j = 0) (h4 : ∀ i, B.contract.val.bias i = 0)
    (x : Fin n → Fin p → ℝ) : B.eval ε σ x = x := by
  funext i j
  simp [TransformerBlock.eval, AttentionHead.eval, AffineLayer.eval, h1, h2, h3, h4]

/-- Transformers of fixed architecture, with at least two coordinates per token and any continuous
activation `σ` in the MLP: for every weight bound `W > 0` there are four candidates and one voter
such that all rewards close to the minimal loss reverse the same preference of the voter. -/
theorem bounded_transformer_four_candidates
    (hn : 0 < n) (hp : 2 ≤ p) (shape : TransformerShape)
    {ε : ℝ} (hε : 0 < ε) (σ : ℝ → ℝ) (hσ : Continuous σ)
    (hW : 0 < W)
    {ℓ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ℓ)
    (hslope : 0 < deriv ℓ 0) :
    FourCandidateExample ℓ
      (Set.range (fun T : Transformer p shape W ↦ T.reward hn ε σ)) := by
  have hrange : Set.range (fun T : Transformer p shape W ↦ T.reward hn ε σ) =
      Set.range (fun T : TransformerCube p shape W ↦ T.toTransformer.reward hn ε σ) :=
    (toTransformer_surjective.range_comp
      (fun T : Transformer p shape W ↦ T.reward hn ε σ)).symm
  rw [hrange]
  -- all weights are zero, except the last gain and one weight of the read-out
  set o : Icc (-W) W := ⟨0, by linarith, hW.le⟩ with ho
  set w : Icc (-W) W := ⟨W, by linarith, le_rfl⟩ with hw
  have hp0 : 0 < p := by omega
  set T₀ : TransformerCube p shape W :=
    (fun _ ↦ ((fun _ ↦ o, fun _ ↦ o), fun _ ↦ ((fun _ _ ↦ o, fun _ ↦ o), (fun _ _ ↦ o, fun _ ↦ o),
      (fun _ _ ↦ o, fun _ ↦ o), fun _ _ ↦ o), fun _ ↦ o, (fun _ ↦ o, fun _ ↦ o),
      (fun _ _ ↦ o, fun _ ↦ o), (fun _ _ ↦ o, fun _ ↦ o)),
      (fun _ ↦ w, fun _ ↦ o), fun j ↦ if j = ⟨0, hp0⟩ then w else o) with hT₀
  set last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ with hlast
  have hfold : ∀ (l : List (TransformerBlock p shape W)) (x : Fin n → Fin p → ℝ),
      (∀ B ∈ l, ∀ x : Fin n → Fin p → ℝ, B.eval ε σ x = x) →
      l.foldl (fun z B ↦ B.eval ε σ z) x = x := by
    intro l
    induction l with
    | nil => intro x _; rfl
    | cons B l ih =>
      intro x h
      rw [List.foldl_cons, h B (by simp), ih x fun B hB ↦ h B (by simp [hB])]
  have hval : ∀ x : EuclideanSpace ℝ (Fin n × Fin p), T₀.toTransformer.reward hn ε σ x =
      W * (W * ((x (last, ⟨0, hp0⟩) - (∑ j, x (last, j)) / p) /
        Real.sqrt ((∑ j, (x (last, j) - (∑ j, x (last, j)) / p) ^ 2) / p + ε))) := by
    intro x
    simp only [Transformer.reward]
    rw [hfold _ _ fun B hB ↦ ?_]
    · rw [Finset.sum_eq_single ⟨0, hp0⟩]
      · simp [hT₀, TransformerCube.toTransformer, LayerNorm.eval, NormCube.toNorm, ho, hw, hlast]
      · intro j _ hj
        simp [hT₀, TransformerCube.toTransformer, hj, ho]
      · simp
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hB
      exact fun x ↦ zero_block_eval _ σ (fun _ _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun _ ↦ rfl) x
  refine fourCandidateExample ?_ (fun (T : TransformerCube p shape W) ↦
    T.toTransformer.reward hn ε σ) (continuous_transformer hn hε hσ) T₀
    ⟨0, EuclideanSpace.single (last, ⟨0, hp0⟩) 1, ?_⟩ hconv hslope
  · rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    nlinarith
  · simp only [hval]
    have hsum : ∑ j, (EuclideanSpace.single (last, (⟨0, hp0⟩ : Fin p)) (1 : ℝ) :
        EuclideanSpace ℝ (Fin n × Fin p)) (last, j) = 1 := by
      simp
    rw [hsum]
    have h1 : (0 : ℝ) < 1 - 1 / p := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    have h2 : ∀ u : ℝ, 0 ≤ u → 0 < Real.sqrt (u + ε) := fun u hu ↦ Real.sqrt_pos.mpr (by linarith)
    refine ne_of_lt ?_
    have h3 : (EuclideanSpace.single (last, (⟨0, hp0⟩ : Fin p)) (1 : ℝ) :
        EuclideanSpace ℝ (Fin n × Fin p)) (last, ⟨0, hp0⟩) = 1 := by simp
    rw [h3]
    simp only [PiLp.zero_apply, Finset.sum_const_zero, zero_div, sub_zero, mul_zero]
    have h4 := h2 _ (by positivity : (0:ℝ) ≤ (∑ j, ((EuclideanSpace.single (last, (⟨0, hp0⟩ : Fin p))
      (1 : ℝ) : EuclideanSpace ℝ (Fin n × Fin p)) (last, j) - 1 / p) ^ 2) / p)
    positivity

end UnanimousPreferences
