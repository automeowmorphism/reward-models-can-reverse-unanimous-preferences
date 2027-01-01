module

public import Mathlib

/-!
# Loss-based reward training and unanimous preferences

Hollender and Kraiczy, “Enforcing Axioms for AI Alignment under Loss-Based Rules”,
arXiv 2611.13369, show that a reward function trained by minimising a convex loss can reverse a
preference that all voters share. Their examples are for polynomials of bounded degree and for ReLU
networks with one hidden layer and bounded weights. They conjecture the same for networks of every
fixed depth and width and for transformers of fixed architecture, with suitable parameter bounds.

Candidates are embedding vectors. Each voter ranks the candidates by their inner
products with the voter's vector. A reward function is fitted to these comparisons
by minimising a sum of losses over voters and ordered pairs of candidates.

This file contains the definitions and the statements only; each `sorry` stands for a proof.
-/

@[expose] public section

noncomputable section

open scoped Classical RealInnerProductSpace

universe u

namespace UnanimousPreferences

/-- The space of candidate embeddings and voter vectors in dimension `d`. -/
abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : ℕ}

/-- `Prefers v a b` means that voter `v` strictly prefers `b` to `a`. -/
def Prefers (v a b : E) : Prop :=
  ⟪v, a⟫ < ⟪v, b⟫

/-- Every voter strictly prefers `b` to `a`. This always holds if there are no voters. -/
def AllPrefer (V : Fin M → E) (a b : E) : Prop :=
  ∀ i, Prefers (V i) a b

/-- The reward strictly reverses a comparison on which all voters agree. -/
def ReversesUnanimousPair (C : Finset E) (V : Fin M → E) (f : E → ℝ) : Prop :=
  ∃ a ∈ C, ∃ b ∈ C, AllPrefer V a b ∧ f b < f a

/-- No voter is indifferent between two distinct candidates. -/
def StrictPreferences (C : Finset E) (V : Fin M → E) : Prop :=
  ∀ i, ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Prefers (V i) a b ∨ Prefers (V i) b a

/-- Some linear order on the candidates has `a < b` exactly if more than half of the voters
prefer `b` to `a`. -/
def MajorityIsLinear (C : Finset E) (V : Fin M → E) : Prop :=
  ∃ order : LinearOrder C, ∀ a b : C, order.lt a b ↔
    M < 2 * (Finset.univ.filter (fun i ↦ Prefers (V i) a b)).card

/-- The sum of `ℓ (f a - f b)` over all voters and all pairs of candidates `a, b` such that the
voter strictly prefers `b` to `a`. -/
def loss (ℓ : ℝ → ℝ) (C : Finset E) (V : Fin M → E) (f : E → ℝ) : ℝ :=
  ∑ i : Fin M,
    ∑ p ∈ (C.product C).filter (fun p ↦ Prefers (V i) p.1 p.2),
      ℓ (f p.1 - f p.2)

/-- The assumptions on the loss for the results without a weight bound. -/
structure LossAssumptions (ℓ : ℝ → ℝ) : Prop where
  strictlyConvex : StrictConvexOn ℝ Set.univ ℓ
  boundedBelow : BddBelow (Set.range ℓ)
  differentiable : Differentiable ℝ ℓ
  positiveSlope : 0 < deriv ℓ 0

/-- Every reward in `F` with a loss within `δ` of the infimum over `F` reverses a unanimous pair,
which may depend on the reward. The infimum need not be attained. If no reward is that close, for
example because `F` is empty or `δ` is negative, this holds trivially. -/
def ForcesReversal (ℓ : ℝ → ℝ) (C : Finset E) (V : Fin M → E)
    (F : Set (E → ℝ)) (δ : ℝ) : Prop :=
  ∀ f ∈ F,
    (∀ h ∈ F, loss ℓ C V f ≤ loss ℓ C V h + δ) →
    ReversesUnanimousPair C V f

/-- There are four candidates and one voter, who ranks them strictly, such that some reward in `F`
minimises the loss, and all minimisers reverse the same preference of the voter. So does every
reward whose loss is close enough to the minimum. -/
def FourCandidateExample (ℓ : ℝ → ℝ) (F : Set (E → ℝ)) : Prop :=
  ∃ (C : Finset E) (v : E),
    C.card = 4 ∧ StrictPreferences C ![v] ∧
    ∃ f ∈ F, (∀ h ∈ F, loss ℓ C ![v] f ≤ loss ℓ C ![v] h) ∧
      ∃ a ∈ C, ∃ b ∈ C, Prefers v a b ∧
        ∃ η > (0 : ℝ), ∀ h ∈ F,
          loss ℓ C ![v] h ≤ loss ℓ C ![v] f + η → h b < h a

/-- A family of rewards with a compact parameter space, jointly continuous in the parameter and the
candidate `x ∈ X`, that contains a reward `f θ₀` which is not constant on `X`. There are four
candidates in `X`, a voter with the order `a, b, y, x`, from worst to best, and an `η > 0` such that
every reward in the family whose loss is at most the loss of `f θ₀` plus `η` puts `y` above `x`. -/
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
        f θ x < f θ y := by
  sorry

/-! ## ReLU networks -/

/-- An affine map from `m` input coordinates to `n` output coordinates. -/
structure AffineLayer (m n : ℕ) where
  weight : Fin n → Fin m → ℝ
  bias : Fin n → ℝ

/-- The function `x ↦ weight x + bias`. -/
def AffineLayer.eval {m n : ℕ} (A : AffineLayer m n)
    (x : Fin m → ℝ) : Fin n → ℝ :=
  fun i ↦ (∑ j, A.weight i j * x j) + A.bias i

/-- All weights and biases lie in `[-W, W]`. -/
def AffineLayer.Bounded {m n : ℕ} (A : AffineLayer m n) (W : ℝ) : Prop :=
  (∀ i j, |A.weight i j| ≤ W) ∧ ∀ i, |A.bias i| ≤ W

/-- The layer followed by `max 0` in every coordinate. -/
def AffineLayer.relu {m n : ℕ} (A : AffineLayer m n)
    (x : Fin m → ℝ) : Fin n → ℝ :=
  fun i ↦ max 0 (A.eval x i)

/-- The parameters of `L` hidden layers of width `w` and an affine output. -/
structure ReLUNet (d : ℕ) (L w : ℕ+) where
  first : AffineLayer d w
  hidden : Fin ((L : ℕ) - 1) → AffineLayer w w
  output : AffineLayer w 1

/-- Apply the hidden layers in their order, each followed by ReLU, and then the affine output. -/
def ReLUNet.reward {d : ℕ} {L w : ℕ+} (N : ReLUNet d L w)
    (x : Point d) : ℝ :=
  let z := N.first.relu (fun i ↦ x i)
  let h := (List.ofFn N.hidden).foldl (fun u A ↦ A.relu u) z
  N.output.eval h 0

/-- Every weight and bias, including those of the output, lies in `[-W, W]`. -/
def ReLUNet.Bounded {d : ℕ} {L w : ℕ+} (N : ReLUNet d L w) (W : ℝ) : Prop :=
  N.first.Bounded W ∧ (∀ i, (N.hidden i).Bounded W) ∧ N.output.Bounded W

/-- The rewards represented by ReLU networks with parameter bound `W`. -/
def boundedReLU (d : ℕ) (L w : ℕ+) (W : ℝ) : Set (Point d → ℝ) :=
  {f | ∃ N : ReLUNet d L w, N.Bounded W ∧ f = N.reward}

/-- ReLU networks of fixed depth and width: for every weight bound `W > 0` there are four candidates
and one voter such that all rewards close to the minimal loss reverse the same preference of the
voter. -/
theorem bounded_relu_four_candidates
    {d : ℕ} (hd : 2 ≤ d) (L w : ℕ+)
    {W : ℝ} (hW : 0 < W)
    {ℓ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ℓ)
    (hslope : 0 < deriv ℓ 0) :
    FourCandidateExample ℓ (boundedReLU d L w W) := by
  sorry

/-! ## Transformers -/

/-- The fixed sizes of the transformer blocks. -/
structure TransformerShape where
  blocks : ℕ+
  heads : ℕ+
  keyDim : ℕ+
  valueDim : ℕ+
  mlpWidth : ℕ+

/-- An affine layer with all its weights and biases in `[-W, W]`. -/
abbrev BoundedLayer (m n : ℕ) (W : ℝ) :=
  {A : AffineLayer m n // A.Bounded W}

/-- The learned gain and offset of a layer normalisation. -/
structure LayerNorm (p : ℕ) (W : ℝ) where
  gain : Fin p → Set.Icc (-W) W
  offset : Fin p → Set.Icc (-W) W

variable {n p : ℕ} {s : TransformerShape} {W : ℝ}

/-- Subtract the mean of the coordinates of one token, divide by the square root of their variance
plus `ε`, then apply gain and offset. -/
def LayerNorm.eval (N : LayerNorm p W) (ε : ℝ)
    (z : Fin p → ℝ) : Fin p → ℝ :=
  let mean := (∑ j, z j) / (p : ℝ)
  let variance := (∑ j, (z j - mean) ^ 2) / (p : ℝ)
  fun j ↦ (N.gain j).val * ((z j - mean) / Real.sqrt (variance + ε)) +
    (N.offset j).val

/-- One attention head, with its part of the output projection. -/
structure AttentionHead (p : ℕ) (s : TransformerShape) (W : ℝ) where
  query : BoundedLayer p s.keyDim W
  key : BoundedLayer p s.keyDim W
  value : BoundedLayer p s.valueDim W
  project : Fin p → Fin s.valueDim → Set.Icc (-W) W

/-- Scaled dot-product attention with a softmax over all token positions. -/
def AttentionHead.eval (H : AttentionHead p s W)
    (z : Fin n → Fin p → ℝ) (i : Fin n) : Fin p → ℝ :=
  let q := H.query.val.eval (z i)
  let score (j : Fin n) := (∑ r, q r * H.key.val.eval (z j) r) / Real.sqrt (s.keyDim : ℕ)
  let α (j : Fin n) := Real.exp (score j) / ∑ l, Real.exp (score l)
  let v (r : Fin s.valueDim) := ∑ j, α j * H.value.val.eval (z j) r
  fun k ↦ ∑ r, (H.project k r).val * v r

/-- Multi-head attention with an output bias, and an MLP with one hidden layer that acts on each
token. -/
structure TransformerBlock (p : ℕ) (s : TransformerShape) (W : ℝ) where
  attentionNorm : LayerNorm p W
  head : Fin s.heads → AttentionHead p s W
  attentionBias : Fin p → Set.Icc (-W) W
  mlpNorm : LayerNorm p W
  expand : BoundedLayer p s.mlpWidth W
  contract : BoundedLayer s.mlpWidth p W

/-- Add the outputs of the attention heads and a bias to the input. Then normalise again, apply the
MLP to each token, and add its output. -/
def TransformerBlock.eval (B : TransformerBlock p s W)
    (ε : ℝ) (σ : ℝ → ℝ) (x : Fin n → Fin p → ℝ) : Fin n → Fin p → ℝ :=
  let z (i : Fin n) := B.attentionNorm.eval ε (x i)
  let y (i : Fin n) : Fin p → ℝ :=
    x i + (∑ a, (B.head a).eval z i) + (fun j ↦ (B.attentionBias j).val)
  fun i ↦
    let h := B.expand.val.eval (B.mlpNorm.eval ε (y i))
    y i + B.contract.val.eval (fun j ↦ σ (h j))

/-- The bounded parameters of the blocks, final normalisation and linear read-out. -/
structure Transformer (p : ℕ) (s : TransformerShape) (W : ℝ) where
  block : Fin s.blocks → TransformerBlock p s W
  finalNorm : LayerNorm p W
  readout : Fin p → Set.Icc (-W) W

/-- The input is the list of the frozen embeddings of `n` tokens in `ℝ^p`. Apply the blocks in their
order, normalise the last token and take a linear read-out. -/
def Transformer.reward (T : Transformer p s W)
    (hn : 0 < n) (ε : ℝ) (σ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin p)) : ℝ :=
  let tokens : Fin n → Fin p → ℝ := fun i j ↦ x (i, j)
  let states := (List.ofFn T.block).foldl (fun z B ↦ B.eval ε σ z) tokens
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let y := T.finalNorm.eval ε (states last)
  ∑ j, (T.readout j).val * y j

/-- Transformers of fixed architecture, with at least two coordinates per token and any continuous
activation `σ` in the MLP: for every weight bound `W > 0` there are four candidates and one voter
such that all rewards close to the minimal loss reverse the same preference of the voter. The
attention has no causal mask. -/
theorem bounded_transformer_four_candidates
    (hn : 0 < n) (hp : 2 ≤ p) (shape : TransformerShape)
    {ε : ℝ} (hε : 0 < ε) (σ : ℝ → ℝ) (hσ : Continuous σ)
    (hW : 0 < W)
    {ℓ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ℓ)
    (hslope : 0 < deriv ℓ 0) :
    FourCandidateExample ℓ
      (Set.range (fun T : Transformer p shape W ↦ T.reward hn ε σ)) := by
  sorry

/-! ## References on a segment -/

/-- The sets `{x ∈ I | f x - g x > c}`, for `f ∈ F` and `c ∈ ℝ`, have finite
Vapnik–Chervonenkis dimension: for some `m`, every set `A` of `m` points of `I` has a subset `B`
that none of them cuts out. -/
def FiniteThresholdDimension (I : Set E) (F : Set (E → ℝ)) (g : E → ℝ) : Prop :=
  ∃ m : ℕ, ∀ A : Finset E, A.card = m → (A : Set E) ⊆ I →
    ∃ B ⊆ A, ∀ f ∈ F, ∀ c : ℝ, A.filter (fun x ↦ f x - g x > c) ≠ B

/-- A member `g` of the family `F` that is continuous on `X` and strictly monotone on a segment in
`X`, from `a` to a different point `b`, such that on this segment the comparisons with `g` have
finite dimension. -/
structure IsReference (X : Set E) (F : Set (E → ℝ)) (g : E → ℝ) (a b : E) : Prop where
  mem : g ∈ F
  continuousOn : ContinuousOn g X
  ne : a ≠ b
  segment_subset : segment ℝ a b ⊆ X
  monotone : StrictMonoOn (fun t : ℝ ↦ g ((1 - t) • a + t • b)) (Set.Icc 0 1) ∨
    StrictAntiOn (fun t : ℝ ↦ g ((1 - t) • a + t • b)) (Set.Icc 0 1)
  dimension : FiniteThresholdDimension (segment ℝ a b) F g

/-- If `g` is a reference for `F`, there are finitely many candidates in `X` and an odd number of
voters, with strict preferences and a linear majority order, such that every reward in `F` with a
loss at most the loss of `g` plus `1` reverses a unanimous pair. Three voters are enough if the
range of `g` on the segment is larger than a number `S` that depends only on `ℓ`. -/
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
  sorry

/-- ReLU networks of fixed depth and width: one example with three voters works for all weight
bounds `W ≥ W₀` at the same time, and also without a bound on the weights. In each of these classes,
every reward with a loss within `1` of the infimum reverses a unanimous pair. -/
theorem relu_three_voters_all_bounds
    {d : ℕ} (hd : 2 ≤ d) (L w : ℕ+)
    {W₀ : ℝ} (hW₀ : 0 < W₀)
    {ℓ : ℝ → ℝ} (hℓ : LossAssumptions ℓ) :
    ∃ (C : Finset (Point d)) (V : Fin 3 → Point d),
      2 ≤ C.card ∧ StrictPreferences C V ∧ MajorityIsLinear C V ∧
      (∀ W : ℝ, W₀ ≤ W → ForcesReversal ℓ C V (boundedReLU d L w W) 1) ∧
      ForcesReversal ℓ C V
        (Set.range (fun N : ReLUNet d L w ↦ N.reward)) 1 := by
  sorry

/-! ## A bounded analytic activation -/

/-- A network with one hidden unit and the activation `s ↦ ρ sin (exp s)`. -/
def sineExpReward {d : ℕ} (ρ : ℝ) (u : Point d) (t : ℝ)
    (x : Point d) : ℝ :=
  ρ * Real.sin (Real.exp (⟪u, x⟫ + t))

/-- Some condition on the family is needed. Let `ℓ` be continuous and strictly increasing on `[-2ρ,
2ρ]`; the loss assumptions imply this for small `ρ`. For all candidates and at least one voter there
are networks of this kind that respect every unanimous preference and have losses as close to the
infimum as we like. -/
theorem sine_exp_respects_unanimity
    {ℓ : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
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
  sorry

end UnanimousPreferences
