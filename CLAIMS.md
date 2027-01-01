# What we claim (2026-12-31)

**Category 1, fully proved in Lean**, for Theorems A to D of the paper. Theorems E and F are proved only on paper (category 4) and are marked so wherever they appear.

| Result | Lean theorem in `UnanimityChallenge.lean` | Category |
|---|---|---|
| A: ReLU networks, one example with three voters for all bounds W ≥ W₀, for any chosen W₀ > 0, and for unbounded weights | `relu_three_voters_all_bounds` | 1 |
| B: ReLU networks of every fixed depth and width, every weight bound W > 0: four candidates, one voter | `bounded_relu_four_candidates` | 1 |
| B: the transformers defined in the paper, every fixed shape, every weight bound W > 0: four candidates, one voter | `bounded_transformer_four_candidates` | 1 |
| Lemma 2: rewards f(θ, x), continuous in both variables, θ in a compact space, one of them not constant, on an open connected subset of ℝᵈ, d ≥ 2: four candidates, one voter | `compact_family_reversal` | 1 |
| C: families with a reference reward (continuous, strictly monotone on a segment, finite dimension there), no weight bound | `reference_forces_reversal` | 1 |
| D: some condition on the family is needed: sin(eᵗ) | `sine_exp_respects_unanimity` | 1 |
| E: transformers without a weight bound, for ReLU, GELU, SiLU, logistic and tanh activations | none, on paper | 4 |
| F: a positive fraction of all pairs reversed | none, on paper | 4 |

Lean uses only its standard axioms (propext, Classical.choice, Quot.sound). Known theorems are taken from Mathlib and Tau Ceti, with their Lean proofs, so none is assumed.

## Is the question answered?

Yes, on its natural reading: ReLU networks of every fixed depth and width, and a standard form of transformers of every fixed shape, over embedding vectors, for every positive weight bound. The source does not fix the form of the transformers. Both axioms of the source fail: a pair on which all voters agree is reversed, and so the majority order is not returned either.

Conventions of the Lean statements:
- The candidates are free points of the space of embedding vectors, of dimension at least 2. In D any dimension is allowed.
- The transformers have no causal mask and no positional encoding, and at least two coordinates per token. Other forms follow from `compact_family_reversal` if the reward is continuous in weights and input and not constant.
- The losses: in B and Lemma 2, convex with positive derivative at 0. In A and C also strictly convex, differentiable and bounded below, as in the source. In D, continuous and strictly increasing on [−2ρ, 2ρ], which contains all differences of two scores.

## Credit

Hollender and Kraiczy proved the case of one hidden layer with a weight bound, and the case of polynomials of bounded degree without a bound. Their proof also places candidates at the best possible scores, for two groups of voters with opposite orders. Their paper contains a one-voter example in which minimising the loss over linear rewards of norm 1 reverses a preference, so the mechanism of the four-candidate example is not new.
