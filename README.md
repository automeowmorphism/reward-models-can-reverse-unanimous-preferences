# Loss-based reward training and unanimous preferences

[Paper](paper.pdf) · [Lean statements](UnanimityChallenge.lean) · [Lean proof](Unanimity)

> This is an experiment with AI, mostly for learning. AI wrote the statements and proofs.

**Problem** ([Hollender and Kraiczy, 2026](https://arxiv.org/abs/2611.13369), Section 6): a reward model is trained on comparisons by several voters, by minimising a convex loss. Can the trained model give *a* a higher reward than *b* although every voter prefers *b*? They show that this happens for polynomials of bounded degree, and for ReLU networks with one hidden layer and some bound on the weights. They conjecture the same for every fixed depth and width and for transformers, with suitable bounds.

**Answer:** yes, for ReLU networks and for the transformers defined in the paper, for every positive bound on the weights, with four candidates and one voter. For ReLU networks the reversals remain without a bound: one example with three voters works for all bounds from any chosen W₀ > 0 up, for unbounded weights, and for every network whose loss is within 1 of the infimum.

## Details

- **Candidates are free points:** we choose them in the space of embedding vectors, of dimension at least 2. This says nothing about a given set of texts, or how often reversals occur in practice. The examples depend on the architecture and the loss, and those with three voters can have very many candidates.
- **The loss:** for the example with four candidates it only has to be convex with positive derivative at 0. For the one with three voters it is also strictly convex, differentiable and bounded below.
- **General theorem:** without a bound, the proof needs one suitable reward in the family and a finite VC dimension on a segment. An example with the activation sin(eᵗ) shows that some condition is needed.
- **Known before:** Hollender and Kraiczy also have a one-voter example in which minimising the loss over linear rewards of norm 1 reverses a preference. For polynomials they need no bound. We found no earlier proof of the conjecture, but may have missed one.
- **In Lean:** Theorems A to D, with nothing assumed beyond Lean's standard axioms. Theorems E (many transformers without a bound) and F (a positive fraction of all pairs is reversed) are proved only on paper.
- **Written by:** GPT-6.3 Astra and Claude Opus 5.6. Not peer reviewed.

## Checking the Lean proof

[`UnanimityChallenge.lean`](UnanimityChallenge.lean) holds only the definitions and the statements, so that is the file to read. To build the proof:

    lake exe cache get
    lake build

To check that the proof matches the challenge file and uses only the standard axioms (needs `bubblewrap`):

    lake comparator --config comparator.json

If you're working on this problem, know of earlier work, or spot an error, please open an issue. Released under the [Apache 2.0 licence](LICENSE).
