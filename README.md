# Rank and border rank of weighted two-by-two matrix multiplication over every field

**Joshua Nunley** · Research preprint · 18 December 2026 · v0.2.0

[Paper (PDF)](paper/paper.pdf) · [Readable text](paper/paper.md) · [Proof guide](paper/guide.md) · [Verification](VERIFY.md) · [Machine-readable results](metadata/results.json) · [Citation](CITATION.cff)

**All eight coefficients can vary independently and remain nonzero.** Every such two-by-two multiplication tensor has exact rank 7 and geometric border rank 7 over every field. The paper also classifies a larger family where three blocks are invertible and the fourth is arbitrary.

**AI disclosure.** OpenAI Codex contributed substantially to the mathematics, proofs, software, Lean formalization, manuscript and review. [Contribution details and limitations](AI_USE.md). Independent human review is outstanding.

## What the result covers

The general problem has four outputs $u_i^\top M_{ij}v_j$ with two-dimensional vectors. Move the exceptional block to position $(1,1)$. Compute the normalized corner $X=M_{00}M_{10}^{-1}M_{11}M_{01}^{-1}$.

| Normalized corner | Rank | Geometric border rank |
|---|---:|---:|
| Invertible | 7 | 7 |
| Rank one, nonzero trace | 6 | 6 |
| Rank one, trace zero | 7 | 6 |
| Zero | 6 | 5 |

The trace belongs to the normalized corner. The trace-zero example $(ae+bg,af+bh,ce+dg,ch)$ separates exact from limiting cost. An augmented tangency matrix proves the full-support lower bound in every characteristic. See [Bläser, Christandl and Zuiddam](https://arxiv.org/abs/1705.09652) for the earlier support result and [Doležálek and Michałek](https://arxiv.org/abs/2602.12762) for the starting flattening. This is a result about fixed small tensors. It gives no bound improvement for the matrix multiplication exponent.

## How to check it

Lean proves the classification, the exact and geometric border ranks for all nonzero weightings, and both support minima. The formal closure is defined by polynomial vanishing over the algebraic closure.

* [`Corner.classify`](lean/weighted-blocks/WLocate.lean)
* [`Corner.weighted_exact`, `Corner.support_seven`](lean/weighted-blocks/WResult.lean)
* [`Corner.rank192`, `Corner.lower`](lean/weighted-blocks/WSeven.lean)

For the closure convention read [WBase.lean](lean/weighted-blocks/WBase.lean). The test is transposed in Lean. The kernel calculation avoids a symbolic determinant expansion. Section 4 now counts the products that must carry a fixed subspace. The same test applies to three slices of any size. Run `bash scripts/verify.sh triple` for just the corrected slices, or see the [guide](paper/guide.md) for a worked example.

* [`Corner.saturated`](lean/weighted-blocks/WCollision.lean) forces termwise equations at equality.
* [`Corner.saturation_cost`](lean/weighted-blocks/WSeparate.lean) separates the two groups of products.
* [`Corner.three_obstruction`](lean/weighted-blocks/WThree.lean) excludes five for every correction over every field.

[Rebuild instructions](VERIFY.md) cover dependencies, commands and the [recorded Lean run](evidence/lean.log). Cite the [versioned preprint](https://github.com/joshnunley/weighted-matrix-multiplication-border-rank/blob/v0.2.0/paper/paper.pdf) and give the tag or commit when referring to proof code. No priority claim is implied.
