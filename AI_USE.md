# Contributions and use of AI

**Rank and border rank of weighted two-by-two matrix multiplication over every field**  
Research preprint by Joshua Nunley, version 0.1.0

Joshua Nunley directed the research program, selected priorities, requested formal verification and authorized release under his name. The mathematical and editorial work involved extensive use of OpenAI Codex. The AI contribution extended to the substance of the research.

## Work performed with AI

AI work included developing the augmented flattening and its characteristic-independent elimination, analyzing the singular corners, deriving and checking the fixed-pivot obstruction, and formalizing rank, geometric closure and the classification.

Codex also prepared the manuscript, checked references, selected proof files and prepared the scripts, metadata and repository. The release workflow used fresh-context Codex reviewers to read the package apart from its development conversation. These checks may share errors with the original model. They do not constitute independent peer review.

The release preparation used GPT-6 through OpenAI Codex. The complete model and version history of earlier sessions is unavailable. No claim is made that the named author has independently verified every argument, line of code or attribution.

## What to verify

Lean proves the classification, the exact and geometric border ranks for all nonzero weightings, and both support minima. The formal closure is defined by polynomial vanishing over the algebraic closure.

Lean checks formal statements relative to definitions and dependencies. Readers should compare those definitions with the intended mathematical question. Automation cannot certify novelty, bibliographic completeness or the absence of modeling mistakes. Please report corrections against a specific version and identify the relevant theorem or passage.

## Review record for v0.1.0

A fresh-context Codex reviewer examined the closure convention, case split and augmented matrix, including a separate symbolic reconstruction of the pivots and cofactors. This prompted clarifications of the positive dimensions in the general bound, the shared scalar in the readout construction, and the normal form required before perturbing a nilpotent corner. The review did not establish priority.

The release preparation included a clean compilation of 44 local Lean modules, with 90 printed axiom reports. See [the replay log](evidence/lean.log). This compilation was a separate step from the AI review.
