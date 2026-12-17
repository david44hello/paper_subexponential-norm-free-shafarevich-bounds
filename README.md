# Shafarevich Bounds for Curves, Abelian Varieties, and Shimura Varieties Are Subexponential and Norm-Free

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 13, 2026; This version: December 17, 2026)  
**Preprint:** [Zenodo (latest version): 10.5281/zenodo.25155114](https://doi.org/10.5281/zenodo.25155114) | [Hexagon 2612.01683](https://hexagonmath.org/2612.01683)

## Summary

We prove norm-free subexponential Shafarevich bounds for all neat pure Shimura varieties and classical polarized moduli spaces, holding simultaneously across all bounded-degree extensions unramified outside a finite prime set S. For fixed base field, genus or dimension, degree bound, and epsilon > 0, the geometric isomorphism classes of principally polarized abelian varieties, curves (g >= 2), primitively polarized K3/hyperkahler varieties (in a fixed polarized spread), or smooth cubic fourfolds with good reduction outside S number at most C exp(epsilon |S|), independent of prime norms. Over Q (2, 3 in S, s = |S|), unrestricted elliptic curves satisfy the sharp two-term asymptotic N_Q(S) = 2*6^s + 2*4^s + O_epsilon((2 e^epsilon)^s): asymptotically 100% have j = 0 with optimal error base 2. Conversely, without Vojta input, arbitrarily large prime sets admit at least exp(|S|^beta) curves and abelian varieties in every genus (beta < 2 - sqrt(2)). Building on OpenAI's December 2026 bounded-degree truncated Vojta inequality, we combine simple-monodromy rigidity, unmarked-interior fiber powers, and support compression. Elementary steps of the proofs are verified in Lean.

## Repository Contents

- `shafarevich_bounds_subexponential_norm_free_v2.pdf` — Manuscript (`v2`, 30 pages; MD5 `0c514c7ff34ef93a0794edb1e81c48fb`)
- `shafarevich_bounds_subexponential_norm_free_v2.tex` — Public LaTeX source (MD5 `6c4939ebc11b30f5e700f019ecc87b59`)
- `CITATION.cff` — Machine-readable citation metadata
- `SHA256SUMS` — SHA-256 checksums for tracked files on `main`

## Formal Verification Companion

Elementary steps of the proofs are formalized in Lean 4 at the tagged companion [`tree/v2.01/lean`](https://github.com/david44hello/paper_subexponential-norm-free-shafarevich-bounds/tree/v2.01/lean) (Apache-2.0). The main theorems are not proved end to end in Lean.

## Rights

- Manuscript (`main`): Copyright © Dave Goel 2026–now. All rights reserved.
- Formal verification code (tag `v2.01`): Licensed under the Apache License, Version 2.0 (see `LICENSE` at tag `v2.01`).
