# Shafarevich Bounds for Curves, Abelian Varieties, and Shimura Varieties Are Subexponential and Norm-Free

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (First version: December 13, 2026; This version: December 20, 2026 UTC; mathematics unchanged since `v2`, Palomar registry link added)
**Preprint:** [Zenodo (latest version): 10.5281/zenodo.25155114](https://doi.org/10.5281/zenodo.25155114) | [Hexagon 2612.01683](https://hexagonmath.org/2612.01683)

## Summary

We prove norm-free subexponential Shafarevich bounds for all neat pure Shimura varieties and classical polarized moduli spaces, holding simultaneously across all bounded-degree extensions unramified outside a finite prime set S. For fixed base field, genus or dimension, degree bound, and epsilon > 0, the geometric isomorphism classes of principally polarized abelian varieties, curves (g >= 2), primitively polarized K3/hyperkahler varieties (in a fixed polarized spread), or smooth cubic fourfolds with good reduction outside S number at most C exp(epsilon |S|), independent of prime norms. Over Q (2, 3 in S, s = |S|), unrestricted elliptic curves satisfy the sharp two-term asymptotic N_Q(S) = 2*6^s + 2*4^s + O_epsilon((2 e^epsilon)^s): asymptotically 100% have j = 0 with optimal error base 2. Conversely, without Vojta input, arbitrarily large prime sets admit at least exp(|S|^beta) curves and abelian varieties in every genus (beta < 2 - sqrt(2)). Building on OpenAI's December 2026 bounded-degree truncated Vojta inequality, we combine simple-monodromy rigidity, unmarked-interior fiber powers, and support compression. Key deductions and supporting results are verified in Lean.

## Repository Contents

- `subexponential_norm_free_shafarevich_bounds_v3.pdf` — Manuscript (`v3`, 30 pages; MD5 `c3a77821a27e3f4c7ae2256023b83816`)
- `subexponential_norm_free_shafarevich_bounds_v3.tex` — Public LaTeX source (MD5 `8b056311a60ca25fbf2db93b97d34e9d`)
- `CITATION.cff` — Machine-readable citation metadata
- `SHA256SUMS` — SHA-256 checksums for tracked files on `main`

## Formal Verification Companion

Key deductions and supporting results are formalized in Lean 4 at the tagged companion [`tree/v2.01/lean`](https://github.com/david44hello/paper_subexponential-norm-free-shafarevich-bounds/tree/v2.01/lean) (Apache-2.0). The single theorem compared with `lake comparator` using `nanoda 0.4.32` and registered on Palomar at [`PALOMAR-2026-12-18-000059`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000059&version=1) (December 18, 2026) covers only the support-compression, Serre compositum, and slice-descent theorem; supporting declarations at `v2.01` remain separate from that single registered comparison.

## Rights

- Manuscript (`main`): Copyright © Dave Goel 2026–now. All rights reserved.
- Formal verification code (tag `v2.01`): Licensed under the Apache License, Version 2.0 (see `LICENSE` at tag `v2.01`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (27 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 13:27:50 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980933** (`2026-12-20 13:53:16 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
