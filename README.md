# Shafarevich Bounds for Curves, Abelian Varieties, and Shimura Varieties Are Subexponential and Norm-Free

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v4  
**Permanent record:** https://mathpreprints.org/BDPMP.IHTHQ  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25570620  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25155114  
**Hexagon:** https://hexagonmath.org/2612.01683  

## Summary

We prove norm-free subexponential Shafarevich bounds for all neat pure Shimura varieties and classical polarized moduli spaces, holding simultaneously across all bounded-degree extensions unramified outside a finite prime set S. For fixed base field, genus or dimension, degree bound, and epsilon > 0, the geometric isomorphism classes of principally polarized abelian varieties, curves (g >= 2), primitively polarized K3/hyperkahler varieties (in a fixed polarized spread), or smooth cubic fourfolds with good reduction outside S number at most C exp(epsilon |S|), independent of prime norms. Over Q (2, 3 in S, s = |S|), unrestricted elliptic curves satisfy the sharp two-term asymptotic N_Q(S) = 2*6^s + 2*4^s + O_epsilon((2 e^epsilon)^s): asymptotically 100% have j = 0 with optimal error base 2. Conversely, without Vojta input, arbitrarily large prime sets admit at least exp(|S|^beta) curves and abelian varieties in every genus (beta < 2 - sqrt(2)). Building on OpenAI's December 2026 bounded-degree truncated Vojta inequality, we combine simple-monodromy rigidity, unmarked-interior fiber powers, and support compression.

## Repository Contents

- `paper/subexponential_norm_free_shafarevich_bounds_v4.pdf` — Frozen `v4` manuscript PDF (30 pages).
- `paper/subexponential_norm_free_shafarevich_bounds_v4.tex` — Public LaTeX source for `v4`.
- Lean 4 companion at tag [`v2.01`](https://github.com/david44hello/paper_subexponential-norm-free-shafarevich-bounds/tree/v2.01/lean) (Apache License 2.0).
- Earlier releases: tags [`v1.05`](https://github.com/david44hello/paper_subexponential-norm-free-shafarevich-bounds/tree/v1.05), [`v2.01`](https://github.com/david44hello/paper_subexponential-norm-free-shafarevich-bounds/tree/v2.01), [`v3`](https://github.com/david44hello/paper_subexponential-norm-free-shafarevich-bounds/tree/v3).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_subexponential-norm-free-shafarevich-bounds/tree/v2.01/lean (checked with `lake comparator` using `nanoda` 0.4.32; registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000059&version=1 ). All 1 checked statements (the combined Section 6 Step E engine comprising finite-pool support compression of Lemma 6.1, compositum root-discriminant and truncated-contact bounds of Lemma 6.3, universal longest-proper-slice descent of Lemma 6.4, and finite-set height-trapping descent in Section 6.4) are proved from Serre's tame-and-wild local different inequality and the unformalized combined outside-Z_n height inequality of Section 6.4 of this paper, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Additional supporting Lean declarations at tag v2.01 outside this single compared theorem, full Theorems 1.1, 1.2, and 1.5, Corollary 1.4, Propositions 2.4, 2.5, and 7.2, Steps A–D, Lemma 6.2, the truncated Vojta inequality of OpenAI, December 2026, Northcott finiteness, and the geometric identifications of Sections 2–7 are not formalized as stated.

## Rights

- Manuscript (`main`): Copyright © Dave Goel 2026–now. All rights reserved.
- Formal verification code (tag `v2.01`): Licensed under the Apache License, Version 2.0 (see `LICENSE` at tag `v2.01`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_subexponential-norm-free-shafarevich-bounds/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_subexponential-norm-free-shafarevich-bounds/blob/main/timestamps/v3/SHA256SUMS.txt) (27 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 13:27:50 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980933** (`2026-12-20 13:53:16 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_subexponential-norm-free-shafarevich-bounds/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_subexponential-norm-free-shafarevich-bounds/blob/main/timestamps/v4/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 15:30:47 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981322** (`2026-12-23 15:39:55 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
