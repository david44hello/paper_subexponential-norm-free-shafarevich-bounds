# Support compression, Serre compositum bounds, and Step E longest-proper-slice descent

The [single compared theorem](RegistryChallenge.lean) proves the unconditional Section 6 (Step E) combinatorial, arithmetic, and real-analytic engine of [*Shafarevich Bounds for Curves, Abelian Varieties, and Shimura Varieties Are Subexponential and Norm-Free*](https://doi.org/10.5281/zenodo.25155114). With zero custom interface structures and zero custom axioms, it proves Lemma 6.1 (finite-pool support compression), Lemma 6.3 (Serre tame-and-wild compositum root-discriminant bound Eq. (6.5) and separate truncated-contact bound Eq. (6.6)), Lemma 6.4 (universal longest-proper-slice descent), and the Section 6.4 Step E finite-set height-trapping and slice-descent deduction (Eqs. (6.7)–(6.8) and the finite height trap, exposing all-high tuple trapping in `Z_n` and a compressed partition `X_* = S_hi ∪ S_lo` with `S_hi` trapped inside a proper slice `W ⊂neq Y` obtained by the longest-prefix argument).

The [proof](RegistrySolution.lean) imports only Mathlib. The [guide](WHAT_TO_READ.md) explains the proof architecture and lists the [26 separate supporting declarations](CLAIM_MAP.tsv). The comparison excludes Steps A–D (canonical Shimura models, adjoint reduction, André normality, minimal Chow families, KSBA log-canonical models, fiber powers, and OpenAI's truncated Vojta inequality), Lemma 6.2, identifying `rootDiscSum` and `truncatedContactSum` with number-field `d(F)` and `N^{(1)}`, Zariski closedness and Chow degree bounds in Lemma 6.4, Northcott finiteness and Eq. (6.9), Theorems 1.1, 1.2, and 1.5, Corollary 1.4, and Proposition 7.2.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder warning; the solution and supporting library compile with zero warnings and zero open proofs. The command checks axiom dependencies for 27 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
