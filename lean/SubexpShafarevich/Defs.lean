-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Definitions and Explicit Interface Packages

Formal definitions for *Shafarevich Bounds for Curves, Abelian Varieties, and Shimura
Varieties Are Subexponential and Norm-Free*.

Standalone algebraic, combinatorial, linear-algebraic, and real-analytic results are stated
directly over standard Mathlib types (`Finset`, `Polynomial`, `LinearMap`, `Complex`, `Real`).
Geometric and arithmetic transfer inputs (such as `[OAI-V, Theorem A]`, Kovacs--Patakfalvi,
Ascher--Turchet, BCHM, Andre normality, Neron--Ogg--Shafarevich, Torelli, Hermite--Minkowski,
Cremona--Lingham, and Konyagin--Soundararajan `[KS07]`) enter transparently as explicit
structures whose non-vacuity is witnessed in `NonVacuity.lean`.
-/

@[expose] public section

namespace SubexpShafarevich

/-! ### 1. Weights and Subexponential Counting Bounds -/

/-- Total weight of a finite subset `A` under a weight function `w`. -/
def weight {ι : Type*} (w : ι → ℝ) (A : Finset ι) : ℝ :=
  ∑ p ∈ A, w p

/-- A counting function `count : Finset ℕ → ℕ` satisfies a norm-free subexponential bound
at rate `ε` if there exists `C > 0` such that `count P ≤ C * exp (ε * |P|)` for every finite
set `P` of primes. -/
def HasSubexpBound (count : Finset ℕ → ℕ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ P : Finset ℕ, (count P : ℝ) ≤ C * Real.exp (ε * (P.card : ℝ))

/-! ### 2. Step A: Adjoint-Factor Reduction and Special-Subvariety Lifting -/

/-- Explicit transfer data for Proposition 2.4 (`prop:adjoint`):
the diagram `M ←π M' →ψ ∏_{j=1}^m M_j` with finite unramified lifting (`Lemma 2.1`) and
forward functoriality (`Lemma 2.3`) of bounded fiber degree `degPsi`. -/
structure AdjointReductionData where
  m : ℕ
  hm : 0 < m
  countM : Finset ℕ → ℕ
  countM' : Finset ℕ → ℕ
  countFactor : Fin m → Finset ℕ → ℕ
  degPsi : ℕ
  hdegPsi : 0 < degPsi
  P1 : Finset ℕ
  P3 : Finset ℕ
  h_lift : ∀ P : Finset ℕ, countM P ≤ countM' (P ∪ P1)
  h_proj : ∀ P : Finset ℕ,
    countM' (P ∪ P1) ≤ degPsi * ∏ j : Fin m, countFactor j (P ∪ P3)

/-- Explicit finite unramified prolongation data for Proposition 2.5(1) (`prop:monodromy`):
a subvariety `Z` contained in the image of a smaller-dimensional Shimura variety `M_H`. -/
structure SpecialSubvarietyLiftData where
  countZ : Finset ℕ → ℕ
  countMH : Finset ℕ → ℕ
  P1 : Finset ℕ
  h_lift : ∀ P : Finset ℕ, countZ P ≤ countMH (P ∪ P1)

/-! ### 3. Step E: Compositum Sums, Longest-Proper-Slice Prefixes, and Step E Quantitative Data -/

/-- Normalized root-discriminant sum `(1/m) ∑_{p ∈ primes} ∑_{w ∈ W p} f_w · v_w(D) · log p`
appearing in Lemma 6.3 (`lem:compositum`, Eq. (6.5)). -/
noncomputable def libRootDiscSum {ω : Type*} (primes : Finset ℕ) (W : ℕ → Finset ω)
    (f vD : ω → ℕ) (m : ℕ) : ℝ :=
  (1 / (m : ℝ)) * ∑ p ∈ primes, ∑ w ∈ W p, (f w : ℝ) * (vD w : ℝ) * Real.log (p : ℝ)

/-- Truncated contact sum `(1/m) ∑_{p ∈ U} ∑_{w ∈ W_contact p} f_w · log p`
appearing in Lemma 6.3 (`lem:compositum`, Eq. (6.6)). -/
noncomputable def libTruncatedContactSum {ω : Type*} (U : Finset ℕ) (W_contact : ℕ → Finset ω)
    (f : ω → ℕ) (m : ℕ) : ℝ :=
  (1 / (m : ℝ)) * ∑ p ∈ U, ∑ w ∈ W_contact p, (f w : ℝ) * Real.log (p : ℝ)

/-- An `n`-tuple `z : Fin n → Y` extends a `k`-prefix `x : Fin k → Y` (`k ≤ n`) if their
first `k` coordinates agree. -/
def libExtendsPrefix {Y : Type*} {n k : ℕ} (hk : k ≤ n) (x : Fin k → Y) (z : Fin n → Y) : Prop :=
  ∀ i : Fin k, z ⟨i.1, lt_of_lt_of_le i.2 hk⟩ = x i

/-- Quantitative Step E witness data assembled from Sections 3--6
(`Lemma 3.1`, `Proposition 4.1`, `Proposition 5.1`, `Lemma 6.2`, `Lemma 6.3`, `Lemma 6.4`),
with `n`-independent constants `(ε₀, c', C₀, C_B)` chosen before `n`, and an `n`-dependent tail
threshold `M₀ n` (matching the shrinking away from `B_n` in Section 6.4).
Crucially, divergence is NOT assumed in this structure (so `StepEData` is constructively
inhabitable); `theorem1_1_shimura_stepE_contradiction` proves that the normalized counts
`|𝒳_m| · exp (-ε₀ |P_m|)` are uniformly bounded above on a tail, refuting divergence. -/
structure StepEData where
  /-- Ambient point type `Y_m` for each witness index `m`. -/
  Y : ℕ → Type
  [decY : ∀ m, DecidableEq (Y m)]
  /-- Target rate `ε₀ > 0`. -/
  ε₀ : ℝ
  hε₀ : 0 < ε₀
  /-- Uniform `n`-independent height slope `c' > 0` from Proposition 5.1. -/
  c' : ℝ
  hc' : 0 < c'
  n₀ : ℕ
  /-- `n`-independent support-cost constants `C₀, C_B > 0` from Lemma 6.2. -/
  C₀ : ℝ
  hC₀ : 0 < C₀
  C_B : ℝ
  hC_B : 0 < C_B
  /-- Witness prime pools `P_m` and admissible point sets `𝒳_m ⊂ Y_m` after discarding `E_bad`. -/
  P : ℕ → Finset ℕ
  hP_prime : ∀ m, ∀ p ∈ P m, Nat.Prime p
  𝒳 : ∀ m, Finset (Y m)
  h𝒳_ne : ∀ m, (𝒳 m).Nonempty
  /-- Point heights `H m x = 1 + h_M(x) ≥ 1` and base heights `h_B m ≥ 0`. -/
  H : ∀ m, Y m → ℝ
  hH_ge_one : ∀ m, ∀ x ∈ 𝒳 m, 1 ≤ H m x
  h_B : ℕ → ℝ
  hh_B_nonneg : ∀ m, 0 ≤ h_B m
  /-- Point supports `supp(x) ⊆ P_m` with `∑_{p ∈ supp(x)} log p ≤ C₀ · H(x)` (Lemma 6.2(2)). -/
  supp : ∀ m, Y m → Finset ℕ
  hsupp_sub : ∀ m, ∀ x ∈ 𝒳 m, supp m x ⊆ P m
  hsupp_cost : ∀ m, ∀ x ∈ 𝒳 m,
    weight (fun p : ℕ => Real.log (p : ℝ)) (supp m x) ≤ C₀ * H m x
  /-- Base support weight `w_base m ≤ C_B · (1 + h_B m)` (Lemma 6.2(3)). -/
  w_base : ℕ → ℝ
  hw_base : ∀ m, w_base m ≤ C_B * (1 + h_B m)
  /-- For each `n ≥ n₀`, an `n`-dependent tail threshold `M₀ n` (avoiding `B_n`), proper closed
  exceptional locus `Z_n m ⊂neq (Y m)^n`, and additive constant `C'_n`. -/
  M₀ : ∀ n ≥ n₀, ℕ
  Z_n : ∀ n ≥ n₀, ∀ m, (Fin n → Y m) → Prop
  hZ_proper : ∀ n (hn : n ≥ n₀), ∀ m, M₀ n hn ≤ m → ∃ z : Fin n → Y m, ¬ Z_n n hn m z
  C'_n : ∀ n ≥ n₀, ℝ
  /-- Combined power-height + compositum inequality (Eqs. (5.1), (6.5), (6.6)) outside `Z_n`
  for all `m ≥ M₀ n`. -/
  h_power : ∀ n (hn : n ≥ n₀), ∀ m, M₀ n hn ≤ m → ∀ x : Fin n → Y m,
    (∀ i, x i ∈ 𝒳 m) →
    ¬ Z_n n hn m x →
    c' * (∑ i : Fin n, (H m (x i) + h_B m)) ≤
      2 * w_base m +
      2 * weight (fun p : ℕ => Real.log (p : ℝ)) (Finset.univ.biUnion (fun i => supp m (x i))) +
      C'_n n hn
  /-- Northcott finiteness: at most `N_North B` points of `𝒳_m` satisfy `H m x ≤ B`. -/
  N_North : ℝ → ℕ
  h_northcott : ∀ B : ℝ, ∀ m, ((𝒳 m).filter (fun x => H m x ≤ B)).card ≤ N_North B
  /-- Minimal fiber dimension (`Lemma 3.1(2)` + `Lemma 6.4`): for each fixed `n ≥ n₀` and
  `m ≥ M₀ n`, every proper slice of `Z_n` determined by a bounded-degree witness prefix
  `x : Fin k → 𝒳_m` (`k < n`) decomposes into at most `M_n` lower-dimensional components,
  capturing at most `M_n · C_slice · exp ((ε₀ / 2) |P_m|)` points of `𝒳_m`. -/
  M_n : ∀ n ≥ n₀, ℕ
  C_slice : ∀ n ≥ n₀, ℝ
  h_slice_bound : ∀ n (hn : n ≥ n₀), ∀ m, M₀ n hn ≤ m → ∀ (k : ℕ) (hk : k < n),
    ∀ (x : Fin k → Y m), (∀ i, x i ∈ 𝒳 m) →
    let W : Set (Y m) := { y | ∀ z : Fin n → Y m,
      libExtendsPrefix (le_of_lt hk) x z → z ⟨k, hk⟩ = y → Z_n n hn m z }
    (∃ y : Y m, y ∉ W) →
    ∀ S : Finset (Y m), S ⊆ 𝒳 m → (∀ y ∈ S, y ∈ W) →
      (S.card : ℝ) ≤ (M_n n hn : ℝ) * C_slice n hn * Real.exp ((ε₀ / 2) * ((P m).card : ℝ))

attribute [instance] StepEData.decY

/-! ### 4. Theorem 1.2: PPAVs, Curves (`g ≥ 2`), and Everywhere-Semistable Twists -/

/-- Transfer data for Theorem 1.2(1)--(2): indexed over arbitrary pairs `(K, S)` (`Inst`),
tracking the rational primes dividing `Disc(K)` (`discPrimes`), the rational primes below `S`
(`badPrimes`), and the place count `|S|` (`placeCount ≥ |badPrimes|`), with level-3 lifting
to `A_{g,3}` and Torelli injection for curves of genus `g ≥ 2`. -/
structure AVCurvesTransferData where
  Inst : Type
  discPrimes : Inst → Finset ℕ
  badPrimes : Inst → Finset ℕ
  placeCount : Inst → ℕ
  h_bad_le_places : ∀ i : Inst, (badPrimes i).card ≤ placeCount i
  countAg3 : Finset ℕ → ℕ
  countPPAV : Inst → ℕ
  countCurves : Inst → ℕ
  h_level3 : ∀ i : Inst, countPPAV i ≤ countAg3 (badPrimes i ∪ discPrimes i)
  h_torelli : ∀ i : Inst, countCurves i ≤ countPPAV i

/-- Transfer data for Theorem 1.2(3): everywhere-semistable `K`-isomorphism classes via
unipotent `3`-adic inertia, Hermite--Minkowski splitting field `K_g`, and `H^1` cocycle bound. -/
structure SemistableTwistData where
  countGeom : Finset ℕ → ℕ
  countK : Finset ℕ → ℕ
  /-- Uniform Galois group order `[K_g : K]` and automorphism bound (`|Sp_{2g}(F_3)|` or `84(g-1)`). -/
  galCard : ℕ
  autBound : ℕ
  h_aut_pos : 0 < autBound
  h_fiber_cocycle : ∀ S : Finset ℕ, countK S ≤ countGeom S * autBound ^ galCard

/-! ### 5. Theorem 1.5: Moduli Stack Period Transfer -/

/-- Stack-level period transfer data for Theorem 1.5 (`thm:moduli`):
a finite number of components (`nComp`), finite `e_0`-degree cover lifting into a neat pure
Shimura variety with fiber cardinality at most `μ`, plus finitely many `0`-dimensional
components (`finiteExtra`, e.g., `b_2 = 3` hyperkahler components). -/
structure ModuliStackTransferData where
  nComp : ℕ
  countStack : Finset ℕ → ℕ
  countShimuraComp : Fin nComp → Finset ℕ → ℕ
  P_extra : Finset ℕ
  μ : ℕ
  hμ : 0 < μ
  finiteExtra : ℕ
  h_transfer : ∀ P : Finset ℕ,
    countStack P ≤ finiteExtra + μ * ∑ i : Fin nComp, countShimuraComp i (P ∪ P_extra)

/-- Projective isotropy predicate for a binary quadratic form `a x^2 + 2 b x y + c y^2` on
`ℙ^1(F) ≃ Option F` (`none = [1 : 0]`, `some t = [t : 1]`). -/
def isBinaryIsotropic {F : Type*} [Field F] (a b c : F) : Option F → Prop
  | none => a = 0
  | some t => a * t ^ 2 + 2 * b * t + c = 0

/-! ### 6. Corollary 1.4: Elliptic Curve Twist Counting -/

/-- Short Weierstrass discriminant `Δ(A, B) = -16 (4 A^3 + 27 B^2)` of `y^2 = x^3 + A x + B`. -/
def weierstrassDisc {R : Type*} [CommRing R] (A B : R) : R :=
  -16 * (4 * A ^ 3 + 27 * B ^ 2)

/-- Exact twist count formula `H_m = m^{s + r₁ + r₂ - 1} · |μ_m(K)| · |Cl(O_{K,S})[m]|`
from Corollary 1.4 (`cor:elliptic`). -/
def ellipticHm (m s r₁ r₂ mu_m cl_m : ℕ) : ℕ :=
  m ^ (s + r₁ + r₂ - 1) * mu_m * cl_m

/-- Exact twist decomposition parameters for a fixed number field `K` of signature `(r₁, r₂)`
and class number `hK`, over finite place sets `S` containing all places above `2` and `3`. -/
structure EllipticTwistParams where
  r₁ : ℕ
  r₂ : ℕ
  h_sig : 1 ≤ r₁ + r₂
  mu2 : ℕ
  mu4 : ℕ
  mu6 : ℕ
  hmu2 : 0 < mu2
  hmu4 : 0 < mu4
  hmu6 : 0 < mu6
  hK : ℕ
  hhK : 1 ≤ hK
  cl2 : Finset ℕ → ℕ
  cl4 : Finset ℕ → ℕ
  cl6 : Finset ℕ → ℕ
  hcl2 : ∀ S, 1 ≤ cl2 S ∧ cl2 S ≤ hK
  hcl4 : ∀ S, 1 ≤ cl4 S ∧ cl4 S ≤ hK
  hcl6 : ∀ S, 1 ≤ cl6 S ∧ cl6 S ≤ hK
  /-- Ambient field/type of `j`-invariants over `K`, with the two distinguished exceptional
  values `j = 0` and `j = 1728` (`j0 ≠ j1728` in characteristic zero). -/
  JType : Type
  [decJ : DecidableEq JType]
  j0 : JType
  j1728 : JType
  hj_ne : j0 ≠ j1728
  /-- Finite set of represented `j`-invariants over `K` with good reduction outside `S`,
  per-invariant twist count, and total `K`-classes `N_K(S) = ∑_{j ∈ Jset S} twistCount S j`. -/
  Jset : Finset ℕ → Finset JType
  twistCount : Finset ℕ → JType → ℕ
  /-- Predicate indicating `S` contains all places above `2` and `3` (which implies `|S| ≥ 2`). -/
  contains23 : Finset ℕ → Prop
  h_card23 : ∀ S, contains23 S → 2 ≤ S.card
  /-- Both `j = 0` (`y^2 = x^3 + 1`) and `j = 1728` (`y^2 = x^3 + x`) occur with good reduction
  outside `S`, with twist counts `H_6`, `H_4`, and `H_2` for `j = 0`, `j = 1728`, and `j ∉ {0, 1728}`. -/
  h_zero_mem : ∀ S, contains23 S → j0 ∈ Jset S
  h_1728_mem : ∀ S, contains23 S → j1728 ∈ Jset S
  h_twist_0 : ∀ S, contains23 S →
    twistCount S j0 = ellipticHm 6 S.card r₁ r₂ mu6 (cl6 S)
  h_twist_1728 : ∀ S, contains23 S →
    twistCount S j1728 = ellipticHm 4 S.card r₁ r₂ mu4 (cl4 S)
  h_twist_other : ∀ S, contains23 S → ∀ j ∈ Jset S, j ≠ j0 → j ≠ j1728 →
    twistCount S j = ellipticHm 2 S.card r₁ r₂ mu2 (cl2 S)

attribute [instance] EllipticTwistParams.decJ

/-- Number of distinct represented `j`-invariants `J_K(S) := |Jset S|`. -/
def EllipticTwistParams.J_K (P : EllipticTwistParams) (S : Finset ℕ) : ℕ :=
  (P.Jset S).card

/-- Total number of `K`-isomorphism classes `N_K(S) := ∑_{j ∈ Jset S} twistCount S j`. -/
def EllipticTwistParams.N_K (P : EllipticTwistParams) (S : Finset ℕ) : ℕ :=
  ∑ j ∈ P.Jset S, P.twistCount S j

/-! ### 7. Proposition 7.2: Stretched-Exponential Lower Bounds in Every Genus -/

/-- Legendre `j`-invariant `j(E_t) = 256 (t^2 - t + 1)^3 / (t^2 (1 - t)^2)` of `y^2 = x(x-1)(x-t)`. -/
def legendreJ {F : Type*} [Field F] (t : F) : F :=
  256 * (t ^ 2 - t + 1) ^ 3 / (t ^ 2 * (1 - t) ^ 2)

/-- A Möbius transformation `γ ∈ PGL_2(K)` represented by an invertible `2 × 2` matrix
`[[a, b], [c, d]]` (`a * d - b * c ≠ 0`). -/
structure Mobius (K : Type*) [Field K] where
  a : K
  b : K
  c : K
  d : K
  det_ne : a * d - b * c ≠ 0

/-- Action of a Möbius transformation `γ` on `ℙ^1(K) ≃ Option K` (`none = ∞`, `some z = z`). -/
noncomputable def Mobius.eval {K : Type*} [Field K] [DecidableEq K]
    (γ : Mobius K) : Option K → Option K
  | none => if γ.c = 0 then none else some (γ.a / γ.c)
  | some z => if γ.c * z + γ.d = 0 then none else some ((γ.a * z + γ.b) / (γ.c * z + γ.d))

/-- The `2g + 1` roots `{0} ∪ μ_g ∪ α μ_g` of `f_t(x) = x (x^g - 1) (x^g - t)` over `ℂ`,
where `α^g = t` and `ζ` is a primitive `g`-th root of unity. -/
def hyperellipticRoots (g : ℕ) (α ζ : ℂ) (i : Fin (2 * g + 1)) : ℂ :=
  if i.1 = 0 then 0
  else if i.1 ≤ g then ζ ^ (i.1 - 1)
  else α * ζ ^ (i.1 - g - 1)

/-- Statement of Konyagin--Soundararajan (`[KS07, Theorem 1]`): for every `0 < β' < 2 - √2`
and every lower bound `M`, there exists a finite set `S₀` of at least `M` rational primes
having at least `exp(|S₀|^{β'})` coprime nonzero integer solutions `a + b = c` whose prime
factors all lie in `S₀`. -/
def KonyaginSoundararajanProp : Prop :=
  ∀ (β' : ℝ), 0 < β' → β' < 2 - Real.sqrt 2 → ∀ M : ℕ,
    ∃ (S₀ : Finset ℕ) (T : Finset (ℤ × ℤ × ℤ)),
      M ≤ S₀.card ∧
      (∀ p ∈ S₀, Nat.Prime p) ∧
      (∀ x ∈ T, x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0 ∧
        x.1 + x.2.1 = x.2.2 ∧
        Nat.gcd x.1.natAbs x.2.1.natAbs = 1 ∧
        (∀ p : ℕ, Nat.Prime p → p ∣ x.1.natAbs * x.2.1.natAbs * x.2.2.natAbs → p ∈ S₀)) ∧
      Real.exp ((S₀.card : ℝ) ^ β') ≤ (T.card : ℝ)

/-- Geometric realization bridge for Proposition 7.2: given genus `g ≥ 1`, attaching to each
`S₀`-unit parameter `t ∈ (0, 1)` the curve `C_{g, t}` (`E_t` for `g = 1`) with good reduction
outside `S = S₀ ∪ P_g` (where `P_g` is the set of primes dividing `2g`), with fiber size
at most `6` (for `g = 1`) or `(2g+2)(2g+1)(2g)(2g-1)` (for `g ≥ 2`), and Torelli injection
into principally polarized abelian varieties of dimension `g`. -/
structure LowerBoundFamilyData (g : ℕ) where
  hg : 1 ≤ g
  P_g : Finset ℕ
  hPg_prime : ∀ p ∈ P_g, Nat.Prime p
  CurveClass : Type
  [decCurve : DecidableEq CurveClass]
  PPAVClass : Type
  [decPPAV : DecidableEq PPAVClass]
  goodRedCurve : Finset ℕ → CurveClass → Prop
  goodRedPPAV : Finset ℕ → PPAVClass → Prop
  curveOf : ℚ → CurveClass
  jac : CurveClass → PPAVClass
  h_torelli : Function.Injective jac
  h_jac_good : ∀ S c, goodRedCurve S c → goodRedPPAV S (jac c)
  h_good_red : ∀ (S₀ : Finset ℕ) (t : ℚ),
    (∀ p ∈ S₀, Nat.Prime p) →
    0 < t → t < 1 →
    (∀ p : ℕ, Nat.Prime p → p ∣ t.num.natAbs * (t.den - t.num.natAbs) * t.den → p ∈ S₀) →
    goodRedCurve (S₀ ∪ P_g) (curveOf t)
  h_fiber : ∀ (U : Finset ℚ) (c : CurveClass),
    (∀ t ∈ U, 0 < t ∧ t < 1) →
    (U.filter (fun t => curveOf t = c)).card ≤
      if g = 1 then 6 else (2 * g + 2) * (2 * g + 1) * (2 * g) * (2 * g - 1)

attribute [instance] LowerBoundFamilyData.decCurve LowerBoundFamilyData.decPPAV

end SubexpShafarevich
