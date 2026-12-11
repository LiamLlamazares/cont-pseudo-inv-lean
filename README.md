# LaguerreLaplacian

Lean 4 + Mathlib (`v4.36.0`) formalization of **"Limits of Laguerre graph Laplacians and transport derivatives"** by Théo Lavier and Liam Llamazares.

Every theorem, proposition, corollary, lemma, and example in the manuscript is formalized and **proved completely sorry-free** across **43 Lean files (~58,000 lines)** with **zero errors and zero warnings** under `weak.linter.mathlibStandardSet = true` and `linter.unusedVariables = true`.

---

## Quick Start & Independent Verification

You do not need to read 57,000 lines of tactic proofs to trust this formalization: Lean's kernel verifies every proof step mechanically. A mathematician only needs to check **(1)** that the build succeeds with zero `sorry`, **(2)** the exact axiom list from `#print axioms`, and **(3)** that the definitions and theorem statements match the paper.

### Prerequisites
- Install Lean 4 via [`elan`](https://github.com/leanprover/elan).
- *(Optional, recommended for reading statements interactively)* Open the repository root in **VS Code** with the official [`leanprover.lean4`](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4) extension, press `Ctrl+Shift+Enter` for the Infoview, and use `F12` to jump to any definition.

### Build & Audit
```bash
git clone https://github.com/LiamLlamazares/cont-pseudo-inv-lean.git
cd cont-pseudo-inv-lean

# Download prebuilt Mathlib v4.36.0 .olean cache (do NOT run `lake clean`)
lake exe cache get

# Compile all 43 modules and run the sorry/axiom audit
./scripts/verify.sh
```

`scripts/verify.sh` scans all Lean sources for `sorry`/`admit`, verifies that every custom `axiom` lives strictly inside `LaguerreLaplacian/External/`, runs `lake build`, and executes `#print axioms` on every headline theorem.

---

## Main Results

| Manuscript Result | Lean Declaration | Location | Custom Axioms |
|---|---|---|---|
| **Prop. A.1** (Abstract convergence) | `Framework.prop_convergence`, `Framework.prop_convergence_L2` | [Convergence.lean](LaguerreLaplacian/Framework/Convergence.lean#L169) | **0** (standard Lean only) |
| **Cor. 2.1** (Euclidean spectrum) | `Framework.cor_euclidean_spectrum`, `thm_main_euclidean_spectrum` | [EuclideanSpectrum.lean](LaguerreLaplacian/Spectra/EuclideanSpectrum.lean#L498), [MainTheorem.lean](LaguerreLaplacian/Transport/MainTheorem.lean#L641) | **0** (standalone) / **9** (end-to-end) |
| **Cor. 4.5** (Gaussian inference) | `gaussian_inference`, `thm_derivatives_gaussian_inference_unconditional` | [GaussianInference.lean](LaguerreLaplacian/Inference/GaussianInference.lean#L1250), [MainTheorem.lean](LaguerreLaplacian/Transport/MainTheorem.lean#L914) | **0** (standalone) / **13** (end-to-end) |
| **Lem. B.4** (Affine jump lift) | `jump_lift_lipschitz` | [AffineLiftLipschitz.lean](LaguerreLaplacian/Jumps/AffineLiftLipschitz.lean#L844) | **0** (standard Lean only) |
| **Eq. (3.1), Lems. 3.1--3.2** (Poincaré & compactness) | `lem_translation_estimate`, `lem_poincare`, `lem_compactness` | [PoincareCompactness.lean](LaguerreLaplacian/Transport/PoincareCompactness.lean#L1313) | **0** (standard Lean only) |
| **Ex. 3.4** (1D centroids) | `ex_centroids` | [CentroidsExample.lean](LaguerreLaplacian/Transport/CentroidsExample.lean#L196) | **0** (standard Lean only) |
| **Lem. 3.3** (Lower bound) | `lem_lower_bound` | [LowerBound.lean](LaguerreLaplacian/Transport/LowerBound.lean#L1699) | **4** (`Phase2External`) |
| **Lem. 3.5** (Sample geometry) | `lem_sample_geometry` | [SampleGeometry.lean](LaguerreLaplacian/Transport/SampleGeometry.lean#L1747) | **3** (`Phase2External`) |
| **Lem. 3.6** (Recovery) | `lem_recovery` | [Recovery.lean](LaguerreLaplacian/Transport/Recovery.lean#L3211) | **9** (`Phase2External`) |
| **Main Theorem 1** (Regular transport) | **`thm_main`** | [MainTheorem.lean](LaguerreLaplacian/Transport/MainTheorem.lean#L343) | **9** (`Phase2External`) |
| **Lems. 4.1--4.2** (Discrete derivatives & observations) | `Derivatives.lem_review_discrete_derivative`, `Derivatives.lem_review_observations` | [DiscreteDerivative.lean](LaguerreLaplacian/Derivatives/DiscreteDerivative.lean#L1206), [Observations.lean](LaguerreLaplacian/Derivatives/Observations.lean#L159) | **3** / **1** |
| **Main Theorem 2** (Transport derivatives) | **`thm_derivatives_unconditional`** (`Derivatives.thm_derivatives`) | [MainTheorem.lean](LaguerreLaplacian/Transport/MainTheorem.lean#L748), [TransportDerivatives.lean](LaguerreLaplacian/Derivatives/TransportDerivatives.lean#L2578) | **13** (unconditional) / **5** (modular) |
| **Rmk. 4.4** (Partitions & quadrature) | `Derivatives.ofPartition_*`, `Derivatives.ofQuadrature_*`, `thm_derivatives_unconditional_ofPartition/ofQuadrature` | [TransportDerivatives.lean](LaguerreLaplacian/Derivatives/TransportDerivatives.lean#L3275), [MainTheorem.lean](LaguerreLaplacian/Transport/MainTheorem.lean#L1015) | **0** (reductions) / **13** (end-to-end) |
| **Lem. 5.2** (Tear structure) | `lem_jump_structure` | [JumpStructure.lean](LaguerreLaplacian/Jumps/JumpStructure.lean#L42) | **12** |
| **Lems. B.1--B.2** (Lifted Hessians) | `lem_lifted_hessian_a/b`, `lem_lifted_hessian_phi_a/b` | [LiftedHessian.lean](LaguerreLaplacian/Jumps/LiftedHessian.lean#L1789), [LiftedHessianPhi.lean](LaguerreLaplacian/Jumps/LiftedHessianPhi.lean#L1438) | **1** / **1** / **1** / **14** |
| **Lem. 5.3** (Jump lower bound) | `lem_jump_lower` | [JumpLower.lean](LaguerreLaplacian/Jumps/JumpLower.lean#L3513) | **14** (**2** given `lem_jump_structure`) |
| **Lem. B.3** (Jump density) | `lem_jump_dense` | [JumpDense.lean](LaguerreLaplacian/Jumps/JumpDense.lean#L3637) | **16** (**5** given `lem_jump_structure`) |
| **Lem. 5.4** (Jump recovery) | `lem_jump_recovery_a`, `lem_jump_recovery_b` | [JumpRecovery.lean](LaguerreLaplacian/Jumps/JumpRecovery.lean#L5997) | **17** / **22** |
| **Main Theorem 3** (Discontinuous transport) | **`thm_jumps`** | [MainJumps.lean](LaguerreLaplacian/Jumps/MainJumps.lean#L508) | **22** (8 `Phase2External` + 14 `Phase4External`) |

---

## Axiom Transparency

To focus formalization effort on the paper's original mathematics, classical textbook theorems cited in the manuscript that are not yet in Mathlib `v4.36.0` are isolated as explicit `axiom` declarations inside [`LaguerreLaplacian/External/`](LaguerreLaplacian/External/):

- **5 cited textbook theorems were proved internally from Mathlib** (standard axioms `[propext, Classical.choice, Quot.sound]` only):
  1. Form representation theorem (Reed--Simon I, Thm. VIII.15) in [Framework/Resolvent.lean](LaguerreLaplacian/Framework/Resolvent.lean)
  2. Courant--Fischer min-max & spectral projection convergence (Reed--Simon IV, Thm. XIII.64) in [Framework/CompactSpectrum.lean](LaguerreLaplacian/Framework/CompactSpectrum.lean) and [Spectral.lean](LaguerreLaplacian/Framework/Spectral.lean)
  3. Hilbert--Schmidt compactness of integral operators (Reed--Simon I, Thms. VI.22--23) in [Analysis/HilbertSchmidtCompact.lean](LaguerreLaplacian/Analysis/HilbertSchmidtCompact.lean)
  4. Strongly convex Legendre--Fenchel duality (Rockafellar--Wets, Props. 11.3 & 12.60) in [Analysis/StronglyConvexConjugate.lean](LaguerreLaplacian/Analysis/StronglyConvexConjugate.lean)
  5. Moreau proximal map / resolvent regularity & symmetry (Moreau 1965) in [Analysis/MoreauProximal.lean](LaguerreLaplacian/Analysis/MoreauProximal.lean)
- **29 classical PDE / OT / GMT axioms** are isolated strictly in [Phase2External.lean](LaguerreLaplacian/External/Phase2External.lean) (12), [Phase3External.lean](LaguerreLaplacian/External/Phase3External.lean) (3), and [Phase4External.lean](LaguerreLaplacian/External/Phase4External.lean) (14). Every other file has **0** `axiom` declarations. See [docs/EXTERNAL_THEOREMS.md](docs/EXTERNAL_THEOREMS.md) for the complete indexed registry with textbook references.

---

## Errata and Deviations

Full record: [docs/ERRATA-AND-DEVIATIONS.md](docs/ERRATA-AND-DEVIATIONS.md).

| Source | Errata | Statement Conventions | Proof-Route Differences |
|---|---:|---:|---:|
| *Limits of Laguerre graph Laplacians and transport derivatives* (Lavier & Llamazares) | 0 | 20 | 5 |

Headline conventions when comparing Lean statements with the manuscript:
- **0-based eigenvalue indices:** Lean indexes eigenvalues by `m : ℕ` starting at `0`, so `m = 0` corresponds to $\lambda_1 = 0$ and `m = 1` to the spectral gap $\lambda_2 \gt 0$.
- **Decoupled sequence index:** Discrete targets are indexed by $k \in \mathbb{N}$ with arbitrary seed counts $n_k$ (strictly more general than $n_k = k$, avoiding subsequence index padding in Main Theorem 2).
- **Euclidean-normalized Hausdorff measure:** Surface integrals over facets and the tear use Mathlib's `μHE[d - 1]` so codimension-1 areas agree with classical Euclidean surface measure in every dimension $d \ge 1$.
- **Canonical boundary traces:** One-sided traces in the jump form are defined canonically via Lebesgue-point averages (`sideTrace`), proved representative-independent on $L^2$.

---

## Documentation

- [docs/DEFINITIONS_FOR_REVIEW.md](docs/DEFINITIONS_FOR_REVIEW.md): Guided index of every core definition, theorem, and line reference for reviewing statements against the paper.
- [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md): Visual Mermaid dependency graph, module layout, and Mathlib coverage overview.
- [docs/EXTERNAL_THEOREMS.md](docs/EXTERNAL_THEOREMS.md): Complete registry of the 29 external textbook axioms and 5 internally discharged theorems.
- [docs/ERRATA-AND-DEVIATIONS.md](docs/ERRATA-AND-DEVIATIONS.md): Full record of errata (0 found), statement conventions, and proof-route differences.
- [docs/IMPROVEMENTS.md](docs/IMPROVEMENTS.md): 22 sharper hypotheses, generalizations, and cleaner proof routes surfaced during formalization.

---

## Toolchain, License, and Citation

- **Lean / Mathlib:** `v4.36.0` (pinned in [`lean-toolchain`](lean-toolchain), [`lakefile.toml`](lakefile.toml), and [`lake-manifest.json`](lake-manifest.json)).
- **License:** The Lean source code and documentation in this repository are released under the [Apache License 2.0](LICENSE). This code license does not apply to the accompanying manuscript text or figures.
- **Citation:** See [`CITATION.cff`](CITATION.cff) to cite the accompanying manuscript and formalization.
