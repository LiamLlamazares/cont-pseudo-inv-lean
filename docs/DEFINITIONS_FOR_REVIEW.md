# Definitions & Proved Theorems Guide

A self-contained index of every key definition, characterization lemma, external boundary axiom, and proved theorem in `LaguerreLaplacian` (formalizing *"Limits of Laguerre graph Laplacians and transport derivatives"*, Théo Lavier and Liam Llamazares).

Every theorem, proposition, corollary, lemma, and example in the manuscript is **proved completely sorry-free** across **43 `.lean` files (58,000 lines)** with **zero errors and zero warnings** under `weak.linter.mathlibStandardSet = true` and `linter.unusedVariables = true`, **5 textbook theorems discharged internally**, and **29 classical PDE/OT/GMT axioms** strictly isolated inside `LaguerreLaplacian/External/`.

## Quick Index

| Section | Scope | Core Definitions / Files | Proved Headline Results |
|---|---|---|---|
| [§1](#1-abstract-quadratic-form-convergence-propconvergence) | Abstract Hilbert-space convergence | `NonnegQuadraticForm`, `FormDomain`, `associatedOperator`, `minMaxEigenvalue`, `IsRecoverySeq` (`Framework/Defs.lean`) | `prop_convergence`, `prop_convergence_L2` (0 custom axioms) |
| [§2](#2-mass-weighted-space--euclidean-spectrum-coreuclidean-spectrum) | Mass-weighted & Euclidean spectra | `WeightedVec`, `massNormalizedOp`, `discreteMatrixEigenvalue` (`Spectra/EuclideanSpectrum.lean`) | `euclidean_eigenvalues_bounds`, `cor_euclidean_spectrum` (0 custom axioms) |
| [§3](#3-bayesian-gaussian-inference-corgaussian-inference) | Bayesian Gaussian inference | `negLogLikelihood`, `gaussNewtonMatrix`, `hellingerDist`, `affinePosteriorMean/Cov` (`Inference/GaussianInference.lean`) | `gaussian_inference` (0 custom axioms) |
| [§4](#4-lipschitz-continuity-of-the-affine-lift-lemjump-lift-lipschitz) | Piecewise-smooth jump lift | `TearGeometry`, `affineLift` (`Jumps/AffineLiftLipschitz.lean`) | `jump_lift_lipschitz` (0 custom axioms) |
| [§5](#5-internally-discharged-analysis-theorems) | Discharged textbook analysis | `legendreConj`/`legendreGrad`, `integralOp`/`restrictKernelOp`, `moreauProx` (`Analysis/*.lean`) | Discharges `EXT-CVX-2`, `EXT-FA-3`, `EXT-CVX-4` (0 custom axioms) |
| [§6](#6-regular-transport-four-estimates-and-main-theorem-1) | Regular transport & Four Estimates | `SourceData`, `DiscreteTarget`, `IsBrenierPotential`, `graphOp`, `sobolevH1`, `dualLowerForm`, `regularQuadraticForm` (`Transport/{Defs,Forms}.lean`) | `lem_translation_estimate`, `lem_poincare`, `lem_compactness`, `ex_centroids`, `lem_lower_bound`, `lem_sample_geometry`, `lem_recovery`, **`thm_main`**, `thm_main_euclidean_spectrum`, `thm_derivatives_unconditional`, `thm_derivatives_gaussian_inference_unconditional` |
| [§7](#7-transport-derivatives-and-averaged-observations) | Transport derivatives & observations | `obsWeight`, `*OfSeeds`, `FixedSeedTargetSeq`, `TargetPartitionSeq`, `QuadratureSeq`, `scorePullbackLp`, `obsVec` (`Derivatives/Defs.lean`) | `lem_review_discrete_derivative`, `lem_review_observations`, **`thm_derivatives`**, `thm_derivatives_gaussian_inference`, `ofPartition_*`, `ofQuadrature_*` |
| [§8](#8-discontinuous-transport-lifted-hessians-and-main-theorem-3) | Discontinuous transport & jumps | `liftedHessianMatrix`, `JumpTransportHypotheses`, `sideTrace`, `JumpStructureProps`, `jumpDomain`, `jumpQuadraticForm` (`Jumps/{Defs,Forms}.lean`) | `lem_jump_structure`, `lem_lifted_hessian_a/b`, `lem_lifted_hessian_phi_a/b`, `lem_jump_lower`, `lem_jump_dense`, `lem_jump_recovery_a/b`, **`thm_jumps`** |

---

## 1. Abstract Quadratic-Form Convergence (`prop:convergence`)

**Modules:**
- Definitions & characterizations: `LaguerreLaplacian/Framework/Defs.lean`
- Proofs: `LaguerreLaplacian/Framework/{WeakCompactness,Variational,Resolvent,CompactSpectrum,Spectral,Convergence}.lean`

**Formalization conventions** (see [ERRATA-AND-DEVIATIONS.md](ERRATA-AND-DEVIATIONS.md)):
- Discrete spaces are indexed by `k : ℕ` with arbitrary finite-dimensional real inner product spaces `E k` (decoupling dimension `n k` from sequence index `k`).
- Compact resolvent is formulated via `HasCompactShiftedResolvent L` (`R = (1 + L)⁻¹` compact bounded self-adjoint inverse on `H`), proved internally via Riesz representation on `FormDomain Q` (discharging `EXT-FA-1` and `EXT-FA-2`).
- 0-based eigenvalue indexing (`m : ℕ` with `dim V = m + 1`, so `m = 0` is `λ₁ = 0` and `m = 1` is `λ₂`).
- Primary theorem `prop_convergence` on an abstract real Hilbert space `(H, one)` with `‖one‖ = 1`, plus literal `L²(μ)` specialization `prop_convergence_L2` using `Lp.const 2 μ 1` and Bochner integrals.

### Definitions (`LaguerreLaplacian/Framework/Defs.lean`)

| Declaration | Lines | Plain-English Gloss |
|---|---|---|
| `NonnegQuadraticForm H` | `47-55` | Structure `(domain : Submodule ℝ H, form : QuadraticForm ℝ domain, nonneg : ∀ v, 0 ≤ form v)` representing a nonnegative quadratic form `Q : H → [0, +∞]` with finite domain `D(Q) = domain`. |
| `NonnegQuadraticForm.toENNReal` | `59-62` | Extended function `H → ℝ≥0∞` equal to `ENNReal.ofReal (Q.form ⟨u, hu⟩)` for `u ∈ Q.domain` and `⊤` otherwise. |
| `NonnegQuadraticForm.polar` | `67-68` | Symmetric bilinear polarization `Q(u, v) = (1/2)(Q(u+v) - Q(u) - Q(v))` on `Q.domain` via `QuadraticMap.associatedHom ℝ Q.form` (characterized by `polar_self`, `polar_symm`, `polar_eq_quarter`). |
| `FormDomain Q` | `97-179` | Wrapper type around `Q.domain` endowed with the graph inner product `⟪u, v⟫_Q = ⟪u, v⟫_H + Q.polar u v` (`norm_sq : ‖u‖² = ‖(u : H)‖² + Q.form u`). |
| `NonnegQuadraticForm.IsClosed` | `183-184` | `CompleteSpace (FormDomain Q)` — completeness of `D(Q)` under the graph norm `(‖u‖² + Q(u))^{1/2}`. |
| `NonnegQuadraticForm.opDomain` | `192-214` | Submodule `D(L) = { u ∈ Q.domain | ∃ w ∈ H, ∀ v ∈ Q.domain, Q.polar u v = ⟪w, v⟫ }`. |
| `NonnegQuadraticForm.associatedOperator` | `233-268` | Unbounded linear operator `L : H →ₗ.[ℝ] H` on `opDomain Q` (when `Q.domain` is dense), uniquely characterized by `mem_associatedOperator_domain_iff` and `associatedOperator_apply_iff : L u = w ↔ ∀ v ∈ Q.domain, Q.polar u v = ⟪w, v⟫`. |
| `NonnegQuadraticForm.minMaxEigenvalue` | `278-282` | 0-indexed Courant--Fischer min-max value `λ_m = sInf { sup_{v ∈ V \ {0}} Q(v)/‖v‖² | V ≤ Q.domain, finrank ℝ V = m + 1 } : ℝ≥0∞` (with `sInf ∅ = ⊤`). |
| `HasCompactShiftedResolvent L` | `289-292` | Existence of a compact self-adjoint `R : H →L[ℝ] H` satisfying `R f ∈ L.domain`, `R f + L (R f) = f`, and `R (u + L u) = u` for all `u ∈ L.domain`. |
| `pmapEigenspace L μ` | `296-311` | `μ`-eigenspace `{ u ∈ L.domain | L u = μ • u }` as a submodule of `H`. |
| `spectralSubspace L t`, `spectralProjection L t` | `316-326` | `⨆ (μ : ℝ) (_ : (μ : EReal) ≤ t), pmapEigenspace L μ`, and the orthogonal projection onto its closure. |
| `ascendingEigenvalues hA hn`, `discreteEigenvalue hA m` | `336-352` | Eigenvalues of a finite-dimensional symmetric/positive operator `A` sorted nondecreasingly (reversing Mathlib's descending `IsSymmetric.eigenvalues`), extended to `ℕ → ℝ≥0∞` by `⊤` for `m ≥ finrank ℝ E`. |
| `discreteSpectralSubspace A I t`, `discreteSpectralProjection A I t` | `362-375` | Image under `I : E →ₗᵢ[ℝ] H` of the span of eigenspaces of `A` with eigenvalue `≤ t`, and the `H`-orthogonal projection onto it. |
| `IsRecoverySeq I A Q v s` | `381-386` | `I k (s k) → v` strongly in `H` and `⟪A k (s k), s k⟫ → Q.form v`. |

### Keystone Theorems (`LaguerreLaplacian/Framework/Convergence.lean`)

- **`prop_convergence`** (`Convergence.lean:65-162`):
  Given a unit constant vector `one : H` (`‖one‖ = 1`), densely defined `Q : NonnegQuadraticForm H` with `one ∈ Q.domain` and `Q(v + c • one) = Q(v)`, finite-dimensional real inner product spaces `E k` with isometries `I k : E k →ₗᵢ[ℝ] H` sending `ones k` to `one`, positive operators `A k` invariant under `ones k`, and the four estimates (i) uniform Poincaré, (ii) compactness, (iii) lower bound, and (iv) recovery:
  1. `Q.IsClosed`;
  2. for every mean-zero `b_disc k` with `I k (b_disc k) ⇀ b` weakly in `H`, `⟪b, one⟫ = 0`, unique mean-zero discrete solutions `u_k` and continuum minimizer `u ∈ D(L)` with `L u = b` and `Q(u) = ⟪b, u⟫`, strong convergence `I k (u_disc k) → u`, energy convergence `Q_k(u_disc k) → Q(u)`, and recovery error `‖u_disc k - s k‖ + √Q_k(u_disc k - s k) → 0`;
  3. `IsSelfAdjoint L`, `HasCompactShiftedResolvent L`, no negative eigenvalues, exact multiplicity `{m | Q.minMaxEigenvalue m = μ}.ncard = finrank (pmapEigenspace L μ)` for all `μ : ℝ≥0`, completeness `(⨆ μ, pmapEigenspace L μ)ᗮ = ⊥`, eigenvalue convergence `discreteEigenvalue (hA_pos k) m → Q.minMaxEigenvalue m`, and across every spectral gap `λ_m < λ_{m+1}`: `finrank (spectralSubspace L λ_m) = m + 1`, eventually `λ_{k,m} < λ_{k,m+1}` with rank `m + 1`, and `‖Π_{k,m} - Π_m‖ → 0`.

- **`prop_convergence_L2`** (`Convergence.lean:169-265`):
  Literal `Lp ℝ 2 μ` specialization for `[IsProbabilityMeasure μ]` with `one := Lp.const 2 μ (1 : ℝ)`, stating zero-mean and variational optimality directly with Bochner integrals `∫ x, b x ∂μ = 0` and `(1/2) * Q.form u - ∫ x, b x * u x ∂μ`.

---

## 2. Mass-Weighted Space & Euclidean Spectrum (`cor:euclidean-spectrum`)

**Module:** `LaguerreLaplacian/Spectra/EuclideanSpectrum.lean`

**Formalization conventions:** 0-based eigenvalue indices, sequence index `k : ℕ` decoupled from seed count `n k`, and a compositional interface parameterized by `(lam, hlam_pos, hlam_top, hconv)` matching the spectral output of `thm:main` (ii), paired with standalone fixed-`N` `euclidean_eigenvalues_bounds`.

### Definitions (`LaguerreLaplacian/Spectra/EuclideanSpectrum.lean`)

| Declaration | Lines | Plain-English Gloss |
|---|---|---|
| `WeightedVec m hm` | `41-156` | `ℝ^n` equipped with the positive-weight mass inner product `⟪u, v⟫_m = ∑ i, m i * u i * v i`, with all-ones vector `WeightedVec.ones` (`‖ones‖² = ∑ i, m i`). |
| `massNormalizedOp hm L` | `162-200` | The operator `A = M⁻¹ L` on `WeightedVec m hm`, proved `IsPositive` whenever `L.PosSemidef` (`massNormalizedOp_isPositive`) and satisfying `⟪A u, v⟫_m = (L *ᵥ u) ⬝ᵥ v`. |
| `ascendingMatrixEigenvalues hL`, `discreteMatrixEigenvalue hL m` | `204-216` | 0-indexed ascending Euclidean eigenvalues of a real symmetric (resp. PSD) `n × n` matrix `L` (extended by `⊤` for `m ≥ n`). |

### Keystone Theorems (`LaguerreLaplacian/Spectra/EuclideanSpectrum.lean`)

- **`euclidean_eigenvalues_bounds`** (`EuclideanSpectrum.lean:377-389`):
  For `[NeZero n]`, `hm : ∀ i, 0 < m i`, `hL : L.PosSemidef`, and every `j : Fin n`:
  `(min_i m_i) * λ_j(M⁻¹ L) ≤ λ^{euc}_j(L) ≤ (max_i m_i) * λ_j(M⁻¹ L)`.

- **`cor_euclidean_spectrum`** (`EuclideanSpectrum.lean:498-520`):
  Given `n k > 0`, `m k i > 0`, `(L k).PosSemidef`, `lam : ℕ → ℝ` with `0 < lam 1` and `lam → +∞`, and `discreteEigenvalue (A k) j → ENNReal.ofReal (lam j)` for all `j`:
  1. two-sided fixed-`k` min-max bounds for all `k, j`;
  2. under equal masses `m k i = (n k)⁻¹`, `(n k) * λ^{euc}_{k, 1} → lam 1` (in both `ℝ≥0∞` and `ℝ`);
  3. largest mass-weighted eigenvalue `λ_{k, n_k - 1} → +∞`;
  4. condition number `λ_{k, n_k - 1} / λ_{k, 1} → +∞`.

---

## 3. Bayesian Gaussian Inference (`cor:gaussian-inference`)

**Module:** `LaguerreLaplacian/Inference/GaussianInference.lean`

**Formalization conventions:**
- Parameterized by the exact `C¹` compact-uniform convergence output of `thm:derivatives` (`hS`, `hSN`, `hconv` on compact `K ⊆ D`), kept as one joint theorem (and discharged unconditionally in `Transport/MainTheorem.lean:914`).
- Tilted posteriors via `Measure.tilted`, total variation via Mathlib's `tvDist` (`[0, 2]` scale), Hellinger via canonical `hellingerDist` using `rnDeriv` w.r.t. `μ + ν` (`[0, 1]` scale), and arbitrary Borel prior support on `D` as `π₀ Dᶜ = 0` (no compact-support assumption).
- Affine Gaussian posterior identities expressed at fixed observed data `y` via `(multivariateGaussian θ₀ C₀).tilted (-negLogLikelihood Γ y (affineObservationModel S θbar)) = multivariateGaussian θ̂ C` (and identically for each discrete model `(S_N N, θbar_N N)` along any convergent sequence `θbar_N → θbar` in `D`).

### Definitions (`LaguerreLaplacian/Inference/GaussianInference.lean`)

| Declaration | Lines | Plain-English Gloss |
|---|---|---|
| `negLogLikelihood Γ y S θ` | `60-64` | `Φ(θ) = (1/2) (S(θ) - y)ᵀ Γ⁻¹ (S(θ) - y)`. |
| `jacobianMatrix S θ` | `68-71` | `J(θ) = DS(θ) ∈ ℝ^{q × r}` via `Matrix.toEuclideanLin.symm (fderiv ℝ S θ).toLinearMap`. |
| `gaussNewtonMatrix Γ S θ` | `75-79` | `F(θ) = J(θ)ᵀ Γ⁻¹ J(θ) ∈ ℝ^{r × r}`. |
| `hellingerDist μ ν` | `84-87` | `H(μ, ν) = √((1/2) ∫ (√(dμ/d(μ+ν)) - √(dν/d(μ+ν)))² d(μ+ν))`. |
| `affineObservationModel S θbar θ` | `91-94` | `S(θbar) + DS(θbar)(θ - θbar)`. |
| `affinePosteriorCov C₀ Γ J` | `98-101` | `C = (C₀⁻¹ + Jᵀ Γ⁻¹ J)⁻¹`. |
| `affinePosteriorMean C₀ Γ θ₀ θbar y s J` | `106-113` | `θ̂ = C (C₀⁻¹ θ₀ + Jᵀ Γ⁻¹ (y - s + J θbar))`. |

### Keystone Theorem (`LaguerreLaplacian/Inference/GaussianInference.lean`)

- **`gaussian_inference`** (`GaussianInference.lean:1250-1318`):
  Given open `D ⊆ ℝ^r`, `ContDiffOn ℝ 1 S D`, `ContDiffOn ℝ 1 (S_N N) D`, compact-uniform convergence of `S_N → S` and `fderiv S_N → fderiv S` on every compact `K ⊆ D`, data `y ∈ ℝ^q`, and `Γ.PosDef`:
  1. **(i)** uniform convergence on every compact `K ⊆ D` of `Φ_N → Φ`, `∇Φ_N → ∇Φ`, and `F_N → F`;
  2. **(ii)** for every Borel probability measure `π₀` supported on `D` (`π₀ Dᶜ = 0`, without requiring compact support), `tvDist (π₀.tilted (-Φ_N)) (π₀.tilted (-Φ)) → 0` and `hellingerDist (π₀.tilted (-Φ_N)) (π₀.tilted (-Φ)) → 0`;
  3. **(iii)** for every `θbar ∈ D`, every sequence `θbar_N` in `D` with `θbar_N → θbar` (recovering fixed `θbar` via `θbar_N := fun _ ↦ θbar`), `θ₀ ∈ ℝ^r`, and `C₀.PosDef`, the continuum and discrete tilted affine Gaussian posteriors equal `multivariateGaussian θ̂ C` and `multivariateGaussian θ̂_N C_N`, `(θ̂_N, C_N) → (θ̂, C)`, and `multivariateGaussian θ̂_N C_N → multivariateGaussian θ̂ C` in total variation (`tvDist`) and Hellinger distance (`hellingerDist`).

---

## 4. Lipschitz Continuity of the Affine Lift (`lem:jump-lift-lipschitz`)

**Module:** `LaguerreLaplacian/Jumps/AffineLiftLipschitz.lean`

**Formalization convention:** `TearGeometry d k` packages the standing hypotheses from `(H1)`/`(J)` and geometric outputs of `lem:jump-structure` (a), (b), (d) needed to define the affine lift `ṽ` and prove global Lipschitzness.

### Definitions (`LaguerreLaplacian/Jumps/AffineLiftLipschitz.lean`)

| Declaration | Lines | Plain-English Gloss |
|---|---|---|
| `componentRegion G Y l` | `151-155` | Source region `Ω_l := G '' interior (Y l)`. |
| `tear Ω G Y` | `159-164` | Tear (jump set) `Σ := interior Ω \ ⋃ l, Ω_l`. |
| `activeClosures G Y x` | `167-172` | Finset of indices `l : Fin k` with `x ∈ closure Ω_l`. |
| `junctions Ω G Y` | `176-181` | Junction set `J := { x ∈ Σ | 3 ≤ (activeClosures G Y x).card }`. |
| `tearBoundary Ω G Y` | `185-190` | Tear boundary trace `∂Σ := closure Σ ∩ frontier Ω`. |
| `TearGeometry d k` | `194-233` | Structure bundling `(Ω, Y, G)` with compactness of `Ω` & `Y_l`, `closure (interior (Y l)) = Y l`, pairwise disjoint `Y_l`, `G(ℝ^d) ⊆ Ω`, global Lipschitz `G`, uniform lower-Lipschitz `G` on each `Y_l`, `G⁻¹(Ω_l) ⊆ Y_l`, `Ω ⊆ ⋃ l, closure Ω_l`, `closure Ω_i ∩ closure Ω_j ⊆ closure Σ` (`i ≠ j`), `2 ≤ card (activeClosures)` on `Σ`, and segment containment on `Σ \ J`. |
| `TearGeometry.gradPhiAt` | `272-290` | Inverse map `∇φ_l : closure Ω_l → Y_l` of `G` on `Y_l`, uniquely characterized by `gradPhiAt_mem_Y`, `G_gradPhiAt`, `gradPhiAt_unique`. |
| `TearGeometry.affineLift O v p` | `299-322` | The affine lift `ṽ : ℝ^d → ℝ` of `eq:lift`: equals the common continuous extension `v_i(G p)` when `G p ∉ Σ \ O`, and the affine interpolation `(1 - t) v_i(x) + t v_j(x)` along the segment `[∇φ_i(x), ∇φ_j(x)]` when `x = G p ∈ Σ \ O` (characterized by `affineLift_eq_of_not_mem_tear_sdiff` and `affineLift_eq_of_mem_tear_sdiff`). |

### Keystone Theorems (`LaguerreLaplacian/Jumps/AffineLiftLipschitz.lean`)

- **`lipschitzOnWith_of_finite_closed_cover`** (`AffineLiftLipschitz.lean:97-106`) & **`lipschitzWith_of_finite_closed_cover`** (`137-145`):
  If `f : E → F` is `K`-Lipschitz on every piece of a finite closed cover of a convex set `s ⊆ E` (resp. `Set.univ`), then `f` is `K`-Lipschitz on `s` (resp. globally).

- **`jump_lift_lipschitz`** (`AffineLiftLipschitz.lean:844-852`):
  Given `g : TearGeometry d k`, an open neighborhood `O` of `J ∪ ∂Σ`, and `v : ℝ^d → ℝ` Lipschitz on each `Ω_l` and vanishing on `O ∩ Ω_l`, there exists `K : ℝ≥0` such that `g.affineLift O v` is globally `K`-Lipschitz on `ℝ^d`.

---

## 5. Internally Discharged Analysis Theorems

All three textbook theorems below were completely proved internally using pure Mathlib `v4.36.0` (standard Lean axioms `[propext, Classical.choice, Quot.sound]` only) for direct reuse across the formalization.

### 5a. Strongly Convex Legendre--Fenchel Conjugate (`EXT-CVX-2`)

**Module:** `LaguerreLaplacian/Analysis/StronglyConvexConjugate.lean` (namespace `LaguerreLaplacian.Analysis`; discharges Rockafellar--Wets Propositions 11.3 & 12.60 at `sections/setting.tex:168-175`, `sections/fourestimates.tex:254-267`, `appendices/liftedHessians.tex:12-21`).

| Declaration | Lines | Plain-English Gloss |
|---|---|---|
| `legendreConj Ω φ p` | `55-56` | `φ*(p) = sSup ((fun x => ⟪x, p⟫ - φ x) '' Ω)` on a real inner product space `E` (`sub_le_legendreConj`, `convexOn_legendreConj`). |
| `legendreGrad Ω φ ... p` | `126-130` | Unique maximizer `x*(p) ∈ Ω` of `x ↦ ⟪x, p⟫ - φ x` for compact convex nonempty `Ω`, continuous `lam`-strongly convex `φ` (`lam > 0`), backed by `existsUnique_isMaxOn_legendre`, `legendreGrad_mem`, `legendreGrad_isMaxOn`, `legendreGrad_unique`, `legendreConj_eq_apply_legendreGrad`. |
| `quadratic_growth_legendreGrad`, `quadratic_growth_legendreConj` | `175-190` | Exact bound `(lam / 2) * ‖x - x*(p)‖² ≤ (φ x - ⟪x, p⟫) - (φ (x*(p)) - ⟪x*(p), p⟫)` for all `x ∈ Ω` (used directly in `lem:sample-geometry` `eq:cells-shrink`). |
| `legendreGrad_cocoercive`, `legendreGrad_lipschitz`, `legendreGrad_lipschitzWith` | `217-258` | Cocoercivity `lam * ‖G p - G p'‖² ≤ ⟪G p - G p', p - p'⟫` (`eq:cocoercive`) and `lam⁻¹`-Lipschitzness of `G = legendreGrad`. |
| `hasGradientAt_legendreConj`, `gradient_legendreConj`, `contDiff_one_legendreConj` | `331-376` | For `[CompleteSpace E]`, `φ*` is `C¹` everywhere with Fréchet gradient `∇φ*(p) = legendreGrad Ω φ ... p`. |
| `subgradient_iff_legendreGrad_eq`, `legendreGrad_eq_of_hasGradientAt`, `legendreGrad_eq_of_hasGradientWithinAt` | `296-315`, `421-435` | Subgradient inverse identity (`eq:subgradient-inverse`): `(∀ y ∈ Ω, φ x + ⟪p, y - x⟫ ≤ φ y) ↔ G p = x`, and `HasGradientAt` / interior `HasGradientWithinAt` imply `G p = x`. |

### 5b. Hilbert--Schmidt Compactness of Integral Operators (`EXT-FA-3`)

**Module:** `LaguerreLaplacian/Analysis/HilbertSchmidtCompact.lean` (namespace `LaguerreLaplacian.Analysis`; discharges Reed--Simon I, Thms. VI.22--23 at `sections/fourestimates.tex:78-84`).

| Declaration | Lines | Plain-English Gloss |
|---|---|---|
| `isCompactOperator_of_hilbertBasis_summable` | `79-83` | Any bounded operator `T : H →L[ℝ] H` with `Summable (fun i => ‖T (b i)‖²)` along a `HilbertBasis` is compact (operator-norm limit of finite-rank projections). |
| `integralOp μ K hK`, `integralOpLp μ K` | `306-399` | Bounded linear integral operator `(T_K f)(x) = ∫ y, K(x, y) f(y) dμ(y)` on `Lp ℝ 2 μ` for any `SFinite` measure `μ` and `K ∈ L²(μ × μ)`, with `integralOp_ae_eq`, `norm_integralOp_le`, and `isCompactOperator_integralOp` / `isCompactOperator_integralOpLp`. |
| `boundedKernelOp μ K ...`, `restrictKernelOp Ω K ...` | `418-534` | Bounded measurable kernel specializations on finite measure spaces and on `Lp ℝ 2 (volume.restrict Ω)` for finite-volume measurable `Ω ⊆ EuclideanSpace ℝ (Fin d)` (`norm_restrictKernelOp_le`, `isCompactOperator_restrictKernelOp`, matching `lem:compactness`). |

### 5c. Moreau Proximal Map / Resolvent (`EXT-CVX-4`)

**Module:** `LaguerreLaplacian/Analysis/MoreauProximal.lean` (namespace `LaguerreLaplacian.Analysis`; discharges Moreau 1965, Secs. 3.b, 5.b, 6.a at `appendices/liftedHessians.tex:257-272,305-308,331`).

| Declaration | Lines | Plain-English Gloss |
|---|---|---|
| `moreauQuad f x`, `moreauProx Ω f ... w` | `64`, `110` | Proximal map `R_f(w) = argmin_{x ∈ Ω} { f(x) + ½‖x - w‖² }`, constructed directly as `legendreGrad` of `x ↦ f(x) + ½‖x‖²` (`existsUnique_isMinOn_moreau`, `quadratic_growth_moreauProx`). |
| `moreauEnvConj Ω f w` | `118` | Convex conjugate `w ↦ sup_{x ∈ Ω} (⟪x, w⟫ - f(x) - ½‖x‖²)` (`convexOn_moreauEnvConj`, `hasGradientAt_moreauEnvConj`, `contDiff_one_moreauEnvConj`, with `∇(moreauEnvConj) = moreauProx`). |
| `moreauProx_cocoercive`, `moreauProx_lipschitzWith` | `165-188` | `1`-cocoercivity and `1`-Lipschitzness of `R_f`. |
| `moreauProx_eq_iff`, `subgradient_iff_moreauProx_eq` | `197-235` | Optimality characterization (`eq:resolvent-optimality`): `x = R_f(w) ↔ x ∈ Ω ∧ ∀ y ∈ Ω, f(x) + ⟪w - x, y - x⟫ ≤ f(y)`. |
| `moreauProx_sub_norm_sq_le_two_mul_sSup` | `249-287` | Uniform stability: `‖R_{f₁}(w) - R_{f₂}(w)‖² ≤ 2 sup_{x ∈ Ω} |f₁(x) - f₂(x)|`. |
| `isSymmetric_fderiv_of_hasGradientAt`, `moreauProx_ae_fderiv_properties` | `306`, `538-667` | Elementary 1D-MVT symmetry of `D(∇g)(w)` (no Alexandrov/`C²` needed), `[0, 1]` quadratic-form and eigenvalue bounds, and Rademacher a.e. differentiability of `R_f` and `legendreGrad` on `EuclideanSpace ℝ (Fin d)`. |

---

## 6. Regular Transport, Four Estimates, and Main Theorem 1

**Modules:**
- `LaguerreLaplacian/Transport/Defs.lean` (namespace `LaguerreLaplacian`, pure Mathlib, zero custom axioms)
- `LaguerreLaplacian/External/Phase2External.lean` (namespace `LaguerreLaplacian`, 12 textbook axioms)
- `LaguerreLaplacian/Transport/Forms.lean` (namespace `LaguerreLaplacian`, `dualLowerForm` & `regularQuadraticForm`)
- `LaguerreLaplacian/Transport/PoincareCompactness.lean`, `CentroidsExample.lean`, `DiscreteHessian.lean`, `LowerBound.lean`, `SampleGeometry.lean`, `Recovery.lean`, `MainTheorem.lean` (all regular-transport results + unconditional end-to-end bridges)

### 6a. Key Definitions (`Transport/Defs.lean` & `Transport/Forms.lean`)

| Declaration | File:Lines | Plain-English Gloss |
|---|---|---|
| `SourceData d`, `SourceData.μ` | `Transport/Defs.lean:240-256` | Standing source `(H1)`: compact convex `Ω ⊂ ℝ^d` with nonempty interior and continuous positive probability density `ρ`, inducing ambient probability measure `S.μ = (volume.restrict S.Ω).withDensity (ofReal ∘ S.ρ)`. |
| `DiscreteTarget d Y`, `DiscreteTarget.measure` | `Transport/Defs.lean:428-448` | Discrete target `(H1)`: `n` distinct seeds `z : Fin n → ℝ^d` in `Y` with positive masses `m` summing to `1`, defining `ν_N = ∑ m^i δ_{z^i}`. |
| `quadCost`, `cTransform`, `kantorovichDual`, `IsKantorovichPotential`, `brenierFromKantorovich`, `IsBrenierPotential` | `Transport/Defs.lean:482-521` | Exact quadratic cost `½‖x - y‖²`, `c`-transform `w^c(x) = inf_{y ∈ Y} (c(x, y) - w(y))`, continuous Kantorovich dual, and Brenier potential `φ(x) = ½‖x‖² - w^c(x)` (proved convex, continuous, and globally Lipschitz). |
| `laguerreCell`, `laguerreFacet`, `IsDiscreteKantorovichPotential`, `facetMass`, `transmissibility`, `graphLaplacian`, `graphOp`, `graphEnergy`, `cellReconstruction` | `Transport/Defs.lean:733-1114` | Laguerre cells `L^i(w)`, facets `F^{ij}`, balanced-mass condition `μ(L^i(w)) = m^i`, Euclidean Hausdorff facet mass `∫_{F^{ij}} ρ dμHE[d-1]`, symmetric PSD graph Laplacian `L_N`, mass-normalized operator `A_N = M_N⁻¹ L_N`, energy `Q_N`, and isometric cell reconstruction `I_N : WeightedVec →ₗᵢ[ℝ] Lp ℝ 2 S.μ`. |
| `RegularTransportBounds`, `HasWeakGradientOn`, `sobolevH1`, `weakGrad`, `SobolevH1`, `ellipticQuadraticForm` | `Transport/Defs.lean:115-126, 1331-2015` | Distributional Hessian bounds `(R)` (`λ I ≤ D²φ ≤ Λ I`), weak gradient on `int Ω` (with proved uniqueness and `dense_sobolevH1` in `L²(μ)`), Hilbert space `SobolevH1 S`, and general elliptic form `∫ ∇u · A ∇u dμ`. |
| `distSecondDerivMeasure`, `distHessianPairing`, `dualLowerForm`, `regularQuadraticForm` | `Transport/Forms.lean:41-165` | Distributional second-derivative Radon measure `D²_{vv} φ`, polarized pairing `∫ A : d D²φ`, `ℝ≥0∞`-valued dual lower-bound form `Q̃(u)`, and continuum form `Q(u) = ∫_Ω ∇u · H⁻¹ ∇u dμ` as a `Framework.NonnegQuadraticForm (Lp ℝ 2 S.μ)`. |

### 6b. Regular-Transport External Boundary (`External/Phase2External.lean`)

12 textbook/literature axioms (see [EXTERNAL_THEOREMS.md](EXTERNAL_THEOREMS.md) for full citations): `ext_kantorovich_duality_exists` (`L49`, `EXT-OT-1a`), `ext_semiDiscrete_balanced_exists` (`L58`, `EXT-OT-1b`), `ext_brenier_mccann` (`L68`, `EXT-OT-2`), `ext_kantorovich_stability` (`L80`, `EXT-OT-3`), `ext_convex_distSecondDerivMeasure_existsUnique` (`L98`, `EXT-CVX-3a`), `ext_distHessian_lower_iff_strongConvexOn` (`L112`, `EXT-CVX-3b`), `ext_distHessian_twoSided_regularity` (`L126`, `EXT-CVX-3c`), `ext_gauss_green_convex` (`L151`, `EXT-PDE-1`), `ext_sobolevH1_dense_contDiff_compactSupport` (`L170`, `EXT-PDE-2a`), `ext_sobolevH1_lipschitz_approx` (`L182`, `EXT-PDE-2b`), `ext_sobolevH1_bilipschitz_comp` (`L200`, `EXT-PDE-2c`), `ext_invariance_of_domain` (`L220`, `EXT-GMT-1`).

### 6c. Proved Regular-Transport Theorems and Unconditional Bridges

| Theorem | File:Line | Manuscript Target | Axioms Used |
|---|---|---|---|
| `lem_translation_estimate` | `Transport/PoincareCompactness.lean:750` | Translation estimate (`eq:translation`) | **Standard only** (zero custom axioms) |
| `lem_poincare` | `Transport/PoincareCompactness.lean:1313` | Lemma 3.1 (`lem:poincare`) | **Standard only** (zero custom axioms) |
| `lem_compactness` | `Transport/PoincareCompactness.lean:1770` | Lemma 3.2 (`lem:compactness`) | **Standard only** (zero custom axioms) |
| `ex_centroids` | `Transport/CentroidsExample.lean:196` | Example 3.4 (`ex:centroids`) | **Standard only** (zero custom axioms) |
| `lem_lower_bound` (`_a`, `_b`) | `Transport/LowerBound.lean:591,1222,1699` | Lemma 3.3 (`lem:lower-bound`) | Standard + 4 `Phase2External` (`EXT-OT-3`, `EXT-CVX-3a`, `EXT-CVX-3c`, `EXT-PDE-1`; Part (a) needs no `(R)`) |
| `lem_sample_geometry` | `Transport/SampleGeometry.lean:1747` | Lemma 3.5 (`lem:sample-geometry`) | Standard + 3 `Phase2External` (`EXT-OT-3`, `EXT-CVX-3b`, `EXT-PDE-1`) |
| `lem_recovery` | `Transport/Recovery.lean:3211` | Lemma 3.6 (`lem:recovery` (a)--(b)) | Standard + 9 `Phase2External` (`EXT-OT-3`, `EXT-CVX-3a/3b/3c`, `EXT-PDE-1`, `EXT-PDE-2a/2b/2c`, `EXT-GMT-1`) |
| `thm_main` | `Transport/MainTheorem.lean:343` | **Main Theorem 1** (`thm:main`) | Standard + same 9 `Phase2External` (3 of 12 unused) |
| `thm_main_euclidean_spectrum` | `Transport/MainTheorem.lean:641` | **End-to-End Corollary 2.1** (`cor:euclidean-spectrum`) | Same 9 `Phase2External` |
| `thm_derivatives_unconditional` | `Transport/MainTheorem.lean:748` | **Unconditional Main Theorem 2** (`thm:derivatives`) | Same 9 `Phase2External` + `EXT-OT-1b` + 3 `Phase3External` |
| `thm_derivatives_gaussian_inference_unconditional` | `Transport/MainTheorem.lean:914` | **Unconditional Corollary 4.5** (`cor:gaussian-inference`) | Same as `thm_derivatives_unconditional` |
| `thm_derivatives_unconditional_ofPartition`, `_ofQuadrature` | `Transport/MainTheorem.lean:1015,1089` | **Remark 4.4 (a)--(b)** (`rmk:review-quadrature`) | Same as `thm_derivatives_unconditional` (0 extra axioms for the reductions) |

### 6d. Formalization Conventions ([ERRATA-AND-DEVIATIONS.md](ERRATA-AND-DEVIATIONS.md))
- `[NeZero d]` ($d \ge 1$) for `μHE[d - 1]` and divergence theorem.
- Ambient measure `S.μ` on `EuclideanSpace ℝ (Fin d)`.
- Euclidean-normalized Hausdorff measure `μHE[d - 1]` for $\mathcal{H}^{d-1}$.
- Choice-free universal quantification over balanced `w` and Brenier `φ`.
- `ℝ≥0∞`-valued `dualLowerForm` / `limsup` and non-empty boundary-facet distance predicate.

---

## 7. Transport Derivatives and Averaged Observations

**Modules:**
- `LaguerreLaplacian/Derivatives/Defs.lean` (namespace `LaguerreLaplacian.Derivatives`, zero custom axioms)
- `LaguerreLaplacian/External/Phase3External.lean` (3 incremental textbook axioms: `ext_semiDiscrete_kantorovich_hasFDerivAt` `L55`, `ext_semiDiscrete_cellMass_contDiff` `L68`, `ext_gauss_green_ibp_lipschitz` `L85`)
- `LaguerreLaplacian/Derivatives/DiscreteDerivative.lean` (`lem_review_discrete_derivative` `L1206`)
- `LaguerreLaplacian/Derivatives/Observations.lean` (`lem_review_observations` `L159`)
- `LaguerreLaplacian/Derivatives/TransportDerivatives.lean` (`tendstoUniformlyOn_discreteTarget_of_pointwise` `L2510`, `thm_derivatives` `L2578`, `thm_derivatives_gaussian_inference` `L3111`, `ofPartition_*` `L3275,3383,3401`, `ofQuadrature_*` `L3788,3824,3871`)

### 7a. Key Definitions (`Derivatives/Defs.lean`)

| Declaration | Lines | Plain-English Gloss |
|---|---|---|
| `vecDivOn`, `obsWeight`, `obsWeightLp` | `73-109` | Divergence within compact convex `Ω` (`uniqueDiffOn_convex`), IBP weight `h_g = -ρ⁻¹ div_Ω(ρ g) ∈ C(Ω)`, and canonical `L²(μ)` representative. |
| `*OfSeeds` helpers (`laguerreCellOfSeeds`, `cellMassMap`, `kantorovichFunctionalOfSeeds`, `kantorovichGradCLM`, `graphLaplacianOfSeeds`, `rawDiscretePotential`, `meanZeroDiscretePotentialLp`, `cellReconstructionOfSeeds`, `discreteTargetMeasure`, `discreteTargetOfSeeds`) | `120-326` | Unbundled seed-indexed versions keeping seeds `z` fixed while masses `m(θ)` vary smoothly, each equipped with a 1-line `rfl`/iff bridge to `Transport.Defs`'s `DiscreteTarget`-bundled definitions. |
| `densityOn`, `targetMeasure`, `TargetPartitionSeq`, `partitionMass`, `FixedSeedTargetSeq`, `QuadratureSeq`, `quadratureMass` | `337-532` | Parametric target density `p_θ 1_Y`, measure `ν_θ = p_θ 1_Y dy`, general fixed-seed discrete targets `FixedSeedTargetSeq` (`m_k^i(θ)` positive, `C¹`, summing to `1`), plus the two natural constructions from Remark 4.4: shrinking target partitions (`TargetPartitionSeq`, `partitionMass`) and positive quadrature rules (`QuadratureSeq`, `quadratureMass`). |
| `scoreMap`, `scorePullbackLp`, `avgObservation`, `obsVec` | `534-631` | Score `s_{θ,a}(y) = (∂_{θ_a} p_θ)(y) / p_θ(y)` on `closure Y`, `L²(μ)` pullback `s_{θ,a} ∘ ∇φ_θ`, scalar averaged observation `∫_Ω ⟪g, ∇φ_θ⟫ dμ`, and vector observation `S(θ) ∈ EuclideanSpace ℝ (Fin q)` matching `LaguerreLaplacian.gaussian_inference` verbatim. |

### 7b. Proved Transport-Derivative Theorems

| Theorem | File:Line | Manuscript Target | Axioms Used |
|---|---|---|---|
| `lem_review_discrete_derivative` | `Derivatives/DiscreteDerivative.lean:1206` | Lemma 4.1 (`lem:review-discrete-derivative`) | Standard + `EXT-OT-1b` (`ext_semiDiscrete_balanced_exists`, `ext_semiDiscrete_kantorovich_hasFDerivAt`), `EXT-OT-4` (`ext_semiDiscrete_cellMass_contDiff`) |
| `lem_review_observations` | `Derivatives/Observations.lean:159` | Lemma 4.2 (`lem:review-observations`) | Standard + `EXT-PDE-1b` (`ext_gauss_green_ibp_lipschitz`) |
| `tendstoUniformlyOn_discreteTarget_of_pointwise` | `Derivatives/TransportDerivatives.lean:2510` | Pointwise `(H2)` + compact-uniform score convergence $\implies$ compact-uniform narrow convergence | **Standard only** (zero custom axioms) |
| `thm_derivatives` | `Derivatives/TransportDerivatives.lean:2578` | Main Theorem 2 (`thm:derivatives`, under pointwise `(H2)` + compact-uniform score convergence) | Standard + `EXT-OT-1b`, `EXT-OT-3`, `EXT-OT-4`, `EXT-PDE-1b` (`EXT-OT-2` and `EXT-CVX-1` unused) |
| `thm_derivatives_gaussian_inference` | `Derivatives/TransportDerivatives.lean:3111` | End-to-end `thm:derivatives` + `cor:gaussian-inference` | Same as `thm_derivatives` (unconditionally discharged in `Transport/MainTheorem.lean:914`) |
| `ofPartition_target`, `ofPartition_target_unif`, `ofPartition_score_unif`, `ofQuadrature_target`, `ofQuadrature_target_unif`, `ofQuadrature_score_unif` | `Derivatives/TransportDerivatives.lean:3275,3383,3401,3788,3824,3871` | Remark 4.4 (a)--(b) (`rmk:review-quadrature`) | **Standard only** (zero custom axioms) |

### 7c. Formalization Conventions ([ERRATA-AND-DEVIATIONS.md](ERRATA-AND-DEVIATIONS.md))
- Compositional interfaces (`hker` from `lem_poincare`, `hMain` from `thm_main` (i)) + unbundled `*OfSeeds` bridges.
- `[CompactSpace (closure Y)]` for `C(closure Y, ℝ)` norm + `FixedSeedTargetSeq` (with `TargetPartitionSeq` and `QuadratureSeq` specializations) indexed by `k : ℕ`.
- Pointwise narrow convergence `(H2)` at every `θ ∈ D` suffices alongside compact-uniform score convergence (upgrading automatically to continuous and compact-uniform narrow convergence via the mean-value mass-ratio bound in `tendstoUniformlyOn_discreteTarget_of_pointwise`).
- Explicit `φLp` witness avoiding `dite` fallbacks.
- Choice-free arbitrary balanced weights `w k θ` in `thm_derivatives` (shift-invariance eliminates zero-sum/`C¹` hypotheses on `w`).

---

## 8. Discontinuous Transport, Lifted Hessians, and Main Theorem 3

**Modules:**
- `LaguerreLaplacian/Jumps/Defs.lean` (namespace `LaguerreLaplacian`, pure Mathlib, zero custom axioms)
- `LaguerreLaplacian/External/Phase4External.lean` (namespace `LaguerreLaplacian`, 14 textbook axioms)
- `LaguerreLaplacian/Jumps/Forms.lean` (namespace `LaguerreLaplacian`, `sobolevH1On`, `jumpDomain`, `jumpQuadraticForm`, `targetEnergy`)
- `LaguerreLaplacian/Jumps/Structure{Basic,Charts,Boundary}.lean`, `JumpStructure.lean`, `LiftedHessian.lean`, `LiftedHessianPhi.lean`, `JumpLower.lean`, `JumpDense.lean`, `JumpRecovery.lean`, `MainJumps.lean`

### 8a. Key Definitions & Matrix Results (`Jumps/Defs.lean` & `Jumps/Forms.lean`)

| Declaration | File:Lines | Plain-English Gloss |
|---|---|---|
| `fderivMatrix`, `frobInner`, `outerProd`, `jacobianCodimOne`, `convexSubdiffOn`, `liftedHessianMatrix`, `liftedHessianPairing` | `Jumps/Defs.lean:52-95` | Matrix Fréchet derivative, Frobenius inner product, outer product, coordinate-free codimension-1 Jacobian `√(tr(adj(Mᵀ M)))`, convex subdifferential, and lifted Hessian pairing `∫_Ω tr(A · (adj R - (det R) I)) dw` + 4 proved matrix lemmas (`det_one_add_smul_liftedHessian`, `liftedHessian_matrix_posSemidef`, `adjugate_eq_zero_of_two_le_finrank_ker`, `adjugate_posSemidef_rank_one_ker`). |
| `projPerp`, `graphCylinder`, `IsBoundedLipschitzDomain`, `JumpTransportHypotheses`, `IsLocalC11Chart`, `IsRectifiableSet` | `Jumps/Defs.lean:474-790` | Coordinate-free Lipschitz domains and `C^{1,1}` graph charts on open tubes `{ξ | ‖projPerp u₀ ξ‖ < r}`, standing hypothesis `(J)` (`hyp:J`), and Federer rectifiable sets. |
| `TearGeometry.{jumpGradPhi, tearNormal, jumpSegment, traceMinus, tracePlus, traceJump, targetPullback}`, `sideTrace` | `Jumps/Defs.lean:544-730,980` | Canonical tear jump vector `[∇φ]`, normal `ν_Σ`, jump segment `I(x)`, Lebesgue-average one-sided traces (proved representative-independent), and target pullback `u = ∑ 1_{Ω_l} (ψ_l ∘ T)`. |
| `JumpStructureProps`, `JumpStructureProps.toTearGeometry` | `Jumps/Defs.lean:794-975` | `Prop`-valued bundle of `lem:jump-structure` (a)--(e) projecting cleanly to `TearGeometry d k`. |
| `sobolevH1On`, `weakGradOn`, `jumpDomain`, `jumpBilinForm`, `jumpQuadraticForm`, `dense_jumpDomain`, `targetEnergy` | `Jumps/Forms.lean:40-1650` | Componentwise Sobolev space `H¹(U)`, jump-form domain `D(Q_jump)`, continuum bulk + tear-jump quadratic form `Q_jump : NonnegQuadraticForm (Lp ℝ 2 S.μ)` (feeds `prop_convergence_L2` directly), proved density `dense_jumpDomain`, and target-space Dirichlet energy `E_target`. |

### 8b. Proved Discontinuous-Transport Theorems

| Theorem | File:Line | Manuscript Target | Custom `EXTERNAL` Axioms Used |
|---|---|---|---|
| `lem_jump_structure` | `Jumps/JumpStructure.lean:42` | Lemma 5.2 (`lem:jump-structure` (a)--(e)) | 12 (`Phase2External`/`Phase4External`) |
| `lem_lifted_hessian_a` | `Jumps/LiftedHessian.lean:1789` | Lemma B.1(a) (`lem:lifted-hessian`) | **1** (`ext_gauss_green_convex`; Part 1 uses 0) |
| `lem_lifted_hessian_b` | `Jumps/LiftedHessian.lean:1983` | Lemma B.1(b) (`lem:lifted-hessian`) | **1** (`ext_dacorogna_weak_continuity_minors`) |
| `lem_lifted_hessian_phi_a` | `Jumps/LiftedHessian.lean:2265` | Lemma B.2(a) (`lem:lifted-hessian-phi`) | **1** (`ext_area_formula`) |
| `lem_lifted_hessian_phi_b` (`_of_struct`) | `Jumps/LiftedHessianPhi.lean:1438` (`1225`) | Lemma B.2(b) (`lem:lifted-hessian-phi`) | 3 (`*_of_struct`) / 14 (unconditional) |
| `lem_jump_lower` (`_of_struct`) | `Jumps/JumpLower.lean:3513` (`3120`) | Lemma 5.3 (`lem:jump-lower`) | **2** (`*_of_struct`) / 14 (unconditional) |
| `lem_jump_dense` (`_of_struct`) | `Jumps/JumpDense.lean:3637` (`3556`) | Lemma B.3 (`lem:jump-dense`) | **5** (`*_of_struct`, no `ext_mollify_lipschitz`) / 16 (unconditional) |
| `lem_jump_recovery_a` (`_of_struct`) | `Jumps/JumpRecovery.lean:5997` (`5008`) | Lemma 5.4(a) (`lem:jump-recovery`) | 10 (`*_of_struct`) / 17 (unconditional) |
| `lem_jump_recovery_b` (`_of_struct`) | `Jumps/JumpRecovery.lean:6049` (`5846`) | Lemma 5.4(b) (`lem:jump-recovery`) | 16 (`*_of_struct`) / 22 (unconditional) |
| **`thm_jumps`** | `Jumps/MainJumps.lean:508` | **Main Theorem 3** (`thm:jumps`) | **22** (8 `Phase2External` + 14 `Phase4External`) |

### 8c. Discontinuous-Transport External Boundary (`External/Phase4External.lean`)

14 textbook/literature axioms (zero overlap with `Phase2External`, `Phase3External`, or Mathlib `v4.36.0`; see [EXTERNAL_THEOREMS.md](EXTERNAL_THEOREMS.md) for full citations): `ext_convex_subdiff_singleton_iff_hasGradientAt` (`L44`, `EXT-CVX-1a`), `ext_convex_ae_diff_and_continuous_gradient` (`L53`, `EXT-CVX-1b`), `ext_convex_subdiff_eq_closure_convexHull_grad_limits` (`L61`, `EXT-CVX-1c`), `ext_lipschitz_grad_distHessian` (`L74`, `EXT-CVX-3d`), `ext_alberti_ambrosio_cannarsa` (`L89`, `EXT-GMT-2`), `ext_convex_distSecondDeriv_null_of_hausdorff_zero` (`L102`, `EXT-GMT-3`), `ext_dacorogna_weak_continuity_minors` (`L115`, `EXT-GMT-4`), `ext_area_formula` (`L133`, `EXT-GMT-5a`), `ext_federer_coarea` (`L142`, `EXT-GMT-5b`), `ext_ziemer_zero_capacity` (`L158`, `EXT-GMT-6`), `ext_lipschitz_domain_trace_gauss_green` (`L170`, `EXT-PDE-2d`), `ext_lipschitz_domain_smooth_approx` (`L209`, `EXT-PDE-2e`), `ext_sobolevH1_truncation` (`L221`, `EXT-PDE-2f`), `ext_mollify_lipschitz` (`L233`, `EXT-PDE-2g`).

### 8d. Formalization Conventions ([ERRATA-AND-DEVIATIONS.md](ERRATA-AND-DEVIATIONS.md))
- Coordinate-free `IsBoundedLipschitzDomain` and cylindrically invariant `IsLocalC11Chart`.
- Canonical Lebesgue-average one-sided trace `sideTrace`.
- Coordinate-free codimension-1 Jacobian `jacobianCodimOne M = √(tr(adj(Mᵀ M)))`.
- `Prop`-valued `JumpStructureProps` with sorry-free `toTearGeometry`.
- Sequence indexing `T : ℕ → DiscreteTarget d Y` + choice-independent `targetPullback`.
