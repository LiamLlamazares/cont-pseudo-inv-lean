# Formalization Architecture & Dependency Map

**Manuscript:** *Limits of Laguerre graph Laplacians and transport derivatives* (Théo Lavier and Liam Llamazares)
**Toolchain:** Lean `v4.36.0` / Mathlib `v4.36.0`

---

## 1. Theorem Dependency Graph

Arrows point from prerequisites to results they support.

```mermaid
flowchart BT
    %% Standing Assumptions
    H1["Assumption (H1): Convex source, continuous positive rho, compact target, distinct seeds"]
    H2["Assumption (H2): Narrow convergence nu_N -> nu"]
    R["Assumption (R): lambda I <= D^2 phi <= Lambda I"]
    J["Assumption (J): Separated Lipschitz Y_i, lambda I <= D^2 phi, piecewise monotonicity, 3-set condition"]

    %% Abstract Framework (Appendix A)
    PropConv["Prop A.1 (prop_convergence_L2): Abstract form convergence -> solutions, eigenvalues, projections"]

    %% Four Estimates (Section 3)
    LemPoinc["Lem 3.1 (lem_poincare): Translation est. & uniform discrete Poincare"]
    LemComp["Lem 3.2 (lem_compactness): Ball-averaging compactness in L^2(mu)"]
    LemLowA["Lem 3.3(a) (lem_lower_bound_a): General dual lower bound Q_tilde"]
    LemLowB["Lem 3.3(b) (lem_lower_bound_b): Q_tilde = Q on H^1(Omega)"]
    LemGeom["Lem 3.5 (lem_sample_geometry): Cell shrinkage r_N -> 0 & boundary-layer energy -> 0"]
    LemRec["Lem 3.6 (lem_recovery): Pulled-back seed recovery & H^1 density"]

    %% Regular Transport Main Results (Section 2 & 3)
    ThmMain["Main Thm 1 (thm_main): Regular transport solutions & spectra"]
    CorEuc["Cor 2.1 (thm_main_euclidean_spectrum): Euclidean spectrum & N*lambda_2 -> lambda_2"]

    %% Transport Derivatives & Inference (Section 4)
    LemDiscDeriv["Lem 4.1 (lem_review_discrete_derivative): Weight C^1 via IFT & d_theta phi_N = I_N u_N"]
    LemObs["Lem 4.2 (lem_review_observations): IBP for averaged observations S(theta)"]
    ThmDeriv["Main Thm 2 (thm_derivatives_unconditional): C^1 limit potential & uniform derivative convergence"]
    CorGauss["Cor 4.5 (thm_derivatives_gaussian_inference_unconditional): Nonlinear & affine TV/Hellinger posteriors"]

    %% Discontinuous Transport Tools (Appendix B) & Section 5
    LemJumpStruct["Lem 5.2 (lem_jump_structure): Tear Sigma C^{1,1}, junctions H^{d-2}, D^2 phi jump"]
    LemLiftHess["Lem B.1 (lem_lifted_hessian): Facet*segment Gamma_{phi_N} & weak-* continuity"]
    LemLiftPhi["Lem B.2 (lem_lifted_hessian_phi): Target adj(D^2 phi*) & bulk+surface splitting"]
    LemJumpLow["Lem 5.3 (lem_jump_lower): Dual lower bound with interface term"]
    LemJumpDense["Lem B.3 (lem_jump_dense): Zero-capacity cutoff & piecewise Lipschitz density"]
    LemLiftLip["Lem B.4 (jump_lift_lipschitz): Affine lift to target is Lipschitz"]
    LemJumpRec["Lem 5.4 (lem_jump_recovery): Target sampling + lift recovery under (J)"]
    ThmJumps["Main Thm 3 (thm_jumps): Discontinuous transport solutions & spectra"]

    %% Edges: Regular transport
    H1 --> LemPoinc
    H1 --> LemComp
    LemPoinc --> LemComp
    H1 --> LemLowA
    H2 --> LemLowA
    LemLowA --> LemLowB
    R --> LemLowB
    H1 --> LemGeom
    H2 --> LemGeom
    R --> LemGeom
    LemGeom --> LemRec
    LemLowB --> LemRec
    R --> LemRec

    PropConv --> ThmMain
    LemPoinc --> ThmMain
    LemComp --> ThmMain
    LemLowB --> ThmMain
    LemRec --> ThmMain
    ThmMain --> CorEuc

    %% Edges: Transport derivatives
    H1 --> LemDiscDeriv
    LemPoinc --> LemDiscDeriv
    LemDiscDeriv --> ThmDeriv
    LemObs --> ThmDeriv
    ThmMain --> ThmDeriv
    ThmDeriv --> CorGauss

    %% Edges: Discontinuous transport
    H1 --> LemJumpStruct
    J --> LemJumpStruct
    H1 --> LemLiftHess
    H1 --> LemLiftPhi
    J --> LemLiftPhi
    LemJumpStruct --> LemLiftPhi
    LemLowA --> LemJumpLow
    LemJumpStruct --> LemJumpLow
    LemJumpStruct --> LemJumpDense
    LemJumpStruct --> LemLiftLip
    LemGeom --> LemJumpRec
    LemJumpStruct --> LemJumpRec
    LemLiftHess --> LemJumpRec
    LemLiftPhi --> LemJumpRec
    LemJumpDense --> LemJumpRec
    LemLiftLip --> LemJumpRec
    LemJumpLow --> LemJumpRec

    PropConv --> ThmJumps
    LemPoinc --> ThmJumps
    LemComp --> ThmJumps
    LemJumpLow --> ThmJumps
    LemJumpRec --> ThmJumps
```

---

## 2. Module Layout

```text
LaguerreLaplacian.lean                  Root aggregator importing all modules
LaguerreLaplacian/
├── Basic.lean                          Base module
├── Analysis/                           Discharged textbook analysis (0 custom axioms)
│   ├── HilbertSchmidtCompact.lean        Hilbert--Schmidt integral operator compactness
│   ├── MoreauProximal.lean               Moreau proximal map / resolvent & symmetry of D(∇g)
│   └── StronglyConvexConjugate.lean      Legendre--Fenchel duality & cocoercivity
├── Framework/                          Abstract form convergence (Prop. A.1; 0 custom axioms)
│   ├── Defs.lean                         NonnegQuadraticForm, associatedOperator, minMaxEigenvalue
│   ├── WeakCompactness.lean              Hilbert weak compactness helpers
│   ├── Variational.lean                  Closedness & mean-zero Γ-minimization
│   ├── Resolvent.lean                    Riesz shifted resolvent R = (1 + L)⁻¹, self-adjointness
│   ├── CompactSpectrum.lean              Courant--Fischer min-max & eigenvalue convergence
│   ├── Spectral.lean                     Weierstrass spectral projection convergence
│   └── Convergence.lean                  prop_convergence & prop_convergence_L2
├── Spectra/
│   └── EuclideanSpectrum.lean            WeightedVec, massNormalizedOp, Cor. 2.1 (0 custom axioms)
├── Inference/
│   └── GaussianInference.lean            Nonlinear TV/Hellinger & affine posteriors, Cor. 4.5 (0 custom axioms)
├── External/                           Isolated classical literature boundary (29 axioms total)
│   ├── Phase2External.lean               12 axioms (OT stability, convex D²φ, Gauss--Green, H¹, Invariance of Domain)
│   ├── Phase3External.lean               3 axioms (KMT semi-discrete C¹/C² calculus, Lipschitz IBP)
│   └── Phase4External.lean               14 axioms (Rockafellar subdiff, AAC, Dacorogna, area/coarea, Ziemer, traces)
├── Transport/                          Regular transport & Four Estimates (Main Thm. 1)
│   ├── Defs.lean                         (H1)/(R), Laguerre cells/Laplacian, H¹(Ω)
│   ├── Forms.lean                        dualLowerForm & regularQuadraticForm
│   ├── PoincareCompactness.lean          Eq. (3.1), Lems. 3.1--3.2 (0 custom axioms)
│   ├── CentroidsExample.lean             Ex. 3.4 1D centroid counterexample (0 custom axioms)
│   ├── DiscreteHessian.lean              Facet-measure Hessian D²φ_N & weak-* convergence
│   ├── LowerBound.lean                   Lem. 3.3 (a)--(b)
│   ├── SampleGeometry.lean               Lem. 3.5 cell shrinkage & boundary-layer energy
│   ├── Recovery.lean                     Lem. 3.6 (a)--(b) pulled-back seed recovery
│   └── MainTheorem.lean                  thm_main, thm_main_euclidean_spectrum, & unconditional Thm 2 / Rmk 4.4 / Cor 4.5
├── Derivatives/                        Transport derivatives & observations (Main Thm. 2)
│   ├── Defs.lean                         FixedSeedTargetSeq, TargetPartitionSeq, QuadratureSeq, scorePullbackLp, obsVec
│   ├── DiscreteDerivative.lean           Lem. 4.1 weight C¹ & potential derivative
│   ├── Observations.lean                 Lem. 4.2 IBP for averaged observations
│   └── TransportDerivatives.lean         thm_derivatives, thm_derivatives_gaussian_inference, & Rmk. 4.4 (a)--(b)
└── Jumps/                              Discontinuous transport & lifted Hessians (Main Thm. 3)
    ├── AffineLiftLipschitz.lean          Lem. B.4 affine lift Lipschitzness (0 custom axioms)
    ├── Defs.lean                         Lifted Hessian matrix algebra, (J), TearGeometry, sideTrace
    ├── Forms.lean                        sobolevH1On, jumpDomain, jumpQuadraticForm, dense_jumpDomain
    ├── StructureBasic.lean               Lem. 5.2 (a)--(c)
    ├── StructureCharts.lean              Lem. 5.2 (d) local C^{1,1} charts & D²φ jump
    ├── StructureBoundary.lean            Lem. 5.2 (e) boundary tear measure bound
    ├── JumpStructure.lean                Assembled Lem. 5.2
    ├── LiftedHessian.lean                Lems. B.1 (a)--(b) & B.2 (a)
    ├── LiftedHessianPhi.lean             Lem. B.2 (b) bulk-plus-surface splitting
    ├── JumpLower.lean                    Lem. 5.3 lower bound with jump interface term
    ├── JumpDense.lean                    Lem. B.3 zero-capacity cutoff & piecewise Lipschitz density
    ├── JumpRecovery.lean                 Lem. 5.4 (a)--(b) target-space recovery
    └── MainJumps.lean                    thm_jumps
```

---

## 3. Mathlib `v4.36.0` Ingredients Used vs. External Literature Boundary

### Proved directly on Mathlib `v4.36.0`
- **Hilbert spaces & spectral theory:** Riesz representation, infinite-dimensional spectral theorem for compact self-adjoint operators (`Analysis/InnerProductSpace/Spectrum.lean`), unbounded self-adjoint operators (`LinearPMap.lean`), Weierstrass polynomial approximation, and internal proofs of form representation (`EXT-FA-1`), Courant--Fischer min-max (`EXT-FA-2`), and Hilbert--Schmidt compactness (`EXT-FA-3`).
- **Convex analysis & calculus:** Rademacher's theorem (`Analysis/Calculus/Rademacher.lean`), $C^k$ Inverse/Implicit Function Theorem (`ImplicitContDiff.lean`), strong convexity, smooth partitions of unity / `ContDiffBump`, and internal proofs of strongly convex Legendre--Fenchel duality (`EXT-CVX-2`) and Moreau's proximal map (`EXT-CVX-4`).
- **Measure theory & probability:** Portmanteau theorem and narrow convergence (`ProbabilityMeasure.lean`), Euclidean-normalized Hausdorff measure `μHE[d-1]`, Bochner integration, dominated convergence, and tilted probability measures (`Measure.tilted`).

### Isolated in `LaguerreLaplacian/External/` (29 axioms)
Standard textbook theorems not yet in Mathlib `v4.36.0` (specifically semi-discrete optimal transport stability & regularity from Santambrogio and Kitagawa--Mérigot--Thibert, convex distributional Hessian regularity from Evans--Gariepy, Gauss--Green and $H^1$ trace/extension/density on convex & Lipschitz domains from Evans--Gariepy, Brezis, and Ziemer, Invariance of Domain from Hatcher, convex singular-set dimension from Alberti--Ambrosio--Cannarsa, weak continuity of minors from Dacorogna, and the area/coarea formulas from Federer) are declared explicitly in [LaguerreLaplacian/External/](../LaguerreLaplacian/External/) and indexed with full citations in [EXTERNAL_THEOREMS.md](EXTERNAL_THEOREMS.md).
