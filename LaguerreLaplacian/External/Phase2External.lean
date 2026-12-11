/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Transport.Defs

/-!
# Explicit Phase 2 `EXTERNAL` Literature Boundary

Approved 12-axiom literature boundary for Phase 2 (`docs/EXTERNAL_THEOREMS.md`). Every axiom is a
classical, textbook-cited theorem with full hypotheses; nothing already in Mathlib `v4.36.0` or
already discharged (`EXT-FA-1..3`, `EXT-CVX-2`) is axiomatized:

- `EXT-OT-1a/1b`: Kantorovich duality & existence of balanced discrete weights
  (Santambrogio 2015, Prop. 1.11; Kitagawa--Mérigot--Thibert 2019, Thm. 1.1);
- `EXT-OT-2`: Brenier--McCann pushforward & potential uniqueness
  (Santambrogio 2015, Thm. 1.17; McCann 1995);
- `EXT-OT-3`: Stability of Brenier/Kantorovich potentials under narrow target convergence
  (Santambrogio 2015, Thm. 1.52);
- `EXT-CVX-3a/3b/3c`: Convex distributional Hessian Radon measure, distributional lower bound iff
  strong convexity, and `W^{2,∞}_loc = C^{1,1}_loc` regularity under two-sided bounds
  (Evans--Gariepy 2015, Thm. 1.38, Sec. 6.3, Thm. 6.8; Evans 2010, Sec. 5.8.2);
- `EXT-PDE-1`: Gauss--Green divergence theorem on compact convex bodies
  (Evans--Gariepy 2015, Sec. 4.3, Thm. 4.15; Schneider 2014, Thm. 2.2.5);
- `EXT-PDE-2a/2b/2c`: Density of `C_c^∞(ℝ^d)` in `H^1(Ω)` on compact convex bodies, `H^1`
  mollification of compactly supported Lipschitz functions, and Ziemer's bi-Lipschitz pullback
  theorem (Evans--Gariepy 2015, Secs. 4.2.3, 4.4; Brezis 2011, Prop. 4.21; Ziemer 1989, Thm. 2.2.2);
- `EXT-GMT-1`: Brouwer Invariance of Domain in `ℝ^d` (Hatcher 2002, Thm. 2B.3).
-/

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Matrix MatrixOrder NNReal Pointwise
  RealInnerProductSpace

namespace LaguerreLaplacian

open Framework

section ExternalBoundary

/-- **`EXT-OT-1a` (Kantorovich duality — Santambrogio 2015, Prop. 1.11; `setting.tex:45`):**
For a source probability measure `S.μ` on compact `Ω` and a target probability measure `ν`
supported on compact `Y`, there exists a continuous Kantorovich potential `w` on `Y`. -/
axiom ext_kantorovich_duality_exists {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0) :
    ∃ w : EuclideanSpace ℝ (Fin d) → ℝ, IsKantorovichPotential S Y ν w

/-- **`EXT-OT-1b` (Semi-discrete Kantorovich duality & differentiability — Santambrogio 2015,
Prop. 1.11; Kitagawa--Mérigot--Thibert 2019, Thm. 1.1; `setting.tex:66-78`):**
Under `(H1)`, every discrete target `T` admits a balanced discrete Kantorovich potential `w`
with `μ(L^i(w)) = m^i` for all `i`. -/
axiom ext_semiDiscrete_balanced_exists {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    (T : DiscreteTarget d Y) :
    ∃ w : Fin T.n → ℝ, IsDiscreteKantorovichPotential S T w

/-- **`EXT-OT-2` (Brenier's theorem & McCann's uniqueness — Santambrogio 2015, Thm. 1.17;
McCann 1995; `setting.tex:121-124`):**
For `S.μ` with continuous positive density on compact convex `Ω` with nonempty interior and `ν`
supported on compact `Y`, any Brenier potential `φ` pushes `S.μ` forward to `ν` via `∇φ`,
and any two Brenier potentials differ by an additive constant on `Ω`. -/
axiom ext_brenier_mccann {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ₁ : IsBrenierPotential S Y ν φ₁) (hφ₂ : IsBrenierPotential S Y ν φ₂) :
    Measure.map (gradient φ₁) S.μ = ν ∧ ∃ c : ℝ, ∀ x ∈ S.Ω, φ₁ x = φ₂ x + c

/-- **`EXT-OT-3` (Stability of Brenier/Kantorovich potentials — Santambrogio 2015, Thm. 1.52;
`setting.tex:142-145`):**
Under `(H1)` and narrow target convergence `ν_k ⇀ ν` on compact `Y`, normalized Brenier
potentials `φ_k` for `ν_k` and `φ` for `ν` (`φ_k(x₀) = φ(x₀) = 0` for `x₀ ∈ int Ω`) satisfy
uniform convergence `φ_k → φ` on `Ω`. -/
axiom ext_kantorovich_stability {d : ℕ} (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    {νs : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ k, IsProbabilityMeasure (νs k)]
    (hνs : ∀ k, νs k Yᶜ = 0)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hconv : Tendsto (fun k => (νs k).toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ interior S.Ω)
    {φs : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hφs : ∀ k, IsBrenierPotential S Y (νs k) (φs k))
    (hφs_norm : ∀ k, φs k x₀ = 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    (hφ_norm : φ x₀ = 0) :
    TendstoUniformlyOn φs φ atTop S.Ω

/-- **`EXT-CVX-3a` (Convex distributional Hessian is a unique locally finite Radon measure —
Evans--Gariepy 2015, Thm. 6.8 & Thm. 1.38; `setting.tex:126-127`):**
For any convex function `φ` on an open set `U ⊂ ℝ^d` and direction `v ∈ ℝ^d`, there exists a
unique Borel measure `μ_v` on `ℝ^d` supported in `U`, finite on every compact `K ⊆ U`, representing
the nonnegative distribution `χ ↦ ∫ φ ∂_{vv} χ dx` on `𝓓(U, ℝ)`. -/
axiom ext_convex_distSecondDerivMeasure_existsUnique {d : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ConvexOn ℝ (U : Set _) φ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∃! μv : Measure (EuclideanSpace ℝ (Fin d)),
      μv (U : Set _)ᶜ = 0 ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ U → μv K < ⊤) ∧
      ∀ χ : 𝓓(U, ℝ), ∫ x, χ x ∂μv = ∫ x, φ x * secondDirDeriv χ v x ∂volume

/-- **`EXT-CVX-3b` (Distributional lower Hessian bound iff strong convexity —
Evans--Gariepy 2015, Sec. 6.3; Hörmander Thm. 4.1.4; `setting.tex:168`, `fourestimates.tex:238`):**
On a compact convex body `Ω ⊂ ℝ^d` with nonempty interior, a continuous function `φ` on `Ω`
satisfies `D²φ ≥ λ I` in the sense of distributions on `int Ω` if and only if `φ` is `λ`-strongly
convex on `Ω`. -/
axiom ext_distHessian_lower_iff_strongConvexOn {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_int : (interior Ω).Nonempty)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContinuousOn φ Ω) (lam : ℝ) :
    HasDistHessianLowerBound Ω φ lam ↔ StrongConvexOn Ω lam φ

/-- **`EXT-CVX-3c` (`W^{2,∞}_loc = C^{1,1}_loc` regularity under two-sided Hessian bounds —
Evans--Gariepy 2015, Sec. 6.3 & Thm. 6.8; Evans 2010, Sec. 5.8.2; `setting.tex:270`,
`fourestimates.tex:320`):**
On a compact convex body `Ω ⊂ ℝ^d` with nonempty interior, if `φ` is continuous on `Ω` and
satisfies `RegularTransportBounds Ω φ lam Lam` (`0 < λ ≤ Λ`, `λ I ≤ D²φ ≤ Λ I` on `int Ω`), then:
1. `φ` is `C¹` on `int Ω` and `∇φ` is `Λ`-Lipschitz on `int Ω`;
2. for a.e. `x ∈ int Ω`, `H(x) = hessianMatrix φ x` is symmetric and satisfies `λ I ≤ H(x) ≤ Λ I`;
3. for every direction `v`, `D²_{vv} φ = ⟪v, H(x) v⟫ dx` as a distribution on `int Ω`. -/
axiom ext_distHessian_twoSided_regularity {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_int : (interior Ω).Nonempty)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContinuousOn φ Ω)
    {lam Lam : ℝ} (hR : RegularTransportBounds Ω φ lam Lam) :
    ContDiffOn ℝ 1 φ (interior Ω) ∧
    LipschitzOnWith (Real.toNNReal Lam) (gradient φ) (interior Ω) ∧
    (∀ᵐ x ∂volume.restrict (interior Ω),
      (hessianMatrix φ x).IsHermitian ∧
      lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hessianMatrix φ x ∧
      hessianMatrix φ x ≤ Lam • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
    (∀ (v : EuclideanSpace ℝ (Fin d)) (χ : 𝓓(Opens.interior Ω, ℝ)),
      ∫ x, φ x * secondDirDeriv χ v x ∂volume =
        ∫ x in interior Ω, χ x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume)

/-- **`EXT-PDE-1` (Gauss--Green divergence theorem on compact convex bodies —
Evans--Gariepy 2015, Sec. 4.3 & Thm. 4.15; Schneider 2014, Thm. 2.2.5;
`fourestimates.tex:133,270`):**
For every compact convex body `K ⊂ ℝ^d` (`d ≥ 1`) with nonempty interior:
1. `μHE[d - 1] (frontier K) < ⊤`;
2. at `μHE[d - 1]`-a.e. `x ∈ frontier K`, there is a unique unit outward normal
   `IsOutwardUnitNormal K x u`;
3. any a.e. unit outward normal field `ν` on `frontier K` is `AEStronglyMeasurable` with respect
   to `μHE[d - 1].restrict (frontier K)`, and for every `F ∈ C¹(ℝ^d; ℝ^d)`,
   `∫ x in K, vecDiv F x ∂volume = ∫ x in frontier K, ⟪F x, ν x⟫ ∂μHE[d - 1]`. -/
axiom ext_gauss_green_convex {d : ℕ} [NeZero d]
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty) :
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (frontier K) < ⊤ ∧
    (∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier K)),
      ∃! u, IsOutwardUnitNormal K x u) ∧
    (∀ (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      (∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier K)),
        IsOutwardUnitNormal K x (ν x)) →
      AEStronglyMeasurable ν
        ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier K)) ∧
      ∀ (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), ContDiff ℝ 1 F →
        ∫ x in K, vecDiv F x ∂volume =
          ∫ x in frontier K, ⟪F x, ν x⟫ ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))

/-- **`EXT-PDE-2a` (Sobolev extension & smooth density on bounded convex domains —
Evans--Gariepy 2015, Sec. 4.4, Thms. 4.3 & 4.7; `fourestimates.tex:327`):**
For a compact convex body `Ω ⊂ ℝ^d` with nonempty interior (`S : SourceData d`),
restrictions of `C_c^∞(ℝ^d)` functions are dense in `SobolevH1 S`. -/
axiom ext_sobolevH1_dense_contDiff_compactSupport {d : ℕ} [NeZero d] (S : SourceData d)
    (u : SobolevH1 S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : EuclideanSpace ℝ (Fin d) → ℝ) (hv_diff : ContDiff ℝ ∞ v) (hv_supp : HasCompactSupport v),
      ‖(⟨⟨(contDiff_hasCompactSupport_mem_sobolevH1 S hv_diff hv_supp).choose.toLp,
        (contDiff_hasCompactSupport_mem_sobolevH1 S hv_diff hv_supp).choose_spec.1⟩⟩ :
        SobolevH1 S) - u‖ < ε

/-- **`EXT-PDE-2b` (`H¹` mollification of compactly supported Lipschitz functions —
Evans--Gariepy 2015, Sec. 4.2.3 & Thm. 4.2; Brezis 2011, Prop. 4.21; `fourestimates.tex:329`):**
Every compactly supported Lipschitz function `f : ℝ^d → ℝ` admits a weak gradient `g` on any
open set `V ⊂ ℝ^d` (agreeing with `gradient f` a.e.) and a sequence `ψ_k ∈ C_c^∞(ℝ^d)` with
`∫_V |ψ_k - f|² → 0` and `∫_V ‖∇ψ_k - g‖² → 0`. -/
axiom ext_sobolevH1_lipschitz_approx {d : ℕ}
    (V : Opens (EuclideanSpace ℝ (Fin d)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0}
    (hf_lip : LipschitzWith L f) (hf_supp : HasCompactSupport f) :
    HasWeakGradientOn V f (gradient f) ∧
    ∃ ψ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ k, ContDiff ℝ ∞ (ψ k) ∧ HasCompactSupport (ψ k)) ∧
      Tendsto (fun k => ∫ y in (V : Set _), (ψ k y - f y) ^ 2 ∂volume) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ y in (V : Set _), ‖gradient (ψ k) y - gradient f y‖ ^ 2 ∂volume)
        atTop (𝓝 0)

/-- **`EXT-PDE-2c` (Bi-Lipschitz pullback in `H¹` — Ziemer 1989, Thm. 2.2.2;
`fourestimates.tex:330`):**
If `U, V ⊂ ℝ^d` are open sets and `T : ℝ^d → ℝ^d` maps `U` onto `V` with two-sided Lipschitz
bounds `0 < λ ≤ Λ`, `λ ‖x - y‖ ≤ ‖T x - T y‖ ≤ Λ ‖x - y‖` on `U`, then for every `w` with weak
gradient `g_w` on `V`, `w ∘ T` has weak gradient `x ↦ (fderiv ℝ T x).adjoint (g_w (T x))` on `U`,
satisfying the explicit `L²` change-of-variables bounds
`∫_U |w(T x)|² dx ≤ λ⁻ᵈ ∫_V |w|² dy` and `∫_U ‖∇(w ∘ T)‖² dx ≤ Λ² λ⁻ᵈ ∫_V ‖g_w‖² dy`. -/
axiom ext_sobolevH1_bilipschitz_comp {d : ℕ}
    (U V : Opens (EuclideanSpace ℝ (Fin d)))
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam Lam : ℝ} (hlam : 0 < lam) (hlam_le : lam ≤ Lam)
    (himg : T '' (U : Set _) = (V : Set _))
    (hbilip : ∀ x ∈ (U : Set _), ∀ y ∈ (U : Set _),
      lam * ‖x - y‖ ≤ ‖T x - T y‖ ∧ ‖T x - T y‖ ≤ Lam * ‖x - y‖)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    {g_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hw : HasWeakGradientOn V w g_w) :
    HasWeakGradientOn U (w ∘ T) (fun x => (fderiv ℝ T x).adjoint (g_w (T x))) ∧
    (∫ x in (U : Set _), (w (T x)) ^ 2 ∂volume ≤
      lam⁻¹ ^ d * ∫ y in (V : Set _), (w y) ^ 2 ∂volume) ∧
    (∫ x in (U : Set _), ‖(fderiv ℝ T x).adjoint (g_w (T x))‖ ^ 2 ∂volume ≤
      Lam ^ 2 * lam⁻¹ ^ d * ∫ y in (V : Set _), ‖g_w y‖ ^ 2 ∂volume)

/-- **`EXT-GMT-1` (Brouwer Invariance of Domain — Hatcher 2002, Thm. 2B.3;
`fourestimates.tex:232`):**
If `U ⊂ ℝ^d` is open and `T : ℝ^d → ℝ^d` is continuous and injective on `U`, then `T '' U` is
open in `ℝ^d`. -/
axiom ext_invariance_of_domain {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hT_cont : ContinuousOn T U) (hT_inj : Set.InjOn T U) :
    IsOpen (T '' U)

end ExternalBoundary

end LaguerreLaplacian
