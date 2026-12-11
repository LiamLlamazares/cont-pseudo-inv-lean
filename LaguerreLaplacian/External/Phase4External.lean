/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.External.Phase2External
public import LaguerreLaplacian.Jumps.Defs
public import LaguerreLaplacian.Transport.Forms

/-!
# Explicit Phase 4 `EXTERNAL` Literature Boundary

Approved 14-axiom textbook literature boundary for Phase 4 (`docs/EXTERNAL_THEOREMS.md`),
with zero overlap with `External.Phase2External`, `External.Phase3External`, or Mathlib `v4.36.0`
(`EXT-CVX-2` and `EXT-CVX-4` are discharged internally in `Analysis.*`):

- `EXT-CVX-1a/1b/1c`: Rockafellar 1970, Thms. 25.1, 25.5, Cor. 25.5.1, Thm. 25.6;
- `EXT-CVX-3d`: Evans--Gariepy 2015, Thm. 4.5 & Sec. 6.3 (`C^{1,1}` distributional Hessian);
- `EXT-GMT-2`: Alberti--Ambrosio--Cannarsa 1992, Thm. 4.1, eqs. (4.1)--(4.2);
- `EXT-GMT-3`: Ambrosio--Fusco--Pallara 2000, Lem. 3.76 (BV derivative vanishes on `H^{d-1}`-null);
- `EXT-GMT-4`: Dacorogna 2008, Thm. 8.20 (weak continuity of minors);
- `EXT-GMT-5a/5b`: Evans--Gariepy Thm. 3.8 / Federer Thms. 3.2.3 & 3.2.22 (area & coarea);
- `EXT-GMT-6`: Ziemer 1989, Sec. 2.6 & Thm. 2.6.16 (zero Bessel `(1,2)`-capacity);
- `EXT-PDE-2d/2e/2f/2g`: Evans--Gariepy Secs. 4.2--4.4, Thms. 4.2, 4.4, 4.6, 4.7, 4.15 &
  Brezis Prop. 4.21 (trace + Gauss--Green, Lipschitz smooth approx, truncation, mollification).
-/

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Matrix MatrixOrder NNReal Pointwise
  RealInnerProductSpace

namespace LaguerreLaplacian

open Framework Analysis

section Phase4ExternalBoundary

/-- **`EXT-CVX-1a` (Singleton subdifferential iff differentiability — Rockafellar 1970, Thm. 25.1;
`appendices/liftedHessians.tex:47,74,86`).** -/
axiom ext_convex_subdiff_singleton_iff_hasGradientAt {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ConvexOn ℝ U f)
    {x p : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    HasGradientAt f p x ↔ convexSubdiffOn U f x = {p}

/-- **`EXT-CVX-1b` (A.e. differentiability and continuity of gradient on differentiability locus —
Rockafellar 1970, Thm. 25.5 & Cor. 25.5.1; `sections/discontinuoustransport.tex:7,14`,
`appendices/liftedHessians.tex:92`).** -/
axiom ext_convex_ae_diff_and_continuous_gradient {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ConvexOn ℝ U f) :
    volume { x ∈ U | ¬ DifferentiableAt ℝ f x } = 0 ∧
    ContinuousOn (gradient f) { x ∈ U | DifferentiableAt ℝ f x }

/-- **`EXT-CVX-1c` (Subdifferential as closed convex hull of limiting gradients —
Rockafellar 1970, Thm. 25.6; `appendices/liftedHessians.tex:72`).** -/
axiom ext_convex_subdiff_eq_closure_convexHull_grad_limits {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (hΦ : ConvexOn ℝ Set.univ Φ)
    (x : EuclideanSpace ℝ (Fin d)) :
    convexSubdiffOn Set.univ Φ x =
      closure (convexHull ℝ { p : EuclideanSpace ℝ (Fin d) |
        ∃ y : ℕ → EuclideanSpace ℝ (Fin d),
          (∀ n, DifferentiableAt ℝ Φ (y n)) ∧
          Tendsto y atTop (𝓝 x) ∧
          Tendsto (fun n => gradient Φ (y n)) atTop (𝓝 p) })

/-- **`EXT-CVX-3d` (Distributional Hessian of a `C^{1,1}` function on an open set equals its
pointwise a.e. derivative — Evans--Gariepy 2015, Thm. 4.5 & Sec. 6.3;
`appendices/liftedHessians.tex:50`).** -/
axiom ext_lipschitz_grad_distHessian {d : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {Lam : ℝ≥0}
    (hφ_c1 : ContDiffOn ℝ 1 φ (U : Set _))
    (hφ_lip : LipschitzOnWith Lam (gradient φ) (U : Set _)) :
    (∀ᵐ x ∂volume.restrict (U : Set _),
      (hessianMatrix φ x).IsHermitian ∧
      hessianMatrix φ x ≤ (Lam : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
    ∀ (v : EuclideanSpace ℝ (Fin d)) (χ : 𝓓(U, ℝ)),
      ∫ x, φ x * secondDirDeriv χ v x ∂volume =
        ∫ x in (U : Set _), χ x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume

/-- **`EXT-GMT-2` (Singular set dimension & Hausdorff measure bound for convex functions —
Alberti--Ambrosio--Cannarsa 1992, Thm. 4.1, eqs. (4.1)--(4.2);
`appendices/liftedHessians.tex:109-117,247`).** -/
axiom ext_alberti_ambrosio_cannarsa {d : ℕ} (m : ℕ) (hm1 : 1 ≤ m) (hmd : m ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0}
    (hu_conv : ConvexOn ℝ Set.univ u) (hu_lip : LipschitzWith L u) :
    let Sm := { x ∈ U | m ≤ Module.finrank ℝ (vectorSpan ℝ (convexSubdiffOn Set.univ u x)) }
    (∃ E : ℕ → Set (EuclideanSpace ℝ (Fin d)),
      Sm ⊆ ⋃ n, E n ∧ ∀ n, (μHE[d - m] : Measure (EuclideanSpace ℝ (Fin d))) (E n) < ⊤) ∧
    ∫⁻ x in Sm, (μHE[m] : Measure (EuclideanSpace ℝ (Fin d))) (convexSubdiffOn Set.univ u x)
      ∂(μHE[d - m] : Measure (EuclideanSpace ℝ (Fin d))) < ⊤

/-- **`EXT-GMT-3` (BV derivative vanishes on `H^{d-1}`-null sets —
Ambrosio--Fusco--Pallara 2000, Lem. 3.76; `appendices/liftedHessians.tex:227`).** -/
axiom ext_convex_distSecondDeriv_null_of_hausdorff_zero {d : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ConvexOn ℝ (U : Set _) φ)
    (v : EuclideanSpace ℝ (Fin d))
    {N : Set (EuclideanSpace ℝ (Fin d))} (hN_meas : MeasurableSet N) (hN_sub : N ⊆ (U : Set _))
    (hN_null : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) N = 0) :
    distSecondDerivMeasure U φ hφ v N = 0

/-- **`EXT-GMT-4` (Weak continuity of minors — Dacorogna 2008, Thm. 8.20;
`appendices/liftedHessians.tex:309`).**
For uniformly `L`-Lipschitz maps `R_n → R` uniformly on a ball `B ⊂ ℝ^d` (hence weakly in
`W^{1,2d}(B)`), the `d`-minor `det(DR_n)` and all `(d-1)`-minors (entries of `adj(DR_n)`)
converge weakly in `L²(B)` to those of `DR`. -/
axiom ext_dacorogna_weak_continuity_minors {d : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    {L : ℝ≥0}
    {R_n : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hRn_lip : ∀ n, LipschitzWith L (R_n n)) (hR_lip : LipschitzWith L R)
    (hconv : TendstoUniformlyOn R_n R atTop (Metric.ball x₀ r))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2 (volume.restrict (Metric.ball x₀ r))) :
    Tendsto (fun n => ∫ w in Metric.ball x₀ r, g w * (fderivMatrix (R_n n) w).det ∂volume)
      atTop (𝓝 (∫ w in Metric.ball x₀ r, g w * (fderivMatrix R w).det ∂volume)) ∧
    ∀ a b : Fin d,
      Tendsto
        (fun n => ∫ w in Metric.ball x₀ r, g w * (fderivMatrix (R_n n) w).adjugate a b ∂volume)
        atTop (𝓝 (∫ w in Metric.ball x₀ r, g w * (fderivMatrix R w).adjugate a b ∂volume))

/-- **`EXT-GMT-5a` (Area formula for injective Lipschitz maps in `ℝ^d` —
Evans--Gariepy 2015, Sec. 3.3, Thm. 3.8; Federer 1969, Thm. 3.2.3;
`appendices/liftedHessians.tex:333,351`).** -/
axiom ext_area_formula {d : ℕ}
    {S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0}
    (hS_lip : LipschitzWith L S)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hS_inj : Set.InjOn S A)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IntegrableOn g (S '' A) volume) :
    ∫ p in A, g (S p) * |(fderivMatrix S p).det| ∂volume = ∫ w in S '' A, g w ∂volume

/-- **`EXT-GMT-5b` (Federer coarea formula for Lipschitz maps onto `(H^{d-1}, d-1)`-rectifiable
sets — Federer 1969, Thm. 3.2.22; `appendices/liftedHessians.tex:366-393`).** -/
axiom ext_federer_coarea {d : ℕ} (hd : 2 ≤ d)
    {W E : Set (EuclideanSpace ℝ (Fin d))}
    (hW_meas : MeasurableSet W) (hW_fin : volume W < ⊤)
    (hE_rect : IsRectifiableSet (d - 1) E)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0}
    (hG_lip : LipschitzWith L G) (hG_maps : G '' W ⊆ E)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ M : ℝ, ∀ p ∈ W, |g p| ≤ M) :
    ∫ p in W, g p * jacobianCodimOne (fderivMatrix G p) ∂volume =
      ∫ x in E,
        (∫ p in W ∩ G ⁻¹' {x}, g p ∂(μHE[1] : Measure (EuclideanSpace ℝ (Fin d))))
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))

/-- **`EXT-GMT-6` (Zero Bessel `(1,2)` / `H¹`-capacity of compact sets with `σ`-finite
`H^{d-2}`-measure — Ziemer 1989, Sec. 2.6 & Thm. 2.6.16;
`appendices/liftedHessians.tex:414-415`).** -/
axiom ext_ziemer_zero_capacity {d : ℕ} (hd : 2 ≤ d)
    {Z : Set (EuclideanSpace ℝ (Fin d))} (hZ_comp : IsCompact Z)
    (hZ_sf : ∃ E : ℕ → Set (EuclideanSpace ℝ (Fin d)),
      Z ⊆ ⋃ n, E n ∧ ∀ n, (μHE[d - 2] : Measure (EuclideanSpace ℝ (Fin d))) (E n) < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ x ∈ Z, 1 ≤ f x) ∧
      (∫ x, (f x) ^ 2 ∂volume) + (∫ x, ‖gradient f x‖ ^ 2 ∂volume) ≤ ε ^ 2

/-- **`EXT-PDE-2d` (Trace theorem, `L¹`-Lebesgue-point trace characterization, and Gauss--Green
formula on bounded Lipschitz domains — Evans--Gariepy 2015, Sec. 4.3, Thms. 4.6 & 4.15;
`sections/discontinuoustransport.tex:209-217`, `appendices/liftedHessians.tex:219,447`).** -/
axiom ext_lipschitz_domain_trace_gauss_green {d : ℕ} (hd : 2 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsBoundedLipschitzDomain U) :
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (frontier U) < ⊤ ∧
    ∃ (C : ℝ) (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      0 ≤ C ∧
      AEStronglyMeasurable ν
        ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier U)) ∧
      (∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier U)),
        ‖ν x‖ = 1) ∧
      (∀ (x₀ u : EuclideanSpace ℝ (Fin d)) (r s₀ : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ),
        ‖u‖ = 1 → 0 < r → 0 < s₀ →
        (∀ ξ, h (projPerp u ξ) = h ξ) →
        ContDiffOn ℝ 1 h { ξ | ‖projPerp u ξ‖ < r } →
        (∀ ξ, ‖projPerp u ξ‖ < r → |h ξ| < s₀ / 2) →
        (∀ x ∈ graphCylinder x₀ u r s₀, x ∈ U ↔ ⟪x - x₀, u⟫ < h (projPerp u (x - x₀))) →
        ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (frontier U ∩ graphCylinder x₀ u r s₀)),
          let ξ := projPerp u (x - x₀)
          ν x = ‖u - gradient h ξ‖⁻¹ • (u - gradient h ξ)) ∧
      ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ}
        {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
        HasWeakGradientOn ⟨U, hU.1⟩ u g →
        (∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier U)),
          Tendsto (fun r => ⨍ y in Metric.ball x r ∩ U, |u y - sideTrace U u x| ∂volume)
            (𝓝[>] 0) (𝓝 0)) ∧
        MemLp (sideTrace U u) 2
          ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier U)) ∧
        (∫ x in frontier U, (sideTrace U u x) ^ 2
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) ≤
          C * ((∫ x in U, (u x) ^ 2 ∂volume) + (∫ x in U, ‖g x‖ ^ 2 ∂volume))) ∧
        (∀ ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          - ∫ x in U, u x * vecDiv ψ x ∂volume =
            (∫ x in U, ⟪g x, ψ x⟫ ∂volume) -
            ∫ x in frontier U, sideTrace U u x * ⟪ψ x, ν x⟫
              ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))

/-- **`EXT-PDE-2e` (Sobolev extension & smooth approximation on bounded Lipschitz domains —
Evans--Gariepy 2015, Sec. 4.4, Thms. 4.2 & 4.7; `appendices/liftedHessians.tex:441`).** -/
axiom ext_lipschitz_domain_smooth_approx {d : ℕ} (hd : 2 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsBoundedLipschitzDomain U)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : HasWeakGradientOn ⟨U, hU.1⟩ u g) :
    ∃ ψ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ n, ContDiff ℝ ∞ (ψ n) ∧ HasCompactSupport (ψ n)) ∧
      Tendsto (fun n => ∫ x in U, (ψ n x - u x) ^ 2 ∂volume) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x in U, ‖gradient (ψ n) x - g x‖ ^ 2 ∂volume) atTop (𝓝 0)

/-- **`EXT-PDE-2f` (Stampacchia truncation in `H¹` — Evans--Gariepy 2015, Sec. 4.2.2, Thm. 4.4;
`appendices/liftedHessians.tex:424-427`).** -/
axiom ext_sobolevH1_truncation {d : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : HasWeakGradientOn U u g) {M : ℝ} (hM : 0 ≤ M) :
    HasWeakGradientOn U
      (fun x => max (-M) (min M (u x)))
      (fun x => if |u x| ≤ M then g x else 0)

/-- **`EXT-PDE-2g` (Standard mollification of compactly supported Lipschitz functions with
scale-localized support and `L²` gradient convergence — Brezis 2011, Prop. 4.21;
Evans--Gariepy 2015, Secs. 4.2.1 & 4.2.3; `appendices/liftedHessians.tex:422,435-447`).** -/
axiom ext_mollify_lipschitz {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0}
    (hw_lip : LipschitzWith L w) (hw_supp : HasCompactSupport w) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ ε, 0 < ε → ContDiff ℝ ∞ (ψ ε) ∧ HasCompactSupport (ψ ε)) ∧
      (∀ ε, 0 < ε → ∀ p, |ψ ε p - w p| ≤ (L : ℝ) * ε) ∧
      (∀ ε, 0 < ε → ∀ p, (∀ q ∈ Metric.ball p ε, w q = 0) → ψ ε p = 0) ∧
      (∀ ε, 0 < ε → ∫ p, ‖gradient (ψ ε) p‖ ^ 2 ∂volume ≤ ∫ p, ‖gradient w p‖ ^ 2 ∂volume) ∧
      Tendsto (fun ε => ∫ p, ‖gradient (ψ ε) p - gradient w p‖ ^ 2 ∂volume) (𝓝[>] 0) (𝓝 0)

end Phase4ExternalBoundary

end LaguerreLaplacian

end
