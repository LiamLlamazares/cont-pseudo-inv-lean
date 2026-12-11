/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Derivatives.Defs
public import LaguerreLaplacian.External.Phase2External

/-!
# Explicit Phase 3 `EXTERNAL` Literature Boundary

Approved 3-axiom incremental literature boundary for Phase 3 (`docs/EXTERNAL_THEOREMS.md`), built
directly on top of `LaguerreLaplacian.External.Phase2External` (reusing `ext_brenier_mccann`,
`ext_kantorovich_stability`, and `ext_semiDiscrete_balanced_exists` without duplication):

- `EXT-OT-1b` (gradient half): Fréchet derivative `∂_{w^i} K(w) = m^i - μ(L^i(w))` of the
  semi-discrete Kantorovich functional (Santambrogio 2015, Prop. 1.11;
  Kitagawa--Mérigot--Thibert 2019, Thm. 1.1);
- `EXT-OT-4`: `C¹` regularity and graph-Laplacian Jacobian of the semi-discrete cell-mass map
  at positive-mass weights (Kitagawa--Mérigot--Thibert 2019, Props. 4.5, B.1, B.3;
  de Gournay--Kahn--Lebrat 2019, Thm. 1 & Prop. 1.1);
- `EXT-PDE-1b`: Gauss--Green integration by parts for Lipschitz potentials and `C¹(Ω)` vector
  fields on compact convex bodies (Evans--Gariepy 2015, Secs. 4.2--4.3 & Thm. 4.15;
  Schneider 2014, Thm. 2.2.5).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Gradient Matrix NNReal RealInnerProductSpace
open LaguerreLaplacian

namespace LaguerreLaplacian.Derivatives

section Phase3ExternalBoundary

/-- Convenience bridge: existence of a balanced discrete weight vector for unbundled seeds `(z, m)`,
derived directly from `Phase2External.ext_semiDiscrete_balanced_exists`. -/
lemma semiDiscrete_balanced_exists_ofSeeds {d N : ℕ}
    (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (hz : Function.Injective z)
    (m : Fin N → ℝ) (hm_pos : ∀ i, 0 < m i) (hm_sum : ∑ i, m i = 1) :
    ∃ w : Fin N → ℝ, cellMassMap S z w = m := by
  let T := discreteTargetOfSeeds z hz m hm_pos hm_sum
  obtain ⟨w, hw⟩ := ext_semiDiscrete_balanced_exists S T
  exact ⟨w, (cellMassMap_eq_iff_isDiscreteKantorovichPotential S T w).mpr hw⟩

/-- **`EXT-OT-1b` (Semi-discrete Kantorovich `C¹` gradient — Santambrogio 2015, Prop. 1.11;
Kitagawa--Mérigot--Thibert 2019, Thm. 1.1; `sections/setting.tex:66-78`):**
Under `(H1)`, for distinct seeds `z : Fin N → ℝ^d` and positive probability masses `m`, the
semi-discrete Kantorovich functional `K` is Fréchet differentiable everywhere with
`∂_{w^i} K(w) = m^i - μ(L^i(w))`. -/
axiom ext_semiDiscrete_kantorovich_hasFDerivAt {d N : ℕ} [NeZero N]
    (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (hz : Function.Injective z)
    (m : Fin N → ℝ) (hm_pos : ∀ i, 0 < m i) (hm_sum : ∑ i, m i = 1)
    (w : Fin N → ℝ) :
    HasFDerivAt (kantorovichFunctionalOfSeeds S z m) (kantorovichGradCLM S z m w) w

/-- **`EXT-OT-4` (Semi-discrete cell-mass `C¹` regularity and Jacobian formula —
Kitagawa--Mérigot--Thibert 2019, Props. 4.5, B.1, B.3; de Gournay--Kahn--Lebrat 2019,
Thm. 1 & Prop. 1.1; `sections/setting.tex:187-196`, `sections/applications.tex:29`):**
Under `(H1)` and distinct seeds `z`, at every weight vector `w` whose Laguerre cells all have
positive `μ`-mass, the cell-mass map `G(w) = (μ(L^i(w)))_i` is `C¹` at `w` with Fréchet
derivative equal to the symmetric weighted graph Laplacian `L_N(w)`. -/
axiom ext_semiDiscrete_cellMass_contDiff {d N : ℕ} [NeZero d] [NeZero N]
    (S : SourceData d)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (hz : Function.Injective z)
    {w : Fin N → ℝ} (hw_pos : ∀ i, 0 < S.μ (laguerreCellOfSeeds S.Ω z w i)) :
    ContDiffAt ℝ 1 (cellMassMap S z) w ∧
    HasFDerivAt (cellMassMap S z)
      (Matrix.toLin' (graphLaplacianOfSeeds S z w)).toContinuousLinearMap w

/-- **`EXT-PDE-1b` (Gauss--Green integration by parts for Lipschitz potentials on convex bodies —
Evans--Gariepy 2015, Secs. 4.2--4.3 & Thm. 4.15; Schneider 2014, Thm. 2.2.5;
`sections/applications.tex:49`):**
For every compact convex body `Ω ⊂ ℝ^d` (`d ≥ 1`) with nonempty interior:
1. `μHE[d - 1] (frontier Ω) < ⊤` and `μHE[d - 1]`-a.e. boundary point has a unique outward
   unit normal `IsOutwardUnitNormal Ω x u`;
2. for any a.e. outward unit normal field `ν`, any `F ∈ C¹(Ω; ℝ^d)`, and any Lipschitz
   `φ : ℝ^d → ℝ` on `Ω`,
   `∫_Ω ⟪F, ∇φ⟫ dx + ∫_Ω φ div_Ω F dx = ∫_{∂Ω} φ ⟪F, ν⟫ dH^{d-1}`. -/
axiom ext_gauss_green_ibp_lipschitz {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_int : (interior Ω).Nonempty) :
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (frontier Ω) < ⊤ ∧
    (∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier Ω)),
      ∃! u, IsOutwardUnitNormal Ω x u) ∧
    (∀ (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      (∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier Ω)),
        IsOutwardUnitNormal Ω x (ν x)) →
      ∀ (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), ContDiffOn ℝ 1 F Ω →
      ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ), (∃ L : ℝ≥0, LipschitzOnWith L φ Ω) →
        (∫ x in Ω, ⟪F x, gradient φ x⟫ ∂volume) +
          (∫ x in Ω, φ x * vecDivOn Ω F x ∂volume) =
        ∫ x in frontier Ω, φ x * ⟪F x, ν x⟫
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))

end Phase3ExternalBoundary

end LaguerreLaplacian.Derivatives

end
