/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Analysis.StronglyConvexConjugate
public import LaguerreLaplacian.Jumps.AffineLiftLipschitz
public import LaguerreLaplacian.Transport.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Phase 4 Core Definitions, Lifted Hessian Matrix Gems, and Tear Geometry (`hyp:J`)

Canonical sorry-free, pure-Mathlib definitions and proved algebraic/geometric lemmas for
discontinuous transport (*"Limits of Laguerre graph Laplacians and transport derivatives"*,
Lavier & Llamazares):

- **Section 1 (`MatrixAndLiftedHessian`):** `fderivMatrix`, `frobInner`, `outerProd`,
  `jacobianCodimOne`, `convexSubdiffOn`, `liftedHessianMatrix`, `liftedHessianPairing`, and the
  4 proved linear-algebra gems (`det_one_add_smul_liftedHessian`,
  `liftedHessian_matrix_posSemidef`, `adjugate_eq_zero_of_two_le_finrank_ker`,
  `adjugate_posSemidef_rank_one_ker`).
- **Section 2 (`DiscontinuousGeometry`):** coordinate-free `IsBoundedLipschitzDomain`,
  `JumpTransportHypotheses` (`hyp:J`), `TearGeometry.{jumpGradPhi, tearNormal, jumpSegment,
  traceMinus, tracePlus, traceJump, targetPullback}` with full characterizations, canonical
  Lebesgue-average `sideTrace`, `IsLocalC11Chart`, `IsRectifiableSet`, `JumpStructureProps`,
  `JumpStructureProps.toTearGeometry`, and `discreteBrenierPotential_{convexOn, continuous}`.

Depends ONLY on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Matrix MatrixOrder NNReal Pointwise
  RealInnerProductSpace

namespace LaguerreLaplacian

open Framework Analysis

/-! ## Section 1: Lifted Hessian Matrix Field & Proved Linear-Algebra Gems (Sorry-Free) -/

section MatrixAndLiftedHessian

/-- Jacobian matrix `DF(x) ∈ ℝ^{d × d}` of a map `F : ℝ^d → ℝ^d` in the standard basis. -/
noncomputable def fderivMatrix {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.toEuclideanLin.symm (fderiv ℝ F x).toLinearMap

/-- Frobenius inner product `A : B = ∑_{a,b} A_{ab} B_{ab}` of `d × d` real matrices. -/
def frobInner {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ a : Fin d, ∑ b : Fin d, A a b * B a b

/-- Rank-one outer product matrix `(u ⊗ v)_{ab} = u_a v_b`. -/
def outerProd {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => u.ofLp a * v.ofLp b

/-- Codimension-one Jacobian `J_{d-1}(M) := √(tr(adj(Mᵀ M)))` of a `d × d` real matrix
(`appendices/liftedHessians.tex:362-364`). For any matrix `M` of rank `≤ d - 1` (in particular
any symmetric PSD `M` with a kernel vector `u`), this equals the product of the `d - 1` singular
values on `(ker M)ᗮ`. -/
noncomputable def jacobianCodimOne {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Real.sqrt ((Mᵀ * M).adjugate.trace)

/-- Subdifferential `∂(f + χ_Ω)(x)` of `f` restricted to `Ω` at `x ∈ Ω`
(`appendices/liftedHessians.tex:15,268`):
`p ∈ ∂(f + χ_Ω)(x)` iff `x ∈ Ω` and `f(x) + ⟪p, y - x⟫ ≤ f(y)` for all `y ∈ Ω`. -/
def convexSubdiffOn {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  { p | x ∈ Ω ∧ ∀ y ∈ Ω, f x + ⟪p, y - x⟫ ≤ f y }

/-- Lifted Hessian matrix field `A_f(w) := adj(D R_f(w)) - det(D R_f(w)) I`
(`appendices/liftedHessians.tex:276`). -/
noncomputable def liftedHessianMatrix {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  let M := fderivMatrix R w
  M.adjugate - M.det • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Lifted Hessian pairing `∫ ψ : dΓ_f = ∫_{ℝ^d} ψ(R_f(w), w - R_f(w)) : A_f(w) dw`
(`appendices/liftedHessians.tex:281`, eq. `eq:lifted-hessian`). -/
noncomputable def liftedHessianPairing {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∫ w : EuclideanSpace ℝ (Fin d),
    frobInner (ψ (R w, w - R w)) (liftedHessianMatrix R w) ∂volume

/-- Exact matrix identity in `lem:lifted-hessian-phi` (a) (`appendices/liftedHessians.tex:335`):
for any `M ∈ ℝ^{d × d}` with `det(I + M) ≠ 0`, setting `R = M (I + M)⁻¹`,
`det(I + M) (adj R - det R · I) = adj M`. Valid also for singular `M`. -/
lemma det_one_add_smul_liftedHessian {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hdet : (1 + M).det ≠ 0) :
    let R := M * (1 + M)⁻¹
    (1 + M).det • (R.adjugate - R.det • (1 : Matrix (Fin d) (Fin d) ℝ)) = M.adjugate := by
  dsimp only
  have hu : IsUnit (1 + M).det := isUnit_iff_ne_zero.mpr hdet
  have hmul_inv : (1 + M) * (1 + M)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 + M) hu
  have hadj_inv : (1 + M)⁻¹.adjugate = (1 + M).det⁻¹ • (1 + M) := by
    have h1 := Matrix.mul_adjugate (1 + M)⁻¹
    have h2 : (1 + M)⁻¹.det = (1 + M).det⁻¹ := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    rw [h2] at h1
    have h3 : (1 + M) * ((1 + M)⁻¹ * (1 + M)⁻¹.adjugate) =
        (1 + M) * ((1 + M).det⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
      congrArg ((1 + M) * ·) h1
    rw [← Matrix.mul_assoc, hmul_inv, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h3
    exact h3
  have hadj_R : (M * (1 + M)⁻¹).adjugate = (1 + M).det⁻¹ • ((1 + M) * M.adjugate) := by
    rw [Matrix.adjugate_mul_distrib, hadj_inv, Matrix.smul_mul]
  have hdet_R : (M * (1 + M)⁻¹).det = M.det * (1 + M).det⁻¹ := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [hadj_R, hdet_R, smul_sub, smul_smul, mul_inv_cancel₀ hdet, one_smul,
    smul_smul, show (1 + M).det * (M.det * (1 + M).det⁻¹) = M.det by field_simp [hdet],
    Matrix.add_mul, Matrix.one_mul, Matrix.mul_adjugate, add_sub_cancel_right]

private lemma adjugate_conj_unitary {d : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℝ) (D : Matrix (Fin d) (Fin d) ℝ) :
    ((U : Matrix (Fin d) (Fin d) ℝ) * D * (U : Matrix (Fin d) (Fin d) ℝ)ᴴ).adjugate =
      (U : Matrix (Fin d) (Fin d) ℝ) * D.adjugate * (U : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
  have hU_mul : (U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have hU_mul' : (U : Matrix (Fin d) (Fin d) ℝ)ᴴ * (U : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have hdet_sq :
      (U : Matrix (Fin d) (Fin d) ℝ).det * (U : Matrix (Fin d) (Fin d) ℝ).det = 1 := by
    have h := congrArg Matrix.det hU_mul
    rw [Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, Matrix.det_one] at h
    exact h
  have hadj_U : (U : Matrix (Fin d) (Fin d) ℝ).adjugate =
      (U : Matrix (Fin d) (Fin d) ℝ).det • (U : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
    have h1 := Matrix.mul_adjugate (U : Matrix (Fin d) (Fin d) ℝ)
    have h2 : (U : Matrix (Fin d) (Fin d) ℝ)ᴴ *
          ((U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ).adjugate) =
        (U : Matrix (Fin d) (Fin d) ℝ)ᴴ *
          ((U : Matrix (Fin d) (Fin d) ℝ).det • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
      congrArg ((U : Matrix (Fin d) (Fin d) ℝ)ᴴ * ·) h1
    rw [← Matrix.mul_assoc, hU_mul', Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h2
    exact h2
  have hadj_UH : (U : Matrix (Fin d) (Fin d) ℝ)ᴴ.adjugate =
      (U : Matrix (Fin d) (Fin d) ℝ).det • (U : Matrix (Fin d) (Fin d) ℝ) := by
    rw [← Matrix.adjugate_conjTranspose, hadj_U, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_conjTranspose]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hadj_UH, hadj_U,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, hdet_sq, one_smul,
    Matrix.mul_assoc]

/-- Nonnegativity of the lifted Hessian matrix density (`appendices/liftedHessians.tex:278`):
if `R` is symmetric with `0 ≤ R ≤ I`, then `adj(R) - det(R) I` is symmetric positive
semidefinite. -/
lemma liftedHessian_matrix_posSemidef {d : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ}
    (hR_psd : R.PosSemidef) (hR_le : R ≤ (1 : Matrix (Fin d) (Fin d) ℝ)) :
    (R.adjugate - R.det • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  have hR_herm : R.IsHermitian := hR_psd.isHermitian
  set U := hR_herm.eigenvectorUnitary
  set ev := hR_herm.eigenvalues
  have hev_nn : ∀ i, 0 ≤ ev i := fun i => hR_psd.eigenvalues_nonneg i
  have hev_le : ∀ i, ev i ≤ 1 := by
    intro i
    have hsub : ((1 : Matrix (Fin d) (Fin d) ℝ) - R).PosSemidef := Matrix.le_iff.mp hR_le
    have hnn := hsub.dotProduct_mulVec_nonneg (hR_herm.eigenvectorBasis i).ofLp
    have heig := hR_herm.mulVec_eigenvectorBasis i
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hnn
    have hdot1 :
        (hR_herm.eigenvectorBasis i).ofLp ⬝ᵥ (hR_herm.eigenvectorBasis i).ofLp = 1 := by
      have h1 := hR_herm.eigenvectorBasis.orthonormal.1 i
      have hsq : ‖hR_herm.eigenvectorBasis i‖ ^ 2 = 1 := by rw [h1, one_pow]
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at hsq
      simpa [dotProduct, sq] using hsq
    have hdot2 :
        (hR_herm.eigenvectorBasis i).ofLp ⬝ᵥ (R *ᵥ (hR_herm.eigenvectorBasis i).ofLp) = ev i := by
      rw [heig, dotProduct_smul, smul_eq_mul, hdot1, mul_one]
    linarith
  have hspec : R = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal ev *
      (U : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
    have h := hR_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
    exact h
  have hU_mul : (U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have hdet_eq : R.det = ∏ i : Fin d, ev i := by
    rw [hspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, star_trivial,
      Matrix.det_diagonal]
    have hsq : (U : Matrix (Fin d) (Fin d) ℝ).det * (U : Matrix (Fin d) (Fin d) ℝ).det = 1 := by
      have h := congrArg Matrix.det hU_mul
      rw [Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, Matrix.det_one] at h
      exact h
    calc (U : Matrix (Fin d) (Fin d) ℝ).det * (∏ i, ev i) * (U : Matrix (Fin d) (Fin d) ℝ).det
        = ((U : Matrix (Fin d) (Fin d) ℝ).det * (U : Matrix (Fin d) (Fin d) ℝ).det) *
            (∏ i, ev i) := by ring
      _ = ∏ i, ev i := by rw [hsq, one_mul]
  let dvec : Fin d → ℝ := fun k => (1 - ev k) * ∏ l ∈ Finset.univ.erase k, ev l
  have hdiag_eq :
      (Matrix.diagonal ev).adjugate - (∏ i : Fin d, ev i) • (1 : Matrix (Fin d) (Fin d) ℝ) =
        Matrix.diagonal dvec := by
    ext i j
    rw [Matrix.sub_apply, Matrix.adjugate_diagonal, Matrix.smul_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, smul_eq_mul, mul_one, dvec]
      have hprod : ∏ l : Fin d, ev l = ev i * ∏ l ∈ Finset.univ.erase i, ev l :=
        (Finset.mul_prod_erase Finset.univ ev (Finset.mem_univ i)).symm
      rw [hprod]
      ring
    · simp [hij]
  have hadj_R : R.adjugate =
      (U : Matrix (Fin d) (Fin d) ℝ) * (Matrix.diagonal ev).adjugate *
        (U : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
    rw [hspec, adjugate_conj_unitary U (Matrix.diagonal ev)]
  have hA_eq : R.adjugate - R.det • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal dvec *
        (U : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
    rw [hadj_R, hdet_eq, ← hdiag_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hU_mul]
  rw [hA_eq]
  have hD_psd : (Matrix.diagonal dvec).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro k
    exact mul_nonneg (sub_nonneg.mpr (hev_le k)) (Finset.prod_nonneg fun l _ => hev_nn l)
  simpa [Matrix.mul_assoc] using hD_psd.mul_mul_conjTranspose_same (U : Matrix (Fin d) (Fin d) ℝ)

/-- Junction vanishing (`appendices/liftedHessians.tex:358`):
if a symmetric matrix `M ∈ ℝ^{d × d}` has a kernel of dimension at least `2`, then `adj(M) = 0`. -/
lemma adjugate_eq_zero_of_two_le_finrank_ker {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (hker : 2 ≤ Module.finrank ℝ (LinearMap.ker M.mulVecLin)) :
    M.adjugate = 0 := by
  set U := hM.eigenvectorUnitary
  set ev := hM.eigenvalues
  have hspec : M = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal ev *
      (U : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
    have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
    exact h
  let Z : Finset (Fin d) := Finset.univ.filter fun i => ev i = 0
  have hZ_card : 2 ≤ Z.card := by
    by_contra hlt
    push Not at hlt
    have hle1 : Z.card ≤ 1 := Nat.lt_succ_iff.mp hlt
    let L : LinearMap.ker M.mulVecLin →ₗ[ℝ] (Z → ℝ) :=
      { toFun := fun x i => ⟪hM.eigenvectorBasis i.1, WithLp.toLp 2 x.1⟫
        map_add' := fun x y => by
          ext i; exact inner_add_right (hM.eigenvectorBasis i.1) (WithLp.toLp 2 x.1)
            (WithLp.toLp 2 y.1)
        map_smul' := fun c x => by
          ext i
          exact real_inner_smul_right (hM.eigenvectorBasis i.1) (WithLp.toLp 2 x.1) c }
    have hL_inj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hmx : M *ᵥ x.1 = 0 := LinearMap.mem_ker.mp x.2
      let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x.1
      have hcoeff_out : ∀ i : Fin d, i ∉ Z → ⟪hM.eigenvectorBasis i, v⟫ = 0 := by
        intro i hiZ
        have hev_ne : ev i ≠ 0 := by simpa [Z] using hiZ
        have h1 : ⟪hM.eigenvectorBasis i, Matrix.toEuclideanLin M v⟫ = 0 := by
          have h0 : Matrix.toEuclideanLin M v = 0 := by ext j; exact congrFun hmx j
          rw [h0, inner_zero_right]
        have hsym := (Matrix.isSymmetric_toEuclideanLin_iff (A := M)).mpr hM
        rw [← hsym] at h1
        have heig : Matrix.toEuclideanLin M (hM.eigenvectorBasis i) =
            ev i • hM.eigenvectorBasis i := by
          ext j; exact congrFun (hM.mulVec_eigenvectorBasis i) j
        rw [heig, real_inner_smul_left] at h1
        exact (mul_eq_zero.mp h1).resolve_left hev_ne
      have hv0 : v = 0 := by
        rw [← hM.eigenvectorBasis.sum_repr' v]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hiZ : i ∈ Z
        · have hi0 : ⟪hM.eigenvectorBasis i, v⟫ = 0 := congrFun hx ⟨i, hiZ⟩
          rw [hi0, zero_smul]
        · rw [hcoeff_out i hiZ, zero_smul]
      ext j
      exact congrArg (fun w : EuclideanSpace ℝ (Fin d) => w.ofLp j) hv0
    have hfin_ker : Module.finrank ℝ (LinearMap.ker M.mulVecLin) ≤ 1 := by
      calc Module.finrank ℝ (LinearMap.ker M.mulVecLin)
          ≤ Module.finrank ℝ (Z → ℝ) := LinearMap.finrank_le_finrank_of_injective hL_inj
        _ = Fintype.card Z := Module.finrank_pi ℝ
        _ = Z.card := Fintype.card_coe Z
        _ ≤ 1 := hle1
    omega
  have hadj_D : (Matrix.diagonal ev).adjugate = 0 := by
    ext i j
    rw [Matrix.adjugate_diagonal, Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs with hij
    · subst hij
      obtain ⟨a, ha, b, hb, hab⟩ :=
        Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hZ_card)
      have hex : ∃ m ∈ Finset.univ.erase i, ev m = 0 := by
        by_cases hai : a = i
        · exact ⟨b, Finset.mem_erase.mpr ⟨hai ▸ hab.symm, Finset.mem_univ b⟩,
            by simpa [Z] using hb⟩
        · exact ⟨a, Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩, by simpa [Z] using ha⟩
      obtain ⟨m, hm, hm0⟩ := hex
      exact Finset.prod_eq_zero hm hm0
    · rfl
  rw [hspec, adjugate_conj_unitary U (Matrix.diagonal ev), hadj_D, Matrix.mul_zero, Matrix.zero_mul]

/-- Rank-one adjugate identity on the regular tear (`appendices/liftedHessians.tex:362`):
for a symmetric positive semidefinite matrix `M ∈ ℝ^{d × d}` and a unit kernel vector `u`
(`‖u‖ = 1`, `M u = 0`), `adj(M) = J_{d-1}(M) (u ⊗ u)`. -/
lemma adjugate_posSemidef_rank_one_ker {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hMu : M *ᵥ u.ofLp = 0) :
    M.adjugate = jacobianCodimOne M • outerProd u u := by
  have hM_herm : M.IsHermitian := hM.isHermitian
  set U := hM_herm.eigenvectorUnitary
  set ev := hM_herm.eigenvalues
  have hev_nn : ∀ i, 0 ≤ ev i := fun i => hM.eigenvalues_nonneg i
  have hspec : M = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal ev *
      (U : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
    have h := hM_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
    exact h
  have hU_mul' : (U : Matrix (Fin d) (Fin d) ℝ)ᴴ * (U : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have hMTM : Mᵀ * M = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun i => ev i ^ 2) *
      (U : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
    have hMT : Mᵀ = M := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hM_herm.eq
    rw [hMT, hspec]
    calc ((U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal ev * (U : Matrix (Fin d) (Fin d) ℝ)ᴴ) *
          ((U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal ev * (U : Matrix (Fin d) (Fin d) ℝ)ᴴ)
        = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal ev *
            ((U : Matrix (Fin d) (Fin d) ℝ)ᴴ * (U : Matrix (Fin d) (Fin d) ℝ)) *
            Matrix.diagonal ev * (U : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin d) (Fin d) ℝ) * (Matrix.diagonal ev * Matrix.diagonal ev) *
            (U : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
            rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by
            have hsq_d : (fun i => ev i * ev i) = fun i => ev i ^ 2 :=
              funext fun i => (sq (ev i)).symm
            rw [Matrix.diagonal_mul_diagonal, hsq_d]
  have hjac_eq : jacobianCodimOne M =
      Real.sqrt (∑ k : Fin d, (∏ l ∈ Finset.univ.erase k, ev l) ^ 2) := by
    unfold jacobianCodimOne
    rw [hMTM, adjugate_conj_unitary U (Matrix.diagonal (fun i => ev i ^ 2)),
      Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul, Matrix.adjugate_diagonal,
      Matrix.trace_diagonal]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.prod_pow]
  let Z : Finset (Fin d) := Finset.univ.filter fun i => ev i = 0
  have hcoeff : ∀ i : Fin d, i ∉ Z → ⟪hM_herm.eigenvectorBasis i, u⟫ = 0 := by
    intro i hiZ
    have hev_ne : ev i ≠ 0 := by simpa [Z] using hiZ
    have h1 : ⟪hM_herm.eigenvectorBasis i, Matrix.toEuclideanLin M u⟫ = 0 := by
      have h0 : Matrix.toEuclideanLin M u = 0 := by ext j; exact congrFun hMu j
      rw [h0, inner_zero_right]
    have hsym := (Matrix.isSymmetric_toEuclideanLin_iff (A := M)).mpr hM_herm
    rw [← hsym] at h1
    have heig : Matrix.toEuclideanLin M (hM_herm.eigenvectorBasis i) =
        ev i • hM_herm.eigenvectorBasis i := by
      ext j; exact congrFun (hM_herm.mulVec_eigenvectorBasis i) j
    rw [heig, real_inner_smul_left] at h1
    exact (mul_eq_zero.mp h1).resolve_left hev_ne
  have hZ_ne : Z.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hu0 : u = 0 := by
      rw [← hM_herm.eigenvectorBasis.sum_repr' u]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hcoeff i (by simp [h]), zero_smul]
    rw [hu0, norm_zero] at hu
    norm_num at hu
  by_cases hZ2 : 2 ≤ Z.card
  · have hprod0 : ∀ k : Fin d, ∏ l ∈ Finset.univ.erase k, ev l = 0 := by
      intro k
      obtain ⟨a, ha, b, hb, hab⟩ :=
        Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hZ2)
      by_cases hak : a = k
      · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hak ▸ hab.symm, Finset.mem_univ b⟩)
          (by simpa [Z] using hb)
      · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hak, Finset.mem_univ a⟩)
          (by simpa [Z] using ha)
    have hadj_D : (Matrix.diagonal ev).adjugate = 0 := by
      ext i j
      rw [Matrix.adjugate_diagonal, Matrix.diagonal_apply, Matrix.zero_apply]
      split_ifs with hij
      · subst hij; exact hprod0 i
      · rfl
    rw [hjac_eq, hspec, adjugate_conj_unitary U (Matrix.diagonal ev), hadj_D, Matrix.mul_zero,
      Matrix.zero_mul]
    simp [hprod0]
  · have hZ1 : Z.card = 1 := le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hZ2))
      (Finset.one_le_card.mpr hZ_ne)
    obtain ⟨k₀, hk₀_eq⟩ := Finset.card_eq_one.mp hZ1
    have hk₀_zero : ev k₀ = 0 := by
      have hmem : k₀ ∈ Z := by simp [hk₀_eq]
      simpa [Z] using hmem
    have hprod_ne : ∀ k : Fin d, k ≠ k₀ → ∏ l ∈ Finset.univ.erase k, ev l = 0 := fun k hne =>
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₀⟩) hk₀_zero
    set c : ℝ := ∏ l ∈ Finset.univ.erase k₀, ev l
    have hc_nn : 0 ≤ c := Finset.prod_nonneg fun l _ => hev_nn l
    have hjac_c : jacobianCodimOne M = c := by
      rw [hjac_eq, Finset.sum_eq_single k₀]
      · exact Real.sqrt_sq hc_nn
      · intro k _ hk; rw [hprod_ne k hk, zero_pow (by norm_num)]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    have hu_eq : u = ⟪hM_herm.eigenvectorBasis k₀, u⟫ • hM_herm.eigenvectorBasis k₀ := by
      conv_lhs => rw [← hM_herm.eigenvectorBasis.sum_repr' u]
      rw [Finset.sum_eq_single k₀]
      · intro i _ hik
        have hiZ : i ∉ Z := by simp [hk₀_eq, hik]
        rw [hcoeff i hiZ, zero_smul]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    have hα_sq : ⟪hM_herm.eigenvectorBasis k₀, u⟫ ^ 2 = 1 := by
      have h1 : ‖u‖ ^ 2 = ‖⟪hM_herm.eigenvectorBasis k₀, u⟫ • hM_herm.eigenvectorBasis k₀‖ ^ 2 :=
        congrArg (fun v => ‖v‖ ^ 2) hu_eq
      rw [hu, one_pow, norm_smul, Real.norm_eq_abs, hM_herm.eigenvectorBasis.orthonormal.1 k₀,
        mul_one, sq_abs] at h1
      exact h1.symm
    have houter : outerProd u u = outerProd (hM_herm.eigenvectorBasis k₀)
        (hM_herm.eigenvectorBasis k₀) := by
      ext a b
      simp only [outerProd, Matrix.of_apply]
      have ha : u.ofLp a =
          ⟪hM_herm.eigenvectorBasis k₀, u⟫ * (hM_herm.eigenvectorBasis k₀).ofLp a := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) => v.ofLp a) hu_eq
      have hb : u.ofLp b =
          ⟪hM_herm.eigenvectorBasis k₀, u⟫ * (hM_herm.eigenvectorBasis k₀).ofLp b := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) => v.ofLp b) hu_eq
      rw [ha, hb]
      calc (⟪hM_herm.eigenvectorBasis k₀, u⟫ * (hM_herm.eigenvectorBasis k₀).ofLp a) *
            (⟪hM_herm.eigenvectorBasis k₀, u⟫ * (hM_herm.eigenvectorBasis k₀).ofLp b)
          = ⟪hM_herm.eigenvectorBasis k₀, u⟫ ^ 2 *
              ((hM_herm.eigenvectorBasis k₀).ofLp a * (hM_herm.eigenvectorBasis k₀).ofLp b) := by
              ring
        _ = (hM_herm.eigenvectorBasis k₀).ofLp a * (hM_herm.eigenvectorBasis k₀).ofLp b := by
              rw [hα_sq, one_mul]
    rw [hjac_c, hspec, adjugate_conj_unitary U (Matrix.diagonal ev), houter]
    ext a b
    simp only [Matrix.mul_apply, Matrix.adjugate_diagonal, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, smul_eq_mul,
      outerProd, Matrix.of_apply]
    have hU_entry : ∀ r k, (U : Matrix (Fin d) (Fin d) ℝ) r k =
        (hM_herm.eigenvectorBasis k).ofLp r := fun _ _ => rfl
    have hinner_sum : ∀ x : Fin d,
        ∑ i : Fin d, (U : Matrix (Fin d) (Fin d) ℝ) a i *
            (if i = x then ∏ l ∈ Finset.univ.erase i, ev l else 0) =
          (U : Matrix (Fin d) (Fin d) ℝ) a x * ∏ l ∈ Finset.univ.erase x, ev l := by
      intro x
      rw [Finset.sum_eq_single x]
      · simp
      · intro i _ hix; simp [hix]
      · intro h; exact absurd (Finset.mem_univ x) h
    simp_rw [hinner_sum]
    rw [Finset.sum_eq_single k₀]
    · rw [hU_entry a k₀, hU_entry b k₀]
      ring
    · intro x _ hxk
      rw [hprod_ne x hxk, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ k₀) h

end MatrixAndLiftedHessian

/-! ## Section 2: Assumption `(J)`, Canonical Traces, and `JumpStructureProps` (Sorry-Free) -/

section DiscontinuousGeometry

/-- Orthogonal projection `v ↦ v - ⟪v, u⟫ u` onto `uᗮ` (for unit vector `u`). -/
noncomputable def projPerp {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  v - ⟪v, u⟫ • u

/-- Open Euclidean cylinder `{ x | ‖projPerp u (x - x₀)‖ < r ∧ |⟪x - x₀, u⟫| < s₀ }` around `x₀`
with axis `u`, radius `r`, and half-height `s₀` (`appendices/liftedHessians.tex:184`). -/
def graphCylinder {d : ℕ} (x₀ u : EuclideanSpace ℝ (Fin d)) (r s₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  { x | ‖projPerp u (x - x₀)‖ < r ∧ |⟪x - x₀, u⟫| < s₀ }

lemma isOpen_graphCylinder {d : ℕ} (x₀ u : EuclideanSpace ℝ (Fin d)) (r s₀ : ℝ) :
    IsOpen (graphCylinder x₀ u r s₀) := by
  have hc1 : Continuous (fun x => ‖projPerp u (x - x₀)‖) := by
    unfold projPerp
    fun_prop
  have hc2 : Continuous (fun x => |⟪x - x₀, u⟫|) := by
    fun_prop
  exact (isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 continuous_const)

/-- Coordinate-free bounded Lipschitz domain (`sections/discontinuoustransport.tex:68`;
Evans--Gariepy Sec. 4.2, Ziemer Def. 2.1): an open bounded set `U ⊂ ℝ^d` whose boundary is
locally the subgraph of a Lipschitz function in an orthogonal cylinder. -/
def IsBoundedLipschitzDomain {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOpen U ∧ Bornology.IsBounded U ∧
  ∀ x₀ ∈ frontier U,
    ∃ (u : EuclideanSpace ℝ (Fin d)) (r s₀ : ℝ)
      (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ≥0),
      ‖u‖ = 1 ∧ 0 < r ∧ 0 < s₀ ∧ LipschitzWith L h ∧ h 0 = 0 ∧
      (∀ ξ, ⟪ξ, u⟫ = 0 → ‖ξ‖ < r → |h ξ| < s₀ / 2) ∧
      ∀ x ∈ graphCylinder x₀ u r s₀,
        x ∈ U ↔ ⟪x - x₀, u⟫ < h (projPerp u (x - x₀))

/-- Standing **Assumption `(J)`** (`sections/discontinuoustransport.tex:67-76`):
- `supp ν = ⋃_{l=1}^k Y_l`, where `Y_l` are pairwise disjoint closures of bounded Lipschitz domains;
- `0 < λ ≤ Λ < ∞` with `λ I ≤ D²φ` in the sense of distributions on `int Ω`;
- piecewise monotonicity `(∇φ*(p) - ∇φ*(p')) · (p - p') ≥ Λ⁻¹ ‖p - p'‖²` on each `Y_l`;
- if `k ≥ 3`, no line intersects three distinct sets `Y_i, Y_j, Y_l`. -/
structure JumpTransportHypotheses {d k : ℕ}
    (S : SourceData d)
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d)))
    (lam Lam : ℝ) : Prop where
  supp_eq : ν.support = ⋃ l, Y_comp l
  disjoint_Y : Pairwise (Function.onFun Disjoint Y_comp)
  isBoundedLipschitz_interior_Y : ∀ l, IsBoundedLipschitzDomain (interior (Y_comp l))
  closure_interior_Y : ∀ l, closure (interior (Y_comp l)) = Y_comp l
  lam_pos : 0 < lam
  lam_le_Lam : lam ≤ Lam
  distHessian_lower : HasDistHessianLowerBound S.Ω φ lam
  piecewise_monotone : ∀ l, ∀ p ∈ Y_comp l, ∀ q ∈ Y_comp l,
    Lam⁻¹ * ‖p - q‖ ^ 2 ≤
      ⟪gradient (legendreConj S.Ω φ) p - gradient (legendreConj S.Ω φ) q, p - q⟫
  no_three_collinear : ∀ (i j l : Fin k), i ≠ j → j ≠ l → i ≠ l →
    ∀ p ∈ Y_comp i, ∀ q ∈ Y_comp j, ∀ r ∈ Y_comp l,
      ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin d)))

lemma JumpTransportHypotheses.isCompact_Y {d k : ℕ}
    {S : SourceData d} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) (l : Fin k) :
    IsCompact (Y_comp l) := by
  rw [← hJ.closure_interior_Y l]
  obtain ⟨R, hR⟩ :=
    (hJ.isBoundedLipschitz_interior_Y l).2.1.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  exact (isCompact_closedBall 0 R).of_isClosed_subset isClosed_closure
    (closure_minimal hR Metric.isClosed_closedBall)

/-- On `TearGeometry`, the transport jump `[∇φ](x) = ∇φ_j(x) - ∇φ_i(x)` at a regular tear point
`x ∈ Σ \ J` (`i < j` the unique two active indices), extended by `0` outside `Σ \ J`. -/
noncomputable def TearGeometry.jumpGradPhi {d k : ℕ} (g : TearGeometry d k)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if hx : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y then
    let S := activeClosures g.G g.Y x
    have h2 : 2 ≤ S.card := g.two_closures_of_mem_tear x hx.1
    have hne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h2)
    let i := S.min' hne
    let j := S.max' hne
    have hi : x ∈ closure (componentRegion g.G g.Y i) := by
      have hmem : i ∈ S := S.min'_mem hne
      simpa [S, activeClosures] using hmem
    have hj : x ∈ closure (componentRegion g.G g.Y j) := by
      have hmem : j ∈ S := S.max'_mem hne
      simpa [S, activeClosures] using hmem
    g.gradPhiAt j hj - g.gradPhiAt i hi
  else 0

/-- Unit normal `n(x) = [∇φ](x) / ‖[∇φ](x)‖` to `Σ \ J` pointing from `Ω_i` into `Ω_j` (`i < j`),
extended by `0` outside `Σ \ J` (`sections/discontinuoustransport.tex:149`,
`appendices/liftedHessians.tex:125`). -/
noncomputable def TearGeometry.tearNormal {d k : ℕ} (g : TearGeometry d k)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ‖g.jumpGradPhi x‖⁻¹ • g.jumpGradPhi x

/-- Subgradient segment parametrization `σ(x, t) = (1 - t) ∇φ_i(x) + t ∇φ_j(x)` on `Σ \ J`
(`sections/discontinuoustransport.tex:145`, eq. `eq:jump-segment`). -/
noncomputable def TearGeometry.jumpSegment {d k : ℕ} (g : TearGeometry d k)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if hx : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y then
    let S := activeClosures g.G g.Y x
    have h2 : 2 ≤ S.card := g.two_closures_of_mem_tear x hx.1
    have hne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h2)
    let i := S.min' hne
    let j := S.max' hne
    have hi : x ∈ closure (componentRegion g.G g.Y i) := by
      have hmem : i ∈ S := S.min'_mem hne
      simpa [S, activeClosures] using hmem
    have hj : x ∈ closure (componentRegion g.G g.Y j) := by
      have hmem : j ∈ S := S.max'_mem hne
      simpa [S, activeClosures] using hmem
    (1 - t) • g.gradPhiAt i hi + t • g.gradPhiAt j hj
  else 0

lemma TearGeometry.activeClosures_eq_pair_of_mem_regular_tear {d k : ℕ} (g : TearGeometry d k)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y)
    {i j : Fin k} (hij : i < j)
    (hi : x ∈ closure (componentRegion g.G g.Y i))
    (hj : x ∈ closure (componentRegion g.G g.Y j)) :
    activeClosures g.G g.Y x = {i, j} := by
  have hiS : i ∈ activeClosures g.G g.Y x := by simpa [activeClosures] using hi
  have hjS : j ∈ activeClosures g.G g.Y x := by simpa [activeClosures] using hj
  have hle : (activeClosures g.G g.Y x).card ≤ 2 := by
    by_contra hgt
    exact hx.2 ⟨hx.1, Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)⟩
  have hsub : ({i, j} : Finset (Fin k)) ⊆ activeClosures g.G g.Y x := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> assumption
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hij.ne]; exact hle)).symm

lemma TearGeometry.jumpGradPhi_eq {d k : ℕ} (g : TearGeometry d k)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y)
    {i j : Fin k} (hij : i < j)
    (hi : x ∈ closure (componentRegion g.G g.Y i))
    (hj : x ∈ closure (componentRegion g.G g.Y j)) :
    g.jumpGradPhi x = g.gradPhiAt j hj - g.gradPhiAt i hi := by
  have hSeq := g.activeClosures_eq_pair_of_mem_regular_tear hx hij hi hj
  simp only [TearGeometry.jumpGradPhi, hx, ↓reduceDIte]
  set S := activeClosures g.G g.Y x
  have hne : S.Nonempty := Finset.card_pos.mp
    (lt_of_lt_of_le (by decide : 0 < 2) (g.two_closures_of_mem_tear x hx.1))
  have hmin : S.min' hne = i := by
    apply le_antisymm (Finset.min'_le S i (by rw [hSeq]; simp))
    refine Finset.le_min' S hne i fun m hm => ?_
    rw [hSeq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact le_rfl
    · exact hij.le
  have hmax : S.max' hne = j := by
    apply le_antisymm _ (Finset.le_max' S j (by rw [hSeq]; simp))
    refine Finset.max'_le S hne j fun m hm => ?_
    rw [hSeq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact hij.le
    · exact le_rfl
  have hpi : g.gradPhiAt (S.min' hne)
      (by have hmem : S.min' hne ∈ S := S.min'_mem hne; simpa [S, activeClosures] using hmem) =
      g.gradPhiAt i hi :=
    g.gradPhiAt_unique i hi (by rw [← hmin]; exact g.gradPhiAt_mem_Y _ _) (g.G_gradPhiAt _ _)
  have hpj : g.gradPhiAt (S.max' hne)
      (by have hmem : S.max' hne ∈ S := S.max'_mem hne; simpa [S, activeClosures] using hmem) =
      g.gradPhiAt j hj :=
    g.gradPhiAt_unique j hj (by rw [← hmax]; exact g.gradPhiAt_mem_Y _ _) (g.G_gradPhiAt _ _)
  exact congrArg₂ (· - ·) hpj hpi

lemma TearGeometry.norm_jumpGradPhi_pos {d k : ℕ} (g : TearGeometry d k)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y) :
    0 < ‖g.jumpGradPhi x‖ := by
  have h2 := g.two_closures_of_mem_tear x hx.1
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) h2)
  have ha' : x ∈ closure (componentRegion g.G g.Y a) := by simpa [activeClosures] using ha
  have hb' : x ∈ closure (componentRegion g.G g.Y b) := by simpa [activeClosures] using hb
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [g.jumpGradPhi_eq hx hlt ha' hb', norm_pos_iff, sub_ne_zero]
    intro heq
    exact Set.disjoint_left.mp (g.disjoint_Y hlt.ne)
      (heq ▸ g.gradPhiAt_mem_Y a ha') (g.gradPhiAt_mem_Y b hb')
  · rw [g.jumpGradPhi_eq hx hgt hb' ha', norm_pos_iff, sub_ne_zero]
    intro heq
    exact Set.disjoint_left.mp (g.disjoint_Y hgt.ne)
      (heq ▸ g.gradPhiAt_mem_Y b hb') (g.gradPhiAt_mem_Y a ha')

lemma TearGeometry.norm_tearNormal {d k : ℕ} (g : TearGeometry d k)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y) :
    ‖g.tearNormal x‖ = 1 := by
  have hpos := g.norm_jumpGradPhi_pos hx
  rw [TearGeometry.tearNormal, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

lemma TearGeometry.jumpGradPhi_eq_norm_smul_tearNormal {d k : ℕ} (g : TearGeometry d k)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y) :
    g.jumpGradPhi x = ‖g.jumpGradPhi x‖ • g.tearNormal x := by
  have hpos := g.norm_jumpGradPhi_pos hx
  rw [TearGeometry.tearNormal, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- Canonical one-sided Lebesgue-average trace of `u` from an open set `U` at `x`
(`sections/discontinuoustransport.tex:210`; Evans--Gariepy Sec. 4.3, Thm. 4.6):
`sideTrace U u x = lim_{r ↓ 0} ⨍_{B_r(x) ∩ U} u(y) dy`. -/
noncomputable def sideTrace {d : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun r => ⨍ y in Metric.ball x r ∩ U, u y ∂volume)

/-- Representative-independence of `sideTrace` under a.e. equality on `U`. -/
lemma sideTrace_congr_ae {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : u₁ =ᵐ[volume.restrict U] u₂) (x : EuclideanSpace ℝ (Fin d)) :
    sideTrace U u₁ x = sideTrace U u₂ x := by
  unfold sideTrace
  congr 1
  ext r
  have hres : u₁ =ᵐ[volume.restrict (Metric.ball x r ∩ U)] u₂ :=
    ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right h
  exact average_congr hres

/-- One-sided trace `u⁻(x)` on `Σ \ J` from the lower-index side `Ω_i` (`i < j`). -/
noncomputable def TearGeometry.traceMinus {d k : ℕ} (g : TearGeometry d k)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if hx : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y then
    let S := activeClosures g.G g.Y x
    have hne : S.Nonempty := Finset.card_pos.mp
      (lt_of_lt_of_le (by decide : 0 < 2) (g.two_closures_of_mem_tear x hx.1))
    sideTrace (componentRegion g.G g.Y (S.min' hne)) u x
  else 0

/-- One-sided trace `u⁺(x)` on `Σ \ J` from the higher-index side `Ω_j` (`i < j`). -/
noncomputable def TearGeometry.tracePlus {d k : ℕ} (g : TearGeometry d k)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if hx : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y then
    let S := activeClosures g.G g.Y x
    have hne : S.Nonempty := Finset.card_pos.mp
      (lt_of_lt_of_le (by decide : 0 < 2) (g.two_closures_of_mem_tear x hx.1))
    sideTrace (componentRegion g.G g.Y (S.max' hne)) u x
  else 0

/-- Trace jump `[u](x) = u⁺(x) - u⁻(x)` across the tear `Σ`
(`sections/setting.tex:355`, `sections/discontinuoustransport.tex:219`). -/
noncomputable def TearGeometry.traceJump {d k : ℕ} (g : TearGeometry d k)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  g.tracePlus u x - g.traceMinus u x

lemma TearGeometry.traceJump_congr_ae {d k : ℕ} (g : TearGeometry d k)
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : ∀ l, u₁ =ᵐ[volume.restrict (componentRegion g.G g.Y l)] u₂)
    (x : EuclideanSpace ℝ (Fin d)) :
    g.traceJump u₁ x = g.traceJump u₂ x := by
  unfold TearGeometry.traceJump TearGeometry.tracePlus TearGeometry.traceMinus
  split_ifs with hx
  · rw [sideTrace_congr_ae (h _), sideTrace_congr_ae (h _)]
  · rfl

/-- Local `C^{1,1}` graph chart for `Σ \ J` around `x₀` separating `Ω_i` from `Ω_j` (`i < j`),
capturing the exact cylinder `C`, sub/super-graph bounded Lipschitz domains `C⁻ ⊆ Ω_i` and
`C⁺ ⊆ Ω_j`, cylindrically extended `C^{1,1}` graph function `h` on the open tube
`{ ξ | ‖projPerp u₀ ξ‖ < r }` (`h (projPerp u₀ ξ) = h ξ`, so `gradient h ξ` is the true ambient
tangent gradient orthogonal to `u₀`), and unit normal identification `n` from
`appendices/liftedHessians.tex:179-214`. -/
structure IsLocalC11Chart {d k : ℕ} (g : TearGeometry d k)
    (x₀ : EuclideanSpace ℝ (Fin d)) (i j : Fin k) (r s₀ : ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (Lh : ℝ≥0) : Prop where
  i_lt_j : i < j
  r_pos : 0 < r
  s₀_pos : 0 < s₀
  cyl_subset_interior : graphCylinder x₀ (g.tearNormal x₀) r s₀ ⊆ interior g.Ω
  cyl_subset_regions :
    graphCylinder x₀ (g.tearNormal x₀) r s₀ ⊆
      componentRegion g.G g.Y i ∪ componentRegion g.G g.Y j ∪ tear g.Ω g.G g.Y
  tear_inter_cyl_subset :
    tear g.Ω g.G g.Y ∩ graphCylinder x₀ (g.tearNormal x₀) r s₀ ⊆
      (closure (componentRegion g.G g.Y i) ∩ closure (componentRegion g.G g.Y j)) \
        junctions g.Ω g.G g.Y
  h_inv_axis : ∀ ξ, h (projPerp (g.tearNormal x₀) ξ) = h ξ
  h_zero : h 0 = 0
  h_abs_lt : ∀ ξ, ‖projPerp (g.tearNormal x₀) ξ‖ < r → |h ξ| < s₀ / 2
  h_contDiffOn : ContDiffOn ℝ 1 h { ξ | ‖projPerp (g.tearNormal x₀) ξ‖ < r }
  h_grad_lipschitz : LipschitzOnWith Lh (gradient h) { ξ | ‖projPerp (g.tearNormal x₀) ξ‖ < r }
  mem_tear_iff : ∀ x ∈ graphCylinder x₀ (g.tearNormal x₀) r s₀,
    x ∈ tear g.Ω g.G g.Y ↔
      ⟪x - x₀, g.tearNormal x₀⟫ = h (projPerp (g.tearNormal x₀) (x - x₀))
  subGraph_subset :
    { x ∈ graphCylinder x₀ (g.tearNormal x₀) r s₀ |
        ⟪x - x₀, g.tearNormal x₀⟫ < h (projPerp (g.tearNormal x₀) (x - x₀)) } ⊆
      componentRegion g.G g.Y i
  superGraph_subset :
    { x ∈ graphCylinder x₀ (g.tearNormal x₀) r s₀ |
        h (projPerp (g.tearNormal x₀) (x - x₀)) < ⟪x - x₀, g.tearNormal x₀⟫ } ⊆
      componentRegion g.G g.Y j
  isBoundedLipschitz_subGraph :
    IsBoundedLipschitzDomain
      { x ∈ graphCylinder x₀ (g.tearNormal x₀) r s₀ |
          ⟪x - x₀, g.tearNormal x₀⟫ < h (projPerp (g.tearNormal x₀) (x - x₀)) }
  isBoundedLipschitz_superGraph :
    IsBoundedLipschitzDomain
      { x ∈ graphCylinder x₀ (g.tearNormal x₀) r s₀ |
          h (projPerp (g.tearNormal x₀) (x - x₀)) < ⟪x - x₀, g.tearNormal x₀⟫ }
  tearNormal_eq : ∀ x ∈ tear g.Ω g.G g.Y ∩ graphCylinder x₀ (g.tearNormal x₀) r s₀,
    let u₀ := g.tearNormal x₀
    let ξ := projPerp u₀ (x - x₀)
    g.tearNormal x = ‖u₀ - gradient h ξ‖⁻¹ • (u₀ - gradient h ξ)

/-- `(μHE[m], m)`-rectifiability of a set `E ⊂ ℝ^d` (Federer 1969, 3.2.14;
`appendices/liftedHessians.tex:373`): `E` is measurable, `μHE[m] E < ∞`, and `μHE[m]`-almost all
of `E` is covered by countably many Lipschitz images of bounded subsets of `ℝ^m`. -/
def IsRectifiableSet {d : ℕ} (m : ℕ) (E : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  MeasurableSet E ∧
  (μHE[m] : Measure (EuclideanSpace ℝ (Fin d))) E < ⊤ ∧
  ∃ (f : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (A : ℕ → Set (EuclideanSpace ℝ (Fin m))) (L : ℕ → ℝ≥0),
    (∀ n, Bornology.IsBounded (A n) ∧ LipschitzOnWith (L n) (f n) (A n)) ∧
    (μHE[m] : Measure (EuclideanSpace ℝ (Fin d))) (E \ ⋃ n, f n '' A n) = 0

/-- Complete `Prop`-valued geometric output of `lem:jump-structure` (a)--(e)
(`sections/discontinuoustransport.tex:123-159`), enabling sorry-free construction of
`TearGeometry` and `jumpQuadraticForm` with proof-irrelevance. -/
structure JumpStructureProps {d k : ℕ}
    (S : SourceData d)
    (Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam Lam : ℝ) : Prop where
  isCompact_Y : ∀ l, IsCompact (Y_comp l)
  closure_interior_Y : ∀ l, closure (interior (Y_comp l)) = Y_comp l
  disjoint_Y : Pairwise (Function.onFun Disjoint Y_comp)
  lam_pos : 0 < lam
  lam_le_Lam : lam ≤ Lam
  isOpen_componentRegion : ∀ l, IsOpen (componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l)
  componentRegion_subset_interior :
    ∀ l, componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l ⊆ interior S.Ω
  pairwise_disjoint_componentRegion :
    Pairwise (Function.onFun Disjoint (componentRegion (gradient (legendreConj S.Ω φ)) Y_comp))
  mapsTo_G : ∀ p, gradient (legendreConj S.Ω φ) p ∈ S.Ω
  lipschitz_G : LipschitzWith ⟨lam⁻¹, inv_nonneg.mpr lam_pos.le⟩ (gradient (legendreConj S.Ω φ))
  lower_lipschitz_G_on_Y :
    ∀ l, ∀ p ∈ Y_comp l, ∀ q ∈ Y_comp l,
      Lam⁻¹ * dist p q ≤
        dist (gradient (legendreConj S.Ω φ) p) (gradient (legendreConj S.Ω φ) q)
  preimage_componentRegion_subset :
    ∀ l p, gradient (legendreConj S.Ω φ) p ∈
      componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l → p ∈ Y_comp l
  contDiffOn_componentRegion :
    ∀ l, ContDiffOn ℝ 1 φ (componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l)
  gradient_on_componentRegion :
    ∀ l, ∀ x ∈ componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l,
      gradient φ x ∈ Y_comp l ∧ gradient (legendreConj S.Ω φ) (gradient φ x) = x
  hessian_bounds_ae :
    ∀ᵐ x ∂volume.restrict
      (interior S.Ω \ tear S.Ω (gradient (legendreConj S.Ω φ)) Y_comp),
      (hessianMatrix φ x).IsHermitian ∧
      lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hessianMatrix φ x ∧
      hessianMatrix φ x ≤ Lam • (1 : Matrix (Fin d) (Fin d) ℝ)
  tear_eq_not_differentiable :
    tear S.Ω (gradient (legendreConj S.Ω φ)) Y_comp =
      { x ∈ interior S.Ω | ¬ DifferentiableAt ℝ φ x }
  volume_tear_eq_zero :
    volume (tear S.Ω (gradient (legendreConj S.Ω φ)) Y_comp) = 0
  cover_Ω :
    S.Ω ⊆ ⋃ l, closure (componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l)
  inter_closure_subset_closure_tear :
    ∀ i j, i ≠ j →
      closure (componentRegion (gradient (legendreConj S.Ω φ)) Y_comp i) ∩
        closure (componentRegion (gradient (legendreConj S.Ω φ)) Y_comp j) ⊆
        closure (tear S.Ω (gradient (legendreConj S.Ω φ)) Y_comp)
  subdiff_eq_convexHull :
    ∀ x ∈ interior S.Ω,
      convexSubdiffOn S.Ω φ x =
        convexHull ℝ { p | ∃ l,
          x ∈ closure (componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l) ∧
          p ∈ Y_comp l ∧ gradient (legendreConj S.Ω φ) p = x }
  mem_tear_iff_two_closures :
    ∀ x ∈ interior S.Ω,
      x ∈ tear S.Ω (gradient (legendreConj S.Ω φ)) Y_comp ↔
        2 ≤ (activeClosures (gradient (legendreConj S.Ω φ)) Y_comp x).card
  hausdorff_three_closures_lt_top :
    (μHE[d - 2] : Measure (EuclideanSpace ℝ (Fin d)))
      { x ∈ S.Ω | 3 ≤ (activeClosures (gradient (legendreConj S.Ω φ)) Y_comp x).card } < ⊤
  preimage_regular_tear_subset_segment :
    ∀ p i j, i ≠ j →
      gradient (legendreConj S.Ω φ) p ∈
        tear S.Ω (gradient (legendreConj S.Ω φ)) Y_comp \
          junctions S.Ω (gradient (legendreConj S.Ω φ)) Y_comp →
      ∀ p_i ∈ Y_comp i,
        gradient (legendreConj S.Ω φ) p_i = gradient (legendreConj S.Ω φ) p →
      ∀ p_j ∈ Y_comp j,
        gradient (legendreConj S.Ω φ) p_j = gradient (legendreConj S.Ω φ) p →
      p ∈ segment ℝ p_i p_j
  local_C11_chart :
    let g : TearGeometry d k :=
      { Ω := S.Ω
        Y := Y_comp
        G := gradient (legendreConj S.Ω φ)
        isCompact_Ω := S.isCompact_Ω
        isCompact_Y := isCompact_Y
        closure_interior_Y := closure_interior_Y
        disjoint_Y := disjoint_Y
        mapsTo_G := mapsTo_G
        lipschitz_G := ⟨⟨lam⁻¹, inv_nonneg.mpr lam_pos.le⟩, lipschitz_G⟩
        lower_lipschitz_G_on_Y := ⟨Lam⁻¹, inv_pos.mpr (lam_pos.trans_le lam_le_Lam),
          lower_lipschitz_G_on_Y⟩
        preimage_componentRegion_subset := preimage_componentRegion_subset
        cover_Ω := cover_Ω
        inter_closure_subset_closure_tear := inter_closure_subset_closure_tear
        two_closures_of_mem_tear := fun x hx => (mem_tear_iff_two_closures x hx.1).mp hx
        preimage_regular_tear_subset_segment := preimage_regular_tear_subset_segment }
    ∀ x₀ ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y,
      ∃ (i j : Fin k) (r s₀ : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) (Lh : ℝ≥0),
        IsLocalC11Chart g x₀ i j r s₀ h Lh
  hessian_jump_decomp :
    let g : TearGeometry d k :=
      { Ω := S.Ω
        Y := Y_comp
        G := gradient (legendreConj S.Ω φ)
        isCompact_Ω := S.isCompact_Ω
        isCompact_Y := isCompact_Y
        closure_interior_Y := closure_interior_Y
        disjoint_Y := disjoint_Y
        mapsTo_G := mapsTo_G
        lipschitz_G := ⟨⟨lam⁻¹, inv_nonneg.mpr lam_pos.le⟩, lipschitz_G⟩
        lower_lipschitz_G_on_Y := ⟨Lam⁻¹, inv_pos.mpr (lam_pos.trans_le lam_le_Lam),
          lower_lipschitz_G_on_Y⟩
        preimage_componentRegion_subset := preimage_componentRegion_subset
        cover_Ω := cover_Ω
        inter_closure_subset_closure_tear := inter_closure_subset_closure_tear
        two_closures_of_mem_tear := fun x hx => (mem_tear_iff_two_closures x hx.1).mp hx
        preimage_regular_tear_subset_segment := preimage_regular_tear_subset_segment }
    ∀ (v : EuclideanSpace ℝ (Fin d)) (χ : 𝓓(Opens.interior S.Ω, ℝ)),
      ∫ x, φ x * secondDirDeriv χ v x ∂volume =
        (∫ x in interior S.Ω \ tear g.Ω g.G g.Y,
          χ x * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ x) v⟫ ∂volume) +
        (∫ x in tear g.Ω g.G g.Y,
          χ x * ‖g.jumpGradPhi x‖ * ⟪v, g.tearNormal x⟫ ^ 2
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))
  sigmaFinite_tearBoundary :
    ∃ E : ℕ → Set (EuclideanSpace ℝ (Fin d)),
      tearBoundary S.Ω (gradient (legendreConj S.Ω φ)) Y_comp ⊆ ⋃ n, E n ∧
      ∀ n, (μHE[d - 2] : Measure (EuclideanSpace ℝ (Fin d))) (E n) < ⊤

/-- Canonical sorry-free bridge from `JumpStructureProps` to Phase 1's `TearGeometry d k`,
feeding `jump_lift_lipschitz` directly without glue. -/
noncomputable def JumpStructureProps.toTearGeometry {d k : ℕ}
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) : TearGeometry d k where
  Ω := S.Ω
  Y := Y_comp
  G := gradient (legendreConj S.Ω φ)
  isCompact_Ω := S.isCompact_Ω
  isCompact_Y := hStruct.isCompact_Y
  closure_interior_Y := hStruct.closure_interior_Y
  disjoint_Y := hStruct.disjoint_Y
  mapsTo_G := hStruct.mapsTo_G
  lipschitz_G := ⟨⟨lam⁻¹, inv_nonneg.mpr hStruct.lam_pos.le⟩, hStruct.lipschitz_G⟩
  lower_lipschitz_G_on_Y :=
    ⟨Lam⁻¹, inv_pos.mpr (hStruct.lam_pos.trans_le hStruct.lam_le_Lam),
      hStruct.lower_lipschitz_G_on_Y⟩
  preimage_componentRegion_subset := hStruct.preimage_componentRegion_subset
  cover_Ω := hStruct.cover_Ω
  inter_closure_subset_closure_tear := hStruct.inter_closure_subset_closure_tear
  two_closures_of_mem_tear := fun x hx => (hStruct.mem_tear_iff_two_closures x hx.1).mp hx
  preimage_regular_tear_subset_segment := hStruct.preimage_regular_tear_subset_segment

lemma JumpStructureProps.isOpen_bulk {d k : ℕ}
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) :
    IsOpen (interior S.Ω \ tear S.Ω (gradient (legendreConj S.Ω φ)) Y_comp) := by
  have heq : interior S.Ω \ tear S.Ω (gradient (legendreConj S.Ω φ)) Y_comp =
      ⋃ l, componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l := by
    ext x
    simp only [tear, Set.mem_sdiff, Set.mem_iUnion, not_and, not_not]
    constructor
    · rintro ⟨hx_int, h⟩; exact h hx_int
    · rintro ⟨l, hl⟩
      exact ⟨hStruct.componentRegion_subset_interior l hl, fun _ => ⟨l, hl⟩⟩
  rw [heq]
  exact isOpen_iUnion hStruct.isOpen_componentRegion

lemma JumpStructureProps.hausdorff_junctions_eq_zero {d k : ℕ} (hd : 2 ≤ d)
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) :
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      (junctions S.Ω (gradient (legendreConj S.Ω φ)) Y_comp) = 0 := by
  have hlt : d - 2 < d - 1 := by omega
  have hsub : junctions S.Ω (gradient (legendreConj S.Ω φ)) Y_comp ⊆
      { x ∈ S.Ω | 3 ≤ (activeClosures (gradient (legendreConj S.Ω φ)) Y_comp x).card } :=
    fun _ hx => ⟨interior_subset hx.1.1, hx.2⟩
  have hfin : (μHE[d - 2] : Measure (EuclideanSpace ℝ (Fin d)))
      (junctions S.Ω (gradient (legendreConj S.Ω φ)) Y_comp) < ⊤ :=
    (measure_mono hsub).trans_lt hStruct.hausdorff_three_closures_lt_top
  rcases MeasureTheory.Measure.euclideanHausdorffMeasure_zero_or_top hlt
    (junctions S.Ω (gradient (legendreConj S.Ω φ)) Y_comp) with h0 | htop
  · exact h0
  · exact absurd htop hfin.ne

end DiscontinuousGeometry

section TargetPullbackAndDiscretePotential

/-- Canonical pulled-back target function `u_ψ(x) = ψ(∇φ_l(x))` on `Ω_l ∪ (∂Ω ∩ closure Ω_l)`
for `ψ ∈ C_c^∞(ℝ^d)` vanishing on `G⁻¹(O)` with open `O ⊇ ∂Σ`
(`sections/discontinuoustransport.tex:328,337-340`). -/
noncomputable def TearGeometry.targetPullback {d k : ℕ} (g : TearGeometry d k)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if hx : (activeClosures g.G g.Y x).Nonempty then
    have hi : x ∈ closure (componentRegion g.G g.Y ((activeClosures g.G g.Y x).min' hx)) := by
      have hm := (activeClosures g.G g.Y x).min'_mem hx
      simpa [activeClosures] using hm
    ψ (g.gradPhiAt ((activeClosures g.G g.Y x).min' hx) hi)
  else 0

/-- Characterization of `targetPullback` on each component `Ω_l` (`discontinuoustransport.tex:328`):
`g.targetPullback ψ x = ψ (g.gradPhiAt l hl)` for every `x ∈ Ω_l` (independent of index choice). -/
lemma TearGeometry.targetPullback_eq_of_mem_componentRegion {d k : ℕ} (g : TearGeometry d k)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) {l : Fin k} {x : EuclideanSpace ℝ (Fin d)}
    (hx_mem : x ∈ componentRegion g.G g.Y l) (hx_cl : x ∈ closure (componentRegion g.G g.Y l)) :
    g.targetPullback ψ x = ψ (g.gradPhiAt l hx_cl) := by
  have hl_act : l ∈ activeClosures g.G g.Y x := by simpa [activeClosures] using hx_cl
  have hne : (activeClosures g.G g.Y x).Nonempty := ⟨l, hl_act⟩
  have hsing : activeClosures g.G g.Y x = {l} := by
    ext j
    simp only [Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hjl
      have hj_cl : x ∈ closure (componentRegion g.G g.Y j) := by simpa [activeClosures] using hj
      have hp_in_l : g.gradPhiAt j hj_cl ∈ g.Y l :=
        g.preimage_componentRegion_subset l (g.gradPhiAt j hj_cl)
          (by rw [g.G_gradPhiAt j hj_cl]; exact hx_mem)
      exact Set.disjoint_left.mp (g.disjoint_Y hjl) (g.gradPhiAt_mem_Y j hj_cl) hp_in_l
    · rintro rfl; exact hl_act
  simp only [TearGeometry.targetPullback, hne, ↓reduceDIte]
  have hmin : (activeClosures g.G g.Y x).min' hne = l := by simp [hsing]
  congr 1
  exact g.gradPhiAt_unique l hx_cl (by rw [← hmin]; exact g.gradPhiAt_mem_Y _ _) (g.G_gradPhiAt _ _)

/-- Characterization of `targetPullback` on `∂Ω ∩ closure Ω_l`
(`discontinuoustransport.tex:337-340`): under the vanishing assumption `∀ p, G p ∈ O → ψ p = 0`
with `∂Σ ⊆ O`, `g.targetPullback ψ x = ψ (g.gradPhiAt l hl)` for every `x ∈ ∂Ω ∩ closure Ω_l`
(independent of index choice even on boundary overlaps `∂Ω ∩ closure Ω_i ∩ closure Ω_l`). -/
lemma TearGeometry.targetPullback_eq_of_mem_frontier {d k : ℕ} (g : TearGeometry d k)
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO_sub : tearBoundary g.Ω g.G g.Y ⊆ O)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_zero : ∀ p, g.G p ∈ O → ψ p = 0)
    {l : Fin k} {x : EuclideanSpace ℝ (Fin d)}
    (hx_fr : x ∈ frontier g.Ω) (hx_cl : x ∈ closure (componentRegion g.G g.Y l)) :
    g.targetPullback ψ x = ψ (g.gradPhiAt l hx_cl) := by
  have hl_act : l ∈ activeClosures g.G g.Y x := by simpa [activeClosures] using hx_cl
  have hne : (activeClosures g.G g.Y x).Nonempty := ⟨l, hl_act⟩
  simp only [TearGeometry.targetPullback, hne, ↓reduceDIte]
  set i := (activeClosures g.G g.Y x).min' hne
  have hi_cl : x ∈ closure (componentRegion g.G g.Y i) := by
    have hm := (activeClosures g.G g.Y x).min'_mem hne
    simpa [i, activeClosures] using hm
  by_cases hil : i = l
  · congr 1
    exact g.gradPhiAt_unique l hx_cl
      (by rw [← hil]; exact g.gradPhiAt_mem_Y _ _) (g.G_gradPhiAt _ _)
  · have hx_tb : x ∈ tearBoundary g.Ω g.G g.Y :=
      ⟨g.inter_closure_subset_closure_tear i l hil ⟨hi_cl, hx_cl⟩, hx_fr⟩
    have hx_O : x ∈ O := hO_sub hx_tb
    rw [hψ_zero _ (by rw [g.G_gradPhiAt]; exact hx_O),
      hψ_zero _ (by rw [g.G_gradPhiAt]; exact hx_O)]

lemma discreteBrenierPotential_convexOn {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : Convex ℝ Ω) :
    ConvexOn ℝ Ω (discreteBrenierPotential T w) := by
  refine ⟨hΩ, fun x _ y _ a b ha hb hab => ?_⟩
  unfold discreteBrenierPotential
  rw [Finset.sup'_le_iff]
  intro i _
  have hx : ⟪x, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun j => ⟪x, T.z j⟫ - (1 / 2 : ℝ) * ‖T.z j‖ ^ 2 + w j) :=
    Finset.le_sup' (f := fun j => ⟪x, T.z j⟫ - (1 / 2 : ℝ) * ‖T.z j‖ ^ 2 + w j) (Finset.mem_univ i)
  have hy : ⟪y, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun j => ⟪y, T.z j⟫ - (1 / 2 : ℝ) * ‖T.z j‖ ^ 2 + w j) :=
    Finset.le_sup' (f := fun j => ⟪y, T.z j⟫ - (1 / 2 : ℝ) * ‖T.z j‖ ^ 2 + w j) (Finset.mem_univ i)
  have hlin : ⟪a • x + b • y, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i =
      a * (⟪x, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i) +
        b * (⟪y, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have : (a + b) * (-(1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i) =
        -(1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i := by rw [hab, one_mul]
    linarith
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

lemma discreteBrenierPotential_continuous {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (T : DiscreteTarget d Y)
    (w : Fin T.n → ℝ) :
    Continuous (discreteBrenierPotential T w) := by
  unfold discreteBrenierPotential
  have haux : ∀ (s : Finset (Fin T.n)) (hs : s.Nonempty),
      Continuous (fun x => s.sup' hs (fun i => ⟪x, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
    | @insert a s ha ih =>
      intro hs
      rcases s.eq_empty_or_nonempty with rfl | hne
      · have heq : (fun x => (insert a ∅ : Finset (Fin T.n)).sup' hs
              (fun i => ⟪x, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i)) =
            fun x => ⟪x, T.z a⟫ - (1 / 2 : ℝ) * ‖T.z a‖ ^ 2 + w a := by
          ext x; simp
        rw [heq]
        fun_prop
      · have heq : (fun x => (insert a s).sup' (Finset.insert_nonempty a s)
            (fun i => ⟪x, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i)) =
          fun x => max (⟪x, T.z a⟫ - (1 / 2 : ℝ) * ‖T.z a‖ ^ 2 + w a)
            (s.sup' hne (fun i => ⟪x, T.z i⟫ - (1 / 2 : ℝ) * ‖T.z i‖ ^ 2 + w i)) := by
          ext x; exact Finset.sup'_insert hne _
        rw [heq]
        exact Continuous.max (by fun_prop) (ih hne)
  exact haux Finset.univ Finset.univ_nonempty

end TargetPullbackAndDiscretePotential

end LaguerreLaplacian

end
