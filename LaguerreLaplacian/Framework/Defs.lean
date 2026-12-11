/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Convergence Framework Definitions

Core definitions and characterizations for the abstract form-convergence
framework (`prop:convergence`, `appendices/framework.tex:7-26`, `sections/setting.tex:255-259`):
- `NonnegQuadraticForm`, `FormDomain` (with its Hilbert inner product),
  `NonnegQuadraticForm.IsClosed`;
- `NonnegQuadraticForm.opDomain`, `NonnegQuadraticForm.associatedOperator` and its weak-operator
  characterization;
- `NonnegQuadraticForm.minMaxEigenvalue`, `HasCompactShiftedResolvent`, `pmapEigenspace`,
  `spectralSubspace`, `spectralProjection`;
- `ascendingEigenvalues`, `discreteEigenvalue`, `discreteSpectralSubspace`,
  `discreteSpectralProjection`, and `IsRecoverySeq`.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace LaguerreLaplacian.Framework

/-! ### Nonnegative extended quadratic forms and form domain -/

section QuadraticForms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A nonnegative quadratic form `Q` defined on a linear subspace `domain ≤ H`,
representing a function `H → [0, +∞]` whose finite locus is a linear subspace on which it is
a nonnegative quadratic form (`appendices/framework.tex:8`). -/
structure NonnegQuadraticForm (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  /-- The finite domain `D(Q) = { u ∈ H : Q(u) < ∞ }` as a linear subspace of `H`. -/
  domain : Submodule ℝ H
  /-- The quadratic form on `D(Q)`. -/
  form : QuadraticForm ℝ domain
  /-- Nonnegativity of `Q` on `D(Q)`. -/
  nonneg : ∀ v : domain, 0 ≤ form v

namespace NonnegQuadraticForm

/-- View `Q : NonnegQuadraticForm H` as an extended nonnegative function `H → [0, +∞]`,
taking the value `+∞` outside `Q.domain`. -/
noncomputable def toENNReal (Q : NonnegQuadraticForm H) (u : H) : ℝ≥0∞ :=
  by
    classical
    exact if hu : u ∈ Q.domain then ENNReal.ofReal (Q.form ⟨u, hu⟩) else ⊤

/-- The symmetric bilinear polarization `Q(u, v)` of `Q` on `Q.domain`, defined via Mathlib's
`QuadraticMap.associatedHom`
(`(1/2) * (Q(u + v) - Q(u) - Q(v)) = (1/4) * (Q(u + v) - Q(u - v))`). -/
noncomputable def polar (Q : NonnegQuadraticForm H) : Q.domain →ₗ[ℝ] Q.domain →ₗ[ℝ] ℝ :=
  QuadraticMap.associatedHom ℝ Q.form

lemma polar_self (Q : NonnegQuadraticForm H) (v : Q.domain) :
    Q.polar v v = Q.form v :=
  QuadraticMap.associated_eq_self_apply ℝ Q.form v

lemma polar_symm (Q : NonnegQuadraticForm H) (u v : Q.domain) :
    Q.polar u v = Q.polar v u :=
  QuadraticMap.associated_isSymm ℝ Q.form u v

lemma polar_eq_quarter (Q : NonnegQuadraticForm H) (u v : Q.domain) :
    Q.polar u v = (1 / 4 : ℝ) * (Q.form (u + v) - Q.form (u - v)) := by
  have hplus : Q.form (u + v) = Q.form u + Q.form v + 2 * Q.polar u v := by
    have h := Q.polar_self (u + v)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      Q.polar_self u, Q.polar_self v, Q.polar_symm v u] at h
    linarith
  have hminus : Q.form (u - v) = Q.form u + Q.form v - 2 * Q.polar u v := by
    have h := Q.polar_self (u - v)
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
      Q.polar_self u, Q.polar_self v, Q.polar_symm v u] at h
    linarith
  linarith

end NonnegQuadraticForm

/-- Type synonym for `Q.domain` endowed with the form inner product
`⟪u, v⟫_{D(Q)} = ⟪u, v⟫_H + Q(u, v)` and norm `‖u‖_{D(Q)}^2 = ‖u‖_H^2 + Q(u)`
(`appendices/framework.tex:35`). -/
structure FormDomain (Q : NonnegQuadraticForm H) where
  /-- Underlying element of `Q.domain`. -/
  val : Q.domain

namespace FormDomain

variable {Q : NonnegQuadraticForm H}

@[ext]
lemma ext {u v : FormDomain Q} (h : u.val = v.val) : u = v := by
  cases u; cases v; congr

instance : AddCommGroup (FormDomain Q) where
  add u v := ⟨u.val + v.val⟩
  add_assoc u v w := ext (add_assoc u.val v.val w.val)
  zero := ⟨0⟩
  zero_add u := ext (zero_add u.val)
  add_zero u := ext (add_zero u.val)
  nsmul n u := ⟨n • u.val⟩
  nsmul_zero u := ext (zero_nsmul u.val)
  nsmul_succ n u := ext (succ_nsmul u.val n)
  neg u := ⟨-u.val⟩
  zsmul n u := ⟨n • u.val⟩
  zsmul_zero' u := ext (zero_zsmul u.val)
  zsmul_succ' n u := ext (SubNegMonoid.zsmul_succ' n u.val)
  zsmul_neg' n u := ext (SubNegMonoid.zsmul_neg' n u.val)
  neg_add_cancel u := ext (neg_add_cancel u.val)
  add_comm u v := ext (add_comm u.val v.val)

instance : Module ℝ (FormDomain Q) where
  smul c u := ⟨c • u.val⟩
  one_smul u := ext (one_smul ℝ u.val)
  mul_smul c d u := ext (mul_smul c d u.val)
  smul_zero c := ext (smul_zero c)
  smul_add c u v := ext (smul_add c u.val v.val)
  add_smul c d u := ext (add_smul c d u.val)
  zero_smul u := ext (zero_smul ℝ u.val)

/-- The `InnerProductSpace.Core` structure for `FormDomain Q`. -/
@[instance_reducible]
noncomputable def innerCore (Q : NonnegQuadraticForm H) :
    InnerProductSpace.Core ℝ (FormDomain Q) where
  inner u v := ⟪(u.val : H), (v.val : H)⟫ + Q.polar u.val v.val
  conj_inner_symm u v := by
    simp only [conj_trivial, real_inner_comm, Q.polar_symm]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real, Q.polar_self]
    exact add_nonneg real_inner_self_nonneg (Q.nonneg u.val)
  definite u hu := by
    rw [Q.polar_self] at hu
    have h1 : 0 ≤ ⟪(u.val : H), (u.val : H)⟫ := real_inner_self_nonneg
    have h2 : 0 ≤ Q.form u.val := Q.nonneg u.val
    have h0 : ⟪(u.val : H), (u.val : H)⟫ = 0 := by linarith
    have hv : (u.val : H) = 0 := inner_self_eq_zero.mp h0
    exact ext (Subtype.ext hv)
  add_left u v w := by
    change ⟪(u.val : H) + (v.val : H), (w.val : H)⟫ + Q.polar (u.val + v.val) w.val =
      (⟪(u.val : H), (w.val : H)⟫ + Q.polar u.val w.val) +
      (⟪(v.val : H), (w.val : H)⟫ + Q.polar v.val w.val)
    rw [inner_add_left, map_add, LinearMap.add_apply]
    ring
  smul_left u v c := by
    change ⟪c • (u.val : H), (v.val : H)⟫ + Q.polar (c • u.val) v.val =
      c * (⟪(u.val : H), (v.val : H)⟫ + Q.polar u.val v.val)
    rw [real_inner_smul_left, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

noncomputable instance : NormedAddCommGroup (FormDomain Q) :=
  (innerCore Q).toNormedAddCommGroup

noncomputable instance : InnerProductSpace ℝ (FormDomain Q) :=
  InnerProductSpace.ofCore (innerCore Q).toCore

lemma inner_def (u v : FormDomain Q) :
    ⟪u, v⟫ = ⟪(u.val : H), (v.val : H)⟫ + Q.polar u.val v.val :=
  rfl

lemma norm_sq (u : FormDomain Q) :
    ‖u‖ ^ 2 = ‖(u.val : H)‖ ^ 2 + Q.form u.val := by
  rw [← real_inner_self_eq_norm_sq, inner_def, real_inner_self_eq_norm_sq, Q.polar_self]

end FormDomain

/-- A nonnegative quadratic form `Q` is **closed** iff its form domain `FormDomain Q`
is complete with respect to the form norm `‖v‖_{D(Q)}^2 = ‖v‖_H^2 + Q(v)`
(`appendices/framework.tex:15,35`). -/
def NonnegQuadraticForm.IsClosed (Q : NonnegQuadraticForm H) : Prop :=
  CompleteSpace (FormDomain Q)

/-! ### Associated unbounded operator, resolvent, and spectral objects -/

namespace NonnegQuadraticForm

/-- Domain `D(L) ⊂ D(Q)` of the operator associated with `Q` (`sections/setting.tex:255-258`):
those `u ∈ D(Q)` for which there exists `b ∈ H` such that `Q(u, v) = ⟪b, v⟫` for all `v ∈ D(Q)`. -/
def opDomain (Q : NonnegQuadraticForm H) : Submodule ℝ H where
  carrier := { u : H | ∃ hu : u ∈ Q.domain, ∃ b : H,
    ∀ v : Q.domain, Q.polar ⟨u, hu⟩ v = ⟪b, (v : H)⟫ }
  add_mem' := by
    rintro u₁ u₂ ⟨hu₁, b₁, hb₁⟩ ⟨hu₂, b₂, hb₂⟩
    refine ⟨Q.domain.add_mem hu₁ hu₂, b₁ + b₂, fun v => ?_⟩
    have hadd : (⟨u₁ + u₂, Q.domain.add_mem hu₁ hu₂⟩ : Q.domain) = ⟨u₁, hu₁⟩ + ⟨u₂, hu₂⟩ := rfl
    rw [hadd, map_add, LinearMap.add_apply, hb₁ v, hb₂ v, inner_add_left]
  zero_mem' := ⟨Q.domain.zero_mem, 0, fun v => by
    have h0 : (⟨0, Q.domain.zero_mem⟩ : Q.domain) = 0 := rfl
    simp [h0]⟩
  smul_mem' := by
    rintro c u ⟨hu, b, hb⟩
    refine ⟨Q.domain.smul_mem c hu, c • b, fun v => ?_⟩
    have hsmul : (⟨c • u, Q.domain.smul_mem c hu⟩ : Q.domain) = c • ⟨u, hu⟩ := rfl
    rw [hsmul, map_smul, LinearMap.smul_apply, smul_eq_mul, hb v, real_inner_smul_left]

lemma opDomain_le_domain (Q : NonnegQuadraticForm H) : Q.opDomain ≤ Q.domain :=
  fun _ ⟨hu, _⟩ => hu

/-- For a densely defined form `Q`, every `u ∈ Q.opDomain` determines a **unique** `b ∈ H`
satisfying the weak equation `Q(u, v) = ⟪b, v⟫` for all `v ∈ D(Q)`. -/
lemma existsUnique_associated_val (Q : NonnegQuadraticForm H)
    (hDense : Dense (Q.domain : Set H)) (u : Q.opDomain) :
    ∃! b : H, ∀ v : Q.domain, Q.polar ⟨u.1, Q.opDomain_le_domain u.2⟩ v = ⟪b, (v : H)⟫ := by
  obtain ⟨hu, b, hb⟩ := u.2
  refine ⟨b, hb, fun b' hb' => ?_⟩
  have horth : ∀ v ∈ (Q.domain : Set H), ⟪b' - b, v⟫ = 0 := by
    intro v hv
    rw [inner_sub_left, ← hb' ⟨v, hv⟩, ← hb ⟨v, hv⟩, sub_self]
  have hcont : Continuous (fun w : H => ⟪b' - b, w⟫) := (innerSL ℝ (b' - b)).continuous
  have hzero : ⟪b' - b, b' - b⟫ = 0 := by
    have hcl : (b' - b) ∈ closure (Q.domain : Set H) := hDense (b' - b)
    have heq : Set.EqOn (fun w : H => ⟪b' - b, w⟫) (fun _ => (0 : ℝ)) (Q.domain : Set H) :=
      horth
    exact heq.closure hcont continuous_const hcl
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- The unbounded operator `L : D(L) → H` associated with a densely defined nonnegative quadratic
form `Q` (`sections/setting.tex:255-259`, eq. `eq:weak-operator`), defined canonically via the
proved existence-and-uniqueness theorem `existsUnique_associated_val`. -/
noncomputable def associatedOperator (Q : NonnegQuadraticForm H)
    (hDense : Dense (Q.domain : Set H)) : H →ₗ.[ℝ] H where
  domain := Q.opDomain
  toFun :=
    { toFun := fun u => (Q.existsUnique_associated_val hDense u).choose
      map_add' := fun u₁ u₂ => by
        refine (Q.existsUnique_associated_val hDense (u₁ + u₂)).unique
          (Q.existsUnique_associated_val hDense (u₁ + u₂)).choose_spec.1 (fun v => ?_)
        have h1 := (Q.existsUnique_associated_val hDense u₁).choose_spec.1 v
        have h2 := (Q.existsUnique_associated_val hDense u₂).choose_spec.1 v
        have hadd : (⟨(u₁ + u₂ : Q.opDomain).1, Q.opDomain_le_domain (u₁ + u₂).2⟩ : Q.domain) =
            ⟨u₁.1, Q.opDomain_le_domain u₁.2⟩ + ⟨u₂.1, Q.opDomain_le_domain u₂.2⟩ := rfl
        rw [hadd, map_add, LinearMap.add_apply, h1, h2, inner_add_left]
      map_smul' := fun c u => by
        refine (Q.existsUnique_associated_val hDense (c • u)).unique
          (Q.existsUnique_associated_val hDense (c • u)).choose_spec.1 (fun v => ?_)
        have h1 := (Q.existsUnique_associated_val hDense u).choose_spec.1 v
        have hsmul : (⟨(c • u : Q.opDomain).1, Q.opDomain_le_domain (c • u).2⟩ : Q.domain) =
            c • ⟨u.1, Q.opDomain_le_domain u.2⟩ := rfl
        rw [hsmul, map_smul, LinearMap.smul_apply, smul_eq_mul, h1,
          RingHom.id_apply, real_inner_smul_left] }

/-- Characterization of membership in the domain of `Q.associatedOperator hDense`. -/
theorem mem_associatedOperator_domain_iff (Q : NonnegQuadraticForm H)
    (hDense : Dense (Q.domain : Set H)) (u : H) :
    u ∈ (Q.associatedOperator hDense).domain ↔
      ∃ hu : u ∈ Q.domain, ∃ b : H, ∀ v : Q.domain, Q.polar ⟨u, hu⟩ v = ⟪b, (v : H)⟫ :=
  Iff.rfl

/-- Full weak-operator characterization of `Q.associatedOperator hDense`
(`sections/setting.tex:256-258`, eq. `eq:weak-operator`). -/
theorem associatedOperator_apply_iff (Q : NonnegQuadraticForm H)
    (hDense : Dense (Q.domain : Set H)) (u : (Q.associatedOperator hDense).domain) (b : H) :
    Q.associatedOperator hDense u = b ↔
      ∀ v : Q.domain, Q.polar ⟨u.1, Q.opDomain_le_domain u.2⟩ v = ⟪b, (v : H)⟫ := by
  constructor
  · rintro rfl
    exact (Q.existsUnique_associated_val hDense u).choose_spec.1
  · intro hb
    exact (Q.existsUnique_associated_val hDense u).unique
      (Q.existsUnique_associated_val hDense u).choose_spec.1 hb

/-- The `m`-th min-max Rayleigh quotient value of `Q` (0-based: `m = 0` corresponds to `λ_1`
over 1-dimensional subspaces, `m = 1` to `λ_2` over 2-dimensional subspaces, etc.),
with `sInf ∅ = ⊤` (`appendices/framework.tex:20`). -/
noncomputable def minMaxEigenvalue (Q : NonnegQuadraticForm H) (m : ℕ) : ℝ≥0∞ :=
  sInf { r : ℝ≥0∞ | ∃ V : Submodule ℝ H,
    V ≤ Q.domain ∧ Module.finrank ℝ V = m + 1 ∧
    r = ⨆ v : { v : H // v ∈ V ∧ v ≠ 0 }, Q.toENNReal v.1 / ENNReal.ofReal (‖v.1‖ ^ 2) }

end NonnegQuadraticForm

/-- An unbounded operator `L : H →ₗ.[ℝ] H` has **compact shifted resolvent** if there exists a
compact bounded operator `R : H →L[ℝ] H` inverting `1 + L`
(`appendices/framework.tex:21,54`). For a nonnegative self-adjoint operator, `-1` lies in the
resolvent set, so this is equivalent to having compact resolvent at every `z ∈ ρ(L)`. -/
def HasCompactShiftedResolvent (L : H →ₗ.[ℝ] H) : Prop :=
  ∃ R : H →L[ℝ] H, IsCompactOperator R ∧
    (∀ f : H, ∃ hRf : R f ∈ L.domain, R f + L ⟨R f, hRf⟩ = f) ∧
    (∀ u : L.domain, R ((u : H) + L u) = u)

/-- The eigenspace of an unbounded operator `L : H →ₗ.[ℝ] H` for eigenvalue `μ : ℝ`:
`{ u ∈ D(L) : L u = μ • u }`. -/
def pmapEigenspace (L : H →ₗ.[ℝ] H) (μ : ℝ) : Submodule ℝ H where
  carrier := { u : H | ∃ hu : u ∈ L.domain, L ⟨u, hu⟩ = μ • u }
  add_mem' := by
    rintro u v ⟨hu, hLu⟩ ⟨hv, hLv⟩
    refine ⟨L.domain.add_mem hu hv, ?_⟩
    have hadd : (⟨u + v, L.domain.add_mem hu hv⟩ : L.domain) = ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
    rw [hadd, L.map_add, hLu, hLv, smul_add]
  zero_mem' := ⟨L.domain.zero_mem, by
    have h0 : (⟨0, L.domain.zero_mem⟩ : L.domain) = 0 := rfl
    rw [h0, L.map_zero, smul_zero]⟩
  smul_mem' := by
    rintro c u ⟨hu, hLu⟩
    refine ⟨L.domain.smul_mem c hu, ?_⟩
    have hsmul : (⟨c • u, L.domain.smul_mem c hu⟩ : L.domain) = c • ⟨u, hu⟩ := rfl
    rw [hsmul, L.map_smul, hLu, smul_comm]

/-- The canonical spectral subspace of `L` up to threshold `t ∈ [0, +∞]`:
the span of all eigenspaces of `L` with eigenvalue `μ ≤ t`. At a spectral gap `λ_m < λ_{m+1}`
with `t = λ_m`, this is canonically the `(m + 1)`-dimensional span of the first `m + 1`
eigenfunctions of `L`. -/
def spectralSubspace (L : H →ₗ.[ℝ] H) (t : ℝ≥0∞) : Submodule ℝ H :=
  ⨆ (μ : ℝ) (_ : (μ : EReal) ≤ (t : EReal)), pmapEigenspace L μ

/-- The `H`-orthogonal projection onto the closure of `spectralSubspace L t`
(which equals `spectralSubspace L t` itself whenever it is finite-dimensional, in particular
at every spectral gap `λ_m < λ_{m+1}`). -/
noncomputable def spectralProjection [CompleteSpace H] (L : H →ₗ.[ℝ] H) (t : ℝ≥0∞) :
    H →L[ℝ] H :=
  letI : CompleteSpace (spectralSubspace L t).topologicalClosure :=
    (spectralSubspace L t).isClosed_topologicalClosure.completeSpace_coe
  (spectralSubspace L t).topologicalClosure.starProjection

/-! ### Finite-dimensional ascending eigenvalues and discrete spectral projections -/

section DiscreteSpectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The eigenvalues of a symmetric linear operator `A` on an `n`-dimensional real inner product
space, sorted in **nondecreasing** order (`λ_{N,1} ≤ λ_{N,2} ≤ ⋯ ≤ λ_{N,N}`, 0-indexed). -/
noncomputable def ascendingEigenvalues {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) {n : ℕ}
    (hn : Module.finrank ℝ E = n) : Fin n → ℝ :=
  fun i => hA.eigenvalues hn i.rev

lemma ascendingEigenvalues_monotone {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) {n : ℕ}
    (hn : Module.finrank ℝ E = n) : Monotone (ascendingEigenvalues hA hn) :=
  fun _ _ hij => hA.eigenvalues_antitone hn (Fin.rev_le_rev.mpr hij)

/-- The `m`-th eigenvalue of a positive semidefinite operator `A` on finite-dimensional `E`
in `[0, +∞]` (0-indexed), equal to `ascendingEigenvalues hA.isSymmetric rfl ⟨m, hm⟩` when
`m < dim E` and `+∞` when `m ≥ dim E` (matching `appendices/framework.tex:20,57`). -/
noncomputable def discreteEigenvalue {A : E →ₗ[ℝ] E} (hA : A.IsPositive) (m : ℕ) : ℝ≥0∞ :=
  if hm : m < Module.finrank ℝ E then
    ENNReal.ofReal (ascendingEigenvalues hA.isSymmetric rfl ⟨m, hm⟩)
  else
    ⊤

lemma discreteEigenvalue_eq_of_lt {A : E →ₗ[ℝ] E} (hA : A.IsPositive) {n : ℕ}
    (hn : Module.finrank ℝ E = n) {m : ℕ} (hm : m < n) :
    discreteEigenvalue hA m = ENNReal.ofReal (ascendingEigenvalues hA.isSymmetric hn ⟨m, hm⟩) := by
  subst hn
  simp [discreteEigenvalue, hm]

/-- The canonical reconstructed spectral subspace in `H` of `A` up to threshold `t ∈ [0, +∞]`:
the image under the linear isometry `I : E →ₗᵢ[ℝ] H` of the span of all eigenspaces of `A`
with eigenvalue `μ ≤ t`. -/
def discreteSpectralSubspace (A : E →ₗ[ℝ] E) (I : E →ₗᵢ[ℝ] H) (t : ℝ≥0∞) : Submodule ℝ H :=
  (⨆ (μ : ℝ) (_ : (μ : EReal) ≤ (t : EReal)), Module.End.eigenspace A μ).map I.toLinearMap

/-- The `H`-orthogonal projection onto `discreteSpectralSubspace A I t` (which is always
finite-dimensional and hence closed). At a spectral gap `λ_{k,m} < λ_{k,m+1}` with `t = λ_{k,m}`,
this is canonically the `H`-orthogonal projection `Π_{k,m+1}` onto the span of the first `m + 1`
reconstructed eigenvectors of `A`. -/
noncomputable def discreteSpectralProjection (A : E →ₗ[ℝ] E) (I : E →ₗᵢ[ℝ] H) (t : ℝ≥0∞) :
    H →L[ℝ] H :=
  letI : FiniteDimensional ℝ (discreteSpectralSubspace A I t) :=
    Submodule.finiteDimensional_of_le
      (show discreteSpectralSubspace A I t ≤ LinearMap.range I.toLinearMap from
        fun _ ⟨x, _, hx⟩ => ⟨x, hx⟩)
  (discreteSpectralSubspace A I t).starProjection

end DiscreteSpectrum

/-- Recovery sequence predicate (`sections/setting.tex:224-229`, `appendices/framework.tex:13`):
`I_k s_k → v` strongly in `H` and `Q_k(s_k) = ⟪A_k s_k, s_k⟫ → Q(v)`. -/
def IsRecoverySeq {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)]
    [∀ k, InnerProductSpace ℝ (E k)]
    (I : ∀ k, E k →ₗᵢ[ℝ] H) (A : ∀ k, E k →ₗ[ℝ] E k)
    (Q : NonnegQuadraticForm H) (v : Q.domain) (s : ∀ k, E k) : Prop :=
  Tendsto (fun k => I k (s k)) atTop (𝓝 (v : H)) ∧
  Tendsto (fun k => ⟪A k (s k), s k⟫) atTop (𝓝 (Q.form v))

end QuadraticForms

end LaguerreLaplacian.Framework
