/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import SymplecticGeometry.Geometry.Lie.Exponential.Circle
public import TauCeti.Geometry.Lie.MaurerCartan
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Submersion
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.FundamentalVectorField
public import TauCeti.Geometry.Manifold.FiberBundle.Submersion
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.Connection.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.GaugeCurvature
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.MapCoeff
import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.Connection.Curvature
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import SymplecticGeometry.Geometry.Manifold.DeRham.Circle
import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.BasicForm
import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.Trivialization
import TauCeti.Geometry.Manifold.FiberBundle.Principal.LocalPotential
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth

/-!
# Connection forms on principal circle bundles

Let `P` be a smooth principal `Circle`-bundle over a manifold `B`, with charted total space
`TauCeti.ManifoldTotalSpace Circle P` and projection `π`. A connection form on `P` is written here
as a real `1`-form `α` on the total space, the connection form `i α` with values in `i ℝ` of
McDuff–Salamon: `α` is invariant under the action of `Circle` and takes the value `1` on the
fundamental vector field of `1 ∈ ℝ`, read in the Lie algebra of `Circle` through `Circle.exp`
(`SymplecticGeometry.circleLieGenerator`).

Writing `ξ₀ = circleLieGenerator`, the `𝔤`-valued form `α ξ₀` is a connection form (Tau Ceti's
`TauCeti.PrincipalBundle.IsConnectionForm`) exactly when `α` is a circle connection form, and its
curvature is `(d α) ξ₀`, since the bracket term vanishes on the line `𝔤`.

The exterior derivative `d α` is invariant and, as the curvature of a connection form, vanishes on
vertical vectors, so it is basic and descends along `π`: its curvature `hα.curvature` is the
unique `2`-form on `B` whose pull-back is `d α`. The connection forms form an affine space over
the `1`-forms on `B`: two of them differ by the pull-back `π^* a` of a unique `1`-form, and
adding `π^* a` adds `d a` to the curvature. Over the base set of an equivariant trivialization
with fibre coordinate `θ`, the pull-back `θ^* dθ` of the angular form of the circle satisfies
both conditions of a connection form, and in the trivialization of a local section `σ`, a
connection form is `θ^* dθ + π^* (σ^* α)`. The existence of connection forms,
`exists_isCircleConnectionForm`, is the case `G = Circle` of the general existence theorem, in
`Principal/Connection/Circle.lean`.

## Main definitions

* `SymplecticGeometry.IsCircleConnectionForm α`: `α` is a connection form.
* `SymplecticGeometry.IsCircleConnectionForm.curvature`: the curvature of a connection form.
* `SymplecticGeometry.IsCircleConnectionCurvature P σ`: the `2`-form `σ` on `B` is the curvature
  of some connection form on `P`.

## Main results

* `SymplecticGeometry.isConnectionForm_mapCoeff_iff`: `α ξ₀` is a connection form exactly when
  `α` is a circle connection form.
* `SymplecticGeometry.leftMaurerCartanForm_circle_apply`,
  `SymplecticGeometry.mapCoeff_toSpanSingleton_circleAngularForm`: the left Maurer–Cartan form of
  `Circle` is `dθ ξ₀`, for the angular form `dθ`.
* `SymplecticGeometry.IsCircleConnectionForm.mpullback_op_smul_apply`: the transformation law
  `(s • g)^* α = s^* α + g^* dθ` for maps `s` into the total space and `g` into `Circle`.
* `SymplecticGeometry.IsCircleConnectionForm.mpullback_curvature`,
  `SymplecticGeometry.IsCircleConnectionForm.curvature_eq_iff`: the curvature is the unique form on
  the base whose pull-back is `d α`.
* `SymplecticGeometry.IsCircleConnectionForm.add_mpullback`,
  `SymplecticGeometry.IsCircleConnectionForm.existsUnique_eq_add_mpullback`,
  `SymplecticGeometry.IsCircleConnectionForm.curvature_add_mpullback`: the affine structure.
* `SymplecticGeometry.mpullback_op_smul_mpullback_trivialization_snd`,
  `SymplecticGeometry.mpullback_trivialization_snd_apply_rightFundamentalVectorField`: over the
  base set of an equivariant trivialization with fibre coordinate `θ`, `θ^* dθ` is invariant and
  takes the value `1` on the fundamental vector field.
* `SymplecticGeometry.IsCircleConnectionForm.apply_eq_mpullback_add_mpullback`: the local form in
  the trivialization of a local section.
* `SymplecticGeometry.IsCircleConnectionForm.mpullback_apply_eq_mpullback_division_add`: a change
  of local section `τ = σ • g` adds `g^* dθ` to the pull-back of a connection form.
* `SymplecticGeometry.IsCircleConnectionForm.mpullback_apply_op_circleExp_smul_eq_mextDeriv_add`:
  for a real phase, `τ = σ • exp (f i)`, it adds `df`.
* `SymplecticGeometry.IsCircleConnectionForm.curvature_apply_eq_mextDeriv_mpullback`: near a
  point where a section `σ` is smooth, the curvature is `d (σ^* α)`.

## Implementation notes

That `d α` vanishes on vertical vectors is the case `G = Circle` of
`TauCeti.PrincipalBundle.IsConnectionForm.isSemibasic_gaugeCurvature`, applied to
`α ξ₀` through `SymplecticGeometry.isConnectionForm_mapCoeff_iff` and
`TauCeti.gaugeCurvature_mapCoeff_toSpanSingleton`.

The transformation law `IsCircleConnectionForm.mpullback_op_smul_apply` is Tau Ceti's law for a
commutative structure group,
`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_op_smul_apply_of_isMulCommutative`, applied to
`α ξ₀` and read back through the injectivity of `r ↦ r ξ₀`, with the Maurer–Cartan form of `Circle`
written as `dθ ξ₀`. The change of local section is that law for `τ = σ • g`, where `g` is the
transition `TauCeti.PrincipalBundle.division` from `σ` to `τ`. The local form is the same law for
the identity of the total space, written as `y ↦ σ (π y) • θ y` with `θ` the fibre coordinate of
the trivialization of `σ`, together with the chain rule for `σ ∘ π`.

The two local lemmas over a trivialization are short rewrites with
`Bundle.Trivialization.mpullback_op_smul_mpullback_snd` and
`Bundle.Trivialization.mfderiv_snd_rightFundamentalVectorField`, which do not involve the angular
form.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.7
  (circle bundles, connection forms and their curvature).
* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §6 (the global
  angular form of a circle bundle).
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §§1–5 (connection forms of principal bundles, their existence and curvature).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite TauCeti TauCeti.Lie
open TauCeti.PrincipalBundle (IsConnectionForm)
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)]

omit [IsManifold IB ∞ B] in
/-- A vertical tangent vector of the total space of a principal `Circle`-bundle is a multiple of
the fundamental vector field of any nonzero element `ξ` of the Lie algebra of `Circle`. -/
theorem exists_eq_smul_rightFundamentalVectorField_of_mfderiv_proj_eq_zero {n : ℕ∞ω}
    {ξ : GroupLieAlgebra (𝓡 1) Circle} (hξ : ξ ≠ 0)
    {x : ManifoldTotalSpace Circle P} {v : TangentSpace (IB.prod (𝓡 1)) x}
    (hv : mfderiv (IB.prod (𝓡 1)) IB (ManifoldTotalSpace.projContMDiffMap n Circle P IB (𝓡 1)) x
      v = 0) :
    ∃ c : ℝ, v = c • rightFundamentalVectorField (IB.prod (𝓡 1)) ξ x := by
  have hv' : v ∈ LinearMap.range (PrincipalBundle.rightFundamentalLinearMap IB (𝓡 1) x) := by
    rw [PrincipalBundle.range_rightFundamentalLinearMap_eq_ker_mfderiv_proj]
    rw [ManifoldTotalSpace.coe_projContMDiffMap] at hv
    exact hv
  obtain ⟨η, rfl⟩ := hv'
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one finrank_groupLieAlgebra_circle hξ η
  refine ⟨c, ?_⟩
  rw [PrincipalBundle.rightFundamentalLinearMap_apply, ← hc]
  exact congrFun (rightFundamentalVectorField_smul c _) x

/-! ### Connection forms -/

variable (α : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1)

/-- A **connection form** on a smooth principal `Circle`-bundle `P`: a smooth real `1`-form `α` on
the total space that is invariant under the action of `Circle` and takes the value `1` on the
fundamental vector field of `1 ∈ ℝ` (`circleLieGenerator`). The connection form with values in
`i ℝ` of McDuff–Salamon is `i α`. -/
structure IsCircleConnectionForm : Prop where
  /-- A connection form is invariant under the action of `Circle`. -/
  mpullback_op_smul (z : Circle) :
    SmoothForm.mpullback (fun x : ManifoldTotalSpace Circle P ↦ op z • x)
      (contMDiff_const_smul (op z)) α = α
  /-- A connection form takes the value `1` on the fundamental vector field of `1`. -/
  apply_rightFundamentalVectorField (x : ManifoldTotalSpace Circle P) :
    α.val x ![rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator x] = 1

variable {α}

/-! ### As Lie-algebra-valued connection forms -/

/-- The map `r ↦ r ξ₀` from `ℝ` to the model space `𝓡 1` of `Circle`, with
`ξ₀ = circleLieGenerator`, sends `r` to the multiple `r • ξ₀` in the Lie algebra of `Circle`. -/
theorem toSpanSingleton_circleLieGenerator_apply (r : ℝ) :
    ContinuousLinearMap.toSpanSingleton ℝ (M₁ := EuclideanSpace ℝ (Fin 1)) circleLieGenerator r =
      r • circleLieGenerator :=
  ContinuousLinearMap.toSpanSingleton_apply _ _ _

/-- The map `r ↦ r ξ₀` from `ℝ` to the Lie algebra of `Circle`, with `ξ₀ = circleLieGenerator`,
is injective. -/
theorem toSpanSingleton_circleLieGenerator_injective :
    Function.Injective
      (ContinuousLinearMap.toSpanSingleton ℝ (M₁ := EuclideanSpace ℝ (Fin 1)) circleLieGenerator) :=
  fun a b h ↦ smul_left_injective ℝ circleLieGenerator_ne_zero
    ((toSpanSingleton_circleLieGenerator_apply a).symm.trans
      (h.trans (toSpanSingleton_circleLieGenerator_apply b)))

/-- The left Maurer–Cartan form of `Circle` is the angular form `dθ` times the generator
`ξ₀ = circleLieGenerator` of its Lie algebra: `θ_z v = (dθ)_z(v) ξ₀`. -/
theorem leftMaurerCartanForm_circle_apply (z : Circle) (v : TangentSpace (𝓡 1) z) :
    (leftMaurerCartanForm (𝓡 1) Circle).val z ![v] =
      ContinuousLinearMap.toSpanSingleton ℝ (M₁ := EuclideanSpace ℝ (Fin 1)) circleLieGenerator
        (circleAngularForm z ![v]) := by
  obtain ⟨ξ, rfl⟩ := exists_mulInvariantVectorField_eq (I := 𝓡 1) (G := Circle) v
  obtain ⟨c, rfl⟩ :=
    exists_smul_eq_of_finrank_eq_one finrank_groupLieAlgebra_circle circleLieGenerator_ne_zero ξ
  have hL := DFunLike.congr_fun (congrFun (mpullback_mul_left_circleAngularForm z) 1)
    ![c • circleLieGenerator]
  rw [mpullback_apply_one, ← GroupLieAlgebra.mulInvariantVectorField_apply, mul_one] at hL
  rw [leftMaurerCartanForm_apply_mulInvariantVectorField, hL,
    ContinuousAlternatingMap.vecCons_smul, circleAngularForm_one_circleLieGenerator, smul_eq_mul,
    mul_one, toSpanSingleton_circleLieGenerator_apply]

/-- The left Maurer–Cartan form of `Circle` is the angular form `dθ` with coefficients mapped
into the Lie algebra by `r ↦ r ξ₀`, with `ξ₀ = circleLieGenerator`. -/
theorem mapCoeff_toSpanSingleton_circleAngularForm :
    RoughForm.mapCoeff
        (ContinuousLinearMap.toSpanSingleton ℝ (M₁ := EuclideanSpace ℝ (Fin 1)) circleLieGenerator)
        circleAngularForm =
      (leftMaurerCartanForm (𝓡 1) Circle).val := by
  ext z v
  rw [RoughForm.mapCoeff_apply, leftMaurerCartanForm_circle_apply]

/-- **Circle connection forms are connection forms.** For a real one-form `α` on the total space
of a principal `Circle`-bundle, the `𝔤`-valued form `α ξ₀`, with `ξ₀ = circleLieGenerator`, is a
connection form exactly when `α` is a circle connection form. -/
theorem isConnectionForm_mapCoeff_iff :
    IsConnectionForm (SmoothForm.mapCoeff
        (ContinuousLinearMap.toSpanSingleton ℝ (M₁ := EuclideanSpace ℝ (Fin 1)) circleLieGenerator)
        α) ↔
      IsCircleConnectionForm α := by
  have hinj := SmoothForm.mapCoeff_injective (I := IB.prod (𝓡 1))
    (M := ManifoldTotalSpace Circle P) (k := 1) toSpanSingleton_circleLieGenerator_injective
  have hpull (z : Circle) :
      (SmoothForm.mpullback (fun x : ManifoldTotalSpace Circle P ↦ op z • x)
        (contMDiff_const_smul (op z)) (SmoothForm.mapCoeff
          (ContinuousLinearMap.toSpanSingleton ℝ (M₁ := EuclideanSpace ℝ (Fin 1))
            circleLieGenerator) α) =
        SmoothForm.mapCoeff (F := EuclideanSpace ℝ (Fin 1)) (G := EuclideanSpace ℝ (Fin 1))
          (adjointContinuousLinearMap (I := 𝓡 1) z⁻¹) (SmoothForm.mapCoeff
          (ContinuousLinearMap.toSpanSingleton ℝ (M₁ := EuclideanSpace ℝ (Fin 1))
            circleLieGenerator) α)) ↔
      SmoothForm.mpullback (fun x : ManifoldTotalSpace Circle P ↦ op z • x)
        (contMDiff_const_smul (op z)) α = α := by
    -- Tau Ceti states the triviality of `Ad` as the identity of `GroupLieAlgebra (𝓡 1) Circle`; the
    -- `show` reads it as the identity of the model space.
    rw [SmoothForm.mpullback_mapCoeff, show (adjointContinuousLinearMap (I := 𝓡 1) z⁻¹ :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) from
          adjointContinuousLinearMap_eq_id z⁻¹,
      SmoothForm.mapCoeff_id, LinearMap.id_apply, hinj.eq_iff]
  have hval (x : ManifoldTotalSpace Circle P) (ξ : GroupLieAlgebra (𝓡 1) Circle) :
      (SmoothForm.mapCoeff (ContinuousLinearMap.toSpanSingleton ℝ
          (M₁ := EuclideanSpace ℝ (Fin 1)) circleLieGenerator) α).val x
        ![rightFundamentalVectorField (IB.prod (𝓡 1)) ξ x] =
        α.val x ![rightFundamentalVectorField (IB.prod (𝓡 1)) ξ x] • circleLieGenerator := by
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    exact toSpanSingleton_circleLieGenerator_apply _
  refine ⟨fun hA ↦ ⟨fun z ↦ (hpull z).mp (hA.mpullback_op_smul z), fun x ↦ ?_⟩,
    fun hα ↦ IsConnectionForm.of_mpullback_op_smul (fun x ξ ↦ ?_)
      fun g ↦ (hpull g).mpr (hα.mpullback_op_smul g)⟩
  · refine smul_left_injective ℝ circleLieGenerator_ne_zero ?_
    simp only [one_smul]
    rw [← hval, hA.apply_rightFundamentalVectorField]
  · obtain ⟨c, rfl⟩ :=
      exists_smul_eq_of_finrank_eq_one finrank_groupLieAlgebra_circle circleLieGenerator_ne_zero ξ
    rw [hval, rightFundamentalVectorField_smul, Pi.smul_apply,
      ContinuousAlternatingMap.vecCons_smul, hα.apply_rightFundamentalVectorField, smul_eq_mul,
      mul_one]

/-! ### The curvature -/

section Curvature

variable [IB.Boundaryless]

/-- The exterior derivative of a connection form is basic for the projection. -/
theorem IsCircleConnectionForm.isBasic_mextDerivₗ (hα : IsCircleConnectionForm α) {n : ℕ∞ω} :
    RoughForm.IsBasic (V := ℝ) IB (ManifoldTotalSpace.projContMDiffMap n Circle P IB (𝓡 1))
      (mextDerivₗ (IB.prod (𝓡 1)) 1 α).val :=
  PrincipalBundle.isBasic_of_mpullback_op_smul (β := mextDerivₗ (IB.prod (𝓡 1)) 1 α)
    (fun z ↦ by rw [← SmoothForm.mextDerivₗ_mpullback, hα.mpullback_op_smul])
    (SmoothForm.isSemibasic_iff.mpr fun x v j hv ↦ by
      have h := SmoothForm.isSemibasic_iff.mp
        (isConnectionForm_mapCoeff_iff.mpr hα).isSemibasic_gaugeCurvature x v j hv
      rw [gaugeCurvature_mapCoeff_toSpanSingleton (GroupLieAlgebra.bracketL (𝓡 1) Circle)
          (ξ := circleLieGenerator) (GroupLieAlgebra.bracketL_self _), SmoothForm.coe_mapCoeff,
        RoughForm.mapCoeff_apply] at h
      -- `h` reads `α ξ₀` in the model space; turn it into `c • ξ₀` in the Lie algebra.
      exact (smul_eq_zero.mp ((toSpanSingleton_circleLieGenerator_apply _).symm.trans h))
        |>.resolve_right circleLieGenerator_ne_zero)

/-- The **curvature** of a connection form `α` on a principal `Circle`-bundle over `B`: the unique
smooth `2`-form on `B` whose pull-back along the projection is `d α`
(`IsCircleConnectionForm.curvature_eq_iff`). The curvature with values in `i ℝ` of McDuff–Salamon
is `i` times it. -/
def IsCircleConnectionForm.curvature (hα : IsCircleConnectionForm α) : SmoothForm IB B ℝ 2 :=
  SmoothForm.descendedForm (ManifoldTotalSpace.isSubmersion_projContMDiffMap ∞ Circle P IB (𝓡 1))
    (ManifoldTotalSpace.surjective_projContMDiffMap ∞ Circle P IB (𝓡 1))
    (mextDerivₗ (IB.prod (𝓡 1)) 1 α) hα.isBasic_mextDerivₗ

theorem IsCircleConnectionForm.curvature_def (hα : IsCircleConnectionForm α) :
    hα.curvature = SmoothForm.descendedForm
      (ManifoldTotalSpace.isSubmersion_projContMDiffMap ∞ Circle P IB (𝓡 1))
      (ManifoldTotalSpace.surjective_projContMDiffMap ∞ Circle P IB (𝓡 1))
      (mextDerivₗ (IB.prod (𝓡 1)) 1 α) hα.isBasic_mextDerivₗ :=
  (rfl)

/-- The pull-back of the curvature of a connection form `α` along the projection is `d α`. -/
theorem IsCircleConnectionForm.mpullback_curvature (hα : IsCircleConnectionForm α) :
    SmoothForm.mpullback (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1))
      (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1)).contMDiff hα.curvature =
      mextDerivₗ (IB.prod (𝓡 1)) 1 α :=
  SmoothForm.mpullback_descendedForm

/-- The curvature of a connection form `α` is the only `2`-form on the base whose pull-back along
the projection is `d α`. -/
theorem IsCircleConnectionForm.curvature_eq_iff (hα : IsCircleConnectionForm α)
    {β : SmoothForm IB B ℝ 2} :
    hα.curvature = β ↔
      SmoothForm.mpullback (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1))
      (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1)).contMDiff β =
      mextDerivₗ (IB.prod (𝓡 1)) 1 α :=
  eq_comm.trans SmoothForm.eq_descendedForm_iff

/-- The curvature of a connection form is closed. -/
theorem IsCircleConnectionForm.isClosed_curvature (hα : IsCircleConnectionForm α) :
    hα.curvature.IsClosed := by
  rw [curvature_def, SmoothForm.isClosed_descendedForm_iff]
  exact SmoothForm.isClosed_mextDerivₗ α

/-- A `2`-form on the base is closed if a nonzero multiple of it is the curvature of a connection
form. -/
theorem IsCircleConnectionForm.isClosed_of_curvature_eq_smul (hα : IsCircleConnectionForm α)
    {σ : SmoothForm IB B ℝ 2} {c : ℝ} (hc : c ≠ 0) (hασ : hα.curvature = c • σ) :
    σ.IsClosed := by
  have h := (hασ ▸ hα.isClosed_curvature).smul c⁻¹
  rwa [inv_smul_smul₀ hc] at h

end Curvature

/-! ### The affine space of connection forms -/

/-- Adding the pull-back of a `1`-form on the base to a connection form gives a connection
form. -/
theorem IsCircleConnectionForm.add_mpullback (hα : IsCircleConnectionForm α)
    (a : SmoothForm IB B ℝ 1) :
    IsCircleConnectionForm (α + SmoothForm.mpullback
      (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1))
      (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1)).contMDiff a) where
  mpullback_op_smul z := by
    rw [map_add, hα.mpullback_op_smul, PrincipalBundle.mpullback_op_smul_mpullback_proj]
  apply_rightFundamentalVectorField x := by
    rw [SmoothBundleForm.add_apply, ContinuousAlternatingMap.add_apply,
      hα.apply_rightFundamentalVectorField, SmoothForm.mpullback_apply_one,
      -- Tau Ceti states the vanishing of `dπ` on fundamental fields with the projection written
      -- out.
      ManifoldTotalSpace.coe_projContMDiffMap,
      PrincipalBundle.mfderiv_proj_rightFundamentalVectorField,
      (a.val _).map_coord_zero (0 : Fin 1) rfl, add_zero]

variable [IB.Boundaryless]

/-- Two connection forms differ by the pull-back of a unique `1`-form on the base. The base is
assumed boundaryless, as for the curvature, because Tau Ceti's descent of basic forms along
submersions (`SmoothForm.descendedForm`) assumes it. -/
theorem IsCircleConnectionForm.existsUnique_eq_add_mpullback (hα : IsCircleConnectionForm α)
    {β : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
    (hβ : IsCircleConnectionForm β) :
    ∃! a : SmoothForm IB B ℝ 1, β = α + SmoothForm.mpullback
      (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1))
      (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1)).contMDiff a := by
  have hsurj := ManifoldTotalSpace.surjective_projContMDiffMap ∞ Circle P IB (𝓡 1)
  have hsub := ManifoldTotalSpace.isSubmersion_projContMDiffMap ∞ Circle P IB (𝓡 1)
  -- The difference `β - α` is invariant and vanishes on vertical vectors, so it is basic.
  have hbasic := PrincipalBundle.isBasic_of_mpullback_op_smul (n := ∞) (β := β - α)
    (fun z ↦ by rw [map_sub, hα.mpullback_op_smul, hβ.mpullback_op_smul])
    (RoughForm.isSemibasic_iff_of_degree_one.mpr fun x v hv ↦ by
      obtain ⟨c, rfl⟩ := exists_eq_smul_rightFundamentalVectorField_of_mfderiv_proj_eq_zero
        circleLieGenerator_ne_zero hv
      rw [ContinuousAlternatingMap.vecCons_smul, SmoothBundleForm.sub_apply,
        ContinuousAlternatingMap.sub_apply, hα.apply_rightFundamentalVectorField,
        hβ.apply_rightFundamentalVectorField, sub_self, smul_zero])
  refine ⟨SmoothForm.descendedForm hsub hsurj (β - α) hbasic, ?_,
    fun a' ha' ↦ SmoothForm.eq_descendedForm_iff.mpr ?_⟩
  · beta_reduce
    rw [SmoothForm.mpullback_descendedForm, add_sub_cancel]
  · rw [ha', add_sub_cancel_left]

/-- Adding the pull-back of a `1`-form `a` on the base to a connection form adds `d a` to its
curvature. -/
@[simp]
theorem IsCircleConnectionForm.curvature_add_mpullback (hα : IsCircleConnectionForm α)
    (a : SmoothForm IB B ℝ 1) :
    (hα.add_mpullback a).curvature = hα.curvature + mextDerivₗ IB 1 a := by
  rw [curvature_eq_iff, map_add, mpullback_curvature, map_add,
    SmoothForm.mextDerivₗ_mpullback]

variable (P) in
/-- A `2`-form `σ` on `B` is the curvature of a connection form on the principal `Circle`-bundle
`P`: some connection form `β` on `P` has `hβ.curvature = σ`. -/
def IsCircleConnectionCurvature (σ : SmoothForm IB B ℝ 2) : Prop :=
  ∃ (β : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1)
    (hβ : IsCircleConnectionForm β), hβ.curvature = σ

variable (P) in
theorem isCircleConnectionCurvature_def (σ : SmoothForm IB B ℝ 2) :
    IsCircleConnectionCurvature P σ ↔
      ∃ (β : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1)
        (hβ : IsCircleConnectionForm β), hβ.curvature = σ :=
  Iff.rfl

/-- The curvature of a connection form `α` on `P` satisfies `IsCircleConnectionCurvature P`. -/
theorem IsCircleConnectionForm.isCircleConnectionCurvature (hα : IsCircleConnectionForm α) :
    IsCircleConnectionCurvature P hα.curvature :=
  (isCircleConnectionCurvature_def P _).2 ⟨α, hα, rfl⟩

omit [IB.Boundaryless]

/-! ### Local connection forms -/

section Local

variable {e : Trivialization Circle (π Circle P)} [e.IsEquivariant]

variable (hθ : ∀ x : ManifoldTotalSpace Circle P,
  ((ManifoldTotalSpace.homeomorph Circle P).symm x).proj ∈ e.baseSet →
    MDifferentiableAt (IB.prod (𝓡 1)) (𝓡 1) e.manifoldSnd x)
include hθ

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)] in
/-- Let `e` be an equivariant trivialization whose fibre coordinate `θ` is differentiable over its
base set. Over the base set, `θ^* dθ`, the pull-back of the angular form of the circle along `θ`,
is invariant under the action of `Circle`. -/
theorem mpullback_op_smul_mpullback_trivialization_snd {x : ManifoldTotalSpace Circle P}
    (hx : ((ManifoldTotalSpace.homeomorph Circle P).symm x).proj ∈ e.baseSet) (z : Circle) :
    TauCeti.mpullback (IB.prod (𝓡 1)) (IB.prod (𝓡 1))
      (fun y : ManifoldTotalSpace Circle P ↦ op z • y)
      (TauCeti.mpullback (IB.prod (𝓡 1)) (𝓡 1) e.manifoldSnd circleAngularForm) x =
      TauCeti.mpullback (IB.prod (𝓡 1)) (𝓡 1) e.manifoldSnd circleAngularForm x := by
  rw [e.mpullback_op_smul_mpullback_snd hθ hx, mpullback_mul_right_circleAngularForm]

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)] in
/-- Let `e` be an equivariant trivialization whose fibre coordinate `θ` is differentiable over its
base set. Over the base set, `θ^* dθ`, the pull-back of the angular form of the circle along `θ`,
takes the value `1` on the fundamental vector field of `1`. -/
theorem mpullback_trivialization_snd_apply_rightFundamentalVectorField
    {x : ManifoldTotalSpace Circle P}
    (hx : ((ManifoldTotalSpace.homeomorph Circle P).symm x).proj ∈ e.baseSet) :
    TauCeti.mpullback (IB.prod (𝓡 1)) (𝓡 1) e.manifoldSnd circleAngularForm x
      ![rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator x] = 1 := by
  set θ := e.manifoldSnd
  have hL := DFunLike.congr_fun (congrFun (mpullback_mul_left_circleAngularForm (θ x)) 1)
    ![circleLieGenerator]
  rw [mpullback_apply_one, mul_one] at hL
  have hv : mfderiv (IB.prod (𝓡 1)) (𝓡 1) θ x
      (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator x) =
      mfderiv (𝓡 1) (𝓡 1) (fun g ↦ θ x * g) 1 circleLieGenerator :=
    (e.mfderiv_snd_rightFundamentalVectorField hx (hθ _ hx) _).trans
      (GroupLieAlgebra.mulInvariantVectorField_apply _ _)
  rw [mpullback_apply_one, hv]
  exact hL.trans circleAngularForm_one_circleLieGenerator


end Local

/-! ### The local form of a connection form -/

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]

/-- **The transformation law of a connection form.** Let `α` be a connection form, and `s` and `g`
maps from a manifold `M` into the total space and into `Circle`, differentiable at `x`. At `x`,
the pull-back of `α` along `y ↦ s y • g y` is `s^* α + g^* dθ`, where `dθ` is the angular form of
the circle. -/
theorem IsCircleConnectionForm.mpullback_op_smul_apply (hα : IsCircleConnectionForm α)
    {s : M → ManifoldTotalSpace Circle P} {g : M → Circle} {x : M}
    (hs : MDifferentiableAt IM (IB.prod (𝓡 1)) s x) (hg : MDifferentiableAt IM (𝓡 1) g x) :
    TauCeti.mpullback IM (IB.prod (𝓡 1)) (fun y ↦ op (g y) • s y) α.val x =
      TauCeti.mpullback IM (IB.prod (𝓡 1)) s α.val x +
        TauCeti.mpullback IM (𝓡 1) g circleAngularForm x := by
  ext v
  apply toSpanSingleton_circleLieGenerator_injective
  have h := (isConnectionForm_mapCoeff_iff.mpr hα).mpullback_op_smul_apply_of_isMulCommutative
    hs hg v
  rw [SmoothForm.coe_mapCoeff, ← mapCoeff_toSpanSingleton_circleAngularForm, mpullback_mapCoeff,
    mpullback_mapCoeff, mpullback_mapCoeff, RoughForm.mapCoeff_apply, RoughForm.mapCoeff_apply,
    RoughForm.mapCoeff_apply] at h
  rw [ContinuousAlternatingMap.add_apply, map_add, h]

/-- **The local form of a connection form.** Let `σ` be a section of `P` that is smooth on an open
set `U` of the base, and let `θ` be the fibre coordinate of the trivialization that `σ` determines
(`TauCeti.PrincipalBundle.trivializationOfSection`). Over `U`, a connection form `α` is
`θ^* dθ + π^* (σ^* α)`, where `dθ` is the angular form of the circle and `σ` is read as a map into
the charted total space. -/
theorem IsCircleConnectionForm.apply_eq_mpullback_add_mpullback (hα : IsCircleConnectionForm α)
    {σ : ∀ b, P b} {U : Set B} (hU : IsOpen U)
    (hσ : ContinuousOn (fun b ↦ TotalSpace.mk' Circle b (σ b)) U)
    (hσ' : ContMDiffOn IB (IB.prod (𝓡 1)) ∞
      (fun b ↦ ManifoldTotalSpace.homeomorph Circle P ⟨b, σ b⟩) U)
    {x : ManifoldTotalSpace Circle P}
    (hx : ((ManifoldTotalSpace.homeomorph Circle P).symm x).proj ∈ U) :
    α.val x = TauCeti.mpullback (IB.prod (𝓡 1)) (𝓡 1)
        (PrincipalBundle.trivializationOfSection σ hU hσ).manifoldSnd circleAngularForm x +
      TauCeti.mpullback (IB.prod (𝓡 1)) IB (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1))
        (TauCeti.mpullback IB (IB.prod (𝓡 1))
          (fun b ↦ ManifoldTotalSpace.homeomorph Circle P ⟨b, σ b⟩) α.val) x := by
  set θ := (PrincipalBundle.trivializationOfSection σ hU hσ).manifoldSnd with hθdef
  set s := fun b ↦ ManifoldTotalSpace.homeomorph Circle P ⟨b, σ b⟩ with hs
  set p := ⇑(ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1)) with hp
  have hθd : MDifferentiableAt (IB.prod (𝓡 1)) (𝓡 1) θ x :=
    (PrincipalBundle.contMDiffAt_snd_trivializationOfSection hσ' hx).mdifferentiableAt (by simp)
  have hpd : MDifferentiableAt (IB.prod (𝓡 1)) IB p x :=
    (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1)).contMDiff.mdifferentiableAt
      (by simp)
  have hsd : MDifferentiableAt IB (IB.prod (𝓡 1)) s (p x) :=
    (hσ'.contMDiffAt (hU.mem_nhds (by rwa [hp, ManifoldTotalSpace.coe_projContMDiffMap])))
      |>.mdifferentiableAt (by simp)
  -- Every point `y` is `σ (π y) • θ y`.
  have hid : (fun y ↦ op (θ y) • (s ∘ p) y) = id := funext fun y ↦ by
    obtain ⟨q, rfl⟩ := (ManifoldTotalSpace.homeomorph Circle P).surjective y
    simp only [hθdef, hs, hp, Function.comp_apply, id_eq, Trivialization.manifoldSnd_homeomorph,
      PrincipalBundle.trivializationOfSection_apply, ManifoldTotalSpace.coe_projContMDiffMap,
      ManifoldTotalSpace.smul_homeomorph]
    rw [Homeomorph.symm_apply_apply, PrincipalBundle.smul_division]
  have h := hα.mpullback_op_smul_apply (hsd.comp x hpd) hθd
  rw [hid, mpullback_id, mpullback_comp_at hpd hsd] at h
  rw [h, add_comm]

/-- **Change of local section.** Let `σ` be a section of `P` that is smooth on an open set `U` of
the base, and `τ` a section differentiable at `x ∈ U`, both read as maps into the charted total
space. At `x`, the pull-back of a connection form `α` along `τ` is its pull-back along `σ` plus the
pull-back of the angular form `dθ` of the circle along the transition `g = σ⁻¹ τ`, the map with
`τ = σ • g` (`TauCeti.PrincipalBundle.division`): `τ^* α = σ^* α + g^* dθ`. -/
theorem IsCircleConnectionForm.mpullback_apply_eq_mpullback_division_add
    (hα : IsCircleConnectionForm α) {σ τ : ∀ b, P b} {U : Set B} (hU : IsOpen U)
    (hσ : ContMDiffOn IB (IB.prod (𝓡 1)) ∞
      (fun b ↦ ManifoldTotalSpace.homeomorph Circle P ⟨b, σ b⟩) U)
    {x : B} (hx : x ∈ U)
    (hτ : MDifferentiableAt IB (IB.prod (𝓡 1))
      (fun b ↦ ManifoldTotalSpace.homeomorph Circle P ⟨b, τ b⟩) x) :
    TauCeti.mpullback IB (IB.prod (𝓡 1))
        (fun b ↦ ManifoldTotalSpace.homeomorph Circle P ⟨b, τ b⟩) α.val x =
      TauCeti.mpullback IB (𝓡 1) (fun b ↦ PrincipalBundle.division Circle (σ b) (τ b))
          circleAngularForm x +
        TauCeti.mpullback IB (IB.prod (𝓡 1))
          (fun b ↦ ManifoldTotalSpace.homeomorph Circle P ⟨b, σ b⟩) α.val x := by
  have hσc : ContinuousOn (fun b ↦ TotalSpace.mk' Circle b (σ b)) U :=
    ManifoldTotalSpace.continuousOn_of_contMDiffOn_homeomorph hσ
  set t := fun b ↦ ManifoldTotalSpace.homeomorph Circle P ⟨b, τ b⟩
  set θ := (PrincipalBundle.trivializationOfSection σ hU hσc).manifoldSnd with hθdef
  -- Along `τ`, the fibre coordinate of the trivialization of `σ` is the transition `σ⁻¹ τ`.
  have hθt : θ ∘ t = fun b ↦ PrincipalBundle.division Circle (σ b) (τ b) :=
    funext fun b ↦ by
      simp only [hθdef, t, Function.comp_apply, Trivialization.manifoldSnd_homeomorph,
        PrincipalBundle.trivializationOfSection_apply]
  have hxt : ((ManifoldTotalSpace.homeomorph Circle P).symm (t x)).proj ∈ U := by
    simpa [t] using hx
  have hg : MDifferentiableAt IB (𝓡 1) (fun b ↦ PrincipalBundle.division Circle (σ b) (τ b)) x :=
    hθt ▸ ((PrincipalBundle.contMDiffAt_snd_trivializationOfSection hσ hxt).mdifferentiableAt
      (by simp)).comp x hτ
  -- `τ` is `σ` acted on by the transition `σ⁻¹ τ`.
  have hts : t = fun b ↦ op (PrincipalBundle.division Circle (σ b) (τ b)) •
      ManifoldTotalSpace.homeomorph Circle P ⟨b, σ b⟩ :=
    funext fun b ↦ by
      simp only [t, ManifoldTotalSpace.smul_homeomorph, PrincipalBundle.smul_division]
  rw [hts, hα.mpullback_op_smul_apply
    ((hσ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) hg, add_comm]

/-- **Change of local section by a real phase.** Let `σ` be a section of `P` that is smooth on an
open set `U` of the base, read as a map into the charted total space, and `f : B → ℝ` a function
that is `C¹` at `x ∈ U`. At `x`, the pull-back of a connection form `α` along the section
`τ = σ • exp (f i)` is its pull-back along `σ` plus `df`: `τ^* α = df + σ^* α`.

The section `τ` is smooth wherever `σ` and `f` are (`ContMDiffOn.totalSpaceMk_smul`), and the
transition from `σ` to `τ` is `exp (f i)` (`TauCeti.PrincipalBundle.division_eq_iff`). -/
theorem IsCircleConnectionForm.mpullback_apply_op_circleExp_smul_eq_mextDeriv_add
    (hα : IsCircleConnectionForm α) {σ : ∀ b, P b} {U : Set B} (hU : IsOpen U)
    (hσ : ContMDiffOn IB (IB.prod (𝓡 1)) ∞
      (fun b ↦ ManifoldTotalSpace.homeomorph Circle P ⟨b, σ b⟩) U)
    {f : B → ℝ} {x : B} (hx : x ∈ U) (hf : ContMDiffAt IB 𝓘(ℝ) 1 f x) :
    TauCeti.mpullback IB (IB.prod (𝓡 1))
        (fun b ↦ ManifoldTotalSpace.homeomorph Circle P ⟨b, op (Circle.exp (f b)) • σ b⟩) α.val
          x =
      mextDeriv (RoughForm.ofFunction IB f) x +
        TauCeti.mpullback IB (IB.prod (𝓡 1))
          (fun b ↦ ManifoldTotalSpace.homeomorph Circle P ⟨b, σ b⟩) α.val x := by
  have hτ : ContMDiffAt IB (IB.prod (𝓡 1)) 1
      (fun b ↦ ManifoldTotalSpace.homeomorph Circle P ⟨b, op (Circle.exp (f b)) • σ b⟩) x :=
    ((hσ.contMDiffAt (hU.mem_nhds hx)).of_le (by simp)).totalSpaceMk_smul
      (contMDiff_circleExp.contMDiffAt.comp x hf)
  have hdiv : (fun b ↦ PrincipalBundle.division Circle (σ b) (op (Circle.exp (f b)) • σ b)) =
      fun b ↦ Circle.exp (f b) :=
    funext fun _ ↦ PrincipalBundle.division_eq_iff.mpr rfl
  rw [hα.mpullback_apply_eq_mpullback_division_add hU hσ hx (hτ.mdifferentiableAt one_ne_zero),
    hdiv, mpullback_circleExp_comp_circleAngularForm_apply (hf.mdifferentiableAt one_ne_zero)]

/-- **The curvature in a local section.** At a point `x` near which a section `σ` of `P` is
smooth, read as a map into the charted total space, the curvature of a connection form `α` is the
exterior derivative of `σ^* α`. -/
theorem IsCircleConnectionForm.curvature_apply_eq_mextDeriv_mpullback [IB.Boundaryless]
    (hα : IsCircleConnectionForm α) {σ : ∀ b, P b} {x : B}
    (hσ : ContMDiffAt IB (IB.prod (𝓡 1)) ∞
      (fun b ↦ ManifoldTotalSpace.homeomorph Circle P ⟨b, σ b⟩) x) :
    hα.curvature.val x = mextDeriv (TauCeti.mpullback IB (IB.prod (𝓡 1))
      (fun b ↦ ManifoldTotalSpace.homeomorph Circle P ⟨b, σ b⟩) α.val) x := by
  rw [← mpullback_mextDeriv_at (hσ.of_le (by simp))
    ((α.isSmoothForm.contMDiff _).of_le (by simp))]
  have h := (SmoothForm.mpullback_eq_iff _).1 hα.mpullback_curvature
  rw [mextDerivₗ_apply] at h
  rw [← h, ManifoldTotalSpace.mpullback_mpullback_proj_apply _ (hσ.mdifferentiableAt (by simp))]

end SymplecticGeometry
