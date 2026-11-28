/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.Geometry.Lie.FundamentalVectorField.Isotropy
public import TauCeti.Geometry.Manifold.GroupAction.TangentRepresentation
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic

/-!
# The tangent representation of a stabilizer preserving an almost complex structure

Let a group `G` act on a manifold `M` with an almost complex structure `J`, and let `x : M`.
Tau Ceti's `TauCeti.tangentRepresentation` lets an element `k` of the stabilizer of `x` act on
`T_x M` by the derivative `dk_x` of `k • ·` at `x`. If `dk_x` intertwines `J x` with `J (k • x)`,
that is, if `k` preserves `J` at `x`, then, since `k • x = x`, the operator `dk_x` commutes with
`J x` (`TauCeti.tangentRepresentation_apply_almostComplex`).

For a Lie group `G` acting smoothly and an element `ξ` of the isotropy algebra of `x`, the
linearized isotropy action `A_ξ` (`TauCeti.isotropyLinearization`) is the derivative at `t = 0`
of the differentials `d(exp (t ξ))_x`
(`TauCeti.hasDerivAt_mfderiv_mulInvariantExp_smul_smul_apply`). When the stabilizer preserves `J`
at `x`, each of these differentials commutes with `J x`, and so does their derivative `A_ξ`
(`TauCeti.isotropyLinearization_apply_almostComplex`); hence so does `exp (J x ∘ A_ξ)`
(`TauCeti.commute_exp_toEndomorphism_comp_isotropyLinearization`).

## Main results

* `TauCeti.tangentRepresentation_apply_almostComplex`: the tangent representation of an element
  of the stabilizer that preserves `J` at `x` commutes with `J x`.
* `TauCeti.isotropyLinearization_apply_almostComplex`: if the stabilizer of `x` preserves `J` at
  `x`, the linearized isotropy action of each element of the isotropy algebra commutes with
  `J x`.
* `TauCeti.commute_exp_toEndomorphism_comp_isotropyLinearization`: in that case
  `exp (J x ∘ A_ξ)` commutes with `J x`.
-/

public section

open Filter MulAction
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : Type*} [Group G] [MulAction G M] {x : M}

/-- **The stabilizer's differential commutes with `J x`.** If an element `k` of the stabilizer of
`x` preserves the almost complex structure `J` at `x`, in the sense that `dk_x ∘ J x` is
`J (k • x) ∘ dk_x`, then its tangent representation `dk_x` on `T_x M` commutes with `J x`. -/
theorem tangentRepresentation_apply_almostComplex {J : SmoothAlmostComplexStructure I M}
    (hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I I (fun y : M ↦ g • y) x)
    {k : stabilizer G x}
    (hJ : ∀ v : TangentSpace I x, mfderiv I I (fun y : M ↦ (k : G) • y) x (J x v) =
      J ((k : G) • x) (mfderiv I I (fun y : M ↦ (k : G) • y) x v))
    (v : TangentSpace I x) :
    tangentRepresentation hd k (J x v) = J x (tangentRepresentation hd k v) := by
  have h := hJ v
  rw [show (k : G) • x = x from k.property] at h
  rw [tangentRepresentation_apply]
  exact h

section Isotropy

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG (minSmoothness ℝ 3) G]
  [T2Space G] [BoundarylessManifold IG G] [CompleteSpace E] [I.Boundaryless] [T2Space M]
  [ContMDiffSMul IG I ∞ G M]

/-- **The linearized isotropy action commutes with `J x`.** If every element `g` of the
stabilizer of `x` preserves the almost complex structure `J` at `x`, in the sense that
`dg_x ∘ J x` is `J (g • x) ∘ dg_x`, then for `ξ` in the isotropy algebra of `x` the linearized
isotropy action `A_ξ` on `T_x M` commutes with `J x`. -/
theorem isotropyLinearization_apply_almostComplex {J : SmoothAlmostComplexStructure I M}
    (hJ : ∀ g ∈ stabilizer G x, ∀ v : TangentSpace I x,
      mfderiv I I (fun y : M ↦ g • y) x (J x v) = J (g • x) (mfderiv I I (fun y : M ↦ g • y) x v))
    (ξ : (InfinitesimalAction.fundamental IG G I M).isotropy x) (v : TangentSpace I x) :
    isotropyLinearization I x ξ (J x v) = J x (isotropyLinearization I x ξ v) := by
  -- Both sides are derivatives at `0` of `t ↦ d(exp (t ξ))_x (J x v) = J x (d(exp (t ξ))_x v)`.
  have h₁ := hasDerivAt_mfderiv_mulInvariantExp_smul_smul_apply ξ (J x v)
  -- `J x` read as an operator on the model space `E`, where the derivatives live.
  let Jx : E →L[ℝ] E := J.toEndomorphism x
  have h₂ := Jx.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_mfderiv_mulInvariantExp_smul_smul_apply ξ v)
  refine h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_))
  have hg := mulInvariantExp_smul_mem_stabilizer (I' := I) ξ t
  have h := hJ _ hg v
  rw [show mulInvariantExp (t • (ξ : GroupLieAlgebra IG G)) • x = x from hg] at h
  exact h

/-- **`exp (J x ∘ A_ξ)` commutes with `J x`.** If every element of the stabilizer of `x`
preserves the almost complex structure `J` at `x`, then for `ξ` in the isotropy algebra of `x`
the exponential of `J x ∘ A_ξ`, where `A_ξ` is the linearized isotropy action, commutes with
`J x`, as operators on `T_x M`. -/
theorem commute_exp_toEndomorphism_comp_isotropyLinearization
    {J : SmoothAlmostComplexStructure I M}
    (hJ : ∀ g ∈ stabilizer G x, ∀ v : TangentSpace I x,
      mfderiv I I (fun y : M ↦ g • y) x (J x v) = J (g • x) (mfderiv I I (fun y : M ↦ g • y) x v))
    (ξ : (InfinitesimalAction.fundamental IG G I M).isotropy x) :
    Commute (NormedSpace.exp (J.toEndomorphism x ∘L isotropyLinearization I x ξ : E →L[ℝ] E))
      (J.toEndomorphism x : E →L[ℝ] E) := by
  refine Commute.exp_left ?_
  -- The product is taken in `E →L[ℝ] E` while `J.toEndomorphism x` acts on `T_x M`, so
  -- `mul_apply_eq_comp` does not fire; the two sides agree by the definition of the product.
  exact ContinuousLinearMap.ext fun v ↦
    congrArg (J x) (isotropyLinearization_apply_almostComplex hJ ξ v)

end Isotropy

end TauCeti

end
