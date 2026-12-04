/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Symplectic.Liouville.Graph.Basic

/-!
# Liouville forms under a time change along the Liouville flow

Let `α` be a primitive of a two-form `σ` whose Liouville field is the `C¹` vector field `Z`,
`ι_Z σ = α`, with maximal flow `φ`, and let `τ : M → ℝ` be a function. The time change
`Ψ z = φ (τ z) z` moves each point along its own orbit for the time `τ z`. It pulls the primitive
back to `(Ψ^* α)ₓ = e^{τ x} αₓ` at every point `x` where `τ` is differentiable and `φ_{τ x} x` is
defined (`TauCeti.mpullback_flowOf_timeChange_apply_eq_exp_smul_of_interior_eq`), and everywhere
for a complete field and a differentiable `τ`
(`TauCeti.mpullback_globalFlow_timeChange_apply_eq_exp_smul_of_interior_eq`). The statements are
pointwise, so that they apply to a `τ` which is differentiable only on an open set.

The time change is the Liouville graph of `e^τ` over the identity, `z ↦ φ_{log e^{τ z}} z`, so the
first theorem is a case of Tau Ceti's `TauCeti.mpullback_liouvilleGraph_apply`, which gives
`j_f^* α = f ι^* α` for the graph `j_f` of a positive function `f` over a map `ι`.

## Main results

* `TauCeti.mpullback_flowOf_timeChange_apply_eq_exp_smul_of_interior_eq`,
  `TauCeti.mpullback_globalFlow_timeChange_apply_eq_exp_smul_of_interior_eq`: a time change along
  the Liouville flow scales the primitive by `e^τ`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §3.5.
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §11.1.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {Z : (x : M) → TangentSpace I x}
  [IsManifold I 2 M] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  (hZ : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, Z y⟩ : TangentBundle I M)))
  {α : RoughForm I M ℝ 1} {σ : RoughForm I M ℝ 2}
  (hα : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
    (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)))
  (hdα : mextDeriv α = σ) (hZα : σ.interior Z = α)
include hZ hα hdα hZα

/-- **A time change along the Liouville flow scales the primitive.** Let `α` be a differentiable
primitive of the two-form `σ` whose Liouville field is the `C¹` vector field `Z`, `ι_Z σ = α`, with
maximal flow `φ`. If `τ` is differentiable at `x` and `φ_{τ x} x` is defined, the time change
`z ↦ φ (τ z) z` pulls `α` back to `e^{τ x} αₓ` at `x`. -/
theorem mpullback_flowOf_timeChange_apply_eq_exp_smul_of_interior_eq {τ : M → ℝ} {x : M}
    (hτ : MDifferentiableAt I 𝓘(ℝ) τ x) (hx : (τ x, x) ∈ flowDomain Z) :
    mpullback I I (fun z ↦ flowOf Z (τ z) z) α x = Real.exp (τ x) • α x := by
  -- The time change is the Liouville graph of `e^τ` over the identity.
  have h := mpullback_liouvilleGraph_apply (J := I) (ι := id) (f := fun z ↦ Real.exp (τ z))
    hZ hα hdα hZα (by simpa using hx) mdifferentiableAt_id
    ((Real.differentiable_exp _).comp_mdifferentiableAt hτ) (Real.exp_pos _)
  rwa [show liouvilleGraph Z id (fun z ↦ Real.exp (τ z)) = fun z ↦ flowOf Z (τ z) z from
    funext fun z ↦ by simp, mpullback_id] at h

/-- **A time change along a complete Liouville flow scales the primitive.** Let `α` be a
differentiable primitive of the two-form `σ` whose Liouville field is the complete `C¹` vector
field `Z`, `ι_Z σ = α`, with flow `ψ`. If `τ` is differentiable at `x`, the time change
`z ↦ ψ (τ z) z` pulls `α` back to `e^{τ x} αₓ` at `x`. -/
theorem mpullback_globalFlow_timeChange_apply_eq_exp_smul_of_interior_eq
    (hc : IsCompleteVectorField Z) {τ : M → ℝ} {x : M} (hτ : MDifferentiableAt I 𝓘(ℝ) τ x) :
    mpullback I I (fun z ↦ globalFlow Z hZ hc (τ z) z) α x = Real.exp (τ x) • α x := by
  rw [← flowOf_eq_globalFlow]
  exact mpullback_flowOf_timeChange_apply_eq_exp_smul_of_interior_eq hZ hα hdα hZα hτ
    (hc.mem_flowDomain _ _)

end TauCeti

end
