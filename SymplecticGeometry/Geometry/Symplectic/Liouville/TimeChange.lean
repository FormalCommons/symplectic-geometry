/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Scaling
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Interior

/-!
# Liouville forms under a time change along the Liouville flow

Let `φ` be the maximal flow of a `C¹` vector field `Z` and `τ : M → ℝ` a function. The time
change `Ψ z = φ (τ z) z` moves each point along its own orbit for the time `τ z`. Its differential
at `x` is `w ↦ dτ(w) Z(Ψ x) + dφ_{τ x}(w)` (Tau Ceti's `TauCeti.mfderiv_flowOf_comp_prodMk_apply`),
so a one-form `α` that vanishes on `Z` at `Ψ x` has the same pullback at `x` by `Ψ` as by the
fixed-time map `φ_{τ x}` (`TauCeti.mpullback_flowOf_timeChange_apply`).

A primitive `α` of `σ` whose Liouville field is `Z`, `ι_Z σ = α`, vanishes on `Z`, and the flow
rescales it, `(φₜ^* α)ₓ = e^t αₓ` (Tau Ceti's
`TauCeti.mpullback_flowOf_apply_eq_exp_smul_of_interior_eq`). So the time change pulls it back to
`(Ψ^* α)ₓ = e^{τ x} αₓ` at every point `x` where `τ` is differentiable and `φ_{τ x} x` is defined
(`TauCeti.mpullback_flowOf_timeChange_apply_eq_exp_smul_of_interior_eq`), and everywhere for a
complete field and a differentiable `τ`
(`TauCeti.mpullback_globalFlow_timeChange_apply_eq_exp_smul_of_interior_eq`). The statements are
pointwise, so that they apply to a `τ` which is differentiable only on an open set.

## Main results

* `TauCeti.mpullback_flowOf_timeChange_apply`: the pullback of a one-form vanishing on `Z` by a
  time change is that by the fixed-time map.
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

section General

variable [CompleteSpace E] [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M]

/-- **The pullback by a time change.** Let `φ` be the maximal flow of a `C¹` vector field `Z`,
`τ` differentiable at `x` with `φ_{τ x} x` defined, and `α` a one-form vanishing on `Z` at the
point `φ_{τ x} x`. Then the time change `z ↦ φ (τ z) z` and the time-`τ x` map `φ_{τ x}` pull `α`
back to the same covector at `x`. -/
theorem mpullback_flowOf_timeChange_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hZ : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, Z y⟩ : TangentBundle I M)))
    {α : RoughForm I M F 1} {τ : M → ℝ} {x : M} (hτ : MDifferentiableAt I 𝓘(ℝ) τ x)
    (hx : (τ x, x) ∈ flowDomain Z) (hαZ : α (flowOf Z (τ x) x) ![Z (flowOf Z (τ x) x)] = 0) :
    mpullback I I (fun z ↦ flowOf Z (τ z) z) α x = mpullback I I (flowOf Z (τ x)) α x := by
  ext v
  obtain ⟨w, rfl⟩ : ∃ w, v = ![w] := ⟨v 0, funext fun i ↦ by fin_cases i; simp⟩
  have hd := mfderiv_flowOf_comp_prodMk_apply (f := id) hZ hτ mdifferentiableAt_id hx w
  rw [mfderiv_id, ContinuousLinearMap.id_apply] at hd
  simp only [mpullback_apply, Matrix.cons_val_fin_one]
  -- The `dτ(w) Z` part of the differential contributes nothing, as `α` vanishes on `Z`.
  rw [show (fun _ : Fin 1 ↦ mfderiv I I (fun z ↦ flowOf Z (τ z) z) x w) =
      ![mvfderiv I τ x w • Z (flowOf Z (τ x) x) + mfderiv I I (flowOf Z (τ x)) x w] from
      funext fun i ↦ by fin_cases i; simpa using hd,
    ← (α _).coe_toAlternatingMap, AlternatingMap.map_vecCons_add, AlternatingMap.map_vecCons_smul]
  simp only [ContinuousAlternatingMap.coe_toAlternatingMap, hαZ, smul_zero, zero_add]
  congr 1
  exact funext fun i ↦ by fin_cases i; simp

end General

variable [IsManifold I 2 M] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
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
  rw [mpullback_flowOf_timeChange_apply hZ hτ hx
      (RoughForm.apply_eq_zero_of_interior_eq hZα _),
    mpullback_flowOf_apply_eq_exp_smul_of_interior_eq hZ hα hdα hZα hx]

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
