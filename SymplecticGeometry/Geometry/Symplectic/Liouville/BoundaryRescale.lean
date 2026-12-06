/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import SymplecticGeometry.Geometry.Symplectic.Liouville.OfPrimitive
import SymplecticGeometry.Geometry.Manifold.Flow.CollarExtension
import SymplecticGeometry.Geometry.Symplectic.Liouville.Rescale
import SymplecticGeometry.Geometry.Symplectic.Manifold.Family
import SymplecticGeometry.Topology.Compactness.Compact
import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Manifold.MFDeriv.Exp

/-!
# Rescaling a path of Liouville forms so that they agree along a boundary

Let `Λ r`, for `r ∈ [0, 1]`, be a smooth family of one-forms on a boundaryless manifold `M`
whose exterior derivatives are nondegenerate on a compact sublevel `K = {ρ ≤ 0}`, with Liouville
fields pointing out of `K` along the level `{ρ = 0}`, and suppose that along that level
`Λ r = μ r • Λ 0` for a smooth positive family `μ` with `μ 0 = μ 1 = 1`. This file finds smooth
positive functions `w r`, jointly smooth in `(r, x)`, with `w 0 = w 1 = 1` and `w r * μ r = 1`
on the level, such that `d(w r • Λ r)` is still nondegenerate on `K`
(`SymplecticGeometry.exists_funSMulₗ_eq_along_of_isSmoothFamily`). The rescaled forms then all
agree with `Λ 0` at the points of the level.

This is the rescaling in the proof of Corollary 18 of [Giroux2017]. The functions are
`w r = exp (g r)`, where `g` extends `-log μ` off the level with derivative of absolute value
less than `1` along the Liouville fields on `K`
(`SymplecticGeometry.exists_contMDiffMap_family_eq_abs_mvfderiv_lt`). Then
`w r + d(w r)(Z r) = w r (1 + dg_r(Z r)) > 0` for the Liouville field `Z r` of `Λ r`, and
`TauCeti.SmoothForm.nondegenerate_bilinFormAt_mextDerivₗ_funSMulₗ` gives the nondegeneracy at
each point of `K`. The fields `Z r` are jointly smooth on `[0, 1] × U`, where `U` is the open set
of points at which every `d(Λ r)` is nondegenerate (the tube lemma for the compact parameter
space).

## Main results

* `SymplecticGeometry.exists_funSMulₗ_eq_along_of_isSmoothFamily`: the rescaling.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017]
-/

public section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- **Rescaling a path of Liouville forms so that they agree along a boundary.** Let `Λ r`,
`r ∈ unitInterval`, be a smooth family of one-forms on a Hausdorff boundaryless manifold `M`,
modelled on a finite-dimensional space, and `ρ` a smooth function with compact sublevel
`K = ρ ⁻¹' Iic 0`. Suppose that each `d(Λ r)` is nondegenerate on `K`, that its Liouville field
`Z r` satisfies `dρ (Z r) > 0` on the level `{ρ = 0}`, and that on this level
`Λ r = μ r • Λ 0` for a jointly smooth positive family `μ` with `μ 0 = μ 1 = 1`. Then there are
smooth positive functions `w r`, jointly smooth in `(r, x)`, with `w 0 = w 1 = 1` and
`w r * μ r = 1` on the level, such that `w r • Λ r = Λ 0` at the points of the level and each
`d(w r • Λ r)` is nondegenerate on `K`. -/
theorem exists_funSMulₗ_eq_along_of_isSmoothFamily
    {Λ : unitInterval → SmoothForm I M ℝ 1} (hΛ : IsSmoothFamily (𝓡∂ 1) Λ)
    {ρ : C^∞⟮I, M; ℝ⟯} (hK : IsCompact (ρ ⁻¹' Iic 0))
    (hnd : ∀ r x, ρ x ≤ 0 → ((mextDerivₗ I 1 (Λ r)).bilinFormAt x).Nondegenerate)
    (hout : ∀ r x, ρ x = 0 → 0 < mvfderiv I ρ x ((Λ r).liouvilleField x))
    {μ : unitInterval → M → ℝ} (hμ : ContMDiff ((𝓡∂ 1).prod I) 𝓘(ℝ) ∞ (uncurry μ))
    (hμpos : ∀ r x, 0 < μ r x) (hμ₀ : μ 0 = 1) (hμ₁ : μ 1 = 1)
    (hΛμ : ∀ r x, ρ x = 0 → (Λ r).val x = μ r x • (Λ 0).val x) :
    ∃ w : unitInterval → C^∞⟮I, M; ℝ⟯,
      ContMDiff ((𝓡∂ 1).prod I) 𝓘(ℝ) ∞ (fun p : unitInterval × M ↦ w p.1 p.2) ∧
      (∀ r x, 0 < w r x) ∧ w 0 = 1 ∧ w 1 = 1 ∧
      (∀ r x, ρ x = 0 → w r x * μ r x = 1) ∧
      (∀ r x, ρ x = 0 → (SmoothForm.funSMulₗ (w r) (Λ r)).val x = (Λ 0).val x) ∧
      ∀ r x, ρ x ≤ 0 →
        ((mextDerivₗ I 1 (SmoothForm.funSMulₗ (w r) (Λ r))).bilinFormAt x).Nondegenerate := by
  -- The open set `U ⊇ K` of points at which every `d(Λ r)` has an invertible flat map.
  obtain ⟨σ, hσ⟩ := isSmoothFamily_def.1 hΛ.mextDeriv
  have hW := SmoothTwoForm.isOpen_setOfPred_isInvertible_flat_mpullback_prodMk σ
  simp_rw [hσ] at hW
  set U : Set M := {x | ∀ r ∈ (univ : Set unitInterval),
    (x, r) ∈ Prod.swap ⁻¹' {p : unitInterval × M |
      (SmoothTwoForm.flat (mextDerivₗ I 1 (Λ p.1)) p.2).IsInvertible}}
  have hU : IsOpen U := isCompact_univ.isOpen_setOfPred_forall_prodMk_mem
    (continuous_swap.isOpen_preimage _ hW)
  have hKU : ρ ⁻¹' Iic 0 ⊆ U := fun x hx r _ ↦
    SmoothTwoForm.isInvertible_flat_iff.2 (hnd r x hx)
  -- The Liouville fields are jointly smooth on `unitInterval × U`.
  have hZ : ContMDiffOn ((𝓡∂ 1).prod I) I.tangent ∞
      (fun q : unitInterval × M ↦ (⟨q.2, (Λ q.1).liouvilleField q.2⟩ : TangentBundle I M))
      (univ ×ˢ U) := fun q hq ↦
    (hΛ.contMDiffAt_liouvilleField (hq.2 q.1 trivial)).contMDiffWithinAt
  -- Extend `-log μ` off the level with derivative less than `1` along the fields.
  obtain ⟨g, hg, hgeq, hgd, hg0⟩ := exists_contMDiffMap_family_eq_abs_mvfderiv_lt hK hU hKU hZ
    hout (f := fun r x ↦ -Real.log (μ r x)) (hμ.log fun p ↦ (hμpos p.1 p.2).ne').neg one_pos
  have hgμ (r : unitInterval) (x : M) (hx : ρ x = 0) : Real.exp (g r x) * μ r x = 1 := by
    rw [hgeq r x hx, Real.exp_neg, Real.exp_log (hμpos r x), inv_mul_cancel₀ (hμpos r x).ne']
  have hg₀ {r : unitInterval} (hr : μ r = 1) (x : M) : g r x = 0 :=
    hg0 r (fun y _ ↦ by simp [hr]) x
  set w : unitInterval → C^∞⟮I, M; ℝ⟯ := fun r ↦
    ⟨fun x ↦ Real.exp (g r x), Real.contDiff_exp.contMDiff.comp (g r).contMDiff⟩
  have hw (r : unitInterval) (x : M) : w r x = Real.exp (g r x) := by
    rw [ContMDiffMap.coeFn_mk]
  refine ⟨w, (Real.contDiff_exp.contMDiff.comp hg).congr fun p ↦ hw p.1 p.2,
    fun r x ↦ hw r x ▸ Real.exp_pos _,
    ContMDiffMap.ext fun x ↦ by simp [hw, hg₀ hμ₀], ContMDiffMap.ext fun x ↦ by simp [hw, hg₀ hμ₁],
    fun r x hx ↦ hw r x ▸ hgμ r x hx, fun r x hx ↦ ?_, fun r x hx ↦ ?_⟩
  · rw [congrFun (SmoothForm.coe_funSMulₗ (w r) (Λ r)) x, hΛμ r x hx, smul_smul, hw, hgμ r x hx,
      one_smul]
  · refine SmoothForm.nondegenerate_bilinFormAt_mextDerivₗ_funSMulₗ (hnd r x hx)
      (Real.exp_pos _).ne' ?_
    have hwr : ⇑(w r) = fun y ↦ Real.exp (g r y) := funext (hw r)
    rw [hwr, mvfderiv_exp ((g r).contMDiff.mdifferentiableAt (by simp)),
      smul_apply, smul_eq_mul, ← mul_one_add]
    exact (mul_pos (Real.exp_pos _) (by linarith [(abs_lt.1 (hgd r x hx)).1])).ne'

end SymplecticGeometry

end
