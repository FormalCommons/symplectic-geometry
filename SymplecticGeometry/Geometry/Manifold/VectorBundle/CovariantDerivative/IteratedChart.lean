/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.VectorBundle.ContinuousMultilinearMap
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.ContMDiff.ContinuousMultilinearMap
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Differentiable sections read through a partial diffeomorphism and a trivialization

Let `ψ : M → E'` be a partial diffeomorphism onto an open subset of a normed space, and `Φ` a
trivialization in the atlas of a vector bundle `V → M` with fibre `F`. A section `σ` of `V` reads
in `ψ` and `Φ` as `f y = Φ_{ψ⁻¹ y} (σ (ψ⁻¹ y))`, and a section `T` of the bundle of continuous
multilinear maps `(T_xM)^ι → V_x` reads as
`t y = Φ_{ψ⁻¹ y} ∘ T (ψ⁻¹ y) ∘ (dψ⁻¹_y × ⋯ × dψ⁻¹_y)`. This file shows that a differentiable
reading gives a differentiable section:

* `PartialDiffeomorph.mdifferentiableAt_section_of_differentiableAt_comp_symm`: if `f` is
  differentiable at `z`, then `σ` is differentiable at `ψ⁻¹ z`, for `ψ` of class `C¹`;
* `PartialDiffeomorph.mdifferentiableAt_continuousMultilinearMap_of_differentiableAt_comp_symm`:
  if `t` is differentiable at `z`, then `T` is differentiable at `ψ⁻¹ z` as a section of the
  bundle of continuous multilinear maps, for `ψ` of class `C²`.

The second is the hypothesis of Tau Ceti's evaluation rule
`CovariantDerivative.continuousMultilinearMap_apply` for the connection induced on the bundle of
continuous multilinear maps, so that iterated covariant derivatives can be computed from their
readings. The class `C²` is needed for multilinear maps of positive arity: the reading of `T` in
the bundle's own coordinates is `t ∘ ψ` composed with the differential of `ψ` read in the
tangent bundle's coordinates, which is only `C^{n-1}`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), the
  components of tensor fields in local coordinates and frames (Chapter 2).
-/

public section

open Bundle
open scoped Manifold

namespace PartialDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {n : WithTop ℕ∞}

/-- A section `σ` of a `C¹` vector bundle whose reading `y ↦ Φ_{ψ⁻¹ y} (σ (ψ⁻¹ y))` in a partial
diffeomorphism `ψ` of class `C¹` and a trivialization `Φ` of the bundle's atlas is differentiable
at `z ∈ ψ.target`, with `ψ⁻¹ z` in the base set of `Φ`, is differentiable at `ψ⁻¹ z`. -/
theorem mdifferentiableAt_section_of_differentiableAt_comp_symm
    [ContMDiffVectorBundle 1 F V I] (ψ : PartialDiffeomorph I 𝓘(ℝ, E') M E' n) (hn : n ≠ 0)
    (Φ : Trivialization F (π F V)) [MemTrivializationAtlas Φ] {σ : Π x : M, V x} {z : E'}
    (hz : z ∈ ψ.target) (hzΦ : ψ.symm z ∈ Φ.baseSet)
    (hσ : DifferentiableAt ℝ (fun y ↦ Φ.continuousLinearMapAt ℝ (ψ.symm y) (σ (ψ.symm y))) z) :
    MDiffAt (T% σ) (ψ.symm z) := by
  rw [Φ.mdifferentiableAt_section_iff I σ hzΦ]
  have hψ : MDiffAt ψ (ψ.symm z) := ψ.mdifferentiableAt hn (ψ.map_target hz)
  rw [← ψ.right_inv hz] at hσ
  refine (hσ.comp_mdifferentiableAt hψ).congr_of_eventuallyEq ?_
  filter_upwards [ψ.open_source.mem_nhds (ψ.map_target hz), Φ.open_baseSet.mem_nhds hzΦ]
    with x hx hxΦ
  exact (Φ.continuousLinearMapAt_apply_of_mem (R := ℝ) hxΦ (σ x)).symm.trans
    (congrArg (fun x' ↦ Φ.continuousLinearMapAt ℝ x' (σ x')) (ψ.left_inv hx)).symm

/-- A section `T` of the bundle of continuous multilinear maps `(T_xM)^ι → V_x` whose reading
`y ↦ Φ_{ψ⁻¹ y} ∘ T (ψ⁻¹ y) ∘ (dψ⁻¹_y × ⋯ × dψ⁻¹_y)` in a partial diffeomorphism `ψ` of class
`C²` and a trivialization `Φ` of the atlas of the `C¹` bundle `V` is differentiable at
`z ∈ ψ.target`, with `ψ⁻¹ z` in the base set of `Φ`, is differentiable at `ψ⁻¹ z`, as a map
into the total space of the bundle. Here `M` is a `C¹` manifold. -/
theorem mdifferentiableAt_continuousMultilinearMap_of_differentiableAt_comp_symm
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I] (ψ : PartialDiffeomorph I 𝓘(ℝ, E') M E' n)
    (hn : 2 ≤ n)
    (Φ : Trivialization F (π F V)) [MemTrivializationAtlas Φ] {ι : Type*} [Fintype ι]
    {T : Π x : M, ContinuousMultilinearMap ℝ (fun _ : ι ↦ TangentSpace I x) (V x)} {z : E'}
    (hz : z ∈ ψ.target) (hzΦ : ψ.symm z ∈ Φ.baseSet)
    (hT : DifferentiableAt ℝ (fun y ↦
      (Φ.continuousLinearMapAt ℝ (ψ.symm y)).compContinuousMultilinearMap
        ((T (ψ.symm y)).compContinuousLinearMap fun _ ↦ mfderiv 𝓘(ℝ, E') I ψ.symm y)) z) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : ι ↦ E) F))
      (fun x ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : ι ↦ E) F)
        (E := fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ TangentSpace I x) (V x)) x (T x))
      (ψ.symm z) := by
  set x₀ := ψ.symm z
  have hx₀ : x₀ ∈ ψ.source := ψ.map_target hz
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (by norm_num) hn).ne'
  rw [TauCeti.mdifferentiableAt_continuousMultilinearMap_bundle]
  refine ⟨mdifferentiableAt_id, ?_⟩
  set e₂ := trivializationAt F V x₀
  set e₁ := trivializationAt E (TangentSpace I) x₀
  -- The coordinate change from `Φ` to `e₂`, and the differential of `ψ` read in `e₁`.
  have hA : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] F) 1 (fun x ↦ (Φ.coordChangeL ℝ e₂ x : F →L[ℝ] F)) x₀ :=
    (contMDiffOn_coordChangeL (IB := I) Φ e₂).contMDiffAt
      ((Φ.open_baseSet.inter e₂.open_baseSet).mem_nhds
        ⟨hzΦ, mem_baseSet_trivializationAt F V x₀⟩)
  have hψ : ContMDiffAt I 𝓘(ℝ, E') n ψ x₀ :=
    ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hx₀)
  have hC := hψ.mfderiv_const (m := 1) hn
  have hL := (hA.compContinuousMultilinearMapL (F₁ := fun _ : ι ↦ E)).clm_comp
    (ContMDiffAt.compContinuousLinearMapL (F₂ := F) fun _ : ι ↦ hC)
  rw [← ψ.right_inv hz] at hT
  refine ((hL.mdifferentiableAt one_ne_zero).clm_apply
    (hT.comp_mdifferentiableAt (hψ.mdifferentiableAt hn0))).congr_of_eventuallyEq ?_
  filter_upwards [ψ.open_source.mem_nhds hx₀, Φ.open_baseSet.mem_nhds hzΦ,
    e₂.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x₀)]
    with x hx hxΦ hx₂
  ext v
  dsimp only [ContinuousMultilinearMap.inCoordinates_apply, inTangentCoordinates,
    ContinuousLinearMap.inCoordinates, Function.comp_apply, ContinuousLinearMap.coe_comp,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousMultilinearMapL_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe,
    ContinuousMultilinearMap.compContinuousLinearMapL_apply]
  rw [TangentBundle.continuousLinearMapAt_model_space]
  -- The statement's reading uses `mfderiv ψ.symm` as a map out of `E'`, its tangent spaces being
  -- `E'` only by definition, so `simp` cannot rewrite inside it; state its value pointwise.
  change _ = Φ.coordChangeL ℝ e₂ x (Φ.continuousLinearMapAt ℝ (ψ.symm (ψ x))
    (T (ψ.symm (ψ x)) fun i ↦ mfderiv 𝓘(ℝ, E') I ψ.symm (ψ x)
      (mfderiv I 𝓘(ℝ, E') ψ x (e₁.symmL ℝ x (v i)))))
  simp only [ψ.mfderiv_symm_apply_mfderiv_apply hn0 hx]
  refine Eq.trans ?_ (congrArg (fun x' ↦ Φ.coordChangeL ℝ e₂ x
    (Φ.continuousLinearMapAt ℝ x' (T x' fun i ↦ e₁.symmL ℝ x (v i)))) (ψ.left_inv hx)).symm
  rw [Φ.coordChangeL_apply e₂ ⟨hxΦ, hx₂⟩, Φ.continuousLinearMapAt_apply_of_mem (R := ℝ) hxΦ,
    Φ.symm_apply_apply_mk hxΦ, e₂.continuousLinearMapAt_apply_of_mem (R := ℝ) hx₂]

end PartialDiffeomorph

end
