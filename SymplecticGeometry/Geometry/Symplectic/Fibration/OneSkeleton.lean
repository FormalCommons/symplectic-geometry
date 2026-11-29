/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.LoopTrivialization
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.StructureGroup

/-!
# Symplectic trivializations over an open set of the base

Let `proj : M → B` carry a smooth atlas `A` with model fibre `F`, and let `σ` be a two-form on
`F`. A *symplectic trivialization over an open set* `U ⊆ B` is a trivialization
`Φ : Bundle.Trivialization F proj` with base set `U` that is smooth with a smooth inverse and
whose coordinate changes with the charts of `A`, at each point of `U` and of their base sets,
preserve `σ`. The library has no separate name for this: it is
`Φ.IsContMDiffCoordChangeMem IM IB A (TauCeti.SmoothForm.diffeomorphStabilizer σ)`
(`Bundle.Trivialization.IsContMDiffCoordChangeMem`), with `U = Φ.baseSet`.

Such a trivialization is always an assumption here: nothing in this file shows that one exists
over a given open set.

Restricting `Φ` to a smooth `1`-periodic loop `γ` inside `U` gives the map
`(t, v) ↦ Φ⁻¹ (γ t, v)`, a symplectic trivialization along `γ` in the sense of
`TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong`. So the loops in `U` can all be
trivialized compatibly, through one trivialization of the fibration over `U`.

## Main results

* `TauCeti.MapFiber.Atlas.isSymplecticTrivializationAlong_of_trivialization`: a smooth
  `1`-periodic loop in the base set of a symplectic trivialization `Φ` has the symplectic
  trivialization `(t, v) ↦ Φ⁻¹ (γ t, v)` along it.

## Implementation notes

The proof adapts that of
`TauCeti.MapFiber.Atlas.HasStructureGroup.isSymplecticTrivializationAlong_trivAt`
(`Fibration/LoopTrivialization.lean`), for a chart of the atlas, with the coordinate changes of
`Φ` in place of those between two charts.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.5, Theorem 6.5.3.
-/

public section

open Set Function
open scoped Manifold ContDiff

namespace TauCeti.MapFiber.Atlas

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  {proj : M → B} {A : Atlas F proj} {σ : SmoothTwoForm IF F} {Φ : Bundle.Trivialization F proj}

/-- **Loops in the base set of a symplectic trivialization.** Let `Φ` be a trivialization of
`proj`, smooth with a smooth inverse, whose coordinate changes with the charts of the atlas `A`
preserve `σ` (a symplectic trivialization over its base set). Then every smooth `1`-periodic loop
`γ` whose range lies in the base set of `Φ` has the symplectic trivialization
`(t, v) ↦ Φ⁻¹ (γ t, v)` along it. The trivialization `Φ` is a hypothesis: this does not say
that one exists. -/
theorem isSymplecticTrivializationAlong_of_trivialization
    (hΦ : Φ.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ))
    {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Periodic γ 1)
    (hγΦ : range γ ⊆ Φ.baseSet) :
    A.IsSymplecticTrivializationAlong IM σ γ
      fun p ↦ Φ.toOpenPartialHomeomorph.symm (γ p.1, p.2) where
  contMDiff := Φ.contMDiff_symm_comp_prodMap hΦ.isContMDiff.contMDiffOn_symm hγ hγΦ
  periodic t v := by rw [hγp t]
  proj_apply t v := Φ.proj_symm_apply' (hγΦ (mem_range_self t))
  mem_diffeomorphStabilizer t b hb := by
    obtain ⟨φ, hφ, hφe⟩ :=
      Bundle.Trivialization.coordChangeMem_iff.1 hΦ.coordChangeMem b (γ t)
        (hγΦ (mem_range_self t)) hb
    exact ⟨φ, hφ, fun v ↦ by rw [hφe, Bundle.Trivialization.coordChange]⟩

end TauCeti.MapFiber.Atlas

end
