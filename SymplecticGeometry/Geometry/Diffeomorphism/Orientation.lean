/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Congr
public import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic
public import SymplecticGeometry.Geometry.Diffeomorphism.OrthogonalSphere
public import SymplecticGeometry.Geometry.Manifold.Orientation.Diffeomorph
import SymplecticGeometry.Geometry.Manifold.Orientation.Reindex
import TauCeti.Geometry.Diffeomorphism.OrientationPreserving
import TauCeti.Geometry.Manifold.Topology

/-!
# The orientation-preserving subgroup of a diffeomorphism group

Tau Ceti's `Diffeomorph.orientationPreservingSubgroup hn o` is the subgroup of `C^n`
self-diffeomorphisms of a manifold `M` that preserve an orientation `o` at every point. This file
shows how it depends on `o` and how it behaves under conjugation. On a compact manifold it also
shows that preserving orientations at a point is an open condition on the diffeomorphism and the
point together.

* `Diffeomorph.orientationPreservingSubgroup_neg`: a diffeomorphism preserves `o` exactly when it
  preserves `-o`, so the subgroup is the same for both.
* `Diffeomorph.orientationPreservingSubgroup_reindex`: reindexing `o` does not change the subgroup.
* `Diffeomorph.map_orientationPreservingSubgroup_diffCongr`: conjugation by a diffeomorphism
  `e : M → N`, Tau Ceti's `Diffeomorph.diffCongr e`, maps the subgroup for `o` onto the subgroup
  for the orientation `o.map e hn hι` carried to `N` along `e`.
* `TauCeti.range_specialOrthogonalToDiffSphere_le`: the rotations `SO(n + 1)`, restricted to the
  unit sphere `Sⁿ` by `TauCeti.specialOrthogonalToDiffSphere n m`, preserve the
  outward-normal orientation `o.sphereOrientation` of every orientation `o` of `ℝⁿ⁺¹`, by Tau
  Ceti's `Orientation.isOrientationPreservingAt_unitSphereEquiv`.

## Openness for the weak Whitney topology

On a compact manifold, with Tau Ceti's weak Whitney topology on diffeomorphisms, Tau Ceti's
`Diffeomorph.isClopen_orientationPreservingSubgroup` shows that the subgroup is open and closed,
and `Diffeomorph.isClopen_setOf_isOrientationPreservingAt` that preserving orientations at a
fixed point is an open and closed condition on the diffeomorphism. This file lets the point move
as well:

* `Diffeomorph.eventually_isOrientationPreservingAt`: if a diffeomorphism preserves orientations at
  a point, then so does every nearby diffeomorphism at every nearby point. Tau Ceti's
  `Diffeomorph.isClopen_setOf_isOrientationPreservingAt` gives a neighbourhood of the
  diffeomorphism on which orientations are preserved at the base point, and Tau Ceti's
  `Diffeomorph.isOrientationPreservingAt_iff_of_isPreconnected`, applied on the connected component
  of the base point, which is open since a manifold is locally connected, moves the point within
  that component.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Graduate Texts in Mathematics 33,
  Springer, 1976, Chapter 2, §1 (the weak topology).
* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Graduate Texts in Mathematics
  218, Springer, 2013, Chapter 15.
-/

public section

open Module TauCeti.Manifold

open scoped Manifold ContDiff

namespace Diffeomorph

variable {E E' H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' 1 N] {ι : Type*} [Fintype ι] {n : ℕ∞ω}

/-- A diffeomorphism preserves an orientation at every point exactly when it preserves the
opposite orientation at every point. -/
@[simp]
theorem orientationPreservingSubgroup_neg (hn : n ≠ 0) (o : Orientation I M ι) :
    orientationPreservingSubgroup hn (-o) = orientationPreservingSubgroup hn o := by
  ext f
  simp only [mem_orientationPreservingSubgroup_iff, Orientation.isOrientationPreservingAt_neg_left,
    Orientation.isOrientationReversingAt_neg_right]

/-- Reindexing an orientation does not change the diffeomorphisms that preserve it. -/
@[simp]
theorem orientationPreservingSubgroup_reindex (hn : n ≠ 0) (o : Orientation I M ι)
    {ι' : Type*} [Fintype ι'] (σ : ι ≃ ι') :
    orientationPreservingSubgroup hn (o.reindex σ) = orientationPreservingSubgroup hn o := by
  ext f
  simp [mem_orientationPreservingSubgroup_iff]

/-- Conjugation by a diffeomorphism `e : M → N`, `φ ↦ e ∘ φ ∘ e⁻¹`, maps the diffeomorphisms of
`M` preserving an orientation `o` onto the diffeomorphisms of `N` preserving the orientation
carried from `o` along `e`. -/
theorem map_orientationPreservingSubgroup_diffCongr (hn : n ≠ 0) (o : Orientation I M ι)
    (e : M ≃ₘ^n⟮I, I'⟯ N) (hι : Fintype.card ι = finrank ℝ E') :
    (orientationPreservingSubgroup hn o).map (diffCongr e).toMonoidHom =
      orientationPreservingSubgroup hn (o.map e hn hι) := by
  ext ψ
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, mem_orientationPreservingSubgroup_iff]
  constructor
  · rintro ⟨φ, hφ, rfl⟩ y
    have hcoe : ⇑(diffCongr e φ) = e ∘ φ ∘ e.symm := funext (diffCongr_apply_apply e φ)
    rw [hcoe]
    exact (Orientation.isOrientationPreservingAt_map o e hn hι _).comp
      ((hφ _).comp (Orientation.isOrientationPreservingAt_map_symm o e hn hι y))
  · intro hψ
    refine ⟨(diffCongr e).symm ψ, fun x ↦ ?_, MulEquiv.apply_symm_apply _ ψ⟩
    have hcoe : ⇑((diffCongr e).symm ψ) = e.symm ∘ ψ ∘ e := by
      rw [diffCongr_symm]
      exact funext (diffCongr_apply_apply e.symm ψ)
    rw [hcoe]
    exact (Orientation.isOrientationPreservingAt_map_symm o e hn hι _).comp
      ((hψ _).comp (Orientation.isOrientationPreservingAt_map o e hn hι x))


section WeakWhitney

open Filter Topology

open scoped TauCeti.DiffeomorphWeakWhitney TauCeti.ManifoldWeakWhitney

variable [CompactSpace M] [IsManifold I n M] [IsManifold I' n N]

open TauCeti.Manifold.Orientation in
/-- **Orientation preservation is open in the diffeomorphism and the point.** If a `C^n`
diffeomorphism `f` from a compact manifold, `n ≠ 0`, preserves the orientations `o` and `o'` at
`x`, then every diffeomorphism near `f` in the weak Whitney topology preserves them at every
point near `x`. -/
theorem eventually_isOrientationPreservingAt (hn : n ≠ 0) {o : Orientation I M ι}
    {o' : Orientation I' N ι} {f : M ≃ₘ^n⟮I, I'⟯ N} {x : M}
    (h : IsOrientationPreservingAt o o' f x) :
    ∀ᶠ p : (M ≃ₘ^n⟮I, I'⟯ N) × M in 𝓝 (f, x), IsOrientationPreservingAt o o' p.1 p.2 := by
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  have hU := (isClopen_setOf_isOrientationPreservingAt
    (ENat.one_le_iff_ne_zero_withTop.mpr hn) o o' x).isOpen.mem_nhds h
  filter_upwards [prod_mem_nhds hU (isOpen_connectedComponent.mem_nhds mem_connectedComponent)]
    with p ⟨hp, hc⟩
  exact (p.1.isOrientationPreservingAt_iff_of_isPreconnected hn isPreconnected_connectedComponent
    o o' mem_connectedComponent hc).1 hp

end WeakWhitney
end Diffeomorph

namespace TauCeti

open Metric Matrix

/-- The rotations `SO(n + 1)` of `ℝⁿ⁺¹` restrict to diffeomorphisms of the unit sphere `Sⁿ` that
preserve the outward-normal orientation `o.sphereOrientation` at every point, for every
orientation `o` of `ℝⁿ⁺¹`. -/
theorem range_specialOrthogonalToDiffSphere_le {n : ℕ}
    [Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1)] {m : ℕ∞ω} (hm : m ≠ 0)
    (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1))) :
    (specialOrthogonalToDiffSphere n m).range ≤
      Diffeomorph.orientationPreservingSubgroup hm o.sphereOrientation := by
  rintro _ ⟨A, rfl⟩
  rw [Diffeomorph.mem_orientationPreservingSubgroup_iff]
  intro u
  rw [specialOrthogonalToDiffSphere_apply, coe_orthogonalToDiffSphere]
  refine o.isOrientationPreservingAt_unitSphereEquiv ?_ u
  have he : ∀ e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      (e.toLinearEquiv : _ →ₗ[ℝ] _) = e.toLinearIsometry.toLinearMap :=
    fun e ↦ LinearMap.ext fun _ ↦ by simp
  rw [he, UnitaryGroup.det_toLinearIsometryEquiv, specialOrthogonalGroup.coe_toOrthogonalGroup,
    (mem_specialOrthogonalGroup_iff.1 A.property).2]
  exact one_pos

end TauCeti

end
