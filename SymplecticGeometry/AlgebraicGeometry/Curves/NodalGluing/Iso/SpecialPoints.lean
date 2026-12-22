/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.Basic

/-!
# Special points under isomorphisms of marked nodal curves

An arrow `e : AuxiliaryIso I n m m'` of marked nodal curves (Tau Ceti's
`TauCeti.NodalGluing.AuxiliaryIso`) carries the component `i` onto the component
`e.toIso.vertexEquiv i` by a diffeomorphism (`TauCeti.NodalGluing.Iso.componentDiffeomorph`). This
diffeomorphism carries the special points of the component `i`, its flag points and its marks
(`TauCeti.NodalGluing.Marking.specialPoints`), onto those of the component `e.toIso.vertexEquiv i`:
the isomorphism keeps the flag points (`TauCeti.NodalGluing.Iso.apply_mem_flagPointSet_iff`), and
it carries the marks onto the marks, permuting the auxiliary labels
(`TauCeti.NodalGluing.AuxiliaryIso.apply_point`). So the two components have the same number of
special points, which is what the stability of a component counts.

## Main results

* `TauCeti.NodalGluing.AuxiliaryIso.componentDiffeomorph_mem_specialPoints_iff`: a point of the
  component `i` is special exactly when its image is.
* `TauCeti.NodalGluing.AuxiliaryIso.encard_specialPoints_vertexEquiv`: the components `i` and
  `e.toIso.vertexEquiv i` have the same number of special points.
-/

public section

open Set
open scoped Manifold ContDiff

namespace TauCeti.NodalGluing

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, ConnectedSpace (X i)]
  {ι' Flag' : Type*} {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)]
  [∀ i, ChartedSpace H (X' i)] [∀ i, ConnectedSpace (X' i)]
  {d : FlagPairData ι Flag X} {d' : FlagPairData ι' Flag' X'} {N R : Type*}
  {m : Marking d (N ⊕ R)} {m' : Marking d' (N ⊕ R)}

namespace AuxiliaryIso

/-- **An arrow keeps the special points of each component.** A point of the component `i` is a
special point, a flag point or a mark, exactly when its image on the component
`e.toIso.vertexEquiv i` is. -/
theorem componentDiffeomorph_mem_specialPoints_iff (e : AuxiliaryIso I n m m') (i : ι) {z : X i} :
    e.toIso.componentDiffeomorph i z ∈ m'.specialPoints (e.toIso.vertexEquiv i) ↔
      z ∈ m.specialPoints i := by
  simp only [Marking.mem_specialPoints_iff, Iso.mk_componentDiffeomorph_apply,
    Iso.apply_mem_flagPointSet_iff]
  refine or_congr_right ⟨fun ⟨l, hl⟩ ↦ ⟨Sum.map id e.perm.symm l, EquivLike.injective e ?_⟩,
    fun ⟨l, hl⟩ ↦ ⟨Sum.map id e.perm l, ?_⟩⟩
  · rw [apply_point, Sum.map_map, ← coe_toIso, ← hl]
    congr 1
    cases l <;> simp
  · rw [← hl, coe_toIso, apply_point]

/-- **An arrow keeps the number of special points of each component**: the component
`e.toIso.vertexEquiv i` has as many special points as the component `i`. -/
theorem encard_specialPoints_vertexEquiv (e : AuxiliaryIso I n m m') (i : ι) :
    (m'.specialPoints (e.toIso.vertexEquiv i)).encard = (m.specialPoints i).encard := by
  rw [← (e.toIso.componentDiffeomorph i).injective.encard_image]
  congr 1
  ext y
  obtain ⟨z, rfl⟩ := (e.toIso.componentDiffeomorph i).surjective y
  rw [Diffeomorph.coe_toEquiv]
  exact (e.componentDiffeomorph_mem_specialPoints_iff i).trans
    (e.toIso.componentDiffeomorph i).injective.mem_set_image.symm

end AuxiliaryIso

end TauCeti.NodalGluing

end
