/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.Basic
import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism

/-!
# The Möbius matrices of an isomorphism of trees of spheres

An isomorphism `f` of the nodal curves of two trees of spheres restricts, on the sphere of each
component `v`, to a biholomorphism of the Riemann sphere, which is the Möbius transformation of
an invertible matrix (Tau Ceti's `Diffeomorph.exists_coe_eq_smul`). The matrix
`TreeCurve.componentMatrix f v` is one such choice; it is determined up to a nonzero scalar
(`Matrix.GeneralLinearGroup.forall_smul_onePoint_eq_iff`). The isomorphism need not respect any
marks, so it may be the isomorphism of nodal curves underlying a Tau Ceti `AuxiliaryIso` between
the marked curves of two trees, which may permute auxiliary marks.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.componentMatrix`: the Möbius matrix of an isomorphism
  of trees of spheres on a component.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.componentDiffeomorph_eq_componentMatrix_smul`: on
  the sphere of a component the isomorphism is the Möbius transformation of that matrix.
* `SymplecticGeometry.StableCurve.TreeCurve.apply_mk_eq_componentMatrix_smul`: the same, as a
  statement about the points of the normalization.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open TauCeti NodalGluing
open scoped Manifold ContDiff

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L L' : Type*} {C : TreeCurve L} {D : TreeCurve L'}

/-- **The Möbius matrix of an isomorphism on a component.** An isomorphism `f` of the nodal
curves of two trees of spheres acts on the sphere of each component `v` by a biholomorphism of
the Riemann sphere, hence by the Möbius transformation of an invertible matrix (Tau Ceti's
`Diffeomorph.exists_coe_eq_smul`); this is one such matrix. It is determined up to a nonzero
scalar (`Matrix.GeneralLinearGroup.forall_smul_onePoint_eq_iff`). -/
def componentMatrix (f : NodalGluing.Iso 𝓘(ℂ) ∞ C.data D.data) (v : C.V) : GL (Fin 2) ℂ :=
  ((f.componentDiffeomorph v).exists_coe_eq_smul (by simp)).choose

/-- An isomorphism of trees of spheres acts on the sphere of each component as the Möbius
transformation of its matrix there. -/
theorem componentDiffeomorph_eq_componentMatrix_smul
    (f : NodalGluing.Iso 𝓘(ℂ) ∞ C.data D.data) (v : C.V)
    (z : OnePoint ℂ) : f.componentDiffeomorph v z = componentMatrix f v • z :=
  congrFun ((f.componentDiffeomorph v).exists_coe_eq_smul (by simp)).choose_spec z

/-- An isomorphism of trees of spheres carries the point `z` of the component `v` to the point
`componentMatrix f v • z` of the component `f.vertexEquiv v`. -/
theorem apply_mk_eq_componentMatrix_smul (f : NodalGluing.Iso 𝓘(ℂ) ∞ C.data D.data) (v : C.V)
    (z : OnePoint ℂ) : f ⟨v, z⟩ = ⟨f.vertexEquiv v, componentMatrix f v • z⟩ := by
  rw [← componentDiffeomorph_eq_componentMatrix_smul,
    NodalGluing.Iso.mk_componentDiffeomorph_apply]

end TreeCurve

end SymplecticGeometry.StableCurve

end
