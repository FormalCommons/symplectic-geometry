/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.Basic
import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism

/-!
# The Möbius matrices of an isomorphism of nodal curves of spheres

Let `f` be an isomorphism between two nodal curves whose components are all Riemann spheres,
presented by flag-pair data over `OnePoint ℂ`. On the sphere of each component `v`, `f` restricts
to a biholomorphism of the Riemann sphere, which is the Möbius transformation of an invertible
matrix (Tau Ceti's `Diffeomorph.exists_coe_eq_smul`). The matrix `f.componentMatrix v` is one
such choice; it is determined up to a nonzero scalar
(`Matrix.GeneralLinearGroup.forall_smul_onePoint_eq_iff`).

The statements involve only the gluing data, not marks or the tree property. So they apply to
the nodal curves of trees of spheres, and to the isomorphism of nodal curves underlying a Tau Ceti
`AuxiliaryIso` between the marked curves of two trees, which may permute auxiliary marks. Two
trees of spheres with the same gluing data give the same matrices, syntactically.

## Main definitions

* `TauCeti.NodalGluing.Iso.componentMatrix`: the Möbius matrix of an isomorphism of nodal curves
  of spheres on a component.

## Main results

* `TauCeti.NodalGluing.Iso.componentDiffeomorph_eq_componentMatrix_smul`: on the sphere of a
  component the isomorphism is the Möbius transformation of that matrix.
* `TauCeti.NodalGluing.Iso.apply_mk_eq_componentMatrix_smul`: the same, as a statement about the
  points of the normalization.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open scoped Manifold ContDiff

namespace TauCeti.NodalGluing.Iso

variable {V Flag V' Flag' : Type*} {d : FlagPairData V Flag (fun _ ↦ OnePoint ℂ)}
  {d' : FlagPairData V' Flag' (fun _ ↦ OnePoint ℂ)}

/-- **The Möbius matrix of an isomorphism on a component.** An isomorphism `f` of nodal curves
whose components are Riemann spheres acts on the sphere of each component `v` by a biholomorphism
of the Riemann sphere, hence by the Möbius transformation of an invertible matrix (Tau Ceti's
`Diffeomorph.exists_coe_eq_smul`); this is one such matrix. It is determined up to a nonzero
scalar (`Matrix.GeneralLinearGroup.forall_smul_onePoint_eq_iff`). -/
def componentMatrix (f : Iso 𝓘(ℂ) ∞ d d') (v : V) : GL (Fin 2) ℂ :=
  ((f.componentDiffeomorph v).exists_coe_eq_smul (by simp)).choose

/-- An isomorphism of nodal curves of spheres acts on the sphere of each component as the Möbius
transformation of its matrix there. -/
theorem componentDiffeomorph_eq_componentMatrix_smul (f : Iso 𝓘(ℂ) ∞ d d') (v : V)
    (z : OnePoint ℂ) : f.componentDiffeomorph v z = f.componentMatrix v • z :=
  congrFun ((f.componentDiffeomorph v).exists_coe_eq_smul (by simp)).choose_spec z

/-- An isomorphism of nodal curves of spheres carries the point `z` of the component `v` to the
point `f.componentMatrix v • z` of the component `f.vertexEquiv v`. -/
theorem apply_mk_eq_componentMatrix_smul (f : Iso 𝓘(ℂ) ∞ d d') (v : V) (z : OnePoint ℂ) :
    f ⟨v, z⟩ = ⟨f.vertexEquiv v, f.componentMatrix v • z⟩ := by
  rw [← componentDiffeomorph_eq_componentMatrix_smul, mk_componentDiffeomorph_apply]

end TauCeti.NodalGluing.Iso

end
