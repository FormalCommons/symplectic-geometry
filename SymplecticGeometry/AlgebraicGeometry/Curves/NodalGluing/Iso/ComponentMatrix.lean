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
import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# The Möbius matrices of an isomorphism of nodal curves of spheres

Let `f` be an isomorphism between two nodal curves whose components are all Riemann spheres,
presented by flag-pair data over `OnePoint ℂ`. On the sphere of each component `v`, `f` restricts
to a biholomorphism of the Riemann sphere, which is the Möbius transformation of an invertible
matrix (Tau Ceti's `Diffeomorph.exists_coe_eq_smul`). The matrix `f.componentMatrix v` is one
such choice; it is determined up to a nonzero scalar
(`TauCeti.NodalGluing.Iso.exists_eq_smul_componentMatrix`, from
`Matrix.GeneralLinearGroup.forall_smul_onePoint_eq_iff`).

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
* `TauCeti.NodalGluing.Iso.exists_eq_smul_componentMatrix`: an invertible matrix whose Möbius
  transformation is the isomorphism on the sphere of a component is a nonzero multiple of the
  matrix there; `TauCeti.NodalGluing.Iso.exists_eq_smul_componentMatrix_mul` is the same with a
  Möbius transformation of the source sphere first.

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
scalar (`TauCeti.NodalGluing.Iso.exists_eq_smul_componentMatrix`). -/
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

/-- **The matrix on a component, after a Möbius transformation, up to a scalar.** If, on the
sphere of the component `v`, the isomorphism `f` sends `h • z` to `g • z` for every `z`, then `g`
is a nonzero multiple of `f.componentMatrix v * h`. -/
theorem exists_eq_smul_componentMatrix_mul (f : Iso 𝓘(ℂ) ∞ d d') (v : V)
    {g h : GL (Fin 2) ℂ} (hg : ∀ z, f.componentDiffeomorph v (h • z) = g • z) :
    ∃ k : ℂ, k ≠ 0 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) =
      k • ((f.componentMatrix v : Matrix (Fin 2) (Fin 2) ℂ) * (h : Matrix (Fin 2) (Fin 2) ℂ)) := by
  obtain ⟨k, hk, hkeq⟩ := (Matrix.GeneralLinearGroup.forall_smul_onePoint_eq_iff
    (g := f.componentMatrix v * h) (g' := g)).1 fun z ↦ by
    rw [mul_smul, ← componentDiffeomorph_eq_componentMatrix_smul, hg]
  exact ⟨k, hk, by rw [hkeq, Units.val_mul]⟩

/-- **The matrix on a component is determined up to a scalar.** An invertible matrix `g` whose
Möbius transformation is the isomorphism `f` on the sphere of the component `v` is a nonzero
multiple of `f.componentMatrix v`. -/
theorem exists_eq_smul_componentMatrix (f : Iso 𝓘(ℂ) ∞ d d') (v : V) {g : GL (Fin 2) ℂ}
    (hg : ∀ z, f.componentDiffeomorph v z = g • z) :
    ∃ k : ℂ, k ≠ 0 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) =
      k • (f.componentMatrix v : Matrix (Fin 2) (Fin 2) ℂ) := by
  simpa using f.exists_eq_smul_componentMatrix_mul v (h := 1) (by simpa using hg)

end TauCeti.NodalGluing.Iso

end
