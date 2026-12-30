/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Stratum
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Matching

/-!
# Moving the special points of a tree of spheres by Möbius transformations

Let `C : TreeCurve L` be a tree of spheres and `g v ∈ GL(2, ℂ)` one invertible matrix for each
component `v`. Moving every special point `p` of `C` to the image `g v • z` of its position `z`
under the Möbius transformation of its component (`TreeCurve.moveSpecialPoints`) gives a tree of
spheres isomorphic to `C`: the Möbius transformations `z ↦ g v • z` of the components carry the
flag points and the marks of `C` to those of the moved tree. This is
`TreeCurve.moveSpecialPointsIsoOfSmul`, built with `TreeCurve.Iso.ofBranchEquiv` from
the diffeomorphisms `Diffeomorph.constSmul` of the Möbius action, the identity on the components
and on the branches.

When the flag points of `C` keep their positions and only the marks move, the identity of the
normalization is an isomorphism of nodal curves from `C` to the moved tree,
`TreeCurve.moveSpecialPointsDataIso`. It is not one of trees of spheres, since it does not carry
the marks of `C` to those of the moved tree.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.moveSpecialPointsIsoOfSmul`: the isomorphism from a
  tree of spheres to the tree with its special points moved by Möbius transformations of the
  components.
* `SymplecticGeometry.StableCurve.TreeCurve.moveSpecialPointsDataIso`: the identity of the
  normalization, as an isomorphism of nodal curves from a tree of spheres to the tree with its
  marks moved and its flag points in place.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.moveSpecialPointsIsoOfSmul_mk` and
  `SymplecticGeometry.StableCurve.TreeCurve.gluedCurveHomeomorph_moveSpecialPointsIsoOfSmul_mk`:
  the isomorphism and its map of glued curves act on the component `v` by `z ↦ g v • z`.
* `SymplecticGeometry.StableCurve.TreeCurve.moveSpecialPointsIsoOfSmul_symm_mk`: the inverse of
  the isomorphism acts on the component `v` by `z ↦ (g v)⁻¹ • z`.
* `SymplecticGeometry.StableCurve.TreeCurve.branchEquiv_moveSpecialPointsIsoOfSmul`: the
  isomorphism is the identity on the branches.
-/

public section

open TauCeti NodalGluing
open scoped Manifold ContDiff

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} {C : TreeCurve L} {x : C.Flag × Bool ⊕ L → OnePoint ℂ}
  (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 → x p = x q → p = q)
  {g : C.V → GL (Fin 2) ℂ}
  (hg : ∀ p, x p = g (C.marking.specialPoint p).1 • (C.marking.specialPoint p).2)

/-- **Moving the special points by Möbius transformations is an isomorphism.** If the new
position `x p` of every special point `p` of `C` is the image of its position under the Möbius
transformation `z ↦ g v • z` of its component `v`, the isomorphism from `C` to
`C.moveSpecialPoints x hx` that is the identity on components and on nodes, and acts on the
component `v` by `z ↦ g v • z`. -/
noncomputable def moveSpecialPointsIsoOfSmul : C.Iso (C.moveSpecialPoints x hx) :=
  TreeCurve.Iso.ofBranchEquiv (Equiv.refl C.V) (fun v ↦ Diffeomorph.constSmul 𝓘(ℂ) ∞ (g v))
    (Equiv.refl (C.Flag × Bool)) (fun _ ↦ rfl) fun p ↦ by
      have h (q : C.Flag × Bool ⊕ L) : (⟨(C.marking.specialPoint q).1,
          Diffeomorph.constSmul 𝓘(ℂ) ∞ (g (C.marking.specialPoint q).1)
            (C.marking.specialPoint q).2⟩ : Σ _ : C.V, OnePoint ℂ) =
          (C.moveSpecialPoints x hx).marking.specialPoint q := by
        rw [specialPoint_moveSpecialPoints, hg, Diffeomorph.constSmul_apply]
      -- The moved tree has the branches of `C` only up to unfolding, so `Sum.map` is reduced by
      -- cases on `p` rather than rewritten.
      rcases p with e | l
      · exact h (.inl e)
      · exact h (.inr l)

/-- The isomorphism `TreeCurve.moveSpecialPointsIsoOfSmul` sends the point `z` of a component
`v` to the point `g v • z` of `v`. -/
@[simp]
theorem moveSpecialPointsIsoOfSmul_mk (v : C.V) (z : OnePoint ℂ) :
    moveSpecialPointsIsoOfSmul hx hg ⟨v, z⟩ = (⟨v, g v • z⟩ : Σ _ : C.V, OnePoint ℂ) := by
  rw [moveSpecialPointsIsoOfSmul]
  -- The moved tree has the branches of `C` only up to unfolding, so `rw` cannot use the lemma.
  exact (TreeCurve.Iso.ofBranchEquiv_apply ..).trans
    (Sigma.ext rfl (heq_of_eq (Diffeomorph.constSmul_apply _ _)))

/-- The inverse of `TreeCurve.moveSpecialPointsIsoOfSmul` sends the point `z` of a component `v`
to the point `(g v)⁻¹ • z` of `v`. -/
@[simp]
theorem moveSpecialPointsIsoOfSmul_symm_mk (v : C.V) (z : OnePoint ℂ) :
    (moveSpecialPointsIsoOfSmul hx hg).symm (⟨v, z⟩ : Σ _ : C.V, OnePoint ℂ) =
      ⟨v, (g v)⁻¹ • z⟩ := by
  conv_lhs => rw [← smul_inv_smul (g v) z, ← moveSpecialPointsIsoOfSmul_mk hx hg]
  exact AuxiliaryIso.symm_apply_apply _ _

/-- The isomorphism `TreeCurve.moveSpecialPointsIsoOfSmul` sends each branch of a node of `C` to
the same branch of the moved tree, whose nodes are those of `C`. -/
@[simp]
theorem branchEquiv_moveSpecialPointsIsoOfSmul (fb : C.Flag × Bool) :
    (moveSpecialPointsIsoOfSmul hx hg).toIso.branchEquiv fb = fb := by
  rw [moveSpecialPointsIsoOfSmul]
  -- `rw` cannot use the lemma: the branches of the moved tree are those of `C` only up to
  -- unfolding, so its pattern is not type-correct here.
  exact congrFun (congrArg DFunLike.coe (TreeCurve.Iso.branchEquiv_ofBranchEquiv ..)) fb

/-- The isomorphism `TreeCurve.moveSpecialPointsIsoOfSmul` sends each component of `C` to the same
component of the moved tree, whose components are those of `C`. -/
@[simp]
theorem vertexEquiv_moveSpecialPointsIsoOfSmul (v : C.V) :
    (moveSpecialPointsIsoOfSmul hx hg).toIso.vertexEquiv v = v := by
  rw [moveSpecialPointsIsoOfSmul]
  -- As in `branchEquiv_moveSpecialPointsIsoOfSmul`, the components of the moved tree are those of
  -- `C` only up to unfolding, so the lemma is applied as a term.
  exact congrFun (congrArg DFunLike.coe (TreeCurve.Iso.vertexEquiv_ofBranchEquiv ..)) v

/-- The map of glued curves of `TreeCurve.moveSpecialPointsIsoOfSmul` sends the class of the
point `z` of a component `v` to the class of the point `g v • z` of `v`. -/
theorem gluedCurveHomeomorph_moveSpecialPointsIsoOfSmul_mk (v : C.V) (z : OnePoint ℂ) :
    (moveSpecialPointsIsoOfSmul hx hg).toIso.gluedCurveHomeomorph (Quotient.mk _ ⟨v, z⟩) =
      Quotient.mk _ (⟨v, g v • z⟩ : Σ _ : C.V, OnePoint ℂ) := by
  rw [NodalGluing.Iso.gluedCurveHomeomorph_mk, AuxiliaryIso.coe_toIso,
    moveSpecialPointsIsoOfSmul_mk]

section FlagPoint

variable (hf : ∀ e, x (.inl e) = (flagPoint C.data e).2)

/-- **Moving only the marks is an isomorphism of nodal curves.** If every flag point of `C` keeps
its position, the identity of the normalization of `C` is an isomorphism of nodal curves from `C`
to `C.moveSpecialPoints x hx`. The marks may move, so it is not an isomorphism of trees of
spheres. -/
noncomputable def moveSpecialPointsDataIso :
    NodalGluing.Iso 𝓘(ℂ) ∞ C.data (C.moveSpecialPoints x hx).data :=
  NodalGluing.Iso.ofBranchEquiv (Equiv.refl C.V) (fun _ ↦ Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞)
    (Equiv.refl _) (fun _ ↦ rfl) fun e ↦
      -- Composed as terms: the flag points of the moved tree lie on the components of `C` only
      -- up to unfolding, so `rw` cannot use `flagPoint_data_moveSpecialPoints`.
      (Diffeomorph.sigmaCongr_apply _ _ _).trans
        ((congrArg (fun z : OnePoint ℂ ↦ (⟨(flagPoint C.data e).1, z⟩ : Σ _ : C.V, OnePoint ℂ))
          (hf e).symm).trans (flagPoint_data_moveSpecialPoints hx e).symm)

/-- The isomorphism `TreeCurve.moveSpecialPointsDataIso` is the identity of the normalization. -/
@[simp]
theorem moveSpecialPointsDataIso_apply (p : Σ _ : C.V, OnePoint ℂ) :
    moveSpecialPointsDataIso hx hf p = p :=
  NodalGluing.Iso.ofBranchEquiv_apply _ _ _

end FlagPoint

end TreeCurve

end SymplecticGeometry.StableCurve

end
