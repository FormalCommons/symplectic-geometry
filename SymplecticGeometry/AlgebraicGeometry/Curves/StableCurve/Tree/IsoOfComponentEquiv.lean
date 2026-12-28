/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Matching

/-!
# Isomorphisms of trees of spheres that are the identity on each sphere

Let `C` and `C'` be trees of spheres with marks labelled by `L`. A bijection `σ` of their
components and a bijection `φ` of their nodes such that each special point of `C`, a branch of a
node or a mark, and the special point of `C'` that `φ` gives for it lie on corresponding
components at the same position, give an isomorphism `C ≅ C'`
(`TreeCurve.Iso.ofComponentEquiv`). It sends the point `z` of each component `v` to the point `z`
of `σ v`. It is the isomorphism of nodal curves `TauCeti.NodalGluing.Iso.ofBranchEquiv` with the
identity of the sphere on each component, made into an isomorphism of trees of spheres by
`TreeCurve.Iso.mk'`.

This file is apart from `StableCurve/Tree.lean`, which is close to the limit on the length of a
file.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.Iso.ofComponentEquiv`: the isomorphism of trees of
  spheres that is the identity on each sphere, from bijections of the components and of the
  nodes that respect every special point.
-/

public noncomputable section

open TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

universe u

variable {L : Type u} {C C' : TreeCurve L} (σ : C.V ≃ C'.V) (φ : C.Flag ≃ C'.Flag)
  (h : ∀ p, (⟨σ (C.marking.specialPoint p).1, (C.marking.specialPoint p).2⟩ :
    Σ _ : C'.V, OnePoint ℂ) =
      C'.marking.specialPoint (Sum.map (φ.prodCongr (Equiv.refl Bool)) id p))

/-- **An isomorphism of trees of spheres that is the identity on each sphere.** Let `σ` be a
bijection of the components and `φ` one of the nodes such that, for each branch `(f, b)` of a
node of `C` and each label `l`, the special point `(φ f, b)` or `l` of `C'` lies on the
component `σ v` at the position that the special point `(f, b)` or `l` of `C` has on its
component `v`. Then the map that sends the point `z` of each component `v` of `C` to the
point `z` of `σ v` is an isomorphism `C ≅ C'`. -/
def Iso.ofComponentEquiv : C.Iso C' :=
  Iso.mk' (NodalGluing.Iso.ofBranchEquiv σ (fun _ ↦ Diffeomorph.refl _ _ _)
      (φ.prodCongr (Equiv.refl Bool)) (fun _ ↦ rfl)
      fun e ↦ by
        simpa only [Diffeomorph.sigmaCongr_apply, Diffeomorph.coe_refl, id_eq,
          Marking.specialPoint_inl, Sum.map_inl] using h (.inl e))
    fun l ↦ (NodalGluing.Iso.ofBranchEquiv_apply _ _ _).trans <| by
      simpa only [Diffeomorph.coe_refl, id_eq, Marking.specialPoint_inr, Sum.map_inr] using
        h (.inr l)

/-- The isomorphism `TreeCurve.Iso.ofComponentEquiv σ φ h` sends the point `z` of a component `v`
to the point `z` of `σ v`. -/
@[simp]
theorem Iso.ofComponentEquiv_apply (p : Σ _ : C.V, OnePoint ℂ) :
    Iso.ofComponentEquiv σ φ h p = ⟨σ p.1, p.2⟩ := by
  rw [Iso.ofComponentEquiv, Iso.coe_mk']
  exact NodalGluing.Iso.ofBranchEquiv_apply _ _ _

/-- The isomorphism `TreeCurve.Iso.ofComponentEquiv σ φ h` sends each branch `(f, b)` of a node of
`C` to the branch `(φ f, b)`. -/
@[simp]
theorem Iso.branchEquiv_ofComponentEquiv :
    (Iso.ofComponentEquiv σ φ h).toIso.branchEquiv = φ.prodCongr (Equiv.refl Bool) := by
  rw [Iso.ofComponentEquiv, Iso.toIso_mk']
  -- `rw` cannot use the lemma: the proof that `φ.prodCongr (Equiv.refl Bool)` commutes with
  -- exchanging the branches has its type only up to unfolding.
  exact NodalGluing.Iso.branchEquiv_ofBranchEquiv ..

/-- The isomorphism `TreeCurve.Iso.ofComponentEquiv σ φ h` acts on the components by `σ`. -/
@[simp]
theorem Iso.vertexEquiv_ofComponentEquiv :
    (Iso.ofComponentEquiv σ φ h).toIso.vertexEquiv = σ := by
  rw [Iso.ofComponentEquiv, Iso.toIso_mk']
  exact NodalGluing.Iso.vertexEquiv_ofBranchEquiv ..

end TreeCurve

end SymplecticGeometry.StableCurve

end
