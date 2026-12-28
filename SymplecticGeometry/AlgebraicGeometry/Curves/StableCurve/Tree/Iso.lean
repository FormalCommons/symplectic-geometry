/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.FiniteAutomorphisms
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Matching

/-!
# Isomorphisms of trees of spheres

An isomorphism of tree curves, `TreeCurve.Iso`, is a biholomorphism of the normalizations that
matches the nodes and carries the mark of each label to the mark of the same label. It is Tau
Ceti's `TauCeti.NodalGluing.AuxiliaryIso` for marks labelled by `L ⊕ PEmpty`, with no auxiliary
labels, so identities, inverses and composites are Tau Ceti's `AuxiliaryIso.refl`,
`AuxiliaryIso.symm` and `AuxiliaryIso.trans`. They make isomorphism an equivalence relation on
the stable trees, `TreeCurve.isoSetoid`. Between stable trees there is at most one isomorphism
(`TreeCurve.Iso.subsingleton_of_isStable`), since two of them differ by an automorphism fixing
every label.

An isomorphism of the nodal curves that respects the marks is an isomorphism of trees of spheres
(`TreeCurve.Iso.mk'`). In particular, a bijection `σ` of the components and a bijection `φ` of
the nodes such that each special point of `C`, a branch of a node or a mark, and the special
point of `C'` that `φ` gives for it lie on corresponding components at the same position, give an
isomorphism `C ≅ C'` (`TreeCurve.Iso.ofComponentEquiv`). It sends the point `z` of each component
`v` to the point `z` of `σ v`: it is the isomorphism of nodal curves
`TauCeti.NodalGluing.Iso.ofBranchEquiv` with the identity of the sphere on each component.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.Iso`: isomorphisms of trees of spheres.
* `SymplecticGeometry.StableCurve.TreeCurve.Iso.mk'`: the isomorphism of trees of spheres of an
  isomorphism of nodal curves that carries each mark to the mark of the same label.
* `SymplecticGeometry.StableCurve.TreeCurve.Iso.ofComponentEquiv`: the isomorphism of trees of
  spheres that is the identity on each sphere, from bijections of the components and of the
  nodes that respect every special point.
* `SymplecticGeometry.StableCurve.TreeCurve.isoSetoid`: isomorphism of stable trees of spheres.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.Iso.subsingleton_of_isStable`: there is at most one
  isomorphism from a stable tree of spheres to another tree of spheres.
* `SymplecticGeometry.StableCurve.TreeCurve.Iso.gluedCurveHomeomorph_mk_marking_point`: the map
  of glued curves of an isomorphism carries each mark to the mark with the same label.
* `SymplecticGeometry.StableCurve.TreeCurve.Iso.isStable_iff`: isomorphic trees of spheres are
  stable together.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set TauCeti NodalGluing
open scoped Manifold ContDiff

namespace SymplecticGeometry.StableCurve

universe u

namespace TreeCurve

variable {L : Type u} {C C' : TreeCurve L}

/-! ### Isomorphisms -/

/-- **An isomorphism of trees of spheres** `C ≅ C'`: a biholomorphism of the normalizations that
carries the two points of each node of `C` to the two points of a node of `C'` and the mark of
each label to the mark of the same label. It is Tau Ceti's `AuxiliaryIso` with no auxiliary
labels, whose `refl`, `symm` and `trans` give identities, inverses and composites. -/
abbrev Iso (C C' : TreeCurve L) : Type :=
  AuxiliaryIso 𝓘(ℂ) ∞ C.markingSumEmpty C'.markingSumEmpty

/-- An isomorphism of tree curves built from an isomorphism of the nodal curves that carries the
mark of each label to the mark of the same label. -/
def Iso.mk' (f : NodalGluing.Iso 𝓘(ℂ) ∞ C.data C'.data)
    (hf : ∀ l, f (C.marking.point l) = C'.marking.point l) : C.Iso C' :=
  AuxiliaryIso.ofIsEmpty f fun l ↦ by simp only [markingSumEmpty_point_inl, hf]

/-- The isomorphism built from `f` acts as `f`. -/
@[simp]
theorem Iso.coe_mk' (f : NodalGluing.Iso 𝓘(ℂ) ∞ C.data C'.data)
    (hf : ∀ l, f (C.marking.point l) = C'.marking.point l) : ⇑(Iso.mk' f hf) = f :=
  AuxiliaryIso.coe_ofIsEmpty ..

/-- The underlying isomorphism of nodal curves of the isomorphism built from `f` is `f`. -/
@[simp]
theorem Iso.toIso_mk' (f : NodalGluing.Iso 𝓘(ℂ) ∞ C.data C'.data)
    (hf : ∀ l, f (C.marking.point l) = C'.marking.point l) : (Iso.mk' f hf).toIso = f :=
  AuxiliaryIso.toIso_ofIsEmpty ..

/-- An isomorphism carries the mark of each label to the mark of the same label. -/
@[simp]
theorem Iso.apply_point (e : C.Iso C') (l : L) : e (C.marking.point l) = C'.marking.point l := by
  simpa only [markingSumEmpty_point_inl] using e.apply_inl l

/-- An isomorphism carries the component of the mark of each label to the component of the mark
of the same label. -/
@[simp]
theorem Iso.vertexEquiv_fst_point (e : C.Iso C') (l : L) :
    e.toIso.vertexEquiv (C.marking.point l).1 = (C'.marking.point l).1 := by
  rw [← NodalGluing.Iso.fst_apply, AuxiliaryIso.coe_toIso, Iso.apply_point]

/-- The map of glued curves of an isomorphism sends the point of the mark of each label to the
point of the mark of the same label. -/
theorem Iso.gluedCurveHomeomorph_mk_marking_point (e : C.Iso C') (l : L) :
    e.toIso.gluedCurveHomeomorph (Quotient.mk _ (C.marking.point l)) =
      Quotient.mk _ (C'.marking.point l) := by
  rw [NodalGluing.Iso.gluedCurveHomeomorph_mk, AuxiliaryIso.coe_toIso, Iso.apply_point]

/-- **Isomorphisms of stable trees of spheres are unique.** If `C` is stable, there is at most one
isomorphism `C ≅ C'`: two of them differ by an automorphism of `C` that fixes every mark, which
is the identity (`subsingleton_ordered_of_isStable`). -/
theorem Iso.subsingleton_of_isStable [Fintype L] (hC : C.IsStable) : Subsingleton (C.Iso C') := by
  have := C.subsingleton_ordered_of_isStable hC
  infer_instance

/-- **Isomorphic trees of spheres are stable together.** An isomorphism `C ≅ C'` induces an
isomorphism of their dual graphs (Tau Ceti's `TauCeti.NodalGluing.Iso.toDualGraphIso`). -/
theorem Iso.isStable_iff [Fintype L] (e : C.Iso C') : C.IsStable ↔ C'.IsStable := by
  rw [isStable_def, isStable_def]
  exact (e.toIso.toDualGraphIso (g := fun _ ↦ 0) (g' := fun _ ↦ 0) (fun _ ↦ rfl) fun l ↦ by
    rw [AuxiliaryIso.coe_toIso, Iso.apply_point]).isStable_iff

variable (L) in
/-- **Isomorphism of stable trees of spheres**, as a setoid on the stable trees with marks labelled
by `L`: two of them are related when there is an isomorphism between them. -/
def isoSetoid [Fintype L] : Setoid {C : TreeCurve L // C.IsStable} where
  r C C' := Nonempty (C.val.Iso C'.val)
  iseqv := ⟨fun _ ↦ ⟨AuxiliaryIso.refl _ _ _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ ↦ ⟨e.trans e'⟩⟩

/-- Two stable trees of spheres are related by `isoSetoid` exactly when they are isomorphic. -/
theorem isoSetoid_apply [Fintype L] {C C' : {C : TreeCurve L // C.IsStable}} :
    isoSetoid L C C' ↔ Nonempty (C.val.Iso C'.val) :=
  Iff.rfl

/-! ### Isomorphisms that are the identity on each sphere -/

section OfComponentEquiv

variable (σ : C.V ≃ C'.V) (φ : C.Flag ≃ C'.Flag)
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

end OfComponentEquiv

end TreeCurve

end SymplecticGeometry.StableCurve

end
