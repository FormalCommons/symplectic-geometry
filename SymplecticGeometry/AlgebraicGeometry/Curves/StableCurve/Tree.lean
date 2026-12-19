/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.DualGraph
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Connected
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
import TauCeti.AlgebraicGeometry.Curves.NodalGluing.FiniteAutomorphisms

/-!
# Trees of spheres

A genus-zero nodal curve with marked points labelled by `L` is presented here by Tau Ceti's
gluing data with every normalization component the Riemann sphere `OnePoint ℂ`: a
`TreeCurve L` has a finite type `V` of components, a finite type `Flag` of nodes, the points of
the components that each node glues (`TauCeti.NodalGluing.FlagPairData`), pairwise distinct
marks away from the nodes (`TauCeti.NodalGluing.Marking`), and the condition that the Serre graph
of the components and nodes is a tree. The glued curve of a tree curve is connected.

A tree curve is stable when the dual graph of its components, all of genus zero, is stable in Tau
Ceti's sense; this says that every component carries at least three special points, nodes and
marks together (`TreeCurve.isStable_iff_forall_two_lt_encard`), and it is equivalent to the
finiteness of the group of automorphisms that fix every mark
(`TreeCurve.isStable_iff_finite_ordered`).

An isomorphism of tree curves, `TreeCurve.Iso`, is a biholomorphism of the normalizations that
matches the nodes and carries the mark of each label to the mark of the same label. It is Tau
Ceti's `TauCeti.NodalGluing.AuxiliaryIso` for marks labelled by `L ⊕ PEmpty`, with no auxiliary
labels, so identities, inverses and composites are Tau Ceti's `AuxiliaryIso.refl`,
`AuxiliaryIso.symm` and `AuxiliaryIso.trans`.

A configuration `p : L ↪ OnePoint ℂ` of distinct points gives the tree curve `TreeCurve.ofConfig p`
with one component and no node, which is stable exactly when `L` has at least three elements.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve`: trees of spheres with marks labelled by `L`.
* `SymplecticGeometry.StableCurve.TreeCurve.IsStable`: stability of a tree of spheres.
* `SymplecticGeometry.StableCurve.TreeCurve.Iso`: isomorphisms of trees of spheres.
* `SymplecticGeometry.StableCurve.TreeCurve.ofConfig`: the curve of a configuration of points.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.isStable_iff_forall_two_lt_encard`: stability is the
  condition that every component has at least three special points.
* `SymplecticGeometry.StableCurve.TreeCurve.isStable_iff_finite_ordered`: stability is the
  finiteness of the automorphisms that fix every label.
* `SymplecticGeometry.StableCurve.TreeCurve.isStable_ofConfig_iff`: the curve of a configuration
  is stable exactly when there are at least three labels.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set TauCeti NodalGluing
open scoped Manifold ContDiff

namespace SymplecticGeometry.StableCurve

universe u

/-- **A tree of spheres with marks labelled by `L`.** It has a finite type `V` of components,
each a copy of the Riemann sphere `OnePoint ℂ`, a finite type `Flag` of nodes with the points of
the components that each node glues, pairwise distinct marks labelled by `L` that are not node
points, and the Serre graph of components and nodes is a tree. -/
structure TreeCurve (L : Type u) where
  /-- The components. -/
  V : Type
  /-- The nodes. -/
  Flag : Type
  /-- There are finitely many components. -/
  [fintypeV : Fintype V]
  /-- Equality of components is decidable. -/
  [decidableEqV : DecidableEq V]
  /-- There are finitely many nodes. -/
  [fintypeFlag : Fintype Flag]
  /-- Equality of nodes is decidable. -/
  [decidableEqFlag : DecidableEq Flag]
  /-- The gluing data: the two points that each node identifies. -/
  data : FlagPairData V Flag (fun _ ↦ OnePoint ℂ)
  /-- The marks. -/
  marking : Marking data L
  /-- The components and nodes form a tree. -/
  isTree : (serreGraph data).IsTree

namespace TreeCurve

attribute [instance] fintypeV decidableEqV fintypeFlag decidableEqFlag

variable {L : Type u} (C : TreeCurve L)

instance : Nonempty C.V :=
  ((serreGraph C.data).connected_iff.1 C.isTree.connected).1

/-- The glued curve of a tree of spheres is connected. -/
instance : ConnectedSpace (GluedCurve C.data) :=
  connectedSpace_gluedCurve_of_connected C.isTree.connected

/-! ### Marks with no auxiliary labels -/

/-- The marks of `C` relabelled by `L ⊕ PEmpty`, as marks with no auxiliary labels in the sense of
Tau Ceti's `TauCeti.NodalGluing.AuxiliaryIso`. -/
def markingSumEmpty : Marking C.data (L ⊕ PEmpty.{1}) :=
  C.marking.reindex (Equiv.sumEmpty L PEmpty).toEmbedding

/-- The mark of `inl l` is the mark of `l`. -/
@[simp]
theorem markingSumEmpty_point_inl (l : L) :
    C.markingSumEmpty.point (.inl l) = C.marking.point l := by
  rw [markingSumEmpty, Marking.point_reindex, Equiv.coe_toEmbedding, Equiv.sumEmpty_apply_inl]

/-- Relabelling by `L ⊕ PEmpty` does not change the special points. -/
@[simp]
theorem specialPoints_markingSumEmpty (v : C.V) :
    C.markingSumEmpty.specialPoints v = C.marking.specialPoints v := by
  rw [markingSumEmpty, Marking.specialPoints_reindex]

/-! ### Stability -/

/-- **Stability of a tree of spheres**: the dual graph of the curve, every component having genus
zero, is stable, that is, every component has positive log-canonical degree. -/
def IsStable [Fintype L] : Prop :=
  (dualGraph (fun _ ↦ 0) C.marking).IsStable

/-- A tree of spheres is stable exactly when every component carries at least three special
points, nodes and marks together. -/
theorem isStable_iff_forall_two_lt_encard [Fintype L] :
    C.IsStable ↔ ∀ v, 2 < (C.marking.specialPoints v).encard := by
  rw [IsStable, isStable_dualGraph_iff]
  refine forall_congr' fun v ↦ ?_
  rw [← Marking.specialPoints_def, ← (C.marking.finite_specialPoints v).cast_ncard_eq]
  simp only [Nat.cast_zero, mul_zero, zero_sub, Nat.ofNat_lt_cast]
  omega

/-- **Stability is finiteness of automorphisms.** A tree of spheres is stable exactly when the
group of its automorphisms that fix every mark is finite. -/
theorem isStable_iff_finite_ordered [Fintype L] :
    C.IsStable ↔ Finite (AuxiliaryAut.ordered 𝓘(ℂ) ∞ C.markingSumEmpty) := by
  rw [AuxiliaryAut.finite_ordered_iff_forall_two_lt_encard (by simp)
    (fun _ ↦ Diffeomorph.refl _ _ _), isStable_iff_forall_two_lt_encard]
  simp only [specialPoints_markingSumEmpty]

/-! ### Isomorphisms -/

/-- **An isomorphism of trees of spheres** `C ≅ C'`: a biholomorphism of the normalizations that
carries the two points of each node of `C` to the two points of a node of `C'` and the mark of
each label to the mark of the same label. It is Tau Ceti's `AuxiliaryIso` with no auxiliary
labels, whose `refl`, `symm` and `trans` give identities, inverses and composites. -/
abbrev Iso (C C' : TreeCurve L) : Type :=
  AuxiliaryIso 𝓘(ℂ) ∞ C.markingSumEmpty C'.markingSumEmpty

variable {C} {C' : TreeCurve L}

/-- An isomorphism of tree curves built from an isomorphism of the nodal curves that carries the
mark of each label to the mark of the same label. -/
def Iso.mk' (f : NodalGluing.Iso 𝓘(ℂ) ∞ C.data C'.data)
    (hf : ∀ l, f (C.marking.point l) = C'.marking.point l) : C.Iso C' where
  toIso := f
  perm := Equiv.refl _
  apply_inl' l := by simp only [markingSumEmpty_point_inl, hf]
  apply_inr' j := isEmptyElim j

/-- The isomorphism built from `f` acts as `f`. -/
@[simp]
theorem Iso.coe_mk' (f : NodalGluing.Iso 𝓘(ℂ) ∞ C.data C'.data)
    (hf : ∀ l, f (C.marking.point l) = C'.marking.point l) : ⇑(Iso.mk' f hf) = f :=
  (rfl)

/-- An isomorphism carries the mark of each label to the mark of the same label. -/
@[simp]
theorem Iso.apply_point (e : C.Iso C') (l : L) : e (C.marking.point l) = C'.marking.point l := by
  simpa only [markingSumEmpty_point_inl] using e.apply_inl l

/-! ### Curves with one component -/

/-- **The tree of spheres of a configuration.** For distinct points `p : L ↪ OnePoint ℂ`, the curve
with one component, no node, and the mark of `l` at `p l`. -/
def ofConfig (p : L ↪ OnePoint ℂ) : TreeCurve L where
  V := Unit
  Flag := Empty
  data := default
  marking :=
    { point l := ⟨(), p l⟩
      point_injective _ _ h := p.injective (eq_of_heq (Sigma.mk.inj h).2)
      point_notMem_flagPointSet _ := by simp }
  isTree := isTree_serreGraph_iff_of_isEmpty.2 ⟨inferInstance, inferInstance⟩

variable (p : L ↪ OnePoint ℂ)

/-- The curve of a configuration has no node. -/
instance : IsEmpty (ofConfig p).Flag :=
  inferInstanceAs (IsEmpty Empty)

/-- The curve of a configuration has one component. -/
instance : Unique (ofConfig p).V :=
  inferInstanceAs (Unique Unit)

/-- The mark of `l` on the curve of a configuration is `p l`, on its only component. -/
@[simp]
theorem marking_point_ofConfig (l : L) :
    (ofConfig p).marking.point l = ⟨default, p l⟩ :=
  (rfl)

/-- The special points of the component of the curve of a configuration are its points. -/
@[simp]
theorem specialPoints_ofConfig (v : (ofConfig p).V) :
    (ofConfig p).marking.specialPoints v = range p := by
  ext x
  rw [Marking.mem_specialPoints_iff]
  refine ⟨?_, fun ⟨l, hl⟩ ↦ Or.inr ⟨l, Sigma.ext (Subsingleton.elim _ _) (heq_of_eq hl)⟩⟩
  rintro (h | ⟨l, hl⟩)
  · simp at h
  · exact ⟨l, eq_of_heq (Sigma.mk.inj hl).2⟩

/-- **The curve of a configuration is stable exactly when there are at least three labels.** -/
theorem isStable_ofConfig_iff [Fintype L] : (ofConfig p).IsStable ↔ 3 ≤ Fintype.card L := by
  rw [isStable_iff_forall_two_lt_encard]
  simp only [specialPoints_ofConfig, p.injective.encard_range, ENat.card_eq_coe_fintype_card,
    Nat.ofNat_lt_cast, forall_const]
  omega

/-- The curve of a configuration of at least three points is stable. -/
theorem isStable_ofConfig [Fintype L] (h : 3 ≤ Fintype.card L) : (ofConfig p).IsStable :=
  (isStable_ofConfig_iff p).2 h

end TreeCurve

end SymplecticGeometry.StableCurve

end
