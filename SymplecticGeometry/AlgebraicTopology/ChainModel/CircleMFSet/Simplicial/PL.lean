/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Collared
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Singular
import SymplecticGeometry.Topology.PL.Triangulation.Prod

/-!
# The circle MF-set of lifted simplices up to piecewise-linear shifts

Let `E : Type` carry a jointly continuous action of `Circle` whose orbit projection is a
principal `Circle`-bundle, given by a proof `hE` of `SymplecticGeometry.HasPrincipalOrbitBundle`.
Two continuous maps `g g' : PLCell.simplex n → E` are **equal up to a piecewise-linear shift**
when `g' = p • g` for a piecewise-linear map `p` from the standard simplex to the circle
`AddCircle 1`, acting through `AddCircle.toCircle`; this is the equivalence relation
`SymplecticGeometry.CircleMFSet.plShiftSetoid n`.

The circle MF-set `SymplecticGeometry.CircleMFSet.simplicialPL hE` has as indices the pairs of a
natural number `n` and a class of continuous maps `PLCell.simplex n → E` for this relation. The
cells and face identifications of its MF-set of bases are those of the standard simplicial
MF-set `SymplecticGeometry.MFSet.simplicial`, and the face of the class of `g` at a nonempty set
`V` of vertices is the class of the face `SymplecticGeometry.MFSet.singularFace g V`
(`SymplecticGeometry.CircleMFSet.plShiftFace`): restricting a shift to a face and reading it on
the standard simplex of the face keeps it piecewise linear. The construction of the base adapts
that of the MF-set of singular simplices `SymplecticGeometry.MFSet.singular`, whose axioms on
faces give those of the classes. The map of `simplicialPL hE` at a class is a chosen
representative (`Quotient.out`), and its face shift at a face is the piecewise-linear shift from
the representative of the face to the restriction of the representative; it is unique since the
action is free (`SymplecticGeometry.CircleMFSet.faceShift_eq_of_smul_map`).

This is the circle MF-set of step 3 of the route to `CircleMFSet.homologyIso` in
`design/circle-implicit-atlases.md`. Pardon's proof of [Pardon2016, Lemma 8.7.10] uses
piecewise-linear simplices; here the maps to `E` are continuous, and only the shifts between them
along faces are piecewise linear.

## Main definitions

* `SymplecticGeometry.CircleMFSet.plShiftSetoid`: equality up to a piecewise-linear shift of
  continuous maps from a standard simplex to `E`.
* `SymplecticGeometry.CircleMFSet.plShiftFace`: the face of a class at a set of vertices.
* `SymplecticGeometry.CircleMFSet.simplicialPL`: the circle MF-set of lifted simplices up to
  piecewise-linear shifts.

## Main results

* `SymplecticGeometry.CircleMFSet.plShiftFace_top`,
  `SymplecticGeometry.CircleMFSet.plShiftFace_plShiftFace`: the face of a class at the greatest
  set of vertices, and the faces of faces.
* `SymplecticGeometry.CircleMFSet.simplicialPL_space`,
  `SymplecticGeometry.CircleMFSet.simplicialPL_ι`,
  `SymplecticGeometry.CircleMFSet.simplicialPL_cell`,
  `SymplecticGeometry.CircleMFSet.simplicialPL_faceIdx`,
  `SymplecticGeometry.CircleMFSet.simplicialPL_faceIso`,
  `SymplecticGeometry.CircleMFSet.simplicialPL_map`: its space, indices, cells, faces, face
  identifications and maps.
* `SymplecticGeometry.CircleMFSet.exists_isPLMap_smul_eq_simplicialPL_map`: the map at the class
  of `g` is a piecewise-linear shift of `g`.
* `SymplecticGeometry.CircleMFSet.hasCollaredCells_simplicialPL_base`: its cells are collared.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

namespace SymplecticGeometry.CircleMFSet

open CategoryTheory PLCell OrderedTriangulation

section Setoid

variable {E : Type} [TopologicalSpace E] [MulAction Circle E]

variable (E) in
/-- **Equality up to a piecewise-linear shift** of continuous maps from the standard `n`-simplex
to a space `E` with an action of `Circle`: `g` is related to `g'` when `g' x = p x • g x` for a
piecewise-linear map `p` from the simplex to `AddCircle 1`, acting through
`AddCircle.toCircle`. It is an equivalence relation since the constant map `0` and the negatives
and sums of piecewise-linear maps to the circle are piecewise linear. -/
def plShiftSetoid (n : ℕ) : Setoid C(simplex.{0} n, E) where
  r g g' := ∃ p : simplex.{0} n → AddCircle (1 : ℝ),
    (simplex.{0} n).triangulation.IsPLMap addCircle p ∧ ∀ x, (p x).toCircle • g x = g' x
  iseqv :=
    { refl _ := ⟨0, isPLMap_const _ _ 0, fun x => by
        rw [Pi.zero_apply, AddCircle.toCircle_zero, one_smul]⟩
      symm := fun ⟨p, hp, h⟩ => ⟨fun x => -p x, hp.addCircle_neg, fun x => by
        rw [← h x, smul_smul, ← AddCircle.toCircle_add, neg_add_cancel, AddCircle.toCircle_zero,
          one_smul]⟩
      trans := fun ⟨p, hp, h⟩ ⟨q, hq, h'⟩ => ⟨fun x => q x + p x, hq.addCircle_add hp,
        fun x => by rw [AddCircle.toCircle_add, mul_smul, h, h']⟩ }

/-- Two continuous maps from the standard simplex to `E` are related by
`CircleMFSet.plShiftSetoid` exactly when the second is a piecewise-linear shift of the first. -/
theorem plShiftSetoid_r {n : ℕ} {g g' : C(simplex.{0} n, E)} :
    plShiftSetoid E n g g' ↔
      ∃ p : simplex.{0} n → AddCircle (1 : ℝ),
        (simplex.{0} n).triangulation.IsPLMap addCircle p ∧ ∀ x, (p x).toCircle • g x = g' x :=
  Iff.rfl

/-- Two continuous maps from the standard simplex to `E` have the same class for
`CircleMFSet.plShiftSetoid` exactly when the second is a piecewise-linear shift of the first. -/
theorem plShiftSetoid_mk_eq_mk_iff {n : ℕ} {g g' : C(simplex.{0} n, E)} :
    Quotient.mk (plShiftSetoid E n) g = Quotient.mk _ g' ↔
      ∃ p : simplex.{0} n → AddCircle (1 : ℝ),
        (simplex.{0} n).triangulation.IsPLMap addCircle p ∧ ∀ x, (p x).toCircle • g x = g' x :=
  Quotient.eq.trans plShiftSetoid_r

/-- The chosen representative of the class of `g` for `CircleMFSet.plShiftSetoid` is a
piecewise-linear shift of `g`. -/
theorem exists_isPLMap_smul_eq_out {n : ℕ} (g : C(simplex.{0} n, E)) :
    ∃ p : simplex.{0} n → AddCircle (1 : ℝ),
      (simplex.{0} n).triangulation.IsPLMap addCircle p ∧
        ∀ x, (p x).toCircle • g x = (Quotient.mk (plShiftSetoid E n) g).out x :=
  plShiftSetoid_mk_eq_mk_iff.1 (Quotient.out_eq _).symm

/-- The **face of a class** of continuous maps from the standard `n`-simplex to `E`, up to
piecewise-linear shifts, at a nonempty set `V` of vertices: the class of the face
`MFSet.singularFace g V` of a representative `g`. It does not depend on the representative, since
a piecewise-linear shift of the simplex, restricted to the face at `V` and read on the standard
simplex of dimension `V.card - 1` through `PLCell.simplexFaceIso n V`, is piecewise linear. -/
def plShiftFace {n : ℕ} (q : Quotient (plShiftSetoid E n)) (V : (simplex.{0} n).Idx) :
    Quotient (plShiftSetoid E (V.val.card - 1)) :=
  Quotient.map (fun g => MFSet.singularFace g V)
    (by
      rintro _ _ ⟨p, hp, h⟩
      exact ⟨fun x => p (inv (simplexFaceIso n V) x).val,
        (hp.comp isPLMap_face_val).comp (Iso.isPLMap _), fun x => by
          rw [MFSet.singularFace_apply, MFSet.singularFace_apply, h]⟩) q

/-- The face of the class of `g` at `V` is the class of `MFSet.singularFace g V`. -/
@[simp]
theorem plShiftFace_mk {n : ℕ} (g : C(simplex.{0} n, E)) (V : (simplex.{0} n).Idx) :
    plShiftFace (Quotient.mk _ g) V = Quotient.mk _ (MFSet.singularFace g V) :=
  (rfl)

/-- The face of a class `q` at `V` is the class of the face of the chosen representative of
`q`. -/
theorem plShiftFace_eq_mk_out {n : ℕ} (q : Quotient (plShiftSetoid E n))
    (V : (simplex.{0} n).Idx) :
    plShiftFace q V = Quotient.mk _ (MFSet.singularFace q.out V) := by
  conv_lhs => rw [← Quotient.out_eq q]
  exact plShiftFace_mk _ V

/-- The face of a class `q` of maps from the standard simplex at the greatest set of vertices is
`q`, as a pair with its dimension. -/
theorem plShiftFace_top (n : ULift.{0} ℕ) (q : Quotient (plShiftSetoid E n.down)) :
    (⟨MFSet.simplicial.faceIdx n ⊤, plShiftFace q ⊤⟩ :
        Σ n : ULift.{0} ℕ, Quotient (plShiftSetoid E n.down)) = ⟨n, q⟩ := by
  induction q using Quotient.inductionOn with
  -- The faces of classes are the classes of the faces in `MFSet.singular E`, by definition
  -- (`plShiftFace_mk`, `MFSet.singular_faceIdx`).
  | h g =>
    exact congrArg (fun i : (MFSet.singular E).ι =>
      (⟨i.1, Quotient.mk _ i.2⟩ : Σ n : ULift.{0} ℕ, Quotient (plShiftSetoid E n.down)))
      ((MFSet.singular E).faceIdx_top ⟨n, g⟩)

/-- The face, at the image of a set `t` of vertices of the face at `s`, of the face at `s` of a
class `q` of maps from the standard simplex is the face of `q` at `t.val`, as a pair with its
dimension. -/
theorem plShiftFace_plShiftFace (n : ULift.{0} ℕ) (q : Quotient (plShiftSetoid E n.down))
    (s : (simplex.{0} n.down).Idx) (t : ((simplex.{0} n.down).face s).Idx) :
    (⟨MFSet.simplicial.faceIdx (MFSet.simplicial.faceIdx n s)
        ((MFSet.simplicial.faceIso n s).idxIso t),
      plShiftFace (plShiftFace q s) ((simplexFaceIso n.down s).idxIso t)⟩ :
        Σ n : ULift.{0} ℕ, Quotient (plShiftSetoid E n.down)) =
      ⟨MFSet.simplicial.faceIdx n t.val, plShiftFace q t.val⟩ := by
  induction q using Quotient.inductionOn with
  -- As in `plShiftFace_top`, from the axiom of `MFSet.singular E`.
  | h g =>
    exact congrArg (fun i : (MFSet.singular E).ι =>
      (⟨i.1, Quotient.mk _ i.2⟩ : Σ n : ULift.{0} ℕ, Quotient (plShiftSetoid E n.down)))
      ((MFSet.singular E).faceIdx_faceIdx ⟨n, g⟩ s t)

end Setoid

variable {E : Type} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
  (hE : HasPrincipalOrbitBundle Circle E)

omit [ContinuousSMul Circle E] in
/-- At every face of the class `q` of a continuous map from the standard `n`-simplex to `E`, the
chosen representative of `q` is a piecewise-linear shift of the chosen representative of the
face `CircleMFSet.plShiftFace q V`, read through `PLCell.simplexFaceIso n V`. -/
theorem exists_isPLMap_smul_out_plShiftFace {n : ℕ} (q : Quotient (plShiftSetoid E n))
    (V : (simplex.{0} n).Idx) :
    ∃ c : (simplex.{0} n).face V → AddCircle (1 : ℝ),
      ((simplex.{0} n).face V).triangulation.IsPLMap addCircle c ∧
        ∀ x, (c x).toCircle • (plShiftFace q V).out (simplexFaceIso n V x) = q.out x.val := by
  obtain ⟨p, hp, h⟩ := plShiftSetoid_mk_eq_mk_iff.1
    ((Quotient.out_eq (plShiftFace q V)).trans (plShiftFace_eq_mk_out q V))
  exact ⟨fun x => p (simplexFaceIso n V x), hp.comp (Iso.isPLMap _), fun x => by
    rw [h, MFSet.singularFace_apply, IsIso.hom_inv_id_apply]⟩

/-- The **circle MF-set of lifted simplices up to piecewise-linear shifts** of a space `E` with a
jointly continuous action of `Circle` whose orbit projection is a principal `Circle`-bundle: its
indices are the pairs of a natural number `n` and a class of continuous maps from the standard
`n`-simplex to `E` up to piecewise-linear shifts (`CircleMFSet.plShiftSetoid`); the cell of
`(n, q)` is the standard `n`-simplex, and its face at a nonempty set `V` of vertices is
`(V.card - 1, CircleMFSet.plShiftFace q V)`, identified with the cell of its index through
`PLCell.simplexFaceIso n V`, as in `MFSet.simplicial`. Its space is `E`, its map at `(n, q)` is
the chosen representative of `q`, and its face shifts are the piecewise-linear shifts between
these representatives (`CircleMFSet.exists_isPLMap_smul_out_plShiftFace`). -/
@[expose, implicit_reducible]
def simplicialPL : CircleMFSet.{0} where
  base :=
    { ι := Σ n : ULift.{0} ℕ, Quotient (plShiftSetoid E n.down)
      cell i := MFSet.simplicial.cell i.1
      faceIdx i V := ⟨MFSet.simplicial.faceIdx i.1 V, plShiftFace i.2 V⟩
      faceIso i V := MFSet.simplicial.faceIso i.1 V
      faceIdx_top i := plShiftFace_top i.1 i.2
      faceIso_top i := MFSet.simplicial.faceIso_top i.1
      faceIdx_faceIdx i s t := plShiftFace_plShiftFace i.1 i.2 s t
      faceIso_faceIso i s t := MFSet.simplicial.faceIso_faceIso i.1 s t }
  space := E
  hasPrincipalOrbitBundle := hE
  map i := i.2.out
  faceShift i s := (exists_isPLMap_smul_out_plShiftFace i.2 s).choose
  isPLMap_faceShift i s := (exists_isPLMap_smul_out_plShiftFace i.2 s).choose_spec.1
  smul_map_faceIso i s := (exists_isPLMap_smul_out_plShiftFace i.2 s).choose_spec.2

/-- The space of the circle MF-set of lifted simplices up to piecewise-linear shifts is `E`. -/
@[simp]
theorem simplicialPL_space : (simplicialPL hE).space = E :=
  (rfl)

/-- The indices of the circle MF-set of lifted simplices up to piecewise-linear shifts are the
pairs of a natural number `n` and a class of continuous maps from the standard `n`-simplex to `E`
up to piecewise-linear shifts. -/
@[simp]
theorem simplicialPL_ι :
    (simplicialPL hE).base.ι = Σ n : ULift.{0} ℕ, Quotient (plShiftSetoid E n.down) :=
  (rfl)

/-- The cell of an index `(n, q)` of the circle MF-set of lifted simplices up to
piecewise-linear shifts is the standard `n`-simplex. -/
@[simp]
theorem simplicialPL_cell (i : (simplicialPL hE).base.ι) :
    (simplicialPL hE).base.cell i = simplex.{0} i.1.down :=
  (rfl)

/-- The face of an index `(n, q)` of the circle MF-set of lifted simplices up to
piecewise-linear shifts at a nonempty set `V` of vertices has the index
`(V.card - 1, CircleMFSet.plShiftFace q V)`. -/
@[simp]
theorem simplicialPL_faceIdx (i : (simplicialPL hE).base.ι)
    (V : ((simplicialPL hE).base.cell i).Idx) :
    (simplicialPL hE).base.faceIdx i V = ⟨⟨V.val.card - 1⟩, plShiftFace i.2 V⟩ :=
  (rfl)

/-- In the circle MF-set of lifted simplices up to piecewise-linear shifts, the face of the cell
of `(n, q)` at a nonempty set `V` of vertices is identified with the standard simplex of
dimension `V.card - 1` by `PLCell.simplexFaceIso n V`. -/
@[simp]
theorem simplicialPL_faceIso (i : (simplicialPL hE).base.ι)
    (V : ((simplicialPL hE).base.cell i).Idx) :
    (simplicialPL hE).base.faceIso i V = simplexFaceIso i.1.down V :=
  (rfl)

/-- The map of the circle MF-set of lifted simplices up to piecewise-linear shifts at `(n, q)` is
the chosen representative of the class `q`. -/
@[simp]
theorem simplicialPL_map (i : (simplicialPL hE).base.ι) : (simplicialPL hE).map i = i.2.out :=
  (rfl)

/-- The map of the circle MF-set of lifted simplices up to piecewise-linear shifts at the class
of a continuous map `g` from the standard `n`-simplex to `E` is a piecewise-linear shift of
`g`. -/
theorem exists_isPLMap_smul_eq_simplicialPL_map {n : ℕ} (g : C(simplex.{0} n, E)) :
    ∃ p : simplex.{0} n → AddCircle (1 : ℝ),
      (simplex.{0} n).triangulation.IsPLMap addCircle p ∧
        ∀ x, (p x).toCircle • g x = (simplicialPL hE).map ⟨⟨n⟩, Quotient.mk _ g⟩ x :=
  exists_isPLMap_smul_eq_out g

/-- The cells of the circle MF-set of lifted simplices up to piecewise-linear shifts are
collared, since they are those of the standard simplicial MF-set
(`MFSet.hasCollaredCells_simplicial`). -/
theorem hasCollaredCells_simplicialPL_base : (simplicialPL hE).base.HasCollaredCells :=
  MFSet.hasCollaredCells_iff.2 fun i => by
  rw [simplicialPL_cell, ← MFSet.simplicial_cell]
  exact MFSet.hasCollaredCells_iff.1 MFSet.hasCollaredCells_simplicial i.1

end SymplecticGeometry.CircleMFSet

end
