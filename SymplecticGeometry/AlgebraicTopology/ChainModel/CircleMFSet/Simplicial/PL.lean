/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Simplicial.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Collared
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Singular
import SymplecticGeometry.CategoryTheory.ConcreteCategory.EqToHom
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

This is the circle MF-set of step 3 of the route to `CircleMFSet.IsSaturated.homologyIso` in
`design/circle-implicit-atlases.md`. Pardon's proof of [Pardon2016, Lemma 8.7.10] uses
piecewise-linear simplices; here the maps to `E` are continuous, and only the shifts between them
along faces are piecewise linear.

The morphism `SymplecticGeometry.CircleMFSet.simplicialToSimplicialPL hE` from the standard
simplicial circle MF-set `SymplecticGeometry.CircleMFSet.simplicial hE` sends a singular simplex
`(n, f)` of `E ⧸ Circle` to the class of its lift `SymplecticGeometry.CircleMFSet.simplicialLift`,
with identity isomorphisms of cells, as `SymplecticGeometry.MFSet.singularToSimplicial` has, and
the identity of `E` as map of spaces. It is injective on indices, since a class determines the
image of its maps in `E ⧸ Circle`.

## Main definitions

* `SymplecticGeometry.CircleMFSet.plShiftSetoid`: equality up to a piecewise-linear shift of
  continuous maps from a standard simplex to `E`.
* `SymplecticGeometry.CircleMFSet.plShiftFace`: the face of a class at a set of vertices.
* `SymplecticGeometry.CircleMFSet.simplicialPL`: the circle MF-set of lifted simplices up to
  piecewise-linear shifts.
* `SymplecticGeometry.CircleMFSet.simplicialToSimplicialPL`: the morphism from the standard
  simplicial circle MF-set, with its morphism of bases
  `SymplecticGeometry.CircleMFSet.simplicialToSimplicialPLBase`.
* `SymplecticGeometry.CircleMFSet.simplicialPLBaseToSimplicial`: the morphism from its MF-set of
  bases to the standard simplicial MF-set that forgets the class.
* `SymplecticGeometry.CircleMFSet.plShiftMap`, `SymplecticGeometry.CircleMFSet.simplicialPLMap`:
  the image of a class under a continuous equivariant map `φ : E → F`, and the morphism
  `simplicialPL hE ⟶ simplicialPL hF` that it induces, with map of spaces `φ`.

## Main results

* `SymplecticGeometry.CircleMFSet.sigma_mk_plShiftSetoid_eq_of_smul`: maps from standard simplices
  of equal dimensions that differ by a piecewise-linear shift give the same index, and
  `SymplecticGeometry.CircleMFSet.out_eqToHom_of_sigma_mk_eq`: equal indices have the same chosen
  representatives.

* `SymplecticGeometry.CircleMFSet.plShiftFace_top`,
  `SymplecticGeometry.CircleMFSet.plShiftFace_plShiftFace`: the face of a class at the greatest
  set of vertices, and the faces of faces.
* `SymplecticGeometry.CircleMFSet.exists_isPLMap_smul_out_plShiftFace_simplexFaceIso`,
  `SymplecticGeometry.CircleMFSet.exists_isPLMap_smul_out_of_plShiftFace_eq`: on a face of a face
  of the simplex, the chosen representative of a class is a piecewise-linear shift of that of its
  face there; so two classes on faces with the same face at a common face have representatives
  that differ by a piecewise-linear shift on it.
* `SymplecticGeometry.CircleMFSet.sigma_mk_plShiftFace_eq_of_isPLMap_smul_out`,
  `SymplecticGeometry.CircleMFSet.sigma_mk_plShiftFace_eq_of_le`: conversely, such
  representatives give the same face at the common face; so two classes on faces with the same
  face at a common face have the same face at every smaller face.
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
* `SymplecticGeometry.CircleMFSet.simplicialToSimplicialPL_spaceMap`,
  `SymplecticGeometry.CircleMFSet.simplicialToSimplicialPLBase_map`,
  `SymplecticGeometry.CircleMFSet.simplicialToSimplicialPLBase_iso`: the map of spaces of
  `simplicialToSimplicialPL hE` is the identity, its map on indices sends `(n, f)` to the class of
  the lift of `f`, and its isomorphisms of cells are identities.
* `SymplecticGeometry.CircleMFSet.injective_simplicialToSimplicialPL_base_map`: it is injective
  on indices.
* `SymplecticGeometry.CircleMFSet.simplicialToSimplicialPLBase_comp_simplicialPLBaseToSimplicial`:
  followed by the morphism that forgets the class, its morphism of bases is
  `SymplecticGeometry.MFSet.singularToSimplicial`.
* `SymplecticGeometry.CircleMFSet.simplicialPLMap_id`,
  `SymplecticGeometry.CircleMFSet.simplicialPLMap_comp`: the induced morphisms are functorial.
* `SymplecticGeometry.CircleMFSet.injective_simplicialPLMap_base_map`: the morphism induced by an
  injective map is injective on indices.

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

/-- Two continuous maps from standard simplices of equal dimensions `n = m` to `E` give the same
pair of a dimension and a class up to piecewise-linear shifts when the second, read on the first
simplex through `eqToHom`, is a piecewise-linear shift of the first. -/
theorem sigma_mk_plShiftSetoid_eq_of_smul {n m : ℕ} (h : n = m) {g : C(simplex.{0} n, E)}
    {g' : C(simplex.{0} m, E)} {p : simplex.{0} n → AddCircle (1 : ℝ)}
    (hp : (simplex.{0} n).triangulation.IsPLMap addCircle p)
    (hg : ∀ x, (p x).toCircle • g x = g' (eqToHom (congrArg simplex h) x)) :
    (⟨⟨n⟩, Quotient.mk _ g⟩ : Σ n : ULift.{0} ℕ, Quotient (plShiftSetoid E n.down)) =
      ⟨⟨m⟩, Quotient.mk _ g'⟩ := by
  subst h
  refine congrArg (Sigma.mk _) (plShiftSetoid_mk_eq_mk_iff.2 ⟨p, hp, fun x => ?_⟩)
  rw [hg x, eqToHom_refl, id_apply]

/-- Equal pairs of a dimension and a class up to piecewise-linear shifts have the same chosen
representatives, read through the cast `eqToHom` of standard simplices of equal dimensions. This
is a converse of `CircleMFSet.sigma_mk_plShiftSetoid_eq_of_smul`. -/
theorem out_eqToHom_of_sigma_mk_eq {n m : ℕ} {q : Quotient (plShiftSetoid E n)}
    {q' : Quotient (plShiftSetoid E m)}
    (h : (⟨⟨n⟩, q⟩ : Σ n : ULift.{0} ℕ, Quotient (plShiftSetoid E n.down)) = ⟨⟨m⟩, q'⟩)
    (hnm : n = m) (y : simplex.{0} n) : q'.out (eqToHom (congrArg simplex hnm) y) = q.out y := by
  subst hnm
  obtain rfl := eq_of_heq (Sigma.mk.inj h).2
  rw [eqToHom_refl, id_apply]

/-- The chosen representative of the class of `g` for `CircleMFSet.plShiftSetoid` is a
piecewise-linear shift of `g`. -/
theorem exists_isPLMap_smul_eq_out {n : ℕ} (g : C(simplex.{0} n, E)) :
    ∃ p : simplex.{0} n → AddCircle (1 : ℝ),
      (simplex.{0} n).triangulation.IsPLMap addCircle p ∧
        ∀ x, (p x).toCircle • g x = (Quotient.mk (plShiftSetoid E n) g).out x :=
  plShiftSetoid_mk_eq_mk_iff.1 (Quotient.out_eq _).symm

/-- A continuous map `g` from the standard simplex to `E` is a piecewise-linear shift of the
chosen representative of its class for `CircleMFSet.plShiftSetoid`. -/
theorem exists_isPLMap_smul_out_eq {n : ℕ} (g : C(simplex.{0} n, E)) :
    ∃ p : simplex.{0} n → AddCircle (1 : ℝ),
      (simplex.{0} n).triangulation.IsPLMap addCircle p ∧
        ∀ x, (p x).toCircle • (Quotient.mk (plShiftSetoid E n) g).out x = g x :=
  plShiftSetoid_mk_eq_mk_iff.1 (Quotient.out_eq _)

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

/-- Two continuous maps from the standard simplex to `E` with the same class for
`CircleMFSet.plShiftSetoid` have the same image in the orbit space `E ⧸ Circle` at every point,
since a piecewise-linear shift moves each point within its orbit. -/
theorem mk_apply_eq_of_plShiftSetoid_mk_eq_mk {n : ℕ} {g g' : C(simplex.{0} n, E)}
    (h : Quotient.mk (plShiftSetoid E n) g = Quotient.mk _ g') (x : simplex.{0} n) :
    (Quotient.mk _ (g x) : MulAction.orbitRel.Quotient Circle E) = Quotient.mk _ (g' x) := by
  obtain ⟨p, -, hp⟩ := plShiftSetoid_mk_eq_mk_iff.1 h
  rw [← hp x]
  exact MulAction.orbitRel.Quotient.quotient_smul_eq.symm

/-- A class whose dimension is `d` as a pair with its dimension is a class of dimension `d`. -/
theorem exists_sigma_mk_plShiftSetoid_eq {d : ℕ}
    (s : Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid E m.down))
    (h : s.1.down = d) :
    ∃ c : Quotient (plShiftSetoid E d),
      (⟨⟨d⟩, c⟩ : Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid E m.down)) = s := by
  obtain ⟨⟨m⟩, c⟩ := s
  subst h
  exact ⟨c, rfl⟩

/-- Equal classes, as pairs with their dimension, have equal faces opposite to vertices of equal
values. -/
theorem sigma_mk_plShiftFace_eq_of_sigma_mk_eq
    {d d' : ℕ} {c : Quotient (plShiftSetoid E d)}
    {c' : Quotient (plShiftSetoid E d')}
    (h : (⟨⟨d⟩, c⟩ : Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid E m.down)) = ⟨⟨d'⟩, c'⟩)
    {W : (simplex.{0} d).Idx} {W' : (simplex.{0} d').Idx} {w : Fin (d + 1)} {w' : Fin (d' + 1)}
    (hW : W.val = Finset.univ.erase ⟨w⟩) (hW' : W'.val = Finset.univ.erase ⟨w'⟩)
    (hw : (w : ℕ) = w') :
    (⟨⟨_⟩, plShiftFace c W⟩ : Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid E m.down)) =
      ⟨⟨_⟩, plShiftFace c' W'⟩ := by
  obtain rfl : d = d' := congrArg (fun s => s.1.down) h
  obtain rfl := eq_of_heq (Sigma.mk.inj h).2
  obtain rfl := Fin.ext hw
  obtain rfl := Subtype.ext (hW.trans hW'.symm)
  rfl

/-- For vertices `a` and `a' = a.succAbove b` of the standard `(m + 2)`-simplex with
`a = a'.succAbove b'`, the face opposite to `b` of the face of a class `q` opposite to `a` and
the face opposite to `b'` of the face of `q` opposite to `a'` agree, as pairs with their dimension:
both are the face of `q` opposite to `a` and `a'`. -/
theorem sigma_mk_plShiftFace_plShiftFace_simplexFacet_eq_of_succAbove_eq {m : ℕ}
    (q : Quotient (plShiftSetoid E (m + 2))) {a a' : Fin (m + 3)} {b b' : Fin (m + 2)}
    (hb : a.succAbove b = a') (hb' : a'.succAbove b' = a)
    {W : (simplex.{0} ((simplexFacet a).val.card - 1)).Idx}
    {W' : (simplex.{0} ((simplexFacet a').val.card - 1)).Idx}
    (hW : W.val = Finset.univ.erase ⟨Fin.cast (congrArg (· + 1)
      (card_simplexFacet_sub_one a).symm) b⟩)
    (hW' : W'.val = Finset.univ.erase ⟨Fin.cast (congrArg (· + 1)
      (card_simplexFacet_sub_one a').symm) b'⟩) :
    (⟨⟨_⟩, plShiftFace (plShiftFace q (simplexFacet a)) W⟩ :
        Σ n : ULift.{0} ℕ, Quotient (plShiftSetoid E n.down)) =
      ⟨⟨_⟩, plShiftFace (plShiftFace q (simplexFacet a')) W'⟩ := by
  have hab : a ≠ a' := fun h => (Fin.succAbove_ne a b) (hb.trans h.symm)
  have hne : ((Finset.univ.erase (⟨a⟩ : ULift.{0} (Fin (m + 3)))).erase ⟨a'⟩).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.2
      ⟨fun h => hab (congrArg ULift.down h).symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  let V : (simplex.{0} (m + 2)).Idx := ⟨_, hne⟩
  have hi : V ≤ simplexFacet a := by
    rw [simplexFacet_def, le_stdSimplexFacet_iff]
    exact fun h => Finset.notMem_erase _ _ (Finset.mem_of_mem_erase h)
  have hi' : V ≤ simplexFacet a' := by
    rw [simplexFacet_def, le_stdSimplexFacet_iff]
    exact Finset.notMem_erase _ _
  obtain rfl : W = (simplexFaceIso (m + 2) (simplexFacet a)).idxIso ⟨V, hi⟩ :=
    Subtype.ext (hW.trans (coe_simplexFaceIso_simplexFacet_idxIso_apply_of_coe_eq a b ⟨V, hi⟩
      (by rw [hb])).symm)
  obtain rfl : W' = (simplexFaceIso (m + 2) (simplexFacet a')).idxIso ⟨V, hi'⟩ :=
    Subtype.ext (hW'.trans (coe_simplexFaceIso_simplexFacet_idxIso_apply_of_coe_eq a' b'
      ⟨V, hi'⟩ (by rw [hb']; exact Finset.erase_right_comm)).symm)
  exact (plShiftFace_plShiftFace ⟨m + 2⟩ q (simplexFacet a) ⟨V, hi⟩ :).trans
    (plShiftFace_plShiftFace ⟨m + 2⟩ q (simplexFacet a') ⟨V, hi'⟩).symm


section Map

variable {F : Type} [TopologicalSpace F] [MulAction Circle F]

/-- The **image of a class** of continuous maps from the standard `n`-simplex to `E`, up to
piecewise-linear shifts, under a continuous equivariant map `φ : E → F`: the class of `φ ∘ g`
for a representative `g`. It does not depend on the representative, since `φ` carries a
piecewise-linear shift of `g` to the same shift of `φ ∘ g`. -/
def plShiftMap (φ : C(E, F)) (hφ : ∀ (c : Circle) x, φ (c • x) = c • φ x) {n : ℕ}
    (q : Quotient (plShiftSetoid E n)) : Quotient (plShiftSetoid F n) :=
  Quotient.map φ.comp
    (by
      rintro _ _ ⟨p, hp, h⟩
      exact ⟨p, hp, fun x => by rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ← hφ, h]⟩)
    q

variable (φ : C(E, F)) (hφ : ∀ (c : Circle) x, φ (c • x) = c • φ x)

/-- The image under `φ` of the class of `g` is the class of `φ ∘ g`. -/
@[simp]
theorem plShiftMap_mk {n : ℕ} (g : C(simplex.{0} n, E)) :
    plShiftMap φ hφ (Quotient.mk _ g) = Quotient.mk _ (φ.comp g) :=
  (rfl)

/-- The image under `φ` of a class `q` is the class of `φ` composed with the chosen
representative of `q`. -/
theorem plShiftMap_eq_mk_out {n : ℕ} (q : Quotient (plShiftSetoid E n)) :
    plShiftMap φ hφ q = Quotient.mk _ (φ.comp q.out) := by
  conv_lhs => rw [← Quotient.out_eq q]
  exact plShiftMap_mk φ hφ _

/-- The image of a class under the identity is the class itself. -/
@[simp]
theorem plShiftMap_id {n : ℕ} (q : Quotient (plShiftSetoid E n)) :
    plShiftMap (ContinuousMap.id E) (fun _ _ => by simp) q = q := by
  induction q using Quotient.inductionOn with
  | h g => rfl

/-- The image of a class under a composite of continuous equivariant maps is its image under the
first map, then under the second. -/
theorem plShiftMap_plShiftMap {G : Type} [TopologicalSpace G] [MulAction Circle G]
    (ψ : C(F, G)) (hψ : ∀ (c : Circle) x, ψ (c • x) = c • ψ x) {n : ℕ}
    (q : Quotient (plShiftSetoid E n)) :
    plShiftMap ψ hψ (plShiftMap φ hφ q) =
      plShiftMap (ψ.comp φ) (fun c x => by rw [ContinuousMap.comp_apply, hφ, hψ]; rfl) q := by
  induction q using Quotient.inductionOn with
  | h g => rfl

/-- The image under `φ` of the face of a class at `V` is the face at `V` of the image of the
class. -/
theorem plShiftFace_plShiftMap {n : ℕ} (q : Quotient (plShiftSetoid E n))
    (V : (simplex.{0} n).Idx) :
    plShiftFace (plShiftMap φ hφ q) V = plShiftMap φ hφ (plShiftFace q V) := by
  induction q using Quotient.inductionOn with
  | h g =>
    rw [plShiftMap_mk, plShiftFace_mk, plShiftFace_mk, plShiftMap_mk]
    exact congrArg (Quotient.mk _) (ContinuousMap.ext fun x => by
      rw [MFSet.singularFace_apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
        MFSet.singularFace_apply])

/-- If `φ` is injective, so is the image of classes under `φ`: a piecewise-linear shift that
carries `φ ∘ g` to `φ ∘ g'` carries `g` to `g'`. -/
theorem plShiftMap_injective (hinj : Function.Injective φ) {n : ℕ} :
    Function.Injective (plShiftMap (n := n) φ hφ) := by
  intro q q' h
  induction q using Quotient.inductionOn with
  | h g =>
  induction q' using Quotient.inductionOn with
  | h g' =>
  obtain ⟨p, hp, hpg⟩ := plShiftSetoid_mk_eq_mk_iff.1 h
  exact plShiftSetoid_mk_eq_mk_iff.2 ⟨p, hp, fun x => hinj <| by
    rw [hφ]
    exact hpg x⟩

/-- The chosen representative of the image under `φ` of a class `q` is carried to `φ` composed
with the chosen representative of `q` by a piecewise-linear shift. -/
theorem exists_isPLMap_smul_out_plShiftMap {n : ℕ} (q : Quotient (plShiftSetoid E n)) :
    ∃ p : simplex.{0} n → AddCircle (1 : ℝ),
      (simplex.{0} n).triangulation.IsPLMap addCircle p ∧
        ∀ x, (p x).toCircle • (plShiftMap φ hφ q).out x = φ (q.out x) := by
  rw [plShiftMap_eq_mk_out]
  exact exists_isPLMap_smul_out_eq _

end Map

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

omit [ContinuousSMul Circle E] in
/-- Let `q` be a class of maps from the standard simplex of the face at `V` of the standard
`n`-simplex, and `W ≤ V`. On the face at `W` of the simplex, the chosen representative of `q`,
read through `PLCell.simplexFaceIso n V`, is a piecewise-linear shift of the chosen
representative of the face of `q` at the image of `W` under that identification, read through
`PLCell.simplexFaceIso n W` and the cast `eqToHom` of standard simplices of equal dimensions. -/
theorem exists_isPLMap_smul_out_plShiftFace_simplexFaceIso {n : ℕ} {V W : (simplex.{0} n).Idx}
    (hWV : W ≤ V) (q : Quotient (plShiftSetoid E (V.val.card - 1))) :
    ∃ k : (simplex.{0} n).face W → AddCircle (1 : ℝ),
      ((simplex.{0} n).face W).triangulation.IsPLMap addCircle k ∧
        ∀ x, (k x).toCircle • (plShiftFace q ((simplexFaceIso n V).idxIso ⟨W, hWV⟩)).out
            (eqToHom (congrArg simplex
              (congrArg (· - 1) (card_coe_simplexFaceIso_idxIso_apply V ⟨W, hWV⟩))).symm
              (simplexFaceIso n W x)) =
          q.out (simplexFaceIso n V ⟨x.val, x.property.trans hWV⟩) := by
  let t : ((simplex.{0} n).face V).Idx := ⟨W, hWV⟩
  obtain ⟨c, hc, hcq⟩ := exists_isPLMap_smul_out_plShiftFace q ((simplexFaceIso n V).idxIso t)
  let ψ := simplexFaceFaceIso V t
  refine ⟨fun x => c (ψ x), hc.comp (Iso.isPLMap ψ), fun x => ?_⟩
  have hz := inv_faceFaceIso_apply_coe_coe _ V t x
  have hx := MFSet.simplicial.{0}.faceIso_faceIso_apply_of_eq (i := ⟨n⟩) (s := V) (t := t)
    (inv ((simplex.{0} n).faceFaceIso V t) x) rfl rfl (MFSet.simplicial.faceIdx_faceIdx _ V t)
    (ψ x) (by rw [simplexFaceFaceIso_apply_coe]; exact congrArg _ (Subtype.ext hz.symm)) x
    hz.symm
  dsimp only [MFSet.simplicial] at hx
  rw [← hx, eqToHom_symm_eqToHom_apply, hcq,
    simplexFaceFaceIso_apply_coe]

omit [ContinuousSMul Circle E] in
/-- Let `q` and `q'` be classes of maps from the standard simplices of the faces at `V` and `V'`
of the standard `n`-simplex, whose faces at a common face `W` of the two are the same, as pairs
of a dimension and a class. Then on the face at `W` of the simplex, the chosen representative of
`q'`, read through `PLCell.simplexFaceIso n V'`, is a piecewise-linear shift of that of `q`, read
through `PLCell.simplexFaceIso n V`. -/
theorem exists_isPLMap_smul_out_of_plShiftFace_eq {n : ℕ} {V V' W : (simplex.{0} n).Idx}
    (hV : W ≤ V) (hV' : W ≤ V') (q : Quotient (plShiftSetoid E (V.val.card - 1)))
    (q' : Quotient (plShiftSetoid E (V'.val.card - 1)))
    (h : (⟨⟨_⟩, plShiftFace q ((simplexFaceIso n V).idxIso ⟨W, hV⟩)⟩ :
        Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid E m.down)) =
      ⟨⟨_⟩, plShiftFace q' ((simplexFaceIso n V').idxIso ⟨W, hV'⟩)⟩) :
    ∃ k : (simplex.{0} n).face W → AddCircle (1 : ℝ),
      ((simplex.{0} n).face W).triangulation.IsPLMap addCircle k ∧
        ∀ x, (k x).toCircle • q.out (simplexFaceIso n V ⟨x.val, x.property.trans hV⟩) =
          q'.out (simplexFaceIso n V' ⟨x.val, x.property.trans hV'⟩) := by
  obtain ⟨k, hk, hkq⟩ := exists_isPLMap_smul_out_plShiftFace_simplexFaceIso hV q
  obtain ⟨k', hk', hkq'⟩ := exists_isPLMap_smul_out_plShiftFace_simplexFaceIso hV' q'
  refine ⟨fun x => k' x - k x, hk'.addCircle_sub hk, fun x => ?_⟩
  rw [← hkq x, ← hkq' x, smul_smul, ← AddCircle.toCircle_add, sub_add_cancel,
    ← out_eqToHom_of_sigma_mk_eq h (congrArg (fun i => i.1.down) h),
    eqToHom_eqToHom_apply]

omit [ContinuousSMul Circle E] in
/-- Let `q` and `q'` be classes of maps from the standard simplices of the faces at `V` and `V'`
of the standard `n`-simplex, and `W` a common face of the two. If on the face at `W` of the
simplex the chosen representative of `q'`, read through `PLCell.simplexFaceIso n V'`, is a
piecewise-linear shift of that of `q`, read through `PLCell.simplexFaceIso n V`, then the faces
of `q` and `q'` at `W` are the same, as pairs of a dimension and a class. This is the converse of
`CircleMFSet.exists_isPLMap_smul_out_of_plShiftFace_eq`. -/
theorem sigma_mk_plShiftFace_eq_of_isPLMap_smul_out {n : ℕ} {V V' W : (simplex.{0} n).Idx}
    (hV : W ≤ V) (hV' : W ≤ V') (q : Quotient (plShiftSetoid E (V.val.card - 1)))
    (q' : Quotient (plShiftSetoid E (V'.val.card - 1)))
    {k : (simplex.{0} n).face W → AddCircle (1 : ℝ)}
    (hk : ((simplex.{0} n).face W).triangulation.IsPLMap addCircle k)
    (hkq : ∀ x, (k x).toCircle • q.out (simplexFaceIso n V ⟨x.val, x.property.trans hV⟩) =
      q'.out (simplexFaceIso n V' ⟨x.val, x.property.trans hV'⟩)) :
    (⟨⟨_⟩, plShiftFace q ((simplexFaceIso n V).idxIso ⟨W, hV⟩)⟩ :
        Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid E m.down)) =
      ⟨⟨_⟩, plShiftFace q' ((simplexFaceIso n V').idxIso ⟨W, hV'⟩)⟩ := by
  obtain ⟨k₁, hk₁, hkq₁⟩ := exists_isPLMap_smul_out_plShiftFace_simplexFaceIso hV q
  obtain ⟨k₂, hk₂, hkq₂⟩ := exists_isPLMap_smul_out_plShiftFace_simplexFaceIso hV' q'
  have h₁ := congrArg (· - 1) (card_coe_simplexFaceIso_idxIso_apply V ⟨W, hV⟩)
  have h₂ := congrArg (· - 1) (card_coe_simplexFaceIso_idxIso_apply V' ⟨W, hV'⟩)
  -- A point of the standard simplex of the face of `q` at `W`, read on the face at `W`.
  let ψ := eqToHom (congrArg simplex h₁) ≫ inv (simplexFaceIso n W)
  have hψ (y) : simplexFaceIso n W (ψ y) = eqToHom (congrArg simplex h₁) y := by
    rw [CategoryTheory.comp_apply, IsIso.inv_hom_id_apply]
  rw [← Quotient.out_eq (plShiftFace q _), ← Quotient.out_eq (plShiftFace q' _)]
  refine sigma_mk_plShiftSetoid_eq_of_smul (h₁.trans h₂.symm)
    (p := fun y => k₁ (ψ y) + k (ψ y) - k₂ (ψ y))
    (((hk₁.addCircle_add hk).addCircle_sub hk₂).comp (Iso.isPLMap ψ)) fun y => ?_
  have hy := hkq₂ (ψ y)
  rw [← hkq (ψ y), ← hkq₁ (ψ y), smul_smul, hψ] at hy
  simp only [eqToHom_eqToHom_apply, eqToHom_refl, id_apply] at hy
  rw [← smul_left_cancel_iff ((k₂ (ψ y)).toCircle), hy, smul_smul, ← AddCircle.toCircle_add,
    ← AddCircle.toCircle_add]
  congr 2
  abel

omit [ContinuousSMul Circle E] in
/-- Let `q` and `q'` be classes of maps from the standard simplices of the faces at `V` and `V'`
of the standard `n`-simplex, whose faces at a common face `U` of the two are the same, as pairs
of a dimension and a class. Then their faces at every face `W ≤ U` are the same too. -/
theorem sigma_mk_plShiftFace_eq_of_le {n : ℕ} {V V' U W : (simplex.{0} n).Idx}
    (hV : U ≤ V) (hV' : U ≤ V') (hWU : W ≤ U) (q : Quotient (plShiftSetoid E (V.val.card - 1)))
    (q' : Quotient (plShiftSetoid E (V'.val.card - 1)))
    (h : (⟨⟨_⟩, plShiftFace q ((simplexFaceIso n V).idxIso ⟨U, hV⟩)⟩ :
        Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid E m.down)) =
      ⟨⟨_⟩, plShiftFace q' ((simplexFaceIso n V').idxIso ⟨U, hV'⟩)⟩) :
    (⟨⟨_⟩, plShiftFace q ((simplexFaceIso n V).idxIso ⟨W, hWU.trans hV⟩)⟩ :
        Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid E m.down)) =
      ⟨⟨_⟩, plShiftFace q' ((simplexFaceIso n V').idxIso ⟨W, hWU.trans hV'⟩)⟩ := by
  obtain ⟨k, hk, hkq⟩ := exists_isPLMap_smul_out_of_plShiftFace_eq hV hV' q q' h
  -- The shift on the face at `U`, restricted to the face at `W`.
  let ψ := inv ((simplex.{0} n).faceFaceIso U ⟨W, hWU⟩)
  exact sigma_mk_plShiftFace_eq_of_isPLMap_smul_out _ _ q q'
    (hk.comp (isPLMap_face_val.comp (Iso.isPLMap ψ))) fun x => by
      have hx : (ψ x).val = ⟨x.val, x.property.trans hWU⟩ :=
        Subtype.ext (inv_faceFaceIso_apply_coe_coe (simplex.{0} n) U ⟨W, hWU⟩ x)
      exact (congrArg (fun z => (k z).toCircle • _) hx).trans (hkq _)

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

/-! ### The morphism of bases to the standard simplicial MF-set -/

/-- The **morphism from the MF-set of bases of `CircleMFSet.simplicialPL hE` to the standard
simplicial MF-set** that forgets the class: it sends `(n, q)` to `n`, with the identity
isomorphism of the cell `PLCell.simplex n`, as `MFSet.singularToSimplicial` does for singular
simplices. -/
@[expose]
def simplicialPLBaseToSimplicial : (simplicialPL hE).base ⟶ MFSet.simplicial.{0} where
  map i := i.1
  iso i := 𝟙 ((simplicialPL hE).base.cell i)
  map_faceIdx i s := by simp
  faceIso_comp_iso i s := by simp [PLCell.Iso.face_id]

/-- `CircleMFSet.simplicialPLBaseToSimplicial` sends `(n, q)` to `n`. -/
@[simp]
theorem simplicialPLBaseToSimplicial_map (i : (simplicialPL hE).base.ι) :
    (simplicialPLBaseToSimplicial hE).map i = i.1 :=
  (rfl)

/-- The isomorphisms of cells of `CircleMFSet.simplicialPLBaseToSimplicial` are identities. -/
@[simp]
theorem simplicialPLBaseToSimplicial_iso (i : (simplicialPL hE).base.ι) :
    (simplicialPLBaseToSimplicial hE).iso i = 𝟙 (simplex.{0} i.1.down) :=
  (rfl)

/-! ### The morphism from the standard simplicial circle MF-set -/

/-- At each set `V` of vertices, including the greatest one, the class of the lift of the face
`MFSet.singularFace f V` of a singular simplex `f` of `E ⧸ Circle` is the face at `V` of the class
of the lift of `f`. -/
theorem mk_simplicialLift_singularFace (n : ℕ)
    (f : C(simplex.{0} n, MulAction.orbitRel.Quotient Circle E)) (V : (simplex.{0} n).Idx) :
    Quotient.mk (plShiftSetoid E (V.val.card - 1))
        (simplicialLift hE (V.val.card - 1) (MFSet.singularFace f V)) =
      plShiftFace (Quotient.mk _ (simplicialLift hE n f)) V := by
  obtain ⟨c, hc, h⟩ := exists_isPLMap_smul_simplicialLift_faceIso hE ⟨⟨n⟩, f⟩ V
  refine plShiftSetoid_mk_eq_mk_iff.2
    ⟨fun y => c (inv (simplexFaceIso n V) y), hc.comp (Iso.isPLMap _), fun y => ?_⟩
  beta_reduce
  rw [MFSet.singularFace_apply, ← h]
  -- The face index and face identification of `MFSet.singular` at `V` are by definition
  -- `(V.card - 1, MFSet.singularFace f V)` and `PLCell.simplexFaceIso n V`.
  exact congrArg (fun z => (c (inv (simplexFaceIso n V) y)).toCircle •
    simplicialLift hE (V.val.card - 1) (MFSet.singularFace f V) z)
      (IsIso.inv_hom_id_apply (simplexFaceIso n V) y).symm

/-- The morphism of MF-sets of bases of `CircleMFSet.simplicialToSimplicialPL`: it sends a
singular simplex `(n, f)` of `E ⧸ Circle` to the pair of `n` and the class of the lift
`CircleMFSet.simplicialLift hE n f`, with the identity isomorphism of the cell
`PLCell.simplex n`. -/
@[expose]
def simplicialToSimplicialPLBase : (simplicial hE).base ⟶ (simplicialPL hE).base where
  map i := ⟨i.1, Quotient.mk _ (simplicialLift hE i.1.down i.2)⟩
  iso i := 𝟙 ((simplicial hE).base.cell i)
  map_faceIdx i s := by
    rw [PLCell.id_idxIso_apply]
    exact congrArg (Sigma.mk _) (mk_simplicialLift_singularFace hE i.1.down i.2 s)
  faceIso_comp_iso i s := by simp [PLCell.Iso.face_id]

/-- `CircleMFSet.simplicialToSimplicialPLBase` sends a singular simplex `(n, f)` of `E ⧸ Circle`
to the pair of `n` and the class of the lift `CircleMFSet.simplicialLift hE n f`. -/
@[simp]
theorem simplicialToSimplicialPLBase_map (i : (simplicial hE).base.ι) :
    (simplicialToSimplicialPLBase hE).map i =
      ⟨i.1, Quotient.mk _ (simplicialLift hE i.1.down i.2)⟩ :=
  (rfl)

/-- The isomorphisms of cells of `CircleMFSet.simplicialToSimplicialPLBase` are identities. -/
@[simp]
theorem simplicialToSimplicialPLBase_iso (i : (simplicial hE).base.ι) :
    (simplicialToSimplicialPLBase hE).iso i = 𝟙 (simplex.{0} i.1.down) :=
  (rfl)

/-- The isomorphisms of cells of `CircleMFSet.simplicialToSimplicialPLBase` fix every point. -/
-- A pre-lemma, so that `simp` uses it before `simplicialToSimplicialPLBase_iso` rewrites the
-- isomorphism to an identity, whose object is the cell of `i` only by unfolding.
-- The equation is at the type of `n`, as in `MFSet.singularToSimplicial_iso_apply`.
@[simp↓]
theorem simplicialToSimplicialPLBase_iso_apply (i : (simplicial hE).base.ι)
    (n : (simplicial hE).base.cell i) :
    @Eq ((simplicial hE).base.cell i) ((simplicialToSimplicialPLBase hE).iso i n) n :=
  CategoryTheory.id_apply n

/-- The inverses of the isomorphisms of cells of `CircleMFSet.simplicialToSimplicialPLBase` fix
every point. -/
-- A pre-lemma, for the reason given at `simplicialToSimplicialPLBase_iso_apply`: after the
-- rewrite by `simplicialToSimplicialPLBase_iso`, `IsIso.inv_id` no longer matches.
@[simp↓]
theorem inv_simplicialToSimplicialPLBase_iso_apply (i : (simplicial hE).base.ι)
    (n : (simplicial hE).base.cell i) : inv ((simplicialToSimplicialPLBase hE).iso i) n = n :=
  PLCell.inv_id_apply _ n

/-- The **morphism from the standard simplicial circle MF-set to the circle MF-set of lifted
simplices up to piecewise-linear shifts**: it sends a singular simplex `(n, f)` of `E ⧸ Circle`
to the pair of `n` and the class of its lift `CircleMFSet.simplicialLift hE n f`, with the
identity isomorphism of the cell `PLCell.simplex n` and the identity of `E` as map of spaces; its
shift at `(n, f)` is the piecewise-linear map that moves the chosen representative of that class
to the lift (`CircleMFSet.exists_isPLMap_smul_out_eq`), unique since the action is
free. -/
@[expose]
def simplicialToSimplicialPL : simplicial hE ⟶ simplicialPL hE where
  spaceMap := ContinuousMap.id E
  spaceMap_smul _ _ := rfl
  base := simplicialToSimplicialPLBase hE
  shift i := (exists_isPLMap_smul_out_eq (simplicialLift hE i.1.down i.2)).choose
  isPLMap_shift i := (exists_isPLMap_smul_out_eq (simplicialLift hE i.1.down i.2)).choose_spec.1
  smul_map i n := by
    rw [simplicialToSimplicialPLBase_iso_apply]
    exact (exists_isPLMap_smul_out_eq (simplicialLift hE i.1.down i.2)).choose_spec.2 n

/-- The map of spaces of `CircleMFSet.simplicialToSimplicialPL` is the identity of `E`. -/
@[simp]
theorem simplicialToSimplicialPL_spaceMap :
    Hom.spaceMap (simplicialToSimplicialPL hE) = ContinuousMap.id E :=
  (rfl)

/-- The morphism of bases of `CircleMFSet.simplicialToSimplicialPL` is
`CircleMFSet.simplicialToSimplicialPLBase`. -/
@[simp]
theorem simplicialToSimplicialPL_base :
    Hom.base (simplicialToSimplicialPL hE) = simplicialToSimplicialPLBase hE :=
  (rfl)

/-- `CircleMFSet.simplicialToSimplicialPL` is injective on indices: the class of the lift of a
singular simplex `f` of `E ⧸ Circle` determines `f`, since the lift lies over `f`
(`CircleMFSet.mk_simplicialLift_apply`) and a piecewise-linear shift does not change orbits. -/
theorem injective_simplicialToSimplicialPL_base_map :
    Function.Injective (Hom.base (simplicialToSimplicialPL hE)).map := by
  rintro ⟨n, f⟩ ⟨n', f'⟩ h
  rw [simplicialToSimplicialPL_base, simplicialToSimplicialPLBase_map,
    simplicialToSimplicialPLBase_map] at h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj h
  refine congrArg (Sigma.mk n) (ContinuousMap.ext fun x => ?_)
  rw [← mk_simplicialLift_apply hE n.down f x, ← mk_simplicialLift_apply hE n.down f' x]
  exact mk_apply_eq_of_plShiftSetoid_mk_eq_mk (eq_of_heq h) x

/-- The morphism of bases of `CircleMFSet.simplicialToSimplicialPL` followed by
`CircleMFSet.simplicialPLBaseToSimplicial` is the morphism `MFSet.singularToSimplicial` that
forgets the singular simplex. -/
theorem simplicialToSimplicialPLBase_comp_simplicialPLBaseToSimplicial :
    simplicialToSimplicialPLBase hE ≫ simplicialPLBaseToSimplicial hE =
      MFSet.singularToSimplicial (MulAction.orbitRel.Quotient Circle E) :=
  MFSet.hom_hext (fun _ => rfl) fun _ => heq_of_eq (Category.id_comp _)

/-! ### The morphism induced by an equivariant map -/

section Map

variable {F : Type} [TopologicalSpace F] [MulAction Circle F] [ContinuousSMul Circle F]
  (hF : HasPrincipalOrbitBundle Circle F) (φ : C(E, F))
  (hφ : ∀ (c : Circle) x, φ (c • x) = c • φ x)

/-- The morphism of MF-sets of bases of `CircleMFSet.simplicialPLMap`: it sends `(n, q)` to
`(n, CircleMFSet.plShiftMap φ hφ q)`, with the identity isomorphism of the cell
`PLCell.simplex n`. -/
@[expose]
def simplicialPLMapBase : (simplicialPL hE).base ⟶ (simplicialPL hF).base where
  map i := ⟨i.1, plShiftMap φ hφ i.2⟩
  iso i := 𝟙 ((simplicialPL hE).base.cell i)
  map_faceIdx i s := by
    rw [PLCell.id_idxIso_apply]
    exact congrArg (Sigma.mk _) (plShiftFace_plShiftMap φ hφ i.2 s).symm
  faceIso_comp_iso i s := by simp [PLCell.Iso.face_id]

/-- `CircleMFSet.simplicialPLMapBase` sends `(n, q)` to `(n, CircleMFSet.plShiftMap φ hφ q)`. -/
@[simp]
theorem simplicialPLMapBase_map (i : (simplicialPL hE).base.ι) :
    (simplicialPLMapBase hE hF φ hφ).map i = ⟨i.1, plShiftMap φ hφ i.2⟩ :=
  (rfl)

/-- The isomorphisms of cells of `CircleMFSet.simplicialPLMapBase` are identities. -/
@[simp]
theorem simplicialPLMapBase_iso (i : (simplicialPL hE).base.ι) :
    (simplicialPLMapBase hE hF φ hφ).iso i = 𝟙 (simplex.{0} i.1.down) :=
  (rfl)

/-- The isomorphisms of cells of `CircleMFSet.simplicialPLMapBase` fix every point. -/
-- A pre-lemma, so that `simp` uses it before `simplicialPLMapBase_iso` rewrites the isomorphism
-- of cells to an identity, after which `CategoryTheory.id_apply` no longer applies.
-- The equation is at the type of `n`, as in `MFSet.singularToSimplicial_iso_apply`.
@[simp↓]
theorem simplicialPLMapBase_iso_apply (i : (simplicialPL hE).base.ι)
    (n : (simplicialPL hE).base.cell i) :
    @Eq ((simplicialPL hE).base.cell i) ((simplicialPLMapBase hE hF φ hφ).iso i n) n :=
  CategoryTheory.id_apply n

/-- The **morphism of circle MF-sets of lifted simplices up to piecewise-linear shifts induced by
a continuous equivariant map** `φ : E → F`: it sends `(n, q)` to the pair of `n` and the class
`CircleMFSet.plShiftMap φ hφ q` of `φ ∘ g` for `g` in `q`, with the identity isomorphism of the
cell `PLCell.simplex n` and `φ` as map of spaces; its shift at `(n, q)` is the
piecewise-linear map that moves the chosen representative of the image class to `φ` composed
with the chosen representative of `q` (`CircleMFSet.exists_isPLMap_smul_out_plShiftMap`). -/
@[expose]
def simplicialPLMap : simplicialPL hE ⟶ simplicialPL hF where
  spaceMap := φ
  spaceMap_smul := hφ
  base := simplicialPLMapBase hE hF φ hφ
  shift i := (exists_isPLMap_smul_out_plShiftMap φ hφ i.2).choose
  isPLMap_shift i := (exists_isPLMap_smul_out_plShiftMap φ hφ i.2).choose_spec.1
  smul_map i n := by
    rw [simplicialPLMapBase_iso_apply]
    exact (exists_isPLMap_smul_out_plShiftMap φ hφ i.2).choose_spec.2 n

/-- The map of spaces of `CircleMFSet.simplicialPLMap hE hF φ hφ` is `φ`. -/
@[simp]
theorem simplicialPLMap_spaceMap : Hom.spaceMap (simplicialPLMap hE hF φ hφ) = φ :=
  (rfl)

/-- The morphism of bases of `CircleMFSet.simplicialPLMap` is
`CircleMFSet.simplicialPLMapBase`. -/
@[simp]
theorem simplicialPLMap_base :
    Hom.base (simplicialPLMap hE hF φ hφ) = simplicialPLMapBase hE hF φ hφ :=
  (rfl)

/-- The morphism induced by the identity of `E` is the identity. -/
@[simp]
theorem simplicialPLMap_id :
    simplicialPLMap hE hE (ContinuousMap.id E) (fun _ _ => by simp) = 𝟙 (simplicialPL hE) :=
  hom_ext ((simplicialPLMap_spaceMap _ _ _ _).trans (id_spaceMap (simplicialPL hE)).symm) <| by
    rw [simplicialPLMap_base, id_base]
    exact MFSet.hom_hext (fun i => congrArg (Sigma.mk i.1) (plShiftMap_id i.2))
      fun _ => HEq.rfl

/-- The morphism induced by a composite of continuous equivariant maps is the composite of the
morphisms that they induce. -/
@[reassoc (attr := simp)]
theorem simplicialPLMap_comp {G : Type} [TopologicalSpace G] [MulAction Circle G]
    [ContinuousSMul Circle G] (hG : HasPrincipalOrbitBundle Circle G) (ψ : C(F, G))
    (hψ : ∀ (c : Circle) x, ψ (c • x) = c • ψ x) :
    simplicialPLMap hE hF φ hφ ≫ simplicialPLMap hF hG ψ hψ =
      simplicialPLMap hE hG (ψ.comp φ)
        (fun c x => by rw [ContinuousMap.comp_apply, hφ, hψ]; rfl) :=
  hom_ext (comp_spaceMap _ _) <| by
    rw [comp_base, simplicialPLMap_base, simplicialPLMap_base, simplicialPLMap_base]
    exact MFSet.hom_hext
      (fun i => congrArg (Sigma.mk i.1) (plShiftMap_plShiftMap φ hφ ψ hψ i.2))
      fun _ => heq_of_eq (Category.id_comp _)

/-- If `φ` is injective, `CircleMFSet.simplicialPLMap hE hF φ hφ` is injective on indices
(`CircleMFSet.plShiftMap_injective`). -/
theorem injective_simplicialPLMap_base_map (hinj : Function.Injective φ) :
    Function.Injective (Hom.base (simplicialPLMap hE hF φ hφ)).map := by
  rintro ⟨n, q⟩ ⟨n', q'⟩ h
  rw [simplicialPLMap_base, simplicialPLMapBase_map, simplicialPLMapBase_map] at h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj h
  exact congrArg (Sigma.mk n) (plShiftMap_injective φ hφ hinj (eq_of_heq h))

end Map

end SymplecticGeometry.CircleMFSet

end
