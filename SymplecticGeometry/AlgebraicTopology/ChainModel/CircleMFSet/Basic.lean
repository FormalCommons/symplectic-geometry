/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prod.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Basic
public import SymplecticGeometry.Topology.FiberBundle.Principal.OrbitFiber
import SymplecticGeometry.Analysis.SpecialFunctions.Complex.Circle
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Monoidal
import SymplecticGeometry.Topology.FiberBundle.Principal.MilnorJoin.OrbitBundle

/-!
# Circle MF-sets

A **circle MF-set** (`SymplecticGeometry.CircleMFSet`) is the index set of the equivariant chain
models of Pardon [Pardon2016, §8.7]. It consists of an MF-set of bases `Y.base`
(`SymplecticGeometry.MFSet`), a space `Y.space` with a jointly continuous action of `Circle` whose
orbit projection is a principal `Circle`-bundle, for each index `i` a continuous map `Y.map i`
from the cell of `i` to `Y.space`, and for each face of that cell a piecewise-linear shift
`Y.faceShift i s` to the circle, such that the face identification of the bases, followed by the
shift, commutes with these maps. The index `i` stands for the circle cell
`SymplecticGeometry.CircleMFSet.circleCell i` (`SymplecticGeometry.CircleCell`), the trivial
circle bundle over the cell of `i` with the equivariant map `(n, u) ↦ u • Y.map i n`; its face at
`s` is identified with the circle cell of the face index by the morphism of circle cells
`SymplecticGeometry.CircleMFSet.faceHom`, `(n, u) ↦ (φ n, faceShift i s n + u)` on total cells.
The principal bundle is the condition `SymplecticGeometry.HasPrincipalOrbitBundle`, stated in Tau
Ceti's terms as `SymplecticGeometry.principalBundle_milnorOrbitAtlas` is, and makes the action
free (`SymplecticGeometry.HasPrincipalOrbitBundle.isCancelSMul`). By freeness the shifts are
determined by the maps, vanish at the greatest stratum
(`SymplecticGeometry.CircleMFSet.faceShift_top`), and add up along faces of faces
(`SymplecticGeometry.CircleMFSet.faceShift_add_faceShift_of_eq`).

A **morphism** of circle MF-sets is a continuous equivariant map of the spaces, a morphism of
the MF-sets of bases, and at each index a piecewise-linear shift from the cell to the circle,
such that the isomorphisms of cells, followed by the shifts, commute with the maps to the spaces;
at an index it is a morphism of circle cells (`SymplecticGeometry.CircleCell.Hom`) from the
circle cell composed with the map of spaces (`SymplecticGeometry.CircleCell.postcomp`)
(`SymplecticGeometry.CircleMFSet.Hom.cellHom`). By freeness the shifts are determined by the rest
(`SymplecticGeometry.CircleMFSet.Hom.ext`) and are compatible with the face shifts
(`SymplecticGeometry.CircleMFSet.Hom.shift_faceIso_of_eq`). A morphism with shift `0` is given
by its map of spaces and its morphism of bases (`SymplecticGeometry.CircleMFSet.Hom.ofBase`).
So is a morphism whose shifts exist index by index, and are then chosen
(`SymplecticGeometry.CircleMFSet.Hom.ofExistsShift`).
A morphism whose map of spaces is a homeomorphism and whose morphism of bases has an inverse is
an isomorphism (`SymplecticGeometry.CircleMFSet.isoOfHom`), whose inverse has as shifts those of
the morphism, negated and pulled back along the inverse of bases. An isomorphism with shift `0`
is given by an equivariant homeomorphism of the spaces and an isomorphism of the MF-sets of bases
(`SymplecticGeometry.CircleMFSet.isoOfBaseIso`).
Circle MF-sets and their morphisms form a category.

The **forgetful functor** `SymplecticGeometry.CircleMFSet.forget` to MF-sets keeps the total
cells: it sends `Y` to the MF-set `Y.toMFSet` with the indices of `Y.base`, whose cell at `i` is
the total cell `(Y.base.cell i) × S¹` of the circle cell of `i` and whose face identifications
are those of the bases sheared by the face shifts, `(n, u) ↦ (φ n, faceShift i s n + u)`
(`SymplecticGeometry.CircleMFSet.toMFSet_faceIso_apply`). It is an instance of a construction on
any MF-set `B` with maps `c i s` from the faces of its cells to the circle, the MF-set
`SymplecticGeometry.MFSet.circleShear` with cells `(B.cell i) × S¹` and face identifications
`(n, u) ↦ (φ n, c i s n + u)`, which is an MF-set when `c` vanishes at the greatest strata and
adds up along faces of faces; `SymplecticGeometry.CircleMFSet.prodBase` is another. A morphism
`g : B ⟶ B'` of MF-sets, with maps `k i` from the cells of `B` to the circle that are compatible
with `c` and `c'` along faces, induces the morphism of sheared products
`SymplecticGeometry.MFSet.circleShearMap`, with the isomorphisms of cells
`(n, u) ↦ (g n, k i n + u)`; it preserves identities and composition
(`SymplecticGeometry.MFSet.circleShearMap_id`, `SymplecticGeometry.MFSet.circleShearMap_comp`).
The forgetful functor sends a morphism of circle MF-sets to the morphism of sheared products of
its morphism of bases and its shifts, whose isomorphisms of cells are the isomorphisms
`(n, u) ↦ (φ n, h n + u)` of total cells of its morphisms of circle cells
(`SymplecticGeometry.CircleCell.Hom.totalIso`, `SymplecticGeometry.CircleMFSet.Hom.toMFSet_iso`),
and its laws are those of `SymplecticGeometry.MFSet.circleShearMap`.

As in `CircleMFSet/Cell.lean`, the circle cells are trivial circle bundles, where Pardon allows
any PL circle bundle (`ERRATA.md`, *Circle cells of $S^1$-MF-sets are trivial circle bundles*).

## Main definitions

* `SymplecticGeometry.CircleMFSet`: circle MF-sets.
* `SymplecticGeometry.CircleMFSet.circleCell`, `SymplecticGeometry.CircleMFSet.faceHom`: the
  circle cell of an index, and the identifications of its faces.
* `SymplecticGeometry.CircleMFSet.Hom`, `SymplecticGeometry.CircleMFSet.instCategory`: morphisms
  of circle MF-sets, and their category.
* `SymplecticGeometry.CircleMFSet.isoOfHom`: the isomorphism given by a morphism whose map of
  spaces is a homeomorphism and whose morphism of bases has an inverse.
* `SymplecticGeometry.CircleMFSet.baseFunctor`: the functor to the MF-sets of bases.
* `SymplecticGeometry.CircleMFSet.Hom.cellHom`: a morphism of circle MF-sets at an index, as a
  morphism of circle cells.
* `SymplecticGeometry.MFSet.circleShear`: the product of the cells of an MF-set with the circle,
  with the face identifications sheared by maps to the circle that vanish at the greatest strata
  and add up along faces of faces.
* `SymplecticGeometry.MFSet.circleShearMap`: the morphism of sheared products induced by a
  morphism of MF-sets and maps to the circle compatible with the face shears.
* `SymplecticGeometry.CircleMFSet.toMFSet`, `SymplecticGeometry.CircleMFSet.forget`: the MF-set
  of total cells, and the forgetful functor to MF-sets.

## Main results

* `SymplecticGeometry.CircleMFSet.faceShift_add_faceShift_of_eq`: the face shifts add up along
  faces of faces.
* `SymplecticGeometry.CircleMFSet.Hom.shift_faceIso_of_eq`: the shifts of a morphism are
  compatible with the face shifts.
* `SymplecticGeometry.MFSet.circleShearMap_id`, `SymplecticGeometry.MFSet.circleShearMap_comp`:
  morphisms of sheared products preserve identities and composition.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory Set Bundle MulAction TauCeti

namespace SymplecticGeometry

open OrderedTriangulation

universe v

/-! ### Products of the cells of an MF-set with the circle, sheared along faces -/

namespace MFSet

section CircleShear

variable (B : MFSet.{0})
  (c : (i : B.ι) → (s : (B.cell i).Idx) → (B.cell i).face s → AddCircle (1 : ℝ))
  (hc : ∀ i s, ((B.cell i).face s).triangulation.IsPLMap addCircle (c i s))

/-- The face identification of `MFSet.circleShear` at a stratum `s` of `(B.cell i) × S¹`: the
face at `s = (s.1, ⊤)` is the product of the face of `B.cell i` at `s.1` with the circle
(`PLCell.faceProdCircleIso`), which is sheared by `c i s.1` (`PLCell.circleShear`) and then mapped
by the face identification of `B` times the identity of the circle (`PLCell.circleShearProd`). -/
def circleShearFaceIso (i : B.ι) (s : ((B.cell i).prod PLCell.circle).Idx) :
    ((B.cell i).prod PLCell.circle).face s ⟶
      (B.cell (B.faceIdx i (s : (B.cell i).Idx × PLCell.circle.Idx).1)).prod PLCell.circle :=
  eqToHom (congrArg ((B.cell i).prod PLCell.circle).face (PLCell.prod_circle_idx_eq_mk s)) ≫
    PLCell.faceProdCircleIso (B.cell i) _ ≫
    PLCell.circleShearProd (hc i _) (B.faceIso i _)

theorem circleShearFaceIso_def (i : B.ι) (s : ((B.cell i).prod PLCell.circle).Idx) :
    B.circleShearFaceIso c hc i s =
      eqToHom (congrArg ((B.cell i).prod PLCell.circle).face (PLCell.prod_circle_idx_eq_mk s)) ≫
        PLCell.faceProdCircleIso (B.cell i) _ ≫
        PLCell.circleShearProd (hc i _) (B.faceIso i _) :=
  (rfl)

variable {B c hc}

-- The sum is written as in `PLCell.circleShear_apply`.
/-- The face identification `MFSet.circleShearFaceIso` maps `(n, u)` to
`(faceIso i s.1 n, c i s.1 n + u)`. -/
theorem circleShearFaceIso_apply (i : B.ι) (s : ((B.cell i).prod PLCell.circle).Idx)
    (x : ((B.cell i).prod PLCell.circle).face s) :
    B.circleShearFaceIso c hc i s x =
      ((B.faceIso i _ ⟨x.val.1, (PLCell.prod_stratum_le_iff.1 x.property).1⟩,
        HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ))
          (c i _ ⟨x.val.1, (PLCell.prod_stratum_le_iff.1 x.property).1⟩) x.val.2) :
        (B.cell (B.faceIdx i (s : (B.cell i).Idx × PLCell.circle.Idx).1)).prod PLCell.circle) := by
  rw [circleShearFaceIso_def, CategoryTheory.comp_apply, CategoryTheory.comp_apply,
    PLCell.faceProdCircleIso_apply]
  simp only [PLCell.eqToHom_face_apply_coe (PLCell.prod_circle_idx_eq_mk s) x,
    PLCell.circleShearProd_apply]

/-- The first coordinate of the image of a stratum `t` under `MFSet.circleShearFaceIso` at `s` is
the image of `t.val.1` under the face identification of `B`. -/
theorem circleShearFaceIso_idxIso_apply_fst (i : B.ι) (s : ((B.cell i).prod PLCell.circle).Idx)
    (t : (((B.cell i).prod PLCell.circle).face s).Idx) :
    ((B.circleShearFaceIso c hc i s).idxIso t : (B.cell _).Idx × PLCell.circle.Idx).1 =
      (B.faceIso i _).idxIso
        ⟨(t.val : (B.cell i).Idx × PLCell.circle.Idx).1, t.property.1⟩ := by
  rw [circleShearFaceIso_def, PLCell.comp_idxIso, PLCell.comp_idxIso, OrderIso.trans_apply,
    OrderIso.trans_apply, PLCell.circleShearProd_idxIso_apply_fst]
  exact congrArg _ (Subtype.ext ((PLCell.faceProdCircleIso_idxIso_apply_fst_coe _).trans
    (congrArg Prod.fst (PLCell.eqToHom_face_idxIso_apply_coe
      (PLCell.prod_circle_idx_eq_mk s) t))))

/-- The face identification `MFSet.circleShearFaceIso` at the stratum `(s, ⊤)` sends the stratum
`(t, ⊤)` of its face to `(faceIso i s t, ⊤)`, as the circle has a single stratum. -/
theorem circleShearFaceIso_idxIso_mk_top (i : B.ι) (s : (B.cell i).Idx)
    (t : ((B.cell i).face s).Idx) :
    ((B.circleShearFaceIso c hc i ((s, ⊤) : ((B.cell i).prod PLCell.circle).Idx)).idxIso
        ⟨((t.val, ⊤) : (B.cell i).Idx × PLCell.circle.Idx), ⟨t.property, le_rfl⟩⟩ :
        (B.cell (B.faceIdx i s)).Idx × PLCell.circle.Idx) =
      ((B.faceIso i s).idxIso t, ⊤) :=
  Prod.ext (circleShearFaceIso_idxIso_apply_fst i _ _) (Subsingleton.elim _ _)

-- The sum is written as in `PLCell.circleShear_apply`.
/-- The face identification `MFSet.circleShearFaceIso` commutes with the translations of the circle
factor: it sends `(x.1, x.2 + b)` to the image of `x` with `b` added to its second coordinate. -/
theorem circleShearFaceIso_apply_add (i : B.ι) (s : ((B.cell i).prod PLCell.circle).Idx)
    (x : ((B.cell i).prod PLCell.circle).face s) (b : AddCircle (1 : ℝ))
    (hx : ((B.cell i).prod PLCell.circle).stratum
      ((x.val.1, HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) x.val.2 b) :
        (B.cell i).prod PLCell.circle) ≤ s) :
    B.circleShearFaceIso c hc i s ⟨(x.val.1,
        HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) x.val.2 b), hx⟩ =
      (((B.circleShearFaceIso c hc i s x).1,
        HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ))
          (B.circleShearFaceIso c hc i s x).2 b) :
        (B.cell (B.faceIdx i (s : (B.cell i).Idx × PLCell.circle.Idx).1)).prod PLCell.circle) := by
  rw [circleShearFaceIso_apply i s x]
  exact (circleShearFaceIso_apply i s _).trans
    (Prod.ext rfl (add_assoc (G := AddCircle (1 : ℝ)) _ _ _).symm)

/-- The first coordinate of the inverse of `MFSet.circleShearFaceIso` at a stratum `s` is the
inverse of the face identification of `B` at `s.1`, applied to the first coordinate. -/
theorem inv_circleShearFaceIso_apply_fst (i : B.ι) (s : ((B.cell i).prod PLCell.circle).Idx)
    (q : (B.cell (B.faceIdx i (s : (B.cell i).Idx × PLCell.circle.Idx).1)).prod PLCell.circle) :
    (inv (B.circleShearFaceIso c hc i s) q).val.1 =
      (inv (B.faceIso i (s : (B.cell i).Idx × PLCell.circle.Idx).1) q.1).val := by
  obtain ⟨z, rfl⟩ : ∃ z, B.circleShearFaceIso c hc i s z = q := ⟨_, IsIso.inv_hom_id_apply _ q⟩
  rw [IsIso.hom_inv_id_apply, circleShearFaceIso_apply]
  exact (congrArg Subtype.val (IsIso.hom_inv_id_apply (B.faceIso i _)
    ⟨z.val.1, (PLCell.prod_stratum_le_iff.1 z.property).1⟩)).symm

/-- The inverse of `MFSet.circleShearFaceIso` commutes with the translations of the circle
factor. -/
theorem inv_circleShearFaceIso_apply_add (i : B.ι) (s : ((B.cell i).prod PLCell.circle).Idx)
    (m : B.cell (B.faceIdx i (s : (B.cell i).Idx × PLCell.circle.Idx).1))
    (a b : AddCircle (1 : ℝ)) :
    (inv (B.circleShearFaceIso c hc i s)
        ((m, a + b) : (B.cell _).prod PLCell.circle)).val =
      (((inv (B.circleShearFaceIso c hc i s) ((m, a) : (B.cell _).prod PLCell.circle)).val.1,
        HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ))
          (inv (B.circleShearFaceIso c hc i s)
            ((m, a) : (B.cell _).prod PLCell.circle)).val.2 b) :
        (B.cell i).prod PLCell.circle) := by
  set z := inv (B.circleShearFaceIso c hc i s) ((m, a) : (B.cell _).prod PLCell.circle)
  have hz : B.circleShearFaceIso c hc i s z = ((m, a) : (B.cell _).prod PLCell.circle) :=
    IsIso.inv_hom_id_apply _ _
  -- The translate of `z` lies in the same face, since the strata come from the base, and is sent
  -- to `(m, a + b)`.
  have hz' := circleShearFaceIso_apply_add (c := c) (hc := hc) i s z b
    (PLCell.prod_stratum_le_iff.2
      ⟨(PLCell.prod_stratum_le_iff.1 z.property).1, (Subsingleton.elim _ _).le⟩)
  rw [hz] at hz'
  exact congrArg Subtype.val ((congrArg (inv (B.circleShearFaceIso c hc i s)) hz').symm.trans
    (IsIso.hom_inv_id_apply _ _))

/-- The second coordinate of the inverse of `MFSet.circleShearFaceIso` at a stratum `s` is the
second coordinate of the point minus the shift `c i s.1` at the first coordinate of the
inverse. -/
theorem inv_circleShearFaceIso_apply_snd (i : B.ι) (s : ((B.cell i).prod PLCell.circle).Idx)
    (q : (B.cell (B.faceIdx i (s : (B.cell i).Idx × PLCell.circle.Idx).1)).prod PLCell.circle) :
    (inv (B.circleShearFaceIso c hc i s) q).val.2 =
      HSub.hSub (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) q.2
        (c i _ ⟨(inv (B.circleShearFaceIso c hc i s) q).val.1,
          (PLCell.prod_stratum_le_iff.1 (inv (B.circleShearFaceIso c hc i s) q).property).1⟩) := by
  obtain ⟨z, rfl⟩ : ∃ z, B.circleShearFaceIso c hc i s z = q := ⟨_, IsIso.inv_hom_id_apply _ q⟩
  simp only [IsIso.hom_inv_id_apply]
  exact eq_sub_of_add_eq' (G := AddCircle (1 : ℝ))
    (congrArg Prod.snd (circleShearFaceIso_apply i s z)).symm

variable (B) in
/-- The product of the cell of `j` with the circle, read through the cast along an equality of
indices `j = j'`: the cast of the first coordinate. -/
theorem eqToHom_cell_prod_circle_apply {j j' : B.ι} (h : j = j')
    (h' : (B.cell j).prod PLCell.circle = (B.cell j').prod PLCell.circle)
    (p : (B.cell j).prod PLCell.circle) :
    eqToHom h' p = ((eqToHom (congrArg B.cell h) p.1, p.2) : (B.cell j').prod PLCell.circle) := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, CategoryTheory.id_apply, CategoryTheory.id_apply]
  exact Prod.mk.eta.symm

variable (B c hc)

/-- The **sheared product of an MF-set with the circle**: for an MF-set `B` and piecewise-linear
maps `c i s` from the faces of its cells to the circle that vanish at the greatest strata and add
up along faces of faces, the MF-set with the indices of `B`, whose cell at `i` is
`(B.cell i) × S¹`, whose face at `s` has the face index of `i` at `s.1`, and whose face
identification at `s` is `(n, u) ↦ (faceIso i s.1 n, c i s.1 n + u)`
(`MFSet.circleShearFaceIso_apply`). The sums of `c` along faces of faces are given with the strata
and points up to equality, as in `MFSet.faceIso_faceIso_apply_of_eq`. -/
@[expose, implicit_reducible]
def circleShear (hc_top : ∀ i x, c i ⊤ x = 0)
    (hc_add : ∀ {i : B.ι} {s : (B.cell i).Idx} {t : ((B.cell i).face s).Idx}
      (x : ((B.cell i).face s).face t) {u : (B.cell (B.faceIdx i s)).Idx}
      (_ : (B.faceIso i s).idxIso t = u) {w : (B.cell i).Idx} (_ : t.val = w)
      (y : (B.cell (B.faceIdx i s)).face u) (_ : y.val = B.faceIso i s x.val)
      (z : (B.cell i).face w) (_ : z.val = x.val.val),
      c i s x.val + c (B.faceIdx i s) u y = c i w z) : MFSet.{0} where
  ι := B.ι
  cell i := (B.cell i).prod PLCell.circle
  faceIdx i s := B.faceIdx i (s : (B.cell i).Idx × PLCell.circle.Idx).1
  faceIso := B.circleShearFaceIso c hc
  faceIdx_top i := B.faceIdx_top i
  faceIso_top i := ConcreteCategory.hom_ext (C := PLCell.{0}) _ _ fun x => by
    rw [circleShearFaceIso_apply, CategoryTheory.comp_apply, PLCell.coe_faceTopIso]
    refine Eq.trans ?_ (B.eqToHom_cell_prod_circle_apply (B.faceIdx_top i).symm _ x.val).symm
    have h0 : ∀ y, c i (⊤ : ((B.cell i).prod PLCell.circle).Idx).1 y = 0 := hc_top i
    refine Prod.ext (B.faceIso_top_apply i _) ?_
    exact (congrArg (fun c => HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) c x.val.2)
      (h0 _)).trans (zero_add (M := AddCircle (1 : ℝ)) _)
  faceIdx_faceIdx i s t := by
    rw [circleShearFaceIso_idxIso_apply_fst]
    exact B.faceIdx_faceIdx i _ _
  faceIso_faceIso i s t := ConcreteCategory.hom_ext (C := PLCell.{0}) _ _ fun x => by
    have hy := PLCell.Iso.face_apply_coe (B.circleShearFaceIso c hc i s) t x
    rw [circleShearFaceIso_apply] at hy
    have hz := PLCell.faceFaceIso_apply_coe _ s t x
    have hidx : B.faceIdx (B.faceIdx i _) ((B.circleShearFaceIso c hc i s).idxIso t).1 =
        B.faceIdx i (t.val : (B.cell i).Idx × PLCell.circle.Idx).1 := by
      rw [circleShearFaceIso_idxIso_apply_fst]
      exact B.faceIdx_faceIdx i _ _
    let xb : ((B.cell i).face _).face
        ⟨(t.val : (B.cell i).Idx × PLCell.circle.Idx).1, t.property.1⟩ :=
      ⟨⟨x.val.val.1, (PLCell.prod_stratum_le_iff.1 x.val.property).1⟩,
        (PLCell.face_stratum_le_iff (X := B.cell i)).mpr (PLCell.prod_stratum_le_iff.1
          (PLCell.face_stratum_le_iff.mp x.property)).1⟩
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, CategoryTheory.comp_apply,
      B.eqToHom_cell_prod_circle_apply hidx, circleShearFaceIso_apply, circleShearFaceIso_apply]
    refine Prod.ext ?_ ?_
    · exact B.faceIso_faceIso_apply_of_eq xb (circleShearFaceIso_idxIso_apply_fst i s t).symm rfl
        hidx _ (congrArg Prod.fst hy) _ (congrArg Prod.fst hz)
    · exact (congrArg (HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ))
        (γ := AddCircle (1 : ℝ)) _) (congrArg Prod.snd hy)).trans
        ((add_left_comm (_ : AddCircle (1 : ℝ)) _ _).trans
        ((add_assoc (_ : AddCircle (1 : ℝ)) _ _).symm.trans
          (congrArg₂ (HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)))
          (hc_add xb (circleShearFaceIso_idxIso_apply_fst i s t).symm rfl _
            (congrArg Prod.fst hy) _ (congrArg Prod.fst hz))
          (congrArg Prod.snd hz).symm)))

variable {hc_top : ∀ i x, c i ⊤ x = 0}
  {hc_add : ∀ {i : B.ι} {s : (B.cell i).Idx} {t : ((B.cell i).face s).Idx}
      (x : ((B.cell i).face s).face t) {u : (B.cell (B.faceIdx i s)).Idx}
      (_ : (B.faceIso i s).idxIso t = u) {w : (B.cell i).Idx} (_ : t.val = w)
      (y : (B.cell (B.faceIdx i s)).face u) (_ : y.val = B.faceIso i s x.val)
      (z : (B.cell i).face w) (_ : z.val = x.val.val),
      c i s x.val + c (B.faceIdx i s) u y = c i w z}

@[simp]
theorem circleShear_ι : (B.circleShear c hc hc_top hc_add).ι = B.ι :=
  (rfl)

@[simp]
theorem circleShear_cell (i : B.ι) :
    (B.circleShear c hc hc_top hc_add).cell i = (B.cell i).prod PLCell.circle :=
  (rfl)

@[simp]
theorem circleShear_faceIdx (i : B.ι) (s : ((B.cell i).prod PLCell.circle).Idx) :
    (B.circleShear c hc hc_top hc_add).faceIdx i s =
      B.faceIdx i (s : (B.cell i).Idx × PLCell.circle.Idx).1 :=
  (rfl)

theorem circleShear_faceIso (i : B.ι) (s : ((B.cell i).prod PLCell.circle).Idx) :
    (B.circleShear c hc hc_top hc_add).faceIso i s = B.circleShearFaceIso c hc i s :=
  (rfl)

end CircleShear

/-! ### Morphisms of sheared products -/

section CircleShearMap

variable {B B' B'' : MFSet.{0}}
  {c : (i : B.ι) → (s : (B.cell i).Idx) → (B.cell i).face s → AddCircle (1 : ℝ)}
  {hc : ∀ i s, ((B.cell i).face s).triangulation.IsPLMap addCircle (c i s)}
  {hc_top : ∀ i x, c i ⊤ x = 0}
  {hc_add : ∀ {i : B.ι} {s : (B.cell i).Idx} {t : ((B.cell i).face s).Idx}
      (x : ((B.cell i).face s).face t) {u : (B.cell (B.faceIdx i s)).Idx}
      (_ : (B.faceIso i s).idxIso t = u) {w : (B.cell i).Idx} (_ : t.val = w)
      (y : (B.cell (B.faceIdx i s)).face u) (_ : y.val = B.faceIso i s x.val)
      (z : (B.cell i).face w) (_ : z.val = x.val.val),
      c i s x.val + c (B.faceIdx i s) u y = c i w z}
  {c' : (i : B'.ι) → (s : (B'.cell i).Idx) → (B'.cell i).face s → AddCircle (1 : ℝ)}
  {hc' : ∀ i s, ((B'.cell i).face s).triangulation.IsPLMap addCircle (c' i s)}
  {hc'_top : ∀ i x, c' i ⊤ x = 0}
  {hc'_add : ∀ {i : B'.ι} {s : (B'.cell i).Idx} {t : ((B'.cell i).face s).Idx}
      (x : ((B'.cell i).face s).face t) {u : (B'.cell (B'.faceIdx i s)).Idx}
      (_ : (B'.faceIso i s).idxIso t = u) {w : (B'.cell i).Idx} (_ : t.val = w)
      (y : (B'.cell (B'.faceIdx i s)).face u) (_ : y.val = B'.faceIso i s x.val)
      (z : (B'.cell i).face w) (_ : z.val = x.val.val),
      c' i s x.val + c' (B'.faceIdx i s) u y = c' i w z}
  {c'' : (i : B''.ι) → (s : (B''.cell i).Idx) → (B''.cell i).face s → AddCircle (1 : ℝ)}
  {hc'' : ∀ i s, ((B''.cell i).face s).triangulation.IsPLMap addCircle (c'' i s)}
  {hc''_top : ∀ i x, c'' i ⊤ x = 0}
  {hc''_add : ∀ {i : B''.ι} {s : (B''.cell i).Idx} {t : ((B''.cell i).face s).Idx}
      (x : ((B''.cell i).face s).face t) {u : (B''.cell (B''.faceIdx i s)).Idx}
      (_ : (B''.faceIso i s).idxIso t = u) {w : (B''.cell i).Idx} (_ : t.val = w)
      (y : (B''.cell (B''.faceIdx i s)).face u) (_ : y.val = B''.faceIso i s x.val)
      (z : (B''.cell i).face w) (_ : z.val = x.val.val),
      c'' i s x.val + c'' (B''.faceIdx i s) u y = c'' i w z}

variable (g : B ⟶ B') (k : (i : B.ι) → B.cell i → AddCircle (1 : ℝ))
  (hk : ∀ i, (B.cell i).triangulation.IsPLMap addCircle (k i))

/-- The **morphism of sheared products** `B.circleShear c ⟶ B'.circleShear c'` induced by a
morphism `g : B ⟶ B'` of MF-sets and piecewise-linear maps `k i` from the cells of `B` to the
circle that are compatible with the face shears: at a point `x` of the face at `s` of the cell of
`i`, `c i s x + k (faceIdx i s) (faceIso i s x) = k i x + c' (g.map i) (g s) (g x)`, with the
image stratum and point given up to equality as in `MFSet.iso_faceIso_apply_of_eq`. It has the
map of indices of `g`, and the isomorphisms of cells `(n, u) ↦ (g.iso i n, k i n + u)`
(`PLCell.circleShearProd`). -/
@[expose, implicit_reducible]
def circleShearMap
    (hk_face : ∀ {i : B.ι} {s : (B.cell i).Idx} (x : (B.cell i).face s)
      {u : (B'.cell (g.map i)).Idx} (_ : (g.iso i).idxIso s = u)
      (y : (B'.cell (g.map i)).face u) (_ : y.val = g.iso i x.val),
      c i s x + k (B.faceIdx i s) (B.faceIso i s x) = k i x.val + c' (g.map i) u y) :
    B.circleShear c hc hc_top hc_add ⟶ B'.circleShear c' hc' hc'_top hc'_add where
  map := g.map
  iso i := PLCell.circleShearProd (hk i) (g.iso i)
  map_faceIdx i s := (g.map_faceIdx i _).trans
    (congrArg (B'.faceIdx _) (PLCell.circleShearProd_idxIso_apply_fst (hk i) (g.iso i) s).symm)
  faceIso_comp_iso i s := ConcreteCategory.hom_ext (C := PLCell.{0}) _ _ fun x => by
    have hu := PLCell.circleShearProd_idxIso_apply_fst (hk i) (g.iso i) s
    have hy := PLCell.Iso.face_apply_coe (PLCell.circleShearProd (hk i) (g.iso i)) s x
    rw [PLCell.circleShearProd_apply] at hy
    have hidx : B'.faceIdx (g.map i) ((PLCell.circleShearProd (hk i) (g.iso i)).idxIso s).1 =
        g.map (B.faceIdx i (s : (B.cell i).Idx × PLCell.circle.Idx).1) :=
      (congrArg (B'.faceIdx _) hu).trans (g.map_faceIdx i _).symm
    have key : ∀ a b c d e : AddCircle (1 : ℝ), b + a = e + d → a + (b + c) = d + (e + c) := by
      intro a b c d e h
      rw [add_left_comm, ← add_assoc, h, add_comm e d, add_assoc]
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, CategoryTheory.comp_apply,
      circleShear_faceIso, circleShear_faceIso, circleShearFaceIso_apply,
      circleShearFaceIso_apply, PLCell.circleShearProd_apply,
      B'.eqToHom_cell_prod_circle_apply hidx]
    refine Prod.ext ?_ ?_
    · exact g.iso_faceIso_apply_of_eq _ hu.symm hidx _ (congrArg Prod.fst hy)
    · exact (key _ _ _ _ _ (hk_face _ hu.symm _ (congrArg Prod.fst hy))).trans
        (congrArg (HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ))
          (γ := AddCircle (1 : ℝ)) _) (congrArg Prod.snd hy)).symm

variable {hk_face : ∀ {i : B.ι} {s : (B.cell i).Idx} (x : (B.cell i).face s)
      {u : (B'.cell (g.map i)).Idx} (_ : (g.iso i).idxIso s = u)
      (y : (B'.cell (g.map i)).face u) (_ : y.val = g.iso i x.val),
      c i s x + k (B.faceIdx i s) (B.faceIso i s x) = k i x.val + c' (g.map i) u y}

@[simp]
theorem circleShearMap_map (i : B.ι) :
    (circleShearMap (hc := hc) (hc_top := hc_top) (hc_add := hc_add)
      (hc' := hc') (hc'_top := hc'_top) (hc'_add := hc'_add) g k hk hk_face).map i = g.map i :=
  (rfl)

theorem circleShearMap_iso (i : B.ι) :
    (circleShearMap (hc := hc) (hc_top := hc_top) (hc_add := hc_add)
      (hc' := hc') (hc'_top := hc'_top) (hc'_add := hc'_add) g k hk hk_face).iso i =
      PLCell.circleShearProd (hk i) (g.iso i) :=
  (rfl)

-- The sum is written as in `PLCell.circleShear_apply`.
/-- The isomorphism of cells of `MFSet.circleShearMap g k` at `i` maps `(n, u)` to
`(g.iso i n, k i n + u)`. -/
@[simp]
theorem circleShearMap_iso_apply (i : B.ι) (x : (B.cell i).prod PLCell.circle) :
    (circleShearMap (hc := hc) (hc_top := hc_top) (hc_add := hc_add)
      (hc' := hc') (hc'_top := hc'_top) (hc'_add := hc'_add) g k hk hk_face).iso i x =
      ((g.iso i x.1, HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) (k i x.1) x.2) :
        (B'.cell (g.map i)).prod PLCell.circle) :=
  PLCell.circleShearProd_apply (hk i) (g.iso i) x

/-- The morphism of sheared products induced by the identity of `B` and the shifts `0` is the
identity. The morphism and the shifts are given up to equality. -/
theorem circleShearMap_id (g : B ⟶ B) (hg : g = 𝟙 B) (k : (i : B.ι) → B.cell i → AddCircle (1 : ℝ))
    (hk0 : ∀ i n, k i n = 0) (hk : ∀ i, (B.cell i).triangulation.IsPLMap addCircle (k i))
    {hk_face : ∀ {i : B.ι} {s : (B.cell i).Idx} (x : (B.cell i).face s)
      {u : (B.cell (g.map i)).Idx} (_ : (g.iso i).idxIso s = u)
      (y : (B.cell (g.map i)).face u) (_ : y.val = g.iso i x.val),
      c i s x + k (B.faceIdx i s) (B.faceIso i s x) = k i x.val + c (g.map i) u y} :
    circleShearMap (hc := hc) (hc_top := hc_top) (hc_add := hc_add)
      (hc' := hc) (hc'_top := hc_top) (hc'_add := hc_add)
      g k hk hk_face = 𝟙 _ := by
  subst hg
  obtain rfl : k = fun _ _ => 0 := funext₂ hk0
  -- The maps of indices agree by definition.
  refine MFSet.hom_hext_apply (fun _ => rfl) fun i x => heq_of_eq ?_
  refine (circleShearMap_iso_apply (B := B) (B' := B) _ _ _ i x).trans ?_
  refine Eq.trans ?_ (MFSet.id_iso_apply _ i x).symm
  exact Prod.ext (MFSet.id_iso_apply _ _ _) (zero_add (M := AddCircle (1 : ℝ)) _)

/-- The composite of the morphisms of sheared products induced by `(g, k)` and `(g', k')` is the
one induced by `g ≫ g'` and the shifts `n ↦ k i n + k' (g.map i) (g.iso i n)`. The composite
morphism and the sum of the shifts are given up to equality. -/
theorem circleShearMap_comp (g' : B' ⟶ B'') (k' : (i : B'.ι) → B'.cell i → AddCircle (1 : ℝ))
    (hk' : ∀ i, (B'.cell i).triangulation.IsPLMap addCircle (k' i))
    {hk'_face : ∀ {i : B'.ι} {s : (B'.cell i).Idx} (x : (B'.cell i).face s)
      {u : (B''.cell (g'.map i)).Idx} (_ : (g'.iso i).idxIso s = u)
      (y : (B''.cell (g'.map i)).face u) (_ : y.val = g'.iso i x.val),
      c' i s x + k' (B'.faceIdx i s) (B'.faceIso i s x) = k' i x.val + c'' (g'.map i) u y}
    (g'' : B ⟶ B'') (hg : g'' = g ≫ g') (k'' : (i : B.ι) → B.cell i → AddCircle (1 : ℝ))
    (hk'' : ∀ i, (B.cell i).triangulation.IsPLMap addCircle (k'' i))
    (hk_add : ∀ i n, k'' i n = k i n + k' (g.map i) (g.iso i n))
    {hk''_face : ∀ {i : B.ι} {s : (B.cell i).Idx} (x : (B.cell i).face s)
      {u : (B''.cell (g''.map i)).Idx} (_ : (g''.iso i).idxIso s = u)
      (y : (B''.cell (g''.map i)).face u) (_ : y.val = g''.iso i x.val),
      c i s x + k'' (B.faceIdx i s) (B.faceIso i s x) = k'' i x.val + c'' (g''.map i) u y} :
    circleShearMap (hc := hc) (hc_top := hc_top) (hc_add := hc_add)
        (hc' := hc'') (hc'_top := hc''_top) (hc'_add := hc''_add) g'' k'' hk'' hk''_face =
      circleShearMap (hc := hc) (hc_top := hc_top) (hc_add := hc_add)
          (hc' := hc') (hc'_top := hc'_top) (hc'_add := hc'_add) g k hk hk_face ≫
        circleShearMap (hc := hc') (hc_top := hc'_top) (hc_add := hc'_add)
          (hc' := hc'') (hc'_top := hc''_top) (hc'_add := hc''_add) g' k' hk' hk'_face := by
  subst hg
  obtain rfl : k'' = fun i n => k i n + k' (g.map i) (g.iso i n) := funext₂ hk_add
  -- As in `circleShearMap_id`, the maps of indices agree by definition.
  refine MFSet.hom_hext_apply (fun _ => rfl) fun i x => heq_of_eq ?_
  refine (circleShearMap_iso_apply (B := B) (B' := B'') _ _ _ i x).trans ?_
  refine Eq.trans ?_ (MFSet.comp_iso_apply
    (circleShearMap (hc := hc) (hc_top := hc_top) (hc_add := hc_add)
      (hc' := hc') (hc'_top := hc'_top) (hc'_add := hc'_add) g k hk hk_face)
    (circleShearMap (hc := hc') (hc_top := hc'_top) (hc_add := hc'_add)
      (hc' := hc'') (hc'_top := hc''_top) (hc'_add := hc''_add) g' k' hk' hk'_face) i x).symm
  refine Eq.trans ?_ (congrArg _ (circleShearMap_iso_apply g k hk i x)).symm
  refine Eq.trans ?_ (circleShearMap_iso_apply g' k' hk' (g.map i) _).symm
  exact Prod.ext (MFSet.comp_iso_apply g g' i _)
    ((add_assoc (G := AddCircle (1 : ℝ)) _ _ _).trans (add_left_comm _ _ _))

end CircleShearMap

end MFSet

/-! ### Circle MF-sets -/

/-- A **circle MF-set**: an MF-set `base` of bases, a space `space` with a jointly continuous
action of `Circle` whose orbit projection `space → space ⧸ Circle` is a principal
`Circle`-bundle, for each index `i` a continuous map `map i` from the cell of `i` to `space`, and
for each stratum `s` of that cell a piecewise-linear map `faceShift i s` from its face to the
circle, such that `toCircle (faceShift i s x) • map (faceIdx i s) (faceIso i s x) = map i x`. The
index `i` stands for the circle cell `circleCell i` over the cell of `i`, with total cell
`(base.cell i) × S¹` and equivariant map `(n, u) ↦ u • map i n`; its face at `s` is identified
with the circle cell of the face index by `(n, u) ↦ (faceIso i s n, faceShift i s n + u)`
(`CircleMFSet.faceHom`). The action on `space` is free (`HasPrincipalOrbitBundle.isCancelSMul`),
so the face shifts are determined by the maps (`CircleMFSet.faceShift_eq_of_smul_map`).

The principal bundle is `HasPrincipalOrbitBundle Circle space`, stated in Tau Ceti's terms as
for `SymplecticGeometry.principalBundle_milnorOrbitAtlas`: an atlas of local trivializations of
the orbit projection, for which the fibres `SymplecticGeometry.OrbitFiber`, with `Circle` acting
on the right as it acts on the left, form a `TauCeti.PrincipalBundle`. -/
structure CircleMFSet where
  /-- The MF-set of bases. -/
  base : MFSet.{0}
  /-- The space `(ES¹)_Y` with its circle action. -/
  space : Type v
  [topologicalSpace : TopologicalSpace space]
  [mulAction : MulAction Circle space]
  [continuousSMul : ContinuousSMul Circle space]
  /-- The orbit projection of `space` is a principal `Circle`-bundle. -/
  hasPrincipalOrbitBundle : HasPrincipalOrbitBundle Circle space
  /-- The map from the cell of each index to `space`. -/
  map : (i : base.ι) → C(base.cell i, space)
  /-- The shift of the circle coordinate in the identification of each face. -/
  faceShift : (i : base.ι) → (s : (base.cell i).Idx) → (base.cell i).face s → AddCircle (1 : ℝ)
  /-- The face shifts are piecewise linear. -/
  isPLMap_faceShift (i : base.ι) (s : (base.cell i).Idx) :
    ((base.cell i).face s).triangulation.IsPLMap addCircle (faceShift i s)
  /-- The face identifications, followed by the face shifts, commute with the maps to `space`. -/
  smul_map_faceIso (i : base.ι) (s : (base.cell i).Idx) (x : (base.cell i).face s) :
    (faceShift i s x).toCircle • map (base.faceIdx i s) (base.faceIso i s x) = map i x.val

namespace CircleMFSet

attribute [instance] topologicalSpace mulAction continuousSMul

variable (Y : CircleMFSet.{v})

/-- The action of the circle on the space of a circle MF-set is free. -/
instance : IsCancelSMul Circle Y.space :=
  Y.hasPrincipalOrbitBundle.isCancelSMul

/-- The face shift of a circle MF-set at a point is the only element of the circle that carries
the image of the point under the face identification to the point, through the maps to the
space. -/
theorem faceShift_eq_of_smul_map {i : Y.base.ι} {s : (Y.base.cell i).Idx}
    {x : (Y.base.cell i).face s} {c : AddCircle (1 : ℝ)}
    (h : c.toCircle • Y.map (Y.base.faceIdx i s) (Y.base.faceIso i s x) = Y.map i x.val) :
    Y.faceShift i s x = c :=
  AddCircle.toCircle_smul_left_injective one_ne_zero _ ((Y.smul_map_faceIso i s x).trans h.symm)

/-- The face shifts of a circle MF-set vanish at the greatest stratum. -/
@[simp]
theorem faceShift_top (i : Y.base.ι) (x : (Y.base.cell i).face ⊤) : Y.faceShift i ⊤ x = 0 := by
  refine Y.faceShift_eq_of_smul_map ?_
  rw [AddCircle.toCircle_zero, one_smul, Y.base.faceIso_top_apply,
    Y.base.apply_eqToHom_cell (fun j => ⇑(Y.map j)) (Y.base.faceIdx_top i).symm]

/-- The face shifts of a circle MF-set add up along faces of faces: for a point `x` of the face
at `t` of the face at `s` of the cell of `i`, the shift at `s` of `x`, plus the shift at the
image `u` of `t` of the image `y` of `x`, is the shift at `t` of `x`. The strata `u` and `t.val`
and the points `y` and `z` are given up to equality, as in
`MFSet.faceIso_faceIso_apply_of_eq`. -/
theorem faceShift_add_faceShift_of_eq {i : Y.base.ι} {s : (Y.base.cell i).Idx}
    {t : ((Y.base.cell i).face s).Idx} (x : ((Y.base.cell i).face s).face t)
    {u : (Y.base.cell (Y.base.faceIdx i s)).Idx} (hu : (Y.base.faceIso i s).idxIso t = u)
    {w : (Y.base.cell i).Idx} (hw : t.val = w) (y : (Y.base.cell (Y.base.faceIdx i s)).face u)
    (hy : y.val = Y.base.faceIso i s x.val) (z : (Y.base.cell i).face w)
    (hz : z.val = x.val.val) :
    Y.faceShift i s x.val + Y.faceShift (Y.base.faceIdx i s) u y = Y.faceShift i w z := by
  have h : Y.base.faceIdx (Y.base.faceIdx i s) u = Y.base.faceIdx i w := by
    subst hu hw
    exact Y.base.faceIdx_faceIdx i s t
  refine (Y.faceShift_eq_of_smul_map ?_).symm
  rw [← Y.base.faceIso_faceIso_apply_of_eq x hu hw h y hy z hz,
    Y.base.apply_eqToHom_cell (fun j => ⇑(Y.map j)) h,
    AddCircle.toCircle_add, mul_smul, Y.smul_map_faceIso, hy, Y.smul_map_faceIso, hz]

/-- The **circle cell** of an index of a circle MF-set: the cell of the index, with its map to
the space of the circle MF-set. -/
@[expose, implicit_reducible]
def circleCell (i : Y.base.ι) : CircleCell Y.space where
  base := Y.base.cell i
  map := Y.map i

@[simp]
theorem circleCell_base (i : Y.base.ι) : (Y.circleCell i).base = Y.base.cell i :=
  (rfl)

@[simp]
theorem circleCell_map (i : Y.base.ι) : (Y.circleCell i).map = Y.map i :=
  (rfl)

/-- The face identification of a circle MF-set at a stratum `s` of the cell of `i`, as a morphism
of circle cells from the face at `s` of the circle cell of `i` to the circle cell of the face
index, with the face shift at `s`. -/
def faceHom (i : Y.base.ι) (s : (Y.base.cell i).Idx) :
    (Y.circleCell i).face s ⟶ Y.circleCell (Y.base.faceIdx i s) where
  baseIso := Y.base.faceIso i s
  shift := Y.faceShift i s
  isPLMap_shift := Y.isPLMap_faceShift i s
  smul_map_baseIso x := by
    rw [circleCell_map, CircleCell.face_map_apply, circleCell_map, Y.smul_map_faceIso]

@[simp]
theorem faceHom_baseIso (i : Y.base.ι) (s : (Y.base.cell i).Idx) :
    CircleCell.Hom.baseIso (Y.faceHom i s) = Y.base.faceIso i s :=
  (rfl)

@[simp]
theorem faceHom_shift (i : Y.base.ι) (s : (Y.base.cell i).Idx) :
    CircleCell.Hom.shift (Y.faceHom i s) = Y.faceShift i s :=
  (rfl)

/-! ### Morphisms -/

variable {Y} {Y' Y'' Y''' : CircleMFSet.{v}}

/-- A **morphism of circle MF-sets** from `Y` to `Y'`: a continuous equivariant map `spaceMap`
of the spaces, a morphism `base` of the MF-sets of bases, and for each index `i` a
piecewise-linear map `shift i` from the cell of `i` to the circle, such that
`toCircle (shift i n) • Y'.map (base.map i) (base.iso i n) = spaceMap (Y.map i n)`. At each index
it stands for the isomorphism `(n, u) ↦ (base.iso i n, shift i n + u)` of total cells, which
commutes with the equivariant maps after `spaceMap`. -/
structure Hom (Y Y' : CircleMFSet.{v}) where
  /-- The map of spaces. -/
  spaceMap : C(Y.space, Y'.space)
  /-- The map of spaces is equivariant. -/
  spaceMap_smul (g : Circle) (x : Y.space) : spaceMap (g • x) = g • spaceMap x
  /-- The morphism of the MF-sets of bases. -/
  base : Y.base ⟶ Y'.base
  /-- The shift of the circle coordinate at each index. -/
  shift : (i : Y.base.ι) → Y.base.cell i → AddCircle (1 : ℝ)
  /-- The shifts are piecewise linear. -/
  isPLMap_shift (i : Y.base.ι) : (Y.base.cell i).triangulation.IsPLMap addCircle (shift i)
  /-- The isomorphisms of bases, with the shifts, commute with the maps to the spaces. -/
  smul_map (i : Y.base.ι) (n : Y.base.cell i) :
    (shift i n).toCircle • Y'.map (base.map i) (base.iso i n) = spaceMap (Y.map i n)

namespace Hom

/-- Two morphisms of circle MF-sets are equal when their maps of spaces and their morphisms of
bases are: by freeness of the action on the space of the target, these determine the shifts. -/
@[ext]
theorem ext {f g : Hom Y Y'} (h₁ : f.spaceMap = g.spaceMap) (h₂ : f.base = g.base) : f = g := by
  obtain ⟨φ, hφ, b, h, hh, hm⟩ := f
  obtain ⟨φ', hφ', b', h', hh', hm'⟩ := g
  obtain rfl : φ = φ' := h₁
  obtain rfl : b = b' := h₂
  obtain rfl : h = h' := funext₂ fun i n =>
    AddCircle.toCircle_smul_left_injective one_ne_zero _ ((hm i n).trans (hm' i n).symm)
  rfl

/-- The shifts of a morphism of circle MF-sets are compatible with the face shifts: at a point
`x` of the face at `s` of the cell of `i`, the face shift of `Y` at `s`, plus the shift of `f` at
the face index, is the shift of `f` at `i`, plus the face shift of `Y'` at the image `u` of `s`
of the image `y` of `x`. The stratum `u` and the point `y` are given up to equality, as in
`MFSet.iso_faceIso_apply_of_eq`. This follows from the freeness of the action on the space of the
target. -/
theorem shift_faceIso_of_eq (f : Hom Y Y') {i : Y.base.ι} {s : (Y.base.cell i).Idx}
    (x : (Y.base.cell i).face s) {u : (Y'.base.cell (f.base.map i)).Idx}
    (hu : (f.base.iso i).idxIso s = u) (y : (Y'.base.cell (f.base.map i)).face u)
    (hy : y.val = f.base.iso i x.val) :
    Y.faceShift i s x + f.shift (Y.base.faceIdx i s) (Y.base.faceIso i s x) =
      f.shift i x.val + Y'.faceShift (f.base.map i) u y := by
  have h : Y'.base.faceIdx (f.base.map i) u = f.base.map (Y.base.faceIdx i s) := by
    subst hu
    exact (f.base.map_faceIdx i s).symm
  refine (AddCircle.toCircle_smul_left_inj one_ne_zero
    (x := Y'.map (Y'.base.faceIdx (f.base.map i) u) (Y'.base.faceIso _ u y))).1 ?_
  rw [AddCircle.toCircle_add, AddCircle.toCircle_add, mul_smul, mul_smul, Y'.smul_map_faceIso, hy,
    f.smul_map, ← Y'.base.apply_eqToHom_cell (fun j => ⇑(Y'.map j)) h,
    ← f.base.iso_faceIso_apply_of_eq x hu h y hy, f.smul_map,
    ← f.spaceMap_smul, Y.smul_map_faceIso]

end Hom

/-- The morphism of circle MF-sets with map of spaces `φ`, morphism of bases `b` and shift `0`,
for an equivariant `φ` and a `b` whose isomorphisms of cells commute with the maps to the spaces
after `φ`. -/
@[expose]
def Hom.ofBase (φ : C(Y.space, Y'.space)) (hφ : ∀ (g : Circle) x, φ (g • x) = g • φ x)
    (b : Y.base ⟶ Y'.base) (h : ∀ i n, Y'.map (b.map i) (b.iso i n) = φ (Y.map i n)) :
    Hom Y Y' where
  spaceMap := φ
  spaceMap_smul := hφ
  base := b
  shift _ _ := 0
  isPLMap_shift _ := isPLMap_const _ _ 0
  smul_map i n := by rw [AddCircle.toCircle_zero, one_smul, h]

section OfBase

variable (φ : C(Y.space, Y'.space)) (hφ : ∀ (g : Circle) x, φ (g • x) = g • φ x)
  (b : Y.base ⟶ Y'.base) (h : ∀ i n, Y'.map (b.map i) (b.iso i n) = φ (Y.map i n))

@[simp]
theorem Hom.ofBase_spaceMap : (Hom.ofBase φ hφ b h).spaceMap = φ :=
  (rfl)

@[simp]
theorem Hom.ofBase_base : (Hom.ofBase φ hφ b h).base = b :=
  (rfl)

@[simp]
theorem Hom.ofBase_shift_apply (i : Y.base.ι) (n : Y.base.cell i) :
    (Hom.ofBase φ hφ b h).shift i n = 0 :=
  (rfl)

end OfBase

section OfExistsShift

/-- The morphism of circle MF-sets with map of spaces `φ` and morphism of bases `b`, when at
each index `i` some morphism of circle cells from the circle cell of `i` composed with `φ` to the
circle cell of `b.map i` has `b.iso i` as isomorphism of bases. Its shifts are chosen; by
freeness of the action on `Y'.space` they are unique, so the morphism is determined by `φ` and
`b` (`hom_ext`). -/
def Hom.ofExistsShift (φ : C(Y.space, Y'.space)) (hφ : ∀ (g : Circle) x, φ (g • x) = g • φ x)
    (b : Y.base ⟶ Y'.base)
    (h : ∀ i, ∃ u : (Y.circleCell i).postcomp φ ⟶ Y'.circleCell (b.map i),
      CircleCell.Hom.baseIso u = b.iso i) :
    Hom Y Y' where
  spaceMap := φ
  spaceMap_smul := hφ
  base := b
  shift i := CircleCell.Hom.shift (h i).choose
  isPLMap_shift i := CircleCell.Hom.isPLMap_shift (h i).choose
  smul_map i n := by
    have hn := CircleCell.Hom.smul_map_baseIso (h i).choose n
    rwa [(h i).choose_spec, circleCell_map, CircleCell.postcomp_map_apply, circleCell_map] at hn

variable (φ : C(Y.space, Y'.space)) (hφ : ∀ (g : Circle) x, φ (g • x) = g • φ x)
  (b : Y.base ⟶ Y'.base)
  (h : ∀ i, ∃ u : (Y.circleCell i).postcomp φ ⟶ Y'.circleCell (b.map i),
    CircleCell.Hom.baseIso u = b.iso i)

@[simp]
theorem Hom.ofExistsShift_spaceMap : (Hom.ofExistsShift φ hφ b h).spaceMap = φ :=
  (rfl)

@[simp]
theorem Hom.ofExistsShift_base : (Hom.ofExistsShift φ hφ b h).base = b :=
  (rfl)

end OfExistsShift

/-- The identity morphism of a circle MF-set: the identities of the space and of the base, with
shift `0`. -/
@[expose]
protected def Hom.id (Y : CircleMFSet.{v}) : Hom Y Y :=
  -- The index `(𝟙 Y.base).map i` is `i` by `MFSet.id_map`, which `rw` cannot use here since the
  -- isomorphism of cells depends on it.
  Hom.ofBase (ContinuousMap.id _) (fun _ _ => rfl) (𝟙 Y.base) fun i n =>
    congrArg (Y.map i) (CategoryTheory.id_apply n)

/-- The composite of morphisms of circle MF-sets: the composites of the maps of spaces and of the
morphisms of bases, with the shifts `n ↦ shift f i n + shift g (f i) (f n)`. -/
@[expose]
protected def Hom.comp (f : Hom Y Y') (g : Hom Y' Y'') : Hom Y Y'' where
  spaceMap := g.spaceMap.comp f.spaceMap
  spaceMap_smul a x := by
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, f.spaceMap_smul, g.spaceMap_smul]
  base := f.base ≫ g.base
  shift i n := f.shift i n + g.shift (f.base.map i) (f.base.iso i n)
  isPLMap_shift i :=
    (f.isPLMap_shift i).addCircle_add ((g.isPLMap_shift _).comp (PLCell.Iso.isPLMap (f.base.iso i)))
  smul_map i n := by
    -- The index `(f.base ≫ g.base).map i` is `g.base.map (f.base.map i)` by `MFSet.comp_map`,
    -- which `rw` cannot use here since the isomorphism of cells depends on it.
    change (f.shift i n + g.shift (f.base.map i) (f.base.iso i n)).toCircle •
        Y''.map (g.base.map (f.base.map i)) ((f.base.iso i ≫ g.base.iso (f.base.map i)) n) =
      g.spaceMap (f.spaceMap (Y.map i n))
    rw [CategoryTheory.comp_apply, AddCircle.toCircle_add, mul_smul, g.smul_map,
      ← g.spaceMap_smul, f.smul_map]

/-- Circle MF-sets and their morphisms form a category. In each law the maps of spaces agree by
definition, and the morphisms of bases by the laws of the category of MF-sets. -/
instance instCategory : Category CircleMFSet.{v} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext rfl (Category.id_comp _)
  comp_id _ := Hom.ext rfl (Category.comp_id _)
  assoc _ _ _ := Hom.ext rfl (Category.assoc _ _ _)

/-- Two morphisms of circle MF-sets are equal when their maps of spaces and their morphisms of
bases are. -/
@[ext]
theorem hom_ext {f g : Y ⟶ Y'} (h₁ : Hom.spaceMap f = Hom.spaceMap g)
    (h₂ : Hom.base f = Hom.base g) : f = g :=
  Hom.ext h₁ h₂

@[simp]
theorem id_spaceMap (Y : CircleMFSet.{v}) : Hom.spaceMap (𝟙 Y) = ContinuousMap.id _ :=
  (rfl)

@[simp]
theorem id_base (Y : CircleMFSet.{v}) : Hom.base (𝟙 Y) = 𝟙 Y.base :=
  (rfl)

@[simp]
theorem id_shift_apply (Y : CircleMFSet.{v}) (i : Y.base.ι) (n : Y.base.cell i) :
    Hom.shift (𝟙 Y) i n = 0 :=
  (rfl)

@[simp]
theorem comp_spaceMap (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    Hom.spaceMap (f ≫ g) = (Hom.spaceMap g).comp (Hom.spaceMap f) :=
  (rfl)

@[simp]
theorem comp_base (f : Y ⟶ Y') (g : Y' ⟶ Y'') : Hom.base (f ≫ g) = Hom.base f ≫ Hom.base g :=
  (rfl)

@[simp]
theorem comp_shift_apply (f : Y ⟶ Y') (g : Y' ⟶ Y'') (i : Y.base.ι) (n : Y.base.cell i) :
    Hom.shift (f ≫ g) i n =
      Hom.shift f i n + Hom.shift g ((Hom.base f).map i) ((Hom.base f).iso i n) :=
  (rfl)

/-- The isomorphism of circle MF-sets with forward morphism `f`, for a morphism `f` whose map of
spaces is a homeomorphism `e` and whose morphism of bases has an inverse `g`. Its inverse has map
of spaces `e.symm`, morphism of bases `g`, and at an index `j` the shift
`n ↦ -shift f (g j) (g n)`. -/
@[expose]
def isoOfHom (f : Y ⟶ Y') (e : Y.space ≃ₜ Y'.space) (he : ⇑e = ⇑(Hom.spaceMap f))
    (g : Y'.base ⟶ Y.base) (hfg : Hom.base f ≫ g = 𝟙 Y.base) (hgf : g ≫ Hom.base f = 𝟙 Y'.base) :
    Y ≅ Y' where
  hom := f
  inv :=
    { spaceMap := e.symm.toContinuousMap
      spaceMap_smul a x := by
        rw [Homeomorph.coe_toContinuousMap, e.symm_apply_eq, he, Hom.spaceMap_smul, ← he,
          e.apply_symm_apply]
      base := g
      shift j n := -Hom.shift f (g.map j) (g.iso j n)
      isPLMap_shift j :=
        ((Hom.isPLMap_shift f _).comp (PLCell.Iso.isPLMap (g.iso j))).addCircle_neg
      smul_map j n := by
        -- The image of `j` under `g`, followed by `Hom.base f`, is `j`.
        have key : Y'.map ((Hom.base f).map (g.map j)) ((Hom.base f).iso _ (g.iso j n)) =
            Y'.map j n := by
          rw [MFSet.iso_iso_apply_of_comp_eq_id hgf]
          exact Y'.base.apply_eqToHom_cell (fun k => ⇑(Y'.map k))
            (MFSet.Hom.congr_map hgf j).symm n
        rw [Homeomorph.coe_toContinuousMap, e.eq_symm_apply, he, Hom.spaceMap_smul,
          ← Hom.smul_map f, ← mul_smul, AddCircle.toCircle_neg, inv_mul_cancel, one_smul, key] }
  hom_inv_id := hom_ext (by
      ext x
      rw [comp_spaceMap, ContinuousMap.comp_apply, ← congrFun he x]
      exact e.symm_apply_apply x) hfg
  inv_hom_id := hom_ext (by
      ext x
      rw [comp_spaceMap, ContinuousMap.comp_apply, ← congrFun he]
      exact e.apply_symm_apply x) hgf

section IsoOfHom

variable (f : Y ⟶ Y') (e : Y.space ≃ₜ Y'.space) (he : ⇑e = ⇑(Hom.spaceMap f))
  (g : Y'.base ⟶ Y.base) (hfg : Hom.base f ≫ g = 𝟙 Y.base) (hgf : g ≫ Hom.base f = 𝟙 Y'.base)

@[simp]
theorem isoOfHom_hom : (isoOfHom f e he g hfg hgf).hom = f :=
  (rfl)

@[simp]
theorem isoOfHom_inv_spaceMap :
    Hom.spaceMap (isoOfHom f e he g hfg hgf).inv = e.symm.toContinuousMap :=
  (rfl)

@[simp]
theorem isoOfHom_inv_base : Hom.base (isoOfHom f e he g hfg hgf).inv = g :=
  (rfl)

@[simp]
theorem isoOfHom_inv_shift_apply (j : Y'.base.ι) (n : Y'.base.cell j) :
    Hom.shift (isoOfHom f e he g hfg hgf).inv j n = -Hom.shift f (g.map j) (g.iso j n) :=
  (rfl)

end IsoOfHom

/-- The isomorphism of circle MF-sets with shift `0` given by an equivariant homeomorphism `e` of
the spaces and an isomorphism `b` of the MF-sets of bases whose isomorphisms of cells commute with
the maps to the spaces after `e`: the isomorphism `isoOfHom` with forward morphism `Hom.ofBase` of
`e` and `b.hom`. -/
@[expose]
def isoOfBaseIso (e : Y.space ≃ₜ Y'.space) (he : ∀ (g : Circle) x, e (g • x) = g • e x)
    (b : Y.base ≅ Y'.base) (h : ∀ i n, Y'.map (b.hom.map i) (b.hom.iso i n) = e (Y.map i n)) :
    Y ≅ Y' :=
  isoOfHom (Hom.ofBase e.toContinuousMap he b.hom h) e rfl b.inv b.hom_inv_id b.inv_hom_id

section IsoOfBaseIso

variable (e : Y.space ≃ₜ Y'.space) (he : ∀ (g : Circle) x, e (g • x) = g • e x)
  (b : Y.base ≅ Y'.base) (h : ∀ i n, Y'.map (b.hom.map i) (b.hom.iso i n) = e (Y.map i n))

@[simp]
theorem isoOfBaseIso_hom_spaceMap :
    Hom.spaceMap (isoOfBaseIso e he b h).hom = e.toContinuousMap :=
  (rfl)

@[simp]
theorem isoOfBaseIso_hom_base : Hom.base (isoOfBaseIso e he b h).hom = b.hom :=
  (rfl)

@[simp]
theorem isoOfBaseIso_hom_shift_apply (i : Y.base.ι) (n : Y.base.cell i) :
    Hom.shift (isoOfBaseIso e he b h).hom i n = 0 :=
  (rfl)

@[simp]
theorem isoOfBaseIso_inv_spaceMap :
    Hom.spaceMap (isoOfBaseIso e he b h).inv = e.symm.toContinuousMap :=
  (rfl)

@[simp]
theorem isoOfBaseIso_inv_base : Hom.base (isoOfBaseIso e he b h).inv = b.inv :=
  (rfl)

@[simp]
theorem isoOfBaseIso_inv_shift_apply (i : Y'.base.ι) (n : Y'.base.cell i) :
    Hom.shift (isoOfBaseIso e he b h).inv i n = 0 :=
  (isoOfHom_inv_shift_apply _ _ _ _ _ _ i n).trans (neg_eq_zero.2 (Hom.ofBase_shift_apply ..))

end IsoOfBaseIso

/-- The functor that sends a circle MF-set to its MF-set of bases, and a morphism to its morphism
of bases. -/
@[expose, implicit_reducible]
def baseFunctor : CircleMFSet.{v} ⥤ MFSet.{0} where
  obj Y := Y.base
  map f := Hom.base f
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
theorem baseFunctor_obj (Y : CircleMFSet.{v}) : baseFunctor.obj Y = Y.base :=
  (rfl)

@[simp]
theorem baseFunctor_map (f : Y ⟶ Y') : baseFunctor.map f = Hom.base f :=
  (rfl)

/-! ### The MF-set of total cells -/

section ToMFSet

variable (Y)

/-- The **MF-set of total cells** of a circle MF-set: its indices are those of the MF-set of
bases, the cell of `i` is the total cell `(base.cell i) × S¹` of the circle cell of `i`, the face
of that cell at `s` has the face index of `i` at `s.1`, and it is identified with the cell of that
index by `(n, u) ↦ (faceIso i s.1 n, faceShift i s.1 n + u)` (`CircleMFSet.toMFSet_faceIso_apply`).
It is the sheared product `MFSet.circleShear` of `Y.base` with the circle along the face shifts.
-/
@[expose, implicit_reducible]
def toMFSet : MFSet.{0} :=
  Y.base.circleShear Y.faceShift Y.isPLMap_faceShift Y.faceShift_top
    fun x => Y.faceShift_add_faceShift_of_eq x

@[simp]
theorem toMFSet_ι : Y.toMFSet.ι = Y.base.ι :=
  (rfl)

/-- The cell of `i` in the MF-set of total cells is the total cell of the circle cell of `i`. -/
@[simp]
theorem toMFSet_cell (i : Y.toMFSet.ι) : Y.toMFSet.cell i = (Y.circleCell i).total :=
  (rfl)

@[simp]
theorem toMFSet_faceIdx (i : Y.toMFSet.ι) (s : (Y.toMFSet.cell i).Idx) :
    Y.toMFSet.faceIdx i s = Y.base.faceIdx i (s : (Y.base.cell i).Idx × PLCell.circle.Idx).1 :=
  (rfl)

theorem toMFSet_faceIso (i : Y.toMFSet.ι) (s : (Y.toMFSet.cell i).Idx) :
    Y.toMFSet.faceIso i s = Y.base.circleShearFaceIso Y.faceShift Y.isPLMap_faceShift i s :=
  (rfl)

variable {Y}

-- The sum is written as in `PLCell.circleShear_apply`.
/-- The face identification of the MF-set of total cells maps `(n, u)` to
`(faceIso i s.1 n, faceShift i s.1 n + u)`. -/
theorem toMFSet_faceIso_apply (i : Y.base.ι) (s : (Y.circleCell i).total.Idx)
    (x : (Y.circleCell i).total.face s) :
    Y.toMFSet.faceIso i s x =
      ((Y.base.faceIso i _ ⟨x.val.1, (PLCell.prod_stratum_le_iff.1 x.property).1⟩,
        HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ))
          (Y.faceShift i _ ⟨x.val.1, (PLCell.prod_stratum_le_iff.1 x.property).1⟩) x.val.2) :
        (Y.circleCell
          (Y.base.faceIdx i (s : (Y.base.cell i).Idx × PLCell.circle.Idx).1)).total) := by
  rw [toMFSet_faceIso, MFSet.circleShearFaceIso_apply]

/-- The face identification of total cells at the stratum `(s, ⊤)` sends the stratum `(u, ⊤)` of
its face to `(Y.base.faceIso i s u, ⊤)`. -/
theorem toMFSet_faceIso_idxIso_mk_top (i : Y.base.ι) (s : (Y.base.cell i).Idx)
    (u : ((Y.base.cell i).face s).Idx) :
    (Y.toMFSet.faceIso i ((s, ⊤) : _ × PLCell.circle.Idx)).idxIso
        ⟨((u.val, ⊤) : _ × PLCell.circle.Idx), ⟨u.property, le_rfl⟩⟩ =
      (((Y.base.faceIso i s).idxIso u, ⊤) : _ × PLCell.circle.Idx) := by
  rw [toMFSet_faceIso]
  exact MFSet.circleShearFaceIso_idxIso_mk_top i s u

/-- The face identification of total cells of a circle MF-set commutes with the equivariant maps
of the circle cells. -/
@[simp]
theorem totalMap_toMFSet_faceIso_apply (i : Y.base.ι) (s : (Y.circleCell i).total.Idx)
    (p : (Y.circleCell i).total.face s) :
    (Y.circleCell (Y.base.faceIdx i (s : (Y.base.cell i).Idx × PLCell.circle.Idx).1)).totalMap
        (Y.toMFSet.faceIso i s p) =
      (Y.circleCell i).totalMap p.val := by
  rw [toMFSet_faceIso_apply, CircleCell.totalMap_apply, CircleCell.totalMap_apply]
  simp only [circleCell_map]
  rw [AddCircle.toCircle_add, mul_comm, mul_smul]
  exact congrArg _ (Y.smul_map_faceIso i _ _)

end ToMFSet

/-! ### The forgetful functor to MF-sets -/

/-- A morphism `f` of circle MF-sets at an index `i`, as a morphism of circle cells: from the
circle cell of `i` composed with the map of spaces of `f` (`CircleCell.postcomp`) to the circle
cell of the image of `i`, with the isomorphism of bases of `f` at `i` and the shift of `f` at `i`.
-/
@[expose]
def Hom.cellHom (f : Y ⟶ Y') (i : Y.base.ι) :
    (Y.circleCell i).postcomp (Hom.spaceMap f) ⟶ Y'.circleCell ((Hom.base f).map i) where
  baseIso := (Hom.base f).iso i
  shift := Hom.shift f i
  isPLMap_shift := Hom.isPLMap_shift f i
  smul_map_baseIso := Hom.smul_map f i

@[simp]
theorem Hom.cellHom_baseIso (f : Y ⟶ Y') (i : Y.base.ι) :
    CircleCell.Hom.baseIso (Hom.cellHom f i) = (Hom.base f).iso i :=
  (rfl)

@[simp]
theorem Hom.cellHom_shift (f : Y ⟶ Y') (i : Y.base.ι) :
    CircleCell.Hom.shift (Hom.cellHom f i) = Hom.shift f i :=
  (rfl)

/-- At each index, the identity of a circle MF-set is the identity of its circle cell. -/
theorem Hom.cellHom_id (Y : CircleMFSet.{v}) (i : Y.base.ι) :
    Hom.cellHom (𝟙 Y) i = 𝟙 (Y.circleCell i) :=
  CircleCell.hom_ext ((cellHom_baseIso _ i).trans (MFSet.id_iso Y.base i))
    (funext fun n => (congrFun (cellHom_shift _ i) n).trans (id_shift_apply Y i n))

/-- At each index, a composite of morphisms of circle MF-sets is the composite of the morphism of
circle cells of `f`, composed with the map of spaces of `g` (`CircleCell.Hom.postcomp`), and
the morphism of circle cells of `g` at the image index, up to the equalities of the circle cells
at the ends (`CircleCell.postcomp_postcomp`, `MFSet.comp_map`). -/
theorem Hom.cellHom_comp (f : Y ⟶ Y') (g : Y' ⟶ Y'') (i : Y.base.ι) :
    Hom.cellHom (f ≫ g) i =
      eqToHom (by rw [CircleCell.postcomp_postcomp, comp_spaceMap]) ≫
        CircleCell.Hom.postcomp (Hom.cellHom f i) (Hom.spaceMap_smul g) ≫
          Hom.cellHom g ((Hom.base f).map i) ≫
            eqToHom (by rw [comp_base, MFSet.comp_map]) := by
  refine CircleCell.hom_ext ?_ (funext fun n => ?_)
  · rw [CircleCell.comp_baseIso, CircleCell.comp_baseIso, CircleCell.comp_baseIso,
      CircleCell.eqToHom_baseIso, CircleCell.eqToHom_baseIso, CircleCell.Hom.postcomp_baseIso,
      cellHom_baseIso, cellHom_baseIso, cellHom_baseIso]
    -- Both equalities of bases hold by definition, which `rw` does not see through.
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact MFSet.comp_iso (Hom.base f) (Hom.base g) i
  · simp only [cellHom_shift, CircleCell.comp_shift_apply, CircleCell.eqToHom_shift_apply,
      CircleCell.Hom.postcomp_shift, CircleCell.eqToHom_baseIso, CircleCell.Hom.postcomp_baseIso,
      cellHom_baseIso, PLCell.eqToHom_apply, cast_eq, comp_shift_apply, zero_add, add_zero]

/-- The first coordinate of the image of a stratum under the isomorphism of total cells of
`Hom.cellHom f i` is its image under the isomorphism of bases of `f` at `i`. -/
theorem Hom.totalIso_cellHom_idxIso_apply_fst (f : Y ⟶ Y') (i : Y.base.ι)
    (s : (Y.circleCell i).total.Idx) :
    ((CircleCell.Hom.totalIso (Hom.cellHom f i)).idxIso s :
        (Y'.base.cell _).Idx × PLCell.circle.Idx).1 =
      ((Hom.base f).iso i).idxIso (s : (Y.base.cell i).Idx × PLCell.circle.Idx).1 := by
  rw [CircleCell.Hom.totalIso_def, PLCell.circleShearProd_idxIso_apply_fst, cellHom_baseIso]

-- The sum is written as in `PLCell.circleShear_apply`.
/-- The isomorphism of total cells of `Hom.cellHom f i` maps `(n, u)` to
`(base.iso i n, shift i n + u)`. -/
theorem Hom.totalIso_cellHom_apply (f : Y ⟶ Y') (i : Y.base.ι) (p : (Y.circleCell i).total) :
    CircleCell.Hom.totalIso (Hom.cellHom f i) p =
      (((Hom.base f).iso i p.1, HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ))
        (Hom.shift f i p.1) p.2) : (Y'.circleCell ((Hom.base f).map i)).total) := by
  rw [CircleCell.Hom.totalIso_def, PLCell.circleShearProd_apply, cellHom_baseIso, cellHom_shift]

/-- The morphism of MF-sets of total cells induced by a morphism `f` of circle MF-sets: the map
of indices of its morphism of bases, with the isomorphisms `(n, u) ↦ (base.iso i n, shift i n + u)`
of total cells. It is the morphism of sheared products `MFSet.circleShearMap` of the morphism of
bases and the shifts of `f`, which are compatible with the face shifts by
`CircleMFSet.Hom.shift_faceIso_of_eq`. -/
@[expose, implicit_reducible]
def Hom.toMFSet (f : Y ⟶ Y') : Y.toMFSet ⟶ Y'.toMFSet :=
  MFSet.circleShearMap (Hom.base f) (Hom.shift f) (Hom.isPLMap_shift f)
    fun x _ hu y hy => Hom.shift_faceIso_of_eq f x hu y hy

@[simp]
theorem Hom.toMFSet_map (f : Y ⟶ Y') (i : Y.toMFSet.ι) :
    (Hom.toMFSet f).map i = (Hom.base f).map i :=
  (rfl)

theorem Hom.toMFSet_iso (f : Y ⟶ Y') (i : Y.toMFSet.ι) :
    (Hom.toMFSet f).iso i = CircleCell.Hom.totalIso (Hom.cellHom f i) :=
  (rfl)

/-- The **forgetful functor** from circle MF-sets to MF-sets, which sends a circle MF-set to its
MF-set of total cells (`CircleMFSet.toMFSet`). -/
@[expose]
def forget : CircleMFSet.{v} ⥤ MFSet.{0} where
  obj Y := Y.toMFSet
  map f := Hom.toMFSet f
  map_id Y := MFSet.circleShearMap_id _ (id_base Y) _ (id_shift_apply Y) _
  map_comp f g := MFSet.circleShearMap_comp _ _ _ _ _ _ _ (comp_base f g) _ _
    (comp_shift_apply f g)

@[simp]
theorem forget_obj (Y : CircleMFSet.{v}) : forget.obj Y = Y.toMFSet :=
  (rfl)

@[simp]
theorem forget_map (f : Y ⟶ Y') : forget.map f = Hom.toMFSet f :=
  (rfl)

/-! ### An example -/

/-- A circle MF-set with one index: the MF-set of the point (`MFSet.point`) as base, Milnor's
total space of the circle as space, whose orbit projection is a principal bundle by
`SymplecticGeometry.principalBundle_milnorOrbitAtlas`, the constant map to its base point, and
face shifts `0`. -/
example : CircleMFSet.{0} where
  base := MFSet.point
  space := MilnorTotalSpace Circle
  hasPrincipalOrbitBundle :=
    .intro _ (principalBundle_milnorOrbitAtlas id continuous_id fun _ _ => rfl)
  map _ := ContinuousMap.const _ default
  faceShift _ _ _ := 0
  isPLMap_faceShift _ _ := isPLMap_const _ _ 0
  smul_map_faceIso _ _ _ := by rw [AddCircle.toCircle_zero, one_smul]; rfl

end CircleMFSet

end SymplecticGeometry

end
