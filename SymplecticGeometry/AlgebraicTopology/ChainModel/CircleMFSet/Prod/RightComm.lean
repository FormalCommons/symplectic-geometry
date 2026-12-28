/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prod.Assoc
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prod.MixedAssoc

/-!
# The mixed associator `(Y × M) × Y' ≅ (Y × Y') × M` of circle MF-sets

For circle MF-sets `Y`, `Y'` and an MF-set `M`,
`SymplecticGeometry.CircleMFSet.prodMFSetRightComm Y M Y'` is the isomorphism
`(Y.prodMFSet M).prod Y' ≅ (Y.prod Y').prodMFSet M` of circle MF-sets, which moves the MF-set
factor `M` past the second circle MF-set. Its map of spaces is the identity of
`Y.space × Y'.space`, its shift is `0`, and its morphism of MF-sets of bases is the isomorphism
`SymplecticGeometry.CircleMFSet.prodBaseRightComm Y M Y'` from `(Y.prodMFSet M).prodBase Y'` to
`(Y.prodBase Y').prod M`. That one acts on indices by `((i, m), i') ↦ ((i, i'), m)`, and at each
index by the isomorphism of bases `SymplecticGeometry.CircleCell.prodCellRightCommBaseIso`,
`(((n, p), n'), u) ↦ (((n, n'), u), p)`, of the mixed interchange of circle cells
`SymplecticGeometry.CircleCell.prodCellRightComm`
(`SymplecticGeometry.CircleMFSet.prodMFSetRightComm_hom_cellHom`). Since `M` carries no circle
coordinate, no circle shear is involved: the circle coordinate of a point is kept, and the face
identifications on both sides shear it by the same difference of the face shifts of `Y` and `Y'`.
Their compatibility (`prodBaseRightComm_faceIso_comp_iso`) is checked directly on the points of
the faces, once a stratum is split into strata of the three cells and of the circle, so the proof
does not go through the face lemma
`SymplecticGeometry.CircleCell.prodCellRightCommBaseIso_face_comp_faceProdIso` as that of
`SymplecticGeometry.CircleMFSet.prodBaseAssoc` goes through its analogue.

The isomorphism is natural in `Y`, `Y'` and `M`
(`SymplecticGeometry.CircleMFSet.prodMap_prodMFSetMap_comp_prodMFSetRightComm_hom`): on spaces
both ways are `f × f'`, and on the MF-sets of bases both ways change the circle coordinate by the
difference of the shifts of `f` and `f'`
(`SymplecticGeometry.CircleMFSet.prodBaseMap_prodMFSetMap_comp_prodBaseRightComm_hom`).

The forgetful functor carries the isomorphism to the interchange of the factors `M` and
`forget.obj Y'` of MF-sets, written as `MFSet.prodAssoc`, then `MFSet.prodComm` on the second
factor, then the inverse of `MFSet.prodAssoc`, through the comparisons
`SymplecticGeometry.CircleMFSet.forgetProdIso` and
`SymplecticGeometry.CircleMFSet.forgetProdMFSetIso`
(`SymplecticGeometry.CircleMFSet.forgetProdIso_hom_comp_prodMFSetRightComm_hom`): at each index
this is `SymplecticGeometry.CircleCell.prodCellRightComm_totalIso_comp_prodCellTotalIso`, since
`PLCell.prodRightComm` is that composite of associators and the symmetry of cells. The statement
and its proof follow `SymplecticGeometry.CircleMFSet.forgetProdIso_hom_comp_prodAssoc_hom` in
`CircleMFSet/Prod/Assoc.lean`.

The isomorphism is compatible with the other associators: four coherence diagrams hold, each
first on the MF-sets of bases and then for circle MF-sets:

* With the associator `SymplecticGeometry.CircleMFSet.prodMFSetAssoc` of products with MF-sets,
  the pentagon on `((Y × M) × M') × Y'`
  (`SymplecticGeometry.CircleMFSet.prodMFSetRightComm_prodMFSetAssoc_pentagon`).
* With the other mixed associator `SymplecticGeometry.CircleMFSet.prodMFSetProdAssoc`,
  `prodMFSetAssoc` and the symmetry `SymplecticGeometry.MFSet.prodComm` of MF-sets, a diagram on
  `((Y × M) × Y') × M'` that ends at `(Y × Y') × (M' × M)`
  (`SymplecticGeometry.CircleMFSet.prodMFSetRightComm_prodMFSetProdAssoc_prodComm`). One way
  moves `M` past `Y' × M'`, and with it past `M'`; the other moves `M` past `Y'` only, so the two
  MF-set factors come out in the other order and are swapped by `MFSet.prodComm`.
* With the associator `SymplecticGeometry.CircleMFSet.prodAssoc` of circle MF-sets, the pentagon
  on `((Y × M) × Y') × Y''`
  (`SymplecticGeometry.CircleMFSet.prodMFSetRightComm_prodAssoc_pentagon`).
* With `prodAssoc` and `prodMFSetProdAssoc`, the hexagon on `((Y × Y') × M) × Y''`
  (`SymplecticGeometry.CircleMFSet.prodMFSetRightComm_prodMFSetProdAssoc_hexagon`).

On spaces both ways are the same map by definition. On the MF-sets of bases the two composites
are compared on points of cells, as in `SymplecticGeometry.CircleMFSet.prodBaseAssoc_pentagon`,
whose proof these follow: the associators and identities involved have shift `0`, so the circle
coordinates change only by the shear of `prodBaseAssoc`, where it occurs, the same on both sides.

This is one of the associators that mix the product of two $S^1$-MF-sets with the product of an
$S^1$-MF-set and an MF-set, for the products of Pardon [Pardon2016, §8.7]. The construction
follows that of `SymplecticGeometry.CircleMFSet.prodAssoc` in `CircleMFSet/Prod/Assoc.lean` and
of `SymplecticGeometry.CircleMFSet.prodBaseAssoc` in `CircleMFSet/Prod/Base.lean`.

## Main definitions

* `SymplecticGeometry.CircleMFSet.prodBaseRightComm`: the isomorphism of MF-sets of bases
  `(Y × M).prodBase Y' ≅ (Y.prodBase Y') × M`.
* `SymplecticGeometry.CircleMFSet.prodMFSetRightComm`: the isomorphism of circle MF-sets
  `(Y × M) × Y' ≅ (Y × Y') × M`.

## Main results

* `SymplecticGeometry.CircleMFSet.prodMFSetRightComm_hom_cellHom`: at each index, the isomorphism
  is the mixed interchange `SymplecticGeometry.CircleCell.prodCellRightComm` of circle cells.
* `SymplecticGeometry.CircleMFSet.prodMap_prodMFSetMap_comp_prodMFSetRightComm_hom`: its
  naturality.
* `SymplecticGeometry.CircleMFSet.forgetProdIso_hom_comp_prodMFSetRightComm_hom`: the comparisons
  with the forgetful functor carry it to the interchange of factors of MF-sets.
* `SymplecticGeometry.CircleMFSet.prodMFSetRightComm_prodMFSetAssoc_pentagon`,
  `SymplecticGeometry.CircleMFSet.prodMFSetRightComm_prodMFSetProdAssoc_prodComm`,
  `SymplecticGeometry.CircleMFSet.prodMFSetRightComm_prodAssoc_pentagon` and
  `SymplecticGeometry.CircleMFSet.prodMFSetRightComm_prodMFSetProdAssoc_hexagon`: its coherence
  with the associators `prodMFSetAssoc`, `prodAssoc` and `prodMFSetProdAssoc` and the symmetry
  `MFSet.prodComm`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

namespace CircleMFSet

universe v v'

/-! ### The isomorphism of MF-sets of bases -/

section Base

variable (Y : CircleMFSet.{v}) (M : MFSet.{0}) (Y' : CircleMFSet.{v'})

/-- The interchange of indices sends face indices to face indices: `prodCellRightCommBaseIso`
keeps the strata of the cells of the three factors
(`CircleCell.prodCellRightCommBaseIso_idxIso_apply_mk`). -/
private theorem prodBaseRightComm_map_faceIdx (p : (Y.base.ι × M.ι) × Y'.base.ι)
    (s : (((Y.prodMFSet M).prodBase Y').cell p).Idx) :
    (((((Y.prodMFSet M).prodBase Y').faceIdx p s).1.1,
        (((Y.prodMFSet M).prodBase Y').faceIdx p s).2),
        (((Y.prodMFSet M).prodBase Y').faceIdx p s).1.2) =
      ((Y.prodBase Y').prod M).faceIdx ((p.1.1, p.2), p.1.2)
        ((CircleCell.prodCellRightCommBaseIso (Y.circleCell p.1.1) (Y'.circleCell p.2)
          (M.cell p.1.2)).idxIso s) := by
  obtain ⟨⟨⟨s₁, t⟩, s₂⟩, r⟩ := s
  rw [CircleCell.prodCellRightCommBaseIso_idxIso_apply_mk]
  -- Both sides are `((Y.base.faceIdx p.1.1 s₁, Y'.base.faceIdx p.2 s₂), M.faceIdx p.1.2 t)` by
  -- the definitions of `prodBase`, `prodMFSet` and `MFSet.prod`.
  rfl

/-- The isomorphisms `prodCellRightCommBaseIso` are compatible with the face identifications:
both ways send a point `(((n, m), n'), u)` of the face at a stratum `s` to
`(((φ n, φ' n'), a n - a' n' + u), ψ m)`, where `φ`, `φ'` and `ψ` are the face identifications
of `Y.base`, `Y'.base` and `M`, and `a`, `a'` the face shifts of `Y` and `Y'`. -/
private theorem prodBaseRightComm_faceIso_comp_iso (p : (Y.base.ι × M.ι) × Y'.base.ι)
    (s : (((Y.prodMFSet M).prodBase Y').cell p).Idx) :
    ((Y.prodMFSet M).prodBase Y').faceIso p s ≫
        CircleCell.prodCellRightCommBaseIso
          (Y.circleCell (((Y.prodMFSet M).prodBase Y').faceIdx p s).1.1)
          (Y'.circleCell (((Y.prodMFSet M).prodBase Y').faceIdx p s).2)
          (M.cell (((Y.prodMFSet M).prodBase Y').faceIdx p s).1.2) =
      PLCell.Iso.face (CircleCell.prodCellRightCommBaseIso (Y.circleCell p.1.1)
          (Y'.circleCell p.2) (M.cell p.1.2)) s ≫
        ((Y.prodBase Y').prod M).faceIso ((p.1.1, p.2), p.1.2)
          ((CircleCell.prodCellRightCommBaseIso (Y.circleCell p.1.1) (Y'.circleCell p.2)
            (M.cell p.1.2)).idxIso s) ≫
        eqToHom (congrArg ((Y.prodBase Y').prod M).cell
          (prodBaseRightComm_map_faceIdx Y M Y' p s).symm) := by
  obtain ⟨⟨⟨s₁, t⟩, s₂⟩, r⟩ := s
  obtain rfl : r = ⊤ := Subsingleton.elim _ _
  rw [dcongr_arg (((Y.prodBase Y').prod M).faceIso ((p.1.1, p.2), p.1.2))
    (CircleCell.prodCellRightCommBaseIso_idxIso_apply_mk (Y.circleCell p.1.1)
      (Y'.circleCell p.2) (M.cell p.1.2) s₁ t s₂ ⊤)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  simp only [CategoryTheory.comp_apply]
  rw [CircleCell.prodCellRightCommBaseIso_apply, MFSet.prod_faceIso_apply, prodBase_faceIso_apply]
  have hy := PLCell.eqToHom_face_apply_coe
    (X := ((Y.prodBase Y').prod M).cell ((p.1.1, p.2), p.1.2))
    (CircleCell.prodCellRightCommBaseIso_idxIso_apply_mk (Y.circleCell p.1.1)
      (Y'.circleCell p.2) (M.cell p.1.2) s₁ t s₂ ⊤)
    (PLCell.Iso.face (CircleCell.prodCellRightCommBaseIso (Y.circleCell p.1.1)
      (Y'.circleCell p.2) (M.cell p.1.2)) (((s₁, t), s₂), ⊤) x)
  rw [PLCell.Iso.face_apply_coe, CircleCell.prodCellRightCommBaseIso_apply] at hy
  have h₁ := (congrArg (fun z => z.1.1.1) hy).symm
  have h₂ := (congrArg (fun z => z.1.1.2) hy).symm
  have hY := prodBase_faceIso_apply Y Y' (p.1.1, p.2) ((s₁, s₂), ⊤)
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_
  · refine (congrArg Prod.fst (MFSet.prod_faceIso_apply Y.base M p.1 (s₁, t) _)).trans ?_
    exact (congrArg _ (Subtype.ext h₁)).trans (congrArg (fun z => z.1.1) (hY _)).symm
  · exact (congrArg _ (Subtype.ext h₂)).trans (congrArg (fun z => z.1.2) (hY _)).symm
  · refine Eq.trans ?_ (congrArg (fun z => z.2) (hY _)).symm
    exact congrArg₂ (· + ·) (congrArg₂ (· - ·)
      ((prodMFSet_faceShift_apply Y M p.1 (s₁, t) _).trans
        (congrArg (Y.faceShift p.1.1 s₁)
          (Subtype.ext ((PLCell.faceProdIso_apply_fst_coe _).trans h₁))))
      (congrArg (Y'.faceShift p.2 s₂) (Subtype.ext h₂))) (congrArg (fun z => z.1.2) hy).symm
  · exact (congrArg Prod.snd (MFSet.prod_faceIso_apply Y.base M p.1 (s₁, t) _)).trans
      (congrArg _ (Subtype.ext (congrArg (fun z => z.2) hy).symm))

/-- The **isomorphism of MF-sets of bases of the mixed associator**
`(Y.prodMFSet M).prodBase Y' ≅ (Y.prodBase Y').prod M`: it acts on indices by
`((i, m), i') ↦ ((i, i'), m)`, and at the index `((i, m), i')` by the isomorphism of bases
`CircleCell.prodCellRightCommBaseIso`, `(((n, p), n'), u) ↦ (((n, n'), u), p)`, of the circle
cells of `i` and `i'` and the cell of `m`. Its inverse is given by `MFSet.isoOfEquiv`. -/
-- Exposed and `implicit_reducible`, as `prodBaseAssoc`, so that the isomorphisms of cells at an
-- index unfold to `CircleCell.prodCellRightCommBaseIso` and its inverse when implicit arguments
-- are unified.
@[expose, implicit_reducible]
def prodBaseRightComm : (Y.prodMFSet M).prodBase Y' ≅ (Y.prodBase Y').prod M :=
  MFSet.isoOfEquiv
    { map p := ((p.1.1, p.2), p.1.2)
      iso p := CircleCell.prodCellRightCommBaseIso (Y.circleCell p.1.1) (Y'.circleCell p.2)
        (M.cell p.1.2)
      map_faceIdx := by exact prodBaseRightComm_map_faceIdx Y M Y'
      faceIso_comp_iso := by exact prodBaseRightComm_faceIso_comp_iso Y M Y' }
    -- The interchange of indices, written out so that its inverse reduces when implicit arguments
    -- are unified, as in `prodBaseAssoc`.
    { toFun p := ((p.1.1, p.2), p.1.2)
      invFun q := ((q.1.1, q.2), q.1.2) } fun _ => rfl

/-- The isomorphism of MF-sets of bases of the mixed associator acts on indices by
`((i, m), i') ↦ ((i, i'), m)`. -/
@[simp]
theorem prodBaseRightComm_hom_map (p : (Y.base.ι × M.ι) × Y'.base.ι) :
    (prodBaseRightComm Y M Y').hom.map p = ((p.1.1, p.2), p.1.2) :=
  (rfl)

/-- The isomorphism of cells at `p` of the isomorphism of MF-sets of bases of the mixed associator
is `CircleCell.prodCellRightCommBaseIso` of the circle cells of `p.1.1` and `p.2` and the cell of
`p.1.2`. -/
@[simp]
theorem prodBaseRightComm_hom_iso (p : (Y.base.ι × M.ι) × Y'.base.ι) :
    (prodBaseRightComm Y M Y').hom.iso p =
      CircleCell.prodCellRightCommBaseIso (Y.circleCell p.1.1) (Y'.circleCell p.2)
        (M.cell p.1.2) :=
  (rfl)

/-- The isomorphism of MF-sets of bases of the mixed associator sends the point
`(((n, m), n'), u)` of the cell at `p` to `(((n, n'), u), m)`. -/
-- Stated at the cell types of the MF-sets, and as a pre-lemma, as `prodBaseAssoc_hom_iso_apply`.
@[simp↓]
theorem prodBaseRightComm_hom_iso_apply (p : (Y.base.ι × M.ι) × Y'.base.ι)
    (x : ((Y.prodMFSet M).prodBase Y').cell p) :
    (prodBaseRightComm Y M Y').hom.iso p x =
      ((((x.1.1.1, x.1.2), x.2), x.1.1.2) :
        ((Y.prodBase Y').prod M).cell ((prodBaseRightComm Y M Y').hom.map p)) :=
  CircleCell.prodCellRightCommBaseIso_apply (Y.circleCell p.1.1) (Y'.circleCell p.2)
    (M.cell p.1.2) x

/-- The inverse of the isomorphism of MF-sets of bases of the mixed associator acts on indices by
`((i, i'), m) ↦ ((i, m), i')`. -/
@[simp]
theorem prodBaseRightComm_inv_map (q : (Y.base.ι × Y'.base.ι) × M.ι) :
    (prodBaseRightComm Y M Y').inv.map q = ((q.1.1, q.2), q.1.2) :=
  (rfl)

/-- The isomorphism of cells at `q` of the inverse of the isomorphism of MF-sets of bases of the
mixed associator is the inverse of `CircleCell.prodCellRightCommBaseIso` of the circle cells of
`q.1.1` and `q.1.2` and the cell of `q.2`. -/
@[simp]
theorem prodBaseRightComm_inv_iso (q : (Y.base.ι × Y'.base.ι) × M.ι) :
    (prodBaseRightComm Y M Y').inv.iso q =
      inv (CircleCell.prodCellRightCommBaseIso (Y.circleCell q.1.1) (Y'.circleCell q.1.2)
        (M.cell q.2)) :=
  -- `MFSet.isoOfEquiv_inv_iso`, whose `eqToHom` is along an equality of cells of the same index.
  Category.id_comp _

/-- The inverse of the isomorphism of MF-sets of bases of the mixed associator sends the point
`(((n, n'), u), m)` of the cell at `q` to `(((n, m), n'), u)`. -/
-- Stated at the cell types of the MF-sets, and as a pre-lemma, as `prodBaseAssoc_inv_iso_apply`.
@[simp↓]
theorem prodBaseRightComm_inv_iso_apply (q : (Y.base.ι × Y'.base.ι) × M.ι)
    (x : ((Y.prodBase Y').prod M).cell q) :
    (prodBaseRightComm Y M Y').inv.iso q x =
      ((((x.1.1.1, x.2), x.1.1.2), x.1.2) :
        ((Y.prodMFSet M).prodBase Y').cell ((prodBaseRightComm Y M Y').inv.map q)) := by
  rw [prodBaseRightComm_inv_iso]
  exact CircleCell.inv_prodCellRightCommBaseIso_apply (Y.circleCell q.1.1) (Y'.circleCell q.1.2)
    (M.cell q.2) x

variable {Y M Y'} {Z : CircleMFSet.{v}} {N : MFSet.{0}} {Z' : CircleMFSet.{v'}}

/-- **Naturality of the isomorphism of MF-sets of bases of the mixed associator**: for
`f : Y ⟶ Z`, `g : M ⟶ N` and `f' : Y' ⟶ Z'`, both ways around the square send a point
`(((n, m), n'), u)` of a cell to `(((f n, f' n'), h n - h' n' + u), g m)`, where `h` and `h'` are
the shifts of `f` and `f'`. -/
@[reassoc]
theorem prodBaseMap_prodMFSetMap_comp_prodBaseRightComm_hom (f : Y ⟶ Z) (g : M ⟶ N)
    (f' : Y' ⟶ Z') :
    prodBaseMap (prodMFSetMap f g) f' ≫ (prodBaseRightComm Z N Z').hom =
      (prodBaseRightComm Y M Y').hom ≫ MFSet.prodMap (prodBaseMap f f') g := by
  -- The maps of indices agree by definition; the isomorphisms of cells are compared on points.
  refine MFSet.hom_hext (fun _ => rfl) fun p => heq_of_eq ?_
  refine ConcreteCategory.hom_ext (C := PLCell.{0}) _ _ fun x => ?_
  -- The isomorphisms of cells of the composites, and their points, are rewritten as terms, as in
  -- `prodBaseMap_prodMap_comp_prodBaseAssoc_hom`.
  refine (MFSet.comp_iso_apply (prodBaseMap (prodMFSetMap f g) f') (prodBaseRightComm Z N Z').hom
    p x).trans ?_
  refine Eq.trans ?_ (MFSet.comp_iso_apply (prodBaseRightComm Y M Y').hom
    (MFSet.prodMap (prodBaseMap f f') g) p x).symm
  refine ((congrArg _ (prodBaseMap_iso_apply _ _ p x)).trans
    (prodBaseRightComm_hom_iso_apply Z N Z' _ _)).trans ?_
  refine Eq.trans ?_ (congrArg _ (prodBaseRightComm_hom_iso_apply Y M Y' p x)).symm
  -- The points of the two sides, coordinate by coordinate.
  have hL := PLCell.Iso.hom_prod_apply ((Hom.base f).iso p.1.1) (g.iso p.1.2) x.1.1
  have hR := PLCell.Iso.hom_prod_apply ((prodBaseMap f f').iso (p.1.1, p.2)) (g.iso p.1.2)
    (((x.1.1.1, x.1.2), x.2), x.1.1.2)
  have hB := prodBaseMap_iso_apply f f' (p.1.1, p.2) ((x.1.1.1, x.1.2), x.2)
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_
  · exact (congrArg (fun z => z.1) hL).trans
      ((congrArg (fun z => z.1.1) hB).symm.trans (congrArg (fun z => z.1.1.1) hR).symm)
  · exact (congrArg (fun z => z.1.2) hB).symm.trans (congrArg (fun z => z.1.1.2) hR).symm
  · -- The shift of `prodMFSetMap f g` is that of `f` on the first factor by definition.
    exact (congrArg (fun z => z.2) hB).symm.trans (congrArg (fun z => z.1.2) hR).symm
  · exact (congrArg (fun z => z.2) hL).trans (congrArg (fun z => z.2) hR).symm

end Base

/-! ### The isomorphism of circle MF-sets -/

section Iso

variable (Y : CircleMFSet.{v}) (M : MFSet.{0}) (Y' : CircleMFSet.{v'})

/-- The **mixed associator** `(Y.prodMFSet M).prod Y' ≅ (Y.prod Y').prodMFSet M` of circle
MF-sets: both morphisms are the identity of `Y.space × Y'.space` and have shift `0`; their
morphisms of MF-sets of bases are `(prodBaseRightComm Y M Y').hom` and its inverse. -/
-- Exposed so that, at an index, its morphism of bases unfolds to that of
-- `CircleCell.prodCellRightComm`, as `prodMFSetRightComm_hom_cellHom` states.
@[expose]
def prodMFSetRightComm : (Y.prodMFSet M).prod Y' ≅ (Y.prod Y').prodMFSet M :=
  isoOfBaseIso (Homeomorph.refl _) (fun _ _ => rfl) (prodBaseRightComm Y M Y') fun p n => by
    -- At `p`, this is the compatibility of the mixed interchange of circle cells with the maps
    -- to the spaces.
    have h := (CircleCell.prodCellRightComm (Y.circleCell p.1.1) (Y'.circleCell p.2)
      (M.cell p.1.2)).smul_map_baseIso n
    rw [CircleCell.prodCellRightComm_shift_apply, AddCircle.toCircle_zero, one_smul,
      CircleCell.prodCellRightComm_baseIso] at h
    exact h

-- The morphisms are `isoOfBaseIso …`, whose lemmas do not apply here: the spaces and bases given
-- to it do not have the types of the products up to reducible unfolding. These are `rfl`, except
-- the shifts of the inverse, which are `-0` and given by `isoOfBaseIso_inv_shift_apply` as a term.
@[simp]
theorem prodMFSetRightComm_hom_spaceMap :
    Hom.spaceMap (prodMFSetRightComm Y M Y').hom = ContinuousMap.id _ :=
  (rfl)

@[simp]
theorem prodMFSetRightComm_hom_base :
    Hom.base (prodMFSetRightComm Y M Y').hom = (prodBaseRightComm Y M Y').hom :=
  (rfl)

@[simp]
theorem prodMFSetRightComm_hom_shift_apply (p : (Y.base.ι × M.ι) × Y'.base.ι)
    (n : ((Y.prodMFSet M).prodBase Y').cell p) :
    Hom.shift (prodMFSetRightComm Y M Y').hom p n = 0 :=
  (rfl)

@[simp]
theorem prodMFSetRightComm_inv_spaceMap :
    Hom.spaceMap (prodMFSetRightComm Y M Y').inv = ContinuousMap.id _ :=
  (rfl)

@[simp]
theorem prodMFSetRightComm_inv_base :
    Hom.base (prodMFSetRightComm Y M Y').inv = (prodBaseRightComm Y M Y').inv :=
  (rfl)

@[simp]
theorem prodMFSetRightComm_inv_shift_apply (q : (Y.base.ι × Y'.base.ι) × M.ι)
    (n : ((Y.prodBase Y').prod M).cell q) :
    Hom.shift (prodMFSetRightComm Y M Y').inv q n = 0 :=
  isoOfBaseIso_inv_shift_apply ..

/-- At the index `p`, the mixed associator of circle MF-sets is the mixed interchange
`CircleCell.prodCellRightComm` of the circle cells of `p.1.1` and `p.2` and the cell of
`p.1.2`. -/
theorem prodMFSetRightComm_hom_cellHom (p : (Y.base.ι × M.ι) × Y'.base.ι) :
    Hom.cellHom (prodMFSetRightComm Y M Y').hom p =
      CircleCell.prodCellRightComm (Y.circleCell p.1.1) (Y'.circleCell p.2) (M.cell p.1.2) :=
  CircleCell.hom_ext
    (by
      rw [Hom.cellHom_baseIso, CircleCell.prodCellRightComm_baseIso]
      exact prodBaseRightComm_hom_iso Y M Y' p)
    (funext fun n => by
      rw [Hom.cellHom_shift, CircleCell.prodCellRightComm_shift_apply,
        prodMFSetRightComm_hom_shift_apply])

variable {Y M Y'} {Z : CircleMFSet.{v}} {N : MFSet.{0}} {Z' : CircleMFSet.{v'}}

/-- **Naturality of the mixed associator** of circle MF-sets: for `f : Y ⟶ Z`, `g : M ⟶ N` and
`f' : Y' ⟶ Z'`, `((f × g) × f') ≫ α = α ≫ ((f × f') × g)`. -/
@[reassoc]
theorem prodMap_prodMFSetMap_comp_prodMFSetRightComm_hom (f : Y ⟶ Z) (g : M ⟶ N)
    (f' : Y' ⟶ Z') :
    prodMap (prodMFSetMap f g) f' ≫ (prodMFSetRightComm Z N Z').hom =
      (prodMFSetRightComm Y M Y').hom ≫ prodMFSetMap (prodMap f f') g :=
  hom_ext
    -- On spaces, both ways send `(y, y')` to `(f y, f' y')` by definition.
    (rfl)
    (by
      simp only [comp_base, prodMap_base, prodMFSetMap_base, prodMFSetRightComm_hom_base]
      exact prodBaseMap_prodMFSetMap_comp_prodBaseRightComm_hom f g f')

variable (Y M Y')

/-- The step of `forgetProdIso_hom_comp_prodMFSetRightComm_hom` at an index `p`: the
compatibility of the mixed interchange of circle cells with the isomorphisms of total cells, with
the isomorphism of cells of the forgetful image of `prodMFSetRightComm` in place of that
interchange, and the interchange `PLCell.prodRightComm` written as the composite of associators
and the symmetry that defines it. -/
private theorem prodTotalIso_comp_prod_comp_prodRightComm (p : (Y.base.ι × M.ι) × Y'.base.ι) :
    ((Y.prodMFSet M).circleCell p.1).prodTotalIso (Y'.circleCell p.2) ≫
        ((Y.circleCell p.1.1).prodCellTotalIso (M.cell p.1.2)).prod
          (𝟙 (Y'.circleCell p.2).total) ≫
          PLCell.prodAssoc (Y.circleCell p.1.1).total (M.cell p.1.2) (Y'.circleCell p.2).total ≫
            PLCell.Iso.prod (𝟙 (Y.circleCell p.1.1).total)
              (PLCell.prodComm (M.cell p.1.2) (Y'.circleCell p.2).total) ≫
              inv (PLCell.prodAssoc (Y.circleCell p.1.1).total (Y'.circleCell p.2).total
                (M.cell p.1.2)) =
      CircleCell.Hom.totalIso (Hom.cellHom (prodMFSetRightComm Y M Y').hom p) ≫
        ((Y.prod Y').circleCell (p.1.1, p.2)).prodCellTotalIso (M.cell p.1.2) ≫
          PLCell.Iso.prod ((Y.circleCell p.1.1).prodTotalIso (Y'.circleCell p.2))
            (𝟙 (M.cell p.1.2)) := by
  rw [prodMFSetRightComm_hom_cellHom]
  refine Eq.trans ?_ (CircleCell.prodCellRightComm_totalIso_comp_prodCellTotalIso
    (Y.circleCell p.1.1) (Y'.circleCell p.2) (M.cell p.1.2)).symm
  -- `PLCell.prodRightComm` is this composite, compared on points.
  refine congrArg (_ ≫ _ ≫ ·) (ConcreteCategory.hom_ext _ _ fun x => ?_)
  simp

/-- **The comparisons with the forgetful functor respect the mixed associator**
`(Y × M) × Y' ≅ (Y × Y') × M`: the comparison `forgetProdIso` for `(Y × M) × Y'`, followed by the
comparison `forgetProdMFSetIso` for `Y × M` on the first factor and the interchange of the factors
`M` and `forget.obj Y'` of MF-sets (the associator `MFSet.prodAssoc`, the symmetry
`MFSet.prodComm` on the second factor, and the inverse associator), is the forgetful image of
`prodMFSetRightComm Y M Y'`, followed by the comparison for `(Y × Y') × M` and the comparison for
`Y × Y'` on the first factor. -/
@[reassoc]
theorem forgetProdIso_hom_comp_prodMFSetRightComm_hom :
    (forgetProdIso (Y.prodMFSet M) Y').hom ≫
        MFSet.prodMap (forgetProdMFSetIso Y M).hom (𝟙 (forget.obj Y')) ≫
          (MFSet.prodAssoc (forget.obj Y) M (forget.obj Y')).hom ≫
            MFSet.prodMap (𝟙 (forget.obj Y)) (MFSet.prodComm M (forget.obj Y')).hom ≫
              (MFSet.prodAssoc (forget.obj Y) (forget.obj Y') M).inv =
      forget.map (prodMFSetRightComm Y M Y').hom ≫ (forgetProdMFSetIso (Y.prod Y') M).hom ≫
        MFSet.prodMap (forgetProdIso Y Y').hom (𝟙 M) :=
  -- Once the isomorphisms of cells of the composites are split and that of the inverse
  -- associator is written by `MFSet.prodAssoc_inv_iso`, the two sides agree with those of the
  -- step up to the definitions of the isomorphisms of cells of the morphisms involved.
  MFSet.hom_hext (fun _ => rfl) fun p => heq_of_eq (by
    simp only [MFSet.comp_iso, MFSet.prodAssoc_inv_iso]
    exact prodTotalIso_comp_prod_comp_prodRightComm Y M Y' p)

end Iso

/-! ### Pentagons and hexagons with the other associators -/

section Pentagon

universe v''

variable (Y : CircleMFSet.{v}) (M M' : MFSet.{0}) (Y' : CircleMFSet.{v'})
  (Y'' : CircleMFSet.{v''})

/-- **The pentagon of the mixed associator with the associator of MF-sets, on the MF-sets of
bases**: the two ways from `((Y × M) × M').prodBase Y'` to `(Y.prodBase Y') × (M × M')` agree.
Both send a point `((((n, m), m'), n'), u)` of a cell to `(((n, n'), u), (m, m'))`. -/
@[reassoc]
theorem prodBaseRightComm_prodAssoc_pentagon :
    (prodBaseRightComm (Y.prodMFSet M) M' Y').hom ≫
        MFSet.prodMap (prodBaseRightComm Y M Y').hom (𝟙 M') ≫
        (MFSet.prodAssoc (Y.prod Y').base M M').hom =
      prodBaseMap (prodMFSetAssoc Y M M').hom (𝟙 Y') ≫
        (prodBaseRightComm Y (M.prod M') Y').hom := by
  -- The maps of indices agree by definition; the isomorphisms of cells are compared on points.
  refine MFSet.hom_hext (fun _ => rfl) fun p => heq_of_eq ?_
  refine ConcreteCategory.hom_ext (C := PLCell.{0}) _ _ fun x => ?_
  -- The isomorphisms of cells of the composites, and their points, are rewritten as terms, as in
  -- `prodBaseAssoc_pentagon`: their target cells are those of the composites only up to
  -- definitional equality, so `rw` fails.
  refine (MFSet.comp_iso_apply (prodBaseRightComm (Y.prodMFSet M) M' Y').hom
    (MFSet.prodMap (prodBaseRightComm Y M Y').hom (𝟙 M') ≫
      (MFSet.prodAssoc (Y.prod Y').base M M').hom) p x).trans ?_
  refine (MFSet.comp_iso_apply (MFSet.prodMap (prodBaseRightComm Y M Y').hom (𝟙 M'))
    (MFSet.prodAssoc (Y.prod Y').base M M').hom _ _).trans ?_
  refine Eq.trans ?_ (MFSet.comp_iso_apply (prodBaseMap (prodMFSetAssoc Y M M').hom (𝟙 Y'))
    (prodBaseRightComm Y (M.prod M') Y').hom p x).symm
  refine (congrArg (fun y => (MFSet.prodAssoc (Y.prod Y').base M M').hom.iso _
    ((MFSet.prodMap (prodBaseRightComm Y M Y').hom (𝟙 M')).iso _ y))
    (prodBaseRightComm_hom_iso_apply _ _ _ p x)).trans ?_
  refine (congrArg ((MFSet.prodAssoc (Y.prod Y').base M M').hom.iso _)
    (PLCell.Iso.hom_prod_apply ((prodBaseRightComm Y M Y').hom.iso _)
      (MFSet.Hom.iso (𝟙 M') _) _)).trans ?_
  rw [MFSet.prodAssoc_hom_iso, PLCell.coe_prodAssoc]
  refine Eq.trans ?_ (congrArg ((prodBaseRightComm Y (M.prod M') Y').hom.iso _)
    (prodBaseMap_iso_apply (prodMFSetAssoc Y M M').hom (𝟙 Y') p x)).symm
  refine Eq.trans ?_ (prodBaseRightComm_hom_iso_apply Y (M.prod M') Y'
    ((prodBaseMap (prodMFSetAssoc Y M M').hom (𝟙 Y')).map p) _).symm
  simp only [prodMFSetAssoc_hom_shift_apply, id_shift_apply, sub_zero, zero_add,
    MFSet.id_iso_apply, prodBaseRightComm_hom_iso_apply]
  -- The morphisms of bases of `prodMFSetAssoc` and of `𝟙` are `MFSet.prodAssoc` and `𝟙` by
  -- definition (`prodMFSetAssoc_hom_base`, `id_base`); the isomorphisms of cells depend on them,
  -- so these are stated at the morphisms of bases of the goal.
  have hα : (Hom.base (prodMFSetAssoc Y M M').hom).iso p.1 x.1.1 =
      (x.1.1.1.1, (x.1.1.1.2, x.1.1.2)) :=
    congrFun (PLCell.coe_prodAssoc (Y.base.cell p.1.1.1) (M.cell p.1.1.2) (M'.cell p.1.2)) x.1.1
  have hid : (Hom.base (𝟙 Y')).iso p.2 x.1.2 = x.1.2 := MFSet.id_iso_apply Y'.base p.2 x.1.2
  rw [hα, hid]
  -- `Equiv.prodAssoc` reassociates the point; its cells are those of the goal only up to
  -- definitional equality, so `Equiv.prodAssoc_apply` does not rewrite it.
  rfl

/-- **The pentagon of the mixed associator with the associator of products with MF-sets**: the
two ways from `((Y × M) × M') × Y'` to `(Y × Y') × (M × M')`, by the mixed associator
`prodMFSetRightComm` and the associator `prodMFSetAssoc`, agree. On spaces both are the identity,
and on the MF-sets of bases this is `prodBaseRightComm_prodAssoc_pentagon`. -/
@[reassoc]
theorem prodMFSetRightComm_prodMFSetAssoc_pentagon :
    (prodMFSetRightComm (Y.prodMFSet M) M' Y').hom ≫
        prodMFSetMap (prodMFSetRightComm Y M Y').hom (𝟙 M') ≫
        (prodMFSetAssoc (Y.prod Y') M M').hom =
      prodMap (prodMFSetAssoc Y M M').hom (𝟙 Y') ≫
        (prodMFSetRightComm Y (M.prod M') Y').hom :=
  hom_ext
    -- On spaces, both ways are the identity of `Y.space × Y'.space` by definition.
    (rfl)
    (by
      simp only [comp_base, prodMap_base, prodMFSetMap_base, prodMFSetRightComm_hom_base,
        prodMFSetAssoc_hom_base]
      exact prodBaseRightComm_prodAssoc_pentagon Y M M' Y')

/-- **The pentagon of the mixed associator with the associator of circle MF-sets, on the MF-sets
of bases**: the two ways from `((Y × M) × Y').prodBase Y''` to `(Y.prodBase (Y' × Y'')) × M`
agree. Both send a point `(((((n, m), n'), u), n''), v)` of a cell to
`(((n, ((n', n''), v)), v + u), m)`. -/
@[reassoc]
theorem prodBaseRightComm_prodBaseAssoc_pentagon :
    prodBaseMap (prodMFSetRightComm Y M Y').hom (𝟙 Y'') ≫
        (prodBaseRightComm (Y.prod Y') M Y'').hom ≫
        MFSet.prodMap (prodBaseAssoc Y Y' Y'').hom (𝟙 M) =
      (prodBaseAssoc (Y.prodMFSet M) Y' Y'').hom ≫ (prodBaseRightComm Y M (Y'.prod Y'')).hom := by
  -- As in `prodBaseRightComm_prodAssoc_pentagon`.
  refine MFSet.hom_hext (fun _ => rfl) fun p => heq_of_eq ?_
  refine ConcreteCategory.hom_ext (C := PLCell.{0}) _ _ fun x => ?_
  refine (MFSet.comp_iso_apply (prodBaseMap (prodMFSetRightComm Y M Y').hom (𝟙 Y''))
    ((prodBaseRightComm (Y.prod Y') M Y'').hom ≫
      MFSet.prodMap (prodBaseAssoc Y Y' Y'').hom (𝟙 M)) p x).trans ?_
  refine (MFSet.comp_iso_apply (prodBaseRightComm (Y.prod Y') M Y'').hom
    (MFSet.prodMap (prodBaseAssoc Y Y' Y'').hom (𝟙 M)) _ _).trans ?_
  refine Eq.trans ?_ (MFSet.comp_iso_apply (prodBaseAssoc (Y.prodMFSet M) Y' Y'').hom
    (prodBaseRightComm Y M (Y'.prod Y'')).hom p x).symm
  refine (congrArg (fun y => (MFSet.prodMap (prodBaseAssoc Y Y' Y'').hom (𝟙 M)).iso _
    ((prodBaseRightComm (Y.prod Y') M Y'').hom.iso _ y))
    (prodBaseMap_iso_apply (prodMFSetRightComm Y M Y').hom (𝟙 Y'') p x)).trans ?_
  refine (congrArg ((MFSet.prodMap (prodBaseAssoc Y Y' Y'').hom (𝟙 M)).iso _)
    (prodBaseRightComm_hom_iso_apply _ _ _ _ _)).trans ?_
  refine (PLCell.Iso.hom_prod_apply ((prodBaseAssoc Y Y' Y'').hom.iso _)
    (MFSet.Hom.iso (𝟙 M) _) _).trans ?_
  refine Eq.trans ?_ ((congrArg ((prodBaseRightComm Y M (Y'.prod Y'')).hom.iso _)
    (prodBaseAssoc_hom_iso_apply _ _ _ p x)).trans
    (prodBaseRightComm_hom_iso_apply _ _ _ _ _)).symm
  simp only [id_shift_apply, prodMFSetRightComm_hom_shift_apply, sub_zero, zero_add,
    MFSet.id_iso_apply, prodBaseAssoc_hom_iso_apply]
  -- The morphisms of bases of `prodMFSetRightComm` and of `𝟙` are `prodBaseRightComm` and `𝟙` by
  -- definition, as in `prodBaseRightComm_prodAssoc_pentagon`.
  have hα : (Hom.base (prodMFSetRightComm Y M Y').hom).iso p.1 x.1.1 = _ :=
    prodBaseRightComm_hom_iso_apply Y M Y' p.1 x.1.1
  have hid : (Hom.base (𝟙 Y'')).iso p.2 x.1.2 = x.1.2 := MFSet.id_iso_apply Y''.base p.2 x.1.2
  rw [hα, hid]
  -- Both sides are `(((n, ((n', n''), v)), v + u), m)`, up to projections of pairs.
  rfl

/-- **The pentagon of the mixed associator with the associator of circle MF-sets**: the two ways
from `((Y × M) × Y') × Y''` to `(Y × (Y' × Y'')) × M`, by the mixed associator
`prodMFSetRightComm` and the associator `prodAssoc`, agree. On spaces both ways send
`((y, y'), y'')` to `(y, (y', y''))` by definition, and on the MF-sets of bases it is
`prodBaseRightComm_prodBaseAssoc_pentagon`. -/
@[reassoc]
theorem prodMFSetRightComm_prodAssoc_pentagon :
    prodMap (prodMFSetRightComm Y M Y').hom (𝟙 Y'') ≫
        (prodMFSetRightComm (Y.prod Y') M Y'').hom ≫
        prodMFSetMap (prodAssoc Y Y' Y'').hom (𝟙 M) =
      (prodAssoc (Y.prodMFSet M) Y' Y'').hom ≫ (prodMFSetRightComm Y M (Y'.prod Y'')).hom :=
  hom_ext
    -- On spaces, both ways send `((y, y'), y'')` to `(y, (y', y''))` by definition.
    (rfl)
    (by
      simp only [comp_base, prodMap_base, prodMFSetMap_base, prodMFSetRightComm_hom_base,
        prodAssoc_hom_base]
      exact prodBaseRightComm_prodBaseAssoc_pentagon Y M Y' Y'')

/-- **The hexagon of the two mixed associators with the associator of circle MF-sets, on the
MF-sets of bases**: the two ways from `((Y × Y') × M).prodBase Y''` to
`Y.prodBase ((Y' × Y'') × M)` agree. Both send a point `(((((n, n'), u), m), n''), v)` of a cell
to `((n, (((n', n''), v), m)), v + u)`. -/
@[reassoc]
theorem prodBaseRightComm_prodBaseProdAssoc_hexagon :
    (prodBaseRightComm (Y.prod Y') M Y'').hom ≫
        MFSet.prodMap (prodBaseAssoc Y Y' Y'').hom (𝟙 M) ≫
        (prodBaseProdAssoc Y (Y'.prod Y'') M).hom =
      prodBaseMap (prodMFSetProdAssoc Y Y' M).hom (𝟙 Y'') ≫
        (prodBaseAssoc Y (Y'.prodMFSet M) Y'').hom ≫
        prodBaseMap (𝟙 Y) (prodMFSetRightComm Y' M Y'').hom := by
  -- As in `prodBaseRightComm_prodAssoc_pentagon`.
  refine MFSet.hom_hext (fun _ => rfl) fun p => heq_of_eq ?_
  refine ConcreteCategory.hom_ext (C := PLCell.{0}) _ _ fun x => ?_
  refine (MFSet.comp_iso_apply (prodBaseRightComm (Y.prod Y') M Y'').hom
    (MFSet.prodMap (prodBaseAssoc Y Y' Y'').hom (𝟙 M) ≫
      (prodBaseProdAssoc Y (Y'.prod Y'') M).hom) p x).trans ?_
  refine (MFSet.comp_iso_apply (MFSet.prodMap (prodBaseAssoc Y Y' Y'').hom (𝟙 M))
    (prodBaseProdAssoc Y (Y'.prod Y'') M).hom _ _).trans ?_
  refine Eq.trans ?_ (MFSet.comp_iso_apply (prodBaseMap (prodMFSetProdAssoc Y Y' M).hom (𝟙 Y''))
    ((prodBaseAssoc Y (Y'.prodMFSet M) Y'').hom ≫
      prodBaseMap (𝟙 Y) (prodMFSetRightComm Y' M Y'').hom) p x).symm
  refine Eq.trans ?_ (MFSet.comp_iso_apply (prodBaseAssoc Y (Y'.prodMFSet M) Y'').hom
    (prodBaseMap (𝟙 Y) (prodMFSetRightComm Y' M Y'').hom)
    ((prodBaseMap (prodMFSetProdAssoc Y Y' M).hom (𝟙 Y'')).map p) _).symm
  -- The left side.
  refine (congrArg (fun y => (prodBaseProdAssoc Y (Y'.prod Y'') M).hom.iso _
    ((MFSet.prodMap (prodBaseAssoc Y Y' Y'').hom (𝟙 M)).iso _ y))
    (prodBaseRightComm_hom_iso_apply _ _ _ p x)).trans ?_
  refine (congrArg ((prodBaseProdAssoc Y (Y'.prod Y'') M).hom.iso _)
    (PLCell.Iso.hom_prod_apply ((prodBaseAssoc Y Y' Y'').hom.iso _)
      (MFSet.Hom.iso (𝟙 M) _) _)).trans ?_
  refine (prodBaseProdAssoc_hom_iso_apply _ _ _ _ _).trans ?_
  -- The right side.
  refine Eq.trans ?_ (congrArg (fun y =>
    (prodBaseMap (𝟙 Y) (prodMFSetRightComm Y' M Y'').hom).iso _
      ((prodBaseAssoc Y (Y'.prodMFSet M) Y'').hom.iso _ y))
    (prodBaseMap_iso_apply (prodMFSetProdAssoc Y Y' M).hom (𝟙 Y'') p x)).symm
  refine Eq.trans ?_ (congrArg ((prodBaseMap (𝟙 Y) (prodMFSetRightComm Y' M Y'').hom).iso _)
    (prodBaseAssoc_hom_iso_apply _ _ _
      ((prodBaseMap (prodMFSetProdAssoc Y Y' M).hom (𝟙 Y'')).map p) _)).symm
  refine Eq.trans ?_ (prodBaseMap_iso_apply (𝟙 Y) (prodMFSetRightComm Y' M Y'').hom
    ((prodBaseAssoc Y (Y'.prodMFSet M) Y'').hom.map
      ((prodBaseMap (prodMFSetProdAssoc Y Y' M).hom (𝟙 Y'')).map p)) _).symm
  simp only [id_shift_apply, prodMFSetRightComm_hom_shift_apply,
    prodMFSetProdAssoc_hom_shift_apply, sub_zero, zero_add, MFSet.id_iso_apply,
    prodBaseAssoc_hom_iso_apply]
  -- The morphisms of bases of the associators and of `𝟙` are given by definition, as in
  -- `prodBaseRightComm_prodAssoc_pentagon`.
  have hα : (Hom.base (prodMFSetProdAssoc Y Y' M).hom).iso p.1 x.1.1 = _ :=
    prodBaseProdAssoc_hom_iso_apply Y Y' M p.1 x.1.1
  have hid : (Hom.base (𝟙 Y'')).iso p.2 x.1.2 = x.1.2 := MFSet.id_iso_apply Y''.base p.2 x.1.2
  rw [hα, hid]
  refine Prod.ext (Prod.ext (MFSet.id_iso_apply Y.base _ _).symm ?_) rfl
  dsimp only
  exact (prodBaseRightComm_hom_iso_apply Y' M Y''
    ((prodBaseAssoc Y (Y'.prodMFSet M) Y'').hom.map
      ((prodBaseMap (prodMFSetProdAssoc Y Y' M).hom (𝟙 Y'')).map p)).2
    (((x.1.1.1.1.2, x.1.1.2), x.1.2), x.2)).symm

/-- **The hexagon of the two mixed associators with the associator of circle MF-sets**: the two
ways from `((Y × Y') × M) × Y''` to `Y × ((Y' × Y'') × M)`, by the mixed associators
`prodMFSetRightComm` and `prodMFSetProdAssoc` and the associator `prodAssoc`, agree. On spaces
both ways send `((y, y'), y'')` to `(y, (y', y''))`, and on the MF-sets of bases this is
`prodBaseRightComm_prodBaseProdAssoc_hexagon`. -/
@[reassoc]
theorem prodMFSetRightComm_prodMFSetProdAssoc_hexagon :
    (prodMFSetRightComm (Y.prod Y') M Y'').hom ≫ prodMFSetMap (prodAssoc Y Y' Y'').hom (𝟙 M) ≫
        (prodMFSetProdAssoc Y (Y'.prod Y'') M).hom =
      prodMap (prodMFSetProdAssoc Y Y' M).hom (𝟙 Y'') ≫
        (prodAssoc Y (Y'.prodMFSet M) Y'').hom ≫
        prodMap (𝟙 Y) (prodMFSetRightComm Y' M Y'').hom :=
  hom_ext
    -- On spaces, both ways send `((y, y'), y'')` to `(y, (y', y''))` by definition.
    (rfl)
    (by
      simp only [comp_base, prodMap_base, prodMFSetMap_base, prodMFSetRightComm_hom_base,
        prodAssoc_hom_base, prodMFSetProdAssoc_hom_base]
      exact prodBaseRightComm_prodBaseProdAssoc_hexagon Y M Y' Y'')

/-- **The diagram of the two mixed associators with the associator and the symmetry of
MF-sets, on the MF-sets of bases**: the two ways from `((Y × M).prodBase Y') × M'` to
`(Y.prodBase Y') × (M' × M)` agree. Both send a point `((((n, q), n'), u), q')` of a cell to
`(((n, n'), u), (q', q))`. -/
@[reassoc]
theorem prodBaseRightComm_prodBaseProdAssoc_prodComm :
    (prodBaseProdAssoc (Y.prodMFSet M) Y' M').hom ≫
        (prodBaseRightComm Y M (Y'.prodMFSet M')).hom ≫
        MFSet.prodMap (prodBaseProdAssoc Y Y' M').inv (𝟙 M) ≫
        (MFSet.prodAssoc (Y.prod Y').base M' M).hom =
      MFSet.prodMap (prodBaseRightComm Y M Y').hom (𝟙 M') ≫
        (MFSet.prodAssoc (Y.prod Y').base M M').hom ≫
        MFSet.prodMap (𝟙 (Y.prod Y').base) (MFSet.prodComm M M').hom := by
  -- As in `prodBaseRightComm_prodAssoc_pentagon`.
  refine MFSet.hom_hext (fun _ => rfl) fun p => heq_of_eq ?_
  refine ConcreteCategory.hom_ext (C := PLCell.{0}) _ _ fun x => ?_
  refine (MFSet.comp_iso_apply (prodBaseProdAssoc (Y.prodMFSet M) Y' M').hom
    ((prodBaseRightComm Y M (Y'.prodMFSet M')).hom ≫
      MFSet.prodMap (prodBaseProdAssoc Y Y' M').inv (𝟙 M) ≫
      (MFSet.prodAssoc (Y.prod Y').base M' M).hom) p x).trans ?_
  refine (MFSet.comp_iso_apply (prodBaseRightComm Y M (Y'.prodMFSet M')).hom
    (MFSet.prodMap (prodBaseProdAssoc Y Y' M').inv (𝟙 M) ≫
      (MFSet.prodAssoc (Y.prod Y').base M' M).hom) _ _).trans ?_
  refine (MFSet.comp_iso_apply (MFSet.prodMap (prodBaseProdAssoc Y Y' M').inv (𝟙 M))
    (MFSet.prodAssoc (Y.prod Y').base M' M).hom _ _).trans ?_
  refine Eq.trans ?_ (MFSet.comp_iso_apply (MFSet.prodMap (prodBaseRightComm Y M Y').hom (𝟙 M'))
    ((MFSet.prodAssoc (Y.prod Y').base M M').hom ≫
      MFSet.prodMap (𝟙 (Y.prod Y').base) (MFSet.prodComm M M').hom) p x).symm
  refine Eq.trans ?_ (MFSet.comp_iso_apply (MFSet.prodAssoc (Y.prod Y').base M M').hom
    (MFSet.prodMap (𝟙 (Y.prod Y').base) (MFSet.prodComm M M').hom)
    ((MFSet.prodMap (prodBaseRightComm Y M Y').hom (𝟙 M')).map p) _).symm
  -- The left side.
  refine (congrArg (fun y => (MFSet.prodAssoc (Y.prod Y').base M' M).hom.iso _
    ((MFSet.prodMap (prodBaseProdAssoc Y Y' M').inv (𝟙 M)).iso _
      ((prodBaseRightComm Y M (Y'.prodMFSet M')).hom.iso _ y)))
    (prodBaseProdAssoc_hom_iso_apply _ _ _ p x)).trans ?_
  refine (congrArg (fun y => (MFSet.prodAssoc (Y.prod Y').base M' M).hom.iso _
    ((MFSet.prodMap (prodBaseProdAssoc Y Y' M').inv (𝟙 M)).iso _ y))
    (prodBaseRightComm_hom_iso_apply _ _ _ _ _)).trans ?_
  refine (congrArg ((MFSet.prodAssoc (Y.prod Y').base M' M).hom.iso _)
    (PLCell.Iso.hom_prod_apply ((prodBaseProdAssoc Y Y' M').inv.iso _)
      (MFSet.Hom.iso (𝟙 M) _) _)).trans ?_
  -- The right side.
  refine Eq.trans ?_ (congrArg (fun y =>
    (MFSet.prodMap (𝟙 (Y.prod Y').base) (MFSet.prodComm M M').hom).iso
      ((MFSet.prodAssoc (Y.prod Y').base M M').hom.map
        ((MFSet.prodMap (prodBaseRightComm Y M Y').hom (𝟙 M')).map p))
      ((MFSet.prodAssoc (Y.prod Y').base M M').hom.iso
        ((MFSet.prodMap (prodBaseRightComm Y M Y').hom (𝟙 M')).map p) y))
    (PLCell.Iso.hom_prod_apply ((prodBaseRightComm Y M Y').hom.iso p.1)
      (MFSet.Hom.iso (𝟙 M') p.2) x)).symm
  refine Eq.trans ?_ (PLCell.Iso.hom_prod_apply
    (MFSet.Hom.iso (𝟙 (Y.prod Y').base)
      ((MFSet.prodAssoc (Y.prod Y').base M M').hom.map
        ((MFSet.prodMap (prodBaseRightComm Y M Y').hom (𝟙 M')).map p)).1)
    ((MFSet.prodComm M M').hom.iso
      ((MFSet.prodAssoc (Y.prod Y').base M M').hom.map
        ((MFSet.prodMap (prodBaseRightComm Y M Y').hom (𝟙 M')).map p)).2) _).symm
  simp only [MFSet.prodAssoc_hom_iso, MFSet.id_iso_apply,
    prodBaseRightComm_hom_iso_apply, prodBaseProdAssoc_inv_iso_apply, MFSet.prodComm_hom_iso]
  rw [PLCell.coe_prodAssoc, PLCell.coe_prodAssoc, PLCell.coe_prodComm]
  -- `Equiv.prodAssoc` and `Prod.swap` rearrange the point; their cells are those of the goal only
  -- up to definitional equality, so `Equiv.prodAssoc_apply` does not rewrite them.
  rfl

/-- **The diagram of the two mixed associators with the associator of products with MF-sets and
the symmetry of MF-sets**: the two ways from `((Y × M) × Y') × M'` to `(Y × Y') × (M' × M)`
agree. One way moves `M'` next to `Y'` by `prodMFSetProdAssoc`, moves `M` past `Y' × M'` by
`prodMFSetRightComm`, takes `M'` back out of `Y' × M'` and joins the two MF-set factors by
`prodMFSetAssoc`; the other moves `M` past `Y'` by `prodMFSetRightComm`, joins the two MF-set
factors by `prodMFSetAssoc` and swaps them by `MFSet.prodComm`. On spaces both ways are the
identity, and on the MF-sets of bases this is `prodBaseRightComm_prodBaseProdAssoc_prodComm`. -/
@[reassoc]
theorem prodMFSetRightComm_prodMFSetProdAssoc_prodComm :
    (prodMFSetProdAssoc (Y.prodMFSet M) Y' M').hom ≫
        (prodMFSetRightComm Y M (Y'.prodMFSet M')).hom ≫
        prodMFSetMap (prodMFSetProdAssoc Y Y' M').inv (𝟙 M) ≫
        (prodMFSetAssoc (Y.prod Y') M' M).hom =
      prodMFSetMap (prodMFSetRightComm Y M Y').hom (𝟙 M') ≫
        (prodMFSetAssoc (Y.prod Y') M M').hom ≫
        prodMFSetMap (𝟙 (Y.prod Y')) (MFSet.prodComm M M').hom :=
  hom_ext
    -- On spaces, both ways are the identity of `Y.space × Y'.space` by definition.
    (rfl)
    (by
      simp only [comp_base, prodMFSetMap_base, prodMFSetRightComm_hom_base,
        prodMFSetProdAssoc_hom_base, prodMFSetProdAssoc_inv_base, prodMFSetAssoc_hom_base,
        id_base]
      exact prodBaseRightComm_prodBaseProdAssoc_prodComm Y M M' Y')

end Pentagon

end CircleMFSet

end SymplecticGeometry

end
