/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prod.MFSet
public import SymplecticGeometry.Topology.FiberBundle.Principal.OrbitComap

/-!
# The product of two circle MF-sets

For circle MF-sets `Y` and `Y'` (`SymplecticGeometry.CircleMFSet`), the MF-set
`SymplecticGeometry.CircleMFSet.prodBase Y Y'` is the MF-set of bases of their product. Its
indices are the pairs `(i, i')` of indices of `Y.base` and `Y'.base`, and the cell of `(i, i')`
is the base `(N × N') × S¹` of the product `SymplecticGeometry.CircleCell.prod` of the circle
cells of `i` and of `i'`, where `N` and `N'` are the cells of `i` and `i'`. The face of that cell
at a stratum `σ` has the index `(Y.base.faceIdx i σ.1.1, Y'.base.faceIdx i' σ.1.2)`, and it is
identified with the cell of that index by `(n, n', u) ↦ (φ n, φ' n', (a n - a' n') + u)`
(`SymplecticGeometry.CircleMFSet.prodBase_faceIso_apply`), where `φ`, `φ'` are the face
identifications of `Y.base` and `Y'.base` and `a`, `a'` the face shifts of `Y` and `Y'`.

Like `SymplecticGeometry.CircleMFSet.toMFSet`, it is the sheared product
`SymplecticGeometry.MFSet.circleShear` of an MF-set with the circle, here of the product of
MF-sets `Y.base.prod Y'.base` (`SymplecticGeometry.MFSet.prod`) along the difference of the face
shifts `SymplecticGeometry.CircleMFSet.prodBaseShift`. That construction needs two properties of
the difference of the face shifts: it vanishes at the greatest stratum, and it adds up along faces
of faces. Both come from `SymplecticGeometry.CircleMFSet.faceShift_top` and
`SymplecticGeometry.CircleMFSet.faceShift_add_faceShift_of_eq`, applied to the circle MF-set
`Y.prodMFSet Y'.base`, whose face shifts are those of `Y` on the first factor, and to a circle
MF-set with the space of `Y'` whose face shifts are those of `Y'` on the second factor.

The **product** `SymplecticGeometry.CircleMFSet.prod Y Y'` is the circle MF-set with these bases,
the space `Y.space × Y'.space` with the diagonal action of the circle, whose orbit projection is
a principal bundle by `SymplecticGeometry.HasPrincipalOrbitBundle.prod`, and at `(i, i')` the map
`(n, n', u) ↦ (u • Y.map i n, Y'.map i' n')` of `SymplecticGeometry.CircleCell.prod`
(`SymplecticGeometry.CircleMFSet.prod_circleCell`). Its face shift at a stratum `σ` is the face
shift of `Y'` at `σ.1.2` on the coordinate in `N'`: acting by it on the image of a point under
the face identification gives back the point, by the compatibility of `Y` and of `Y'` with their
face shifts.

Morphisms `f : Y ⟶ Z` and `f' : Y' ⟶ Z'` of circle MF-sets, with shifts `h` and `h'`, have the
**product** `SymplecticGeometry.CircleMFSet.prodMap f f' : prod Y Y' ⟶ prod Z Z'`. Its map of
spaces is `Prod.map` of those of `f` and `f'`, and its morphism of bases
`SymplecticGeometry.CircleMFSet.prodBaseMap f f'` sends `(i, i')` to the pair of the images of `i`
and `i'`, with the isomorphisms of cells `(n, n', u) ↦ (f n, f' n', (h n - h' n') + u)`. Like
`SymplecticGeometry.CircleMFSet.Hom.toMFSet`, it is a morphism of sheared products
`SymplecticGeometry.MFSet.circleShearMap`, here of `MFSet.prodMap f.base f'.base` with the shifts
`h n - h' n'`. These are compatible with the differences of the face shifts
(`SymplecticGeometry.CircleMFSet.prodBaseShift_add_shift_sub_shift`) because the shifts of `f`
and `f'` are compatible with the face shifts
(`SymplecticGeometry.CircleMFSet.Hom.shift_faceIso_of_eq`), applied to the morphism
`SymplecticGeometry.CircleMFSet.prodMFSetMap f f'.base` and to a morphism between the circle
MF-sets that carry the face shifts of `Y'` and `Z'` on the second factor. The identity and
composition laws of `prodBaseMap` are those of `SymplecticGeometry.MFSet.circleShearMap`. The
shift of `prodMap f f'` at `(i, i')` is `h'` on the coordinate in `N'`. The product of
morphisms preserves identities and composition.

The forgetful functor `SymplecticGeometry.CircleMFSet.forget` turns the product into the monoidal
product of MF-sets: `SymplecticGeometry.CircleMFSet.forgetProdIso Y Y'` is an isomorphism from
`forget.obj (Y.prod Y')` to `forget.obj Y ⊗ forget.obj Y'`, the identity on indices, with the
isomorphism `(n, n', u, w) ↦ ((n, u + w), (n', w))` (`SymplecticGeometry.CircleCell.prodTotalIso`)
on each cell. Its compatibility with the face identifications holds because both ways send a point
`(n, n', u, w)` of a face to `((φ n, a n + u + w), (φ' n', a' n' + w))`, and it is natural in both
factors, since on each cell the isomorphisms of total cells of `prodMap f f'` and of `f`, `f'` agree
through `prodTotalIso` (`SymplecticGeometry.CircleMFSet.prodMap_toMFSet_iso_comp_prodTotalIso`).
At the strata `(((s, s'), ⊤), ⊤)` the same compatibility holds pointwise, for the face
identifications and for their inverses
(`SymplecticGeometry.CircleMFSet.prodTotalIso_toMFSet_faceIso_apply`,
`SymplecticGeometry.CircleMFSet.prodTotalIso_inv_toMFSet_faceIso_apply`).

For three circle MF-sets `Y`, `Y'` and `Y''`, `SymplecticGeometry.CircleMFSet.prodBaseAssoc` is
the isomorphism of MF-sets of bases `(Y.prod Y').prodBase Y'' ≅ Y.prodBase (Y'.prod Y'')` that the
associator of the product is built on. It reassociates the indices, and at each index it is the
isomorphism `SymplecticGeometry.CircleCell.prodAssocBaseIso`,
`((n, n', u), n'', v) ↦ ((n, (n', n'', v)), u + v)`, of the bases of the products of circle cells.
It is compatible with the face identifications because both ways send `((n, n', u), n'', v)` to
`((φ n, ((φ' n', φ'' n''), a' n' - a'' n'' + v)), a n - a'' n'' + (v + u))`, which follows from the
faces of `SymplecticGeometry.CircleCell.prodAssocBaseIso`
(`SymplecticGeometry.CircleCell.prodAssocBaseIso_face_comp_faceProdIso`) and the naturality of the
circle shears in their base (`SymplecticGeometry.PLCell.circleShear_comp_prod`). Since it exchanges
the two circle coordinates, it is not a morphism of sheared products. It is natural in the three
factors (`SymplecticGeometry.CircleMFSet.prodBaseMap_prodMap_comp_prodBaseAssoc_hom`).

This is the product of $S^1$-MF-sets of Pardon [Pardon2016, §8.7], for the
trivial circle cells of `CircleMFSet/Basic.lean`, written with the extra circle factor of
`SymplecticGeometry.CircleCell.prod`.

## Main definitions

* `SymplecticGeometry.CircleMFSet.prodBase`: the MF-set of bases of the product of two circle
  MF-sets.
* `SymplecticGeometry.CircleMFSet.prod`: the product of two circle MF-sets.
* `SymplecticGeometry.CircleMFSet.prodBaseMap`: the product of two morphisms of circle MF-sets on
  the MF-sets of bases.
* `SymplecticGeometry.CircleMFSet.prodMap`: the product of two morphisms of circle MF-sets.
* `SymplecticGeometry.CircleMFSet.forgetProdIso`: the comparison of the forgetful functor with
  the product of two circle MF-sets.
* `SymplecticGeometry.CircleMFSet.prodBaseAssoc`: the isomorphism of MF-sets of bases of the
  associator of three circle MF-sets.

## Main results

* `SymplecticGeometry.CircleMFSet.prodBase_faceIso_apply`: the face identifications of
  `prodBase`.
* `SymplecticGeometry.CircleMFSet.prodBase_faceIso_mk_top`: the face identifications of
  `prodBase`, through the decompositions of the faces as products of faces.
* `SymplecticGeometry.CircleMFSet.prodMap_id`, `SymplecticGeometry.CircleMFSet.prodMap_comp`: the
  product of morphisms preserves identities and composition.
* `SymplecticGeometry.CircleMFSet.prodTotalIso_toMFSet_faceIso_apply`,
  `SymplecticGeometry.CircleMFSet.prodTotalIso_inv_toMFSet_faceIso_apply`: the face
  identifications of the total cells of the product, through `CircleCell.prodTotalIso`.
* `SymplecticGeometry.CircleMFSet.prodMap_toMFSet_iso_comp_prodTotalIso`,
  `SymplecticGeometry.CircleMFSet.prodTotalIso_inv_totalIso_cellHom_prodMap_apply`: the isomorphisms
  of total cells of `prodMap f f'` and of `f`, `f'` agree through `CircleCell.prodTotalIso`.
* `SymplecticGeometry.CircleMFSet.forget_map_prodMap_comp_forgetProdIso_hom`: the comparison with
  the forgetful functor is natural in both factors.
* `SymplecticGeometry.CircleMFSet.prodBaseMap_prodMap_comp_prodBaseAssoc_hom`: naturality of the
  isomorphism of MF-sets of bases of the associator.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

open OrderedTriangulation

namespace CircleMFSet

universe v v' v''

variable (Y : CircleMFSet.{v}) (Y' : CircleMFSet.{v'})

/-! ### The difference of the face shifts -/

/-- The shift of the circle coordinate in the face identifications of `prodBase Y Y'`: at a
stratum `s` of the product cell of `p`, the face shift of `Y` at `s.1` of the first coordinate,
minus the face shift of `Y'` at `s.2` of the second coordinate, through `PLCell.faceProdIso`. -/
def prodBaseShift (p : Y.base.ι × Y'.base.ι) (s : ((Y.base.cell p.1).prod (Y'.base.cell p.2)).Idx)
    (x : ((Y.base.cell p.1).prod (Y'.base.cell p.2)).face s) : AddCircle (1 : ℝ) :=
  Y.faceShift p.1 s.1 (PLCell.faceProdIso (Y.base.cell p.1) (Y'.base.cell p.2) s.1 s.2 x).1 -
    Y'.faceShift p.2 s.2 (PLCell.faceProdIso (Y.base.cell p.1) (Y'.base.cell p.2) s.1 s.2 x).2

theorem prodBaseShift_def (p : Y.base.ι × Y'.base.ι)
    (s : ((Y.base.cell p.1).prod (Y'.base.cell p.2)).Idx)
    (x : ((Y.base.cell p.1).prod (Y'.base.cell p.2)).face s) :
    Y.prodBaseShift Y' p s x =
      Y.faceShift p.1 s.1 (PLCell.faceProdIso (Y.base.cell p.1) (Y'.base.cell p.2) s.1 s.2 x).1 -
        Y'.faceShift p.2 s.2
          (PLCell.faceProdIso (Y.base.cell p.1) (Y'.base.cell p.2) s.1 s.2 x).2 :=
  (rfl)

/-- The difference of the face shifts is piecewise linear. -/
theorem isPLMap_prodBaseShift (p : Y.base.ι × Y'.base.ι)
    (s : ((Y.base.cell p.1).prod (Y'.base.cell p.2)).Idx) :
    (((Y.base.cell p.1).prod (Y'.base.cell p.2)).face s).triangulation.IsPLMap addCircle
      (Y.prodBaseShift Y' p s) :=
  ((Y.prodMFSet Y'.base).isPLMap_faceShift p s).addCircle_sub
    ((Y'.isPLMap_faceShift p.2 s.2).comp (PLCell.isPLMap_prod_snd.comp
      (PLCell.Iso.isPLMap (PLCell.faceProdIso (Y.base.cell p.1) (Y'.base.cell p.2) s.1 s.2))))

/-- The circle MF-set with the space of `Y'` and the MF-set of bases `Y.base.prod Y'.base`, whose
map at `p` sends `(n, n')` to `Y'.map p.2 n'` and whose face shifts are those of `Y'` on the
second factor. Its face shift properties give those of the second term of `prodBaseShift`. -/
@[implicit_reducible]
private def prodMFSetSnd : CircleMFSet.{v'} where
  base := Y.base.prod Y'.base
  space := Y'.space
  hasPrincipalOrbitBundle := Y'.hasPrincipalOrbitBundle
  map p := (Y'.map p.2).comp ContinuousMap.snd
  faceShift p s x :=
    Y'.faceShift p.2 s.2 (PLCell.faceProdIso (Y.base.cell p.1) (Y'.base.cell p.2) s.1 s.2 x).2
  isPLMap_faceShift p s := (Y'.isPLMap_faceShift p.2 s.2).comp
    (PLCell.isPLMap_prod_snd.comp
      (PLCell.Iso.isPLMap (PLCell.faceProdIso (Y.base.cell p.1) (Y'.base.cell p.2) s.1 s.2)))
  smul_map_faceIso p s x := by
    have h := Y'.smul_map_faceIso p.2 s.2
      (PLCell.faceProdIso (Y.base.cell p.1) (Y'.base.cell p.2) s.1 s.2 x).2
    rw [PLCell.faceProdIso_apply] at h ⊢
    rw [MFSet.prod_faceIso_apply]
    exact h

/-- The difference of the face shifts vanishes at the greatest stratum. -/
theorem prodBaseShift_top (p : Y.base.ι × Y'.base.ι)
    (x : ((Y.base.cell p.1).prod (Y'.base.cell p.2)).face ⊤) :
    Y.prodBaseShift Y' p ⊤ x = 0 := by
  have h₁ := (Y.prodMFSet Y'.base).faceShift_top p x
  have h₂ := (prodMFSetSnd Y Y').faceShift_top p x
  rw [prodMFSet_faceShift_apply] at h₁
  rw [prodBaseShift_def, h₁, zero_sub, neg_eq_zero]
  -- The face shift of `prodMFSetSnd Y Y'` is the second term of `prodBaseShift` by definition.
  exact h₂

/-- The difference of the face shifts adds up along faces of faces, with the strata and points
given up to equality as in `CircleMFSet.faceShift_add_faceShift_of_eq`. -/
theorem prodBaseShift_add_prodBaseShift_of_eq {p : Y.base.ι × Y'.base.ι}
    {s : ((Y.base.prod Y'.base).cell p).Idx} {t : (((Y.base.prod Y'.base).cell p).face s).Idx}
    (x : (((Y.base.prod Y'.base).cell p).face s).face t)
    {u : ((Y.base.prod Y'.base).cell ((Y.base.prod Y'.base).faceIdx p s)).Idx}
    (hu : ((Y.base.prod Y'.base).faceIso p s).idxIso t = u)
    {w : ((Y.base.prod Y'.base).cell p).Idx} (hw : t.val = w)
    (y : ((Y.base.prod Y'.base).cell ((Y.base.prod Y'.base).faceIdx p s)).face u)
    (hy : y.val = (Y.base.prod Y'.base).faceIso p s x.val)
    (z : ((Y.base.prod Y'.base).cell p).face w) (hz : z.val = x.val.val) :
    Y.prodBaseShift Y' p s x.val + Y.prodBaseShift Y' ((Y.base.prod Y'.base).faceIdx p s) u y =
      Y.prodBaseShift Y' p w z := by
  have h₁ := (Y.prodMFSet Y'.base).faceShift_add_faceShift_of_eq x hu hw y hy z hz
  have h₂ := (prodMFSetSnd Y Y').faceShift_add_faceShift_of_eq x hu hw y hy z hz
  rw [prodBaseShift_def, prodBaseShift_def, prodBaseShift_def, sub_add_sub_comm]
  -- `h₁` and `h₂` are the sums of the two terms of `prodBaseShift`, by the definitions of the
  -- face shifts of `Y.prodMFSet Y'.base` and of `prodMFSetSnd Y Y'`.
  exact congrArg₂ (· - ·) h₁ h₂

/-! ### The MF-set of bases of the product -/

/-- The **MF-set of bases of the product of two circle MF-sets** `Y` and `Y'`: its indices are
the pairs `(i, i')` of indices of `Y.base` and of `Y'.base`, the cell of `(i, i')` is the base
`(N × N') × S¹` of the product of the circle cells of `i` and `i'` (`CircleMFSet.prodBase_cell`),
the face of that cell at `σ` has the index `(Y.base.faceIdx i σ.1.1, Y'.base.faceIdx i' σ.1.2)`,
and it is identified with the cell of that index by `(n, n', u) ↦ (φ n, φ' n', (a n - a' n') + u)`,
with `φ`, `φ'` the face identifications of the bases and `a`, `a'` the face shifts of `Y` and `Y'`
(`CircleMFSet.prodBase_faceIso_apply`). It is the sheared product `MFSet.circleShear` of
`Y.base.prod Y'.base` with the circle along `prodBaseShift`.

The body is exposed, and `implicit_reducible`, so that a pair of indices is accepted as an index
and the points of a cell are pairs. -/
@[expose, implicit_reducible]
def prodBase : MFSet.{0} :=
  (Y.base.prod Y'.base).circleShear (Y.prodBaseShift Y') (Y.isPLMap_prodBaseShift Y')
    (Y.prodBaseShift_top Y') fun x => Y.prodBaseShift_add_prodBaseShift_of_eq Y' x

@[simp]
theorem prodBase_ι : (Y.prodBase Y').ι = (Y.base.ι × Y'.base.ι) :=
  (rfl)

/-- The cell of `p` in `prodBase Y Y'` is the base of the product of the circle cells of `p.1`
and `p.2`. -/
@[simp]
theorem prodBase_cell (p : Y.base.ι × Y'.base.ι) :
    (Y.prodBase Y').cell p = ((Y.circleCell p.1).prod (Y'.circleCell p.2)).base :=
  (rfl)

/-- The face of the cell of `p` in `prodBase Y Y'` at `s` has the pair of the face indices of the
bases at the two coordinates of `s.1`. -/
@[simp]
theorem prodBase_faceIdx (p : Y.base.ι × Y'.base.ι)
    (s : (((Y.base.cell p.1).prod (Y'.base.cell p.2)).prod PLCell.circle).Idx) :
    (Y.prodBase Y').faceIdx p s =
      (Y.base.faceIdx p.1 ((s : ((Y.base.cell p.1).prod (Y'.base.cell p.2)).Idx ×
          PLCell.circle.Idx).1 : (Y.base.cell p.1).Idx × (Y'.base.cell p.2).Idx).1,
        Y'.base.faceIdx p.2 ((s : ((Y.base.cell p.1).prod (Y'.base.cell p.2)).Idx ×
          PLCell.circle.Idx).1 : (Y.base.cell p.1).Idx × (Y'.base.cell p.2).Idx).2) :=
  (rfl)

theorem prodBase_faceIso (p : (Y.prodBase Y').ι) (s : ((Y.prodBase Y').cell p).Idx) :
    (Y.prodBase Y').faceIso p s =
      (Y.base.prod Y'.base).circleShearFaceIso (Y.prodBaseShift Y') (Y.isPLMap_prodBaseShift Y')
        p s :=
  (rfl)

-- The sum is written as in `PLCell.circleShear_apply`.
/-- The face identification of `prodBase Y Y'` at a stratum `s` of the cell of `p` maps
`((n, n'), u)` to `((φ n, φ' n'), (a n - a' n') + u)`, where `φ` and `φ'` are the face
identifications of `Y.base` and `Y'.base` at the two coordinates of `s.1`, and `a` and `a'` the
face shifts of `Y` and `Y'` there. -/
theorem prodBase_faceIso_apply (p : Y.base.ι × Y'.base.ι)
    (s : (((Y.base.cell p.1).prod (Y'.base.cell p.2)).prod PLCell.circle).Idx)
    (x : (((Y.base.cell p.1).prod (Y'.base.cell p.2)).prod PLCell.circle).face s) :
    (Y.prodBase Y').faceIso p s x =
      (((Y.base.faceIso p.1 _ ⟨x.val.1.1,
            (PLCell.prod_stratum_le_iff.1 (PLCell.prod_stratum_le_iff.1 x.property).1).1⟩,
          Y'.base.faceIso p.2 _ ⟨x.val.1.2,
            (PLCell.prod_stratum_le_iff.1 (PLCell.prod_stratum_le_iff.1 x.property).1).2⟩),
        HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ))
          (Y.faceShift p.1 _ ⟨x.val.1.1,
              (PLCell.prod_stratum_le_iff.1 (PLCell.prod_stratum_le_iff.1 x.property).1).1⟩ -
            Y'.faceShift p.2 _ ⟨x.val.1.2,
              (PLCell.prod_stratum_le_iff.1 (PLCell.prod_stratum_le_iff.1 x.property).1).2⟩)
          x.val.2) :
        (Y.prodBase Y').cell ((Y.prodBase Y').faceIdx p s)) := by
  rw [prodBase_faceIso, MFSet.circleShearFaceIso_apply]
  exact Prod.ext (MFSet.prod_faceIso_apply Y.base Y'.base p _ _)
    (congrArg (fun c => HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) c x.val.2)
      ((Y.prodBaseShift_def Y' p _ _).trans
        (congrArg (fun z : ((Y.base.cell p.1).face s.1.1).prod ((Y'.base.cell p.2).face s.1.2) =>
          Y.faceShift p.1 s.1.1 z.1 - Y'.faceShift p.2 s.1.2 z.2) (PLCell.faceProdIso_apply _))))

/-- The face identification of `prodBase Y Y'` at a stratum `((s₁, s₂), ⊤)` of the cell of `p`,
written through the decomposition of the face as a product of faces: `PLCell.faceProdCircleIso`
and `PLCell.faceProdIso` take the face to `(N.face s₁ × N'.face s₂) × S¹`, the shear by
`(n, n') ↦ a n - a' n'` follows, and then the face identifications `φ`, `φ'` of `Y.base` and
`Y'.base` on the two factors, where `a` and `a'` are the face shifts of `Y` and `Y'`. -/
theorem prodBase_faceIso_mk_top (p : Y.base.ι × Y'.base.ι) (s₁ : (Y.base.cell p.1).Idx)
    (s₂ : (Y'.base.cell p.2).Idx) :
    (Y.prodBase Y').faceIso p ((s₁, s₂), ⊤) =
      PLCell.faceProdCircleIso ((Y.base.cell p.1).prod (Y'.base.cell p.2)) (s₁, s₂) ≫
        PLCell.Iso.prod (PLCell.faceProdIso (Y.base.cell p.1) (Y'.base.cell p.2) s₁ s₂)
          (𝟙 PLCell.circle) ≫
        PLCell.circleShear _ (((Y.isPLMap_faceShift p.1 s₁).comp
          PLCell.isPLMap_prod_fst).addCircle_sub
            ((Y'.isPLMap_faceShift p.2 s₂).comp PLCell.isPLMap_prod_snd)) ≫
        PLCell.Iso.prod (PLCell.Iso.prod (Y.base.faceIso p.1 s₁) (Y'.base.faceIso p.2 s₂))
          (𝟙 PLCell.circle) := by
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  rw [prodBase_faceIso_apply]
  simp only [CategoryTheory.comp_apply, PLCell.Iso.hom_prod_apply, PLCell.circleShear_apply,
    CategoryTheory.id_apply, Function.comp_apply]
  rw [PLCell.Iso.hom_prod_apply, PLCell.Iso.hom_prod_apply, CategoryTheory.id_apply,
    PLCell.faceProdIso_apply, PLCell.faceProdCircleIso_apply]

/-! ### The product of two circle MF-sets -/

/-- The face shift of `Y'` at the second coordinate of `s.1`, taken through the two
`PLCell.faceProdIso`s, is that face shift on the second coordinate of the point. This is the face
shift of `prod Y Y'` below, stated before the definition so that its compatibility with the face
identifications can use it. -/
private theorem faceShift_faceProdIso_faceProdIso (p : Y.base.ι × Y'.base.ι)
    (s : ((Y.prodBase Y').cell p).Idx) (x : ((Y.prodBase Y').cell p).face s) :
    Y'.faceShift p.2 s.1.2 (PLCell.faceProdIso (Y.base.cell p.1) (Y'.base.cell p.2) s.1.1 s.1.2
      (PLCell.faceProdIso ((Y.base.cell p.1).prod (Y'.base.cell p.2)) PLCell.circle s.1 s.2
        x).1).2 = Y'.faceShift p.2 s.1.2 ⟨x.val.1.2,
      (PLCell.prod_stratum_le_iff.1 (PLCell.prod_stratum_le_iff.1 x.property).1).2⟩ := by
  rw [PLCell.faceProdIso_apply, PLCell.faceProdIso_apply]

/-- The **product of two circle MF-sets** `Y` and `Y'`: the circle MF-set with the MF-set of
bases `prodBase Y Y'`, the space `Y.space × Y'.space` with the diagonal action of the circle, the
map `((n, n'), u) ↦ (u • Y.map i n, Y'.map i' n')` of the product of circle cells
`CircleCell.prod` at the index `(i, i')`, and at a stratum `s` the face shift of `Y'` at the
second coordinate of `s.1`, on the second coordinate of the point. -/
@[expose, implicit_reducible]
def prod : CircleMFSet.{max v v'} where
  base := Y.prodBase Y'
  space := Y.space × Y'.space
  hasPrincipalOrbitBundle := Y.hasPrincipalOrbitBundle.prod Y'.space
  map p := ((Y.circleCell p.1).prod (Y'.circleCell p.2)).map
  faceShift p s x :=
    Y'.faceShift p.2 s.1.2 (PLCell.faceProdIso (Y.base.cell p.1) (Y'.base.cell p.2) s.1.1 s.1.2
      (PLCell.faceProdIso ((Y.base.cell p.1).prod (Y'.base.cell p.2)) PLCell.circle s.1 s.2
        x).1).2
  isPLMap_faceShift p s := (Y'.isPLMap_faceShift p.2 s.1.2).comp
    (PLCell.isPLMap_prod_snd.comp ((PLCell.Iso.isPLMap _).comp
      (PLCell.isPLMap_prod_fst.comp (PLCell.Iso.isPLMap _))))
  smul_map_faceIso p s x := by
    have key : ∀ a a' u : AddCircle (1 : ℝ), a' + (a - a' + u) = u + a := fun _ _ _ => by abel
    rw [faceShift_faceProdIso_faceProdIso, CircleCell.prod_map_apply, CircleCell.prod_map_apply,
      prodBase_faceIso_apply, Prod.smul_mk, Prod.mk.injEq, circleCell_map, circleCell_map,
      circleCell_map, circleCell_map, smul_smul, ← AddCircle.toCircle_add, key,
      AddCircle.toCircle_add, mul_smul]
    exact ⟨congrArg _ (Y.smul_map_faceIso p.1 _ _), Y'.smul_map_faceIso p.2 _ _⟩

@[simp]
theorem prod_base : (Y.prod Y').base = Y.prodBase Y' :=
  (rfl)

@[simp]
theorem prod_space : (Y.prod Y').space = (Y.space × Y'.space) :=
  (rfl)

/-- The map of the product of two circle MF-sets at `p` sends `((n, n'), u)` to
`(u • Y.map p.1 n, Y'.map p.2 n')`. -/
@[simp]
theorem prod_map_apply (p : Y.base.ι × Y'.base.ι) (x : (Y.prodBase Y').cell p) :
    (Y.prod Y').map p x = (AddCircle.toCircle x.2 • Y.map p.1 x.1.1, Y'.map p.2 x.1.2) :=
  CircleCell.prod_map_apply (Y.circleCell p.1) (Y'.circleCell p.2) x

/-- The face shift of the product of two circle MF-sets at a stratum `s` of the cell of `p` is
the face shift of `Y'` at the second coordinate of `s.1`, on the second coordinate of the
point. -/
@[simp]
theorem prod_faceShift_apply (p : Y.base.ι × Y'.base.ι) (s : ((Y.prodBase Y').cell p).Idx)
    (x : ((Y.prodBase Y').cell p).face s) :
    (Y.prod Y').faceShift p s x = Y'.faceShift p.2 s.1.2 ⟨x.val.1.2,
      (PLCell.prod_stratum_le_iff.1 (PLCell.prod_stratum_le_iff.1 x.property).1).2⟩ :=
  faceShift_faceProdIso_faceProdIso Y Y' p s x

/-- The face shift of the product of two circle MF-sets at the stratum `(s, ⊤)` of the cell of
`p` is the face shift of `Y'` at `s.2`, on the second coordinate of the point read through the
face identifications `PLCell.faceProdCircleIso` and `PLCell.faceProdIso`. -/
theorem prod_faceShift_eq_faceShift_faceProdCircleIso (p : Y.base.ι × Y'.base.ι)
    (s : ((Y.base.prod Y'.base).cell p).Idx) (x : ((Y.prodBase Y').cell p).face (s, ⊤)) :
    (Y.prod Y').faceShift p (s, ⊤) x = Y'.faceShift p.2 s.2
      (PLCell.faceProdIso (Y.base.cell p.1) (Y'.base.cell p.2) s.1 s.2
        (PLCell.faceProdCircleIso ((Y.base.prod Y'.base).cell p) s x).1).2 := by
  rw [prod_faceShift_apply, PLCell.faceProdIso_apply, PLCell.faceProdCircleIso_apply]

/-- The circle cell of an index `p` of the product of two circle MF-sets is the product of the
circle cells of `p.1` and of `p.2`. -/
@[simp]
theorem prod_circleCell (p : Y.base.ι × Y'.base.ι) :
    (Y.prod Y').circleCell p = (Y.circleCell p.1).prod (Y'.circleCell p.2) :=
  (rfl)

/-! ### The product of morphisms -/

variable {Y Y'} {Z W : CircleMFSet.{v}} {Z' W' : CircleMFSet.{v'}}

/-- The circle MF-set `prodMFSetSnd Y Y'` is functorial in `f : Y ⟶ Z` and `f' : Y' ⟶ Z'`: the
map of spaces of `f'`, the product of the morphisms of bases, and the shift of `f'` on the second
coordinate. Its compatibility with the face shifts gives that of the second term of
`prodBaseShift`. -/
private def prodMFSetSndMap (f : Y ⟶ Z) (f' : Y' ⟶ Z') : prodMFSetSnd Y Y' ⟶ prodMFSetSnd Z Z' where
  spaceMap := (Hom.spaceMap f' : C(Y'.space, Z'.space))
  spaceMap_smul := (Hom.spaceMap_smul f' :)
  base := MFSet.prodMap (Hom.base f) (Hom.base f')
  shift p n := Hom.shift f' p.2 n.2
  isPLMap_shift p := (Hom.isPLMap_shift f' p.2).comp PLCell.isPLMap_prod_snd
  smul_map p n := by
    have h := Hom.smul_map f' p.2 n.2
    rw [← PLCell.Iso.snd_prod_apply ((Hom.base f).iso p.1) _] at h
    simp only [MFSet.prodMap_iso]
    -- The goal is `h` with the map `(n, n') ↦ Z'.map q.2 n'` of `prodMFSetSnd Z Z'` unfolded, at
    -- the index `((MFSet.prodMap f.base f'.base).map p).2`, which is `f'.base.map p.2` by
    -- definition; the point depends on that index, so `rw` cannot replace it.
    exact h

/-- The differences `(n, n') ↦ h n - h' n'` of the shifts `h`, `h'` of `f` and `f'` are compatible
with the differences of the face shifts `prodBaseShift`, as `MFSet.circleShearMap` asks: at a
point `x` of the face at `s` of the cell of `p`, `prodBaseShift` of `Y` and `Y'` at `x`, plus
the difference of the shifts at the image of `x` under the face identification, is the difference
of the shifts at `x`, plus `prodBaseShift` of `Z` and `Z'` at the image `y` of `x` in the face at
`u`. The stratum `u` and the point `y` are given up to equality, as in
`CircleMFSet.Hom.shift_faceIso_of_eq`, of which this is the difference of two instances. -/
theorem prodBaseShift_add_shift_sub_shift (f : Y ⟶ Z) (f' : Y' ⟶ Z')
    {p : Y.base.ι × Y'.base.ι} {s : ((Y.base.prod Y'.base).cell p).Idx}
    (x : ((Y.base.prod Y'.base).cell p).face s)
    {u : ((Z.base.prod Z'.base).cell ((MFSet.prodMap (Hom.base f) (Hom.base f')).map p)).Idx}
    (hu : ((MFSet.prodMap (Hom.base f) (Hom.base f')).iso p).idxIso s = u)
    (y : ((Z.base.prod Z'.base).cell ((MFSet.prodMap (Hom.base f) (Hom.base f')).map p)).face u)
    (hy : y.val = (MFSet.prodMap (Hom.base f) (Hom.base f')).iso p x.val) :
    Y.prodBaseShift Y' p s x +
        (Hom.shift f ((Y.base.prod Y'.base).faceIdx p s).1
            ((Y.base.prod Y'.base).faceIso p s x).1 -
          Hom.shift f' ((Y.base.prod Y'.base).faceIdx p s).2
            ((Y.base.prod Y'.base).faceIso p s x).2) =
      (Hom.shift f p.1 x.val.1 - Hom.shift f' p.2 x.val.2) +
        Z.prodBaseShift Z' ((MFSet.prodMap (Hom.base f) (Hom.base f')).map p) u y := by
  have e₁ := Hom.shift_faceIso_of_eq (prodMFSetMap f (Hom.base f')) x hu y hy
  have e₂ := Hom.shift_faceIso_of_eq (prodMFSetSndMap f f') x hu y hy
  rw [prodBaseShift_def, prodBaseShift_def, sub_add_sub_comm, sub_add_sub_comm]
  -- `e₁` and `e₂` are the sums of the two terms, by the definitions of the shifts of
  -- `prodMFSetMap f f'.base` and of `prodMFSetSndMap f f'`, and of the face shifts of
  -- `Y.prodMFSet Y'.base` and of `prodMFSetSnd Y Y'`; they sit at indices that depend on the
  -- points, where `rw` cannot unfold them.
  exact congrArg₂ (· - ·) e₁ e₂

/-- The **product of morphisms** `f : Y ⟶ Z` and `f' : Y' ⟶ Z'` of circle MF-sets on the MF-sets
of bases of the products, `prodBase Y Y' ⟶ prodBase Z Z'`: it sends the index `(i, i')` to the pair
of the images of `i` and `i'` under the morphisms of bases of `f` and `f'`, with the isomorphisms
of cells `((n, n'), u) ↦ ((f n, f' n'), (h n - h' n') + u)`, where `h` and `h'` are the shifts of
`f` and `f'` (`CircleMFSet.prodBaseMap_iso_apply`). It is the morphism of sheared products
`MFSet.circleShearMap` of `MFSet.prodMap f.base f'.base` and the shifts `h n - h' n'`, which are
compatible with the differences of the face shifts
(`CircleMFSet.prodBaseShift_add_shift_sub_shift`). -/
@[expose]
def prodBaseMap (f : Y ⟶ Z) (f' : Y' ⟶ Z') : Y.prodBase Y' ⟶ Z.prodBase Z' :=
  MFSet.circleShearMap (MFSet.prodMap (Hom.base f) (Hom.base f'))
    (fun p n => Hom.shift f p.1 n.1 - Hom.shift f' p.2 n.2)
    (fun p => ((Hom.isPLMap_shift f p.1).comp PLCell.isPLMap_prod_fst).addCircle_sub
      ((Hom.isPLMap_shift f' p.2).comp PLCell.isPLMap_prod_snd))
    fun x _ hu y hy => prodBaseShift_add_shift_sub_shift f f' x hu y hy

@[simp]
theorem prodBaseMap_map (f : Y ⟶ Z) (f' : Y' ⟶ Z') (p : Y.base.ι × Y'.base.ι) :
    (prodBaseMap f f').map p = ((Hom.base f).map p.1, (Hom.base f').map p.2) :=
  (rfl)

-- The sum is written as in `PLCell.circleShear_apply`.
/-- The isomorphism of cells of `prodBaseMap f f'` at `p` maps `((n, n'), u)` to
`((f n, f' n'), (h n - h' n') + u)`, where `h` and `h'` are the shifts of `f` and `f'`. -/
@[simp]
theorem prodBaseMap_iso_apply (f : Y ⟶ Z) (f' : Y' ⟶ Z') (p : Y.base.ι × Y'.base.ι)
    (x : (Y.prodBase Y').cell p) :
    (prodBaseMap f f').iso p x =
      ((((Hom.base f).iso p.1 x.1.1, (Hom.base f').iso p.2 x.1.2),
        HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ))
          (Hom.shift f p.1 x.1.1 - Hom.shift f' p.2 x.1.2) x.2) :
        (Z.prodBase Z').cell ((prodBaseMap f f').map p)) :=
  (MFSet.circleShearMap_iso_apply (B := Y.base.prod Y'.base) (B' := Z.base.prod Z'.base) _ _ _ p
      x).trans
    (congrArg (fun q => ((q, _) : (Z.prodBase Z').cell ((prodBaseMap f f').map p)))
      (PLCell.Iso.hom_prod_apply _ _ _))

variable (Y Y') in
/-- The product of the identities on the MF-sets of bases is the identity of `prodBase Y Y'`. -/
@[simp]
theorem prodBaseMap_id : prodBaseMap (𝟙 Y) (𝟙 Y') = 𝟙 (Y.prodBase Y') :=
  MFSet.circleShearMap_id _ (MFSet.prodMap_id Y.base Y'.base) _
    (fun p n => by rw [id_shift_apply, id_shift_apply, sub_zero]) _

/-- The product of morphisms on the MF-sets of bases preserves composition. -/
@[simp]
theorem prodBaseMap_comp (f : Y ⟶ Z) (g : Z ⟶ W) (f' : Y' ⟶ Z') (g' : Z' ⟶ W') :
    prodBaseMap (f ≫ g) (f' ≫ g') = prodBaseMap f f' ≫ prodBaseMap g g' :=
  MFSet.circleShearMap_comp _ _ _ _ _ _ _ (MFSet.prodMap_comp _ _ _ _) _ _
    -- The shift of `g` is taken at the image of `p.1` under `MFSet.prodMap f.base f'.base`, which
    -- is `f.base.map p.1` by definition.
    (fun p n => by
      -- The shifts of `g` and `g'` at the coordinates of the image of `n` under
      -- `MFSet.prodMap f.base f'.base`, whose index is `(f.base.map p.1, f'.base.map p.2)` by
      -- definition.
      have h₁ : Hom.shift g ((Hom.base f).map p.1) ((Hom.base f).iso p.1 n.1) =
          Hom.shift g ((MFSet.prodMap (Hom.base f) (Hom.base f')).map p).1
            ((MFSet.prodMap (Hom.base f) (Hom.base f')).iso p n).1 :=
        congrArg (Hom.shift g _) (PLCell.Iso.fst_prod_apply _ _ n).symm
      have h₂ : Hom.shift g' ((Hom.base f').map p.2) ((Hom.base f').iso p.2 n.2) =
          Hom.shift g' ((MFSet.prodMap (Hom.base f) (Hom.base f')).map p).2
            ((MFSet.prodMap (Hom.base f) (Hom.base f')).iso p n).2 :=
        congrArg (Hom.shift g' _) (PLCell.Iso.snd_prod_apply _ _ n).symm
      rw [comp_shift_apply, comp_shift_apply, h₁, h₂]
      exact add_sub_add_comm _ _ _ _)

/-- The **product of morphisms** `f : Y ⟶ Z` and `f' : Y' ⟶ Z'` of circle MF-sets,
`prod Y Y' ⟶ prod Z Z'`: the map `Prod.map` of the maps of spaces, which is equivariant for the
diagonal actions, the morphism of bases `prodBaseMap f f'`, and at the index `p` the shift
`((n, n'), u) ↦ h' n'` of `f'` on the coordinate in the cell of `p.2`. -/
@[expose]
def prodMap (f : Y ⟶ Z) (f' : Y' ⟶ Z') : Y.prod Y' ⟶ Z.prod Z' where
  spaceMap := (Hom.spaceMap f).prodMap (Hom.spaceMap f')
  spaceMap_smul g x := Prod.ext (Hom.spaceMap_smul f g x.1) (Hom.spaceMap_smul f' g x.2)
  base := prodBaseMap f f'
  shift p n := Hom.shift f' p.2 n.1.2
  isPLMap_shift p := (Hom.isPLMap_shift f' p.2).comp
    (PLCell.isPLMap_prod_snd.comp PLCell.isPLMap_prod_fst)
  smul_map p n := by
    have key : ∀ a b u : AddCircle (1 : ℝ), b + (a - b + u) = u + a := fun _ _ _ => by abel
    refine Prod.ext ?_ ?_
    · rw [Prod.smul_fst, prod_map_apply, prod_map_apply, ContinuousMap.prodMap_apply, Prod.map_fst,
        prodBaseMap_iso_apply, smul_smul, ← AddCircle.toCircle_add, key, AddCircle.toCircle_add,
        mul_smul]
      exact (congrArg _ (Hom.smul_map f p.1 n.1.1)).trans (Hom.spaceMap_smul f _ _).symm
    · rw [Prod.smul_snd, prod_map_apply, prod_map_apply, ContinuousMap.prodMap_apply,
        Prod.map_snd, prodBaseMap_iso_apply]
      -- The goal is `Hom.smul_map f' p.2 n.1.2` up to the projections of the pairs and the index
      -- `((prodBaseMap f f').map p).2`, which is `f'.base.map p.2` by definition; the point
      -- depends on that index, so `rw [prodBaseMap_map]` cannot replace it.
      exact Hom.smul_map f' p.2 n.1.2

@[simp]
theorem prodMap_spaceMap (f : Y ⟶ Z) (f' : Y' ⟶ Z') :
    Hom.spaceMap (prodMap f f') = (Hom.spaceMap f).prodMap (Hom.spaceMap f') :=
  (rfl)

@[simp]
theorem prodMap_base (f : Y ⟶ Z) (f' : Y' ⟶ Z') : Hom.base (prodMap f f') = prodBaseMap f f' :=
  (rfl)

/-- The shift of the product of morphisms at `p` is the shift of `f'` at `p.2` on the coordinate in
the cell of `p.2`. -/
@[simp]
theorem prodMap_shift_apply (f : Y ⟶ Z) (f' : Y' ⟶ Z') (p : Y.base.ι × Y'.base.ι)
    (n : (Y.prodBase Y').cell p) :
    Hom.shift (prodMap f f') p n = Hom.shift f' p.2 n.1.2 :=
  (rfl)

variable (Y Y') in
/-- The product of the identities of two circle MF-sets is the identity of their product. -/
@[simp]
theorem prodMap_id : prodMap (𝟙 Y) (𝟙 Y') = 𝟙 (Y.prod Y') :=
  -- `Prod.map id id` is the identity by definition, up to eta for pairs.
  hom_ext (rfl) (prodBaseMap_id Y Y')

/-- The product of morphisms of circle MF-sets preserves composition. -/
@[simp]
theorem prodMap_comp (f : Y ⟶ Z) (g : Z ⟶ W) (f' : Y' ⟶ Z') (g' : Z' ⟶ W') :
    prodMap (f ≫ g) (f' ≫ g') = prodMap f f' ≫ prodMap g g' :=
  hom_ext (rfl) (prodBaseMap_comp f g f' g')


/-! ### The comparison with the forgetful functor -/

section Forget

open MonoidalCategory

variable (Y Y')

/-- The comparison of the forgetful functor with the product sends face indices to face indices:
`CircleCell.prodTotalIso` keeps the strata of the cells of `Y.base` and `Y'.base`. -/
private theorem forgetProd_map_faceIdx (p : Y.base.ι × Y'.base.ι)
    (s : ((Y.prod Y').toMFSet.cell p).Idx) :
    (Y.prod Y').toMFSet.faceIdx p s =
      (Y.toMFSet.prod Y'.toMFSet).faceIdx p
        (((Y.circleCell p.1).prodTotalIso (Y'.circleCell p.2)).idxIso s) := by
  obtain ⟨⟨⟨s₁, s₂⟩, r⟩, r'⟩ := s
  rw [CircleCell.prodTotalIso_idxIso_apply_mk]
  -- Both sides are `(Y.base.faceIdx p.1 s₁, Y'.base.faceIdx p.2 s₂)` by the definitions of
  -- `CircleMFSet.toMFSet`, `prodBase` and `MFSet.prod`.
  rfl

/-- The comparison of the forgetful functor with the product is compatible with the face
identifications: both ways send a point `(n, n', u, w)` of the face at `s` to
`((φ n, a n + u + w), (φ' n', a' n' + w))`, where `φ`, `φ'` are the face identifications of the
bases and `a`, `a'` the face shifts of `Y` and `Y'`. The face identification of `prodBase Y Y'`
is written through the decomposition of its face (`prodBase_faceIso_mk_top`). The rest follows
from the faces of `CircleCell.prodTotalIso` (`CircleCell.prodTotalIso_face_comp_faceProdIso`), its
naturality in
the bases (`CircleCell.prod_prod_comp_prodTotalIso`), its compatibility with the shears
(`CircleCell.circleShear_comp_circleShear_comp_prodTotalIso`), and the naturality of the shears
in their base (`PLCell.circleShear_comp_prod`). -/
private theorem forgetProd_faceIso_comp_iso (p : Y.base.ι × Y'.base.ι)
    (s : ((Y.prod Y').toMFSet.cell p).Idx) :
    (Y.prod Y').toMFSet.faceIso p s ≫
        (Y.circleCell ((Y.prod Y').toMFSet.faceIdx p s).1).prodTotalIso
          (Y'.circleCell ((Y.prod Y').toMFSet.faceIdx p s).2) =
      PLCell.Iso.face ((Y.circleCell p.1).prodTotalIso (Y'.circleCell p.2)) s ≫
        (Y.toMFSet.prod Y'.toMFSet).faceIso p
          (((Y.circleCell p.1).prodTotalIso (Y'.circleCell p.2)).idxIso s) ≫
        eqToHom (congrArg (Y.toMFSet.prod Y'.toMFSet).cell
          (forgetProd_map_faceIdx Y Y' p s).symm) := by
  obtain ⟨⟨⟨s₁, s₂⟩, r⟩, r'⟩ := s
  obtain rfl : r = ⊤ := Subsingleton.elim _ _
  obtain rfl : r' = ⊤ := Subsingleton.elim _ _
  rw [dcongr_arg ((Y.toMFSet.prod Y'.toMFSet).faceIso p)
    (CircleCell.prodTotalIso_idxIso_apply_mk (Y.circleCell p.1) (Y'.circleCell p.2) s₁ s₂ ⊤ ⊤)]
  simp only [Category.assoc, eqToHom_trans, toMFSet_faceIso,
    MFSet.circleShearFaceIso_def, PLCell.circleShearProd_def, MFSet.prod_faceIso, eqToHom_refl,
    Category.id_comp, Category.comp_id, PLCell.Iso.prod_comp]
  -- The face of `prodTotalIso`, read through the face identifications of the products. `erw`: the
  -- cells `Y.toMFSet.cell p.1` and `Y'.toMFSet.cell p.2` are total cells of circle cells by
  -- definition.
  erw [CircleCell.prodTotalIso_face_comp_faceProdIso_assoc]
  -- The face identification of `prodBase Y Y'`, through the decomposition of the face. `erw`: the
  -- MF-set of bases of `Y.prod Y'` is `prodBase Y Y'` by definition.
  erw [prodBase_faceIso_mk_top]
  simp only [PLCell.Iso.comp_prod_id, Category.assoc]
  -- The face identifications of the bases move past `prodTotalIso`. `erw`, with the arguments
  -- given: the bases of the circle cells of the faces are the faces of the cells by definition.
  erw [CircleCell.prod_prod_comp_prodTotalIso (X := (Y.circleCell p.1).face s₁)
    (X' := (Y'.circleCell p.2).face s₂) (Z := Y.circleCell (Y.base.faceIdx p.1 s₁))
    (Z' := Y'.circleCell (Y'.base.faceIdx p.2 s₂)) (Y.base.faceIso p.1 s₁)
    (Y'.base.faceIso p.2 s₂)]
  -- The product of the shears by the face shifts of `Y` and `Y'` moves before `prodTotalIso`.
  -- `erw`: the base of the product of the circle cells of the faces is a product of cells by
  -- definition.
  erw [← CircleCell.circleShear_comp_circleShear_comp_prodTotalIso_assoc]
  -- On each side, the decomposition of the face of `Y.base.prod Y'.base` is put under one product
  -- with the identity of the circle, so that the shear below moves past all of it. The first
  -- rewrite acts on the left side, the second on the right.
  rw [← PLCell.Iso.comp_prod_id_assoc (PLCell.faceProdCircleIso _ _),
    ← PLCell.Iso.comp_prod_id_assoc (PLCell.faceProdCircleIso _ _)]
  -- The shear of the outer circle coordinate by the face shift of `Y'` moves back past the face
  -- identifications of the products. `erw`: the base of the product of the circle cells of the
  -- faces is a product of cells by definition.
  erw [← PLCell.circleShear_comp_prod_assoc ((Y'.isPLMap_faceShift p.2 s₂).comp
    (PLCell.isPLMap_prod_snd.comp PLCell.isPLMap_prod_fst))]
  -- The two sides differ only in the map of that shear: the face shift of `Y.prod Y'`, which is
  -- the face shift of `Y'` on the second coordinate
  -- (`prod_faceShift_eq_faceShift_faceProdCircleIso`), but not by definition.
  congr 2
  refine PLCell.circleShear_congr _ _ (funext fun x => ?_)
  simp only [Function.comp_apply, CategoryTheory.comp_apply, PLCell.Iso.fst_prod_apply]
  -- `exact`: the bases of the circle cells are the cells of the bases by definition
  -- (`circleCell_base`), which `simp` does not rewrite under the dependent face identifications.
  exact prod_faceShift_eq_faceShift_faceProdCircleIso Y Y' p (s₁, s₂) x

/-- The **comparison of the forgetful functor with the product of two circle MF-sets**: the
isomorphism of MF-sets `forget.obj (Y.prod Y') ≅ forget.obj Y ⊗ forget.obj Y'` (the monoidal
product is `MFSet.prod`, `MFSet.tensorObj_eq`), which is the identity on indices and, at the index
`p`, the isomorphism `CircleCell.prodTotalIso`, `(n, n', u, w) ↦ ((n, u + w), (n', w))`, from the
total cell of the product of the circle cells of `p.1` and `p.2` to the product of their total
cells. -/
@[expose, implicit_reducible]
def forgetProdIso : forget.obj (Y.prod Y') ≅ forget.obj Y ⊗ forget.obj Y' :=
  MFSet.isoOfEquiv
    { map p := p
      iso p := (Y.circleCell p.1).prodTotalIso (Y'.circleCell p.2)
      map_faceIdx := by exact forgetProd_map_faceIdx Y Y'
      faceIso_comp_iso := by exact forgetProd_faceIso_comp_iso Y Y' }
    (Equiv.refl _) fun _ => rfl

/-- The comparison of the forgetful functor with the product of two circle MF-sets is the
identity on indices. -/
@[simp]
theorem forgetProdIso_hom_map (p : Y.base.ι × Y'.base.ι) :
    (forgetProdIso Y Y').hom.map p = p :=
  (rfl)

/-- The isomorphism of cells at `p` of the comparison of the forgetful functor with the product of
two circle MF-sets is `CircleCell.prodTotalIso`. -/
theorem forgetProdIso_hom_iso (p : Y.base.ι × Y'.base.ι) :
    (forgetProdIso Y Y').hom.iso p = (Y.circleCell p.1).prodTotalIso (Y'.circleCell p.2) :=
  (rfl)

-- The sum is written as in `CircleCell.prodTotalIso_apply`.
/-- The isomorphism of cells at `p` of the comparison of the forgetful functor with the product of
two circle MF-sets maps `(n, n', u, w)` to `((n, u + w), (n', w))`. -/
@[simp]
theorem forgetProdIso_hom_iso_apply (p : Y.base.ι × Y'.base.ι)
    (x : (forget.obj (Y.prod Y')).cell p) :
    (forgetProdIso Y Y').hom.iso p x =
      ((((x.1.1.1, HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) x.1.2 x.2) :
        (forget.obj Y).cell p.1), ((x.1.1.2, x.2) : (forget.obj Y').cell p.2)) :
        (forget.obj Y ⊗ forget.obj Y').cell p) := by
  rw [forgetProdIso_hom_iso]
  exact CircleCell.prodTotalIso_apply (Y.circleCell p.1) (Y'.circleCell p.2) x

/-- The inverse of the comparison of the forgetful functor with the product of two circle MF-sets
is the identity on indices. -/
@[simp]
theorem forgetProdIso_inv_map (p : Y.base.ι × Y'.base.ι) :
    (forgetProdIso Y Y').inv.map p = p :=
  (rfl)

/-- The isomorphism of cells at `p` of the inverse of the comparison of the forgetful functor with
the product of two circle MF-sets is the inverse of `CircleCell.prodTotalIso`. -/
theorem forgetProdIso_inv_iso (p : Y.base.ι × Y'.base.ι) :
    (forgetProdIso Y Y').inv.iso p =
      inv ((Y.circleCell p.1).prodTotalIso (Y'.circleCell p.2)) :=
  -- `MFSet.isoOfEquiv_inv_iso`, whose `eqToHom` is along an equality of cells of the same index.
  Category.id_comp _

-- The difference is written as in `CircleCell.inv_prodTotalIso_apply`.
/-- The isomorphism of cells at `p` of the inverse of the comparison of the forgetful functor with
the product of two circle MF-sets maps `((n, v), (n', w))` to `(n, n', v - w, w)`. -/
-- The equation is at the product type that the cell of `p` unfolds to: at the cell of the image
-- of `p`, `simp` would rewrite the left side but not close `a = a`.
@[simp]
theorem forgetProdIso_inv_iso_apply (p : Y.base.ι × Y'.base.ι)
    (x : (forget.obj Y ⊗ forget.obj Y').cell p) :
    @Eq ((Y.prodBase Y').cell p × AddCircle (1 : ℝ)) ((forgetProdIso Y Y').inv.iso p x)
      ((((((x.1.1, x.2.1) : (Y.base.prod Y'.base).cell p),
        HSub.hSub (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) x.1.2 x.2.2) :
          (Y.prodBase Y').cell p), x.2.2) :
        (forget.obj (Y.prod Y')).cell p) := by
  rw [forgetProdIso_inv_iso]
  exact CircleCell.inv_prodTotalIso_apply (Y.circleCell p.1) (Y'.circleCell p.2) x

variable {Y Y'}

/-- The face identification of the total cells of `Y.prod Y'` at `(((s, s'), ⊤), ⊤)`, followed by
`CircleCell.prodTotalIso`, is `CircleCell.prodTotalIso` followed by the face identifications of the
total cells of `Y` at `(s, ⊤)` and of `Y'` at `(s', ⊤)`. Here `a` and `b` are the two coordinates
of `CircleCell.prodTotalIso` of the point `y`, as points of those faces. Both ways send a point
`(n, n', u, w)` to `((φ n, t n + (u + w)), (φ' n', t' n' + w))`, where `φ`, `φ'` are the face
identifications of the bases and `t`, `t'` the face shifts of `Y` and `Y'`. This is the face
compatibility of `forgetProdIso` (`MFSet.Hom.iso_faceIso_apply_of_eq`), read at a point. -/
theorem prodTotalIso_toMFSet_faceIso_apply (i : Y.base.ι) (i' : Y'.base.ι)
    (s : (Y.base.cell i).Idx) (s' : (Y'.base.cell i').Idx)
    (y : ((Y.prod Y').toMFSet.cell (i, i')).face
      ((((((s, s') : ((Y.base.cell i).prod (Y'.base.cell i')).Idx), ⊤) :
        ((Y.prod Y').base.cell (i, i')).Idx), ⊤) : _ × PLCell.circle.Idx))
    (a : (Y.toMFSet.cell i).face ((s, ⊤) : _ × PLCell.circle.Idx))
    (b : (Y'.toMFSet.cell i').face ((s', ⊤) : _ × PLCell.circle.Idx))
    (ha : a.val = ((Y.circleCell i).prodTotalIso (Y'.circleCell i') y.val).1)
    (hb : b.val = ((Y.circleCell i).prodTotalIso (Y'.circleCell i') y.val).2) :
    (Y.circleCell (Y.base.faceIdx i s)).prodTotalIso
        (Y'.circleCell (Y'.base.faceIdx i' s')) ((Y.prod Y').toMFSet.faceIso (i, i')
          ((((((s, s') : ((Y.base.cell i).prod (Y'.base.cell i')).Idx), ⊤) :
            ((Y.prod Y').base.cell (i, i')).Idx), ⊤) : _ × PLCell.circle.Idx) y) =
      (Y.toMFSet.faceIso i ((s, ⊤) : _ × PLCell.circle.Idx) a,
        Y'.toMFSet.faceIso i' ((s', ⊤) : _ × PLCell.circle.Idx) b) := by
  -- The face compatibility of `forgetProdIso`, at the point `(a, b)` of the face of the product
  -- of the total cells at `((s, ⊤), (s', ⊤))`. `(rfl)`: both face indices are
  -- `(Y.base.faceIdx i s, Y'.base.faceIdx i' s')` by the definitions of `toMFSet`, `prodBase`
  -- and `MFSet.prod` (`forgetProd_map_faceIdx`).
  have key := (forgetProdIso Y Y').hom.iso_faceIso_apply_of_eq y
    (CircleCell.prodTotalIso_idxIso_apply_mk (Y.circleCell i) (Y'.circleCell i') s s' ⊤ ⊤)
    (rfl) ⟨(a.val, b.val), PLCell.prod_stratum_le_iff.2 ⟨a.property, b.property⟩⟩
    (Prod.ext ha hb)
  rw [← forgetProdIso_hom_iso Y Y' (Y.base.faceIdx i s, Y'.base.faceIdx i' s')]
  -- `key` is stated for `forget.obj` and `⊗`, which are `toMFSet` and `MFSet.prod` by definition
  -- (`forget_obj`, `MFSet.tensorObj_eq`); a rewrite by these would not be type-correct under the
  -- dependent face identifications, so the two are matched up to definitional unfolding.
  refine key.trans ?_
  rw [PLCell.eqToHom_apply]
  exact eq_of_heq ((cast_heq _ _).trans
    (heq_of_eq (MFSet.prod_faceIso_apply Y.toMFSet Y'.toMFSet (i, i') ((s, ⊤), (s', ⊤)) _)))

/-- The inverse of the face identification of the total cells of `Y.prod Y'` at
`(((s, s'), ⊤), ⊤)`, followed by `CircleCell.prodTotalIso`, is `CircleCell.prodTotalIso` of the
face indices followed by the inverses of the face identifications of the total cells of `Y` at
`(s, ⊤)` and of `Y'` at `(s', ⊤)`. -/
theorem prodTotalIso_inv_toMFSet_faceIso_apply (i : Y.base.ι) (i' : Y'.base.ι)
    (s : (Y.base.cell i).Idx) (s' : (Y'.base.cell i').Idx)
    (x : ((Y.circleCell (Y.base.faceIdx i s)).prod (Y'.circleCell (Y'.base.faceIdx i' s'))).total) :
    (Y.circleCell i).prodTotalIso (Y'.circleCell i')
        (inv ((Y.prod Y').toMFSet.faceIso (i, i')
          ((((((s, s') : ((Y.base.cell i).prod (Y'.base.cell i')).Idx), ⊤) :
            ((Y.prod Y').base.cell (i, i')).Idx), ⊤) : _ × PLCell.circle.Idx)) x).val =
      ((inv (Y.toMFSet.faceIso i ((s, ⊤) : _ × PLCell.circle.Idx))
          ((Y.circleCell (Y.base.faceIdx i s)).prodTotalIso
            (Y'.circleCell (Y'.base.faceIdx i' s')) x).1).val,
        (inv (Y'.toMFSet.faceIso i' ((s', ⊤) : _ × PLCell.circle.Idx))
          ((Y.circleCell (Y.base.faceIdx i s)).prodTotalIso
            (Y'.circleCell (Y'.base.faceIdx i' s')) x).2).val) := by
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso ((Y.prod Y').toMFSet.faceIso (i, i')
    ((((((s, s') : ((Y.base.cell i).prod (Y'.base.cell i')).Idx), ⊤) :
      ((Y.prod Y').base.cell (i, i')).Idx), ⊤) : _ × PLCell.circle.Idx))).2 x
  rw [IsIso.hom_inv_id_apply]
  -- The two coordinates of `prodTotalIso y`, as points of the faces of the total cells of `Y` at
  -- `(s, ⊤)` and of `Y'` at `(s', ⊤)`.
  obtain ⟨a, ha⟩ : ∃ a : (Y.toMFSet.cell i).face ((s, ⊤) : _ × PLCell.circle.Idx),
      a.val = ((Y.circleCell i).prodTotalIso (Y'.circleCell i') y.val).1 :=
    ⟨⟨_, ⟨by rw [CircleCell.prodTotalIso_apply]; exact y.property.1.1.1, le_top⟩⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : (Y'.toMFSet.cell i').face ((s', ⊤) : _ × PLCell.circle.Idx),
      b.val = ((Y.circleCell i).prodTotalIso (Y'.circleCell i') y.val).2 :=
    ⟨⟨_, ⟨by rw [CircleCell.prodTotalIso_apply]; exact y.property.1.1.2, le_top⟩⟩, rfl⟩
  rw [prodTotalIso_toMFSet_faceIso_apply i i' s s' y a b ha hb]
  exact Prod.ext (ha.symm.trans (congrArg Subtype.val (IsIso.hom_inv_id_apply _ a)).symm)
    (hb.symm.trans (congrArg Subtype.val (IsIso.hom_inv_id_apply _ b)).symm)

/-- The isomorphism of total cells of `prodMap f f'` at an index `p`, followed by the isomorphism
`CircleCell.prodTotalIso` of the target, is `prodTotalIso` followed by the product of the
isomorphisms of total cells of `f` at `p.1` and of `f'` at `p.2`: both ways send `(n, n', u, w)` to
`((f n, h n + u + w), (f' n', h' n' + w))`, where `h` and `h'` are the shifts of `f` and `f'`. -/
theorem prodMap_toMFSet_iso_comp_prodTotalIso (f : Y ⟶ Z) (f' : Y' ⟶ Z')
    (p : Y.base.ι × Y'.base.ι) :
    (Hom.toMFSet (prodMap f f')).iso p ≫
        (Z.circleCell ((Hom.base f).map p.1)).prodTotalIso
          (Z'.circleCell ((Hom.base f').map p.2)) =
      (Y.circleCell p.1).prodTotalIso (Y'.circleCell p.2) ≫
        ((Hom.toMFSet f).iso p.1).prod ((Hom.toMFSet f').iso p.2) :=
  ConcreteCategory.hom_ext (C := PLCell.{0}) _ _ fun x => by
    have key : ∀ a a' u w : AddCircle (1 : ℝ), a - a' + u + (a' + w) = a + (u + w) :=
      fun _ _ _ _ => by abel
    refine ((CategoryTheory.comp_apply (C := PLCell.{0}) _ _ x).trans
      (CircleCell.prodTotalIso_apply (Z.circleCell ((Hom.base f).map p.1))
        (Z'.circleCell ((Hom.base f').map p.2)) _)).trans ?_
    rw [CategoryTheory.comp_apply, PLCell.Iso.hom_prod_apply, CircleCell.prodTotalIso_apply,
      Hom.toMFSet_iso, Hom.toMFSet_iso, Hom.toMFSet_iso, Hom.totalIso_cellHom_apply,
      Hom.totalIso_cellHom_apply]
    -- The image of `x` under the isomorphism of cells of `forget.map (prodMap f f')`.
    have hy := Hom.totalIso_cellHom_apply (prodMap f f') p x
    have hb := prodBaseMap_iso_apply f f' p x.1
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> dsimp only
    · exact (congrArg (fun q => q.1.1.1) hy).trans (congrArg (fun q => q.1.1) hb)
    · exact (congrArg₂ (HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ))
        (γ := AddCircle (1 : ℝ))) ((congrArg (fun q => q.1.2) hy).trans (congrArg Prod.snd hb))
        (congrArg Prod.snd hy)).trans (key _ _ _ _)
    · exact (congrArg (fun q => q.1.1.2) hy).trans (congrArg (fun q => q.1.2) hb)
    · exact congrArg Prod.snd hy

/-- The point of the total cell of `(i, i')` that the isomorphism of total cells of `prodMap f f'`
sends to `x` has, under `CircleCell.prodTotalIso`, the coordinates that the isomorphisms of total
cells of `f` at `i` and of `f'` at `i'` send to those of `x`: the pointwise form of
`SymplecticGeometry.CircleMFSet.prodMap_toMFSet_iso_comp_prodTotalIso` for the inverses. -/
theorem prodTotalIso_inv_totalIso_cellHom_prodMap_apply (f : Y ⟶ Z) (f' : Y' ⟶ Z')
    (i : Y.base.ι) (i' : Y'.base.ι)
    (x : ((Z.prod Z').circleCell ((Hom.base f).map i, (Hom.base f').map i')).total) :
    (Y.circleCell i).prodTotalIso (Y'.circleCell i')
        (inv (CircleCell.Hom.totalIso (Hom.cellHom (prodMap f f') (i, i'))) x) =
      (inv (CircleCell.Hom.totalIso (Hom.cellHom f i))
          ((Z.circleCell ((Hom.base f).map i)).prodTotalIso
            (Z'.circleCell ((Hom.base f').map i')) x).1,
        inv (CircleCell.Hom.totalIso (Hom.cellHom f' i'))
          ((Z.circleCell ((Hom.base f).map i)).prodTotalIso
            (Z'.circleCell ((Hom.base f').map i')) x).2) := by
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (CircleCell.Hom.totalIso (Hom.cellHom (prodMap f f') (i, i')))).2 x
  have hy := (CategoryTheory.comp_apply (C := PLCell.{0}) _ _ y).symm.trans
    ((ConcreteCategory.congr_hom (prodMap_toMFSet_iso_comp_prodTotalIso f f' (i, i')) y).trans
      ((CategoryTheory.comp_apply (C := PLCell.{0}) _ _ y).trans
        (PLCell.Iso.hom_prod_apply _ _ _)))
  rw [IsIso.hom_inv_id_apply]
  exact Prod.ext
    ((congrArg (fun q => inv (CircleCell.Hom.totalIso (Hom.cellHom f i)) q.1) hy).trans
      (IsIso.hom_inv_id_apply _ _)).symm
    ((congrArg (fun q => inv (CircleCell.Hom.totalIso (Hom.cellHom f' i')) q.2) hy).trans
      (IsIso.hom_inv_id_apply _ _)).symm

/-- **Naturality of the comparison** of the forgetful functor with the product of two circle
MF-sets: for `f : Y ⟶ Z` and `f' : Y' ⟶ Z'`, the comparison carries the forgetful image of
`prodMap f f'` to the monoidal product `forget.map f ⊗ₘ forget.map f'`, which is
`MFSet.prodMap (forget.map f) (forget.map f')` (`MFSet.tensorHom_eq`). -/
@[reassoc]
theorem forget_map_prodMap_comp_forgetProdIso_hom (f : Y ⟶ Z) (f' : Y' ⟶ Z') :
    forget.map (prodMap f f') ≫ (forgetProdIso Z Z').hom =
      (forgetProdIso Y Y').hom ≫ (forget.map f ⊗ₘ forget.map f') :=
  MFSet.hom_hext (fun _ => rfl) fun p => heq_of_eq (prodMap_toMFSet_iso_comp_prodTotalIso f f' p)

end Forget

/-! ### The isomorphism of bases of the associator -/

section Assoc

variable (Y Y') (Y'' : CircleMFSet.{v''})

/-- The reassociation of indices sends face indices to face indices: `prodAssocBaseIso` keeps the
strata of the cells of the three bases (`CircleCell.prodAssocBaseIso_idxIso_apply_mk`). -/
private theorem prodBaseAssoc_map_faceIdx (p : (Y.base.ι × Y'.base.ι) × Y''.base.ι)
    (s : (((Y.prod Y').prodBase Y'').cell p).Idx) :
    ((((Y.prod Y').prodBase Y'').faceIdx p s).1.1,
        ((((Y.prod Y').prodBase Y'').faceIdx p s).1.2,
          (((Y.prod Y').prodBase Y'').faceIdx p s).2)) =
      (Y.prodBase (Y'.prod Y'')).faceIdx (p.1.1, (p.1.2, p.2))
        ((CircleCell.prodAssocBaseIso (Y.circleCell p.1.1) (Y'.circleCell p.1.2)
          (Y''.circleCell p.2)).idxIso s) := by
  obtain ⟨⟨⟨⟨s₁, s₂⟩, r⟩, s₃⟩, r'⟩ := s
  -- After the rewrite, both sides are
  -- `(Y.base.faceIdx p.1.1 s₁, (Y'.base.faceIdx p.1.2 s₂, Y''.base.faceIdx p.2 s₃))` by the
  -- definition of `prodBase`.
  rw [CircleCell.prodAssocBaseIso_idxIso_apply_mk]
  rfl

/-- The isomorphisms `prodAssocBaseIso` are compatible with the face identifications: both ways
send a point `((n, n', u), n'', v)` of the face at `s` to
`((φ n, ((φ' n', φ'' n''), a' n' - a'' n'' + v)), a n - a'' n'' + (v + u))`, where `φ`, `φ'`,
`φ''` are the face identifications of the bases and `a`, `a'`, `a''` the face shifts of `Y`, `Y'`
and `Y''`. This follows from the faces of `CircleCell.prodAssocBaseIso` read through
`PLCell.faceProdCircleIso` and `PLCell.faceProdIso`
(`CircleCell.prodAssocBaseIso_face_comp_faceProdIso`), once the face identifications of the
four `prodBase`s are written through the decompositions of their faces
(`prodBase_faceIso_mk_top`) and the outer shears are moved past the decompositions of the faces
of the inner products by their naturality in the base (`PLCell.circleShear_comp_prod`, with
`PLCell.circleShear_congr`); what is left is an equality of isomorphisms out of the product of
the faces of the three cells. -/
private theorem prodBaseAssoc_faceIso_comp_iso (p : (Y.base.ι × Y'.base.ι) × Y''.base.ι)
    (s : (((Y.prod Y').prodBase Y'').cell p).Idx) :
    ((Y.prod Y').prodBase Y'').faceIso p s ≫
        CircleCell.prodAssocBaseIso (Y.circleCell (((Y.prod Y').prodBase Y'').faceIdx p s).1.1)
          (Y'.circleCell (((Y.prod Y').prodBase Y'').faceIdx p s).1.2)
          (Y''.circleCell (((Y.prod Y').prodBase Y'').faceIdx p s).2) =
      PLCell.Iso.face (CircleCell.prodAssocBaseIso (Y.circleCell p.1.1) (Y'.circleCell p.1.2)
          (Y''.circleCell p.2)) s ≫
        (Y.prodBase (Y'.prod Y'')).faceIso (p.1.1, (p.1.2, p.2))
          ((CircleCell.prodAssocBaseIso (Y.circleCell p.1.1) (Y'.circleCell p.1.2)
            (Y''.circleCell p.2)).idxIso s) ≫
        eqToHom (congrArg (Y.prodBase (Y'.prod Y'')).cell
          (prodBaseAssoc_map_faceIdx Y Y' Y'' p s).symm) := by
  obtain ⟨⟨⟨⟨s₁, s₂⟩, r⟩, s₃⟩, r'⟩ := s
  obtain rfl : r = ⊤ := Subsingleton.elim _ _
  obtain rfl : r' = ⊤ := Subsingleton.elim _ _
  rw [dcongr_arg ((Y.prodBase (Y'.prod Y'')).faceIso (p.1.1, (p.1.2, p.2)))
    (CircleCell.prodAssocBaseIso_idxIso_apply_mk (Y.circleCell p.1.1) (Y'.circleCell p.1.2)
      (Y''.circleCell p.2) s₁ s₂ s₃ ⊤ ⊤)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  -- The four face identifications of `prodBase`, through the decompositions of the faces.
  rw [prodBase_faceIso_mk_top, prodBase_faceIso_mk_top]
  -- `erw`: the MF-sets of bases of `Y.prod Y'` and `Y'.prod Y''` are `prodBase` by definition.
  erw [prodBase_faceIso_mk_top, prodBase_faceIso_mk_top]
  -- Products of composites are split, so that the decompositions of the faces of the face lemma
  -- of `prodAssocBaseIso` appear.
  simp only [PLCell.Iso.prod_comp_left, PLCell.Iso.prod_comp_right, Category.assoc]
  -- The piecewise-linear shifts of the four shears, written on products of faces.
  have hA := (((Y.prod Y').isPLMap_faceShift p.1 ((s₁, s₂), ⊤)).comp
    PLCell.isPLMap_prod_fst).addCircle_sub
      ((Y''.isPLMap_faceShift p.2 s₃).comp PLCell.isPLMap_prod_snd)
  have hB := ((Y'.isPLMap_faceShift p.1.2 s₂).comp
    (PLCell.isPLMap_prod_snd.comp ((PLCell.Iso.isPLMap
      (PLCell.faceProdIso (Y.base.cell p.1.1) (Y'.base.cell p.1.2) s₁ s₂)).comp
        ((PLCell.isPLMap_prod_fst (Y := PLCell.circle)).comp
          PLCell.isPLMap_prod_fst)))).addCircle_sub
      ((Y''.isPLMap_faceShift p.2 s₃).comp PLCell.isPLMap_prod_snd)
  have hC := ((Y'.isPLMap_faceShift p.1.2 s₂).comp
    ((PLCell.isPLMap_prod_snd (X := (Y.base.cell p.1.1).face s₁)).comp
      ((PLCell.isPLMap_prod_fst (Y := PLCell.circle)).comp
        PLCell.isPLMap_prod_fst))).addCircle_sub
      ((Y''.isPLMap_faceShift p.2 s₃).comp PLCell.isPLMap_prod_snd)
  have hD := ((Y.isPLMap_faceShift p.1.1 s₁).comp PLCell.isPLMap_prod_fst).addCircle_sub
    (((Y'.prod Y'').isPLMap_faceShift (p.1.2, p.2) ((s₂, s₃), ⊤)).comp PLCell.isPLMap_prod_snd)
  have hE := ((Y.isPLMap_faceShift p.1.1 s₁).comp PLCell.isPLMap_prod_fst).addCircle_sub
    ((Y''.isPLMap_faceShift p.2 s₃).comp (PLCell.isPLMap_prod_snd.comp ((PLCell.Iso.isPLMap
      (PLCell.faceProdIso (Y'.base.cell p.1.2) (Y''.base.cell p.2) s₂ s₃)).comp
        ((PLCell.isPLMap_prod_fst (Y := PLCell.circle)).comp PLCell.isPLMap_prod_snd))))
  have hF := ((Y.isPLMap_faceShift p.1.1 s₁).comp (PLCell.isPLMap_prod_fst
    (Y := (((Y'.base.cell p.1.2).face s₂).prod ((Y''.base.cell p.2).face s₃)).prod
      PLCell.circle))).addCircle_sub
    ((Y''.isPLMap_faceShift p.2 s₃).comp (PLCell.isPLMap_prod_snd.comp
      ((PLCell.isPLMap_prod_fst (Y := PLCell.circle)).comp PLCell.isPLMap_prod_snd)))
  -- The outer shears move past the rest of these decompositions. Their shifts agree with those of
  -- the face shifts of the products (`prod_faceShift_eq_faceShift_faceProdCircleIso`), but not by
  -- definition.
  rw [PLCell.circleShear_congr hA (hB.comp (PLCell.Iso.isPLMap
      (PLCell.Iso.prod (((Y.base.prod Y'.base).cell p.1).faceProdCircleIso (s₁, s₂))
        (𝟙 ((Y''.base.cell p.2).face s₃))))) (funext fun x => by
      simp only [Function.comp_apply, PLCell.Iso.hom_prod_apply, id_apply,
        prod_faceShift_eq_faceShift_faceProdCircleIso]),
    -- The cell and the isomorphism are given as they appear in the goal, which `rw` matches only
    -- up to instances.
    PLCell.circleShear_comp_prod_assoc
      (N' := (((Y.prod Y').base.cell p.1).face ((s₁, s₂), ⊤)).prod ((Y''.base.cell p.2).face s₃)) hB
      (PLCell.Iso.prod (((Y.base.cell p.1.1).prod (Y'.base.cell p.1.2)).faceProdCircleIso (s₁, s₂))
        (𝟙 ((Y''.base.cell p.2).face s₃))),
    PLCell.circleShear_congr hB (hC.comp (PLCell.Iso.isPLMap
      (PLCell.Iso.prod (PLCell.Iso.prod
        (PLCell.faceProdIso (Y.base.cell p.1.1) (Y'.base.cell p.1.2) s₁ s₂) (𝟙 PLCell.circle))
        (𝟙 ((Y''.base.cell p.2).face s₃))))) (funext fun x => by
      simp only [Function.comp_apply, PLCell.Iso.hom_prod_apply, id_apply]),
    PLCell.circleShear_comp_prod_assoc hC,
    PLCell.circleShear_congr hD (hE.comp (PLCell.Iso.isPLMap
      (PLCell.Iso.prod (𝟙 ((Y.base.cell p.1.1).face s₁))
        (((Y'.base.prod Y''.base).cell (p.1.2, p.2)).faceProdCircleIso (s₂, s₃)))))
      (funext fun x => by
        simp only [Function.comp_apply, PLCell.Iso.hom_prod_apply, id_apply,
          prod_faceShift_eq_faceShift_faceProdCircleIso]),
    -- The cell and the isomorphism as they appear in the goal, as for `hB`.
    PLCell.circleShear_comp_prod_assoc (N' := ((Y.base.cell p.1.1).face s₁).prod
      (((Y'.prod Y'').base.cell (p.1.2, p.2)).face ((s₂, s₃), ⊤))) hE
      (PLCell.Iso.prod (𝟙 ((Y.base.cell p.1.1).face s₁))
        (((Y'.base.cell p.1.2).prod (Y''.base.cell p.2)).faceProdCircleIso (s₂, s₃))),
    PLCell.circleShear_congr hE (hF.comp (PLCell.Iso.isPLMap
      (PLCell.Iso.prod (𝟙 ((Y.base.cell p.1.1).face s₁))
        (PLCell.Iso.prod (PLCell.faceProdIso (Y'.base.cell p.1.2) (Y''.base.cell p.2) s₂ s₃)
          (𝟙 PLCell.circle))))) (funext fun x => by
      simp only [Function.comp_apply, PLCell.Iso.hom_prod_apply, id_apply]),
    PLCell.circleShear_comp_prod_assoc hF]
  -- The face of `prodAssocBaseIso`, read through the decompositions of the faces. `erw`: the
  -- cells of the bases are the bases of the circle cells by definition.
  have key := CircleCell.prodAssocBaseIso_face_comp_faceProdIso (Y.circleCell p.1.1)
    (Y'.circleCell p.1.2) (Y''.circleCell p.2) s₁ s₂ s₃
  simp only [PLCell.Iso.prod_comp_left, PLCell.Iso.prod_comp_right, Category.assoc] at key
  erw [reassoc_of% key]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)))
  -- What is left is an equality of isomorphisms out of the product of the faces of the three
  -- cells, `((n, n', u), n'', v) ↦ ((φ n, ((φ' n', φ'' n''), a' n' - a'' n'' + v)),
  -- a n - a'' n'' + (v + u))` on both sides, checked at each point.
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  simp only [CategoryTheory.comp_apply]
  rw [CircleCell.prodAssocBaseIso_apply ((Y.circleCell p.1.1).face s₁)
    ((Y'.circleCell p.1.2).face s₂) ((Y''.circleCell p.2).face s₃),
    CircleCell.prodAssocBaseIso_apply (Y.circleCell _) (Y'.circleCell _) (Y''.circleCell _)]
  -- Twelve rewrites, one for each product of isomorphisms applied to a point. `simp` cannot do
  -- them: the objects of these maps are the bases of the circle cells at the face indices of
  -- `prodBase`, which are the faces of the cells of the bases only by unfolding `circleCell` and
  -- `prodBase`; `rw` matches up to instances.
  rw [PLCell.Iso.hom_prod_apply, PLCell.Iso.hom_prod_apply, PLCell.Iso.hom_prod_apply,
    PLCell.Iso.hom_prod_apply, PLCell.Iso.hom_prod_apply, PLCell.Iso.hom_prod_apply,
    PLCell.Iso.hom_prod_apply, PLCell.Iso.hom_prod_apply, PLCell.Iso.hom_prod_apply,
    PLCell.Iso.hom_prod_apply, PLCell.Iso.hom_prod_apply, PLCell.Iso.hom_prod_apply]
  simp only [Function.comp_apply, PLCell.circleShear_apply, id_apply]
  have hsum : ∀ a a' a'' u v : AddCircle (1 : ℝ),
      a' - a'' + v + (a - a' + u) = a - a'' + (v + u) := fun _ _ _ _ _ => by abel
  exact Prod.ext rfl (hsum _ _ _ _ _)

/-- The **isomorphism of MF-sets of bases of the associator** of three circle MF-sets,
`(Y.prod Y').prodBase Y'' ≅ Y.prodBase (Y'.prod Y'')`: it acts on indices by `Equiv.prodAssoc`,
`((i, i'), i'') ↦ (i, (i', i''))`, and at the index `((i, i'), i'')` by the isomorphism of bases
`CircleCell.prodAssocBaseIso`, `((n, n', u), n'', v) ↦ ((n, (n', n'', v)), u + v)`, of the
circle cells of `i`, `i'` and `i''`. Its inverse is given by `MFSet.isoOfEquiv`.

It exchanges the two circle coordinates, so it is not a morphism of sheared products
`MFSet.circleShearMap`. -/
-- Exposed and `implicit_reducible`, as `MFSet.prodAssoc`, so that the isomorphisms of cells at an
-- index unfold to `CircleCell.prodAssocBaseIso` and its inverse when implicit arguments are
-- unified.
@[expose, implicit_reducible]
def prodBaseAssoc : (Y.prod Y').prodBase Y'' ≅ Y.prodBase (Y'.prod Y'') :=
  MFSet.isoOfEquiv
    { map p := (p.1.1, (p.1.2, p.2))
      iso p := CircleCell.prodAssocBaseIso (Y.circleCell p.1.1) (Y'.circleCell p.1.2)
        (Y''.circleCell p.2)
      map_faceIdx := by exact prodBaseAssoc_map_faceIdx Y Y' Y''
      faceIso_comp_iso := by exact prodBaseAssoc_faceIso_comp_iso Y Y' Y'' }
    -- `Equiv.prodAssoc`, written out: its inverse then reduces when implicit arguments are
    -- unified, so that `simp` sees the index of the composite of the inverse and the morphism.
    { toFun p := (p.1.1, (p.1.2, p.2))
      invFun q := ((q.1, q.2.1), q.2.2) } fun _ => rfl

/-- The isomorphism of MF-sets of bases of the associator acts on indices by `Equiv.prodAssoc`. -/
@[simp]
theorem prodBaseAssoc_hom_map (p : (Y.base.ι × Y'.base.ι) × Y''.base.ι) :
    (prodBaseAssoc Y Y' Y'').hom.map p = (p.1.1, (p.1.2, p.2)) :=
  (rfl)

/-- The isomorphism of cells at `p` of the isomorphism of MF-sets of bases of the associator is
`CircleCell.prodAssocBaseIso` of the circle cells of `p.1.1`, `p.1.2` and `p.2`. -/
@[simp]
theorem prodBaseAssoc_hom_iso (p : (Y.base.ι × Y'.base.ι) × Y''.base.ι) :
    (prodBaseAssoc Y Y' Y'').hom.iso p =
      CircleCell.prodAssocBaseIso (Y.circleCell p.1.1) (Y'.circleCell p.1.2)
        (Y''.circleCell p.2) :=
  (rfl)

/-- The isomorphism of MF-sets of bases of the associator sends the point
`((n, n', u), n'', v)` of the cell at `p` to `((n, (n', n'', v)), v + u)`. -/
-- Stated at the cell types of the MF-sets, which those of `CircleCell.prodAssocBaseIso` unfold to
-- only at default transparency, and as a pre-lemma so that `simp` uses it before it rewrites the
-- isomorphism of cells by `prodBaseAssoc_hom_iso`.
@[simp↓]
theorem prodBaseAssoc_hom_iso_apply (p : (Y.base.ι × Y'.base.ι) × Y''.base.ι)
    (x : ((Y.prod Y').prodBase Y'').cell p) :
    (prodBaseAssoc Y Y' Y'').hom.iso p x =
      (((x.1.1.1.1, ((x.1.1.1.2, x.1.2), x.2)),
        HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) x.2 x.1.1.2) :
        (Y.prodBase (Y'.prod Y'')).cell ((prodBaseAssoc Y Y' Y'').hom.map p)) :=
  CircleCell.prodAssocBaseIso_apply (Y.circleCell p.1.1) (Y'.circleCell p.1.2)
    (Y''.circleCell p.2) x

/-- The inverse of the isomorphism of MF-sets of bases of the associator acts on indices by the
inverse of `Equiv.prodAssoc`. -/
@[simp]
theorem prodBaseAssoc_inv_map (q : Y.base.ι × (Y'.base.ι × Y''.base.ι)) :
    (prodBaseAssoc Y Y' Y'').inv.map q = ((q.1, q.2.1), q.2.2) :=
  (rfl)

/-- The isomorphism of cells at `q` of the inverse of the isomorphism of MF-sets of bases of the
associator is the inverse of `CircleCell.prodAssocBaseIso` of the circle cells of `q.1`, `q.2.1`
and `q.2.2`. -/
@[simp]
theorem prodBaseAssoc_inv_iso (q : Y.base.ι × (Y'.base.ι × Y''.base.ι)) :
    (prodBaseAssoc Y Y' Y'').inv.iso q =
      inv (CircleCell.prodAssocBaseIso (Y.circleCell q.1) (Y'.circleCell q.2.1)
        (Y''.circleCell q.2.2)) :=
  -- `MFSet.isoOfEquiv_inv_iso`, whose `eqToHom` is along an equality of cells of the same index.
  Category.id_comp _

/-- The inverse of the isomorphism of MF-sets of bases of the associator sends the point
`((n, (n', n'', v)), w)` of the cell at `q` to `((n, n', w - v), n'', v)`. -/
-- Stated at the cell types of the MF-sets, and as a pre-lemma, as `prodBaseAssoc_hom_iso_apply`.
@[simp↓]
theorem prodBaseAssoc_inv_iso_apply (q : Y.base.ι × (Y'.base.ι × Y''.base.ι))
    (x : (Y.prodBase (Y'.prod Y'')).cell q) :
    (prodBaseAssoc Y Y' Y'').inv.iso q x =
      (((((x.1.1, x.1.2.1.1),
        HSub.hSub (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) x.2 x.1.2.2), x.1.2.1.2),
        x.1.2.2) : ((Y.prod Y').prodBase Y'').cell ((prodBaseAssoc Y Y' Y'').inv.map q)) := by
  rw [prodBaseAssoc_inv_iso]
  exact CircleCell.inv_prodAssocBaseIso_apply (Y.circleCell q.1) (Y'.circleCell q.2.1)
    (Y''.circleCell q.2.2) x

variable {Y Y' Y''} {Z'' : CircleMFSet.{v''}}

/-- **Naturality of the isomorphism of MF-sets of bases of the associator**: for `f : Y ⟶ Z`,
`f' : Y' ⟶ Z'` and `f'' : Y'' ⟶ Z''`, both ways around the square send a point
`((n, n', u), n'', v)` of a cell to `((f n, ((f' n', f'' n''), h' n' - h'' n'' + v)),
h n - h'' n'' + (v + u))`, where `h`, `h'`, `h''` are the shifts of `f`, `f'`, `f''`. -/
@[reassoc]
theorem prodBaseMap_prodMap_comp_prodBaseAssoc_hom (f : Y ⟶ Z) (f' : Y' ⟶ Z')
    (f'' : Y'' ⟶ Z'') :
    prodBaseMap (prodMap f f') f'' ≫ (prodBaseAssoc Z Z' Z'').hom =
      (prodBaseAssoc Y Y' Y'').hom ≫ prodBaseMap f (prodMap f' f'') := by
  -- The maps of indices agree by definition; the isomorphisms of cells are compared on points.
  refine MFSet.hom_hext_apply (fun _ => rfl) fun p x => heq_of_eq ?_
  -- The isomorphisms of cells of the composites, and their points, are rewritten as terms: their
  -- target cells are those of the composites only up to definitional equality, so `rw` fails.
  refine (MFSet.comp_iso_apply (prodBaseMap (prodMap f f') f'') (prodBaseAssoc Z Z' Z'').hom p
    x).trans ?_
  refine Eq.trans ?_ (MFSet.comp_iso_apply (prodBaseAssoc Y Y' Y'').hom
    (prodBaseMap f (prodMap f' f'')) p x).symm
  refine ((congrArg _ (prodBaseMap_iso_apply _ _ p x)).trans
    (prodBaseAssoc_hom_iso_apply Z Z' Z'' _ _)).trans ?_
  refine Eq.trans ?_ ((congrArg _ (prodBaseAssoc_hom_iso_apply Y Y' Y'' p x)).trans
    (prodBaseMap_iso_apply f (prodMap f' f'') _ _)).symm
  have h := prodBaseMap_iso_apply f f' p.1 x.1.1
  have h' := prodBaseMap_iso_apply f' f'' ((prodBaseAssoc Y Y' Y'').hom.map p).2
    ((x.1.1.1.2, x.1.2), x.2)
  -- The morphism of bases of `prodMap` is `prodBaseMap` by definition (`prodMap_base`); the
  -- isomorphism of cells depends on it, so `rw [prodMap_base]` cannot replace it.
  change (Hom.base (prodMap f f')).iso p.1 x.1.1 = _ at h
  change (Hom.base (prodMap f' f'')).iso ((prodBaseAssoc Y Y' Y'').hom.map p).2
    ((x.1.1.1.2, x.1.2), x.2) = _ at h'
  simp only [prodMap_shift_apply]
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> dsimp only
  · exact congrArg (fun y => y.1.1) h
  · refine Eq.trans ?_ h'.symm
    exact Prod.ext (Prod.ext (congrArg (fun y => y.1.2) h) rfl) rfl
  · rw [congrArg Prod.snd h]
    -- The indices of the shifts of `f` and `f''` on the right are `p.1.1` and `p.2` by definition.
    have key : ∀ a a' a'' u v : AddCircle (1 : ℝ),
        a' - a'' + v + (a - a' + u) = a - a'' + (v + u) :=
      fun _ _ _ _ _ => by abel
    exact key _ _ _ _ _

end Assoc

end CircleMFSet

end SymplecticGeometry

end
