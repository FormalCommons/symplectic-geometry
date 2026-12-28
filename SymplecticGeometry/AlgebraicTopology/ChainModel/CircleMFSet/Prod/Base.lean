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
a principal bundle by `SymplecticGeometry.exists_principalBundle_prod`, and at `(i, i')` the map
`(n, n', u) ↦ (u • Y.map i n, Y'.map i' n')` of `SymplecticGeometry.CircleCell.prod`
(`SymplecticGeometry.CircleMFSet.prod_circleCell`). Its face shift at a stratum `σ` is the face
shift of `Y'` at `σ.1.2` on the coordinate in `N'`: acting by it on the image of a point under
the face identification gives back the point, by the compatibility of `Y` and of `Y'` with their
face shifts.

This is the product of $S^1$-MF-sets of Pardon [Pardon2016, §8.7], for the
trivial circle cells of `CircleMFSet/Basic.lean`, written with the extra circle factor of
`SymplecticGeometry.CircleCell.prod`.

## Main definitions

* `SymplecticGeometry.CircleMFSet.prodBase`: the MF-set of bases of the product of two circle
  MF-sets.
* `SymplecticGeometry.CircleMFSet.prod`: the product of two circle MF-sets.

## Main results

* `SymplecticGeometry.CircleMFSet.prodBase_faceIso_apply`: the face identifications of
  `prodBase`.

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

universe v v'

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
  isPLMap_addCircle_sub.comp (((Y.prodMFSet Y'.base).isPLMap_faceShift p s).prodMk
    ((Y'.isPLMap_faceShift p.2 s.2).comp (PLCell.isPLMap_prod_snd.comp
      (PLCell.Iso.isPLMap (PLCell.faceProdIso (Y.base.cell p.1) (Y'.base.cell p.2) s.1 s.2)))))

/-- The circle MF-set with the space of `Y'` and the MF-set of bases `Y.base.prod Y'.base`, whose
map at `p` sends `(n, n')` to `Y'.map p.2 n'` and whose face shifts are those of `Y'` on the
second factor. Its face shift properties give those of the second term of `prodBaseShift`. -/
@[implicit_reducible]
private def prodMFSetSnd : CircleMFSet.{v'} where
  base := Y.base.prod Y'.base
  space := Y'.space
  exists_principalBundle := Y'.exists_principalBundle
  map p := (Y'.map p.2).comp ContinuousMap.snd
  faceShift p s x :=
    Y'.faceShift p.2 s.2 (PLCell.faceProdIso (Y.base.cell p.1) (Y'.base.cell p.2) s.1 s.2 x).2
  isPLMap_faceShift p s := (Y'.isPLMap_faceShift p.2 s.2).comp
    (PLCell.isPLMap_prod_snd.comp
      (PLCell.Iso.isPLMap (PLCell.faceProdIso (Y.base.cell p.1) (Y'.base.cell p.2) s.1 s.2)))
  smul_map_faceIso p s x := by
    have h := Y'.smul_map_faceIso p.2 s.2
      (PLCell.faceProdIso (Y.base.cell p.1) (Y'.base.cell p.2) s.1 s.2 x).2
    rw [PLCell.faceProdIso_apply_snd_coe,
      ← PLCell.Iso.snd_prod_apply (Y.base.faceIso p.1 s.1) _] at h
    simp only [MFSet.prod_faceIso, CategoryTheory.comp_apply]
    -- The goal is `h` with the map `(n, n') ↦ Y'.map p.2 n'` unfolded, at the face index
    -- `((Y.base.prod Y'.base).faceIdx p s).2`, which is `Y'.base.faceIdx p.2 s.2` by definition;
    -- the point depends on that index, so `rw` cannot replace it.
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
  rw [prodBase_faceIso, MFSet.circleShearFaceIso_apply, MFSet.prod_faceIso]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · exact (congrArg Prod.fst (CategoryTheory.comp_apply (C := PLCell.{0}) _ _ _)).trans
      ((PLCell.Iso.fst_prod_apply _ _ _).trans
        (congrArg _ (Subtype.ext (PLCell.faceProdIso_apply_fst_coe _))))
  · exact (congrArg Prod.snd (CategoryTheory.comp_apply (C := PLCell.{0}) _ _ _)).trans
      ((PLCell.Iso.snd_prod_apply _ _ _).trans
        (congrArg _ (Subtype.ext (PLCell.faceProdIso_apply_snd_coe _))))
  · exact congrArg (fun c => HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) c x.val.2)
      ((Y.prodBaseShift_def Y' p _ _).trans
        (congrArg₂ (· - ·) (congrArg _ (Subtype.ext (PLCell.faceProdIso_apply_fst_coe _)))
          (congrArg _ (Subtype.ext (PLCell.faceProdIso_apply_snd_coe _)))))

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
      (PLCell.prod_stratum_le_iff.1 (PLCell.prod_stratum_le_iff.1 x.property).1).2⟩ :=
  congrArg _ (Subtype.ext ((PLCell.faceProdIso_apply_snd_coe _).trans
    (congrArg Prod.snd (PLCell.faceProdIso_apply_fst_coe _))))

/-- The **product of two circle MF-sets** `Y` and `Y'`: the circle MF-set with the MF-set of
bases `prodBase Y Y'`, the space `Y.space × Y'.space` with the diagonal action of the circle, the
map `((n, n'), u) ↦ (u • Y.map i n, Y'.map i' n')` of the product of circle cells
`CircleCell.prod` at the index `(i, i')`, and at a stratum `s` the face shift of `Y'` at the
second coordinate of `s.1`, on the second coordinate of the point. -/
@[expose, implicit_reducible]
def prod : CircleMFSet.{max v v'} where
  base := Y.prodBase Y'
  space := Y.space × Y'.space
  exists_principalBundle := exists_principalBundle_prod Y'.space Y.exists_principalBundle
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

/-- The circle cell of an index `p` of the product of two circle MF-sets is the product of the
circle cells of `p.1` and of `p.2`. -/
@[simp]
theorem prod_circleCell (p : Y.base.ι × Y'.base.ι) :
    (Y.prod Y').circleCell p = (Y.circleCell p.1).prod (Y'.circleCell p.2) :=
  (rfl)

end CircleMFSet

end SymplecticGeometry

end
