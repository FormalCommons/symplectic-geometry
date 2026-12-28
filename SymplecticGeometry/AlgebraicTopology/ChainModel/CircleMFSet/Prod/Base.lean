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

The face identification is built as that of `SymplecticGeometry.CircleMFSet.toMFSet` is: the face
of the cell is identified with the product of the face of the product cell `N × N'` with the
circle (`SymplecticGeometry.CircleCell.faceTotalIso`), then sheared by the difference of the face
shifts (`SymplecticGeometry.PLCell.circleShear`), and mapped by the face identification of the
product of MF-sets `Y.base.prod Y'.base` (`SymplecticGeometry.MFSet.prod`). The axioms of an
MF-set follow, as for `toMFSet`, from those of `Y.base.prod Y'.base` and from two properties of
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
and `i'`, with the isomorphisms of cells `(n, n', u) ↦ (f n, f' n', (h n - h' n') + u)`. These
are compatible with the face identifications because the shifts of `f` and `f'` are compatible
with the face shifts (`SymplecticGeometry.CircleMFSet.Hom.shift_faceIso_of_eq`), as in
`SymplecticGeometry.CircleMFSet.Hom.toMFSet`. Its shift at `(i, i')` is `h'` on the coordinate in
`N'`. The product of morphisms preserves identities and composition.

The forgetful functor `SymplecticGeometry.CircleMFSet.forget` turns the product into the monoidal
product of MF-sets: `SymplecticGeometry.CircleMFSet.forgetProdIso Y Y'` is an isomorphism from
`forget.obj (Y.prod Y')` to `forget.obj Y ⊗ forget.obj Y'`, the identity on indices, with the
isomorphism `(n, n', u, w) ↦ ((n, u + w), (n', w))` (`SymplecticGeometry.CircleCell.prodTotalIso`)
on each cell. Its compatibility with the face identifications holds because both ways send a point
`(n, n', u, w)` of a face to `((φ n, a n + u + w), (φ' n', a' n' + w))`, and it is natural in both
factors.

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

## Main results

* `SymplecticGeometry.CircleMFSet.prodBase_faceIso_apply`: the face identifications of
  `prodBase`.
* `SymplecticGeometry.CircleMFSet.prodMap_id`, `SymplecticGeometry.CircleMFSet.prodMap_comp`: the
  product of morphisms preserves identities and composition.
* `SymplecticGeometry.CircleMFSet.forget_map_prodMap_comp_forgetProdIso_hom`: the comparison with
  the forgetful functor is natural in both factors.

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

/-! ### The face identifications -/

/-- The face identification of `prodBase Y Y'` at a stratum `s` of the cell of `p`: the face of
the total cell of the circle cell of `p` in `Y.prodMFSet Y'.base` is identified with the total
cell of its face (`CircleCell.faceTotalIso`), sheared by `prodBaseShift` and mapped by the face
identification of `Y.base.prod Y'.base`. -/
def prodBaseFaceIso (p : Y.base.ι × Y'.base.ι)
    (s : ((Y.prodMFSet Y'.base).circleCell p).total.Idx) :
    ((Y.prodMFSet Y'.base).circleCell p).total.face s ⟶
      ((Y.prodMFSet Y'.base).circleCell ((Y.base.prod Y'.base).faceIdx p
        (s : ((Y.base.prod Y'.base).cell p).Idx × PLCell.circle.Idx).1)).total :=
  eqToHom (congrArg ((Y.prodMFSet Y'.base).circleCell p).total.face
      (((Y.prodMFSet Y'.base).circleCell p).total_idx_eq_mk s)) ≫
    ((Y.prodMFSet Y'.base).circleCell p).faceTotalIso _ ≫
    PLCell.circleShear _ (Y.isPLMap_prodBaseShift Y' p _) ≫
    PLCell.Iso.prod ((Y.base.prod Y'.base).faceIso p _) (𝟙 PLCell.circle)

variable {Y Y'}

-- The sum is written as in `PLCell.circleShear_apply`.
/-- The face identification `prodBaseFaceIso` maps `(n, u)` to
`(faceIso p s.1 n, prodBaseShift p s.1 n + u)`. -/
theorem prodBaseFaceIso_apply (p : Y.base.ι × Y'.base.ι)
    (s : ((Y.prodMFSet Y'.base).circleCell p).total.Idx)
    (x : ((Y.prodMFSet Y'.base).circleCell p).total.face s) :
    Y.prodBaseFaceIso Y' p s x =
      (((Y.base.prod Y'.base).faceIso p _ ⟨x.val.1, (PLCell.prod_stratum_le_iff.1 x.property).1⟩,
        HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ))
          (Y.prodBaseShift Y' p _ ⟨x.val.1, (PLCell.prod_stratum_le_iff.1 x.property).1⟩)
          x.val.2) :
        ((Y.prodMFSet Y'.base).circleCell ((Y.base.prod Y'.base).faceIdx p
          (s : ((Y.base.prod Y'.base).cell p).Idx × PLCell.circle.Idx).1)).total) := by
  have hx := PLCell.eqToHom_face_apply_coe
    (((Y.prodMFSet Y'.base).circleCell p).total_idx_eq_mk s) x
  have hp : (((Y.prodMFSet Y'.base).circleCell p).faceTotalIso _
      (eqToHom (congrArg ((Y.prodMFSet Y'.base).circleCell p).total.face
        (((Y.prodMFSet Y'.base).circleCell p).total_idx_eq_mk s)) x)).1 =
      ⟨x.val.1, (PLCell.prod_stratum_le_iff.1 x.property).1⟩ :=
    Subtype.ext (by rw [CircleCell.faceTotalIso_apply_fst_coe, hx])
  rw [prodBaseFaceIso, CategoryTheory.comp_apply, CategoryTheory.comp_apply,
    CategoryTheory.comp_apply, PLCell.circleShear_apply, PLCell.Iso.hom_prod_apply,
    CategoryTheory.id_apply, CircleCell.faceTotalIso_apply_snd, hx, hp]

/-- The first coordinate of the image of a stratum `t` under `prodBaseFaceIso` at `s` is the
image of `t.val.1` under the face identification of `Y.base.prod Y'.base`. -/
theorem prodBaseFaceIso_idxIso_apply_fst (p : Y.base.ι × Y'.base.ι)
    (s : ((Y.prodMFSet Y'.base).circleCell p).total.Idx)
    (t : (((Y.prodMFSet Y'.base).circleCell p).total.face s).Idx) :
    ((Y.prodBaseFaceIso Y' p s).idxIso t :
        ((Y.base.prod Y'.base).cell _).Idx × PLCell.circle.Idx).1 =
      ((Y.base.prod Y'.base).faceIso p _).idxIso
        ⟨(t.val : ((Y.base.prod Y'.base).cell p).Idx × PLCell.circle.Idx).1, t.property.1⟩ := by
  rw [prodBaseFaceIso, PLCell.comp_idxIso, PLCell.comp_idxIso, PLCell.comp_idxIso,
    OrderIso.trans_apply, OrderIso.trans_apply, OrderIso.trans_apply, PLCell.Iso.prod_idxIso,
    OrderIso.prodCongr_apply, Prod.map_fst, PLCell.circleShear_idxIso]
  -- The shear is the identity on strata, so its `OrderIso.refl` is passed over by `exact`.
  exact congrArg _ (Subtype.ext ((CircleCell.faceTotalIso_idxIso_apply_fst_coe _).trans
    (congrArg Prod.fst (PLCell.eqToHom_face_idxIso_apply_coe
      (((Y.prodMFSet Y'.base).circleCell p).total_idx_eq_mk s) t))))

/-! ### The MF-set of bases of the product -/

variable (Y Y')

/-- The **MF-set of bases of the product of two circle MF-sets** `Y` and `Y'`: its indices are
the pairs `(i, i')` of indices of `Y.base` and of `Y'.base`, the cell of `(i, i')` is the base
`(N × N') × S¹` of the product of the circle cells of `i` and `i'` (`CircleMFSet.prodBase_cell`),
the face of that cell at `σ` has the index `(Y.base.faceIdx i σ.1.1, Y'.base.faceIdx i' σ.1.2)`,
and it is identified with the cell of that index by `(n, n', u) ↦ (φ n, φ' n', (a n - a' n') + u)`,
with `φ`, `φ'` the face identifications of the bases and `a`, `a'` the face shifts of `Y` and `Y'`
(`CircleMFSet.prodBase_faceIso_apply`).

The body is exposed, and `implicit_reducible`, so that a pair of indices is accepted as an index
and the points of a cell are pairs. -/
@[expose, implicit_reducible]
def prodBase : MFSet.{0} where
  ι := Y.base.ι × Y'.base.ι
  cell p := ((Y.prodMFSet Y'.base).circleCell p).total
  faceIdx p s :=
    (Y.base.prod Y'.base).faceIdx p (s : ((Y.base.prod Y'.base).cell p).Idx × PLCell.circle.Idx).1
  faceIso := Y.prodBaseFaceIso Y'
  faceIdx_top p := (Y.base.prod Y'.base).faceIdx_top p
  faceIso_top p := ConcreteCategory.hom_ext (C := PLCell.{0}) _ _ fun x => by
    rw [prodBaseFaceIso_apply, CategoryTheory.comp_apply, PLCell.coe_faceTopIso]
    refine Eq.trans ?_ ((Y.prodMFSet Y'.base).eqToHom_total_apply
      ((Y.base.prod Y'.base).faceIdx_top p).symm _ x.val).symm
    have h0 : ∀ z, Y.prodBaseShift Y' p
        (⊤ : ((Y.prodMFSet Y'.base).circleCell p).total.Idx).1 z = 0 :=
      Y.prodBaseShift_top Y' p
    refine Prod.ext ((Y.base.prod Y'.base).faceIso_top_apply p _) ?_
    exact (congrArg (fun c => HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) c x.val.2)
      (h0 _)).trans (zero_add (M := AddCircle (1 : ℝ)) _)
  faceIdx_faceIdx p s t := by
    rw [prodBaseFaceIso_idxIso_apply_fst]
    exact (Y.base.prod Y'.base).faceIdx_faceIdx p _ _
  faceIso_faceIso p s t := ConcreteCategory.hom_ext (C := PLCell.{0}) _ _ fun x => by
    have hy := PLCell.Iso.face_apply_coe (Y.prodBaseFaceIso Y' p s) t x
    rw [prodBaseFaceIso_apply] at hy
    have hz := PLCell.faceFaceIso_apply_coe _ s t x
    have hidx : (Y.base.prod Y'.base).faceIdx ((Y.base.prod Y'.base).faceIdx p _)
        ((Y.prodBaseFaceIso Y' p s).idxIso t).1 =
        (Y.base.prod Y'.base).faceIdx p
          (t.val : ((Y.base.prod Y'.base).cell p).Idx × PLCell.circle.Idx).1 := by
      rw [prodBaseFaceIso_idxIso_apply_fst]
      exact (Y.base.prod Y'.base).faceIdx_faceIdx p _ _
    let xb : (((Y.base.prod Y'.base).cell p).face _).face
        ⟨(t.val : ((Y.base.prod Y'.base).cell p).Idx × PLCell.circle.Idx).1, t.property.1⟩ :=
      ⟨⟨x.val.val.1, (PLCell.prod_stratum_le_iff.1 x.val.property).1⟩,
        (PLCell.face_stratum_le_iff (X := (Y.base.prod Y'.base).cell p)).mpr
          (PLCell.prod_stratum_le_iff.1 (PLCell.face_stratum_le_iff.mp x.property)).1⟩
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, CategoryTheory.comp_apply,
      (Y.prodMFSet Y'.base).eqToHom_total_apply hidx, prodBaseFaceIso_apply,
      prodBaseFaceIso_apply]
    refine Prod.ext ?_ ?_
    · exact (Y.base.prod Y'.base).faceIso_faceIso_apply_of_eq xb
        (prodBaseFaceIso_idxIso_apply_fst p s t).symm rfl hidx _ (congrArg Prod.fst hy) _
        (congrArg Prod.fst hz)
    · exact (congrArg (HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ))
        (γ := AddCircle (1 : ℝ)) _) (congrArg Prod.snd hy)).trans
        ((add_left_comm (_ : AddCircle (1 : ℝ)) _ _).trans
        ((add_assoc (_ : AddCircle (1 : ℝ)) _ _).symm.trans
          (congrArg₂ (HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)))
          (Y.prodBaseShift_add_prodBaseShift_of_eq Y' xb
            (prodBaseFaceIso_idxIso_apply_fst p s t).symm rfl _ (congrArg Prod.fst hy) _
            (congrArg Prod.fst hz))
          (congrArg Prod.snd hz).symm)))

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
    (Y.prodBase Y').faceIso p s = Y.prodBaseFaceIso Y' p s :=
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
  rw [prodBase_faceIso, prodBaseFaceIso_apply, MFSet.prod_faceIso]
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
  exists_principalBundle := Y.exists_principalBundle.prod Y'.space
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

/-! ### The product of morphisms -/

variable {Y Y'} {Z W : CircleMFSet.{v}} {Z' W' : CircleMFSet.{v'}}

/-- The isomorphism of cells of `prodBaseMap f f'` at `p`: it maps `((n, n'), u)` to
`((f n, f' n'), (h n - h' n') + u)`, where `f n` and `f' n'` are the images under the isomorphisms
of cells of the morphisms of bases of `f` and `f'`, and `h`, `h'` are the shifts of `f` and `f'`.
It is the shear `PLCell.circleShear` by the difference of the shifts, followed by the product of
the isomorphisms of cells. -/
def prodBaseMapIso (f : Y ⟶ Z) (f' : Y' ⟶ Z') (p : Y.base.ι × Y'.base.ι) :
    (Y.prodBase Y').cell p ⟶
      (Z.prodBase Z').cell ((Hom.base f).map p.1, (Hom.base f').map p.2) :=
  PLCell.circleShear ((Y.base.cell p.1).prod (Y'.base.cell p.2))
      (h := fun n => Hom.shift f p.1 n.1 - Hom.shift f' p.2 n.2)
      (isPLMap_addCircle_sub.comp
        (((Hom.isPLMap_shift f p.1).comp PLCell.isPLMap_prod_fst).prodMk
          ((Hom.isPLMap_shift f' p.2).comp PLCell.isPLMap_prod_snd))) ≫
    PLCell.Iso.prod (((Hom.base f).iso p.1).prod ((Hom.base f').iso p.2)) (𝟙 PLCell.circle)

-- The sum is written as in `PLCell.circleShear_apply`.
/-- The isomorphism `prodBaseMapIso f f' p` maps `((n, n'), u)` to
`((f n, f' n'), (h n - h' n') + u)`. -/
theorem prodBaseMapIso_apply (f : Y ⟶ Z) (f' : Y' ⟶ Z') (p : Y.base.ι × Y'.base.ι)
    (x : (Y.prodBase Y').cell p) :
    prodBaseMapIso f f' p x =
      ((((Hom.base f).iso p.1 x.1.1, (Hom.base f').iso p.2 x.1.2),
        HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ))
          (Hom.shift f p.1 x.1.1 - Hom.shift f' p.2 x.1.2) x.2) :
        (Z.prodBase Z').cell ((Hom.base f).map p.1, (Hom.base f').map p.2)) := by
  rw [prodBaseMapIso, CategoryTheory.comp_apply, PLCell.circleShear_apply,
    PLCell.Iso.hom_prod_apply, PLCell.Iso.hom_prod_apply, CategoryTheory.id_apply]

/-- The isomorphism `prodBaseMapIso f f' p` maps a stratum `s` to the stratum whose first two
coordinates are the images of those of `s` under the isomorphisms of cells of the morphisms of
bases of `f` and `f'`, and whose circle coordinate is that of `s`. -/
theorem prodBaseMapIso_idxIso (f : Y ⟶ Z) (f' : Y' ⟶ Z') (p : Y.base.ι × Y'.base.ι) :
    (prodBaseMapIso f f' p).idxIso =
      (((Hom.base f).iso p.1).idxIso.prodCongr ((Hom.base f').iso p.2).idxIso).prodCongr
        (OrderIso.refl _) := by
  rw [prodBaseMapIso, PLCell.comp_idxIso, PLCell.circleShear_idxIso, PLCell.Iso.prod_idxIso,
    PLCell.Iso.prod_idxIso, PLCell.id_idxIso]
  exact OrderIso.refl_trans _

/-- The isomorphism `eqToHom` between cells of `prodBase Z Z'` along an equality of indices is
`eqToHom` on the two coordinates in the cells of `Z.base` and `Z'.base`, and the identity on the
circle coordinate. -/
private theorem eqToHom_prodBase_cell_apply {q q' : Z.base.ι × Z'.base.ι} (h : q = q')
    (y : (Z.prodBase Z').cell q) :
    eqToHom (congrArg (Z.prodBase Z').cell h) y =
      (((eqToHom (congrArg Z.base.cell (congrArg Prod.fst h)) y.1.1,
          eqToHom (congrArg Z'.base.cell (congrArg Prod.snd h)) y.1.2), y.2) :
        (Z.prodBase Z').cell q') := by
  subst h
  simp only [eqToHom_refl, CategoryTheory.id_apply]
  rfl

/-- The **product of morphisms** `f : Y ⟶ Z` and `f' : Y' ⟶ Z'` of circle MF-sets on the MF-sets
of bases of the products, `prodBase Y Y' ⟶ prodBase Z Z'`: it sends the index `(i, i')` to the pair
of the images of `i` and `i'` under the morphisms of bases of `f` and `f'`, with the isomorphisms
of cells `((n, n'), u) ↦ ((f n, f' n'), (h n - h' n') + u)` of `prodBaseMapIso`, where `h` and
`h'` are the shifts of `f` and `f'`. Its compatibility with the face identifications comes from
that of the shifts with the face shifts, `CircleMFSet.Hom.shift_faceIso_of_eq`. -/
@[expose]
def prodBaseMap (f : Y ⟶ Z) (f' : Y' ⟶ Z') : Y.prodBase Y' ⟶ Z.prodBase Z' where
  map p := ((Hom.base f).map p.1, (Hom.base f').map p.2)
  iso := prodBaseMapIso f f'
  map_faceIdx p s := by
    have h := (MFSet.prodMap (Hom.base f) (Hom.base f')).map_faceIdx p s.1
    rw [MFSet.prodMap_iso, PLCell.Iso.prod_idxIso] at h
    rw [prodBase_faceIdx, prodBase_faceIdx, prodBaseMapIso_idxIso]
    exact h
  faceIso_comp_iso p s := ConcreteCategory.hom_ext (C := PLCell.{0}) _ _ fun x => by
    have hy := PLCell.Iso.face_apply_coe (prodBaseMapIso f f' p) s x
    rw [prodBaseMapIso_apply] at hy
    have hu₁ : ((Hom.base f).iso p.1).idxIso s.1.1 = ((prodBaseMapIso f f' p).idxIso s).1.1 := by
      rw [prodBaseMapIso_idxIso]
      rfl
    have hu₂ : ((Hom.base f').iso p.2).idxIso s.1.2 = ((prodBaseMapIso f f' p).idxIso s).1.2 := by
      rw [prodBaseMapIso_idxIso]
      rfl
    -- The equality of indices along which the faces are identified, by coordinates.
    have hidx₁ := (congrArg (Z.base.faceIdx _) hu₁).symm.trans ((Hom.base f).map_faceIdx _ _).symm
    have hidx₂ :=
      (congrArg (Z'.base.faceIdx _) hu₂).symm.trans ((Hom.base f').map_faceIdx _ _).symm
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, CategoryTheory.comp_apply,
      prodBase_faceIso_apply, prodBaseMapIso_apply,
      eqToHom_prodBase_cell_apply (Prod.ext hidx₁ hidx₂), prodBase_faceIso_apply]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact (Hom.base f).iso_faceIso_apply_of_eq _ hu₁ hidx₁ _
        (congrArg (fun q => q.1.1) hy)
    · exact (Hom.base f').iso_faceIso_apply_of_eq _ hu₂ hidx₂ _
        (congrArg (fun q => q.1.2) hy)
    · have e₁ := Hom.shift_faceIso_of_eq f
        (x := ⟨x.val.1.1, (PLCell.prod_stratum_le_iff.1 (PLCell.prod_stratum_le_iff.1
          x.property).1).1⟩) hu₁
        (y := ⟨(PLCell.Iso.face (prodBaseMapIso f f' p) s x).val.1.1,
          (PLCell.prod_stratum_le_iff.1 (PLCell.prod_stratum_le_iff.1
            (PLCell.Iso.face (prodBaseMapIso f f' p) s x).property).1).1⟩)
        (congrArg (fun q => q.1.1) hy)
      have e₂ := Hom.shift_faceIso_of_eq f'
        (x := ⟨x.val.1.2, (PLCell.prod_stratum_le_iff.1 (PLCell.prod_stratum_le_iff.1
          x.property).1).2⟩) hu₂
        (y := ⟨(PLCell.Iso.face (prodBaseMapIso f f' p) s x).val.1.2,
          (PLCell.prod_stratum_le_iff.1 (PLCell.prod_stratum_le_iff.1
            (PLCell.Iso.face (prodBaseMapIso f f' p) s x).property).1).2⟩)
        (congrArg (fun q => q.1.2) hy)
      have key : ∀ c c' a a' u b b' h h' w : AddCircle (1 : ℝ), a + c = h + b →
          a' + c' = h' + b' → w = h - h' + u → c - c' + (a - a' + u) = b - b' + w := by
        intro c c' a a' u b b' h h' w e e' hw
        rw [hw, eq_sub_of_add_eq' e, eq_sub_of_add_eq' e']
        abel
      exact key _ _ _ _ _ _ _ _ _ _ e₁ e₂ (congrArg Prod.snd hy)

@[simp]
theorem prodBaseMap_map (f : Y ⟶ Z) (f' : Y' ⟶ Z') (p : Y.base.ι × Y'.base.ι) :
    (prodBaseMap f f').map p = ((Hom.base f).map p.1, (Hom.base f').map p.2) :=
  (rfl)

theorem prodBaseMap_iso (f : Y ⟶ Z) (f' : Y' ⟶ Z') (p : Y.base.ι × Y'.base.ι) :
    (prodBaseMap f f').iso p = prodBaseMapIso f f' p :=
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
  prodBaseMapIso_apply f f' p x

variable (Y Y') in
/-- The product of the identities on the MF-sets of bases is the identity of `prodBase Y Y'`. -/
@[simp]
theorem prodBaseMap_id : prodBaseMap (𝟙 Y) (𝟙 Y') = 𝟙 (Y.prodBase Y') :=
  -- The maps of indices agree by definition, so the `eqToHom` of `MFSet.hom_ext` is closed as an
  -- identity by `Category.comp_id`.
  MFSet.hom_ext (fun _ => rfl) fun p => (Category.comp_id _).trans <|
    ConcreteCategory.hom_ext (C := PLCell.{0}) _ _ fun x => by
      refine (prodBaseMap_iso_apply _ _ p x).trans ?_
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (MFSet.id_iso _ p) x).symm
      refine Eq.trans ?_ (CategoryTheory.id_apply x).symm
      -- `Hom.base (𝟙 Y)` is `𝟙 Y.base` (`id_base`), which `rw` cannot use since the points depend
      -- on the index; `exact` sees it by definition.
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · exact (ConcreteCategory.congr_hom (MFSet.id_iso _ _) _).trans (CategoryTheory.id_apply _)
      · exact (ConcreteCategory.congr_hom (MFSet.id_iso _ _) _).trans (CategoryTheory.id_apply _)
      · simp

/-- The product of morphisms on the MF-sets of bases preserves composition. -/
@[simp]
theorem prodBaseMap_comp (f : Y ⟶ Z) (g : Z ⟶ W) (f' : Y' ⟶ Z') (g' : Z' ⟶ W') :
    prodBaseMap (f ≫ g) (f' ≫ g') = prodBaseMap f f' ≫ prodBaseMap g g' :=
  -- As in `prodBaseMap_id`, the maps of indices agree by definition.
  MFSet.hom_ext (fun _ => rfl) fun p => (Category.comp_id _).trans <|
    ConcreteCategory.hom_ext (C := PLCell.{0}) _ _ fun x => by
      refine (prodBaseMap_iso_apply _ _ p x).trans ?_
      refine Eq.trans ?_
        (ConcreteCategory.congr_hom (MFSet.comp_iso (prodBaseMap f f') (prodBaseMap g g') p) x).symm
      refine Eq.trans ?_ (CategoryTheory.comp_apply _ _ x).symm
      refine Eq.trans ?_ (congrArg _ (prodBaseMap_iso_apply f f' p x)).symm
      refine Eq.trans ?_ (prodBaseMap_iso_apply g g' ((prodBaseMap f f').map p) _).symm
      -- `Hom.base (f ≫ g)` is `Hom.base f ≫ Hom.base g` (`comp_base`), seen by `exact` by
      -- definition as in `prodBaseMap_id`.
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · exact (ConcreteCategory.congr_hom (MFSet.comp_iso _ _ _) _).trans
          (CategoryTheory.comp_apply _ _ _)
      · exact (ConcreteCategory.congr_hom (MFSet.comp_iso _ _ _) _).trans
          (CategoryTheory.comp_apply _ _ _)
      · -- The index `((prodBaseMap f f').map p).1` of the shift of `g` is `f.base.map p.1` by
        -- definition, but the point depends on it, so the identity is applied up to that.
        have key : ∀ a b c d u : AddCircle (1 : ℝ), a + b - (c + d) + u = b - d + (a - c + u) :=
          fun _ _ _ _ _ => by abel
        exact key _ _ _ _ _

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
bases and `a`, `a'` the face shifts of `Y` and `Y'`. -/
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
  rw [dcongr_arg ((Y.toMFSet.prod Y'.toMFSet).faceIso p)
    (CircleCell.prodTotalIso_idxIso_apply_mk (Y.circleCell p.1) (Y'.circleCell p.2) s₁ s₂ r r')]
  simp only [Category.assoc, eqToHom_trans]
  refine ConcreteCategory.hom_ext (C := PLCell.{0}) _ _ fun x => ?_
  -- The image of `x` under the face of `prodTotalIso`, as a point of the total cells.
  have hT := (PLCell.eqToHom_face_apply_coe
    (CircleCell.prodTotalIso_idxIso_apply_mk (Y.circleCell p.1) (Y'.circleCell p.2) s₁ s₂ r r')
    (PLCell.Iso.face ((Y.circleCell p.1).prodTotalIso (Y'.circleCell p.2)) _ x)).trans
    ((PLCell.Iso.face_apply_coe _ _ x).trans (CircleCell.prodTotalIso_apply _ _ _))
  -- Its coordinates, read through `PLCell.faceProdIso`.
  have hF := PLCell.faceProdIso_apply_fst_coe (X := (Y.circleCell p.1).total)
    (Y := (Y'.circleCell p.2).total) (eqToHom (congrArg ((Y.toMFSet.prod Y'.toMFSet).cell p).face
      (CircleCell.prodTotalIso_idxIso_apply_mk (Y.circleCell p.1) (Y'.circleCell p.2) s₁ s₂ r r'))
      (PLCell.Iso.face ((Y.circleCell p.1).prodTotalIso (Y'.circleCell p.2)) _ x))
  have hS := PLCell.faceProdIso_apply_snd_coe (X := (Y.circleCell p.1).total)
    (Y := (Y'.circleCell p.2).total) (eqToHom (congrArg ((Y.toMFSet.prod Y'.toMFSet).cell p).face
      (CircleCell.prodTotalIso_idxIso_apply_mk (Y.circleCell p.1) (Y'.circleCell p.2) s₁ s₂ r r'))
      (PLCell.Iso.face ((Y.circleCell p.1).prodTotalIso (Y'.circleCell p.2)) _ x))
  have h₁ := (congrArg Prod.fst hF).trans (congrArg (fun q => q.1.1) hT)
  have h₂ := (congrArg Prod.snd hF).trans (congrArg (fun q => q.1.2) hT)
  have h₃ := (congrArg Prod.fst hS).trans (congrArg (fun q => q.2.1) hT)
  have h₄ := (congrArg Prod.snd hS).trans (congrArg (fun q => q.2.2) hT)
  have key : ∀ a a' u w b c : AddCircle (1 : ℝ), a = b → u + w = c →
      a - a' + u + (a' + w) = b + c := by
    rintro a a' u w _ _ rfl rfl
    abel
  simp only [CategoryTheory.comp_apply]
  -- The last `eqToHom` is along an equality of indices that holds by definition.
  rw [PLCell.eqToHom_apply, cast_eq, MFSet.prod_faceIso, CategoryTheory.comp_apply,
    PLCell.Iso.hom_prod_apply, toMFSet_faceIso, toMFSet_faceIso, toMFSet_faceIso,
    toMFSetFaceIso_apply, toMFSetFaceIso_apply, toMFSetFaceIso_apply,
    CircleCell.prodTotalIso_apply]
  -- `erw`: the MF-set of bases and the face shifts of `Y.prod Y'` are `prodBase Y Y'` and those
  -- of `prod_faceShift_apply` by definition.
  erw [prod_faceShift_apply, prodBase_faceIso_apply]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> dsimp only
  · exact congrArg _ (Subtype.ext h₁.symm)
  · exact key _ _ _ _ _ _ (congrArg _ (Subtype.ext h₁.symm)) h₂.symm
  · exact congrArg _ (Subtype.ext h₃.symm)
  · exact congrArg₂ (· + ·) (congrArg _ (Subtype.ext h₃.symm)) h₄.symm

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
@[simp]
theorem forgetProdIso_hom_iso (p : Y.base.ι × Y'.base.ι) :
    (forgetProdIso Y Y').hom.iso p = (Y.circleCell p.1).prodTotalIso (Y'.circleCell p.2) :=
  (rfl)

/-- The inverse of the comparison of the forgetful functor with the product of two circle MF-sets
is the identity on indices. -/
@[simp]
theorem forgetProdIso_inv_map (p : Y.base.ι × Y'.base.ι) :
    (forgetProdIso Y Y').inv.map p = p :=
  (rfl)

/-- The isomorphism of cells at `p` of the inverse of the comparison of the forgetful functor with
the product of two circle MF-sets is the inverse of `CircleCell.prodTotalIso`. -/
@[simp]
theorem forgetProdIso_inv_iso (p : Y.base.ι × Y'.base.ι) :
    (forgetProdIso Y Y').inv.iso p =
      inv ((Y.circleCell p.1).prodTotalIso (Y'.circleCell p.2)) :=
  -- `MFSet.isoOfEquiv_inv_iso`, whose `eqToHom` is along an equality of cells of the same index.
  Category.id_comp _

variable {Y Y'}

/-- The step of `forget_map_prodMap_comp_forgetProdIso_hom` at an index `p`: both ways send
`(n, n', u, w)` to `((f n, h n + u + w), (f' n', h' n' + w))`, where `h` and `h'` are the shifts of
`f` and `f'`. -/
private theorem prodMap_toMFSet_iso_comp_prodTotalIso (f : Y ⟶ Z) (f' : Y' ⟶ Z')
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

/-- **Naturality of the comparison** of the forgetful functor with the product of two circle
MF-sets: for `f : Y ⟶ Z` and `f' : Y' ⟶ Z'`, the comparison carries the forgetful image of
`prodMap f f'` to the monoidal product `forget.map f ⊗ₘ forget.map f'`, which is
`MFSet.prodMap (forget.map f) (forget.map f')` (`MFSet.tensorHom_eq`). -/
@[reassoc]
theorem forget_map_prodMap_comp_forgetProdIso_hom (f : Y ⟶ Z) (f' : Y' ⟶ Z') :
    forget.map (prodMap f f') ≫ (forgetProdIso Z Z').hom =
      (forgetProdIso Y Y').hom ≫ (forget.map f ⊗ₘ forget.map f') :=
  MFSet.hom_ext (fun _ => rfl) fun p => by
    -- The `eqToHom` is along an equality of indices that holds by definition, which `rw` does not
    -- see through.
    erw [eqToHom_refl, Category.comp_id]
    exact prodMap_toMFSet_iso_comp_prodTotalIso f f' p

end Forget

end CircleMFSet

end SymplecticGeometry

end
