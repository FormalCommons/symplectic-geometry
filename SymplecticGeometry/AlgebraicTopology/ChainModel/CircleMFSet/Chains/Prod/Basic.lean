/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prod.Base
import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Orientation
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Prod

/-!
# Products of generators of equivariant chains

Let `Y` and `Y'` be circle MF-sets and `X`, `X'` spaces with actions of `Circle`; the circle acts
on `X × X'` diagonally. For equivariant maps `σ` over an index `i` of `Y` and `σ'` over an index
`i'` of `Y'` (`SymplecticGeometry.CircleMFSet.EquivariantCellMap`), the product
`SymplecticGeometry.CircleMFSet.EquivariantCellMap.prod σ σ'` is the equivariant map over
`(i, i')` of the product of circle MF-sets `Y.prod Y'` that sends a point of its total cell to the
pair of the images under `σ` and `σ'` of the two points that the isomorphism
`SymplecticGeometry.CircleCell.prodTotalIso`, `(n, n', u, w) ↦ ((n, u + w), (n', w))`, gives,
with the factors reordered from `(X × Y.space) × (X' × Y'.space)` to
`(X × X') × (Y.space × Y'.space)`. Since that isomorphism commutes with the translations of the
last circle coordinate and with the equivariant maps of the circle cells
(`SymplecticGeometry.CircleCell.totalMap_prodTotalIso_apply`), this is again an equivariant map.

The base cell of `(i, i')` is `(N × N') × S¹`, where `N` and `N'` are the base cells of `i` and
`i'`, so the product of generators of degrees `m` and `n`
(`SymplecticGeometry.CircleMFSet.EquivariantFamily.prod`) has degree `m + n + 1` [Pardon2016,
§8.7].

The model circle has one stratum, so the strata of the base cell are the strata `((s, s'), ⊤)`.
The face of a product of generators at such a stratum is the product of their faces at `s` and
at `s'` (`SymplecticGeometry.CircleMFSet.EquivariantFamily.faceAt_prod`): a point
`(n, n', u, w)` of the face of the total cell goes, by the face identification of `Y.prod Y'` and
then by `prodTotalIso`, to `((φ n, a n - a' n' + u + a' n' + w), (φ' n', a' n' + w))`, which is
`((φ n, a n + (u + w)), (φ' n', a' n' + w))`, the image of `((n, u + w), (n', w))` under the face
identifications of `Y` and of `Y'`; here `φ`, `φ'` are the face identifications of the bases and
`a`, `a'` the face shifts (`SymplecticGeometry.CircleMFSet.prodBase_faceIso_apply`,
`SymplecticGeometry.CircleMFSet.prod_faceShift_apply`).

The MF-set of bases `Y.prodBase Y'` is the sheared product of `Y.base.prod Y'.base` with the
circle, so its face coefficients at `((s, ⊤), ⊤)` and at `((⊤, s'), ⊤)` on the orientation
`(z ⊗ z') ⊗ w` are given by `SymplecticGeometry.MFSet.faceCoeff_circleShear_orientationProd_tmul`
and the face coefficients of products of MF-sets (`SymplecticGeometry.MFSet.faceCoeff_prod_left`,
`SymplecticGeometry.MFSet.faceCoeff_prod_right`). The circle coordinate comes last, so it adds no
sign: the sign is `(-1) ^ dim N` at `((⊤, s'), ⊤)`, as for the product of MF-sets, and there is
none at `((s, ⊤), ⊤)`.

## Main definitions

* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.prod`: the product of two equivariant maps.
* `SymplecticGeometry.CircleMFSet.EquivariantFamily.prod`: the product of two generators of
  equivariant chains, of degree one more than the sum of their degrees.

## Main results

* `SymplecticGeometry.CircleMFSet.EquivariantFamily.faceAt_prod`,
  `SymplecticGeometry.CircleMFSet.EquivariantFamily.faceAt_prod_left`,
  `SymplecticGeometry.CircleMFSet.EquivariantFamily.faceAt_prod_right`: the faces of a product of
  generators.
* `SymplecticGeometry.CircleMFSet.prodBase_faceCoeff_left`,
  `SymplecticGeometry.CircleMFSet.prodBase_faceCoeff_right`: the face coefficients of the MF-set
  of bases of the product.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory TensorProduct

namespace SymplecticGeometry

universe v v' w w'

namespace CircleMFSet

variable {Y : CircleMFSet.{v}} {Y' : CircleMFSet.{v'}} {X : Type w} {X' : Type w'}
  [TopologicalSpace X] [MulAction Circle X] [TopologicalSpace X'] [MulAction Circle X']

namespace EquivariantCellMap

/-- The **product of equivariant maps** `σ` over an index `i` of `Y` and `σ'` over an index `i'`
of `Y'`: the equivariant map over `(i, i')` of `Y.prod Y'`, for the diagonal action of the circle
on `X × X'`, that sends a point `x` of the total cell to `((σ q.1).1, (σ' q.2).1)` and
`((σ q.1).2, (σ' q.2).2)`, where `q` is the image of `x` under `CircleCell.prodTotalIso`,
`(n, n', u, w) ↦ ((n, u + w), (n', w))`. -/
def prod {i : Y.base.ι} {i' : Y'.base.ι} (σ : Y.EquivariantCellMap X i)
    (σ' : Y'.EquivariantCellMap X' i') : (Y.prod Y').EquivariantCellMap (X × X') (i, i') where
  map := (Homeomorph.prodProdProdComm X Y.space X' Y'.space).toContinuousMap.comp
    ((σ.map.prodMap σ'.map).comp
      ⟨_, map_continuous (ConcreteCategory.hom
        ((Y.circleCell i).prodTotalIso (Y'.circleCell i')))⟩)
  map_add p a b := by
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.prodMap_apply,
      CircleCell.prodTotalIso_apply, Prod.map_apply]
    have h := σ.map_add p.1.1 (HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) p.2 a) b
    rw [add_assoc] at h
    rw [h, σ'.map_add p.1.2 a b]
    rfl
  snd_map p := by
    refine Eq.trans ?_
      (CircleCell.totalMap_prodTotalIso_apply (Y.circleCell i) (Y'.circleCell i') p)
    exact Prod.ext (σ.snd_map _) (σ'.snd_map _)

/-- The map of the product of equivariant maps `σ` and `σ'` at a point `x` of the total cell is
the reordered pair of the images under `σ` and `σ'` of the two coordinates of the image of `x`
under `CircleCell.prodTotalIso`. -/
@[simp]
theorem prod_map_apply {i : Y.base.ι} {i' : Y'.base.ι} (σ : Y.EquivariantCellMap X i)
    (σ' : Y'.EquivariantCellMap X' i') (x : ((Y.prod Y').circleCell (i, i')).total) :
    (σ.prod σ').map x =
      (((σ.map ((Y.circleCell i).prodTotalIso (Y'.circleCell i') x).1).1,
          (σ'.map ((Y.circleCell i).prodTotalIso (Y'.circleCell i') x).2).1),
        ((σ.map ((Y.circleCell i).prodTotalIso (Y'.circleCell i') x).1).2,
          (σ'.map ((Y.circleCell i).prodTotalIso (Y'.circleCell i') x).2).2)) :=
  (rfl)

end EquivariantCellMap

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
  -- Their images under the face identifications of the total cells of `Y` and `Y'` are the two
  -- coordinates of `prodTotalIso` of the image of `y`.
  have h₁ : (Y.circleCell (Y.base.faceIdx i s)).prodTotalIso
      (Y'.circleCell (Y'.base.faceIdx i' s')) ((Y.prod Y').toMFSet.faceIso (i, i')
        ((((((s, s') : ((Y.base.cell i).prod (Y'.base.cell i')).Idx), ⊤) :
          ((Y.prod Y').base.cell (i, i')).Idx), ⊤) : _ × PLCell.circle.Idx) y) =
      (Y.toMFSet.faceIso i ((s, ⊤) : _ × PLCell.circle.Idx) a,
        Y'.toMFSet.faceIso i' ((s', ⊤) : _ × PLCell.circle.Idx) b) := by
    rw [CircleCell.prodTotalIso_apply, toMFSet_faceIso_apply]
    -- `erw`: the faces of the total cells of `Y` and `Y'` are faces of the cells of `Y.toMFSet` and
    -- `Y'.toMFSet` by definition.
    erw [toMFSet_faceIso_apply, toMFSet_faceIso_apply]
    -- `erw`: the MF-set of bases of `Y.prod Y'` is `Y.prodBase Y'` by definition.
    erw [prodBase_faceIso_apply, prod_faceShift_apply]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      simp only [ha, hb, CircleCell.prodTotalIso_apply]
    abel
  rw [h₁]
  exact Prod.ext (ha.symm.trans (congrArg Subtype.val (IsIso.hom_inv_id_apply _ a)).symm)
    (hb.symm.trans (congrArg Subtype.val (IsIso.hom_inv_id_apply _ b)).symm)

namespace EquivariantFamily

/-- The **product of generators** `g` of degree `m` of the equivariant chains of `Y` on `X` and
`g'` of degree `n` of those of `Y'` on `X'`: the generator of degree `m + n + 1` of the
equivariant chains of `Y.prod Y'` on `X × X'`, with the diagonal action of the circle, with index
`(g.idx, g'.idx)` and the product of their equivariant maps
(`SymplecticGeometry.CircleMFSet.EquivariantCellMap.prod`). The degree is one more than `m + n`
since the base cell of `(g.idx, g'.idx)` is `(N × N') × S¹`.

It is `implicit_reducible`, as `SymplecticGeometry.MFSet.CellMapFamily.prod`, so that the base
cell of its index is seen as that product when implicit arguments are unified. -/
@[expose, implicit_reducible]
def prod {m n : ℕ} (g : (Y.equivariantFamily X).Generator m)
    (g' : (Y'.equivariantFamily X').Generator n) :
    ((Y.prod Y').equivariantFamily (X × X')).Generator (m + n + 1) where
  idx := (g.idx, g'.idx)
  -- The base cell is `(N × N') × S¹`, whose greatest stratum has the sum of the dimensions.
  dim_top := congrArg₂ (· + ·) (congrArg₂ (· + ·) g.dim_top g'.dim_top) (PLCell.circle_dim ⊤)
  val := EquivariantCellMap.prod (X := X) (X' := X') g.val g'.val

/-- The index of a product of generators is the pair of their indices. -/
@[simp]
theorem prod_idx {m n : ℕ} (g : (Y.equivariantFamily X).Generator m)
    (g' : (Y'.equivariantFamily X').Generator n) :
    (prod g g').idx = (g.idx, g'.idx) :=
  (rfl)

/-- The element of a product of generators is the product of their elements. -/
@[simp]
theorem prod_val {m n : ℕ} (g : (Y.equivariantFamily X).Generator m)
    (g' : (Y'.equivariantFamily X').Generator n) :
    (prod g g').val = EquivariantCellMap.prod (X := X) (X' := X') g.val g'.val :=
  (rfl)

/-- The face of a product of generators at a stratum `((s, s'), ⊤)` of the base cell
`(N × N') × S¹` of its index is the product of the faces of the generators at `s` and at `s'`.
These are all the strata of the base cell, since the model circle has one stratum. -/
theorem faceAt_prod {m n k l : ℕ} (g : (Y.equivariantFamily X).Generator m)
    (g' : (Y'.equivariantFamily X').Generator n) (s : (Y.base.cell g.idx).Idx)
    (s' : (Y'.base.cell g'.idx).Idx) (hs : (Y.base.cell g.idx).dim s = k)
    (hs' : (Y'.base.cell g'.idx).dim s' = l) :
    (prod g g').faceAt ((((s, s') : ((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).Idx), ⊤) :
        ((Y.prod Y').base.cell (g.idx, g'.idx)).Idx)
        (by rw [← hs, ← hs']; rfl) =
      prod (g.faceAt s hs) (g'.faceAt s' hs') := by
  refine MFSet.Family.Generator.ext rfl ((EquivariantCellMap.cast_eq_iff rfl _ _).mpr fun x => ?_)
  rw [faceAt_val_map_apply, eqToHom_refl, CategoryTheory.id_apply, prod_val, prod_val,
    EquivariantCellMap.prod_map_apply, EquivariantCellMap.prod_map_apply, faceAt_val_map_apply,
    faceAt_val_map_apply]
  exact congrArg (fun q => (((EquivariantCellMap.map (X := X) g.val q.1).1,
      (EquivariantCellMap.map (X := X') g'.val q.2).1),
      ((EquivariantCellMap.map (X := X) g.val q.1).2,
        (EquivariantCellMap.map (X := X') g'.val q.2).2)))
    (prodTotalIso_inv_toMFSet_faceIso_apply g.idx g'.idx s s' x)

/-- The face of a product of generators at a stratum `((s, ⊤), ⊤)` of the base cell, with `s` of
codimension one, is the product of the face of the first generator at `s` with the second. -/
theorem faceAt_prod_left {m n : ℕ} (g : (Y.equivariantFamily X).Generator (m + 1))
    (g' : (Y'.equivariantFamily X').Generator n) (s : (Y.base.cell g.idx).Idx)
    (hs : (Y.base.cell g.idx).dim ⊤ = (Y.base.cell g.idx).dim s + 1) :
    (prod g g').faceAt ((((s, ⊤) : ((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).Idx), ⊤) :
        ((Y.prod Y').base.cell (g.idx, g'.idx)).Idx)
        (congrArg₂ (· + ·) (congrArg₂ (· + ·)
          (by have := g.dim_top; omega : (Y.base.cell g.idx).dim s = m) g'.dim_top)
          (PLCell.circle_dim ⊤)) =
      prod (g.face s hs) g' :=
  (faceAt_prod g g' s ⊤ (by have := g.dim_top; omega) g'.dim_top).trans (by
    rw [MFSet.Family.Generator.faceAt_top, MFSet.Family.Generator.face_eq_faceAt])

/-- The face of a product of generators at a stratum `((⊤, s'), ⊤)` of the base cell, with `s'`
of codimension one, is the product of the first generator with the face of the second at `s'`. -/
theorem faceAt_prod_right {m n : ℕ} (g : (Y.equivariantFamily X).Generator m)
    (g' : (Y'.equivariantFamily X').Generator (n + 1)) (s' : (Y'.base.cell g'.idx).Idx)
    (hs' : (Y'.base.cell g'.idx).dim ⊤ = (Y'.base.cell g'.idx).dim s' + 1) :
    (prod g g').faceAt ((((⊤, s') : ((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).Idx), ⊤) :
        ((Y.prod Y').base.cell (g.idx, g'.idx)).Idx)
        (congrArg₂ (· + ·) (congrArg₂ (· + ·) g.dim_top
          (by have := g'.dim_top; omega : (Y'.base.cell g'.idx).dim s' = n))
          (PLCell.circle_dim ⊤)) =
      prod g (g'.face s' hs') :=
  (faceAt_prod g g' ⊤ s' g.dim_top (by have := g'.dim_top; omega)).trans (by
    rw [MFSet.Family.Generator.faceAt_top, MFSet.Family.Generator.face_eq_faceAt])

end EquivariantFamily

variable (Y Y')

/-- The **face coefficient** of the MF-set of bases `Y.prodBase Y'` at a stratum `((s, ⊤), ⊤)` of
the cell `(N × N') × S¹` of `(i, i')`, with `s` of codimension one in `N`: on the orientation
`(z ⊗ z') ⊗ w`, for an orientation `w` of the model circle, it is the orientation of the face
coefficient of `Y.base` at `s` applied to `z`, of `z'` transported to the cell of
`Y'.base.faceIdx i' ⊤`, and of `w`. -/
theorem prodBase_faceCoeff_left (i : Y.base.ι) (i' : Y'.base.ι) (s : (Y.base.cell i).Idx)
    (hs : (Y.base.cell i).dim ⊤ = (Y.base.cell i).dim s + 1) (z : (Y.base.cell i).orientation ⊤)
    (z' : (Y'.base.cell i').orientation ⊤) (w : PLCell.circle.orientation ⊤) :
    (Y.prodBase Y').faceCoeff (i, i')
        ((((s, ⊤) : ((Y.base.cell i).prod (Y'.base.cell i')).Idx), ⊤) :
          (((Y.base.cell i).prod (Y'.base.cell i')).prod PLCell.circle).Idx)
        ((PLCell.prod_dim_top_eq_dim_add_one_iff _ ⊤).mpr (Or.inl
          ⟨(PLCell.prod_dim_top_eq_dim_add_one_iff s ⊤).mpr (Or.inl ⟨hs, rfl⟩), rfl⟩))
        (((Y.base.cell i).prod (Y'.base.cell i')).orientationProd PLCell.circle ⊤ ⊤
          ((Y.base.cell i).orientationProd (Y'.base.cell i') ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w)) =
      ((Y.base.cell (Y.base.faceIdx i s)).prod
          (Y'.base.cell (Y'.base.faceIdx i' ⊤))).orientationProd PLCell.circle ⊤ ⊤
        ((Y.base.cell (Y.base.faceIdx i s)).orientationProd
          (Y'.base.cell (Y'.base.faceIdx i' ⊤)) ⊤ ⊤
          (Y.base.faceCoeff i s hs z ⊗ₜ Y'.base.faceOrientationEquiv i' ⊤ z') ⊗ₜ w) := by
  refine (MFSet.faceCoeff_circleShear_orientationProd_tmul (B := Y.base.prod Y'.base) (i, i')
    ((s, ⊤) : ((Y.base.cell i).prod (Y'.base.cell i')).Idx)
    ((PLCell.prod_dim_top_eq_dim_add_one_iff s ⊤).mpr (Or.inl ⟨hs, rfl⟩)) _ w).trans ?_
  rw [MFSet.faceCoeff_prod_left _ _ _ hs]
  rfl

/-- The **face coefficient** of the MF-set of bases `Y.prodBase Y'` at a stratum `((⊤, s'), ⊤)` of
the cell `(N × N') × S¹` of `(i, i')`, with `s'` of codimension one in `N'`: on the orientation
`(z ⊗ z') ⊗ w`, for an orientation `w` of the model circle, it is `(-1) ^ dim N` times the
orientation of `z` transported to the cell of `Y.base.faceIdx i ⊤`, of the face coefficient of
`Y'.base` at `s'` applied to `z'`, and of `w`. The circle coordinate comes last and adds no
sign. -/
theorem prodBase_faceCoeff_right (i : Y.base.ι) (i' : Y'.base.ι) (s' : (Y'.base.cell i').Idx)
    (hs' : (Y'.base.cell i').dim ⊤ = (Y'.base.cell i').dim s' + 1)
    (z : (Y.base.cell i).orientation ⊤) (z' : (Y'.base.cell i').orientation ⊤)
    (w : PLCell.circle.orientation ⊤) :
    (Y.prodBase Y').faceCoeff (i, i')
        ((((⊤, s') : ((Y.base.cell i).prod (Y'.base.cell i')).Idx), ⊤) :
          (((Y.base.cell i).prod (Y'.base.cell i')).prod PLCell.circle).Idx)
        ((PLCell.prod_dim_top_eq_dim_add_one_iff _ ⊤).mpr (Or.inl
          ⟨(PLCell.prod_dim_top_eq_dim_add_one_iff ⊤ s').mpr (Or.inr ⟨rfl, hs'⟩), rfl⟩))
        (((Y.base.cell i).prod (Y'.base.cell i')).orientationProd PLCell.circle ⊤ ⊤
          ((Y.base.cell i).orientationProd (Y'.base.cell i') ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w)) =
      (-1 : ℤ) ^ (Y.base.cell i).dim ⊤ •
        ((Y.base.cell (Y.base.faceIdx i ⊤)).prod
            (Y'.base.cell (Y'.base.faceIdx i' s'))).orientationProd PLCell.circle ⊤ ⊤
          ((Y.base.cell (Y.base.faceIdx i ⊤)).orientationProd
            (Y'.base.cell (Y'.base.faceIdx i' s')) ⊤ ⊤
            (Y.base.faceOrientationEquiv i ⊤ z ⊗ₜ Y'.base.faceCoeff i' s' hs' z') ⊗ₜ w) := by
  refine (MFSet.faceCoeff_circleShear_orientationProd_tmul (B := Y.base.prod Y'.base) (i, i')
    ((⊤, s') : ((Y.base.cell i).prod (Y'.base.cell i')).Idx)
    ((PLCell.prod_dim_top_eq_dim_add_one_iff ⊤ s').mpr (Or.inr ⟨rfl, hs'⟩)) _ w).trans ?_
  rw [MFSet.faceCoeff_prod_right _ _ _ hs']
  exact (congrArg _ (TensorProduct.smul_tmul' _ _ _).symm).trans (map_zsmul _ _ _)

end CircleMFSet

end SymplecticGeometry

end
