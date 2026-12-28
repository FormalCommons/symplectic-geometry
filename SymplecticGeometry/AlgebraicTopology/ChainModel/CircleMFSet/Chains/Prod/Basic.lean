/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prod.Base
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.CircleShearBase
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Prod
import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Orientation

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
§8.7]. The MF-set of bases `Y.prodBase Y'` of `Y.prod Y'` is by definition the sheared product
`SymplecticGeometry.MFSet.circleShear` of `Y.base.prod Y'.base` with the circle, so the family of
equivariant maps of `Y.prod Y'` gives a family over `Y.base.prod Y'.base`
(`SymplecticGeometry.MFSet.Family.circleShearBase`). The product of equivariant maps is a pairing
of families (`SymplecticGeometry.MFSet.Family.Pairing`) into it,
`SymplecticGeometry.CircleMFSet.prodPairing`, and the product of generators is the shift
`SymplecticGeometry.MFSet.Family.Generator.circleShearShift` of their product under this pairing,
by definition; this is how `SymplecticGeometry.CircleMFSet.prodMFSetPairing` treats products with
an MF-set, whose MF-set of bases is `Y.base.prod M`.

The model circle has one stratum, so the strata of the base cell are the strata `((s, s'), ⊤)`.
The restriction of a product of equivariant maps to the face at such a stratum is the product of
their restrictions at `s` and at `s'`
(`SymplecticGeometry.CircleMFSet.EquivariantCellMap.res_prod`), which makes `prodPairing` a
pairing and gives the faces of a product of generators
(`SymplecticGeometry.CircleMFSet.EquivariantFamily.faceAt_prod`), as
`SymplecticGeometry.MFSet.Family.Pairing.faceAt_prod` does for any pairing: a point
`(n, n', u, w)` of the face of the total cell goes, by the face identification of `Y.prod Y'` and
then by `prodTotalIso`, to `((φ n, a n - a' n' + u + a' n' + w), (φ' n', a' n' + w))`, which is
`((φ n, a n + (u + w)), (φ' n', a' n' + w))`, the image of `((n, u + w), (n', w))` under the face
identifications of `Y` and of `Y'`; here `φ`, `φ'` are the face identifications of the bases and
`a`, `a'` the face shifts (`SymplecticGeometry.CircleMFSet.prodTotalIso_toMFSet_faceIso_apply`, and
`SymplecticGeometry.CircleMFSet.prodTotalIso_inv_toMFSet_faceIso_apply` for the inverses).

The MF-set of bases `Y.prodBase Y'` is the sheared product of `Y.base.prod Y'.base` with the
circle, so its face coefficients at `((s, ⊤), ⊤)` and at `((⊤, s'), ⊤)` on the orientation
`(z ⊗ z') ⊗ w` are given by `SymplecticGeometry.MFSet.faceCoeff_circleShear_orientationProd_tmul`
and the face coefficients of products of MF-sets (`SymplecticGeometry.MFSet.faceCoeff_prod_left`,
`SymplecticGeometry.MFSet.faceCoeff_prod_right`). The circle coordinate comes last, so it adds no
sign: the sign is `(-1) ^ dim N` at `((⊤, s'), ⊤)`, as for the product of MF-sets, and there is
none at `((s, ⊤), ⊤)`.

## Main definitions

* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.prod`: the product of two equivariant maps.
* `SymplecticGeometry.CircleMFSet.prodPairing`: the pairing of the families of equivariant maps of
  `Y` and of `Y'` into the family over `Y.base.prod Y'.base` of that of `Y.prod Y'`.
* `SymplecticGeometry.CircleMFSet.EquivariantFamily.prod`: the product of two generators of
  equivariant chains, of degree one more than the sum of their degrees.

## Main results

* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.res_prod`: the restrictions of a product of
  equivariant maps.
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
      (ContinuousMap.ofClass (ConcreteCategory.hom
        ((Y.circleCell i).prodTotalIso (Y'.circleCell i')))))
  map_add p a b := by
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass, ContinuousMap.prodMap_apply]
    -- `simp` does not rewrite with `CircleCell.prodTotalIso_apply` at these points; `rw` does.
    rw [CircleCell.prodTotalIso_apply, CircleCell.prodTotalIso_apply]
    simp only [Prod.map_apply]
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

/-- The restriction of a product of equivariant maps `σ` over `i` and `σ'` over `i'` to the face
at a stratum `((s, s'), ⊤)` of the base cell `(N × N') × S¹` of `(i, i')` is the product of the
restrictions of `σ` at `s` and of `σ'` at `s'`. These are all the strata of the base cell, since
the model circle has one stratum. -/
theorem res_prod {i : Y.base.ι} {i' : Y'.base.ι} (s : (Y.base.cell i).Idx)
    (s' : (Y'.base.cell i').Idx) (σ : Y.EquivariantCellMap X i)
    (σ' : Y'.EquivariantCellMap X' i') :
    ((Y.prod Y').equivariantFamily (X × X')).res (i, i')
        ((((s, s') : ((Y.base.cell i).prod (Y'.base.cell i')).Idx), ⊤) :
          ((Y.prod Y').base.cell (i, i')).Idx) (σ.prod σ') =
      ((Y.equivariantFamily X).res i s σ).prod ((Y'.equivariantFamily X').res i' s' σ') := by
  refine EquivariantCellMap.ext fun x => ?_
  rw [equivariantFamily_res_map_apply, prod_map_apply, prod_map_apply,
    equivariantFamily_res_map_apply, equivariantFamily_res_map_apply]
  exact congrArg (fun q => (((EquivariantCellMap.map (X := X) σ q.1).1,
      (EquivariantCellMap.map (X := X') σ' q.2).1),
      ((EquivariantCellMap.map (X := X) σ q.1).2,
        (EquivariantCellMap.map (X := X') σ' q.2).2)))
    (prodTotalIso_inv_toMFSet_faceIso_apply i i' s s' x)

end EquivariantCellMap

variable (Y Y' X X') in
/-- The **pairing of the families of equivariant maps** of `Y` to `X` and of `Y'` to `X'` into the
family over `Y.base.prod Y'.base` (`SymplecticGeometry.MFSet.Family.circleShearBase`) of the family
of equivariant maps of `Y.prod Y'` to `X × X'`, whose MF-set of bases `Y.prodBase Y'` is the
sheared product of `Y.base.prod Y'.base` with the circle: it sends `σ` and `σ'` to
`SymplecticGeometry.CircleMFSet.EquivariantCellMap.prod σ σ'`, and its compatibility with
restrictions is `SymplecticGeometry.CircleMFSet.EquivariantCellMap.res_prod`.

The body is exposed, so that the element of a product of generators under it is
`SymplecticGeometry.CircleMFSet.EquivariantCellMap.prod` by definition. -/
@[expose]
def prodPairing : (Y.equivariantFamily X).Pairing (Y'.equivariantFamily X')
    (MFSet.Family.circleShearBase (hc_top := Y.prodBaseShift_top Y')
      (hc_add := fun x => Y.prodBaseShift_add_prodBaseShift_of_eq Y' x)
      ((Y.prod Y').equivariantFamily (X × X'))) where
  pair σ σ' := EquivariantCellMap.prod σ σ'
  res_pair _ _ s s' σ σ' := EquivariantCellMap.res_prod s s' σ σ'

/-- The pairing of the families of equivariant maps of `Y` and of `Y'` sends `σ` and `σ'` to
`SymplecticGeometry.CircleMFSet.EquivariantCellMap.prod σ σ'`. -/
@[simp]
theorem prodPairing_pair {i : Y.base.ι} {i' : Y'.base.ι} (σ : (Y.equivariantFamily X).obj i)
    (σ' : (Y'.equivariantFamily X').obj i') :
    (prodPairing Y Y' X X').pair σ σ' = EquivariantCellMap.prod (X := X) (X' := X') σ σ' :=
  (rfl)

namespace EquivariantFamily

/-- The **product of generators** `g` of degree `m` of the equivariant chains of `Y` on `X` and
`g'` of degree `n` of those of `Y'` on `X'`: the generator of degree `m + n + 1` of the
equivariant chains of `Y.prod Y'` on `X × X'`, with the diagonal action of the circle, with index
`(g.idx, g'.idx)` and the product of their equivariant maps
(`SymplecticGeometry.CircleMFSet.EquivariantCellMap.prod`). The degree is one more than `m + n`
since the base cell of `(g.idx, g'.idx)` is `(N × N') × S¹`: it is the shift
(`SymplecticGeometry.MFSet.Family.Generator.circleShearShift`) of the product of `g` and `g'`
under `SymplecticGeometry.CircleMFSet.prodPairing`, of degree `m + n`.

It is exposed and `implicit_reducible`, as `SymplecticGeometry.MFSet.CellMapFamily.prod`, so that
the base cell of its index is seen as that product when implicit arguments are unified. -/
@[expose, implicit_reducible]
def prod {m n : ℕ} (g : (Y.equivariantFamily X).Generator m)
    (g' : (Y'.equivariantFamily X').Generator n) :
    ((Y.prod Y').equivariantFamily (X × X')).Generator (m + n + 1) :=
  ((prodPairing Y Y' X X').prod g g').circleShearShift

/-- The product of generators is the shift of their product under the pairing
`SymplecticGeometry.CircleMFSet.prodPairing`. -/
theorem prod_def {m n : ℕ} (g : (Y.equivariantFamily X).Generator m)
    (g' : (Y'.equivariantFamily X').Generator n) :
    prod g g' = ((prodPairing Y Y' X X').prod g g').circleShearShift :=
  (rfl)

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

-- The sum is written with its type, as in `CircleCell.prodTotalIso_apply`.
/-- The map of a product of generators sends a point `(n, n', u, w)` of the total cell to the
reordered pair of the images of `(n, u + w)` under `g` and of `(n', w)` under `g'`. -/
theorem prod_val_map_apply_mk {m n : ℕ} (g : (Y.equivariantFamily X).Generator m)
    (g' : (Y'.equivariantFamily X').Generator n) (p : Y.base.cell g.idx)
    (p' : Y'.base.cell g'.idx) (u w : AddCircle (1 : ℝ)) :
    EquivariantCellMap.map (X := X × X') (prod g g').val
        ((((((p, p') : (Y.base.cell g.idx).prod (Y'.base.cell g'.idx)), u) :
          (Y.prod Y').base.cell (g.idx, g'.idx)), w) :
          ((Y.prod Y').circleCell (g.idx, g'.idx)).total) =
      (((EquivariantCellMap.map (X := X) g.val ((p, HAdd.hAdd (α := AddCircle (1 : ℝ))
          (β := AddCircle (1 : ℝ)) u w) : (Y.circleCell g.idx).total)).1,
          (EquivariantCellMap.map (X := X') g'.val ((p', w) : (Y'.circleCell g'.idx).total)).1),
        ((EquivariantCellMap.map (X := X) g.val ((p, HAdd.hAdd (α := AddCircle (1 : ℝ))
          (β := AddCircle (1 : ℝ)) u w) : (Y.circleCell g.idx).total)).2,
          (EquivariantCellMap.map (X := X') g'.val ((p', w) : (Y'.circleCell g'.idx).total)).2)) := by
  rw [prod_val, EquivariantCellMap.prod_map_apply, CircleCell.prodTotalIso_apply]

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
      prod (g.faceAt s hs) (g'.faceAt s' hs') :=
  MFSet.Family.Generator.ext rfl
    ((cast_eq _ _).trans (EquivariantCellMap.res_prod s s' g.val g'.val))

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
