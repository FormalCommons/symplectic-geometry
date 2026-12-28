/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Augment
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Map
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Pushforward
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Map
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Pushforward
import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Orientation

/-!
# The transfer from equivariant chains to chains of the MF-set of total cells

Let `Y` be a circle MF-set and `X` a space with an action of `Circle`. An equivariant generator
`(i, σ)` of degree `n` of the equivariant chains of `Y` on `X`
(`SymplecticGeometry.CircleMFSet.chains`) is a map `σ` from the total cell
`(Y.base.cell i) × S¹` to `X × Y.space`. Forgetting the equivariance and the second component,
`(i, Prod.fst ∘ σ)` is a generator of degree `n + 1` of the chains
`SymplecticGeometry.MFSet.chains Y.toMFSet X R` of the MF-set of total cells
(`SymplecticGeometry.CircleMFSet.EquivariantFamily.transfer`). The **transfer** sends the summand
of `(i, σ)`, the orientation module of the greatest stratum of the base cell, to the summand of
`(i, Prod.fst ∘ σ)`, the orientation module of the greatest stratum of the total cell, by the
product `z ↦ z ⊗ w` with a fixed orientation `w` of the model circle, through
`SymplecticGeometry.PLCell.orientationProd` [Pardon2016, §8.7]. The base comes first in this
product orientation, so the transfer commutes with the differentials with no sign: the strata
of codimension one of the total cell are the `(s, ⊤)` with `s` of codimension one in the base,
the face of `(i, Prod.fst ∘ σ)` at `(s, ⊤)` is the transfer of the face of `(i, σ)` at `s`, and its
face coefficient is that of the base tensored with `w`
(`SymplecticGeometry.MFSet.faceCoeff_circleShear_orientationProd_tmul`).

All of this holds for every element `w` of the orientation module of the model circle, so the
transfer takes `w` as an argument; it is a generator of that module that gives the transfer of
the Gysin sequence on homology.

Over `ℤ`, it is a family of linear maps `SymplecticGeometry.CircleMFSet.intTransfer w n` from
degree `n` to degree `n + 1`; over a commutative ring `R`, it is the map of complexes
`SymplecticGeometry.CircleMFSet.transfer` to the complex `ChainComplex.truncate` of the chains of
the MF-set of total cells, whose module in degree `n` is that of degree `n + 1`, with the same
differential. It is natural in continuous equivariant maps of `X`, through
`SymplecticGeometry.MFSet.intChainsMap`, and in morphisms of circle MF-sets, through
`SymplecticGeometry.MFSet.intChainsPushforward` along the morphisms
`SymplecticGeometry.CircleMFSet.Hom.toMFSet f` of MF-sets of total cells, which are
`SymplecticGeometry.CircleMFSet.forget.map f`,
since the transport of product orientations along the isomorphisms of total cells of a morphism
transports the base factor only
(`SymplecticGeometry.CircleCell.Hom.orientationEquiv_totalIso_orientationProd_tmul`).

## Main definitions

* `SymplecticGeometry.CircleMFSet.EquivariantFamily.transfer`: the generator of the MF-set of
  total cells of an equivariant generator.
* `SymplecticGeometry.CircleMFSet.intTransfer`: the transfer over `ℤ`, of degree one.
* `SymplecticGeometry.CircleMFSet.transfer`: the transfer over `R`, as a map of complexes to the
  truncation of the chains of the MF-set of total cells.

## Main results

* `SymplecticGeometry.CircleMFSet.intDifferential_comp_intTransfer`: the transfer commutes with
  the differentials.
* `SymplecticGeometry.CircleMFSet.intTransfer_comp_intChainsMap`: naturality in continuous
  equivariant maps of the space.
* `SymplecticGeometry.CircleMFSet.intTransfer_comp_intChainsPushforward`: naturality in morphisms
  of circle MF-sets.
* `SymplecticGeometry.CircleMFSet.transfer_comp_truncate_map_chainsMap`,
  `SymplecticGeometry.CircleMFSet.transfer_comp_truncate_map_chainsPushforward`: the same two
  naturalities over `R`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory TensorProduct

namespace SymplecticGeometry

universe v w

namespace CircleMFSet

open MFSet.Family

section Int

variable {Y Z : CircleMFSet.{v}} {X : Type w} [TopologicalSpace X] [MulAction Circle X]

namespace EquivariantFamily

/-- The **transfer of an equivariant generator** `(i, σ)` of degree `n`: the generator of degree
`n + 1` of the chains of the MF-set of total cells with the same index and the map `Prod.fst ∘ σ`
from the total cell to `X`.

It is `implicit_reducible`, so that the summand of the transfer is seen as the orientation module
of the total cell of `g.idx`. -/
@[expose, implicit_reducible]
def transfer {n : ℕ} (g : (Y.equivariantFamily X).Generator n) :
    (Y.toMFSet.cellMapFamily X).Generator (n + 1) where
  idx := g.idx
  dim_top := by rw [dim_top_toMFSet_cell, g.dim_top]
  val := ContinuousMap.fst.comp (EquivariantCellMap.map (X := X) g.val)

/-- The index of the transfer of a generator is its index. -/
@[simp]
theorem transfer_idx {n : ℕ} (g : (Y.equivariantFamily X).Generator n) :
    (transfer g).idx = g.idx :=
  (rfl)

/-- The map of the transfer of a generator is the first component of its map. -/
@[simp]
theorem transfer_val_apply {n : ℕ} (g : (Y.equivariantFamily X).Generator n)
    (x : Y.toMFSet.cell (transfer g).idx) :
    DFunLike.coe (F := C(Y.toMFSet.cell (transfer g).idx, X)) (transfer g).val x =
      (EquivariantCellMap.map (X := X) g.val x).1 :=
  (rfl)

/-- The face of the transfer of a generator `g` at the stratum `(s, ⊤)` of its total cell, with
`s` of codimension one in the base cell, is the transfer of the face of `g` at `s`. -/
theorem face_transfer {n : ℕ} (g : (Y.equivariantFamily X).Generator (n + 1))
    (s : (Y.base.cell g.idx).Idx) (hs : (Y.base.cell g.idx).dim ⊤ = (Y.base.cell g.idx).dim s + 1)
    (hs' : (Y.toMFSet.cell (transfer g).idx).dim ⊤ = (Y.toMFSet.cell (transfer g).idx).dim
      ((s, ⊤) : (Y.base.cell g.idx).Idx × PLCell.circle.Idx) + 1) :
    (transfer g).face ((s, ⊤) : (Y.base.cell g.idx).Idx × PLCell.circle.Idx) hs' =
      transfer (g.face s hs) :=
  -- Both have the index `Y.base.faceIdx g.idx s`, and the map of both is the map of `g`, read
  -- through the inverse of the face identification of total cells at `(s, ⊤)`
  -- (`SymplecticGeometry.CircleMFSet.EquivariantFamily.face_val_map_apply`).
  MFSet.CellMapFamily.generator_ext rfl fun x => by
    rw [eqToHom_refl, CategoryTheory.id_apply, transfer_val_apply,
      EquivariantFamily.face_val_map_apply, MFSet.CellMapFamily.face_val_apply, transfer_val_apply]
    -- The index `(transfer g).idx` is `g.idx` by definition (`transfer_idx`); `rw` cannot
    -- replace it, since the type of `x` depends on it.
    rfl

end EquivariantFamily

/-- The product orientation of an orientation `z` of the greatest stratum of the base cell of `i`
with an orientation `w` of the model circle, an orientation of the greatest stratum of the total
cell. -/
def orientationTransfer (w : PLCell.circle.orientation ⊤) (i : Y.base.ι) :
    (Y.base.cell i).orientation ⊤ →ₗ[ℤ] (Y.toMFSet.cell i).orientation ⊤ :=
  ((Y.base.cell i).orientationProd PLCell.circle ⊤ ⊤).toLinearMap ∘ₗ
    (TensorProduct.mk ℤ _ _).flip w

/-- `SymplecticGeometry.CircleMFSet.orientationTransfer` sends `z` to the product orientation
`z ⊗ w`. -/
theorem orientationTransfer_apply (w : PLCell.circle.orientation ⊤) (i : Y.base.ι)
    (z : (Y.base.cell i).orientation ⊤) :
    orientationTransfer w i z =
      (Y.base.cell i).orientationProd PLCell.circle ⊤ ⊤ (z ⊗ₜ w) :=
  (rfl)

open scoped Classical in
variable (X) in
/-- The **transfer** over `ℤ` from the equivariant chains of degree `n` of a circle MF-set `Y` to
the chains of degree `n + 1` of its MF-set of total cells, for an orientation `w` of the model
circle: it sends the summand of a generator `g` to the summand of its transfer
`SymplecticGeometry.CircleMFSet.EquivariantFamily.transfer g` by `z ↦ z ⊗ w`. -/
def intTransfer (w : PLCell.circle.orientation ⊤) (n : ℕ) :
    (Y.equivariantFamily X).intChains n →ₗ[ℤ] (Y.toMFSet.cellMapFamily X).intChains (n + 1) :=
  DirectSum.toModule ℤ ((Y.equivariantFamily X).Generator n)
    ((Y.toMFSet.cellMapFamily X).intChains (n + 1)) fun g =>
    (Y.toMFSet.cellMapFamily X).intChainsLof (EquivariantFamily.transfer g) ∘ₗ
      orientationTransfer w g.idx

/-- The transfer sends the summand of a generator `g` to the summand of its transfer, by
`z ↦ z ⊗ w`. -/
@[simp]
theorem intTransfer_intChainsLof (w : PLCell.circle.orientation ⊤) {n : ℕ}
    (g : (Y.equivariantFamily X).Generator n) (z : (Y.base.cell g.idx).orientation ⊤) :
    intTransfer X w n ((Y.equivariantFamily X).intChainsLof g z) =
      (Y.toMFSet.cellMapFamily X).intChainsLof (EquivariantFamily.transfer g)
        (orientationTransfer w g.idx z) := by
  classical
  rw [intTransfer, intChainsLof_def, DirectSum.toModule_lof, LinearMap.comp_apply]

-- The differential sums over the strata of codimension one of a cell; this makes them a
-- `Fintype`.
attribute [local instance] PLCell.fintypeCodimOne

/-- The transfer commutes with the differentials: the differential of the chains of the MF-set of
total cells after the transfer from degree `n + 1` is the transfer from degree `n` after the
differential of the equivariant chains. There is no sign, since the base comes first in the
product orientation. -/
theorem intDifferential_comp_intTransfer (w : PLCell.circle.orientation ⊤) (n : ℕ) :
    (Y.toMFSet.cellMapFamily X).intDifferential (n + 1) ∘ₗ intTransfer X w (n + 1) =
      intTransfer X w n ∘ₗ (Y.equivariantFamily X).intDifferential n := by
  refine intChains_hom_ext (M := (Y.toMFSet.cellMapFamily X).intChains (n + 1)) fun g =>
    LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    intTransfer_intChainsLof, intDifferential_intChainsLof, intDifferential_intChainsLof,
    map_finsum _ (Set.toFinite _)]
  -- The strata of codimension one of the total cell are the `(s, ⊤)` with `s` of codimension one
  -- in the base cell, since the model circle has a single stratum (`PLCell.codimOneProdEquiv`).
  have : IsEmpty {t : PLCell.circle.Idx // PLCell.circle.dim ⊤ = PLCell.circle.dim t + 1} :=
    ⟨fun t => by simpa using t.property⟩
  refine (finsum_comp_equiv ((PLCell.codimOneProdEquiv (Y.base.cell g.idx) PLCell.circle).trans
    (Equiv.sumEmpty _ _)).symm).symm.trans (finsum_congr fun s => ?_)
  rw [intTransfer_intChainsLof, Equiv.symm_trans_apply, Equiv.sumEmpty_symm_apply,
    PLCell.codimOneProdEquiv_symm_inl]
  -- The face coefficient of the total cell at `(s, ⊤)` is that of the base tensored with `w`.
  -- The lemma is stated for `MFSet.circleShear` and `PLCell.orientationProd`; `Y.toMFSet` is
  -- such a sheared product, and `orientationTransfer w` is `orientationProd` of `· ⊗ₜ w`, both
  -- by definition (`orientationTransfer_apply`), which `rw` cannot use here since the types of
  -- the orientations depend on them.
  exact intChainsLof_congr (EquivariantFamily.face_transfer g s.val s.property _)
    (heq_of_eq (MFSet.faceCoeff_circleShear_orientationProd_tmul g.idx s.val s.property z w))

/-! ### Naturality -/

variable {X' : Type w} [TopologicalSpace X'] [MulAction Circle X']

/-- The transfer of the image of an equivariant generator under a continuous equivariant map
`f : X → X'` is the image under `f` of its transfer. -/
theorem EquivariantFamily.transfer_map (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) {n : ℕ}
    (g : (Y.equivariantFamily X).Generator n) :
    transfer (g.map (Y.equivariantFamilyMap f hf)) =
      MFSet.CellMapFamily.postcomp f (transfer g) :=
  MFSet.CellMapFamily.generator_ext rfl fun x => by
    rw [eqToHom_refl, CategoryTheory.id_apply, transfer_val_apply, MFSet.CellMapFamily.postcomp_val,
      ContinuousMap.comp_apply, transfer_val_apply, Generator.map_val, equivariantFamilyMap_app,
      EquivariantCellMap.postcomp_map_apply]

/-- The transfer is natural in continuous equivariant maps `f : X → X'`: the map of chains of the
MF-set of total cells induced by `f` after the transfer is the transfer after the map of
equivariant chains induced by `f`. -/
theorem intTransfer_comp_intChainsMap (w : PLCell.circle.orientation ⊤) (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) (n : ℕ) :
    Y.toMFSet.intChainsMap f (n + 1) ∘ₗ intTransfer X w n =
      intTransfer X' w n ∘ₗ intChainsMap (Y.equivariantFamilyMap f hf) n := by
  refine intChains_hom_ext (M := (Y.toMFSet.cellMapFamily X').intChains (n + 1)) fun g =>
    LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    intTransfer_intChainsLof, MFSet.intChainsMap_intChainsLof, intChainsMap_intChainsLof,
    intTransfer_intChainsLof]
  exact intChainsLof_congr (EquivariantFamily.transfer_map f hf g).symm HEq.rfl

/-- The transfer of the image of an equivariant generator under a morphism of circle MF-sets `f`
is the image of its transfer under the morphism of MF-sets of total cells `Hom.toMFSet f`, which
is `forget.map f`. -/
theorem EquivariantFamily.transfer_pushforward (f : Y ⟶ Z) {n : ℕ}
    (g : (Y.equivariantFamily X).Generator n) :
    transfer (pushforward f g) = MFSet.CellMapFamily.pushforward (Hom.toMFSet f) (transfer g) :=
  MFSet.CellMapFamily.generator_ext rfl fun x => by
    rw [eqToHom_refl, CategoryTheory.id_apply, transfer_val_apply, pushforward_val_map_apply,
      MFSet.CellMapFamily.pushforward_val_apply, transfer_val_apply, Hom.toMFSet_iso, Prod.map_fst,
      id_eq]
    -- The index `(transfer g).idx` is `g.idx` by definition (`transfer_idx`); `rw` cannot
    -- replace it, since the type of `x` depends on it.
    rfl

/-- The transfer is natural in morphisms of circle MF-sets `f : Y ⟶ Z`: the map of chains of the
MF-sets of total cells induced by `Hom.toMFSet f`, which is `forget.map f`, after the transfer
is the transfer after the map of equivariant chains induced by `f`. -/
theorem intTransfer_comp_intChainsPushforward (w : PLCell.circle.orientation ⊤) (f : Y ⟶ Z)
    (n : ℕ) :
    MFSet.intChainsPushforward (X := X) (Hom.toMFSet f) (n + 1) ∘ₗ intTransfer X w n =
      intTransfer X w n ∘ₗ intChainsPushforward f n := by
  refine intChains_hom_ext (M := (Z.toMFSet.cellMapFamily X).intChains (n + 1)) fun g =>
    LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    intTransfer_intChainsLof, MFSet.intChainsPushforward_intChainsLof,
    intChainsPushforward_intChainsLof, intTransfer_intChainsLof]
  -- The isomorphism of total cells of `Hom.toMFSet f` transports the base factor only. As in
  -- `intDifferential_comp_intTransfer`, `Hom.toMFSet_iso` and `orientationTransfer_apply` hold
  -- by definition and are used through the types of the orientations.
  exact intChainsLof_congr (EquivariantFamily.transfer_pushforward f g).symm
    (heq_of_eq (CircleCell.Hom.orientationEquiv_totalIso_orientationProd_tmul
      (Hom.cellHom f g.idx) (PLCell.Iso.idxIso _).map_top _ z w))

end Int

/-! ### The transfer over a commutative ring -/

section Chains

universe w'

-- The equivariant chains of `Y : CircleMFSet.{v}` on `X` have modules in a universe that
-- contains `v`, and the chains of `Y.toMFSet` on `X` in that of `X`; they are the same when
-- `X` lives in a universe that contains `v`.
variable {Y Z : CircleMFSet.{v}} {X X' : Type (max v w)} [TopologicalSpace X] [MulAction Circle X]
  [TopologicalSpace X'] [MulAction Circle X'] {R : Type w'} [CommRing R]

variable (X R) in
/-- The **transfer** over a commutative ring `R` from the equivariant chains of a circle MF-set
`Y` on `X` to the chains of its MF-set of total cells, for an orientation `w` of the model circle:
the map of complexes to the truncation `ChainComplex.truncate` of the chains of the MF-set of total
cells, whose module in degree `n` is that of degree `n + 1` and whose differentials are the same,
given in degree `n` by the base change of `SymplecticGeometry.CircleMFSet.intTransfer w n`. It
commutes with the differentials with no sign
(`SymplecticGeometry.CircleMFSet.intDifferential_comp_intTransfer`). -/
def transfer (w : PLCell.circle.orientation ⊤) :
    Y.chains X R ⟶ ChainComplex.truncate.obj (Y.toMFSet.chains X R) where
  f n := ModuleCat.ofHom ((intTransfer X w n).baseChange R)
  comm' := by
    rintro _ n rfl
    rw [ChainComplex.truncate_obj_d, chains_d, chains_d, ← ModuleCat.ofHom_comp,
      ← ModuleCat.ofHom_comp, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
      intDifferential_comp_intTransfer]

variable (X R) in
/-- The transfer over `R` is, in degree `n`, the base change of
`SymplecticGeometry.CircleMFSet.intTransfer w n`. -/
@[simp]
theorem transfer_f (w : PLCell.circle.orientation ⊤) (n : ℕ) :
    (transfer (Y := Y) X R w).f n = ModuleCat.ofHom ((intTransfer X w n).baseChange R) :=
  (rfl)

/-- The transfer over `R` is natural in continuous equivariant maps `f : X → X'`: the transfer
followed by the map of chains of the MF-set of total cells induced by `f` is the map of
equivariant chains induced by `f` followed by the transfer. -/
theorem transfer_comp_truncate_map_chainsMap (w : PLCell.circle.orientation ⊤) (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) :
    transfer X R w ≫ ChainComplex.truncate.map (Y.toMFSet.chainsMap R f) =
      MFSet.Family.chainsMap R (Y.equivariantFamilyMap f hf) ≫ transfer X' R w := by
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ChainComplex.truncate_map_f,
    transfer_f, transfer_f, MFSet.chainsMap_f, MFSet.Family.chainsMap_f, ← ModuleCat.ofHom_comp,
    ← ModuleCat.ofHom_comp, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
    intTransfer_comp_intChainsMap]

/-- The transfer over `R` is natural in morphisms of circle MF-sets `f : Y ⟶ Z`: the transfer
followed by the map of chains of the MF-sets of total cells induced by `Hom.toMFSet f`, which is
`forget.map f`, is the map of equivariant chains induced by `f` followed by the transfer. -/
theorem transfer_comp_truncate_map_chainsPushforward (w : PLCell.circle.orientation ⊤)
    (f : Y ⟶ Z) :
    transfer X R w ≫ ChainComplex.truncate.map (MFSet.chainsPushforward X R (Hom.toMFSet f)) =
      chainsPushforward X R f ≫ transfer X R w := by
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ChainComplex.truncate_map_f,
    transfer_f, transfer_f, MFSet.chainsPushforward_f, chainsPushforward_f,
    ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, ← LinearMap.baseChange_comp,
    ← LinearMap.baseChange_comp, intTransfer_comp_intChainsPushforward]

end Chains

end CircleMFSet

end SymplecticGeometry

end
