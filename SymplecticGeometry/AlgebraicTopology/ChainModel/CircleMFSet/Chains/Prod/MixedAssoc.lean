/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Prod.Assoc
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ProdMFSet.Cross
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prod.MixedAssoc
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prod.RightComm
public import SymplecticGeometry.Topology.Homeomorph.Prod
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Symmetry
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Prod
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Symmetric
import TauCeti.Algebra.Homology.Monoidal.Summand
import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# Mixed associativity of the products of equivariant chains

Let `Y` and `Y'` be circle MF-sets on spaces `X` and `X'` with actions of `Circle`, and `M` an
MF-set on a space `X''` on which `Circle` acts trivially. Fix an orientation `w` of the model
circle. An equivariant chain `a` of degree `p` of `Y` on `X`, an equivariant chain `b` of degree
`q` of `Y'` on `X'` and a chain `c` of degree `r` of `M` on `X''` can be multiplied with the
product `SymplecticGeometry.CircleMFSet.intChainsCross w` of equivariant chains and the cross
product `SymplecticGeometry.CircleMFSet.intChainsCrossMFSet` with a chain of `M`, in the
bracketings `(a × b) × c`, `a × (b × c)` and `(a × c) × b`. This file compares them
[Pardon2016, §8.7].

## `(Y × Y') × M`

The products `(a × b) × c`, an equivariant chain of `(Y.prod Y').prodMFSet M` on
`(X × X') × X''`, and `a × (b × c)`, an equivariant chain of `Y.prod (Y'.prodMFSet M)` on
`X × (X' × X'')`, both have degree `p + q + r + 1`. They agree, up to the sign `(-1) ^ r`, once
the first is pushed forward along the mixed associator
`SymplecticGeometry.CircleMFSet.prodMFSetProdAssoc` of circle MF-sets and along the associator
`Homeomorph.prodAssoc` of spaces. On generators, the image of the iterated product of generators
under the two associators has the index and the map of `g × (g' × g'')`
(`SymplecticGeometry.CircleMFSet.EquivariantFamily.map_pushforward_prodMFSetProdAssoc_prodMFSet`).
The sign comes from the orientations: the isomorphism of base cells of the mixed associator is
`SymplecticGeometry.CircleCell.prodCellAssocBaseIso`, `((n, n', u), q) ↦ ((n, (n', q)), u)`, and
the transport of orientations along it takes `((z ⊗ z') ⊗ w) ⊗ v` to `(-1) ^ r` times
`(z ⊗ (z' ⊗ v)) ⊗ w`, as the orientation `v` of the cell of `M`, of dimension `r`, passes the
circle coordinate
(`SymplecticGeometry.CircleCell.orientationEquiv_prodCellAssocBaseIso_orientationProd_tmul`).
The associator has shift `0`, so this transport is the only source of a sign.

## `(Y × M) × Y'`

The products `(a × c) × b`, an equivariant chain of `(Y.prodMFSet M).prod Y'` on
`(X × X'') × X'`, and `(a × b) × c` agree, up to the sign `(-1) ^ (r * (q + 1))`, once the first
is pushed forward along the mixed associator `SymplecticGeometry.CircleMFSet.prodMFSetRightComm`
and along the homeomorphism `Homeomorph.prodRightComm X X'' X'`,
`((x, x''), x') ↦ ((x, x'), x'')`, of spaces, and the second is precomposed with the interchange
`TensorProduct.rightComm` of the tensor factors.

On generators this holds because the image of the iterated product of generators
`EquivariantFamily.prod (EquivariantFamily.prodMFSet g g'') g'` under these maps is
`EquivariantFamily.prodMFSet (EquivariantFamily.prod g g') g''`
(`SymplecticGeometry.CircleMFSet.EquivariantFamily.map_pushforward_prodMFSetRightComm_prod`): the
mixed associator is, at the index of the generators, the interchange
`SymplecticGeometry.CircleCell.prodCellRightComm` of circle cells, which is compatible with the
isomorphisms of total cells through which both products are evaluated
(`SymplecticGeometry.CircleCell.prodCellRightComm_totalIso_comp_prodCellTotalIso`). The transport
of orientations along the isomorphism of bases `CircleCell.prodCellRightCommBaseIso` takes
`((z ⊗ v) ⊗ z') ⊗ w` to `((z ⊗ z') ⊗ w) ⊗ v` with the sign `(-1) ^ (r * (q + 1))`
(`SymplecticGeometry.CircleCell.orientationEquiv_prodCellRightCommBaseIso_orientationProd_tmul`),
since the orientation `v` of the cell of `M`, of dimension `r`, passes the orientation `z'`, of
dimension `q`, and the orientation `w` of the model circle. The interchange of tensor factors is
`TensorProduct.rightComm`, which carries no sign; read through the braiding of the tensor product
of complexes, which carries the Koszul sign `(-1) ^ (q * r)`, the sign is `(-1) ^ r`.

## Complexes

The product `SymplecticGeometry.CircleMFSet.chainsProd` of complexes of equivariant chains raises
degrees by one, so it lands in the truncation `ChainComplex.truncate` of the chains of the
product, while the cross product `SymplecticGeometry.CircleMFSet.chainsProdMFSet` with the chains
of `M` takes an untruncated complex as its first factor. Where the product of two equivariant
chains is followed by the cross product, the two are composed through the comparison
`ChainComplex.tensorTruncateDescLeft`, which carries the sign `(-1) ^ r` on the summand where
the chain of `M` has degree `r`. For `(Y × Y') × M` this sign cancels that of the statement in
each tridegree, and for `(Y × M) × Y'` it combines with the Koszul sign `(-1) ^ (r * q)` of the
signed interchange `HomologicalComplex.tensorBraiding` of the chains of `M` and `Y'` into the
sign `(-1) ^ (r * (q + 1))` of the statement in each tridegree. So both statements for complexes
hold with no sign.

## Proofs

The proofs follow those of `SymplecticGeometry.CircleMFSet.intChainsCrossMFSet_assoc` and
`SymplecticGeometry.CircleMFSet.chainsCrossMFSet_assoc` in `Chains/ProdMFSet/Assoc.lean`, and the
steps on generators follow
`SymplecticGeometry.CircleMFSet.EquivariantFamily.map_pushforward_prodAssoc_prod`
in `Chains/Prod/Assoc.lean`. Each statement over a commutative ring `R` is the base change of the
statement over `ℤ`. The statements for complexes are reduced to those in each tridegree on the
summands of the iterated tensor product, as in the proof of
`SymplecticGeometry.CircleMFSet.chainsProd_assoc` in `Chains/Prod/Assoc.lean`.

## Main results

* `SymplecticGeometry.CircleMFSet.EquivariantFamily.map_pushforward_prodMFSetProdAssoc_prodMFSet`:
  the image of the iterated product of generators `(g × g') × g''` under the associators is
  `g × (g' × g'')`.
* `SymplecticGeometry.CircleMFSet.intChainsCross_intChainsCrossMFSet_assoc`: mixed associativity
  for `(Y × Y') × M` over `ℤ`, in each tridegree, with the sign `(-1) ^ r`.
* `SymplecticGeometry.CircleMFSet.chainsCross_chainsCrossMFSet_assoc`: mixed associativity for
  `(Y × Y') × M` over a commutative ring `R`, in each tridegree, with the sign `(-1) ^ r`.
* `SymplecticGeometry.CircleMFSet.EquivariantFamily.map_pushforward_prodMFSetRightComm_prod`: the
  image of the iterated product of generators `(g × g'') × g'` under the mixed associator and the
  map of spaces is `(g × g') × g''`.
* `SymplecticGeometry.CircleMFSet.intChainsCross_intChainsCrossMFSet_rightComm`: mixed
  associativity for `(Y × M) × Y'` over `ℤ`, in each tridegree.
* `SymplecticGeometry.CircleMFSet.chainsCross_chainsCrossMFSet_rightComm`: mixed associativity
  for `(Y × M) × Y'` over a commutative ring `R`, in each tridegree.
* `SymplecticGeometry.CircleMFSet.chainsProd_chainsProdMFSet_assoc`: mixed associativity for
  `(Y × Y') × M` as an equation of morphisms of complexes over `R`, into the truncation.
* `SymplecticGeometry.CircleMFSet.chainsProdMFSet_chainsProd_rightComm`: mixed associativity for
  `(Y × M) × Y'` as an equation of morphisms of complexes over `R`, into the truncation, with
  the braiding of complexes.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory TensorProduct

namespace SymplecticGeometry

universe v v' w w' w''

namespace CircleMFSet

variable {Y : CircleMFSet.{v}} {Y' : CircleMFSet.{v'}} {M : MFSet.{0}} {X : Type w}
  [TopologicalSpace X] [MulAction Circle X] {X' : Type w'} [TopologicalSpace X']
  [MulAction Circle X'] {X'' : Type w''} [TopologicalSpace X''] [MulAction Circle X'']

namespace EquivariantFamily

/-- The image of the iterated product of generators
`EquivariantFamily.prodMFSet (EquivariantFamily.prod g g') g''` under the mixed associator
`prodMFSetProdAssoc Y Y' M` and the associator `Homeomorph.prodAssoc` of spaces is the product
`EquivariantFamily.prod g (EquivariantFamily.prodMFSet g' g'')`, for generators `g`, `g'`, `g''`
of degrees `p`, `q`, `r`; both have degree `p + q + r + 1`. -/
theorem map_pushforward_prodMFSetProdAssoc_prodMFSet (hX'' : ∀ (c : Circle) (x : X''), c • x = x)
    {p q r m k n : ℕ} (hm : p + q + 1 = m) (hn : m + r = n) (hk : q + r = k)
    (hn' : p + k + 1 = n) (g : (Y.equivariantFamily X).Generator p)
    (g' : (Y'.equivariantFamily X').Generator q) (g'' : (M.cellMapFamily X'').Generator r) :
    (pushforward (prodMFSetProdAssoc Y Y' M).hom
        ((prodMFSet hX'' ((prod g g').cast hm) g'').cast hn)).map
      ((Y.prod (Y'.prodMFSet M)).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl) =
      (prod g ((prodMFSet hX'' g' g'').cast hk)).cast hn' := by
  refine MFSet.Family.Generator.ext rfl ((EquivariantCellMap.cast_eq_iff rfl _ _).mpr fun x => ?_)
  rw [eqToHom_refl, CategoryTheory.id_apply]
  rw [MFSet.Family.Generator.map_val, equivariantFamilyMap_app,
    EquivariantCellMap.postcomp_map_apply]
  -- The point is the image of a point `y` of the source under the isomorphism of total cells of
  -- the associator, at which the pushforward is the original generator.
  obtain ⟨y, rfl⟩ : ∃ y : (((Y.prod Y').prodMFSet M).circleCell ((g.idx, g'.idx), g''.idx)).total,
      CircleCell.Hom.totalIso (Hom.cellHom (prodMFSetProdAssoc Y Y' M).hom
      ((g.idx, g'.idx), g''.idx)) y = x := ⟨_, IsIso.inv_hom_id_apply _ x⟩
  refine (congrArg (fun z => ((Homeomorph.prodAssoc X X' X'') z.1, z.2))
    (pushforward_val_map_totalIso_apply (prodMFSetProdAssoc Y Y' M).hom
      ((prodMFSet hX'' ((prod g g').cast hm) g'').cast hn) y)).trans ?_
  simp only [prodMFSetProdAssoc_hom_spaceMap, Prod.mk.eta, MFSet.Family.Generator.cast_val,
    prodMFSet_val, prod_val]
  rw [EquivariantCellMap.prodMFSet_map_apply, EquivariantCellMap.prod_map_apply]
  -- The mixed associator of circle cells is compatible with the isomorphisms of total cells
  -- through which both products of generators are evaluated.
  have key := ConcreteCategory.congr_hom
    (CircleCell.prodCellAssoc_totalIso_comp_prodTotalIso (Y.circleCell g.idx)
      (Y'.circleCell g'.idx) (M.cell g''.idx)) y
  simp only [CategoryTheory.comp_apply, PLCell.Iso.coe_prod, PLCell.coe_prodAssoc, Prod.map,
    CategoryTheory.id_apply, Equiv.prodAssoc_apply] at key
  rw [prodMFSetProdAssoc_hom_cellHom]
  refine Eq.trans ?_ (EquivariantCellMap.prod_map_apply (X := X) (X' := X' × X'') g.val
    (EquivariantCellMap.prodMFSet hX'' g'.val g''.val) _).symm
  rw [EquivariantCellMap.prodMFSet_map_apply (X := X') (X' := X'') hX'' g'.val g''.val]
  -- Both sides evaluate `g`, `g'` and `g''` at the three coordinates of `key`.
  exact (congrArg (fun t : (Y.circleCell g.idx).total × ((Y'.circleCell g'.idx).total ×
      M.cell g''.idx) =>
    (((EquivariantCellMap.map (X := X) g.val t.1).1,
        ((EquivariantCellMap.map (X := X') g'.val t.2.1).1, g''.val t.2.2)),
      ((EquivariantCellMap.map (X := X) g.val t.1).2,
        (EquivariantCellMap.map (X := X') g'.val t.2.1).2))) key).symm

/-- The image of the iterated product of generators
`EquivariantFamily.prod (EquivariantFamily.prodMFSet g g'') g'` under the mixed associator
`prodMFSetRightComm Y M Y'` and the interchange `Homeomorph.prodRightComm X X'' X'` of spaces is
the product
`EquivariantFamily.prodMFSet (EquivariantFamily.prod g g') g''`, for generators `g`, `g''`, `g'`
of degrees `p`, `r`, `q`; both have degree `p + q + r + 1`. -/
theorem map_pushforward_prodMFSetRightComm_prod (hX'' : ∀ (c : Circle) (x : X''), c • x = x)
    {p q r m k n : ℕ} (hm : p + r = m) (hn : m + q + 1 = n) (hk : p + q + 1 = k)
    (hn' : k + r = n) (g : (Y.equivariantFamily X).Generator p)
    (g'' : (M.cellMapFamily X'').Generator r) (g' : (Y'.equivariantFamily X').Generator q) :
    (pushforward (prodMFSetRightComm Y M Y').hom
        ((prod ((prodMFSet hX'' g g'').cast hm) g').cast hn)).map
      (((Y.prod Y').prodMFSet M).equivariantFamilyMap
        (Homeomorph.prodRightComm X X'' X').toContinuousMap
        Homeomorph.prodRightComm_toContinuousMap_smul) =
      (prodMFSet hX'' ((prod g g').cast hk) g'').cast hn' := by
  refine MFSet.Family.Generator.ext rfl ((EquivariantCellMap.cast_eq_iff rfl _ _).mpr fun x => ?_)
  rw [eqToHom_refl, CategoryTheory.id_apply]
  rw [MFSet.Family.Generator.map_val, equivariantFamilyMap_app,
    EquivariantCellMap.postcomp_map_apply]
  -- The point is the image of a point `y` of the source under the isomorphism of total cells of
  -- the mixed associator, at which the pushforward is the original generator.
  obtain ⟨y, rfl⟩ : ∃ y : (((Y.prodMFSet M).prod Y').circleCell ((g.idx, g''.idx), g'.idx)).total,
      CircleCell.Hom.totalIso (Hom.cellHom (prodMFSetRightComm Y M Y').hom
      ((g.idx, g''.idx), g'.idx)) y = x := ⟨_, IsIso.inv_hom_id_apply _ x⟩
  refine (congrArg (fun z => (Homeomorph.prodRightComm X X'' X' z.1, z.2))
    (pushforward_val_map_totalIso_apply (prodMFSetRightComm Y M Y').hom
      ((prod ((prodMFSet hX'' g g'').cast hm) g').cast hn) y)).trans ?_
  simp only [prodMFSetRightComm_hom_spaceMap, ContinuousMap.coe_id, Prod.map_id, id_eq,
    MFSet.Family.Generator.cast_val, prod_val, prodMFSet_val]
  rw [EquivariantCellMap.prod_map_apply, EquivariantCellMap.prodMFSet_map_apply]
  -- The mixed associator of circle cells is compatible with the isomorphisms of total cells
  -- through which both products of generators are evaluated.
  have key := ConcreteCategory.congr_hom
    (CircleCell.prodCellRightComm_totalIso_comp_prodCellTotalIso (Y.circleCell g.idx)
      (Y'.circleCell g'.idx) (M.cell g''.idx)) y
  simp only [CategoryTheory.comp_apply, PLCell.Iso.coe_prod, PLCell.prodRightComm_apply,
    Prod.map, CategoryTheory.id_apply] at key
  rw [prodMFSetRightComm_hom_cellHom, Homeomorph.prodRightComm_apply]
  refine Eq.trans ?_ (EquivariantCellMap.prodMFSet_map_apply (X := X × X') hX''
    (EquivariantCellMap.prod g.val g'.val) g''.val _).symm
  rw [EquivariantCellMap.prod_map_apply (X := X) (X' := X') g.val g'.val]
  -- Both sides evaluate `g`, `g'` and `g''` at the three coordinates of `key`.
  exact (congrArg (fun t : ((Y.circleCell g.idx).total × (Y'.circleCell g'.idx).total) ×
      M.cell g''.idx =>
    ((((EquivariantCellMap.map (X := X) g.val t.1.1).1,
        (EquivariantCellMap.map (X := X') g'.val t.1.2).1), g''.val t.2),
      ((EquivariantCellMap.map (X := X) g.val t.1.1).2,
        (EquivariantCellMap.map (X := X') g'.val t.1.2).2))) key).symm

end EquivariantFamily

/-! ### Mixed associativity over `ℤ` -/

/-- The step of `SymplecticGeometry.CircleMFSet.intChainsCross_intChainsCrossMFSet_assoc` on the
summands of three generators, once both sides are written as the summand of a product of
generators. -/
private theorem intChainsMap_intChainsPushforward_intChainsLof_prodMFSet_prod
    (w : PLCell.circle.orientation ⊤) (hX'' : ∀ (c : Circle) (x : X''), c • x = x)
    {p q r m k n : ℕ} (hm : p + q + 1 = m) (hn : m + r = n) (hk : q + r = k)
    (hn' : p + k + 1 = n) (g : (Y.equivariantFamily X).Generator p)
    (z : (Y.base.cell g.idx).orientation ⊤) (g' : (Y'.equivariantFamily X').Generator q)
    (z' : (Y'.base.cell g'.idx).orientation ⊤) (g'' : (M.cellMapFamily X'').Generator r)
    (v : (M.cell g''.idx).orientation ⊤) :
    MFSet.Family.intChainsMap ((Y.prod (Y'.prodMFSet M)).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl) n
        (intChainsPushforward (X := (X × X') × X'') (prodMFSetProdAssoc Y Y' M).hom n
          (MFSet.Family.intChainsLof
            ((EquivariantFamily.prodMFSet hX'' ((EquivariantFamily.prod g g').cast hm)
              g'').cast hn)
            (PLCell.orientationProd
              ((Y.prod Y').base.cell ((EquivariantFamily.prod g g').cast hm).idx)
              (M.cell g''.idx) ⊤ ⊤
              (((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).orientationProd PLCell.circle ⊤ ⊤
                ((Y.base.cell g.idx).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w) ⊗ₜ
                v)))) =
      (-1 : ℤ) ^ r • MFSet.Family.intChainsLof
        ((EquivariantFamily.prod g ((EquivariantFamily.prodMFSet hX'' g' g'').cast hk)).cast hn')
        (((Y.base.cell g.idx).prod ((Y'.base.cell g'.idx).prod (M.cell g''.idx))).orientationProd
          PLCell.circle ⊤ ⊤
          ((Y.base.cell g.idx).orientationProd ((Y'.base.cell g'.idx).prod (M.cell g''.idx)) ⊤ ⊤
            (z ⊗ₜ (Y'.base.cell g'.idx).orientationProd (M.cell g''.idx) ⊤ ⊤ (z' ⊗ₜ v)) ⊗ₜ w)) := by
  refine (congrArg (MFSet.Family.intChainsMap _ n) (intChainsPushforward_intChainsLof _ _ _)).trans
    ((MFSet.Family.intChainsMap_intChainsLof _ _ _).trans ?_)
  -- The sign is read off the dimension of the cell of `M`, which is the degree `r` of `g''`.
  rw [show (-1 : ℤ) ^ r = (-1) ^ (M.cell g''.idx).dim ⊤ by rw [g''.dim_top]]
  refine Eq.trans ?_ (map_zsmul (MFSet.Family.intChainsLof _) _ _)
  refine MFSet.Family.intChainsLof_congr
    (EquivariantFamily.map_pushforward_prodMFSetProdAssoc_prodMFSet hX'' hm hn hk hn' g g' g'')
    (heq_of_eq ?_)
  -- The isomorphism of base cells of the mixed associator is `prodCellAssocBaseIso`, along which
  -- the orientation `v` of the cell of `M` passes the circle coordinate.
  have he := PLCell.Iso.orientationEquiv_congr
    (prodBaseProdAssoc_hom_iso Y Y' M ((g.idx, g'.idx), g''.idx)) (s := ⊤) (t := ⊤)
    (PLCell.Iso.idxIso _).map_top (CircleCell.prodCellAssocBaseIso_idxIso_apply_mk _ _ _ ⊤ ⊤ ⊤ ⊤)
  exact (LinearEquiv.congr_fun he _).trans
    (CircleCell.orientationEquiv_prodCellAssocBaseIso_orientationProd_tmul (Y.circleCell g.idx)
      (Y'.circleCell g'.idx) (M.cell g''.idx) ⊤ ⊤ ⊤ ⊤ z z' w v)

/-- The step of `SymplecticGeometry.CircleMFSet.intChainsCross_intChainsCrossMFSet_assoc` on
generators `[g, z]`, `[g', z']` and `[g'', v]`. -/
private theorem intChainsCross_intChainsCrossMFSet_assoc_intChainsLof
    (w : PLCell.circle.orientation ⊤) (hX'' : ∀ (c : Circle) (x : X''), c • x = x)
    {p q r m k n : ℕ} (hm : p + q = m) (hn : m + 1 + r = n + 1) (hk : q + r = k)
    (hn' : p + k = n) (g : (Y.equivariantFamily X).Generator p)
    (z : (Y.base.cell g.idx).orientation ⊤) (g' : (Y'.equivariantFamily X').Generator q)
    (z' : (Y'.base.cell g'.idx).orientation ⊤) (g'' : (M.cellMapFamily X'').Generator r)
    (v : (M.cell g''.idx).orientation ⊤) :
    MFSet.Family.intChainsMap ((Y.prod (Y'.prodMFSet M)).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl) (n + 1)
        (intChainsPushforward (X := (X × X') × X'') (prodMFSetProdAssoc Y Y' M).hom (n + 1)
          (intChainsCrossMFSet (Y.prod Y') M (X × X') X'' hX'' (m + 1) r (n + 1) hn
            (intChainsCross Y Y' X X' w p q m hm
              (MFSet.Family.intChainsLof g z ⊗ₜ MFSet.Family.intChainsLof g' z') ⊗ₜ
              MFSet.Family.intChainsLof g'' v))) =
      (-1 : ℤ) ^ r • intChainsCross Y (Y'.prodMFSet M) X (X' × X'') w p k n hn'
        (MFSet.Family.intChainsLof g z ⊗ₜ intChainsCrossMFSet Y' M X' X'' hX'' q r k hk
          (MFSet.Family.intChainsLof g' z' ⊗ₜ MFSet.Family.intChainsLof g'' v)) := by
  rw [intChainsCross_tmul w hm g g' z z', intChainsCrossMFSet_tmul hX'' hk g' g'' z' v]
  -- The outer products are rewritten by instances stated here, as `rw` cannot unify the
  -- orientations of `intChainsCrossMFSet_tmul` and `intChainsCross_tmul` with product
  -- orientations.
  rw [intChainsCrossMFSet_tmul hX'' hn
      ((EquivariantFamily.prod g g').cast (congrArg (fun k : ℕ => k + 1) hm)) g''
      (((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).orientationProd PLCell.circle ⊤ ⊤
        ((Y.base.cell g.idx).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w)) v,
    intChainsCross_tmul (Y' := Y'.prodMFSet M) (X' := X' × X'') w hn' g
      ((EquivariantFamily.prodMFSet hX'' g' g'').cast hk) z
      ((Y'.base.cell g'.idx).orientationProd (M.cell g''.idx) ⊤ ⊤ (z' ⊗ₜ v))]
  exact intChainsMap_intChainsPushforward_intChainsLof_prodMFSet_prod w hX''
    (congrArg (fun k : ℕ => k + 1) hm) hn hk (congrArg (fun k : ℕ => k + 1) hn') g z g' z' g'' v

/-- **Mixed associativity of the products of equivariant chains** for `(Y × Y') × M` over `ℤ`:
for equivariant chains of degrees `p` of `Y` and `q` of `Y'` and a chain of degree `r` of `M`,
the product `intChainsCross w` of the first two followed by the cross product with the chain of
`M`, pushed forward along the mixed associator `prodMFSetProdAssoc Y Y' M` and the associator
`Homeomorph.prodAssoc` of spaces, is `(-1) ^ r` times the product of the chain of `Y` with the
cross product of the other two, after the associator of tensor products. The sign is that of the
transport of orientations along the isomorphism of base cells of the associator, where the
orientation of the cell of `M`, of dimension `r`, passes the circle coordinate. -/
theorem intChainsCross_intChainsCrossMFSet_assoc (w : PLCell.circle.orientation ⊤)
    (hX'' : ∀ (c : Circle) (x : X''), c • x = x) {p q r m k n : ℕ} (hm : p + q = m)
    (hn : m + 1 + r = n + 1) (hk : q + r = k) (hn' : p + k = n) :
    MFSet.Family.intChainsMap ((Y.prod (Y'.prodMFSet M)).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl) (n + 1) ∘ₗ
        intChainsPushforward (X := (X × X') × X'') (prodMFSetProdAssoc Y Y' M).hom (n + 1) ∘ₗ
          intChainsCrossMFSet (Y.prod Y') M (X × X') X'' hX'' (m + 1) r (n + 1) hn ∘ₗ
            (intChainsCross Y Y' X X' w p q m hm).rTensor ((M.cellMapFamily X'').intChains r) =
      (-1 : ℤ) ^ r • (intChainsCross Y (Y'.prodMFSet M) X (X' × X'') w p k n hn' ∘ₗ
        (intChainsCrossMFSet Y' M X' X'' hX'' q r k hk).lTensor
            ((Y.equivariantFamily X).intChains p) ∘ₗ
          (TensorProduct.assoc ℤ _ _ _).toLinearMap) := by
  classical
  -- Linear maps out of the iterated tensor product are determined on the summands of generators.
  refine TensorProduct.ext (MFSet.Family.intChains_tensor_hom_ext fun g z g' z' => ?_)
  refine DirectSum.linearMap_ext ℤ fun g'' => LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, ← MFSet.Family.intChainsLof_def]
  -- The two sides agree up to the defining equations of `TensorProduct.mk`, `rTensor`, `lTensor`
  -- and `TensorProduct.assoc` on pure tensors, which hold by `rfl`; rewriting with them here
  -- times out, as `rw` checks the instances of the large chain modules.
  exact intChainsCross_intChainsCrossMFSet_assoc_intChainsLof w hX'' hm hn hk hn' g z g' z' g'' v

/-- The step of `SymplecticGeometry.CircleMFSet.intChainsCross_intChainsCrossMFSet_rightComm` on
the summands of three generators, once both sides are written as the summand of a product of
generators. -/
private theorem intChainsMap_intChainsPushforward_intChainsLof_prod_prodMFSet
    (w : PLCell.circle.orientation ⊤) (hX'' : ∀ (c : Circle) (x : X''), c • x = x)
    {p q r m k n : ℕ} (hm : p + r = m) (hn : m + q + 1 = n) (hk : p + q + 1 = k)
    (hn' : k + r = n) (g : (Y.equivariantFamily X).Generator p)
    (z : (Y.base.cell g.idx).orientation ⊤) (g'' : (M.cellMapFamily X'').Generator r)
    (v : (M.cell g''.idx).orientation ⊤) (g' : (Y'.equivariantFamily X').Generator q)
    (z' : (Y'.base.cell g'.idx).orientation ⊤) :
    MFSet.Family.intChainsMap (((Y.prod Y').prodMFSet M).equivariantFamilyMap
        (Homeomorph.prodRightComm X X'' X').toContinuousMap
        Homeomorph.prodRightComm_toContinuousMap_smul) n
        (intChainsPushforward (X := (X × X'') × X') (prodMFSetRightComm Y M Y').hom n
          (MFSet.Family.intChainsLof
            ((EquivariantFamily.prod ((EquivariantFamily.prodMFSet hX'' g g'').cast hm) g').cast hn)
            ((((Y.prodMFSet M).base.cell
                  ((EquivariantFamily.prodMFSet hX'' g g'').cast hm).idx).prod
                (Y'.base.cell g'.idx)).orientationProd PLCell.circle ⊤ ⊤
              (((Y.prodMFSet M).base.cell
                  ((EquivariantFamily.prodMFSet hX'' g g'').cast hm).idx).orientationProd
                (Y'.base.cell g'.idx) ⊤ ⊤
                ((Y.base.cell g.idx).orientationProd (M.cell g''.idx) ⊤ ⊤ (z ⊗ₜ v) ⊗ₜ z') ⊗ₜ w)))) =
      (-1 : ℤ) ^ (r * (q + 1)) •
        MFSet.Family.intChainsLof
          ((EquivariantFamily.prodMFSet hX'' ((EquivariantFamily.prod g g').cast hk) g'').cast hn')
          (((Y.prod Y').base.cell ((EquivariantFamily.prod g g').cast hk).idx).orientationProd
            (M.cell g''.idx) ⊤ ⊤
            (((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).orientationProd PLCell.circle ⊤ ⊤
              ((Y.base.cell g.idx).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w) ⊗ₜ
                v)) := by
  refine (congrArg (MFSet.Family.intChainsMap _ n) (intChainsPushforward_intChainsLof _ _ _)).trans
    ((MFSet.Family.intChainsMap_intChainsLof _ _ _).trans ?_)
  refine Eq.trans ?_ (map_zsmul (MFSet.Family.intChainsLof _) _ _)
  refine MFSet.Family.intChainsLof_congr
    (EquivariantFamily.map_pushforward_prodMFSetRightComm_prod hX'' hm hn hk hn' g g'' g')
    (heq_of_eq ?_)
  -- The isomorphism of base cells of the mixed associator is `prodCellRightCommBaseIso`, so the
  -- transport of orientations takes `((z ⊗ v) ⊗ z') ⊗ w` to `((z ⊗ z') ⊗ w) ⊗ v`, with the sign
  -- `(-1) ^ (r * (q + 1))`.
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr
    (prodBaseRightComm_hom_iso Y M Y' ((g.idx, g''.idx), g'.idx)) _
      (CircleCell.prodCellRightCommBaseIso_idxIso_apply_mk _ _ _ ⊤ ⊤ ⊤ ⊤)) _).trans ?_
  refine (CircleCell.orientationEquiv_prodCellRightCommBaseIso_orientationProd_tmul
    (Y.circleCell g.idx) (Y'.circleCell g'.idx) (M.cell g''.idx) ⊤ ⊤ ⊤ ⊤ z v z' w).trans ?_
  -- The dimensions of the top strata are the degrees `r` and `q` of the generators.
  exact congrArg (fun c : ℤ => c • _) (by rw [g''.dim_top, CircleMFSet.circleCell_base, g'.dim_top])

/-- The left side of `SymplecticGeometry.CircleMFSet.intChainsCross_intChainsCrossMFSet_rightComm`
on `([g, z] ⊗ [g'', v]) ⊗ [g', z']`. -/
private theorem intChainsCross_intChainsCrossMFSet_rightComm_lhs_tmul
    (w : PLCell.circle.orientation ⊤) (hX'' : ∀ (c : Circle) (x : X''), c • x = x)
    {p q r m k n : ℕ} (hm : p + r = m) (hn : m + q = n) (hk : p + q = k)
    (hn' : k + 1 + r = n + 1) (g : (Y.equivariantFamily X).Generator p)
    (z : (Y.base.cell g.idx).orientation ⊤) (g'' : (M.cellMapFamily X'').Generator r)
    (v : (M.cell g''.idx).orientation ⊤) (g' : (Y'.equivariantFamily X').Generator q)
    (z' : (Y'.base.cell g'.idx).orientation ⊤) :
    (MFSet.Family.intChainsMap (((Y.prod Y').prodMFSet M).equivariantFamilyMap
        (Homeomorph.prodRightComm X X'' X').toContinuousMap
        Homeomorph.prodRightComm_toContinuousMap_smul) (n + 1) ∘ₗ
        intChainsPushforward (X := (X × X'') × X') (prodMFSetRightComm Y M Y').hom (n + 1) ∘ₗ
          intChainsCross (Y.prodMFSet M) Y' (X × X'') X' w m q n hn ∘ₗ
            (intChainsCrossMFSet Y M X X'' hX'' p r m hm).rTensor
              ((Y'.equivariantFamily X').intChains q))
        ((MFSet.Family.intChainsLof g z ⊗ₜ MFSet.Family.intChainsLof g'' v) ⊗ₜ
          MFSet.Family.intChainsLof g' z') =
      (-1 : ℤ) ^ (r * (q + 1)) •
        MFSet.Family.intChainsLof
          ((EquivariantFamily.prodMFSet hX'' ((EquivariantFamily.prod g g').cast
            (congrArg (fun k : ℕ => k + 1) hk)) g'').cast hn')
          (((Y.prod Y').base.cell ((EquivariantFamily.prod g g').cast
              (congrArg (fun k : ℕ => k + 1) hk)).idx).orientationProd (M.cell g''.idx) ⊤ ⊤
            (((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).orientationProd PLCell.circle ⊤ ⊤
              ((Y.base.cell g.idx).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w) ⊗ₜ
                v)) := by
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul]
  rw [intChainsCrossMFSet_tmul hX'' hm g g'' z v]
  -- The outer product is rewritten by an instance stated here, as `rw` cannot unify the
  -- orientation of `intChainsCross_tmul` with a product orientation.
  rw [intChainsCross_tmul w hn ((EquivariantFamily.prodMFSet hX'' g g'').cast hm) g'
      ((Y.base.cell g.idx).orientationProd (M.cell g''.idx) ⊤ ⊤ (z ⊗ₜ v)) z']
  exact intChainsMap_intChainsPushforward_intChainsLof_prod_prodMFSet w hX'' hm
    (congrArg (fun k : ℕ => k + 1) hn) (congrArg (fun k : ℕ => k + 1) hk) hn' g z g'' v g' z'

/-- The right side of `SymplecticGeometry.CircleMFSet.intChainsCross_intChainsCrossMFSet_rightComm`,
without its sign, on `([g, z] ⊗ [g'', v]) ⊗ [g', z']`. -/
private theorem intChainsCross_intChainsCrossMFSet_rightComm_rhs_tmul
    (w : PLCell.circle.orientation ⊤) (hX'' : ∀ (c : Circle) (x : X''), c • x = x)
    {p q r k n : ℕ} (hk : p + q = k) (hn' : k + 1 + r = n + 1)
    (g : (Y.equivariantFamily X).Generator p) (z : (Y.base.cell g.idx).orientation ⊤)
    (g'' : (M.cellMapFamily X'').Generator r) (v : (M.cell g''.idx).orientation ⊤)
    (g' : (Y'.equivariantFamily X').Generator q) (z' : (Y'.base.cell g'.idx).orientation ⊤) :
    (intChainsCrossMFSet (Y.prod Y') M (X × X') X'' hX'' (k + 1) r (n + 1) hn' ∘ₗ
        (intChainsCross Y Y' X X' w p q k hk).rTensor ((M.cellMapFamily X'').intChains r) ∘ₗ
          (TensorProduct.rightComm ℤ _ _ _).toLinearMap)
        ((MFSet.Family.intChainsLof g z ⊗ₜ MFSet.Family.intChainsLof g'' v) ⊗ₜ
          MFSet.Family.intChainsLof g' z') =
      MFSet.Family.intChainsLof
        ((EquivariantFamily.prodMFSet hX'' ((EquivariantFamily.prod g g').cast
          (congrArg (fun k : ℕ => k + 1) hk)) g'').cast hn')
        (((Y.prod Y').base.cell ((EquivariantFamily.prod g g').cast
            (congrArg (fun k : ℕ => k + 1) hk)).idx).orientationProd (M.cell g''.idx) ⊤ ⊤
          (((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).orientationProd PLCell.circle ⊤ ⊤
            ((Y.base.cell g.idx).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w) ⊗ₜ
              v)) := by
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.rightComm_tmul,
    LinearMap.rTensor_tmul]
  rw [intChainsCross_tmul w hk g g' z z']
  -- The outer cross product is rewritten by an instance stated here, as `rw` cannot unify the
  -- orientation of `intChainsCrossMFSet_tmul` with a product orientation.
  exact intChainsCrossMFSet_tmul hX'' hn' ((EquivariantFamily.prod g g').cast
      (congrArg (fun k : ℕ => k + 1) hk)) g''
    (((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).orientationProd PLCell.circle ⊤ ⊤
      ((Y.base.cell g.idx).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w)) v

/-- **Mixed associativity of the products of equivariant chains** over `ℤ`, for equivariant chains
of `Y` of degree `p`, chains of `M` of degree `r` and equivariant chains of `Y'` of degree `q`: the
cross product with the chain of `M` followed by the product with the chain of `Y'`, pushed forward
along the mixed associator `prodMFSetRightComm Y M Y'` and the interchange
`Homeomorph.prodRightComm X X'' X'` of spaces, is `(-1) ^ (r * (q + 1))` times the product of the
two equivariant chains followed by the cross product with the chain of `M`, after the interchange
`TensorProduct.rightComm` of the tensor factors. The sign is the transport of orientations along
the isomorphism of bases of the mixed associator, where the orientation of the cell of `M` passes
that of `Y'` and that of the circle; the interchange of tensor factors carries no sign. -/
theorem intChainsCross_intChainsCrossMFSet_rightComm (w : PLCell.circle.orientation ⊤)
    (hX'' : ∀ (c : Circle) (x : X''), c • x = x) {p q r m k n : ℕ} (hm : p + r = m)
    (hn : m + q = n) (hk : p + q = k) (hn' : k + 1 + r = n + 1) :
    MFSet.Family.intChainsMap (((Y.prod Y').prodMFSet M).equivariantFamilyMap
        (Homeomorph.prodRightComm X X'' X').toContinuousMap
        Homeomorph.prodRightComm_toContinuousMap_smul) (n + 1) ∘ₗ
        intChainsPushforward (X := (X × X'') × X') (prodMFSetRightComm Y M Y').hom (n + 1) ∘ₗ
          intChainsCross (Y.prodMFSet M) Y' (X × X'') X' w m q n hn ∘ₗ
            (intChainsCrossMFSet Y M X X'' hX'' p r m hm).rTensor
              ((Y'.equivariantFamily X').intChains q) =
      (-1 : ℤ) ^ (r * (q + 1)) •
        (intChainsCrossMFSet (Y.prod Y') M (X × X') X'' hX'' (k + 1) r (n + 1) hn' ∘ₗ
          (intChainsCross Y Y' X X' w p q k hk).rTensor ((M.cellMapFamily X'').intChains r) ∘ₗ
            (TensorProduct.rightComm ℤ _ _ _).toLinearMap) := by
  classical
  -- Linear maps out of the iterated tensor product are determined on the summands of generators.
  refine TensorProduct.ext (MFSet.Family.intChains_tensor_hom_ext fun g z g'' v => ?_)
  refine DirectSum.linearMap_ext ℤ fun g' => LinearMap.ext fun z' => ?_
  rw [← MFSet.Family.intChainsLof_def]
  exact (intChainsCross_intChainsCrossMFSet_rightComm_lhs_tmul w hX'' hm hn hk hn' g z g'' v g'
    z').trans (congrArg ((-1 : ℤ) ^ (r * (q + 1)) • ·)
      (intChainsCross_intChainsCrossMFSet_rightComm_rhs_tmul w hX'' hk hn' g z g'' v g' z').symm)

/-! ### Mixed associativity over a commutative ring -/

section Ring

universe t

variable {R : Type t} [CommRing R]

/-- The left side of `SymplecticGeometry.CircleMFSet.chainsCross_chainsCrossMFSet_assoc` on
`((1 ⊗ a) ⊗ (1 ⊗ b)) ⊗ (1 ⊗ c)`: `1` tensored with the left side of
`SymplecticGeometry.CircleMFSet.intChainsCross_intChainsCrossMFSet_assoc` on `(a ⊗ b) ⊗ c`. -/
private theorem chainsMap_chainsPushforward_chainsCrossMFSet_chainsCross_tmul
    (w : PLCell.circle.orientation ⊤) (hX'' : ∀ (c : Circle) (x : X''), c • x = x)
    {p q r m n : ℕ} (hm : p + q = m) (hn : m + 1 + r = n + 1)
    (a : (Y.equivariantFamily X).intChains p) (b : (Y'.equivariantFamily X').intChains q)
    (c : (M.cellMapFamily X'').intChains r) :
    ((MFSet.Family.chainsMap R ((Y.prod (Y'.prodMFSet M)).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl)).f (n + 1)).hom
        (((chainsPushforward ((X × X') × X'') R (prodMFSetProdAssoc Y Y' M).hom).f (n + 1)).hom
          (chainsCrossMFSet (Y.prod Y') M (X × X') X'' R hX'' (m + 1) r (n + 1) hn
            (chainsCross Y Y' X X' R w p q m hm ((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b)) ⊗ₜ (1 ⊗ₜ c)))) =
      1 ⊗ₜ MFSet.Family.intChainsMap ((Y.prod (Y'.prodMFSet M)).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl) (n + 1)
          (intChainsPushforward (X := (X × X') × X'') (prodMFSetProdAssoc Y Y' M).hom (n + 1)
            (intChainsCrossMFSet (Y.prod Y') M (X × X') X'' hX'' (m + 1) r (n + 1) hn
              (intChainsCross Y Y' X X' w p q m hm (a ⊗ₜ b) ⊗ₜ c))) := by
  rw [chainsCross_tmul_tmul, chainsCrossMFSet_tmul_tmul,
    chainsPushforward_f_apply, LinearMap.baseChange_tmul,
    MFSet.Family.chainsMap_f_apply (R := R) ((Y.prod (Y'.prodMFSet M)).equivariantFamilyMap
      (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl),
    LinearMap.baseChange_tmul]
  -- The two sides are compared through their coefficients `(1 * 1) * 1` and `1`, since closing the
  -- goal by `rfl` after rewriting them unfolds the types of the chains.
  exact congrArg (fun s : R => s ⊗ₜ[ℤ] _) (by rw [mul_one, mul_one])

/-- The right side of `SymplecticGeometry.CircleMFSet.chainsCross_chainsCrossMFSet_assoc`, with an
integer coefficient `s` in place of the sign, on `(1 ⊗ a) ⊗ ((1 ⊗ b) ⊗ (1 ⊗ c))`: `1` tensored with
`s` times the right side of
`SymplecticGeometry.CircleMFSet.intChainsCross_intChainsCrossMFSet_assoc` on `a ⊗ (b ⊗ c)`. -/
private theorem smul_chainsCross_tmul_chainsCrossMFSet_tmul (w : PLCell.circle.orientation ⊤)
    (hX'' : ∀ (c : Circle) (x : X''), c • x = x) {p q r k n : ℕ} (hk : q + r = k)
    (hn' : p + k = n) (a : (Y.equivariantFamily X).intChains p)
    (b : (Y'.equivariantFamily X').intChains q) (c : (M.cellMapFamily X'').intChains r) (s : ℤ) :
    (s : R) • chainsCross Y (Y'.prodMFSet M) X (X' × X'') R w p k n hn'
        ((1 ⊗ₜ a) ⊗ₜ chainsCrossMFSet Y' M X' X'' R hX'' q r k hk ((1 ⊗ₜ b) ⊗ₜ (1 ⊗ₜ c))) =
      1 ⊗ₜ (s • intChainsCross Y (Y'.prodMFSet M) X (X' × X'') w p k n hn'
        (a ⊗ₜ intChainsCrossMFSet Y' M X' X'' hX'' q r k hk (b ⊗ₜ c))) := by
  rw [chainsCrossMFSet_tmul_tmul, chainsCross_tmul_tmul, mul_one, mul_one, TensorProduct.tmul_smul,
    Int.cast_smul_eq_zsmul]

/-- `SymplecticGeometry.CircleMFSet.intChainsCross_intChainsCrossMFSet_assoc` on an iterated
tensor product of chains. -/
private theorem intChainsCross_intChainsCrossMFSet_assoc_tmul_tmul
    (w : PLCell.circle.orientation ⊤) (hX'' : ∀ (c : Circle) (x : X''), c • x = x)
    {p q r m k n : ℕ} (hm : p + q = m) (hn : m + 1 + r = n + 1) (hk : q + r = k)
    (hn' : p + k = n) (a : (Y.equivariantFamily X).intChains p)
    (b : (Y'.equivariantFamily X').intChains q) (c : (M.cellMapFamily X'').intChains r) :
    MFSet.Family.intChainsMap ((Y.prod (Y'.prodMFSet M)).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl) (n + 1)
        (intChainsPushforward (X := (X × X') × X'') (prodMFSetProdAssoc Y Y' M).hom (n + 1)
          (intChainsCrossMFSet (Y.prod Y') M (X × X') X'' hX'' (m + 1) r (n + 1) hn
            (intChainsCross Y Y' X X' w p q m hm (a ⊗ₜ b) ⊗ₜ c))) =
      (-1 : ℤ) ^ r • intChainsCross Y (Y'.prodMFSet M) X (X' × X'') w p k n hn'
        (a ⊗ₜ intChainsCrossMFSet Y' M X' X'' hX'' q r k hk (b ⊗ₜ c)) := by
  have key := LinearMap.congr_fun (intChainsCross_intChainsCrossMFSet_assoc w hX'' hm hn hk hn')
    ((a ⊗ₜ b) ⊗ₜ c)
  simpa only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.smul_apply] using key

/-- The left side of `SymplecticGeometry.CircleMFSet.chainsCross_chainsCrossMFSet_assoc` on
`((1 ⊗ a) ⊗ (1 ⊗ b)) ⊗ (1 ⊗ c)`: `1` tensored with `(-1) ^ r` times the right side of
`SymplecticGeometry.CircleMFSet.intChainsCross_intChainsCrossMFSet_assoc` on `a ⊗ (b ⊗ c)`. -/
private theorem chainsCross_chainsCrossMFSet_assoc_tmul_tmul (w : PLCell.circle.orientation ⊤)
    (hX'' : ∀ (c : Circle) (x : X''), c • x = x) {p q r m k n : ℕ} (hm : p + q = m)
    (hn : m + 1 + r = n + 1) (hk : q + r = k) (hn' : p + k = n)
    (a : (Y.equivariantFamily X).intChains p) (b : (Y'.equivariantFamily X').intChains q)
    (c : (M.cellMapFamily X'').intChains r) :
    ((MFSet.Family.chainsMap R ((Y.prod (Y'.prodMFSet M)).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl)).f (n + 1)).hom
        (((chainsPushforward ((X × X') × X'') R (prodMFSetProdAssoc Y Y' M).hom).f (n + 1)).hom
          (chainsCrossMFSet (Y.prod Y') M (X × X') X'' R hX'' (m + 1) r (n + 1) hn
            (chainsCross Y Y' X X' R w p q m hm ((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b)) ⊗ₜ (1 ⊗ₜ c)))) =
      1 ⊗ₜ ((-1 : ℤ) ^ r • intChainsCross Y (Y'.prodMFSet M) X (X' × X'') w p k n hn'
        (a ⊗ₜ intChainsCrossMFSet Y' M X' X'' hX'' q r k hk (b ⊗ₜ c))) :=
  (chainsMap_chainsPushforward_chainsCrossMFSet_chainsCross_tmul w hX'' hm hn a b c).trans
    (congrArg (fun x => (1 : R) ⊗ₜ[ℤ] x)
      (intChainsCross_intChainsCrossMFSet_assoc_tmul_tmul w hX'' hm hn hk hn' a b c))

/-- **Mixed associativity of the products of equivariant chains** for `(Y × Y') × M` over a
commutative ring `R`, in each tridegree: the base change of
`SymplecticGeometry.CircleMFSet.intChainsCross_intChainsCrossMFSet_assoc`, with the same sign
`(-1) ^ r`, where `r` is the degree of the chain of `M`. -/
theorem chainsCross_chainsCrossMFSet_assoc (w : PLCell.circle.orientation ⊤)
    (hX'' : ∀ (c : Circle) (x : X''), c • x = x) {p q r m k n : ℕ} (hm : p + q = m)
    (hn : m + 1 + r = n + 1) (hk : q + r = k) (hn' : p + k = n) :
    ((MFSet.Family.chainsMap R ((Y.prod (Y'.prodMFSet M)).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl)).f (n + 1)).hom ∘ₗ
        ((chainsPushforward ((X × X') × X'') R (prodMFSetProdAssoc Y Y' M).hom).f (n + 1)).hom ∘ₗ
          chainsCrossMFSet (Y.prod Y') M (X × X') X'' R hX'' (m + 1) r (n + 1) hn ∘ₗ
            (chainsCross Y Y' X X' R w p q m hm).rTensor ((M.chains X'' R).X r) =
      (-1 : R) ^ r • (chainsCross Y (Y'.prodMFSet M) X (X' × X'') R w p k n hn' ∘ₗ
        (chainsCrossMFSet Y' M X' X'' R hX'' q r k hk).lTensor ((Y.chains X R).X p) ∘ₗ
          (TensorProduct.assoc R _ _ _).toLinearMap) := by
  refine MFSet.Family.chains_tensor_tensor_hom_ext fun a b c => ?_
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.smul_apply]
  -- The sign is rewritten as the cast of an integer, the coefficient that
  -- `smul_chainsCross_tmul_chainsCrossMFSet_tmul` takes; both sides are then rewritten by lemmas
  -- stated apart, as the steps exceed the heartbeat limit of a single declaration.
  rewrite [show (-1 : R) ^ r = (((-1 : ℤ) ^ r : ℤ) : R) by simp]
  refine (chainsCross_chainsCrossMFSet_assoc_tmul_tmul w hX'' hm hn hk hn' a b c).trans ?_
  exact (smul_chainsCross_tmul_chainsCrossMFSet_tmul w hX'' hk hn' a b c _).symm

/-- The two products over `R` on `((1 ⊗ a) ⊗ (1 ⊗ c)) ⊗ (1 ⊗ b)`, taken as on the left side of
`SymplecticGeometry.CircleMFSet.chainsCross_chainsCrossMFSet_rightComm`. -/
private theorem chainsCross_chainsCrossMFSet_tmul (w : PLCell.circle.orientation ⊤)
    (hX'' : ∀ (c : Circle) (x : X''), c • x = x) {p q r m n : ℕ} (hm : p + r = m)
    (hn : m + q = n) (a : (Y.equivariantFamily X).intChains p)
    (c : (M.cellMapFamily X'').intChains r) (b : (Y'.equivariantFamily X').intChains q) :
    chainsCross (Y.prodMFSet M) Y' (X × X'') X' R w m q n hn
        (chainsCrossMFSet Y M X X'' R hX'' p r m hm ((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ c)) ⊗ₜ (1 ⊗ₜ b)) =
      1 ⊗ₜ intChainsCross (Y.prodMFSet M) Y' (X × X'') X' w m q n hn
        (intChainsCrossMFSet Y M X X'' hX'' p r m hm (a ⊗ₜ c) ⊗ₜ b) := by
  rw [chainsCrossMFSet_tmul_tmul, chainsCross_tmul_tmul]
  -- The coefficients `(1 * 1) * 1` and `1` are compared in `R`.
  exact congrArg (fun s : R => s ⊗ₜ[ℤ] _) (by rw [mul_one, mul_one])

/-- The pushforward over `R` along the mixed associator `prodMFSetRightComm Y M Y'` is the base
change of the pushforward over `ℤ`, on an elementary tensor: `chainsPushforward_f_apply` at these
chains, stated apart so that its unification with them is paid in a small declaration. -/
private theorem chainsPushforward_prodMFSetRightComm_tmul {n : ℕ} (s : R)
    (y : ((Y.prodMFSet M).prod Y').equivariantFamily ((X × X'') × X') |>.intChains n) :
    ((chainsPushforward ((X × X'') × X') R (prodMFSetRightComm Y M Y').hom).f n).hom (s ⊗ₜ y) =
      s ⊗ₜ intChainsPushforward (X := (X × X'') × X') (prodMFSetRightComm Y M Y').hom n y := by
  rw [chainsPushforward_f_apply, LinearMap.baseChange_tmul]

/-- The map of chains over `R` induced by `Homeomorph.prodRightComm X X'' X'` is the base change
of the map over `ℤ`, on an elementary tensor: `MFSet.Family.chainsMap_f_apply` at these chains,
stated apart as `chainsPushforward_prodMFSetRightComm_tmul` is. -/
private theorem chainsMap_prodRightComm_tmul {n : ℕ} (s : R)
    (y : ((Y.prod Y').prodMFSet M).equivariantFamily ((X × X'') × X') |>.intChains n) :
    ((MFSet.Family.chainsMap R (((Y.prod Y').prodMFSet M).equivariantFamilyMap
        (Homeomorph.prodRightComm X X'' X').toContinuousMap
        Homeomorph.prodRightComm_toContinuousMap_smul)).f n).hom (s ⊗ₜ y) =
      s ⊗ₜ MFSet.Family.intChainsMap (((Y.prod Y').prodMFSet M).equivariantFamilyMap
        (Homeomorph.prodRightComm X X'' X').toContinuousMap
        Homeomorph.prodRightComm_toContinuousMap_smul) n y := by
  rw [MFSet.Family.chainsMap_f_apply, LinearMap.baseChange_tmul]

/-- The right side of `SymplecticGeometry.CircleMFSet.chainsCross_chainsCrossMFSet_rightComm`,
without its sign, on `((1 ⊗ a) ⊗ (1 ⊗ b)) ⊗ (1 ⊗ c)`: `1` tensored with the right side of
`SymplecticGeometry.CircleMFSet.intChainsCross_intChainsCrossMFSet_rightComm`, without its sign, on
`(a ⊗ b) ⊗ c`. -/
private theorem chainsCrossMFSet_chainsCross_tmul (w : PLCell.circle.orientation ⊤)
    (hX'' : ∀ (c : Circle) (x : X''), c • x = x) {p q r k n : ℕ} (hk : p + q = k)
    (hn' : k + 1 + r = n + 1) (a : (Y.equivariantFamily X).intChains p)
    (b : (Y'.equivariantFamily X').intChains q) (c : (M.cellMapFamily X'').intChains r) :
    chainsCrossMFSet (Y.prod Y') M (X × X') X'' R hX'' (k + 1) r (n + 1) hn'
        (chainsCross Y Y' X X' R w p q k hk ((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b)) ⊗ₜ (1 ⊗ₜ c)) =
      1 ⊗ₜ intChainsCrossMFSet (Y.prod Y') M (X × X') X'' hX'' (k + 1) r (n + 1) hn'
        (intChainsCross Y Y' X X' w p q k hk (a ⊗ₜ b) ⊗ₜ c) := by
  rw [chainsCross_tmul_tmul, chainsCrossMFSet_tmul_tmul]
  exact congrArg (fun s : R => s ⊗ₜ[ℤ] _) (by rw [mul_one, mul_one])

/-- `SymplecticGeometry.CircleMFSet.intChainsCross_intChainsCrossMFSet_rightComm` on an iterated
tensor product of chains. -/
private theorem intChainsCross_intChainsCrossMFSet_rightComm_tmul_tmul
    (w : PLCell.circle.orientation ⊤) (hX'' : ∀ (c : Circle) (x : X''), c • x = x)
    {p q r m k n : ℕ} (hm : p + r = m) (hn : m + q = n) (hk : p + q = k)
    (hn' : k + 1 + r = n + 1) (a : (Y.equivariantFamily X).intChains p)
    (c : (M.cellMapFamily X'').intChains r) (b : (Y'.equivariantFamily X').intChains q) :
    MFSet.Family.intChainsMap (((Y.prod Y').prodMFSet M).equivariantFamilyMap
        (Homeomorph.prodRightComm X X'' X').toContinuousMap
        Homeomorph.prodRightComm_toContinuousMap_smul) (n + 1)
        (intChainsPushforward (X := (X × X'') × X') (prodMFSetRightComm Y M Y').hom (n + 1)
          (intChainsCross (Y.prodMFSet M) Y' (X × X'') X' w m q n hn
            (intChainsCrossMFSet Y M X X'' hX'' p r m hm (a ⊗ₜ c) ⊗ₜ b))) =
      (-1 : ℤ) ^ (r * (q + 1)) •
        intChainsCrossMFSet (Y.prod Y') M (X × X') X'' hX'' (k + 1) r (n + 1) hn'
          (intChainsCross Y Y' X X' w p q k hk (a ⊗ₜ b) ⊗ₜ c) := by
  have key := LinearMap.congr_fun
    (intChainsCross_intChainsCrossMFSet_rightComm (X := X) (X' := X') (Y := Y) (Y' := Y') (M := M)
      w hX'' hm hn hk hn') ((a ⊗ₜ c) ⊗ₜ b)
  simpa only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.smul_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.rightComm_tmul] using key

/-- `SymplecticGeometry.CircleMFSet.chainsCross_chainsCrossMFSet_rightComm` on
`((1 ⊗ a) ⊗ (1 ⊗ c)) ⊗ (1 ⊗ b)`. -/
private theorem chainsCross_chainsCrossMFSet_rightComm_tmul (w : PLCell.circle.orientation ⊤)
    (hX'' : ∀ (c : Circle) (x : X''), c • x = x) {p q r m k n : ℕ} (hm : p + r = m)
    (hn : m + q = n) (hk : p + q = k) (hn' : k + 1 + r = n + 1)
    (a : (Y.equivariantFamily X).intChains p) (c : (M.cellMapFamily X'').intChains r)
    (b : (Y'.equivariantFamily X').intChains q) :
    ((MFSet.Family.chainsMap R (((Y.prod Y').prodMFSet M).equivariantFamilyMap
        (Homeomorph.prodRightComm X X'' X').toContinuousMap
        Homeomorph.prodRightComm_toContinuousMap_smul)).f (n + 1)).hom
        (((chainsPushforward ((X × X'') × X') R (prodMFSetRightComm Y M Y').hom).f (n + 1)).hom
          (chainsCross (Y.prodMFSet M) Y' (X × X'') X' R w m q n hn
            (chainsCrossMFSet Y M X X'' R hX'' p r m hm ((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ c)) ⊗ₜ (1 ⊗ₜ b)))) =
      (-1 : R) ^ (r * (q + 1)) •
        chainsCrossMFSet (Y.prod Y') M (X × X') X'' R hX'' (k + 1) r (n + 1) hn'
          (chainsCross Y Y' X X' R w p q k hk ((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b)) ⊗ₜ (1 ⊗ₜ c)) := by
  rw [chainsCross_chainsCrossMFSet_tmul, chainsPushforward_prodMFSetRightComm_tmul,
    chainsMap_prodRightComm_tmul, intChainsCross_intChainsCrossMFSet_rightComm_tmul_tmul w hX'' hm
      hn hk hn', chainsCrossMFSet_chainsCross_tmul, ← TensorProduct.smul_tmul,
    TensorProduct.smul_tmul']
  -- The signs are compared as coefficients in `R`.
  exact congrArg (fun s : R => s ⊗ₜ[ℤ] _) (by rw [zsmul_eq_mul, smul_eq_mul, mul_one,
    mul_one, Int.cast_pow, Int.cast_neg, Int.cast_one])

/-- **Mixed associativity of the products of equivariant chains** over a commutative ring `R`, in
each tridegree: the base change of
`SymplecticGeometry.CircleMFSet.intChainsCross_intChainsCrossMFSet_rightComm`, with the same sign
`(-1) ^ (r * (q + 1))`, read in `R`. -/
theorem chainsCross_chainsCrossMFSet_rightComm (w : PLCell.circle.orientation ⊤)
    (hX'' : ∀ (c : Circle) (x : X''), c • x = x) {p q r m k n : ℕ} (hm : p + r = m)
    (hn : m + q = n) (hk : p + q = k) (hn' : k + 1 + r = n + 1) :
    ((MFSet.Family.chainsMap R (((Y.prod Y').prodMFSet M).equivariantFamilyMap
        (Homeomorph.prodRightComm X X'' X').toContinuousMap
        Homeomorph.prodRightComm_toContinuousMap_smul)).f (n + 1)).hom ∘ₗ
        ((chainsPushforward ((X × X'') × X') R (prodMFSetRightComm Y M Y').hom).f (n + 1)).hom ∘ₗ
          chainsCross (Y.prodMFSet M) Y' (X × X'') X' R w m q n hn ∘ₗ
            (chainsCrossMFSet Y M X X'' R hX'' p r m hm).rTensor ((Y'.chains X' R).X q) =
      (-1 : R) ^ (r * (q + 1)) •
        (chainsCrossMFSet (Y.prod Y') M (X × X') X'' R hX'' (k + 1) r (n + 1) hn' ∘ₗ
          (chainsCross Y Y' X X' R w p q k hk).rTensor ((M.chains X'' R).X r) ∘ₗ
            (TensorProduct.rightComm R _ _ _).toLinearMap) := by
  -- Linear maps out of the iterated tensor product over `R` are determined on the elements
  -- `((1 ⊗ a) ⊗ (1 ⊗ c)) ⊗ (s ⊗ b)`, and then on `s = 1` by `R`-linearity.
  refine TensorProduct.ext (MFSet.Family.chains_tensor_hom_ext fun a c =>
    LinearMap.ext fun y => ?_)
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' => rw [map_add, map_add, hy, hy']
  | tmul s b =>
    rw [← mul_one s, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul]
    refine congrArg (s • ·) ?_
    simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
      LinearMap.rTensor_tmul, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
      TensorProduct.rightComm_tmul]
    exact chainsCross_chainsCrossMFSet_rightComm_tmul w hX'' hm hn hk hn' a c b

end Ring

/-! ### Mixed associativity of the products of complexes over a commutative ring -/

section Complex

universe t

/-! As for `SymplecticGeometry.CircleMFSet.chainsProd` and
`SymplecticGeometry.CircleMFSet.chainsProdMFSet`, the circle MF-sets and the MF-set have indices in
`Type` and the spaces are in `Type`. -/

variable {Y Y' : CircleMFSet.{0}} {M : MFSet.{0}} {X X' X'' : Type} [TopologicalSpace X]
  [MulAction Circle X] [TopologicalSpace X'] [MulAction Circle X'] [TopologicalSpace X'']
  [MulAction Circle X''] {R : Type t} [CommRing R]

open HomologicalComplex MonoidalCategory

variable (Y Y' M X X' X'' R) in
/-- **Mixed associativity of the products of complexes of equivariant chains** for `(Y × Y') × M`
over a commutative ring `R`, for an orientation `w` of the model circle, as an equation of
morphisms of complexes into the truncation of the chains of `Y.prod (Y'.prodMFSet M)` on
`X × (X' × X'')`. On the left, the product `chainsProd Y Y' X X' R w` of the two equivariant
factors is followed by the cross product with the chains of `M` through
`ChainComplex.tensorTruncateDescLeft`, and by the mixed associator `prodMFSetProdAssoc Y Y' M` of
circle MF-sets and the associator `Homeomorph.prodAssoc` of spaces. On the right, the associator
of tensor products is followed by the cross product of the chains of `Y'` and `M` and by the
product with the chains of `Y`. No sign is left: in each tridegree `(p, q, r)`, the sign
`(-1) ^ r` of the comparison cancels the sign `(-1) ^ r` of
`SymplecticGeometry.CircleMFSet.chainsCross_chainsCrossMFSet_assoc`. -/
theorem chainsProd_chainsProdMFSet_assoc (w : PLCell.circle.orientation ⊤)
    (hX'' : ∀ (c : Circle) (x : X''), c • x = x) :
    ChainComplex.tensorTruncateDescLeft (L := M.chains X'' R) (chainsProd Y Y' X X' R w)
        (chainsProd_f_zero_comp_d Y Y' X X' R w) ≫
      ChainComplex.truncate.map (chainsProdMFSet (Y.prod Y') M (X × X') X'' R hX'') ≫
        ChainComplex.truncate.map
          (chainsPushforward ((X × X') × X'') R (prodMFSetProdAssoc Y Y' M).hom ≫
            MFSet.Family.chainsMap R ((Y.prod (Y'.prodMFSet M)).equivariantFamilyMap
              (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl)) =
      (α_ (Y.chains X R) (Y'.chains X' R) (M.chains X'' R)).hom ≫
        (Y.chains X R ◁ chainsProdMFSet Y' M X' X'' R hX'') ≫
          chainsProd Y (Y'.prodMFSet M) X (X' × X'') R w := by
  ext n : 1
  refine mapBifunctor₁₂.hom_ext fun p q r h => ?_
  have h' : p + q + r = n := h
  rw [mapBifunctor₁₂.ι_eq_whiskerRight _ _ _ p q r (p + q) n rfl h']
  simp only [comp_f, Category.assoc, ChainComplex.truncate_map_f]
  rw [ι_ι_associator_hom_assoc (Y.chains X R) (Y'.chains X' R) (M.chains X'' R) p q r (p + q)
      (q + r) n rfl rfl h' (by omega),
    ChainComplex.ιTensorObj_tensorTruncateDescLeft_f_assoc, ι_whiskerLeft_assoc,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc,
    ιTensorObj_chainsProdMFSet_f_assoc, ← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc,
    ιTensorObj_chainsProd_f, ιTensorObj_chainsProdMFSet_f, ιTensorObj_chainsProd_f]
  refine ModuleCat.hom_ext ?_
  simp only [ModuleCat.hom_comp, ModuleCat.hom_whiskerRight, ModuleCat.hom_whiskerLeft,
    ModuleCat.hom_hom_associator, ModuleCat.hom_ofHom, ModuleCat.hom_zsmul, LinearMap.comp_assoc]
  rw [chainsCross_chainsCrossMFSet_assoc w hX'' rfl (by omega) rfl (by omega),
    ← Int.cast_smul_eq_zsmul R, smul_smul, Int.cast_pow, Int.cast_neg, Int.cast_one, ← pow_add,
    Even.neg_one_pow ⟨r, rfl⟩, one_smul]

variable (Y Y' M X X' X'' R) in
/-- **Mixed associativity of the products of complexes of equivariant chains** for `(Y × M) × Y'`
over a commutative ring `R`, for an orientation `w` of the model circle, as an equation of
morphisms of complexes into the truncation of the chains of `(Y.prod Y').prodMFSet M` on
`(X × X') × X''`. On the left, the cross product `chainsProdMFSet Y M X X'' R hX''` is followed by
the product with the chains of `Y'`, and by the mixed associator `prodMFSetRightComm Y M Y'` of
circle MF-sets and the homeomorphism `Homeomorph.prodRightComm X X'' X'` of spaces. On the right,
the chains of `M` are moved past those of `Y'` by the associators and the signed interchange
`HomologicalComplex.tensorBraiding` of tensor products of complexes, and then the product of the
two equivariant factors is followed by the cross product with the chains of `M` through
`ChainComplex.tensorTruncateDescLeft`. No sign is left: in each tridegree `(p, r, q)`, the Koszul
sign `(-1) ^ (r * q)` of the interchange and the sign `(-1) ^ r` of the comparison multiply to the
sign `(-1) ^ (r * (q + 1))` of
`SymplecticGeometry.CircleMFSet.chainsCross_chainsCrossMFSet_rightComm`. -/
theorem chainsProdMFSet_chainsProd_rightComm (w : PLCell.circle.orientation ⊤)
    (hX'' : ∀ (c : Circle) (x : X''), c • x = x) :
    (chainsProdMFSet Y M X X'' R hX'' ▷ Y'.chains X' R) ≫
        chainsProd (Y.prodMFSet M) Y' (X × X'') X' R w ≫
          ChainComplex.truncate.map
            (chainsPushforward ((X × X'') × X') R (prodMFSetRightComm Y M Y').hom ≫
              MFSet.Family.chainsMap R (((Y.prod Y').prodMFSet M).equivariantFamilyMap
                (Homeomorph.prodRightComm X X'' X').toContinuousMap
                Homeomorph.prodRightComm_toContinuousMap_smul)) =
      (α_ (Y.chains X R) (M.chains X'' R) (Y'.chains X' R)).hom ≫
        (Y.chains X R ◁ (tensorBraiding (M.chains X'' R) (Y'.chains X' R)).hom) ≫
          (α_ (Y.chains X R) (Y'.chains X' R) (M.chains X'' R)).inv ≫
            ChainComplex.tensorTruncateDescLeft (L := M.chains X'' R) (chainsProd Y Y' X X' R w)
              (chainsProd_f_zero_comp_d Y Y' X X' R w) ≫
              ChainComplex.truncate.map (chainsProdMFSet (Y.prod Y') M (X × X') X'' R hX'') := by
  ext n : 1
  refine mapBifunctor₁₂.hom_ext fun p r q h => ?_
  have h' : p + r + q = n := h
  rw [mapBifunctor₁₂.ι_eq_whiskerRight _ _ _ p r q (p + r) n rfl h']
  simp only [comp_f, Category.assoc, ChainComplex.truncate_map_f]
  rw [ι_ι_associator_hom_assoc (Y.chains X R) (M.chains X'' R) (Y'.chains X' R) p r q (p + r)
      (r + q) n rfl rfl h' (by omega),
    ι_whiskerLeft_assoc, ← whiskerLeft_comp_assoc, ιTensorObj_tensorBraiding_hom_f,
    Units.smul_def, ComplexShape.val_σ_down_ℕ, whiskerLeft_zsmul,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, whiskerLeft_comp_assoc]
  -- `HomologicalComplex.tensorBraiding` has target `HomologicalComplex.tensorObj`, which is the
  -- tensor product `⊗` of complexes only up to unfolding the monoidal structure.
  erw [ι_ι_associator_inv_assoc (Y.chains X R) (Y'.chains X' R) (M.chains X'' R) p q r (p + q)
      (r + q) n rfl _ (by omega) _]
  rw [ChainComplex.ιTensorObj_tensorTruncateDescLeft_f_assoc]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc, smul_smul]
  rw [← comp_whiskerRight_assoc,
    ιTensorObj_chainsProd_f, ιTensorObj_chainsProdMFSet_f, ι_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, ιTensorObj_chainsProdMFSet_f, ιTensorObj_chainsProd_f_assoc]
  refine ModuleCat.hom_ext ?_
  simp only [ModuleCat.hom_comp, ModuleCat.hom_whiskerRight, ModuleCat.hom_whiskerLeft,
    ModuleCat.hom_hom_associator, ModuleCat.hom_inv_associator, ModuleCat.hom_ofHom,
    ModuleCat.hom_zsmul, ModuleCat.MonoidalCategory.braiding_hom_hom, LinearMap.comp_assoc]
  rw [chainsCross_chainsCrossMFSet_rightComm w hX'' rfl (by omega) rfl (by omega),
    ← Int.cast_smul_eq_zsmul R, ← pow_add, ← mul_add_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
  -- The interchange `TensorProduct.rightComm` is the composite of the associators and the exchange
  -- of the last two factors.
  congr 3
  exact TensorProduct.ext_threefold fun _ _ _ => rfl

end Complex

end CircleMFSet

end SymplecticGeometry

end
