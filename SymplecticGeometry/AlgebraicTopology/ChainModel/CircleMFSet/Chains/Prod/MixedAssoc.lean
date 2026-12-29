/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Prod.Cross
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ProdMFSet.Cross
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prod.RightComm
public import SymplecticGeometry.Topology.Homeomorph.Prod
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Prod

/-!
# Mixed associativity of the products of equivariant chains

Let `Y` and `Y'` be circle MF-sets, `M` an MF-set, `X` and `X'` spaces with actions of `Circle`
and `X''` a space on which `Circle` acts trivially. An equivariant chain of `Y` on `X` of degree
`p`, a chain of `M` on `X''` of degree `r` and an equivariant chain of `Y'` on `X'` of degree `q`
can be multiplied in two ways: by the cross product
`SymplecticGeometry.CircleMFSet.intChainsCrossMFSet` of the first two, followed by the product
`SymplecticGeometry.CircleMFSet.intChainsCross w` with the third, landing in the equivariant chains
of `(Y.prodMFSet M).prod Y'` on `(X × X'') × X'`; or by the product of the two equivariant chains
followed by the cross product with the chain of `M`, landing in the equivariant chains of
`(Y.prod Y').prodMFSet M` on `(X × X') × X''` [Pardon2016, §8.7]. The two agree, up to the sign
`(-1) ^ (r * (q + 1))`, once the first is pushed forward along the mixed associator
`SymplecticGeometry.CircleMFSet.prodMFSetRightComm` and along the homeomorphism
`Homeomorph.prodRightComm X X'' X'`, `((x, x''), x') ↦ ((x, x'), x'')`, of spaces, and the
second is precomposed with the interchange `TensorProduct.rightComm` of the tensor factors.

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

The proofs follow that of `SymplecticGeometry.CircleMFSet.intChainsCrossMFSet_assoc`
(`Chains/ProdMFSet/Assoc.lean`), and that of
`SymplecticGeometry.CircleMFSet.EquivariantFamily.map_pushforward_prodAssoc_prod`
(`Chains/Prod/Assoc.lean`) for generators. The statement over a commutative ring `R` is the base
change of the statement over `ℤ`, as `SymplecticGeometry.CircleMFSet.chainsCrossMFSet_assoc` is
that of `SymplecticGeometry.CircleMFSet.intChainsCrossMFSet_assoc`, and its proof follows that one.

## Main results

* `SymplecticGeometry.CircleMFSet.EquivariantFamily.map_pushforward_prodMFSetRightComm_prod`: the
  image of the iterated product of generators under the mixed associator and the map of spaces.
* `SymplecticGeometry.CircleMFSet.intChainsCross_intChainsCrossMFSet_rightComm`: mixed
  associativity over `ℤ`, in each tridegree.
* `SymplecticGeometry.CircleMFSet.chainsCross_chainsCrossMFSet_rightComm`: mixed associativity
  over a commutative ring `R`, in each tridegree.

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

variable {Y : CircleMFSet.{v}} {Y' : CircleMFSet.{v'}} {M : MFSet.{0}}
  {X : Type w} [TopologicalSpace X] [MulAction Circle X] {X' : Type w'} [TopologicalSpace X']
  [MulAction Circle X'] {X'' : Type w''} [TopologicalSpace X''] [MulAction Circle X'']

namespace EquivariantFamily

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

end CircleMFSet

end SymplecticGeometry

end
