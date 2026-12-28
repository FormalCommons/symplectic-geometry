/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Prod.Cross
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ProdMFSet.Cross
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prod.MixedAssoc

/-!
# Mixed associativity of the products of equivariant chains for `(Y × Y') × M`

Let `Y` and `Y'` be circle MF-sets on spaces `X` and `X'` with actions of `Circle`, and `M` an
MF-set on a space `X''` on which `Circle` acts trivially. An equivariant chain `a` of degree `p`
of `Y` on `X`, an equivariant chain `b` of degree `q` of `Y'` on `X'` and a chain `c` of degree
`r` of `M` on `X''` can be multiplied in two ways, for an orientation `w` of the model circle:
as `(a × b) × c`, with the product `SymplecticGeometry.CircleMFSet.intChainsCross w` of the
equivariant chains followed by the cross product
`SymplecticGeometry.CircleMFSet.intChainsCrossMFSet` with `c`, an equivariant chain of
`(Y.prod Y').prodMFSet M` on `(X × X') × X''`, and as `a × (b × c)`, an equivariant chain of
`Y.prod (Y'.prodMFSet M)` on `X × (X' × X'')`. Both have degree `p + q + r + 1`.

The two agree, up to the sign `(-1) ^ r`, once the first is pushed forward along the mixed
associator `SymplecticGeometry.CircleMFSet.prodMFSetProdAssoc` of circle MF-sets and along the
associator `Homeomorph.prodAssoc` of spaces [Pardon2016, §8.7]. On generators, the image of the
iterated product of generators under the two associators has the index and the map of
`g × (g' × g'')`
(`SymplecticGeometry.CircleMFSet.EquivariantFamily.map_pushforward_prodMFSetProdAssoc_prodMFSet`).
The sign comes from the orientations: the isomorphism of base cells of the mixed associator is
`SymplecticGeometry.CircleCell.prodCellAssocBaseIso`, `((n, n', u), q) ↦ ((n, (n', q)), u)`, and
the transport of orientations along it takes `((z ⊗ z') ⊗ w) ⊗ v` to `(-1) ^ r` times
`(z ⊗ (z' ⊗ v)) ⊗ w`, as the orientation `v` of the cell of `M`, of dimension `r`, passes the
circle coordinate
(`SymplecticGeometry.CircleCell.orientationEquiv_prodCellAssocBaseIso_orientationProd_tmul`).
The associator has shift `0`, so this transport is the only source of a sign.

The proofs follow those of `SymplecticGeometry.CircleMFSet.intChainsCrossMFSet_assoc` and
`SymplecticGeometry.CircleMFSet.chainsCrossMFSet_assoc` in `Chains/ProdMFSet/Assoc.lean`, and the
step on generators follows
`SymplecticGeometry.CircleMFSet.EquivariantFamily.map_pushforward_prodAssoc_prod`
in `Chains/Prod/Assoc.lean`.

## Main results

* `SymplecticGeometry.CircleMFSet.EquivariantFamily.map_pushforward_prodMFSetProdAssoc_prodMFSet`:
  the image of the iterated product of generators `(g × g') × g''` under the associators is
  `g × (g' × g'')`.
* `SymplecticGeometry.CircleMFSet.intChainsCross_intChainsCrossMFSet_assoc`: mixed associativity
  over `ℤ`, in each tridegree, with the sign `(-1) ^ r`.
* `SymplecticGeometry.CircleMFSet.chainsCross_chainsCrossMFSet_assoc`: mixed associativity over a
  commutative ring `R`, in each tridegree, with the sign `(-1) ^ r`.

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

/-! ### Mixed associativity over a commutative ring -/

section Ring

universe t

variable {R : Type t} [CommRing R]

open TensorProduct.AlgebraTensorModule in
/-- The base change step of `SymplecticGeometry.CircleMFSet.chainsCross_chainsCrossMFSet_assoc`,
for arbitrary `ℤ`-linear maps: an identity `Q ∘ P ∘ H ∘ (K ⊗ 1) = s • (H' ∘ (1 ⊗ K') ∘ α)` between
maps out of `(A ⊗ B) ⊗ C` over `ℤ` gives the same identity between their base changes to `R`. -/
private theorem baseChange_comp_rTensor_eq_smul {A B C D E T U V : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] [AddCommGroup E] [AddCommGroup T]
    [AddCommGroup U] [AddCommGroup V] (K : A ⊗[ℤ] B →ₗ[ℤ] D) (H : D ⊗[ℤ] C →ₗ[ℤ] T)
    (P : T →ₗ[ℤ] U) (Q : U →ₗ[ℤ] V) (K' : B ⊗[ℤ] C →ₗ[ℤ] E) (H' : A ⊗[ℤ] E →ₗ[ℤ] V) (s : ℤ)
    (h : Q ∘ₗ P ∘ₗ H ∘ₗ K.rTensor C =
      s • (H' ∘ₗ K'.lTensor A ∘ₗ (TensorProduct.assoc ℤ A B C).toLinearMap)) :
    Q.baseChange R ∘ₗ P.baseChange R ∘ₗ
        (H.baseChange R ∘ₗ (distribBaseChange ℤ R D C).symm.toLinearMap) ∘ₗ
          (K.baseChange R ∘ₗ (distribBaseChange ℤ R A B).symm.toLinearMap).rTensor (R ⊗[ℤ] C) =
      (s : R) • ((H'.baseChange R ∘ₗ (distribBaseChange ℤ R A E).symm.toLinearMap) ∘ₗ
        (K'.baseChange R ∘ₗ (distribBaseChange ℤ R B C).symm.toLinearMap).lTensor (R ⊗[ℤ] A) ∘ₗ
          (TensorProduct.assoc R _ _ _).toLinearMap) := by
  refine TensorProduct.ext_threefold fun x y z => ?_
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
  | tmul a₀ a =>
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hy, hy']
  | tmul b₀ b =>
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [TensorProduct.tmul_add, map_add, hz, hz']
  | tmul c₀ c =>
  have hc := LinearMap.congr_fun h ((a ⊗ₜ b) ⊗ₜ c)
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul, LinearMap.smul_apply] at hc
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul, LinearMap.smul_apply,
    distribBaseChange_symm_tmul, LinearMap.baseChange_tmul, hc, TensorProduct.tmul_smul,
    Int.cast_smul_eq_zsmul, mul_assoc]

open TensorProduct.AlgebraTensorModule in
/-- `baseChange_comp_rTensor_eq_smul` for maps of chains of families over `R`, each given as the
base change of a map over `ℤ`, composed for the products with the inverse of
`distribBaseChange`. -/
private theorem chains_comp_rTensor_eq_smul {B₁ : MFSet} {B₂ : MFSet} {B₃ : MFSet} {B₄ : MFSet}
    {B₅ : MFSet} {B₆ : MFSet} {B₇ : MFSet} {B₈ : MFSet}
    {F₁ : MFSet.Family B₁} {F₂ : MFSet.Family B₂} {F₃ : MFSet.Family B₃} {F₄ : MFSet.Family B₄}
    {F₅ : MFSet.Family B₅} {F₆ : MFSet.Family B₆} {F₇ : MFSet.Family B₇}
    {F₈ : MFSet.Family B₈} {p q r a b k : ℕ}
    {KR : (F₁.chains R).X p ⊗[R] (F₂.chains R).X q →ₗ[R] (F₄.chains R).X a}
    {HR : (F₄.chains R).X a ⊗[R] (F₃.chains R).X r →ₗ[R] (F₅.chains R).X b}
    {PR : (F₅.chains R).X b →ₗ[R] (F₆.chains R).X b}
    {QR : (F₆.chains R).X b →ₗ[R] (F₇.chains R).X b}
    {K'R : (F₂.chains R).X q ⊗[R] (F₃.chains R).X r →ₗ[R] (F₈.chains R).X k}
    {H'R : (F₁.chains R).X p ⊗[R] (F₈.chains R).X k →ₗ[R] (F₇.chains R).X b}
    {K : F₁.intChains p ⊗[ℤ] F₂.intChains q →ₗ[ℤ] F₄.intChains a}
    {H : F₄.intChains a ⊗[ℤ] F₃.intChains r →ₗ[ℤ] F₅.intChains b}
    {P : F₅.intChains b →ₗ[ℤ] F₆.intChains b} {Q : F₆.intChains b →ₗ[ℤ] F₇.intChains b}
    {K' : F₂.intChains q ⊗[ℤ] F₃.intChains r →ₗ[ℤ] F₈.intChains k}
    {H' : F₁.intChains p ⊗[ℤ] F₈.intChains k →ₗ[ℤ] F₇.intChains b} {s : ℤ}
    (hK : KR = K.baseChange R ∘ₗ (distribBaseChange ℤ R _ _).symm.toLinearMap)
    (hH : HR = H.baseChange R ∘ₗ (distribBaseChange ℤ R _ _).symm.toLinearMap)
    (hP : ∀ x : R ⊗[ℤ] F₅.intChains b, PR x = P.baseChange R x)
    (hQ : ∀ x : R ⊗[ℤ] F₆.intChains b, QR x = Q.baseChange R x)
    (hK' : K'R = K'.baseChange R ∘ₗ (distribBaseChange ℤ R _ _).symm.toLinearMap)
    (hH' : H'R = H'.baseChange R ∘ₗ (distribBaseChange ℤ R _ _).symm.toLinearMap)
    (h : Q ∘ₗ P ∘ₗ H ∘ₗ K.rTensor (F₃.intChains r) =
      s • (H' ∘ₗ K'.lTensor (F₁.intChains p) ∘ₗ (TensorProduct.assoc ℤ _ _ _).toLinearMap)) :
    QR ∘ₗ PR ∘ₗ HR ∘ₗ KR.rTensor ((F₃.chains R).X r) =
      (s : R) • (H'R ∘ₗ K'R.lTensor ((F₁.chains R).X p) ∘ₗ
        (TensorProduct.assoc R _ _ _).toLinearMap) := by
  obtain rfl : PR = P.baseChange R := LinearMap.ext hP
  obtain rfl : QR = Q.baseChange R := LinearMap.ext hQ
  subst hK hH hK' hH'
  exact baseChange_comp_rTensor_eq_smul K H P Q K' H' s h

/-- `SymplecticGeometry.CircleMFSet.chainsPushforward_f_apply` for the mixed associator
`prodMFSetProdAssoc Y Y' M`. -/
private theorem chainsPushforward_prodMFSetProdAssoc_f_apply (n : ℕ)
    (x : R ⊗[ℤ] (((Y.prod Y').prodMFSet M).equivariantFamily ((X × X') × X'')).intChains n) :
    ((chainsPushforward ((X × X') × X'') R (prodMFSetProdAssoc Y Y' M).hom).f n).hom x =
      (intChainsPushforward (X := (X × X') × X'') (prodMFSetProdAssoc Y Y' M).hom n).baseChange
        R x :=
  chainsPushforward_f_apply _ _ _

/-- `MFSet.Family.chainsMap_f_apply` for the map of equivariant chains induced by the associator
`Homeomorph.prodAssoc` of spaces. -/
private theorem chainsMap_equivariantFamilyMap_prodAssoc_f_apply (n : ℕ)
    (x : R ⊗[ℤ] ((Y.prod (Y'.prodMFSet M)).equivariantFamily ((X × X') × X'')).intChains n) :
    ((MFSet.Family.chainsMap R ((Y.prod (Y'.prodMFSet M)).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl)).f n).hom x =
      (MFSet.Family.intChainsMap ((Y.prod (Y'.prodMFSet M)).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl) n).baseChange R x :=
  MFSet.Family.chainsMap_f_apply _ _ _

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
      ((-1 : ℤ) ^ r : R) • (chainsCross Y (Y'.prodMFSet M) X (X' × X'') R w p k n hn' ∘ₗ
        (chainsCrossMFSet Y' M X' X'' R hX'' q r k hk).lTensor ((Y.chains X R).X p) ∘ₗ
          (TensorProduct.assoc R _ _ _).toLinearMap) := by
  -- Each map over `R` is the base change of the map over `ℤ`, composed for the products with the
  -- inverse of `distribBaseChange`.
  have key := chains_comp_rTensor_eq_smul (R := R)
    (F₁ := Y.equivariantFamily X) (F₂ := Y'.equivariantFamily X') (F₃ := M.cellMapFamily X'')
    (F₄ := (Y.prod Y').equivariantFamily (X × X'))
    (F₈ := (Y'.prodMFSet M).equivariantFamily (X' × X''))
    (p := p) (q := q) (r := r) (a := m + 1) (b := n + 1) (k := k)
    (F₅ := ((Y.prod Y').prodMFSet M).equivariantFamily ((X × X') × X''))
    (F₆ := (Y.prod (Y'.prodMFSet M)).equivariantFamily ((X × X') × X''))
    (F₇ := (Y.prod (Y'.prodMFSet M)).equivariantFamily (X × (X' × X'')))
    (chainsCross_def Y Y' X X' R w p q m hm)
    ((chainsCrossMFSet_def (Y.prod Y') M (X × X') X'' R hX'' (m + 1) r (n + 1) hn).trans
      (MFSet.Family.Pairing.chainsCross_def _ _ _ _ _ _))
    (chainsPushforward_prodMFSetProdAssoc_f_apply (n + 1))
    (chainsMap_equivariantFamilyMap_prodAssoc_f_apply (n + 1))
    ((chainsCrossMFSet_def Y' M X' X'' R hX'' q r k hk).trans
      (MFSet.Family.Pairing.chainsCross_def _ _ _ _ _ _))
    (chainsCross_def Y (Y'.prodMFSet M) X (X' × X'') R w p k n hn')
    (intChainsCross_intChainsCrossMFSet_assoc w hX'' hm hn hk hn')
  exact key

end Ring

end CircleMFSet

end SymplecticGeometry

end
