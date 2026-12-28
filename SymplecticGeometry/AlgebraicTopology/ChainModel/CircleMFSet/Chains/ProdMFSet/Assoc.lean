/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ProdMFSet.Cross
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.CrossProduct
import TauCeti.Algebra.Homology.Monoidal.Summand
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Prod

/-!
# Associativity of the cross product of equivariant chains with two MF-set chains

Let `Y` be a circle MF-set, `X` a space with an action of `Circle`, and `M`, `M'` MF-sets with
spaces `X'`, `X''` on which `Circle` acts trivially. An equivariant chain of `Y` on `X` can be
multiplied with a chain of `M` on `X'` and a chain of `M'` on `X''` in two ways: by the cross
product `SymplecticGeometry.CircleMFSet.intChainsCrossMFSet` twice, landing in the equivariant
chains of `(Y.prodMFSet M).prodMFSet M'` on `(X × X') × X''`, or by the cross product
`SymplecticGeometry.MFSet.intChainsCross` of the two MF-set chains followed by the cross product
with the equivariant chain, landing in the equivariant chains of `Y.prodMFSet (M.prod M')` on
`X × (X' × X'')` [Pardon2016, §8.7]. The two agree after the first is pushed forward along the
associator `SymplecticGeometry.CircleMFSet.prodMFSetAssoc` and along the associator
`Homeomorph.prodAssoc` of spaces, with no homotopy.

On generators this holds because the image of the iterated product of generators
`EquivariantFamily.prodMFSet (EquivariantFamily.prodMFSet g g') g''` under these associators has
the index and the map of `EquivariantFamily.prodMFSet g (MFSet.CellMapFamily.prod g' g'')`
(`SymplecticGeometry.CircleMFSet.EquivariantFamily.map_pushforward_prodMFSetAssoc_prodMFSet`),
and the transport of orientations along `PLCell.prodAssoc`, the isomorphism of base cells of
`prodMFSetAssoc`, takes the iterated product orientation `(z ⊗ w) ⊗ v` to `z ⊗ (w ⊗ v)`
(`PLCell.orientationEquiv_prodAssoc_orientationProd_tmul`).

These proofs follow those of `SymplecticGeometry.MFSet.intChainsCross_assoc`,
`SymplecticGeometry.MFSet.chainsCross_assoc` and `SymplecticGeometry.MFSet.chainsProd_assoc` in
`MFSet/Chains/CrossProduct.lean`; the reduction of the associativity of the morphisms of complexes
to the summands of degrees `(p, q, r)` is adapted from Tau Ceti's `truncLE'TensorHom_assoc`
(`TauCeti/Algebra/Homology/Monoidal/TruncLE.lean`), as there.

## Main results

* `SymplecticGeometry.CircleMFSet.intChainsCrossMFSet_assoc`: associativity over `ℤ`, in each
  tridegree.
* `SymplecticGeometry.CircleMFSet.chainsCrossMFSet_assoc`: associativity over a commutative ring
  `R`, in each tridegree.
* `SymplecticGeometry.CircleMFSet.chainsProdMFSet_assoc`: associativity of the morphisms of
  complexes over `R`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

namespace SymplecticGeometry

universe v w w' w''

namespace CircleMFSet

variable {Y : CircleMFSet.{v}} {M M' : MFSet.{0}} {X : Type w} [TopologicalSpace X]
  [MulAction Circle X] {X' : Type w'} [TopologicalSpace X'] [MulAction Circle X']
  {X'' : Type w''} [TopologicalSpace X''] [MulAction Circle X'']

namespace EquivariantFamily

/-- The image of the iterated product of generators
`EquivariantFamily.prodMFSet (EquivariantFamily.prodMFSet g g') g''` under the associator
`prodMFSetAssoc Y M M'` and the associator `Homeomorph.prodAssoc` of spaces is the product
`EquivariantFamily.prodMFSet g (MFSet.CellMapFamily.prod g' g'')`. -/
theorem map_pushforward_prodMFSetAssoc_prodMFSet (hX' : ∀ (c : Circle) (x : X'), c • x = x)
    (hX'' : ∀ (c : Circle) (x : X''), c • x = x) {p q r m k n : ℕ} (hm : p + q = m)
    (hn : m + r = n) (hk : q + r = k) (hn' : p + k = n) (g : (Y.equivariantFamily X).Generator p)
    (g' : (M.cellMapFamily X').Generator q) (g'' : (M'.cellMapFamily X'').Generator r) :
    (pushforward (prodMFSetAssoc Y M M').hom
        ((prodMFSet hX'' ((prodMFSet hX' g g').cast hm) g'').cast hn)).map
      ((Y.prodMFSet (M.prod M')).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl) =
      (prodMFSet (fun c x => Prod.ext (hX' c x.1) (hX'' c x.2)) g
        ((MFSet.CellMapFamily.prod g' g'').cast hk)).cast hn' := by
  refine MFSet.Family.Generator.ext rfl ((EquivariantCellMap.cast_eq_iff rfl _ _).mpr fun x => ?_)
  rw [eqToHom_refl, CategoryTheory.id_apply]
  obtain ⟨⟨a, ⟨b, c⟩⟩, u⟩ := x
  rw [MFSet.Family.Generator.map_val, equivariantFamilyMap_app,
    EquivariantCellMap.postcomp_map_apply]
  -- The point `((a, (b, c)), u)` is the image of `(((a, b), c), u)` under the isomorphism of total
  -- cells of the associator, whose base isomorphism is `PLCell.prodAssoc` and whose shift is `0`.
  have hx : CircleCell.Hom.totalIso (Hom.cellHom (prodMFSetAssoc Y M M').hom
        ((g.idx, g'.idx), g''.idx)) ((((a, b), c), u) : (((Y.prodMFSet M).prodMFSet M').circleCell
          ((g.idx, g'.idx), g''.idx)).total) =
      (((a, (b, c)), u) : ((Y.prodMFSet (M.prod M')).circleCell
        (g.idx, (g'.idx, g''.idx))).total) := by
    rw [Hom.totalIso_cellHom_apply]
    refine Prod.ext ?_ ?_
    · exact congrFun (PLCell.coe_prodAssoc (Y.base.cell g.idx) (M.cell g'.idx) (M'.cell g''.idx))
        ((a, b), c)
    · exact (congrArg (fun s : AddCircle (1 : ℝ) =>
        HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) s u)
          (prodMFSetAssoc_hom_shift_apply Y M M' _ _)).trans (zero_add (M := AddCircle (1 : ℝ)) u)
  refine (congrArg (fun z => ((Homeomorph.prodAssoc X X' X'') z.1, z.2))
    ((congrArg (EquivariantCellMap.map (X := (X × X') × X'') (pushforward
      (prodMFSetAssoc Y M M').hom ((prodMFSet hX'' ((prodMFSet hX' g g').cast hm) g'').cast
        hn)).val) hx.symm).trans (pushforward_val_map_totalIso_apply _ _ _))).trans ?_
  rw [prodMFSetAssoc_hom_spaceMap]
  refine Eq.trans ?_ (prodMFSet_val_map_apply_mk _ g ((MFSet.CellMapFamily.prod g' g'').cast hk)
    a (b, c) u).symm
  have h := prodMFSet_val_map_apply_mk hX'' ((prodMFSet hX' g g').cast hm) g'' (a, b) c u
  have h' := prodMFSet_val_map_apply_mk hX' g g' a b u
  simp only [ContinuousMap.coe_id, Prod.map_id, id_eq] at h h' ⊢
  rw [MFSet.Family.Generator.cast_val, h, MFSet.Family.Generator.cast_val, h']
  -- Both sides are now `((x, (y, y')), e)` for the same points: the associator of spaces and the
  -- map of `MFSet.CellMapFamily.prod` act on points by definition (the latter is
  -- `MFSet.CellMapFamily.prod_val_apply`).
  rfl

end EquivariantFamily

/-! ### Associativity over `ℤ` -/

/-- The step of `SymplecticGeometry.CircleMFSet.intChainsCrossMFSet_assoc` on the summands of three
generators, once both sides are written as the summand of a product of generators. -/
private theorem intChainsMap_intChainsPushforward_intChainsLof_prodMFSet_prodMFSet
    (hX' : ∀ (c : Circle) (x : X'), c • x = x) (hX'' : ∀ (c : Circle) (x : X''), c • x = x)
    {p q r m k n : ℕ} (hm : p + q = m) (hn : m + r = n) (hk : q + r = k) (hn' : p + k = n)
    (g : (Y.equivariantFamily X).Generator p) (z : (Y.base.cell g.idx).orientation ⊤)
    (g' : (M.cellMapFamily X').Generator q) (w : (M.cell g'.idx).orientation ⊤)
    (g'' : (M'.cellMapFamily X'').Generator r) (v : (M'.cell g''.idx).orientation ⊤) :
    MFSet.Family.intChainsMap ((Y.prodMFSet (M.prod M')).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl) n
        (intChainsPushforward (X := (X × X') × X'') (prodMFSetAssoc Y M M').hom n
          (MFSet.Family.intChainsLof
            ((EquivariantFamily.prodMFSet hX'' ((EquivariantFamily.prodMFSet hX' g g').cast hm)
              g'').cast hn)
            (PLCell.orientationProd
              ((Y.prodMFSet M).base.cell ((EquivariantFamily.prodMFSet hX' g g').cast hm).idx)
              (M'.cell g''.idx) ⊤ ⊤
              ((Y.base.cell g.idx).orientationProd (M.cell g'.idx) ⊤ ⊤ (z ⊗ₜ w) ⊗ₜ v)))) =
      MFSet.Family.intChainsLof
        ((EquivariantFamily.prodMFSet (fun c x => Prod.ext (hX' c x.1) (hX'' c x.2)) g
          ((MFSet.CellMapFamily.prod g' g'').cast hk)).cast hn')
        ((Y.base.cell g.idx).orientationProd ((M.cell g'.idx).prod (M'.cell g''.idx)) ⊤ ⊤
          (z ⊗ₜ (M.cell g'.idx).orientationProd (M'.cell g''.idx) ⊤ ⊤ (w ⊗ₜ v))) := by
  refine (congrArg (MFSet.Family.intChainsMap _ n) (intChainsPushforward_intChainsLof _ _ _)).trans
    ((MFSet.Family.intChainsMap_intChainsLof _ _ _).trans ?_)
  refine MFSet.Family.intChainsLof_congr
    (EquivariantFamily.map_pushforward_prodMFSetAssoc_prodMFSet hX' hX'' hm hn hk hn' g g' g'')
    (heq_of_eq ?_)
  -- The isomorphism of base cells of the associator is `PLCell.prodAssoc`, so the transport of
  -- orientations takes `(z ⊗ w) ⊗ v` to `z ⊗ (w ⊗ v)`.
  exact (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr
    (MFSet.prodAssoc_hom_iso Y.base M M' ((g.idx, g'.idx), g''.idx)) _
      (PLCell.prodAssoc_idxIso_apply_mk ⊤ ⊤ ⊤)) _).trans
    (PLCell.orientationEquiv_prodAssoc_orientationProd_tmul ⊤ ⊤ ⊤ z w v)

/-- **Associativity of the cross product** of equivariant chains with chains of two MF-sets over
`ℤ`: for chains of degrees `p`, `q` and `r`, the cross product taken first with the chain of `M`,
then pushed forward along the associator `prodMFSetAssoc Y M M'` and the associator
`Homeomorph.prodAssoc` of spaces, is the cross product with the cross product of the two MF-set
chains, after the associator of tensor products. -/
theorem intChainsCrossMFSet_assoc (hX' : ∀ (c : Circle) (x : X'), c • x = x)
    (hX'' : ∀ (c : Circle) (x : X''), c • x = x) {p q r m k n : ℕ} (hm : p + q = m)
    (hn : m + r = n) (hk : q + r = k) (hn' : p + k = n) :
    MFSet.Family.intChainsMap ((Y.prodMFSet (M.prod M')).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl) n ∘ₗ
        intChainsPushforward (X := (X × X') × X'') (prodMFSetAssoc Y M M').hom n ∘ₗ
          intChainsCrossMFSet (Y.prodMFSet M) M' (X × X') X'' hX'' m r n hn ∘ₗ
            (intChainsCrossMFSet Y M X X' hX' p q m hm).rTensor
              ((M'.cellMapFamily X'').intChains r) =
      intChainsCrossMFSet Y (M.prod M') X (X' × X'') (fun c x => Prod.ext (hX' c x.1) (hX'' c x.2))
          p k n hn' ∘ₗ
        (MFSet.intChainsCross M M' X' X'' q r k hk).lTensor
            ((Y.equivariantFamily X).intChains p) ∘ₗ
          (TensorProduct.assoc ℤ _ _ _).toLinearMap := by
  classical
  -- Linear maps out of the iterated tensor product are determined on the summands of generators.
  refine TensorProduct.ext (MFSet.Family.intChains_tensor_hom_ext fun g z g' w => ?_)
  refine DirectSum.linearMap_ext ℤ fun g'' => LinearMap.ext fun v => ?_
  simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
    LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul, ← MFSet.Family.intChainsLof_def]
  rw [intChainsCrossMFSet_tmul hX' hm g g' z w, MFSet.intChainsCross_tmul hk g' g'' w v]
  -- The outer cross products are rewritten by instances stated here, as `rw` cannot unify the
  -- orientation of `intChainsCrossMFSet_tmul` with a product orientation.
  rw [intChainsCrossMFSet_tmul hX'' hn ((EquivariantFamily.prodMFSet hX' g g').cast hm) g''
      ((Y.base.cell g.idx).orientationProd (M.cell g'.idx) ⊤ ⊤ (z ⊗ₜ w)) v,
    intChainsCrossMFSet_tmul (fun c x => Prod.ext (hX' c x.1) (hX'' c x.2)) hn' g
      ((MFSet.CellMapFamily.prod g' g'').cast hk) z
      ((M.cell g'.idx).orientationProd (M'.cell g''.idx) ⊤ ⊤ (w ⊗ₜ v))]
  exact intChainsMap_intChainsPushforward_intChainsLof_prodMFSet_prodMFSet hX' hX'' hm hn hk hn'
    g z g' w g'' v

/-! ### Associativity over a commutative ring -/

section Ring

universe t

variable {R : Type t} [CommRing R]

/-- The left side of `SymplecticGeometry.CircleMFSet.chainsCrossMFSet_assoc` on
`((1 ⊗ a) ⊗ (1 ⊗ b)) ⊗ (1 ⊗ c)`: `1` tensored with the left side of
`SymplecticGeometry.CircleMFSet.intChainsCrossMFSet_assoc` on `(a ⊗ b) ⊗ c`. -/
private theorem chainsMap_chainsPushforward_chainsCrossMFSet_chainsCrossMFSet_tmul
    (hX' : ∀ (c : Circle) (x : X'), c • x = x) (hX'' : ∀ (c : Circle) (x : X''), c • x = x)
    {p q r m n : ℕ} (hm : p + q = m) (hn : m + r = n) (a : (Y.equivariantFamily X).intChains p)
    (b : (M.cellMapFamily X').intChains q) (c : (M'.cellMapFamily X'').intChains r) :
    ((MFSet.Family.chainsMap R ((Y.prodMFSet (M.prod M')).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl)).f n).hom
        (((chainsPushforward ((X × X') × X'') R (prodMFSetAssoc Y M M').hom).f n).hom
          (chainsCrossMFSet (Y.prodMFSet M) M' (X × X') X'' R hX'' m r n hn
            (chainsCrossMFSet Y M X X' R hX' p q m hm ((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b)) ⊗ₜ (1 ⊗ₜ c)))) =
      1 ⊗ₜ MFSet.Family.intChainsMap ((Y.prodMFSet (M.prod M')).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl) n
          (intChainsPushforward (X := (X × X') × X'') (prodMFSetAssoc Y M M').hom n
            (intChainsCrossMFSet (Y.prodMFSet M) M' (X × X') X'' hX'' m r n hn
              (intChainsCrossMFSet Y M X X' hX' p q m hm (a ⊗ₜ b) ⊗ₜ c))) := by
  rw [chainsCrossMFSet_tmul_tmul, chainsCrossMFSet_tmul_tmul, chainsPushforward_f_apply,
    LinearMap.baseChange_tmul, MFSet.Family.chainsMap_f_apply, LinearMap.baseChange_tmul]
  -- The two sides are compared through their coefficients `(1 * 1) * 1` and `1`, since closing the
  -- goal by `rfl` after rewriting them unfolds the types of the chains.
  exact congrArg (fun s : R => s ⊗ₜ[ℤ] _) (by rw [mul_one, mul_one])

/-- `SymplecticGeometry.CircleMFSet.intChainsCrossMFSet_assoc` on an iterated tensor product of
chains. -/
private theorem intChainsCrossMFSet_assoc_tmul_tmul (hX' : ∀ (c : Circle) (x : X'), c • x = x)
    (hX'' : ∀ (c : Circle) (x : X''), c • x = x) {p q r m k n : ℕ} (hm : p + q = m)
    (hn : m + r = n) (hk : q + r = k) (hn' : p + k = n) (a : (Y.equivariantFamily X).intChains p)
    (b : (M.cellMapFamily X').intChains q) (c : (M'.cellMapFamily X'').intChains r) :
    MFSet.Family.intChainsMap ((Y.prodMFSet (M.prod M')).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl) n
        (intChainsPushforward (X := (X × X') × X'') (prodMFSetAssoc Y M M').hom n
          (intChainsCrossMFSet (Y.prodMFSet M) M' (X × X') X'' hX'' m r n hn
            (intChainsCrossMFSet Y M X X' hX' p q m hm (a ⊗ₜ b) ⊗ₜ c))) =
      intChainsCrossMFSet Y (M.prod M') X (X' × X'') (fun c x => Prod.ext (hX' c x.1) (hX'' c x.2))
        p k n hn' (a ⊗ₜ MFSet.intChainsCross M M' X' X'' q r k hk (b ⊗ₜ c)) := by
  have key := LinearMap.congr_fun (intChainsCrossMFSet_assoc hX' hX'' hm hn hk hn') ((a ⊗ₜ b) ⊗ₜ c)
  simpa only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.assoc_tmul, LinearMap.lTensor_tmul] using key

/-- **Associativity of the cross product** of equivariant chains with chains of two MF-sets over
a commutative ring `R`, in each tridegree: the base change of
`SymplecticGeometry.CircleMFSet.intChainsCrossMFSet_assoc`. -/
theorem chainsCrossMFSet_assoc (hX' : ∀ (c : Circle) (x : X'), c • x = x)
    (hX'' : ∀ (c : Circle) (x : X''), c • x = x) {p q r m k n : ℕ} (hm : p + q = m)
    (hn : m + r = n) (hk : q + r = k) (hn' : p + k = n) :
    ((MFSet.Family.chainsMap R ((Y.prodMFSet (M.prod M')).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl)).f n).hom ∘ₗ
        ((chainsPushforward ((X × X') × X'') R (prodMFSetAssoc Y M M').hom).f n).hom ∘ₗ
          chainsCrossMFSet (Y.prodMFSet M) M' (X × X') X'' R hX'' m r n hn ∘ₗ
            (chainsCrossMFSet Y M X X' R hX' p q m hm).rTensor ((M'.chains X'' R).X r) =
      chainsCrossMFSet Y (M.prod M') X (X' × X'') R
          (fun c x => Prod.ext (hX' c x.1) (hX'' c x.2)) p k n hn' ∘ₗ
        (MFSet.chainsCross M M' X' X'' R q r k hk).lTensor ((Y.chains X R).X p) ∘ₗ
          (TensorProduct.assoc R _ _ _).toLinearMap := by
  -- Linear maps out of the iterated tensor product over `R` are determined on the elements
  -- `((1 ⊗ a) ⊗ (1 ⊗ b)) ⊗ (s ⊗ c)`, and then on `s = 1` by `R`-linearity.
  refine TensorProduct.ext (MFSet.Family.chains_tensor_hom_ext fun a b =>
    LinearMap.ext fun y => ?_)
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' => rw [map_add, map_add, hy, hy']
  | tmul s c =>
    rw [← mul_one s, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul]
    refine congrArg (s • ·) ?_
    simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
      LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul]
    rw [chainsMap_chainsPushforward_chainsCrossMFSet_chainsCrossMFSet_tmul,
      intChainsCrossMFSet_assoc_tmul_tmul hX' hX'' hm hn hk hn', MFSet.chainsCross_tmul_tmul]
    -- The outer cross product is rewritten by an instance stated here, and the coefficients are
    -- compared as in `chainsMap_chainsPushforward_chainsCrossMFSet_chainsCrossMFSet_tmul`.
    rw [chainsCrossMFSet_tmul_tmul (fun c x => Prod.ext (hX' c x.1) (hX'' c x.2)) hn' (1 : R)
      (1 * 1 : R) a (MFSet.intChainsCross M M' X' X'' q r k hk (b ⊗ₜ c))]
    exact congrArg (fun s : R => s ⊗ₜ[ℤ] _) (by rw [mul_one, mul_one])

section Complex

/-! As for `SymplecticGeometry.CircleMFSet.chainsProdMFSet`, the circle MF-set and the MF-sets
have indices in `Type` and the spaces are in `Type`. -/

variable {Y : CircleMFSet.{0}} {M M' : MFSet.{0}} {X : Type} [TopologicalSpace X]
  [MulAction Circle X] {X' : Type} [TopologicalSpace X'] [MulAction Circle X'] {X'' : Type}
  [TopologicalSpace X''] [MulAction Circle X''] {R : Type t} [CommRing R]

variable (Y M M' X X' X'' R) in
open HomologicalComplex in
/-- **Associativity of the cross product** of complexes of equivariant chains with chains of two
MF-sets over `R`, with no homotopy: the cross product of the chains of `Y`, `M` and `M'` taken
first on the first two factors, then pushed forward along the associator `prodMFSetAssoc Y M M'`
and the associator `Homeomorph.prodAssoc` of spaces, is the cross product with the cross product
`SymplecticGeometry.MFSet.chainsProd` of the chains of `M` and `M'`, after the associator of the
tensor product of complexes [Pardon2016, §8.7]. -/
@[reassoc]
theorem chainsProdMFSet_assoc (hX' : ∀ (c : Circle) (x : X'), c • x = x)
    (hX'' : ∀ (c : Circle) (x : X''), c • x = x) :
    (chainsProdMFSet Y M X X' R hX' ▷ M'.chains X'' R) ≫
        chainsProdMFSet (Y.prodMFSet M) M' (X × X') X'' R hX'' ≫
          chainsPushforward ((X × X') × X'') R (prodMFSetAssoc Y M M').hom ≫
            MFSet.Family.chainsMap R ((Y.prodMFSet (M.prod M')).equivariantFamilyMap
              (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl) =
      (α_ _ _ _).hom ≫ (Y.chains X R ◁ MFSet.chainsProd M M' X' X'' R) ≫
        chainsProdMFSet Y (M.prod M') X (X' × X'') R
          (fun c x => Prod.ext (hX' c x.1) (hX'' c x.2)) := by
  ext n : 1
  refine mapBifunctor₁₂.hom_ext fun p q r h => ?_
  have h' : p + q + r = n := h
  rw [mapBifunctor₁₂.ι_eq_whiskerRight _ _ _ p q r (p + q) n rfl h']
  simp only [comp_f, Category.assoc, ι_whiskerRight_assoc, ιTensorObj_chainsProdMFSet_f_assoc]
  rw [ι_ι_associator_hom_assoc (Y.chains X R) (M.chains X' R) (M'.chains X'' R) p q r (p + q)
      (q + r) n rfl rfl h' (by omega),
    ι_whiskerLeft_assoc, ← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc]
  rw [ιTensorObj_chainsProdMFSet_f, MFSet.ιTensorObj_chainsProd_f, ιTensorObj_chainsProdMFSet_f]
  refine ModuleCat.hom_ext ?_
  simp only [ModuleCat.hom_comp, ModuleCat.hom_whiskerRight, ModuleCat.hom_whiskerLeft,
    ModuleCat.hom_hom_associator, ModuleCat.hom_ofHom, LinearMap.comp_assoc]
  exact chainsCrossMFSet_assoc hX' hX'' rfl h' rfl (by omega)

end Complex

end Ring

end CircleMFSet

end SymplecticGeometry

end
