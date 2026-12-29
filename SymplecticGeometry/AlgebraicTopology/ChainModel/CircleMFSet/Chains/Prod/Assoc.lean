/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Prod.Cross
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prod.Assoc
public import SymplecticGeometry.Algebra.Homology.Monoidal.Truncate
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.CircleProdAssoc
import TauCeti.Algebra.Homology.Monoidal.Summand

/-!
# Associativity of the product of equivariant chains

Let `Y`, `Y'` and `Y''` be circle MF-sets and `X`, `X'`, `X''` spaces with actions of `Circle`.
A generator `g` of the equivariant chains of `Y` on `X`, a generator `g'` of those of `Y'` on `X'`
and a generator `g''` of those of `Y''` on `X''` can be multiplied in two ways by
`SymplecticGeometry.CircleMFSet.EquivariantFamily.prod`: as `(g × g') × g''`, a generator of
`(Y.prod Y').prod Y''` on `(X × X') × X''`, and as `g × (g' × g'')`, a generator of
`Y.prod (Y'.prod Y'')` on `X × (X' × X'')`. Both have degree `p + q + r + 2` for generators of
degrees `p`, `q` and `r`, since each product adds a circle coordinate to the base cell.

The two agree once the first is pushed forward along the associator
`SymplecticGeometry.CircleMFSet.prodAssoc` of circle MF-sets and along the associator
`Homeomorph.prodAssoc` of the spaces
(`SymplecticGeometry.CircleMFSet.EquivariantFamily.map_pushforward_prodAssoc_prod`). At the index
of the generators, the isomorphism of total cells of the associator sends a point
`(n, n', u, n'', v, w)` to `(n, (n', n'', v), v + u, w)`
(`SymplecticGeometry.CircleMFSet.totalIso_cellHom_prodAssoc_hom_apply`). Evaluating the products on
explicit points (`SymplecticGeometry.CircleMFSet.EquivariantFamily.prod_val_map_apply_mk`), both
evaluate `g`, `g'` and `g''` at `(n, u + v + w)`, `(n', v + w)` and `(n'', w)`, as
`SymplecticGeometry.CircleCell.prodAssoc_totalIso_comp_prodTotalIso_apply` states for the
isomorphisms `SymplecticGeometry.CircleCell.prodTotalIso` of the circle cells.

This is the step on generators of the associativity of the product of equivariant chains of
Pardon [Pardon2016, §8.7]. The proof follows that of
`SymplecticGeometry.CircleMFSet.EquivariantFamily.map_pushforward_prodMFSetAssoc_prodMFSet`, the
same statement for a circle MF-set and two MF-sets.

For chains, the summand of a product of generators carries the product orientation, with the
orientation `w` of the model circle last. The transport of orientations along the isomorphism of
base cells of the associator, `SymplecticGeometry.CircleCell.prodAssocBaseIso`, moves the circle
coordinate of `g × g'` past the factor of `g''` and its circle, of dimension `r + 1`
(`SymplecticGeometry.CircleCell.orientationEquiv_prodAssocBaseIso_orientationProd_tmul`). So the
product of equivariant chains `SymplecticGeometry.CircleMFSet.intChainsCross w` is associative in
each tridegree, with no homotopy, after these associators and the associator of tensor products,
up to the sign `(-1) ^ (r + 1)`; over a commutative ring `R` the same holds for
`SymplecticGeometry.CircleMFSet.chainsCross w` by base change. These proofs follow those of
`SymplecticGeometry.CircleMFSet.intChainsCrossMFSet_assoc` and
`SymplecticGeometry.CircleMFSet.chainsCrossMFSet_assoc` in
`CircleMFSet/Chains/ProdMFSet/Assoc.lean`.

For the complexes over `R`, the product `SymplecticGeometry.CircleMFSet.chainsProd w` lands in the
truncation `ChainComplex.truncate` of the chains of the product, so its two iterates land in the
double truncation, and each composes a product with a truncated factor through a comparison into the
truncation of a tensor product: `ChainComplex.tensorTruncateDescLeft`, with the sign `(-1) ^ r` on
the summand of degree `r` of the unshifted factor, and `ChainComplex.tensorTruncateDescRight`,
with no sign. These comparisons need the product in degree `0` to be killed by the differential
that the truncation forgets (`SymplecticGeometry.CircleMFSet.chainsProd_f_zero_comp_d`). With them
the signs of the tridegrees, `(-1) ^ r` from the comparison and `(-1) ^ (r + 1)` from
`SymplecticGeometry.CircleMFSet.chainsCross_assoc`, multiply to `-1` in every tridegree, so the
two iterates differ by the sign `-1` as morphisms of complexes
(`SymplecticGeometry.CircleMFSet.chainsProd_assoc`). The reduction to the summands of degrees
`(p, q, r)` follows that of `SymplecticGeometry.CircleMFSet.chainsProdMFSet_assoc` and of
`SymplecticGeometry.MFSet.chainsProd_assoc`, which is adapted from Tau Ceti's
`truncLE'TensorHom_assoc` (`TauCeti/Algebra/Homology/Monoidal/TruncLE.lean`).

## Main results

* `SymplecticGeometry.CircleMFSet.EquivariantFamily.map_pushforward_prodAssoc_prod`: the image of
  the iterated product of generators `(g × g') × g''` under the associators is `g × (g' × g'')`.
* `SymplecticGeometry.CircleMFSet.orientationEquiv_prodBaseAssoc_hom_iso_orientationProd_tmul`: the
  transport of product orientations along the isomorphisms of cells of `prodBaseAssoc`.
* `SymplecticGeometry.CircleMFSet.intChainsCross_assoc`: associativity over `ℤ` in each tridegree,
  with the sign `(-1) ^ (r + 1)`.
* `SymplecticGeometry.CircleMFSet.chainsCross_assoc`: the same over a commutative ring `R`.
* `SymplecticGeometry.CircleMFSet.chainsProd_f_zero_comp_d`: the product of complexes in degree
  `0` is killed by the differential of degree `1` of the chains of the product.
* `SymplecticGeometry.CircleMFSet.chainsProd_assoc`: associativity of the product of complexes of
  equivariant chains over `R`, up to the sign `-1`, through the comparisons with the
  truncations.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

universe v v' v'' w w' w''

namespace CircleMFSet

variable {Y : CircleMFSet.{v}} {Y' : CircleMFSet.{v'}} {Y'' : CircleMFSet.{v''}}
  {X : Type w} [TopologicalSpace X] [MulAction Circle X] {X' : Type w'} [TopologicalSpace X']
  [MulAction Circle X'] {X'' : Type w''} [TopologicalSpace X''] [MulAction Circle X'']

namespace EquivariantFamily

/-- The image of the iterated product of generators
`EquivariantFamily.prod (EquivariantFamily.prod g g') g''` under the associator
`prodAssoc Y Y' Y''` of circle MF-sets and the associator `Homeomorph.prodAssoc` of spaces is the
product `EquivariantFamily.prod g (EquivariantFamily.prod g' g'')`, for generators `g`, `g'`, `g''`
of degrees `p`, `q`, `r`; both have degree `p + q + r + 2`. -/
theorem map_pushforward_prodAssoc_prod {p q r m k n : ℕ} (hm : p + q + 1 = m)
    (hn : m + r + 1 = n) (hk : q + r + 1 = k) (hn' : p + k + 1 = n)
    (g : (Y.equivariantFamily X).Generator p) (g' : (Y'.equivariantFamily X').Generator q)
    (g'' : (Y''.equivariantFamily X'').Generator r) :
    (pushforward (prodAssoc Y Y' Y'').hom ((prod ((prod g g').cast hm) g'').cast hn)).map
      ((Y.prod (Y'.prod Y'')).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl) =
      (prod g ((prod g' g'').cast hk)).cast hn' := by
  refine MFSet.Family.Generator.ext rfl ((EquivariantCellMap.cast_eq_iff rfl _ _).mpr fun x => ?_)
  rw [eqToHom_refl, CategoryTheory.id_apply]
  obtain ⟨⟨⟨a, ⟨⟨b, c⟩, v⟩⟩, s⟩, w⟩ := x
  rw [MFSet.Family.Generator.map_val, equivariantFamilyMap_app,
    EquivariantCellMap.postcomp_map_apply]
  -- The point `((a, ((b, c), v)), s, w)` is the image of `((((a, b), s - v), c), v, w)` under the
  -- isomorphism of total cells of the associator (`totalIso_cellHom_prodAssoc_hom_apply`).
  have hx := totalIso_cellHom_prodAssoc_hom_apply Y Y' Y'' g.idx g'.idx g''.idx a b
    (HSub.hSub (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) s v) c v w
  rw [add_sub_cancel] at hx
  refine (congrArg (fun z => ((Homeomorph.prodAssoc X X' X'') z.1, z.2))
    ((congrArg (EquivariantCellMap.map (X := (X × X') × X'') (pushforward
      (prodAssoc Y Y' Y'').hom ((prod ((prod g g').cast hm) g'').cast hn)).val) hx.symm).trans
        (pushforward_val_map_totalIso_apply _ _ _))).trans ?_
  simp only [prodAssoc_hom_spaceMap, MFSet.Family.Generator.cast_val]
  rw [prod_val_map_apply_mk ((prod g g').cast hm) g'' ((a, b), _) c v w,
    MFSet.Family.Generator.cast_val, prod_val_map_apply_mk g g' a b _ _]
  refine Eq.trans ?_ (prod_val_map_apply_mk g ((prod g' g'').cast hk) a ((b, c), v) s w).symm
  rw [MFSet.Family.Generator.cast_val, prod_val_map_apply_mk g' g'' b c v w]
  rw [← add_assoc, sub_add_cancel]
  simp only [Prod.map_fst, Prod.map_snd, id_eq, Homeomorph.coe_toContinuousMap,
    ← Homeomorph.coe_toEquiv, Homeomorph.prodAssoc_toEquiv, Equiv.prodAssoc_apply]
  -- `simp` leaves `Equiv.prodAssoc_apply` unapplied at the points of the spaces of the circle
  -- cells; it is applied as a term.
  exact congrArg (Prod.mk _) (Equiv.prodAssoc_apply _ _ _ _)

end EquivariantFamily

/-! ### Orientations along the associator -/

/-- The transport of orientations along the isomorphism of cells of `prodBaseAssoc Y Y' Y''` at
`((i, i'), i'')` sends the product orientation `(((z ⊗ z') ⊗ w) ⊗ z'') ⊗ w'` to
`(-1) ^ (d + 1)` times `(z ⊗ ((z' ⊗ z'') ⊗ w')) ⊗ w`, where `d` is the dimension of the cell of
`i''`. That isomorphism is `CircleCell.prodAssocBaseIso` of the circle cells of `i`, `i'` and
`i''`. -/
theorem orientationEquiv_prodBaseAssoc_hom_iso_orientationProd_tmul (i : Y.base.ι)
    (i' : Y'.base.ι) (i'' : Y''.base.ι) (z : (Y.base.cell i).orientation ⊤)
    (z' : (Y'.base.cell i').orientation ⊤) (z'' : (Y''.base.cell i'').orientation ⊤)
    (w w' : PLCell.circle.orientation ⊤) :
    PLCell.Iso.orientationEquiv ((prodBaseAssoc Y Y' Y'').hom.iso ((i, i'), i''))
        (CircleCell.prodAssocBaseIso_idxIso_apply_mk (Y.circleCell i) (Y'.circleCell i')
          (Y''.circleCell i'') ⊤ ⊤ ⊤ ⊤ ⊤)
        (((((Y.base.cell i).prod (Y'.base.cell i')).prod PLCell.circle).prod
            (Y''.base.cell i'')).orientationProd PLCell.circle ⊤ ⊤
          ((((Y.base.cell i).prod (Y'.base.cell i')).prod PLCell.circle).orientationProd
            (Y''.base.cell i'') ⊤ ⊤
            (((Y.base.cell i).prod (Y'.base.cell i')).orientationProd PLCell.circle ⊤ ⊤
              ((Y.base.cell i).orientationProd (Y'.base.cell i') ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w) ⊗ₜ z'') ⊗ₜ
            w')) =
      (-1 : ℤ) ^ ((Y''.base.cell i'').dim ⊤ + 1) •
        ((Y.base.cell i).prod (((Y'.base.cell i').prod (Y''.base.cell i'')).prod
            PLCell.circle)).orientationProd PLCell.circle ⊤ ⊤
          ((Y.base.cell i).orientationProd (((Y'.base.cell i').prod (Y''.base.cell i'')).prod
              PLCell.circle) ⊤ ⊤
            (z ⊗ₜ ((Y'.base.cell i').prod (Y''.base.cell i'')).orientationProd PLCell.circle ⊤ ⊤
              ((Y'.base.cell i').orientationProd (Y''.base.cell i'') ⊤ ⊤ (z' ⊗ₜ z'') ⊗ₜ w')) ⊗ₜ
            w) :=
  -- The isomorphism of cells is `CircleCell.prodAssocBaseIso` of the circle cells
  -- (`prodBaseAssoc_hom_iso`), whose base cells are those of `Y`, `Y'` and `Y''`.
  CircleCell.orientationEquiv_prodAssocBaseIso_orientationProd_tmul (Y.circleCell i)
    (Y'.circleCell i') (Y''.circleCell i'') ⊤ ⊤ ⊤ z z' z'' w w'

/-! ### Associativity over `ℤ` -/

/-- The step of `SymplecticGeometry.CircleMFSet.intChainsCross_assoc` on the summands of three
generators. -/
private theorem intChainsMap_intChainsPushforward_intChainsCross_intChainsLof
    (w : PLCell.circle.orientation ⊤) {p q r m k n : ℕ} (hm : p + q = m) (hn : m + r = n)
    (hk : q + r = k) (hn' : p + k = n) (g : (Y.equivariantFamily X).Generator p)
    (z : (Y.base.cell g.idx).orientation ⊤) (g' : (Y'.equivariantFamily X').Generator q)
    (z' : (Y'.base.cell g'.idx).orientation ⊤) (g'' : (Y''.equivariantFamily X'').Generator r)
    (z'' : (Y''.base.cell g''.idx).orientation ⊤) :
    MFSet.Family.intChainsMap ((Y.prod (Y'.prod Y'')).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl) (n + 1 + 1)
        (intChainsPushforward (X := (X × X') × X'') (prodAssoc Y Y' Y'').hom (n + 1 + 1)
          (intChainsCross (Y.prod Y') Y'' (X × X') X'' w (m + 1) r (n + 1)
            ((Nat.add_right_comm m 1 r).trans (congrArg (· + 1) hn))
            (intChainsCross Y Y' X X' w p q m hm
                ((Y.equivariantFamily X).intChainsLof g z ⊗ₜ
                  (Y'.equivariantFamily X').intChainsLof g' z') ⊗ₜ
              (Y''.equivariantFamily X'').intChainsLof g'' z''))) =
      (-1 : ℤ) ^ (r + 1) •
        intChainsCross Y (Y'.prod Y'') X (X' × X'') w p (k + 1) (n + 1)
          ((Nat.add_assoc p k 1).symm.trans (congrArg (· + 1) hn'))
          ((Y.equivariantFamily X).intChainsLof g z ⊗ₜ
            intChainsCross Y' Y'' X' X'' w q r k hk
              ((Y'.equivariantFamily X').intChainsLof g' z' ⊗ₜ
                (Y''.equivariantFamily X'').intChainsLof g'' z'')) := by
  rw [intChainsCross_tmul w hm g g' z z', intChainsCross_tmul w hk g' g'' z' z'']
  -- The outer products are rewritten by instances stated here, as `rw` cannot unify the
  -- orientation of `intChainsCross_tmul` with a product orientation.
  rw [intChainsCross_tmul w ((Nat.add_right_comm m 1 r).trans (congrArg (· + 1) hn))
      ((EquivariantFamily.prod g g').cast (congrArg (fun k : ℕ => k + 1) hm)) g''
      (((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).orientationProd PLCell.circle ⊤ ⊤
        ((Y.base.cell g.idx).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w)) z'',
    intChainsCross_tmul w ((Nat.add_assoc p k 1).symm.trans (congrArg (· + 1) hn')) g
      ((EquivariantFamily.prod g' g'').cast (congrArg (fun k : ℕ => k + 1) hk)) z
      (((Y'.base.cell g'.idx).prod (Y''.base.cell g''.idx)).orientationProd PLCell.circle ⊤ ⊤
        ((Y'.base.cell g'.idx).orientationProd (Y''.base.cell g''.idx) ⊤ ⊤ (z' ⊗ₜ z'') ⊗ₜ w))]
  refine (congrArg (MFSet.Family.intChainsMap _ (n + 1 + 1))
    (intChainsPushforward_intChainsLof _ _ _)).trans
    ((MFSet.Family.intChainsMap_intChainsLof _ _ _).trans
      (Eq.trans ?_ (map_zsmul _ _ _)))
  refine MFSet.Family.intChainsLof_congr
    (EquivariantFamily.map_pushforward_prodAssoc_prod _ _ _ _ g g' g'') (heq_of_eq ?_)
  -- At the index of the generators, the isomorphism of base cells of the associator is that of
  -- `prodBaseAssoc`, whose transport of orientations gives the sign `(-1) ^ (r + 1)`. The
  -- morphism of bases of `prodAssoc` is `prodBaseAssoc` by definition (`prodAssoc_hom_base`),
  -- which `rw` cannot use here since the target cell of `iso` depends on it.
  have he : (Hom.base (prodAssoc Y Y' Y'').hom).iso ((g.idx, g'.idx), g''.idx) =
      (prodBaseAssoc Y Y' Y'').hom.iso ((g.idx, g'.idx), g''.idx) :=
    (rfl)
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr he _
    (CircleCell.prodAssocBaseIso_idxIso_apply_mk (Y.circleCell g.idx) (Y'.circleCell g'.idx)
      (Y''.circleCell g''.idx) ⊤ ⊤ ⊤ ⊤ ⊤)) _).trans
    ((orientationEquiv_prodBaseAssoc_hom_iso_orientationProd_tmul g.idx g'.idx g''.idx z z' z''
      w w).trans ?_)
  -- The dimension of the cell of `g''` is `r`; the orientations depend on the cell, so the sign is
  -- rewritten on its own.
  exact congrArg (fun d : ℕ => (-1 : ℤ) ^ (d + 1) • _) g''.dim_top

/-- **Associativity of the product of equivariant chains** over `ℤ`, in each tridegree: for chains
of degrees `p`, `q` and `r` and an orientation `w` of the model circle, the product
`intChainsCross w` taken first on the first two factors, in degree `n + 1 + 1` of
`(Y.prod Y').prod Y''`, then pushed forward along the associator `prodAssoc Y Y' Y''` of circle
MF-sets and mapped along the associator `Homeomorph.prodAssoc` of spaces, is `(-1) ^ (r + 1)`
times the product with the product of the last two factors, after the associator of tensor
products. -/
theorem intChainsCross_assoc (w : PLCell.circle.orientation ⊤) {p q r m k n : ℕ}
    (hm : p + q = m) (hn : m + r = n) (hk : q + r = k) (hn' : p + k = n) :
    MFSet.Family.intChainsMap ((Y.prod (Y'.prod Y'')).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl) (n + 1 + 1) ∘ₗ
        intChainsPushforward (X := (X × X') × X'') (prodAssoc Y Y' Y'').hom (n + 1 + 1) ∘ₗ
          intChainsCross (Y.prod Y') Y'' (X × X') X'' w (m + 1) r (n + 1)
            ((Nat.add_right_comm m 1 r).trans (congrArg (· + 1) hn)) ∘ₗ
            (intChainsCross Y Y' X X' w p q m hm).rTensor
              ((Y''.equivariantFamily X'').intChains r) =
      (-1 : ℤ) ^ (r + 1) •
        intChainsCross Y (Y'.prod Y'') X (X' × X'') w p (k + 1) (n + 1)
            ((Nat.add_assoc p k 1).symm.trans (congrArg (· + 1) hn')) ∘ₗ
          (intChainsCross Y' Y'' X' X'' w q r k hk).lTensor
            ((Y.equivariantFamily X).intChains p) ∘ₗ
            (TensorProduct.assoc ℤ _ _ _).toLinearMap := by
  -- Linear maps out of the iterated tensor product are determined on the summands of generators.
  refine MFSet.Family.intChains_tensor_tensor_hom_ext fun g z g' z' g'' z'' => ?_
  -- Both sides are those of the step on generators, up to unfolding the composites and the maps
  -- on tensor products, which `rw` and `simp` reach only slowly in these types.
  exact intChainsMap_intChainsPushforward_intChainsCross_intChainsLof w hm hn hk hn' g z g' z'
    g'' z''

/-! ### Associativity over a commutative ring -/

section Ring

universe t

variable {R : Type t} [CommRing R]

/-- `SymplecticGeometry.CircleMFSet.intChainsCross_assoc` on an iterated tensor product of
chains. -/
private theorem intChainsCross_assoc_tmul_tmul (w : PLCell.circle.orientation ⊤)
    {p q r m k n : ℕ} (hm : p + q = m) (hn : m + r = n) (hk : q + r = k) (hn' : p + k = n)
    (a : (Y.equivariantFamily X).intChains p) (b : (Y'.equivariantFamily X').intChains q)
    (c : (Y''.equivariantFamily X'').intChains r) :
    MFSet.Family.intChainsMap ((Y.prod (Y'.prod Y'')).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl) (n + 1 + 1)
        (intChainsPushforward (X := (X × X') × X'') (prodAssoc Y Y' Y'').hom (n + 1 + 1)
          (intChainsCross (Y.prod Y') Y'' (X × X') X'' w (m + 1) r (n + 1)
            ((Nat.add_right_comm m 1 r).trans (congrArg (· + 1) hn))
            (intChainsCross Y Y' X X' w p q m hm (a ⊗ₜ b) ⊗ₜ c))) =
      (-1 : ℤ) ^ (r + 1) •
        intChainsCross Y (Y'.prod Y'') X (X' × X'') w p (k + 1) (n + 1)
            ((Nat.add_assoc p k 1).symm.trans (congrArg (· + 1) hn'))
          (a ⊗ₜ intChainsCross Y' Y'' X' X'' w q r k hk (b ⊗ₜ c)) := by
  have key := LinearMap.congr_fun (intChainsCross_assoc w hm hn hk hn') ((a ⊗ₜ b) ⊗ₜ c)
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.rTensor_tmul,
    LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul] using key

/-- The left side of `SymplecticGeometry.CircleMFSet.chainsCross_assoc` on
`((1 ⊗ a) ⊗ (1 ⊗ b)) ⊗ (1 ⊗ c)`: `1` tensored with the left side of
`SymplecticGeometry.CircleMFSet.intChainsCross_assoc` on `(a ⊗ b) ⊗ c`. -/
private theorem chainsMap_chainsPushforward_chainsCross_chainsCross_tmul
    (w : PLCell.circle.orientation ⊤) {p q r m n : ℕ} (hm : p + q = m) (hn : m + r = n)
    (a : (Y.equivariantFamily X).intChains p) (b : (Y'.equivariantFamily X').intChains q)
    (c : (Y''.equivariantFamily X'').intChains r) :
    ((MFSet.Family.chainsMap R ((Y.prod (Y'.prod Y'')).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl)).f (n + 1 + 1)).hom
        (((chainsPushforward ((X × X') × X'') R (prodAssoc Y Y' Y'').hom).f (n + 1 + 1)).hom
          (chainsCross (Y.prod Y') Y'' (X × X') X'' R w (m + 1) r (n + 1)
            ((Nat.add_right_comm m 1 r).trans (congrArg (· + 1) hn))
            (chainsCross Y Y' X X' R w p q m hm ((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b)) ⊗ₜ (1 ⊗ₜ c)))) =
      1 ⊗ₜ MFSet.Family.intChainsMap ((Y.prod (Y'.prod Y'')).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl) (n + 1 + 1)
          (intChainsPushforward (X := (X × X') × X'') (prodAssoc Y Y' Y'').hom (n + 1 + 1)
            (intChainsCross (Y.prod Y') Y'' (X × X') X'' w (m + 1) r (n + 1)
              ((Nat.add_right_comm m 1 r).trans (congrArg (· + 1) hn))
              (intChainsCross Y Y' X X' w p q m hm (a ⊗ₜ b) ⊗ₜ c))) := by
  conv_lhs => rw [chainsCross_tmul_tmul]
  conv_lhs => rw [chainsCross_tmul_tmul]
  conv_lhs => rw [chainsPushforward_f_apply, LinearMap.baseChange_tmul]
  refine (MFSet.Family.chainsMap_f_apply ((Y.prod (Y'.prod Y'')).equivariantFamilyMap
    (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl) (n + 1 + 1) _).trans ?_
  rw [LinearMap.baseChange_tmul]
  -- The two sides are compared through their coefficients `(1 * 1) * 1` and `1`, since closing the
  -- goal by `rfl` after rewriting them unfolds the types of the chains.
  exact congrArg (fun s : R => s ⊗ₜ[ℤ] _) (by rw [mul_one, mul_one])

/-- The step of `SymplecticGeometry.CircleMFSet.chainsCross_assoc` on
`((1 ⊗ a) ⊗ (1 ⊗ b)) ⊗ (1 ⊗ c)`: the base change of
`SymplecticGeometry.CircleMFSet.intChainsCross_assoc` on `(a ⊗ b) ⊗ c`. -/
private theorem chainsCross_assoc_tmul (w : PLCell.circle.orientation ⊤) {p q r m k n : ℕ}
    (hm : p + q = m) (hn : m + r = n) (hk : q + r = k) (hn' : p + k = n)
    (a : (Y.equivariantFamily X).intChains p)
    (b : (Y'.equivariantFamily X').intChains q) (c : (Y''.equivariantFamily X'').intChains r) :
    ((MFSet.Family.chainsMap R ((Y.prod (Y'.prod Y'')).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl)).f (n + 1 + 1)).hom
        (((chainsPushforward ((X × X') × X'') R (prodAssoc Y Y' Y'').hom).f (n + 1 + 1)).hom
          (chainsCross (Y.prod Y') Y'' (X × X') X'' R w (m + 1) r (n + 1)
            ((Nat.add_right_comm m 1 r).trans (congrArg (· + 1) hn))
            (chainsCross Y Y' X X' R w p q m hm ((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b)) ⊗ₜ (1 ⊗ₜ c)))) =
      (-1 : ℤ) ^ (r + 1) •
        chainsCross Y (Y'.prod Y'') X (X' × X'') R w p (k + 1) (n + 1)
          ((Nat.add_assoc p k 1).symm.trans (congrArg (· + 1) hn'))
          ((1 ⊗ₜ a) ⊗ₜ chainsCross Y' Y'' X' X'' R w q r k hk ((1 ⊗ₜ b) ⊗ₜ (1 ⊗ₜ c))) := by
  rw [chainsMap_chainsPushforward_chainsCross_chainsCross_tmul w hm hn a b c,
    intChainsCross_assoc_tmul_tmul w hm hn hk hn' a b c, TensorProduct.tmul_smul]
  conv_rhs => rw [chainsCross_tmul_tmul]
  conv_rhs => rw [chainsCross_tmul_tmul]
  -- The coefficients `1` and `1 * (1 * 1)` are compared on their own, as above.
  exact congrArg (fun s : R => (-1 : ℤ) ^ (r + 1) • s ⊗ₜ[ℤ] _) (by rw [mul_one, mul_one])

/-- **Associativity of the product of equivariant chains** over a commutative ring `R`, in each
tridegree: the base change of `SymplecticGeometry.CircleMFSet.intChainsCross_assoc`, with the same
sign `(-1) ^ (r + 1)`. -/
theorem chainsCross_assoc (w : PLCell.circle.orientation ⊤) {p q r m k n : ℕ}
    (hm : p + q = m) (hn : m + r = n) (hk : q + r = k) (hn' : p + k = n) :
    ((MFSet.Family.chainsMap R ((Y.prod (Y'.prod Y'')).equivariantFamilyMap
        (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl)).f (n + 1 + 1)).hom ∘ₗ
        ((chainsPushforward ((X × X') × X'') R (prodAssoc Y Y' Y'').hom).f (n + 1 + 1)).hom ∘ₗ
          chainsCross (Y.prod Y') Y'' (X × X') X'' R w (m + 1) r (n + 1)
            ((Nat.add_right_comm m 1 r).trans (congrArg (· + 1) hn)) ∘ₗ
            (chainsCross Y Y' X X' R w p q m hm).rTensor ((Y''.chains X'' R).X r) =
      (-1 : ℤ) ^ (r + 1) •
        chainsCross Y (Y'.prod Y'') X (X' × X'') R w p (k + 1) (n + 1)
            ((Nat.add_assoc p k 1).symm.trans (congrArg (· + 1) hn')) ∘ₗ
          (chainsCross Y' Y'' X' X'' R w q r k hk).lTensor ((Y.chains X R).X p) ∘ₗ
            (TensorProduct.assoc R _ _ _).toLinearMap := by
  -- Linear maps out of the iterated tensor product over `R` are determined on the elements
  -- `((1 ⊗ a) ⊗ (1 ⊗ b)) ⊗ (1 ⊗ c)`, where both sides are those of the step on these elements, up
  -- to unfolding the composites and the maps on tensor products.
  refine MFSet.Family.chains_tensor_tensor_hom_ext fun a b c => ?_
  exact chainsCross_assoc_tmul w hm hn hk hn' a b c

end Ring

/-! ### Associativity of the product of complexes over a commutative ring -/

section Complex

universe t

variable {Y Y' Y'' : CircleMFSet.{0}} {X X' X'' : Type} [TopologicalSpace X] [MulAction Circle X]
  [TopologicalSpace X'] [MulAction Circle X'] [TopologicalSpace X''] [MulAction Circle X'']
  {R : Type t} [CommRing R]

open HomologicalComplex MonoidalCategory

variable (Y Y' X X' R) in
/-- The product of complexes of equivariant chains in degree `0`, read in the chains of degree `1`
of `Y.prod Y'`, is killed by the differential `d 1 0` of these chains, which the truncation
forgets: the product of chains of degree `0` is the shift of a chain along the circle, whose
differential vanishes (`SymplecticGeometry.MFSet.Family.chains_d_comp_chainsCircleShear_zero`). -/
theorem chainsProd_f_zero_comp_d (w : PLCell.circle.orientation ⊤) :
    (chainsProd Y Y' X X' R w).f 0 ≫ ((Y.prod Y').chains (X × X') R).d 1 0 = 0 := by
  refine mapBifunctor.hom_ext fun p q h => ?_
  obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by
    have h' : p + q = 0 := h
    omega
  rw [Limits.comp_zero, ιTensorObj_chainsProd_f_assoc]
  refine ModuleCat.hom_ext ?_
  rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_zero, chainsCross_def,
    ← LinearMap.comp_assoc, MFSet.Family.chains_d_comp_chainsCircleShear_zero,
    LinearMap.zero_comp]

variable (Y Y' Y'' X X' X'' R) in
/-- **Associativity of the product of complexes of equivariant chains** over a commutative ring
`R`, for an orientation `w` of the model circle, as an equation of morphisms of complexes into the
double truncation of the chains of `Y.prod (Y'.prod Y'')` on `X × (X' × X'')`. On the left, the
product of the first two factors, `chainsProd Y Y' X X' R w`, is followed by the product with the
third factor through `ChainComplex.tensorTruncateDescLeft`, which carries the sign `(-1) ^ r` on
the summand of degree `r` of the third factor, and by the associators `prodAssoc Y Y' Y''` of
circle MF-sets and `Homeomorph.prodAssoc` of spaces. On the right, the associator of tensor
products is followed by the product of the last two factors, through
`ChainComplex.tensorTruncateDescRight`, which carries no sign, and by the product with the first
factor. The two sides differ by the sign `-1`: in each tridegree `(p, q, r)`, the sign
`(-1) ^ r` of the comparison and the sign `(-1) ^ (r + 1)` of
`SymplecticGeometry.CircleMFSet.chainsCross_assoc` multiply to `-1`. -/
theorem chainsProd_assoc (w : PLCell.circle.orientation ⊤) :
    ChainComplex.tensorTruncateDescLeft (L := Y''.chains X'' R) (chainsProd Y Y' X X' R w)
        (chainsProd_f_zero_comp_d Y Y' X X' R w) ≫
      ChainComplex.truncate.map (chainsProd (Y.prod Y') Y'' (X × X') X'' R w) ≫
        ChainComplex.truncate.map (ChainComplex.truncate.map
          (chainsPushforward ((X × X') × X'') R (prodAssoc Y Y' Y'').hom ≫
            MFSet.Family.chainsMap R ((Y.prod (Y'.prod Y'')).equivariantFamilyMap
              (Homeomorph.prodAssoc X X' X'').toContinuousMap fun _ _ => by rfl))) =
      -((α_ (Y.chains X R) (Y'.chains X' R) (Y''.chains X'' R)).hom ≫
        ChainComplex.tensorTruncateDescRight (K := Y.chains X R) (chainsProd Y' Y'' X' X'' R w)
          (chainsProd_f_zero_comp_d Y' Y'' X' X'' R w) ≫
          ChainComplex.truncate.map (chainsProd Y (Y'.prod Y'') X (X' × X'') R w)) := by
  ext n : 1
  refine mapBifunctor₁₂.hom_ext fun p q r h => ?_
  have h' : p + q + r = n := h
  rw [mapBifunctor₁₂.ι_eq_whiskerRight _ _ _ p q r (p + q) n rfl h']
  simp only [comp_f, neg_f_apply, Preadditive.comp_neg, Category.assoc, ChainComplex.truncate_map_f]
  rw [ι_ι_associator_hom_assoc (Y.chains X R) (Y'.chains X' R) (Y''.chains X'' R) p q r (p + q)
      (q + r) n rfl rfl h' (by omega),
    ChainComplex.ιTensorObj_tensorTruncateDescLeft_f_assoc,
    ChainComplex.ιTensorObj_tensorTruncateDescRight_f_assoc, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, Category.assoc, ιTensorObj_chainsProd_f_assoc,
    ιTensorObj_chainsProd_f, ← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc,
    ιTensorObj_chainsProd_f, ιTensorObj_chainsProd_f]
  refine ModuleCat.hom_ext ?_
  simp only [ModuleCat.hom_comp, ModuleCat.hom_whiskerRight, ModuleCat.hom_whiskerLeft,
    ModuleCat.hom_hom_associator, ModuleCat.hom_ofHom, ModuleCat.hom_zsmul, ModuleCat.hom_neg,
    LinearMap.comp_assoc]
  rw [chainsCross_assoc w rfl h' rfl (by omega), smul_smul, ← pow_add,
    Odd.neg_one_pow ⟨r, by omega⟩, neg_one_smul]

end Complex

end CircleMFSet

end SymplecticGeometry

end
