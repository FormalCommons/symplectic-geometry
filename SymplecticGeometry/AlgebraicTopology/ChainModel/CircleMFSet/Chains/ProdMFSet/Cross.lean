/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Map
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ProdMFSet.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Pushforward
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Map
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Pushforward
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Prod

/-!
# The cross product of equivariant chains with chains of MF-sets

Let `Y` be a circle MF-set, `X` a space with an action of `Circle`, `M` an MF-set and `X'` a
space on which `Circle` acts trivially. The cross product of an equivariant chain of `Y` on `X`
with a chain of `M` on `X'` is an equivariant chain of `Y.prodMFSet M` on `X × X'`
[Pardon2016, §8.7]. On generators it is the product of generators
`SymplecticGeometry.CircleMFSet.EquivariantFamily.prodMFSet` of `ProdMFSet/Basic.lean`, at the
product orientation of the base cells.

That product of generators is the product under the pairing of families
`SymplecticGeometry.CircleMFSet.prodMFSetPairing`, so the cross products of this file are the
cross products of chains of families of `MFSet/Chains/Family/Prod.lean` under that pairing:

* over `ℤ`, in each bidegree, `SymplecticGeometry.CircleMFSet.intChainsCrossMFSet`; its Leibniz
  rules, with the Koszul sign `(-1) ^ (p + 1)` on chains of degrees `p + 1` and `q + 1`, and the
  cases where a factor has degree `0`, are the cases for this pairing of
  `SymplecticGeometry.MFSet.Family.Pairing.intDifferential_comp_intChainsCross` and its
  `_zero_left` and `_zero_right` variants;
* over a commutative ring `R`, in each bidegree, `SymplecticGeometry.CircleMFSet.chainsCrossMFSet`,
  the base change of the cross product over `ℤ`;
* over `R`, the morphism of complexes `SymplecticGeometry.CircleMFSet.chainsProdMFSet` from
  `Y.chains X R ⊗ M.chains X' R` (Mathlib's monoidal structure on `ChainComplex (ModuleCat R) ℕ`)
  to `(Y.prodMFSet M).chains (X × X') R`, as `SymplecticGeometry.MFSet.chainsProd` is for two
  MF-sets.

The cross product is natural in morphisms: for `f : Y ⟶ Z` of circle MF-sets and `g : M ⟶ M'` of
MF-sets, the image of a product of generators under `prodMFSetMap f g` is the product of their
images (`SymplecticGeometry.CircleMFSet.EquivariantFamily.pushforward_prodMFSetMap_prodMFSet`),
and the isomorphism of base cells of `prodMFSetMap f g` is the product of those of `f` and `g`, so
the transport of a product orientation is the product of the transports
(`PLCell.Iso.orientationEquiv_prod_orientationProd_tmul`). It is natural in maps of spaces: for an
equivariant map `φ : X → X₁` and a map `ψ : X' → X₁'` between spaces with the trivial action, the
map of chains induced by `φ × ψ` sends a product of generators to the product of their images,
which has the same index
(`SymplecticGeometry.CircleMFSet.EquivariantFamily.map_equivariantFamilyMap_prodMFSet`).

These proofs follow those of `SymplecticGeometry.MFSet.intChainsPushforward_comp_intChainsCross`,
`SymplecticGeometry.MFSet.intChainsMap_prodMap_comp_intChainsCross`,
`SymplecticGeometry.MFSet.chainsProd_comp_chainsPushforward` and
`SymplecticGeometry.MFSet.chainsProd_comp_chainsMap` in `MFSet/Chains/CrossProduct.lean`, which
adapt Tau Ceti's `cubicalCrossProduct_naturality`
(`TauCeti/AlgebraicTopology/Singular/Cubical/CrossProduct/Complex.lean`).

## Main definitions

* `SymplecticGeometry.CircleMFSet.intChainsCrossMFSet`: the cross product over `ℤ` of chains of
  degrees `p` and `q`.
* `SymplecticGeometry.CircleMFSet.chainsCrossMFSet`: the cross product over `R` of chains of
  degrees `p` and `q`.
* `SymplecticGeometry.CircleMFSet.chainsProdMFSet`: the cross product over `R` as a morphism of
  complexes.

## Main results

* `SymplecticGeometry.CircleMFSet.intChainsCrossMFSet_tmul`,
  `SymplecticGeometry.CircleMFSet.chainsProdMFSet_f_ιTensorObj_chainsLof_tmul`: the cross product
  of two generators.
* `SymplecticGeometry.CircleMFSet.intDifferential_comp_intChainsCrossMFSet` and its cases
  `_zero_left` and `_zero_right`: the Leibniz rule over `ℤ`.
* `SymplecticGeometry.CircleMFSet.intChainsPushforward_comp_intChainsCrossMFSet`,
  `SymplecticGeometry.CircleMFSet.chainsProdMFSet_comp_chainsPushforward`: naturality in morphisms
  of circle MF-sets and of MF-sets.
* `SymplecticGeometry.CircleMFSet.intChainsMap_comp_intChainsCrossMFSet`,
  `SymplecticGeometry.CircleMFSet.chainsProdMFSet_comp_chainsMap`: naturality in maps of spaces.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

namespace SymplecticGeometry

universe v w w'

namespace CircleMFSet

variable {Y : CircleMFSet.{v}} {M : MFSet.{0}} {X : Type w} [TopologicalSpace X]
  [MulAction Circle X] {X' : Type w'} [TopologicalSpace X'] [MulAction Circle X']

/-! ### Products of generators under morphisms and maps of spaces -/

namespace EquivariantFamily

/-- The image of a product of generators under the product `prodMFSetMap f g` of a morphism of
circle MF-sets with a morphism of MF-sets is the product of their images under `f` and `g`. -/
theorem pushforward_prodMFSetMap_prodMFSet {Z : CircleMFSet.{v}} {M' : MFSet.{0}}
    (hX' : ∀ (c : Circle) (x : X'), c • x = x) {m n : ℕ} (f : Y ⟶ Z) (g : M ⟶ M')
    (a : (Y.equivariantFamily X).Generator m) (b : (M.cellMapFamily X').Generator n) :
    pushforward (prodMFSetMap f g) (prodMFSet hX' a b) =
      prodMFSet hX' (pushforward f a) (MFSet.CellMapFamily.pushforward g b) := by
  refine MFSet.Family.Generator.ext rfl ((EquivariantCellMap.cast_eq_iff rfl _ _).mpr fun x => ?_)
  rw [eqToHom_refl, CategoryTheory.id_apply]
  obtain ⟨y, rfl⟩ : ∃ y, CircleCell.Hom.totalIso (Hom.cellHom (prodMFSetMap f g) (a.idx, b.idx))
      y = x :=
    ⟨_, IsIso.inv_hom_id_apply
      (CircleCell.Hom.totalIso (Hom.cellHom (prodMFSetMap f g) (a.idx, b.idx))) x⟩
  obtain ⟨⟨p, q⟩, u⟩ := y
  have hf : ∀ y, (pushforward f a).val.map
      (CircleCell.Hom.totalIso (Hom.cellHom f a.idx) y) =
        Prod.map id (Hom.spaceMap f) (a.val.map y) := fun y =>
    (pushforward_val_map_apply f a _).trans
      (congrArg (fun z => Prod.map id (Hom.spaceMap f) (a.val.map z))
        (IsIso.hom_inv_id_apply _ y))
  have hg : (MFSet.CellMapFamily.pushforward g b).val (g.iso b.idx q) = b.val q :=
    (MFSet.CellMapFamily.pushforward_val_apply g b _).trans
      (congrArg b.val (IsIso.hom_inv_id_apply _ q))
  refine (pushforward_val_map_apply _ _ _).trans ?_
  refine (congrArg (fun z => Prod.map id (Hom.spaceMap f) ((prodMFSet hX' a b).val.map z))
    (IsIso.hom_inv_id_apply
      (CircleCell.Hom.totalIso (Hom.cellHom (prodMFSetMap f g) (a.idx, b.idx)))
      ((p, q), u))).trans ?_
  refine (congrArg (Prod.map id (Hom.spaceMap f))
    (prodMFSet_val_map_apply_mk hX' a b p q u)).trans ?_
  have hT : CircleCell.Hom.totalIso (Hom.cellHom (prodMFSetMap f g) (a.idx, b.idx)) ((p, q), u) =
      ((((Hom.base f).iso a.idx p, g.iso b.idx q),
        HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) (Hom.shift f a.idx p) u) :
        ((Z.prodMFSet M').circleCell ((Hom.base f).map a.idx, g.map b.idx)).total) := by
    rw [CircleCell.Hom.totalIso_apply]
    refine Prod.ext (PLCell.Iso.hom_prod_apply ((Hom.base f).iso a.idx) (g.iso b.idx) (p, q)) ?_
    rw [Hom.cellHom_shift, prodMFSetMap_shift_apply]
  refine Eq.trans ?_ (congrArg
    (prodMFSet hX' (pushforward f a) (MFSet.CellMapFamily.pushforward g b)).val.map hT).symm
  refine Eq.trans ?_ (prodMFSet_val_map_apply_mk hX' (pushforward f a)
    (MFSet.CellMapFamily.pushforward g b) ((Hom.base f).iso a.idx p) (g.iso b.idx q)
    (HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) (Hom.shift f a.idx p) u)).symm
  have hp : (pushforward f a).val.map ((((Hom.base f).iso a.idx p,
      HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) (Hom.shift f a.idx p) u)) :
        (Z.circleCell ((Hom.base f).map a.idx)).total) =
      Prod.map id (Hom.spaceMap f) (a.val.map (p, u)) :=
    (congrArg (pushforward f a).val.map (CircleCell.Hom.totalIso_apply _ _)).symm.trans (hf (p, u))
  rw [hp, hg]
  simp only [Prod.map_apply, Prod.map_fst, Prod.map_snd, id_eq]


/-- The image of a product of generators under the morphism of families induced by `φ × ψ`, for
an equivariant map `φ : X → X₁` and a map `ψ : X' → X₁'` between spaces on which `Circle` acts
trivially, is the product of their images under `φ` and `ψ`. -/
theorem map_equivariantFamilyMap_prodMFSet {X₁ : Type w} [TopologicalSpace X₁]
    [MulAction Circle X₁] {X₁' : Type w'} [TopologicalSpace X₁'] [MulAction Circle X₁']
    (hX' : ∀ (c : Circle) (x : X'), c • x = x) (hX₁' : ∀ (c : Circle) (x : X₁'), c • x = x)
    (φ : C(X, X₁)) (hφ : ∀ (c : Circle) (x : X), φ (c • x) = c • φ x) (ψ : C(X', X₁'))
    {m n : ℕ} (a : (Y.equivariantFamily X).Generator m) (b : (M.cellMapFamily X').Generator n) :
    (prodMFSet hX' a b).map ((Y.prodMFSet M).equivariantFamilyMap (φ.prodMap ψ)
        fun c x => Prod.ext (hφ c x.1) ((congrArg ψ (hX' c x.2)).trans (hX₁' c (ψ x.2)).symm)) =
      prodMFSet hX₁' (a.map (Y.equivariantFamilyMap φ hφ)) (MFSet.CellMapFamily.postcomp ψ b) := by
  refine MFSet.Family.Generator.ext rfl ((EquivariantCellMap.cast_eq_iff rfl _ _).mpr fun x => ?_)
  rw [eqToHom_refl, CategoryTheory.id_apply]
  obtain ⟨⟨p, q⟩, u⟩ := x
  rw [MFSet.Family.Generator.map_val, equivariantFamilyMap_app,
    EquivariantCellMap.postcomp_map_apply]
  refine (congrArg (fun z => ((φ.prodMap ψ) z.1, z.2))
    (prodMFSet_val_map_apply_mk hX' a b p q u)).trans ?_
  refine Eq.trans ?_ (prodMFSet_val_map_apply_mk hX₁' (a.map (Y.equivariantFamilyMap φ hφ))
    (MFSet.CellMapFamily.postcomp ψ b) p q u).symm
  simp only [MFSet.Family.Generator.map_val, equivariantFamilyMap_app,
    EquivariantCellMap.postcomp_map_apply, MFSet.CellMapFamily.postcomp_val,
    ContinuousMap.comp_apply, ContinuousMap.prodMap_apply, Prod.map_apply]

end EquivariantFamily

/-! ### The cross product over `ℤ` -/

variable (Y M X X') in
/-- The **cross product** of equivariant chains of degree `p` of a circle MF-set `Y` on `X` with
chains of degree `q` of an MF-set `M` on a space `X'` on which `Circle` acts trivially, with values
in the equivariant chains of degree `n = p + q` of `Y.prodMFSet M` on `X × X'`: the cross product
`SymplecticGeometry.MFSet.Family.Pairing.intChainsCross` under the pairing
`SymplecticGeometry.CircleMFSet.prodMFSetPairing`. It sends `[g, z] ⊗ [g', w]` to the summand of
the product of generators `EquivariantFamily.prodMFSet hX' g g'`, read in degree `n`, at the
product orientation of `z` and `w`. -/
def intChainsCrossMFSet (hX' : ∀ (c : Circle) (x : X'), c • x = x) (p q n : ℕ) (h : p + q = n) :
    (Y.equivariantFamily X).intChains p ⊗[ℤ] (M.cellMapFamily X').intChains q →ₗ[ℤ]
      ((Y.prodMFSet M).equivariantFamily (X × X')).intChains n :=
  (prodMFSetPairing Y M X X' hX').intChainsCross p q n h

variable (Y M X X') in
/-- `SymplecticGeometry.CircleMFSet.intChainsCrossMFSet` is the cross product of chains under the
pairing of the equivariant maps with the maps from the cells of an MF-set. -/
theorem intChainsCrossMFSet_def (hX' : ∀ (c : Circle) (x : X'), c • x = x) (p q n : ℕ)
    (h : p + q = n) :
    intChainsCrossMFSet Y M X X' hX' p q n h =
      (prodMFSetPairing Y M X X' hX').intChainsCross p q n h :=
  (rfl)

/-- The cross product of `[g, z]` and `[g', w]` is the product of generators
`EquivariantFamily.prodMFSet hX' g g'`, read in degree `n`, at the product orientation of `z` and
`w`. -/
@[simp]
theorem intChainsCrossMFSet_tmul (hX' : ∀ (c : Circle) (x : X'), c • x = x) {p q n : ℕ}
    (h : p + q = n) (g : (Y.equivariantFamily X).Generator p)
    (g' : (M.cellMapFamily X').Generator q) (z : (Y.base.cell g.idx).orientation ⊤)
    (w : (M.cell g'.idx).orientation ⊤) :
    intChainsCrossMFSet Y M X X' hX' p q n h
        (MFSet.Family.intChainsLof g z ⊗ₜ MFSet.Family.intChainsLof g' w) =
      MFSet.Family.intChainsLof ((EquivariantFamily.prodMFSet hX' g g').cast h)
        ((Y.base.cell g.idx).orientationProd (M.cell g'.idx) ⊤ ⊤ (z ⊗ₜ w)) :=
  -- `EquivariantFamily.prodMFSet hX' g g'` is the product of `g` and `g'` under the pairing
  -- (`EquivariantFamily.prodMFSet_def`), which `rw` cannot replace under `Family.intChainsLof`, as
  -- the type of the orientation depends on the generator.
  (prodMFSetPairing Y M X X' hX').intChainsCross_tmul h g g' z w

/-- The **Leibniz rule** for the cross product of equivariant chains with chains of an MF-set, on
chains of degrees `p + 1` and `q + 1`: the differential of the cross product is the cross product
with the differential of the first factor, plus `(-1) ^ (p + 1)` times the cross product with the
differential of the second. -/
theorem intDifferential_comp_intChainsCrossMFSet (hX' : ∀ (c : Circle) (x : X'), c • x = x)
    {p q n : ℕ} (h : p + 1 + (q + 1) = n + 1) :
    ((Y.prodMFSet M).equivariantFamily (X × X')).intDifferential n ∘ₗ
        intChainsCrossMFSet Y M X X' hX' (p + 1) (q + 1) (n + 1) h =
      intChainsCrossMFSet Y M X X' hX' p (q + 1) n (by omega) ∘ₗ
          ((Y.equivariantFamily X).intDifferential p).rTensor
            ((M.cellMapFamily X').intChains (q + 1)) +
        (-1 : ℤ) ^ (p + 1) •
          intChainsCrossMFSet Y M X X' hX' (p + 1) q n (by omega) ∘ₗ
            ((M.cellMapFamily X').intDifferential q).lTensor
              ((Y.equivariantFamily X).intChains (p + 1)) :=
  (prodMFSetPairing Y M X X' hX').intDifferential_comp_intChainsCross h

/-- The Leibniz rule for the cross product of equivariant chains of degree `0` with chains of
degree `q + 1` of an MF-set: the differential of the cross product is the cross product with the
differential of the second factor. -/
theorem intDifferential_comp_intChainsCrossMFSet_zero_left
    (hX' : ∀ (c : Circle) (x : X'), c • x = x) {q n : ℕ} (h : 0 + (q + 1) = n + 1) :
    ((Y.prodMFSet M).equivariantFamily (X × X')).intDifferential n ∘ₗ
        intChainsCrossMFSet Y M X X' hX' 0 (q + 1) (n + 1) h =
      intChainsCrossMFSet Y M X X' hX' 0 q n (by omega) ∘ₗ
        ((M.cellMapFamily X').intDifferential q).lTensor ((Y.equivariantFamily X).intChains 0) :=
  (prodMFSetPairing Y M X X' hX').intDifferential_comp_intChainsCross_zero_left h

/-- The Leibniz rule for the cross product of equivariant chains of degree `p + 1` with chains of
degree `0` of an MF-set: the differential of the cross product is the cross product with the
differential of the first factor. -/
theorem intDifferential_comp_intChainsCrossMFSet_zero_right
    (hX' : ∀ (c : Circle) (x : X'), c • x = x) {p n : ℕ} (h : p + 1 + 0 = n + 1) :
    ((Y.prodMFSet M).equivariantFamily (X × X')).intDifferential n ∘ₗ
        intChainsCrossMFSet Y M X X' hX' (p + 1) 0 (n + 1) h =
      intChainsCrossMFSet Y M X X' hX' p 0 n (by omega) ∘ₗ
        ((Y.equivariantFamily X).intDifferential p).rTensor ((M.cellMapFamily X').intChains 0) :=
  (prodMFSetPairing Y M X X' hX').intDifferential_comp_intChainsCross_zero_right h

/-- **Naturality of the cross product in morphisms**: for a morphism `f : Y ⟶ Z` of circle
MF-sets and a morphism `g : M ⟶ M'` of MF-sets, the cross product followed by the map of
equivariant chains induced by `prodMFSetMap f g` is the cross product of the images under the
maps of chains induced by `f` and by `g`. -/
theorem intChainsPushforward_comp_intChainsCrossMFSet {Z : CircleMFSet.{v}} {M' : MFSet.{0}}
    (hX' : ∀ (c : Circle) (x : X'), c • x = x) (f : Y ⟶ Z) (g : M ⟶ M') (p q n : ℕ)
    (h : p + q = n) :
    intChainsPushforward (X := X × X') (prodMFSetMap f g) n ∘ₗ
        intChainsCrossMFSet Y M X X' hX' p q n h =
      intChainsCrossMFSet Z M' X X' hX' p q n h ∘ₗ
        TensorProduct.map (intChainsPushforward (X := X) f p) (MFSet.intChainsPushforward g q) := by
  refine MFSet.Family.intChains_tensor_hom_ext fun a z b w => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    intChainsCrossMFSet_tmul, intChainsPushforward_intChainsLof,
    MFSet.intChainsPushforward_intChainsLof, intChainsCrossMFSet_tmul]
  -- `rw` cannot reach the left side, whose orientation lies in the module of the product cell only
  -- up to unfolding; the generators of the two sides agree by
  -- `EquivariantFamily.pushforward_prodMFSetMap_prodMFSet`, and the isomorphism of base cells of
  -- `prodMFSetMap f g` is the product of those of `f` and `g`.
  exact (intChainsPushforward_intChainsLof _ _ _).trans <|
    MFSet.Family.intChainsLof_congr
        (congrArg (MFSet.Family.Generator.cast h)
          (EquivariantFamily.pushforward_prodMFSetMap_prodMFSet hX' f g a b))
      (heq_of_eq ((LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr
        (MFSet.prodMap_iso (Hom.base f) g (a.idx, b.idx)) _ (OrderIso.map_top _)) _).trans
        (PLCell.Iso.orientationEquiv_prod_orientationProd_tmul _ _ (OrderIso.map_top _)
          (OrderIso.map_top _) z w)))

/-- **Naturality of the cross product in maps of spaces**: for an equivariant map `φ : X → X₁` and
a map `ψ : X' → X₁'` between spaces on which `Circle` acts trivially, the cross product followed
by the map of equivariant chains induced by `φ × ψ` is the tensor product of the maps of chains
induced by `φ` and `ψ` followed by the cross product. -/
theorem intChainsMap_comp_intChainsCrossMFSet {X₁ : Type w} [TopologicalSpace X₁]
    [MulAction Circle X₁] {X₁' : Type w'} [TopologicalSpace X₁'] [MulAction Circle X₁']
    (hX' : ∀ (c : Circle) (x : X'), c • x = x) (hX₁' : ∀ (c : Circle) (x : X₁'), c • x = x)
    (φ : C(X, X₁)) (hφ : ∀ (c : Circle) (x : X), φ (c • x) = c • φ x) (ψ : C(X', X₁'))
    {p q n : ℕ} (h : p + q = n) :
    MFSet.Family.intChainsMap ((Y.prodMFSet M).equivariantFamilyMap (φ.prodMap ψ)
        fun c x => Prod.ext (hφ c x.1) ((congrArg ψ (hX' c x.2)).trans (hX₁' c (ψ x.2)).symm))
          n ∘ₗ intChainsCrossMFSet Y M X X' hX' p q n h =
      intChainsCrossMFSet Y M X₁ X₁' hX₁' p q n h ∘ₗ
        TensorProduct.map (MFSet.Family.intChainsMap (Y.equivariantFamilyMap φ hφ) p)
          (M.intChainsMap ψ q) := by
  refine MFSet.Family.intChains_tensor_hom_ext fun a z b w => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, intChainsCrossMFSet_tmul, TensorProduct.map_tmul,
    MFSet.Family.intChainsMap_intChainsLof, MFSet.intChainsMap_intChainsLof,
    intChainsCrossMFSet_tmul]
  -- The image of the product of generators has the same index, and is the product of the images
  -- (`EquivariantFamily.map_equivariantFamilyMap_prodMFSet`); `rw` cannot replace a generator
  -- under `Family.intChainsLof`, as the type of the orientation depends on it.
  exact (MFSet.Family.intChainsMap_intChainsLof _ _ _).trans <|
    MFSet.Family.intChainsLof_congr
      (congrArg (MFSet.Family.Generator.cast h)
        (EquivariantFamily.map_equivariantFamilyMap_prodMFSet hX' hX₁' φ hφ ψ a b)) HEq.rfl

/-! ### The cross product over a commutative ring -/

section Ring

universe t

variable {R : Type t} [CommRing R]

variable (Y M X X' R) in
/-- The **cross product** over a commutative ring `R` of equivariant chains of degree `p` of `Y` on
`X` with chains of degree `q` of `M` on `X'`, with values in the equivariant chains over `R` of
degree `n = p + q` of `Y.prodMFSet M` on `X × X'`: the cross product
`SymplecticGeometry.MFSet.Family.Pairing.chainsCross` under the pairing
`SymplecticGeometry.CircleMFSet.prodMFSetPairing`, the base change of
`SymplecticGeometry.CircleMFSet.intChainsCrossMFSet`. -/
def chainsCrossMFSet (hX' : ∀ (c : Circle) (x : X'), c • x = x) (p q n : ℕ) (h : p + q = n) :
    (Y.chains X R).X p ⊗[R] (M.chains X' R).X q →ₗ[R] ((Y.prodMFSet M).chains (X × X') R).X n :=
  (prodMFSetPairing Y M X X' hX').chainsCross R p q n h

variable (Y M X X' R) in
/-- `SymplecticGeometry.CircleMFSet.chainsCrossMFSet` is the cross product of chains over `R` under
the pairing of the equivariant maps with the maps from the cells of an MF-set. -/
theorem chainsCrossMFSet_def (hX' : ∀ (c : Circle) (x : X'), c • x = x) (p q n : ℕ)
    (h : p + q = n) :
    chainsCrossMFSet Y M X X' R hX' p q n h =
      (prodMFSetPairing Y M X X' hX').chainsCross R p q n h :=
  (rfl)

/-- The cross product over `R` sends `(r ⊗ a) ⊗ (s ⊗ b)` to `(r * s) ⊗ (a × b)`, where `a × b` is
the cross product over `ℤ`. -/
theorem chainsCrossMFSet_tmul_tmul (hX' : ∀ (c : Circle) (x : X'), c • x = x) {p q n : ℕ}
    (h : p + q = n) (r s : R) (a : (Y.equivariantFamily X).intChains p)
    (b : (M.cellMapFamily X').intChains q) :
    chainsCrossMFSet Y M X X' R hX' p q n h ((r ⊗ₜ a) ⊗ₜ (s ⊗ₜ b)) =
      (r * s) ⊗ₜ intChainsCrossMFSet Y M X X' hX' p q n h (a ⊗ₜ b) :=
  (prodMFSetPairing Y M X X' hX').chainsCross_tmul_tmul h r s a b

/-- **Naturality of the cross product over `R` in morphisms**: the cross product followed by the
map of equivariant chains induced by `prodMFSetMap f g` is the cross product of the images under
the maps of chains induced by `f` and by `g`. -/
theorem chainsPushforward_f_comp_chainsCrossMFSet {Z : CircleMFSet.{v}} {M' : MFSet.{0}}
    (hX' : ∀ (c : Circle) (x : X'), c • x = x) (f : Y ⟶ Z) (g : M ⟶ M') (p q n : ℕ)
    (h : p + q = n) :
    ((chainsPushforward (X × X') R (prodMFSetMap f g)).f n).hom ∘ₗ
        chainsCrossMFSet Y M X X' R hX' p q n h =
      chainsCrossMFSet Z M' X X' R hX' p q n h ∘ₗ
        TensorProduct.map ((chainsPushforward X R f).f p).hom
          ((MFSet.chainsPushforward X' R g).f q).hom := by
  refine MFSet.Family.chains_tensor_hom_ext fun a b => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    chainsCrossMFSet_tmul_tmul, chainsPushforward_f_apply, chainsPushforward_f_apply,
    MFSet.chainsPushforward_f_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
    LinearMap.baseChange_tmul, chainsCrossMFSet_tmul_tmul,
    ← LinearMap.comp_apply (intChainsPushforward (prodMFSetMap f g) n),
    intChainsPushforward_comp_intChainsCrossMFSet, LinearMap.comp_apply, TensorProduct.map_tmul]

/-- **Naturality of the cross product over `R` in maps of spaces**: for an equivariant map
`φ : X → X₁` and a map `ψ : X' → X₁'` between spaces on which `Circle` acts trivially, the cross
product followed by the map of equivariant chains induced by `φ × ψ` is the tensor product of the
maps of chains induced by `φ` and `ψ` followed by the cross product. -/
theorem chainsMap_f_comp_chainsCrossMFSet {X₁ : Type w} [TopologicalSpace X₁]
    [MulAction Circle X₁] {X₁' : Type w'} [TopologicalSpace X₁'] [MulAction Circle X₁']
    (hX' : ∀ (c : Circle) (x : X'), c • x = x) (hX₁' : ∀ (c : Circle) (x : X₁'), c • x = x)
    (φ : C(X, X₁)) (hφ : ∀ (c : Circle) (x : X), φ (c • x) = c • φ x) (ψ : C(X', X₁'))
    {p q n : ℕ} (h : p + q = n) :
    ((MFSet.Family.chainsMap R ((Y.prodMFSet M).equivariantFamilyMap (φ.prodMap ψ)
        fun c x => Prod.ext (hφ c x.1)
          ((congrArg ψ (hX' c x.2)).trans (hX₁' c (ψ x.2)).symm))).f n).hom ∘ₗ
        chainsCrossMFSet Y M X X' R hX' p q n h =
      chainsCrossMFSet Y M X₁ X₁' R hX₁' p q n h ∘ₗ
        TensorProduct.map ((MFSet.Family.chainsMap R (Y.equivariantFamilyMap φ hφ)).f p).hom
          ((MFSet.chainsMap R ψ).f q).hom := by
  refine MFSet.Family.chains_tensor_hom_ext fun a b => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    chainsCrossMFSet_tmul_tmul, MFSet.Family.chainsMap_f_apply, MFSet.Family.chainsMap_f_apply,
    MFSet.chainsMap_f_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
    LinearMap.baseChange_tmul, chainsCrossMFSet_tmul_tmul, ← LinearMap.comp_apply
      (MFSet.Family.intChainsMap ((Y.prodMFSet M).equivariantFamilyMap (φ.prodMap ψ) _) n),
    intChainsMap_comp_intChainsCrossMFSet, LinearMap.comp_apply, TensorProduct.map_tmul]

section Complex

/-! Mathlib's monoidal structure on `ModuleCat.{t} R` needs the modules in the universe of `R`, so
here the circle MF-set and the MF-set have indices in `Type` and the spaces are in `Type`, as for
`SymplecticGeometry.MFSet.chainsProd`. -/

-- `R` is declared again after `Y`, `M`, `X` and `X'`, so that the explicit arguments of
-- `SymplecticGeometry.CircleMFSet.chainsProdMFSet` come in the order of those of
-- `SymplecticGeometry.CircleMFSet.chainsCrossMFSet`.
variable {Y : CircleMFSet.{0}} {M : MFSet.{0}} {X : Type} [TopologicalSpace X]
  [MulAction Circle X] {X' : Type} [TopologicalSpace X'] [MulAction Circle X'] {R : Type t}
  [CommRing R]

variable (Y M X X' R) in
/-- The **cross product** of equivariant chains of a circle MF-set `Y` on `X` with chains of an
MF-set `M` on a space `X'` on which `Circle` acts trivially, over a commutative ring `R`, as a
morphism of complexes from the tensor product `Y.chains X R ⊗ M.chains X' R` to the equivariant
chains `(Y.prodMFSet M).chains (X × X') R`: the morphism of complexes
`SymplecticGeometry.MFSet.Family.Pairing.chainsProd` of the pairing
`SymplecticGeometry.CircleMFSet.prodMFSetPairing`. On the summand of degrees `(p, q)` it is
`SymplecticGeometry.CircleMFSet.chainsCrossMFSet`. -/
def chainsProdMFSet (hX' : ∀ (c : Circle) (x : X'), c • x = x) :
    Y.chains X R ⊗ M.chains X' R ⟶ (Y.prodMFSet M).chains (X × X') R :=
  (prodMFSetPairing Y M X X' hX').chainsProd R

variable (Y M X X' R) in
/-- `SymplecticGeometry.CircleMFSet.chainsProdMFSet` is the cross product of complexes over `R`
under the pairing of the equivariant maps with the maps from the cells of an MF-set. -/
theorem chainsProdMFSet_def (hX' : ∀ (c : Circle) (x : X'), c • x = x) :
    chainsProdMFSet Y M X X' R hX' = (prodMFSetPairing Y M X X' hX').chainsProd R :=
  (rfl)

/-- On the summand of degrees `(p, q)` of the tensor product, the cross product of complexes over
`R` is the cross product of chains `SymplecticGeometry.CircleMFSet.chainsCrossMFSet`. -/
@[reassoc (attr := simp)]
theorem ιTensorObj_chainsProdMFSet_f (hX' : ∀ (c : Circle) (x : X'), c • x = x) (p q n : ℕ)
    (h : p + q = n) :
    HomologicalComplex.ιTensorObj (Y.chains X R) (M.chains X' R) p q n h ≫
        (chainsProdMFSet Y M X X' R hX').f n =
      ModuleCat.ofHom (chainsCrossMFSet Y M X X' R hX' p q n h) :=
  (prodMFSetPairing Y M X X' hX').ιTensorObj_chainsProd_f p q n h

/-- The cross product of complexes over `R` sends the element `[g, r ⊗ z] ⊗ [g', s ⊗ w]` of the
summand of degrees `(p, q)` of the tensor product to the product of generators
`EquivariantFamily.prodMFSet hX' g g'`, read in degree `n`, at `r * s` times the product
orientation of `z` and `w`. -/
theorem chainsProdMFSet_f_ιTensorObj_chainsLof_tmul (hX' : ∀ (c : Circle) (x : X'), c • x = x)
    {p q n : ℕ} (h : p + q = n) (g : (Y.equivariantFamily X).Generator p)
    (g' : (M.cellMapFamily X').Generator q) (r s : R) (z : (Y.base.cell g.idx).orientation ⊤)
    (w : (M.cell g'.idx).orientation ⊤) :
    ((chainsProdMFSet Y M X X' R hX').f n).hom
        ((HomologicalComplex.ιTensorObj (Y.chains X R) (M.chains X' R) p q n h).hom
          (MFSet.Family.chainsLof R g (r ⊗ₜ z) ⊗ₜ MFSet.Family.chainsLof R g' (s ⊗ₜ w))) =
      MFSet.Family.chainsLof R ((EquivariantFamily.prodMFSet hX' g g').cast h)
        ((r * s) ⊗ₜ (Y.base.cell g.idx).orientationProd (M.cell g'.idx) ⊤ ⊤ (z ⊗ₜ w)) :=
  (prodMFSetPairing Y M X X' hX').chainsProd_f_ιTensorObj_chainsLof_tmul h g g' r s z w

/-- **Naturality of the cross product of complexes in morphisms**: for a morphism `f : Y ⟶ Z` of
circle MF-sets and a morphism `g : M ⟶ M'` of MF-sets, the cross product followed by the map of
complexes induced by `prodMFSetMap f g` is the tensor product of the maps of complexes induced by
`f` and by `g` followed by the cross product. -/
@[reassoc]
theorem chainsProdMFSet_comp_chainsPushforward {Z : CircleMFSet.{0}} {M' : MFSet.{0}}
    (hX' : ∀ (c : Circle) (x : X'), c • x = x) (f : Y ⟶ Z) (g : M ⟶ M') :
    chainsProdMFSet Y M X X' R hX' ≫ chainsPushforward (X × X') R (prodMFSetMap f g) =
      (chainsPushforward X R f ⊗ₘ MFSet.chainsPushforward X' R g) ≫
        chainsProdMFSet Z M' X X' R hX' := by
  ext n : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ιTensorObj_chainsProdMFSet_f_assoc,
    HomologicalComplex.ι_tensorHom_f_assoc, ιTensorObj_chainsProdMFSet_f]
  exact ModuleCat.hom_ext (chainsPushforward_f_comp_chainsCrossMFSet hX' f g p q n h)

/-- **Naturality of the cross product of complexes in maps of spaces**: for an equivariant map
`φ : X → X₁` and a map `ψ : X' → X₁'` between spaces on which `Circle` acts trivially, the cross
product followed by the map of complexes induced by `φ × ψ` is the tensor product of the maps of
complexes induced by `φ` and `ψ` followed by the cross product. -/
@[reassoc]
theorem chainsProdMFSet_comp_chainsMap {X₁ : Type} [TopologicalSpace X₁] [MulAction Circle X₁]
    {X₁' : Type} [TopologicalSpace X₁'] [MulAction Circle X₁']
    (hX' : ∀ (c : Circle) (x : X'), c • x = x) (hX₁' : ∀ (c : Circle) (x : X₁'), c • x = x)
    (φ : C(X, X₁)) (hφ : ∀ (c : Circle) (x : X), φ (c • x) = c • φ x) (ψ : C(X', X₁')) :
    chainsProdMFSet Y M X X' R hX' ≫
        MFSet.Family.chainsMap R ((Y.prodMFSet M).equivariantFamilyMap (φ.prodMap ψ)
          fun c x => Prod.ext (hφ c x.1)
            ((congrArg ψ (hX' c x.2)).trans (hX₁' c (ψ x.2)).symm)) =
      (MFSet.Family.chainsMap R (Y.equivariantFamilyMap φ hφ) ⊗ₘ MFSet.chainsMap R ψ) ≫
        chainsProdMFSet Y M X₁ X₁' R hX₁' := by
  ext n : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ιTensorObj_chainsProdMFSet_f_assoc,
    HomologicalComplex.ι_tensorHom_f_assoc, ιTensorObj_chainsProdMFSet_f]
  exact ModuleCat.hom_ext (chainsMap_f_comp_chainsCrossMFSet hX' hX₁' φ hφ ψ h)

end Complex

end Ring

end CircleMFSet

end SymplecticGeometry

end
