/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.Monoidal.MappingCone
public import SymplecticGeometry.Algebra.Homology.Monoidal.Extend
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains
public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.ShufflePairFunctor
import SymplecticGeometry.Algebra.Homology.Embedding.Extend
import TauCeti.Algebra.Homology.Monoidal.Basic

/-!
# The cross product of equivariant chains with chains of a pair with trivial action

Let `P` be a circle pair with pair $(Y, Y')$ and `Q` a topological pair $(Z, Z')$, on which
`Circle` acts trivially, so that `CirclePair.prodObj P Q` is the circle pair
$(Y \times Z, Y' \times Z \cup Y \times Z')$. This file builds the cross product

$$C^{S^1}(Y, Y') \otimes C(Z, Z') \to C^{S^1}(Y \times Z, Y' \times Z \cup Y \times Z'),$$

`circleChains.crossProduct R P Q` for a commutative ring `R`, where `C(Q)` $= C(Z, Z')$ is the
relative singular chain complex of `Q` with coefficients in `R`, with chain degree $q$ read in
cochain degree $-q$ (`circleChains.chainsFunctorZero`). Since
`circleChains R` puts $C^{S^1}_{j-1}$ in cochain degree $-j$, it sends
$C^{S^1}_{j-1}(Y, Y') \otimes C_q(Z, Z')$ to $C^{S^1}_{j+q-1}$ of the product.

The cone `circleChains R` is the mapping cone of the map $\pi_*$ of relative chains from
$(E(Y), E(Y'))$ to $(B(Y), B(Y'))$. The cross product is put together as follows.
* `CochainComplex.mapBifunctorMappingCone₁Iso` moves the factor `C(Q)` into the cone: the tensor
  product of the cone of $\pi_*$ with `C(Q)` is the cone of $\pi_* \otimes C(Q)$. This adds
  no sign.
* On each summand, the shuffle map `TopCat.singularChainComplexFunctorShuffleTopPair` (Tau Ceti's
  `TopCat.shufflePair` for the pairs $(E(Y), E(Y'))$ and $(Z, Z')$, the latter reached through
  Tau Ceti's `TopPair.isoOfSubsetRange`), with the coefficients `R ⊗ R ≅ R` and followed by the
  Borel homeomorphism `circleBorel.totalProdIso`, gives `circleChains.totalShuffle`; likewise
  `circleChains.baseShuffle` for $B$ and `circleBorel.baseProdIso`. Read in cochain degrees
  through `ChainComplex.extendTensorObjExtendZeroIso`, they are `circleChains.totalCross` and
  `circleChains.baseCross`.
* These commute with $\pi_*$ (`circleChains.borelChainMap_whiskerRight_comp_baseCross`), by the
  naturality `TopCat.singularChainComplexFunctorShuffleTopPair_naturality` and
  `circleBorel.app_prodObj_comp_baseProdIso_hom`, and `CochainComplex.mappingCone.map` of that
  square is the cross product.

**Sign.** On the summand $C_p \otimes C_q(Z, Z')$, of either summand of the cone, the cross
product is $(-1)^q$ times the shuffle map followed by the Borel homeomorphism. The cone reads the
chains of $E$ and $B$ with chain degree $p$ in cochain degree $1 - p$, and passing that shift by
one past the factor $C_q(Z, Z')$ is the Koszul sign $(-1)^q$
(`ChainComplex.ιTensorObj_extendTensorObjExtendZeroIso_hom_f`).

On the summand $C(B(Y), B(Y'))$ the cross product is `circleChains.baseCross` followed by the
inclusion `CochainComplex.mappingCone.inr` (`circleChains.inr_whiskerRight_crossProduct`), and
followed by the third map of the mapping cone triangle it is that map tensored with `C(Q)`,
followed by `circleChains.totalCross` (`circleChains.crossProduct_triangle_mor₃`). It is natural
in `P` and `Q` (`circleChains.crossProduct_naturality`).

For a second pair `Q'` with trivial action, the Borel homeomorphisms of products are compatible
with the associator `CirclePair.prodAssoc` of `prodObj (prodObj P Q) Q'` and
`prodObj P (Q × Q')`: `circleBorel.totalProdIso_hom_comp_associator` on total spaces and
`circleBorel.baseProdIso_hom_comp_associator` on orbit spaces. These are the topological inputs to
the associativity of `circleChains.totalShuffle` and `circleChains.baseShuffle`.

The cross product is associative (`circleChains.crossProduct_assoc`): taking the cross product with
`C(Q)` and then with `C(Q')`, followed by the map that `CirclePair.prodAssoc` induces, is the
associator of complexes followed by the cross product `circleChains.chainsZeroCross` of `C(Q)` and
`C(Q')`, which is the shuffle map `TopPair.singularChainComplexFunctorShuffle` read in cochain
degrees with no sign, and the cross product with the chains of the product pair. On each summand of
the cone this is the associativity of the shuffle map with topological pairs,
`TopCat.singularChainComplexFunctorShuffleTopPair_assoc_tensorUnit`, moved along the Borel
homeomorphisms (`circleChains.totalShuffle_assoc`, `circleChains.baseShuffle_assoc`) and read in
cochain degrees through `ChainComplex.extendTensorObjExtendZeroIso_associativity`
(`circleChains.totalCross_assoc`, `circleChains.baseCross_assoc`); the cones are then put together
by `CochainComplex.mapBifunctorMappingCone₁Iso_hom_map_associativity`. No sign appears: the
Koszul signs $(-1)^q$ and $(-1)^r$ of the two cross products on $C_q(Q) \otimes C_r(Q')$ multiply to
the sign $(-1)^{q+r}$ of the single one.

Followed by the transfer `circleChains.transfer` of the product, the cross product is the transfer
of `P` tensored with `C(Q)`, followed by the shuffle map of the pairs $(Y, Y')$ and $(Z, Z')$
(`circleChains.pairCross`), shifted by one (`circleChains.transfer_crossProduct`). This is so
because the projection $E(Y \times Z) \to Y \times Z$ is, under `circleBorel.totalProdIso`, the
projection $E(Y) \to Y$ times the identity of $Z$, and the shuffle map is natural.

## Main definitions

* `SymplecticGeometry.circleChains.crossProduct`: the cross product.
* `SymplecticGeometry.circleChains.pairShuffle`, `SymplecticGeometry.circleChains.pairCross`: the
  shuffle map of the pairs $(Y, Y')$ and $(Z, Z')$, in chain degrees and in cochain degrees.
* `SymplecticGeometry.circleChains.chainsZeroCross`: the cross product of the chains of two pairs,
  in cochain degrees.

## Main results

* `SymplecticGeometry.circleChains.crossProduct_naturality`: its naturality in both pairs.
* `SymplecticGeometry.circleChains.inr_whiskerRight_crossProduct`,
  `SymplecticGeometry.circleChains.crossProduct_triangle_mor₃`: the cross product on the two
  summands of the cone.
* `SymplecticGeometry.circleBorel.totalProdIso_hom_comp_associator`,
  `SymplecticGeometry.circleBorel.baseProdIso_hom_comp_associator`: the Borel homeomorphisms of
  products and the associator `CirclePair.prodAssoc`.
* `SymplecticGeometry.circleChains.transfer_crossProduct`: the transfer of a cross product.
* `SymplecticGeometry.circleChains.crossProduct_assoc`: the associativity of the cross product.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016]
-/

public noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex

namespace SymplecticGeometry

namespace circleBorel

open CirclePair

variable (P : CirclePair.{u}) (Q Q' : TopPair.{u})

/-- The isomorphisms `totalProdIso` are compatible with the associator `CirclePair.prodAssoc`:
for a circle pair `P` with ambient space $Y$ and pairs `Q`, `Q'` with ambient spaces $Z$, $Z'$,
the map of pairs $E((Y \times Z) \times Z') \to E(Y \times Z) \times Z' \to
(E(Y) \times Z) \times Z' \to E(Y) \times (Z \times Z')$ given by `totalProdIso` for
`prodObj P Q` and `Q'`, then the homeomorphism of `totalProdIso P Q` on the first factor
(`totalProdIso_hom_fst`), then the associator of `TopCat`, is the map that `prodAssoc` induces on
total spaces followed by `totalProdIso` for `P` and the pair `Q × Q'`. Both send
$(((y, z), z'), e)$ to $((y, e), (z, z'))$. -/
@[reassoc]
lemma totalProdIso_hom_comp_associator :
    (totalProdIso (prodObj P Q) Q').hom ≫
        TopPair.ofSubsetMap (X := totalSpace (prodObj P Q) ⊗ Q'.fst)
          (Y := (totalSpace P ⊗ Q.fst) ⊗ Q'.fst)
          (TopCat.ofHom (X := totalSpace (prodObj P Q)) (Y := (totalSpace P ⊗ Q.fst : TopCat.{u}))
            (totalSpaceProdHomeomorph P Q).toContinuousMap ⊗ₘ 𝟙 Q'.fst)
          (TopCat.mapsTo_tensorHom_preimage_union _ _
            (fun x hx ↦ (mem_totalSubset_prodObj_iff P Q x).1 hx) (Set.mapsTo_id _)) ≫
        TopPair.ofSubsetMap (α_ (totalSpace P) Q.fst Q'.fst).hom (by
          rw [TopPair.range_ofSubset_map]
          exact TopCat.mapsTo_associator_hom_preimage_union _ _ _ _ _ _) =
      forget.map (total.map (prodAssoc P Q Q').hom) ≫
        (totalProdIso P (TopPair.ofSubset (Q.prodSubspace Q'))).hom := by
  refine TopPair.hom_ext_of_fst _ (ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, totalProdIso_hom_fst_apply,
    totalProdIso_hom_fst_apply, TopPair.ofSubsetMap_fst_apply, total_map_fst_apply]
  refine (congrArg _ ((TopPair.ofSubsetMap_fst_apply
    (X := totalSpace (prodObj P Q) ⊗ Q'.fst) _ _ _).trans (TopCat.tensor_apply _ _ _))).trans ?_
  obtain ⟨⟨⟨y, z⟩, z'⟩, e⟩ := x
  -- `erw`: the points are typed in the ambient spaces of `forget.obj _` and in `X ⊗ Y`, which are
  -- the products of these lemmas only after unfolding.
  erw [totalSpaceProdHomeomorph_apply, totalSpaceProdHomeomorph_apply, TopCat.associator_hom_apply,
    forget_map_prodAssoc_hom_fst_apply, totalSpaceProdHomeomorph_apply]
  -- Both sides are `((y, e), (z, z'))`, up to projections of pairs and the identity of `Z'`.
  rfl

/-- The isomorphisms `baseProdIso` are compatible with the associator `CirclePair.prodAssoc`:
for a circle pair `P` with ambient space $Y$ and pairs `Q`, `Q'` with ambient spaces $Z$, $Z'$,
the map of pairs $B((Y \times Z) \times Z') \to B(Y \times Z) \times Z' \to
(B(Y) \times Z) \times Z' \to B(Y) \times (Z \times Z')$ given by `baseProdIso` for
`prodObj P Q` and `Q'`, then the homeomorphism of `baseProdIso P Q` on the first factor
(`baseProdIso_hom_fst`), then the associator of `TopCat`, is the map that `prodAssoc` induces on
orbit spaces followed by `baseProdIso` for `P` and the pair `Q × Q'`. Both send the orbit of
$(((y, z), z'), e)$ to $([y, e], (z, z'))$, where $[y, e]$ is the orbit of $(y, e)$. -/
@[reassoc]
lemma baseProdIso_hom_comp_associator :
    (baseProdIso (prodObj P Q) Q').hom ≫
        TopPair.ofSubsetMap (X := baseSpace (prodObj P Q) ⊗ Q'.fst)
          (Y := (baseSpace P ⊗ Q.fst) ⊗ Q'.fst)
          (TopCat.ofHom (X := baseSpace (prodObj P Q)) (Y := (baseSpace P ⊗ Q.fst : TopCat.{u}))
            (baseSpaceProdHomeomorph P Q).toContinuousMap ⊗ₘ 𝟙 Q'.fst)
          (TopCat.mapsTo_tensorHom_preimage_union _ _
            (fun x hx ↦ (mem_baseSubset_prodObj_iff P Q x).1 hx) (Set.mapsTo_id _)) ≫
        TopPair.ofSubsetMap (α_ (baseSpace P) Q.fst Q'.fst).hom (by
          rw [TopPair.range_ofSubset_map]
          exact TopCat.mapsTo_associator_hom_preimage_union _ _ _ _ _ _) =
      base.map (prodAssoc P Q Q').hom ≫
        (baseProdIso P (TopPair.ofSubset (Q.prodSubspace Q'))).hom := by
  refine TopPair.hom_ext_of_fst _ (ConcreteCategory.hom_ext _ _ fun b ↦ ?_)
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, baseProdIso_hom_fst_apply,
    baseProdIso_hom_fst_apply, TopPair.ofSubsetMap_fst_apply, base_map_fst_apply]
  obtain ⟨x, rfl⟩ := quotientMap_surjective _ b
  refine (congrArg _ ((TopPair.ofSubsetMap_fst_apply
    (X := baseSpace (prodObj P Q) ⊗ Q'.fst) _ _ _).trans (TopCat.tensor_apply _ _ _))).trans ?_
  -- `erw`, as in `totalProdIso_hom_comp_associator`: the points are typed in the ambient spaces of
  -- `base.obj _` and `forget.obj _` and in `X ⊗ Y`.
  erw [baseSpaceProdHomeomorph_quotientMap, baseSpaceMap_quotientMap_apply,
    baseSpaceProdHomeomorph_quotientMap, baseSpaceProdHomeomorph_quotientMap]
  obtain ⟨⟨⟨y, z⟩, z'⟩, e⟩ := x
  erw [totalSpaceProdHomeomorph_apply, totalSpaceProdHomeomorph_apply, totalSpaceMap_apply,
    forget_map_prodAssoc_hom_fst_apply, totalSpaceProdHomeomorph_apply, TopCat.associator_hom_apply]
  -- Both sides are `([y, e], (z, z'))`, up to projections of pairs and the identity of `Z'`.
  rfl

/-- The inverse of `totalProdIso` maps the subspace $E(Y') \times Z \cup E(Y) \times Z'$ of
$E(Y) \times Z$ into the subspace $E(Y' \times Z \cup Y \times Z')$ of $E(Y \times Z)$. -/
lemma mapsTo_totalProdIso_inv_fst :
    Set.MapsTo (TopPair.Hom.fst (totalProdIso P Q).inv : _ ⟶ totalSpace (prodObj P Q))
      (fst (totalSpace P) Q.fst ⁻¹' totalSubset P ∪ snd (totalSpace P) Q.fst ⁻¹' Set.range Q.map)
      (totalSubset (prodObj P Q)) :=
  fun x hx ↦ (mem_totalSubset_prodObj_iff P Q _).2 (by
    -- `erw`: `x` is a point of `totalSpace P ⊗ Q.fst`, which `apply_symm_apply` reads as a product.
    erw [totalProdIso_inv_fst_apply, Homeomorph.apply_symm_apply]
    exact hx)

/-- `totalProdIso_hom_comp_associator` with the inverses: the map of pairs that the inverse of
`totalProdIso P Q` times the identity of $Z'$ induces, followed by the inverse of `totalProdIso`
for `prodObj P Q` and `Q'` and by the map that `prodAssoc` induces on total spaces, is the
associator of `TopCat` followed by the inverse of `totalProdIso` for `P` and `Q × Q'`. -/
lemma ofSubsetMap_comp_totalProdIso_inv_comp_associator :
    TopPair.ofSubsetMap (Y := totalSpace (prodObj P Q) ⊗ Q'.fst)
        ((TopPair.Hom.fst (totalProdIso P Q).inv : _ ⟶ totalSpace (prodObj P Q)) ⊗ₘ
          TopPair.Hom.fst (𝟙 Q'))
        (TopCat.mapsTo_tensorHom_preimage_union _ _ (mapsTo_totalProdIso_inv_fst P Q)
          (TopPair.mapsTo_range_map (𝟙 Q'))) ≫
      (totalProdIso (prodObj P Q) Q').inv ≫ forget.map (total.map (prodAssoc P Q Q').hom) =
    TopPair.ofSubsetMap (α_ (totalSpace P) Q.fst Q'.fst).hom (by
          rw [TopPair.range_ofSubset_map]
          exact TopCat.mapsTo_associator_hom_preimage_union _ _ _ _ _ _) ≫
      (totalProdIso P (TopPair.ofSubset (Q.prodSubspace Q'))).inv := by
  rw [Iso.eq_comp_inv]
  simp only [Category.assoc]
  rw [← totalProdIso_hom_comp_associator, Iso.inv_hom_id_assoc]
  refine TopPair.hom_ext_of_fst _ ?_
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst,
    TopPair.ofSubsetMap_fst]
  -- The ambient space of `forget.obj (total.obj (prodObj P Q))` is `totalSpace (prodObj P Q)` only
  -- by definition, so the composites below are taken apart with `refine` rather than `rw`.
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
  refine (tensorHom_comp_tensorHom _ _ _ _).trans
    ((congrArg₂ (· ⊗ₘ ·) ?_ (Category.comp_id _)).trans (id_tensorHom_id _ _))
  refine (congrArg (_ ≫ ·) (totalProdIso_hom_fst P Q).symm).trans ?_
  exact (TopPair.Hom.fst_comp _ _).symm.trans
    ((congrArg TopPair.Hom.fst (Iso.inv_hom_id _)).trans (TopPair.Hom.fst_id _))

/-- The inverse of `baseProdIso` maps the subspace $B(Y') \times Z \cup B(Y) \times Z'$ of
$B(Y) \times Z$ into the subspace $B(Y' \times Z \cup Y \times Z')$ of $B(Y \times Z)$. -/
lemma mapsTo_baseProdIso_inv_fst :
    Set.MapsTo (TopPair.Hom.fst (baseProdIso P Q).inv : _ ⟶ baseSpace (prodObj P Q))
      (fst (baseSpace P) Q.fst ⁻¹' baseSubset P ∪ snd (baseSpace P) Q.fst ⁻¹' Set.range Q.map)
      (baseSubset (prodObj P Q)) :=
  fun x hx ↦ (mem_baseSubset_prodObj_iff P Q _).2 (by
    -- `erw`: `x` is a point of `baseSpace P ⊗ Q.fst`, which `apply_symm_apply` reads as a product.
    erw [baseProdIso_inv_fst_apply, Homeomorph.apply_symm_apply]
    exact hx)

/-- `baseProdIso_hom_comp_associator` with the inverses: the map of pairs that the inverse of
`baseProdIso P Q` times the identity of $Z'$ induces, followed by the inverse of `baseProdIso`
for `prodObj P Q` and `Q'` and by the map that `prodAssoc` induces on orbit spaces, is the
associator of `TopCat` followed by the inverse of `baseProdIso` for `P` and `Q × Q'`. -/
lemma ofSubsetMap_comp_baseProdIso_inv_comp_associator :
    TopPair.ofSubsetMap (Y := baseSpace (prodObj P Q) ⊗ Q'.fst)
        ((TopPair.Hom.fst (baseProdIso P Q).inv : _ ⟶ baseSpace (prodObj P Q)) ⊗ₘ
          TopPair.Hom.fst (𝟙 Q'))
        (TopCat.mapsTo_tensorHom_preimage_union _ _ (mapsTo_baseProdIso_inv_fst P Q)
          (TopPair.mapsTo_range_map (𝟙 Q'))) ≫
      (baseProdIso (prodObj P Q) Q').inv ≫ base.map (prodAssoc P Q Q').hom =
    TopPair.ofSubsetMap (α_ (baseSpace P) Q.fst Q'.fst).hom (by
          rw [TopPair.range_ofSubset_map]
          exact TopCat.mapsTo_associator_hom_preimage_union _ _ _ _ _ _) ≫
      (baseProdIso P (TopPair.ofSubset (Q.prodSubspace Q'))).inv := by
  rw [Iso.eq_comp_inv]
  simp only [Category.assoc]
  rw [← baseProdIso_hom_comp_associator, Iso.inv_hom_id_assoc]
  refine TopPair.hom_ext_of_fst _ ?_
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst,
    TopPair.ofSubsetMap_fst]
  -- The ambient space of `base.obj (prodObj P Q)` is `baseSpace (prodObj P Q)` only
  -- by definition, so the composites below are taken apart with `refine` rather than `rw`.
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
  refine (tensorHom_comp_tensorHom _ _ _ _).trans
    ((congrArg₂ (· ⊗ₘ ·) ?_ (Category.comp_id _)).trans (id_tensorHom_id _ _))
  refine (congrArg (_ ≫ ·) (baseProdIso_hom_fst P Q).symm).trans ?_
  exact (TopPair.Hom.fst_comp _ _).symm.trans
    ((congrArg TopPair.Hom.fst (Iso.inv_hom_id _)).trans (TopPair.Hom.fst_id _))

end circleBorel

namespace circleChains

open CirclePair circleBorel

variable (R : Type u) [CommRing R] (P : CirclePair.{u}) (Q : TopPair.{u})
/-- The shuffle map $C(E(Y), E(Y')) \otimes C(Z, Z') \to C(E(Y \times Z), E(Y' \times Z \cup
Y \times Z'))$ of relative singular chains with coefficients in `R`: the shuffle map of
`TopCat.singularChainComplexFunctorShuffleTopPair` with the coefficients `R ⊗ R ≅ R`, followed by
the Borel homeomorphism `circleBorel.totalProdIso`. -/
def totalShuffle :
    ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (forget.obj (total.obj P)) ⊗
        ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj Q ⟶
      ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (forget.obj (total.obj (prodObj P Q))) :=
  TopCat.singularChainComplexFunctorShuffleTopPair (totalSpace P) (totalSubset P)
      (ModuleCat.of R R) (ModuleCat.of R R) Q (λ_ (ModuleCat.of R R)).hom ≫
    ((TopPair.singularChainComplexFunctor _).obj _).map (totalProdIso P Q).inv

lemma totalShuffle_def :
    totalShuffle R P Q =
      TopCat.singularChainComplexFunctorShuffleTopPair (totalSpace P) (totalSubset P)
          (ModuleCat.of R R) (ModuleCat.of R R) Q (λ_ (ModuleCat.of R R)).hom ≫
        ((TopPair.singularChainComplexFunctor _).obj _).map (totalProdIso P Q).inv :=
  (rfl)

/-- The shuffle map $C(B(Y), B(Y')) \otimes C(Z, Z') \to C(B(Y \times Z), B(Y' \times Z \cup
Y \times Z'))$ of relative singular chains with coefficients in `R`: the shuffle map of
`TopCat.singularChainComplexFunctorShuffleTopPair` with the coefficients `R ⊗ R ≅ R`, followed by
the Borel homeomorphism `circleBorel.baseProdIso`. -/
def baseShuffle :
    ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (base.obj P) ⊗
        ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj Q ⟶
      ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (base.obj (prodObj P Q)) :=
  TopCat.singularChainComplexFunctorShuffleTopPair (baseSpace P) (baseSubset P)
      (ModuleCat.of R R) (ModuleCat.of R R) Q (λ_ (ModuleCat.of R R)).hom ≫
    ((TopPair.singularChainComplexFunctor _).obj _).map (baseProdIso P Q).inv

lemma baseShuffle_def :
    baseShuffle R P Q =
      TopCat.singularChainComplexFunctorShuffleTopPair (baseSpace P) (baseSubset P)
          (ModuleCat.of R R) (ModuleCat.of R R) Q (λ_ (ModuleCat.of R R)).hom ≫
        ((TopPair.singularChainComplexFunctor _).obj _).map (baseProdIso P Q).inv :=
  (rfl)

section Naturality

variable {P Q} {P' : CirclePair.{u}} {Q' : TopPair.{u}}

/-- `circleChains.totalShuffle` is natural in the circle pair and the pair. -/
@[reassoc]
lemma totalShuffle_naturality (f : P ⟶ P') (f' : Q ⟶ Q') :
    (((TopPair.singularChainComplexFunctor _).obj (ModuleCat.of R R)).map
        (forget.map (total.map f)) ⊗ₘ
        ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map f') ≫
      totalShuffle R P' Q' =
    totalShuffle R P Q ≫ ((TopPair.singularChainComplexFunctor _).obj _).map
      (forget.map (total.map (prodMap f f'))) := by
  have key : TopPair.ofSubsetMap (totalSpaceMap f ⊗ₘ TopPair.Hom.fst f')
      (TopCat.mapsTo_tensorHom_preimage_union _ _ (mapsTo_totalSpaceMap f)
        (TopPair.mapsTo_range_map f')) ≫ (totalProdIso P' Q').inv =
        (totalProdIso P Q).inv ≫ forget.map (total.map (prodMap f f')) := by
    rw [Iso.comp_inv_eq, Category.assoc, total_map_prodMap_comp_totalProdIso_hom,
      Iso.inv_hom_id_assoc]
  have h := TopCat.singularChainComplexFunctorShuffleTopPair_naturality_assoc (totalSpace P)
    (totalSubset P) (ModuleCat.of R R) (ModuleCat.of R R) (λ_ (ModuleCat.of R R)).hom
    (totalSpaceMap f) (mapsTo_totalSpaceMap f) f'
    (((TopPair.singularChainComplexFunctor _).obj _).map (totalProdIso P' Q').inv)
  rw [← CategoryTheory.Functor.map_comp, key, CategoryTheory.Functor.map_comp] at h
  rw [totalShuffle_def, totalShuffle_def, forget_map_total]
  -- The source of the goal is presented as `forget.obj (total.obj P)`, which is
  -- `TopPair.ofSubset (totalSubset P)` (`circleBorel.forget_obj_total`), that of `h`.
  exact h.trans (Category.assoc _ _ _).symm

/-- `circleChains.baseShuffle` is natural in the circle pair and the pair. -/
@[reassoc]
lemma baseShuffle_naturality (f : P ⟶ P') (f' : Q ⟶ Q') :
    (((TopPair.singularChainComplexFunctor _).obj (ModuleCat.of R R)).map (base.map f) ⊗ₘ
        ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map f') ≫
      baseShuffle R P' Q' =
    baseShuffle R P Q ≫ ((TopPair.singularChainComplexFunctor _).obj _).map
      (base.map (prodMap f f')) := by
  have key : TopPair.ofSubsetMap (baseSpaceMap f ⊗ₘ TopPair.Hom.fst f')
      (TopCat.mapsTo_tensorHom_preimage_union _ _ (mapsTo_baseSpaceMap f)
        (TopPair.mapsTo_range_map f')) ≫ (baseProdIso P' Q').inv =
        (baseProdIso P Q).inv ≫ base.map (prodMap f f') := by
    rw [Iso.comp_inv_eq, Category.assoc, base_map_prodMap_comp_baseProdIso_hom,
      Iso.inv_hom_id_assoc]
  have h := TopCat.singularChainComplexFunctorShuffleTopPair_naturality_assoc (baseSpace P)
    (baseSubset P) (ModuleCat.of R R) (ModuleCat.of R R) (λ_ (ModuleCat.of R R)).hom
    (baseSpaceMap f) (mapsTo_baseSpaceMap f) f'
    (((TopPair.singularChainComplexFunctor _).obj _).map (baseProdIso P' Q').inv)
  rw [← CategoryTheory.Functor.map_comp, key, CategoryTheory.Functor.map_comp] at h
  rw [baseShuffle_def, baseShuffle_def, base_map f]
  -- The source of the goal is presented as `base.obj P`, which is
  -- `TopPair.ofSubset (baseSubset P)` (`circleBorel.base_obj`), that of `h`.
  exact h.trans (Category.assoc _ _ _).symm

end Naturality

/-- The shuffle maps commute with the Borel projections. -/
@[reassoc]
lemma whiskerRight_comp_baseShuffle :
    (((TopPair.singularChainComplexFunctor _).obj _).map (circleBorel.app P) ⊗ₘ 𝟙 _) ≫
        baseShuffle R P Q =
      totalShuffle R P Q ≫
        ((TopPair.singularChainComplexFunctor _).obj _).map (circleBorel.app (prodObj P Q)) := by
  have key : TopPair.ofSubsetMap (quotientMap P ⊗ₘ TopPair.Hom.fst (𝟙 Q))
      (TopCat.mapsTo_tensorHom_preimage_union _ _
        (fun _ hx ↦ (quotientMap_mem_baseSubset_iff P).2 hx) (TopPair.mapsTo_range_map (𝟙 Q))) ≫
        (baseProdIso P Q).inv = (totalProdIso P Q).inv ≫ circleBorel.app (prodObj P Q) := by
    rw [Iso.comp_inv_eq, Category.assoc, app_prodObj_comp_baseProdIso_hom, Iso.inv_hom_id_assoc]
    exact TopPair.hom_ext_of_fst _ (by
      rw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst, TopPair.Hom.fst_id])
  have h := TopCat.singularChainComplexFunctorShuffleTopPair_naturality_assoc (totalSpace P)
    (totalSubset P) (ModuleCat.of R R) (ModuleCat.of R R) (λ_ (ModuleCat.of R R)).hom
    (quotientMap P) (fun _ hx ↦ (quotientMap_mem_baseSubset_iff P).2 hx) (𝟙 Q)
    (((TopPair.singularChainComplexFunctor _).obj _).map (baseProdIso P Q).inv)
  rw [← CategoryTheory.Functor.map_comp, key, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_id] at h
  rw [baseShuffle_def, totalShuffle_def, app_eq_ofSubsetMap]
  -- The sources of the goal are presented as `forget.obj (total.obj P)` and `base.obj P`,
  -- which are the `TopPair.ofSubset` of `h` (`circleBorel.forget_obj_total`,
  -- `circleBorel.base_obj`).
  exact h.trans (Category.assoc _ _ _).symm

/-- The product $C(E(Y), E(Y')) \otimes C(Z, Z') \to C(E(Y \times Z), E(Y' \times Z \cup
Y \times Z'))$ of the chains of `circleChains.chainsFunctor` and `circleChains.chainsFunctorZero`:
`circleChains.totalShuffle` through `ChainComplex.extendTensorObjExtendZeroIso`. On the summand
$C_p(E(Y), E(Y')) \otimes C_q(Z, Z')$ it is $(-1)^q$ times the shuffle map: the first factor is
read with a shift by one, and passing it past the second factor gives the Koszul sign
(`ChainComplex.ιTensorObj_extendTensorObjExtendZeroIso_hom_f`). -/
def totalCross :
    (chainsFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R, forget.obj (total.obj P)) ⊗
        (chainsFunctorZero (ModuleCat.{u} R)).obj (ModuleCat.of R R, Q) ⟶
      (chainsFunctor (ModuleCat.{u} R)).obj
        (ModuleCat.of R R, forget.obj (total.obj (prodObj P Q))) :=
  (ChainComplex.extendTensorObjExtendZeroIso 1 _ _).hom ≫ extendMap (totalShuffle R P Q) _

lemma totalCross_def :
    totalCross R P Q =
      (ChainComplex.extendTensorObjExtendZeroIso 1 _ _).hom ≫ extendMap (totalShuffle R P Q) _ :=
  (rfl)

/-- The product $C(B(Y), B(Y')) \otimes C(Z, Z') \to C(B(Y \times Z), B(Y' \times Z \cup
Y \times Z'))$ of the chains of `circleChains.chainsFunctor` and `circleChains.chainsFunctorZero`:
`circleChains.baseShuffle` through `ChainComplex.extendTensorObjExtendZeroIso`. On the summand
$C_p(B(Y), B(Y')) \otimes C_q(Z, Z')$ it is $(-1)^q$ times the shuffle map: the first factor is
read with a shift by one, and passing it past the second factor gives the Koszul sign
(`ChainComplex.ιTensorObj_extendTensorObjExtendZeroIso_hom_f`). -/
def baseCross :
    (chainsFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R, base.obj P) ⊗
        (chainsFunctorZero (ModuleCat.{u} R)).obj (ModuleCat.of R R, Q) ⟶
      (chainsFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R, base.obj (prodObj P Q)) :=
  (ChainComplex.extendTensorObjExtendZeroIso 1 _ _).hom ≫ extendMap (baseShuffle R P Q) _

lemma baseCross_def :
    baseCross R P Q =
      (ChainComplex.extendTensorObjExtendZeroIso 1 _ _).hom ≫ extendMap (baseShuffle R P Q) _ :=
  (rfl)

/-- The products `totalCross` and `baseCross` commute with the maps `borelChainMap`. -/
@[reassoc]
lemma borelChainMap_whiskerRight_comp_baseCross :
    (borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P) ▷
        (chainsFunctorZero (ModuleCat.{u} R)).obj (ModuleCat.of R R, Q) ≫ baseCross R P Q =
      totalCross R P Q ≫
        (borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, prodObj P Q) := by
  have h := ChainComplex.extendTensorObjExtendZeroIso_hom_naturality 1
    (((TopPair.singularChainComplexFunctor _).obj (ModuleCat.of R R)).map (circleBorel.app P))
    (𝟙 (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj Q))
  rw [extendMap_id] at h
  rw [borelChainMap_app, borelChainMap_app,
    ComplexShape.Embedding.uncurry_comp_extendFunctor_map_id_prod,
    ComplexShape.Embedding.uncurry_comp_extendFunctor_map_id_prod, baseCross_def, totalCross_def,
    whiskerRight_eq_mapBifunctorMap]
  erw [reassoc_of% h]
  rw [Category.assoc, ← extendMap_comp, ← extendMap_comp]
  congr 2
  exact whiskerRight_comp_baseShuffle R P Q

/-- **The cross product** of the cone of the Borel projection with the chains of a pair with the
trivial action: for a circle pair `P` with pair $(Y, Y')$ and a pair `Q` with pair $(Z, Z')$, the
map from the tensor product of `(circleChains R).obj P` with the relative singular chains of `Q`,
read with chain degree $q$ in cochain degree $-q$, to the cone of the product circle pair
$(Y \times Z, Y' \times Z \cup Y \times Z')$. In cochain degree $-j - q$ it sends
$C^{S^1}_{j-1}(Y, Y') \otimes C_q(Z, Z')$ to $C^{S^1}_{j+q-1}$ of the product. It is the map of
mapping cones that the shuffle maps of `TopCat.shufflePair` induce on the two summands
(`circleChains.totalCross`, `circleChains.baseCross`), after
`CochainComplex.mapBifunctorMappingCone₁Iso` moves the second factor into the cone, which adds no
sign. So on both summands, on $C_p \otimes C_q(Z, Z')$ it is $(-1)^q$ times the shuffle map
followed by the Borel homeomorphism: the cone reads the chains of $E$ and $B$ shifted by one, and
passing that shift past the factor $C_q(Z, Z')$ gives the Koszul sign $(-1)^q$. -/
def crossProduct :
    (circleChains R).obj P ⊗ (chainsFunctorZero (ModuleCat.{u} R)).obj (ModuleCat.of R R, Q) ⟶
      (circleChains R).obj (prodObj P Q) :=
  (CochainComplex.mapBifunctorMappingCone₁Iso (curriedTensor (ModuleCat.{u} R)) _ _).hom ≫
    CochainComplex.mappingCone.map _ _ (totalCross R P Q) (baseCross R P Q)
      (borelChainMap_whiskerRight_comp_baseCross R P Q)

lemma crossProduct_def :
    crossProduct R P Q =
      (CochainComplex.mapBifunctorMappingCone₁Iso (curriedTensor (ModuleCat.{u} R)) _ _).hom ≫
        CochainComplex.mappingCone.map _ _ (totalCross R P Q) (baseCross R P Q)
          (borelChainMap_whiskerRight_comp_baseCross R P Q) :=
  (rfl)

/-- On the summand $C_\bullet(B(Y), B(Y'))$ of the cone, the cross product is the product
`baseCross` followed by the inclusion of the summand of the cone of the product. -/
@[reassoc]
lemma inr_whiskerRight_crossProduct :
    CochainComplex.mappingCone.inr ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)) ▷
        (chainsFunctorZero (ModuleCat.{u} R)).obj (ModuleCat.of R R, Q) ≫ crossProduct R P Q =
      baseCross R P Q ≫ CochainComplex.mappingCone.inr
        ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, prodObj P Q)) := by
  rw [crossProduct_def]
  -- `exact` rather than `rw`: the statement identifies `(circleChains R).obj _` with a mapping
  -- cone, which `rw` does not see through.
  exact (CochainComplex.mapBifunctorMappingCone₁Iso_inr_whiskerRight_assoc _ _ _).trans
    (CochainComplex.mappingCone.inr_desc _ _ _ _)

/-- Followed by the third map of the mapping cone triangle, the map to the shifted chains of
$E(Y \times Z)$, the cross product is the third map of the triangle of `P` tensored with the
chains of `Q`, followed by the product `totalCross`, shifted. -/
@[reassoc]
lemma crossProduct_triangle_mor₃ :
    crossProduct R P Q ≫ (CochainComplex.mappingCone.triangle
        ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, prodObj P Q))).mor₃ =
      (CochainComplex.mappingCone.triangle
          ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P))).mor₃ ▷
          (chainsFunctorZero (ModuleCat.{u} R)).obj (ModuleCat.of R R, Q) ≫
        (CochainComplex.mapBifunctorShift₁Iso _ _ (curriedTensor (ModuleCat.{u} R)) 1).hom ≫
          (totalCross R P Q)⟦(1 : ℤ)⟧' := by
  have h := (CochainComplex.mappingCone.triangleMap _ _ _ _
    (borelChainMap_whiskerRight_comp_baseCross R P Q)).comm₃
  rw [crossProduct_def]
  -- `refine` rather than `rw`: the statement identifies `(circleChains R).obj _` with a mapping
  -- cone, which `rw` does not see through; the closing `exact` also reads the component
  -- `(triangleMap …).hom₁` of `h` as `totalCross R P Q`.
  refine (Category.assoc _ _ _).trans
    ((congrArg ((CochainComplex.mapBifunctorMappingCone₁Iso _ _ _).hom ≫ ·) h.symm).trans ?_)
  exact CochainComplex.mapBifunctorMappingCone₁Iso_hom_triangle_mor₃_whiskerRight_assoc _ _ _

section Naturality

variable {P Q} {P' : CirclePair.{u}} {Q' : TopPair.{u}}

/-- `circleChains.totalCross` is natural in the circle pair and the pair. -/
@[reassoc]
lemma totalCross_naturality (f : P ⟶ P') (f' : Q ⟶ Q') :
    ((chainsFunctor (ModuleCat.{u} R)).map
        ((𝟙 _, forget.map (total.map f)) :
          (ModuleCat.of R R, _) ⟶ (ModuleCat.of R R, _)) ⊗ₘ
        (chainsFunctorZero (ModuleCat.{u} R)).map
          ((𝟙 _, f') : (ModuleCat.of R R, Q) ⟶ (ModuleCat.of R R, Q'))) ≫
      totalCross R P' Q' =
    totalCross R P Q ≫ (chainsFunctor (ModuleCat.{u} R)).map
      ((𝟙 _, forget.map (total.map (prodMap f f'))) :
          (ModuleCat.of R R, _) ⟶ (ModuleCat.of R R, _)) := by
  rw [ComplexShape.Embedding.uncurry_comp_extendFunctor_map_id_prod,
    ComplexShape.Embedding.uncurry_comp_extendFunctor_map_id_prod,
    ComplexShape.Embedding.uncurry_comp_extendFunctor_map_id_prod, totalCross_def, totalCross_def,
    tensorHom_eq_mapBifunctorMap, ChainComplex.extendTensorObjExtendZeroIso_hom_naturality_assoc,
    ← extendMap_comp, Category.assoc, ← extendMap_comp]
  congr 2
  exact totalShuffle_naturality R f f'

/-- `circleChains.baseCross` is natural in the circle pair and the pair. -/
@[reassoc]
lemma baseCross_naturality (f : P ⟶ P') (f' : Q ⟶ Q') :
    ((chainsFunctor (ModuleCat.{u} R)).map
        ((𝟙 _, base.map f) : (ModuleCat.of R R, _) ⟶ (ModuleCat.of R R, _)) ⊗ₘ
        (chainsFunctorZero (ModuleCat.{u} R)).map
          ((𝟙 _, f') : (ModuleCat.of R R, Q) ⟶ (ModuleCat.of R R, Q'))) ≫
      baseCross R P' Q' =
    baseCross R P Q ≫ (chainsFunctor (ModuleCat.{u} R)).map
      ((𝟙 _, base.map (prodMap f f')) : (ModuleCat.of R R, _) ⟶ (ModuleCat.of R R, _)) := by
  rw [ComplexShape.Embedding.uncurry_comp_extendFunctor_map_id_prod,
    ComplexShape.Embedding.uncurry_comp_extendFunctor_map_id_prod,
    ComplexShape.Embedding.uncurry_comp_extendFunctor_map_id_prod, baseCross_def, baseCross_def,
    tensorHom_eq_mapBifunctorMap, ChainComplex.extendTensorObjExtendZeroIso_hom_naturality_assoc,
    ← extendMap_comp, Category.assoc, ← extendMap_comp]
  congr 2
  exact baseShuffle_naturality R f f'

/-- **Naturality of the cross product** in the circle pair and in the pair with the trivial
action: for an equivariant map of pairs `f : P ⟶ P'` and a map of pairs `f' : Q ⟶ Q'`, the cross
product intertwines the maps they induce with the map that `CirclePair.prodMap f f'` induces. -/
@[reassoc]
theorem crossProduct_naturality (f : P ⟶ P') (f' : Q ⟶ Q') :
    ((circleChains R).map f ⊗ₘ (chainsFunctorZero (ModuleCat.{u} R)).map
        ((𝟙 _, f') : (ModuleCat.of R R, Q) ⟶ (ModuleCat.of R R, Q'))) ≫
        crossProduct R P' Q' =
      crossProduct R P Q ≫ (circleChains R).map (prodMap f f') := by
  rw [circleChains_map, circleChains_map, bifunctor_map, bifunctor_map, crossProduct_def,
    crossProduct_def]
  -- `refine` rather than `rw`: the statement identifies `(circleChains R).obj _` with a mapping
  -- cone, which `rw` does not see through.
  refine
    (CochainComplex.mapBifunctorMappingCone₁Iso_hom_naturality_tensorHom_assoc
      _ _ _ _ _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (CochainComplex.mappingCone.map_comp _ _ _ _ _ _ _ _ _).symm).trans
    (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (CochainComplex.mappingCone.map_comp _ _ _ _ _ _ _ _ _)
  congr 1
  · exact totalCross_naturality R f f'
  · exact baseCross_naturality R f f'

end Naturality

section Assoc

variable (Q' : TopPair.{u})

/-- The shuffle map `circleChains.totalShuffle` is associative: for pairs `Q`, `Q'` with trivial
action, taking the shuffle map with `Q` and then with `Q'`, followed by the map that the
associator `CirclePair.prodAssoc` induces on the chains of total spaces, is the associator of
chain complexes followed by the shuffle map of `Q` and `Q'`
(`TopPair.singularChainComplexFunctorShuffle`) and the shuffle map with the product pair. It is
`TopCat.singularChainComplexFunctorShuffleTopPair_assoc_tensorUnit`, transported along the Borel
homeomorphisms by `circleBorel.ofSubsetMap_comp_totalProdIso_inv_comp_associator`. -/
lemma totalShuffle_assoc :
    totalShuffle R P Q ▷ ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
        (ModuleCat.of R R)).obj Q' ≫
      totalShuffle R (prodObj P Q) Q' ≫
        ((TopPair.singularChainComplexFunctor _).obj _).map
          (forget.map (total.map (prodAssoc P Q Q').hom)) =
    (α_ _ _ _).hom ≫ (_ ◁ TopPair.singularChainComplexFunctorShuffle (ModuleCat.of R R)
        (ModuleCat.of R R) Q Q' (λ_ (ModuleCat.of R R)).hom) ≫
      totalShuffle R P (TopPair.ofSubset (Q.prodSubspace Q')) := by
  have e : (totalProdIso P Q).inv = TopPair.ofSubsetMap
      (TopPair.Hom.fst (totalProdIso P Q).inv : _ ⟶ totalSpace (prodObj P Q))
      (mapsTo_totalProdIso_inv_fst P Q) :=
    TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst _ _).symm
  have hn := TopCat.singularChainComplexFunctorShuffleTopPair_naturality_assoc
    (totalSpace P ⊗ Q.fst)
    (fst (totalSpace P) Q.fst ⁻¹' totalSubset P ∪ snd (totalSpace P) Q.fst ⁻¹' Set.range Q.map)
    (ModuleCat.of R R) (ModuleCat.of R R) (λ_ (ModuleCat.of R R)).hom
    (TopPair.Hom.fst (totalProdIso P Q).inv : _ ⟶ totalSpace (prodObj P Q))
    (mapsTo_totalProdIso_inv_fst P Q) (𝟙 Q')
    (((TopPair.singularChainComplexFunctor _).obj _).map
      ((totalProdIso (prodObj P Q) Q').inv ≫ forget.map (total.map (prodAssoc P Q Q').hom)))
  rw [← e, CategoryTheory.Functor.map_id, tensorHom_id, ← CategoryTheory.Functor.map_comp] at hn
  -- `hn` is stated with `TopPair.ofSubset (totalSubset _)`, which is `forget.obj (total.obj _)`
  -- by definition (`circleBorel.forget_obj_total`), so `rw` cannot use it or the next lemma.
  replace hn := hn.trans (congrArg (_ ≫ ((TopPair.singularChainComplexFunctor _).obj _).map ·)
    (ofSubsetMap_comp_totalProdIso_inv_comp_associator P Q Q'))
  rw [CategoryTheory.Functor.map_comp] at hn
  rw [totalShuffle_def, totalShuffle_def, totalShuffle_def]
  refine (congrArg (· ≫ _) (comp_whiskerRight _ _ _)).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_comp _ _ _).symm))).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hn).trans ?_)
  exact (reassoc_of% (TopCat.singularChainComplexFunctorShuffleTopPair_assoc_tensorUnit
    (C := ModuleCat.{u} R) (totalSpace P) (totalSubset P) Q Q'))
    (((TopPair.singularChainComplexFunctor _).obj _).map
      (totalProdIso P (TopPair.ofSubset (Q.prodSubspace Q'))).inv)

/-- The shuffle map `circleChains.baseShuffle` is associative: for pairs `Q`, `Q'` with trivial
action, taking the shuffle map with `Q` and then with `Q'`, followed by the map that the
associator `CirclePair.prodAssoc` induces on the chains of orbit spaces, is the associator of
chain complexes followed by the shuffle map of `Q` and `Q'`
(`TopPair.singularChainComplexFunctorShuffle`) and the shuffle map with the product pair. It is
`TopCat.singularChainComplexFunctorShuffleTopPair_assoc_tensorUnit`, transported along the Borel
homeomorphisms by `circleBorel.ofSubsetMap_comp_baseProdIso_inv_comp_associator`. -/
lemma baseShuffle_assoc :
    baseShuffle R P Q ▷ ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
        (ModuleCat.of R R)).obj Q' ≫
      baseShuffle R (prodObj P Q) Q' ≫
        ((TopPair.singularChainComplexFunctor _).obj _).map
          (base.map (prodAssoc P Q Q').hom) =
    (α_ _ _ _).hom ≫ (_ ◁ TopPair.singularChainComplexFunctorShuffle (ModuleCat.of R R)
        (ModuleCat.of R R) Q Q' (λ_ (ModuleCat.of R R)).hom) ≫
      baseShuffle R P (TopPair.ofSubset (Q.prodSubspace Q')) := by
  have e : (baseProdIso P Q).inv = TopPair.ofSubsetMap
      (TopPair.Hom.fst (baseProdIso P Q).inv : _ ⟶ baseSpace (prodObj P Q))
      (mapsTo_baseProdIso_inv_fst P Q) :=
    TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst _ _).symm
  have hn := TopCat.singularChainComplexFunctorShuffleTopPair_naturality_assoc
    (baseSpace P ⊗ Q.fst)
    (fst (baseSpace P) Q.fst ⁻¹' baseSubset P ∪ snd (baseSpace P) Q.fst ⁻¹' Set.range Q.map)
    (ModuleCat.of R R) (ModuleCat.of R R) (λ_ (ModuleCat.of R R)).hom
    (TopPair.Hom.fst (baseProdIso P Q).inv : _ ⟶ baseSpace (prodObj P Q))
    (mapsTo_baseProdIso_inv_fst P Q) (𝟙 Q')
    (((TopPair.singularChainComplexFunctor _).obj _).map
      ((baseProdIso (prodObj P Q) Q').inv ≫ base.map (prodAssoc P Q Q').hom))
  rw [← e, CategoryTheory.Functor.map_id, tensorHom_id, ← CategoryTheory.Functor.map_comp] at hn
  -- `hn` is stated with `TopPair.ofSubset (baseSubset _)`, which is `base.obj _`
  -- by definition (`circleBorel.base_obj`), so `rw` cannot use it or the next lemma.
  replace hn := hn.trans (congrArg (_ ≫ ((TopPair.singularChainComplexFunctor _).obj _).map ·)
    (ofSubsetMap_comp_baseProdIso_inv_comp_associator P Q Q'))
  rw [CategoryTheory.Functor.map_comp] at hn
  rw [baseShuffle_def, baseShuffle_def, baseShuffle_def]
  refine (congrArg (· ≫ _) (comp_whiskerRight _ _ _)).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_comp _ _ _).symm))).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hn).trans ?_)
  exact (reassoc_of% (TopCat.singularChainComplexFunctorShuffleTopPair_assoc_tensorUnit
    (C := ModuleCat.{u} R) (baseSpace P) (baseSubset P) Q Q'))
    (((TopPair.singularChainComplexFunctor _).obj _).map
      (baseProdIso P (TopPair.ofSubset (Q.prodSubspace Q'))).inv)

/-- The cross product $C(Z, Z') \otimes C(W, W') \to C(Z \times W, Z' \times W \cup Z \times W')$
of the chains of `circleChains.chainsFunctorZero` for pairs `Q` and `Q'`: the shuffle map
`TopPair.singularChainComplexFunctorShuffle` with the coefficients `R ⊗ R ≅ R`, through
`ChainComplex.extendZeroTensorObjExtendIso`. On the summand $C_p(Z, Z') \otimes C_q(W, W')$ it is
the shuffle map, with no sign
(`ChainComplex.ιTensorObj_extendZeroTensorObjExtendIso_hom_f`). -/
def chainsZeroCross :
    (chainsFunctorZero (ModuleCat.{u} R)).obj (ModuleCat.of R R, Q) ⊗
        (chainsFunctorZero (ModuleCat.{u} R)).obj (ModuleCat.of R R, Q') ⟶
      (chainsFunctorZero (ModuleCat.{u} R)).obj
        (ModuleCat.of R R, TopPair.ofSubset (Q.prodSubspace Q')) :=
  (ChainComplex.extendZeroTensorObjExtendIso 0 _ _).hom ≫
    extendMap (TopPair.singularChainComplexFunctorShuffle (ModuleCat.of R R) (ModuleCat.of R R) Q
      Q' (λ_ (ModuleCat.of R R)).hom) _

lemma chainsZeroCross_def :
    chainsZeroCross R Q Q' =
      (ChainComplex.extendZeroTensorObjExtendIso 0 _ _).hom ≫
        extendMap (TopPair.singularChainComplexFunctorShuffle (ModuleCat.of R R) (ModuleCat.of R R)
          Q Q' (λ_ (ModuleCat.of R R)).hom) _ :=
  (rfl)

/-- The product `circleChains.totalCross` is associative: taking the product with the chains of
`Q` and then with those of `Q'`, followed by the map that `CirclePair.prodAssoc` induces, is the
associator followed by `circleChains.chainsZeroCross` of `Q` and `Q'` and the product with the
chains of the product pair. It is `circleChains.totalShuffle_assoc` read in cochain degrees
through `ChainComplex.extendTensorObjExtendZeroIso_associativity`; on the summand
$C_p \otimes C_q(Z, Z') \otimes C_r(W, W')$ both sides are $(-1)^{q+r}$ times the shuffle maps. -/
lemma totalCross_assoc :
    totalCross R P Q ▷ (chainsFunctorZero (ModuleCat.{u} R)).obj (ModuleCat.of R R, Q') ≫
      totalCross R (prodObj P Q) Q' ≫
        (chainsFunctor (ModuleCat.{u} R)).map
          ((𝟙 _, forget.map (total.map (prodAssoc P Q Q').hom)) :
            (ModuleCat.of R R, _) ⟶ (ModuleCat.of R R, _)) =
    (α_ _ _ _).hom ≫ (_ ◁ chainsZeroCross R Q Q') ≫
      totalCross R P (TopPair.ofSubset (Q.prodSubspace Q')) := by
  have hA := ChainComplex.extendTensorObjExtendZeroIso_associativity 1
    (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
      (forget.obj (total.obj P)))
    (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj Q)
    (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj Q')
  have hn₁ := ChainComplex.extendTensorObjExtendZeroIso_hom_naturality 1 (totalShuffle R P Q)
    (𝟙 (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj Q'))
  have hn₂ := ChainComplex.extendTensorObjExtendZeroIso_hom_naturality 1
    (𝟙 (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
      (forget.obj (total.obj P))))
    (TopPair.singularChainComplexFunctorShuffle (ModuleCat.of R R) (ModuleCat.of R R) Q
      Q' (λ_ (ModuleCat.of R R)).hom)
  have hS := totalShuffle_assoc R P Q Q'
  rw [whiskerRight_eq_mapBifunctorMap, whiskerLeft_eq_mapBifunctorMap] at hS
  rw [extendMap_id] at hn₁ hn₂
  rw [ComplexShape.Embedding.uncurry_comp_extendFunctor_map_id_prod, totalCross_def,
    totalCross_def, totalCross_def, chainsZeroCross_def, comp_whiskerRight, whiskerLeft_comp]
  dsimp only [HomologicalComplex.tensorHom] at hn₁ hn₂ hA ⊢
  simp only [Category.assoc]
  rw [← tensorHom_id, ← tensorHom_id, ← id_tensorHom, ← id_tensorHom]
  simp only [tensorHom_eq_mapBifunctorMap]
  -- `erw`: the identities of the extended complexes are written with `chainsFunctorZero` in the
  -- goal and with `HomologicalComplex.extend` in `hn₁` and `hn₂`, and the associators with
  -- `α_` in the goal and `HomologicalComplex.associator` in `hA`.
  erw [reassoc_of% hn₁]
  rw [← extendMap_comp_assoc, ← extendMap_comp, Category.assoc, hS, extendMap_comp, extendMap_comp]
  erw [reassoc_of% hA, ← reassoc_of% hn₂]
  -- Both sides now agree up to the identification of `α_` with `HomologicalComplex.associator`.
  rfl

/-- The product `circleChains.baseCross` is associative: taking the product with the chains of
`Q` and then with those of `Q'`, followed by the map that `CirclePair.prodAssoc` induces, is the
associator followed by `circleChains.chainsZeroCross` of `Q` and `Q'` and the product with the
chains of the product pair. It is `circleChains.baseShuffle_assoc` read in cochain degrees
through `ChainComplex.extendTensorObjExtendZeroIso_associativity`; on the summand
$C_p \otimes C_q(Z, Z') \otimes C_r(W, W')$ both sides are $(-1)^{q+r}$ times the shuffle maps. -/
lemma baseCross_assoc :
    baseCross R P Q ▷ (chainsFunctorZero (ModuleCat.{u} R)).obj (ModuleCat.of R R, Q') ≫
      baseCross R (prodObj P Q) Q' ≫
        (chainsFunctor (ModuleCat.{u} R)).map
          ((𝟙 _, base.map (prodAssoc P Q Q').hom) :
            (ModuleCat.of R R, _) ⟶ (ModuleCat.of R R, _)) =
    (α_ _ _ _).hom ≫ (_ ◁ chainsZeroCross R Q Q') ≫
      baseCross R P (TopPair.ofSubset (Q.prodSubspace Q')) := by
  have hA := ChainComplex.extendTensorObjExtendZeroIso_associativity 1
    (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
      (base.obj P))
    (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj Q)
    (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj Q')
  have hn₁ := ChainComplex.extendTensorObjExtendZeroIso_hom_naturality 1 (baseShuffle R P Q)
    (𝟙 (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj Q'))
  have hn₂ := ChainComplex.extendTensorObjExtendZeroIso_hom_naturality 1
    (𝟙 (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
      (base.obj P)))
    (TopPair.singularChainComplexFunctorShuffle (ModuleCat.of R R) (ModuleCat.of R R) Q
      Q' (λ_ (ModuleCat.of R R)).hom)
  have hS := baseShuffle_assoc R P Q Q'
  rw [whiskerRight_eq_mapBifunctorMap, whiskerLeft_eq_mapBifunctorMap] at hS
  rw [extendMap_id] at hn₁ hn₂
  rw [ComplexShape.Embedding.uncurry_comp_extendFunctor_map_id_prod, baseCross_def,
    baseCross_def, baseCross_def, chainsZeroCross_def, comp_whiskerRight, whiskerLeft_comp]
  dsimp only [HomologicalComplex.tensorHom] at hn₁ hn₂ hA ⊢
  simp only [Category.assoc]
  rw [← tensorHom_id, ← tensorHom_id, ← id_tensorHom, ← id_tensorHom]
  simp only [tensorHom_eq_mapBifunctorMap]
  -- `erw`: the identities of the extended complexes are written with `chainsFunctorZero` in the
  -- goal and with `HomologicalComplex.extend` in `hn₁` and `hn₂`, and the associators with
  -- `α_` in the goal and `HomologicalComplex.associator` in `hA`.
  erw [reassoc_of% hn₁]
  rw [← extendMap_comp_assoc, ← extendMap_comp, Category.assoc, hS, extendMap_comp, extendMap_comp]
  erw [reassoc_of% hA, ← reassoc_of% hn₂]
  -- Both sides now agree up to the identification of `α_` with `HomologicalComplex.associator`.
  rfl

/-- **Associativity of the cross product**: for a circle pair `P` with pair $(Y, Y')$ and pairs
`Q`, `Q'` with pairs $(Z, Z')$, $(W, W')$ and the trivial action, taking the cross product with
the chains of `Q` and then with those of `Q'`, followed by the map that the associator
`CirclePair.prodAssoc` induces, agrees with the associator of the tensor product of complexes,
followed by the cross product `circleChains.chainsZeroCross` of the chains of `Q` and `Q'` and the
cross product with the chains of the product pair $(Z \times W, Z' \times W \cup Z \times W')$.

**Sign.** There is none. On $c \otimes z \otimes w$ with $z$ in $C_q(Z, Z')$ and $w$ in
$C_r(W, W')$, the left side gives the sign $(-1)^q (-1)^r$ of the two cross products, and the right
side the sign $(-1)^{q + r}$ of one cross product with a chain of degree $q + r$, since
`circleChains.chainsZeroCross` adds no sign. The moves of the second and third factors into the
cone (`CochainComplex.mapBifunctorMappingCone₁Iso`) add no sign either. -/
theorem crossProduct_assoc :
    crossProduct R P Q ▷ (chainsFunctorZero (ModuleCat.{u} R)).obj (ModuleCat.of R R, Q') ≫
      crossProduct R (prodObj P Q) Q' ≫ (circleChains R).map (prodAssoc P Q Q').hom =
    (α_ _ _ _).hom ≫ ((circleChains R).obj P ◁ chainsZeroCross R Q Q') ≫
      crossProduct R P (TopPair.ofSubset (Q.prodSubspace Q')) := by
  rw [circleChains_map, bifunctor_map, crossProduct_def, crossProduct_def, crossProduct_def]
  -- The two components are left as goals and closed after `h`: elaborated against the expected
  -- type at once, `totalCross_assoc` and `baseCross_assoc` exceed the heartbeat limit.
  have h := CochainComplex.mapBifunctorMappingCone₁Iso_hom_map_associativity
    ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P))
    ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, prodObj P Q))
    ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, prodObj (prodObj P Q) Q'))
    ((borelChainMap (ModuleCat.{u} R)).app
      (ModuleCat.of R R, prodObj P (TopPair.ofSubset (Q.prodSubspace Q'))))
    (chainsZeroCross R Q Q') (totalCross R P Q) (baseCross R P Q)
    (borelChainMap_whiskerRight_comp_baseCross R P Q) (totalCross R (prodObj P Q) Q')
    (baseCross R (prodObj P Q) Q') (borelChainMap_whiskerRight_comp_baseCross R (prodObj P Q) Q')
    _ _ ((borelChainMap (ModuleCat.{u} R)).naturality
      ((𝟙 _, (prodAssoc P Q Q').hom) : (ModuleCat.of R R, _) ⟶ (ModuleCat.of R R, _))).symm
    (totalCross R P (TopPair.ofSubset (Q.prodSubspace Q')))
    (baseCross R P (TopPair.ofSubset (Q.prodSubspace Q')))
    (borelChainMap_whiskerRight_comp_baseCross R P (TopPair.ofSubset (Q.prodSubspace Q')))
    ?_ ?_
  · exact h
  · exact totalCross_assoc R P Q Q'
  · exact baseCross_assoc R P Q Q'

end Assoc

section Transfer

/-- The shuffle map $C(Y, Y') \otimes C(Z, Z') \to C(Y \times Z, Y' \times Z \cup Y \times Z')$
of relative singular chains with coefficients in `R`, for the pair underlying `P`:
`TopPair.singularChainComplexFunctorShuffle` with the coefficients `R ⊗ R ≅ R`, whose
target is the pair underlying `CirclePair.prodObj P Q` (`CirclePair.forget_obj_prodObj`). -/
def pairShuffle :
    ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (forget.obj P) ⊗
        ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj Q ⟶
      ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (forget.obj (prodObj P Q)) :=
  TopPair.singularChainComplexFunctorShuffle (ModuleCat.of R R) (ModuleCat.of R R)
    (forget.obj P) Q (λ_ (ModuleCat.of R R)).hom

lemma pairShuffle_def :
    pairShuffle R P Q =
      TopPair.singularChainComplexFunctorShuffle (ModuleCat.of R R) (ModuleCat.of R R)
        (forget.obj P) Q (λ_ (ModuleCat.of R R)).hom :=
  (rfl)

/-- The product $C(Y, Y') \otimes C(Z, Z') \to C(Y \times Z, Y' \times Z \cup Y \times Z')$ of
the chains of `circleChains.chainsFunctor` and `circleChains.chainsFunctorZero`, for the pair
underlying `P`: `circleChains.pairShuffle` through `ChainComplex.extendTensorObjExtendZeroIso`.
As for `circleChains.totalCross`, on the summand $C_p(Y, Y') \otimes C_q(Z, Z')$ it is $(-1)^q$
times the shuffle map (`ChainComplex.ιTensorObj_extendTensorObjExtendZeroIso_hom_f`). -/
def pairCross :
    (chainsFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R, forget.obj P) ⊗
        (chainsFunctorZero (ModuleCat.{u} R)).obj (ModuleCat.of R R, Q) ⟶
      (chainsFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R, forget.obj (prodObj P Q)) :=
  (ChainComplex.extendTensorObjExtendZeroIso 1 _ _).hom ≫ extendMap (pairShuffle R P Q) _

lemma pairCross_def :
    pairCross R P Q =
      (ChainComplex.extendTensorObjExtendZeroIso 1 _ _).hom ≫ extendMap (pairShuffle R P Q) _ :=
  (rfl)

section Naturality

variable {P Q} {P' : CirclePair.{u}} {Q' : TopPair.{u}}

/-- `circleChains.pairShuffle` is natural in the circle pair and the pair. -/
@[reassoc]
lemma pairShuffle_naturality (f : P ⟶ P') (f' : Q ⟶ Q') :
    (((TopPair.singularChainComplexFunctor _).obj (ModuleCat.of R R)).map (forget.map f) ⊗ₘ
        ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map f') ≫
      pairShuffle R P' Q' =
    pairShuffle R P Q ≫ ((TopPair.singularChainComplexFunctor _).obj _).map
      (forget.map (prodMap f f')) := by
  rw [pairShuffle_def, pairShuffle_def, forget_map_prodMap]
  exact TopPair.singularChainComplexFunctorShuffle_naturality _ _ _ (forget.map f) f'

/-- `circleChains.pairCross` is natural in the circle pair and the pair. -/
@[reassoc]
lemma pairCross_naturality (f : P ⟶ P') (f' : Q ⟶ Q') :
    ((chainsFunctor (ModuleCat.{u} R)).map
        ((𝟙 _, forget.map f) : (ModuleCat.of R R, _) ⟶ (ModuleCat.of R R, _)) ⊗ₘ
        (chainsFunctorZero (ModuleCat.{u} R)).map
          ((𝟙 _, f') : (ModuleCat.of R R, Q) ⟶ (ModuleCat.of R R, Q'))) ≫
      pairCross R P' Q' =
    pairCross R P Q ≫ (chainsFunctor (ModuleCat.{u} R)).map
      ((𝟙 _, forget.map (prodMap f f')) : (ModuleCat.of R R, _) ⟶ (ModuleCat.of R R, _)) := by
  rw [ComplexShape.Embedding.uncurry_comp_extendFunctor_map_id_prod,
    ComplexShape.Embedding.uncurry_comp_extendFunctor_map_id_prod,
    ComplexShape.Embedding.uncurry_comp_extendFunctor_map_id_prod, pairCross_def, pairCross_def,
    tensorHom_eq_mapBifunctorMap, ChainComplex.extendTensorObjExtendZeroIso_hom_naturality_assoc,
    ← extendMap_comp, Category.assoc, ← extendMap_comp]
  congr 2
  exact pairShuffle_naturality R f f'

end Naturality

/-- The shuffle map `circleChains.totalShuffle` followed by the projection
$E(Y \times Z) \to Y \times Z$ is the projection $E(Y) \to Y$ tensored with the chains of `Q`,
followed by the shuffle map of the pairs $(Y, Y')$ and $(Z, Z')$. -/
@[reassoc]
lemma totalShuffle_comp_map_proj :
    totalShuffle R P Q ≫ ((TopPair.singularChainComplexFunctor _).obj _).map
        (forget.map (proj.app (prodObj P Q)) : _ ⟶ forget.obj (prodObj P Q)) =
      ((TopPair.singularChainComplexFunctor _).obj _).map
          (forget.map (proj.app P) : _ ⟶ forget.obj P) ▷ _ ≫
        pairShuffle R P Q := by
  have h := TopPair.singularChainComplexFunctorShuffle_naturality (ModuleCat.of R R)
    (ModuleCat.of R R) (λ_ (ModuleCat.of R R)).hom
    (forget.map (proj.app P) : forget.obj (total.obj P) ⟶ forget.obj P) (𝟙 Q)
  simp only [CategoryTheory.Functor.map_id, tensorHom_id] at h
  -- `forget.obj (total.obj P)` is `TopPair.ofSubset (totalSubset P)` only by definition
  -- (`circleBorel.forget_obj_total`), so `rw` cannot match the source of `h`, nor reassociate
  -- after that.
  erw [TopPair.singularChainComplexFunctorShuffle_ofSubset_left, Category.assoc,
    ← CategoryTheory.Functor.map_comp] at h
  rw [totalShuffle_def, pairShuffle_def]
  -- The goal is presented with `forget.obj (total.obj P)` and `forget.obj (prodObj P Q)`, and `h`
  -- with the `TopPair.ofSubset` they are by definition, so `rw` cannot use `h` or reassociate.
  refine Eq.trans ?_ h.symm
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  rw [← CategoryTheory.Functor.map_comp, totalProdIso_inv_comp_proj_app]
  congr 1
  refine (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ ?_).symm
  rw [tensorHom_id, id_whiskerRight]
  -- The source of `forget.map (proj.app P)` is `forget.obj (total.obj P)`, whose ambient space is
  -- `totalSpace P` only by definition, so `rw` cannot cancel the identity.
  refine (Category.id_comp _).trans ?_
  rw [TopPair.Hom.fst_id]
  congr 1
  exact ConcreteCategory.hom_ext _ _ fun x ↦ proj_app_fst_apply x

/-- The product `circleChains.totalCross` followed by the projection
$E(Y \times Z) \to Y \times Z$ is the projection $E(Y) \to Y$ tensored with the chains of `Q`,
followed by the product `circleChains.pairCross`. -/
@[reassoc]
lemma totalCross_comp_chainsFunctor_map_proj :
    totalCross R P Q ≫ (chainsFunctor (ModuleCat.{u} R)).map
        ((𝟙 _, forget.map (proj.app (prodObj P Q))) :
          (ModuleCat.of R R, forget.obj (total.obj (prodObj P Q))) ⟶
            (ModuleCat.of R R, forget.obj (prodObj P Q))) =
      (chainsFunctor (ModuleCat.{u} R)).map
          ((𝟙 _, forget.map (proj.app P)) :
            (ModuleCat.of R R, forget.obj (total.obj P)) ⟶ (ModuleCat.of R R, forget.obj P)) ▷
          (chainsFunctorZero (ModuleCat.{u} R)).obj (ModuleCat.of R R, Q) ≫
        pairCross R P Q := by
  have h := ChainComplex.extendTensorObjExtendZeroIso_hom_naturality 1
    (((TopPair.singularChainComplexFunctor _).obj (ModuleCat.of R R)).map
      (forget.map (proj.app P) : _ ⟶ forget.obj P))
    (𝟙 (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj Q))
  rw [extendMap_id] at h
  rw [ComplexShape.Embedding.uncurry_comp_extendFunctor_map_id_prod,
    ComplexShape.Embedding.uncurry_comp_extendFunctor_map_id_prod, totalCross_def, pairCross_def,
    whiskerRight_eq_mapBifunctorMap]
  -- `h` is stated with `HomologicalComplex.tensorHom` and the goal with `mapBifunctorMap`, which
  -- agree only after unfolding (as in `borelChainMap_whiskerRight_comp_baseCross`).
  erw [reassoc_of% h]
  rw [Category.assoc, ← extendMap_comp, ← extendMap_comp]
  congr 2
  exact (totalShuffle_comp_map_proj R P Q).trans (congrArg (· ≫ _) (tensorHom_id _ _).symm)

/-- **The transfer of a cross product**: for a circle pair `P` with pair $(Y, Y')$ and a pair `Q`
with pair $(Z, Z')$, the cross product followed by the transfer `circleChains.transfer` of the
product $(Y \times Z, Y' \times Z \cup Y \times Z')$ is the transfer of `P` tensored with the
chains of `Q`, followed by the isomorphism `CochainComplex.mapBifunctorShift₁Iso`
$C(Y, Y')[1] \otimes C(Z, Z') \cong (C(Y, Y') \otimes C(Z, Z'))[1]$ and the product
`circleChains.pairCross`, shifted by one.

**Sign.** `CochainComplex.mapBifunctorShift₁Iso` shifts the first factor and adds no sign, and
both transfers contain the third map of the mapping cone triangle
(`CochainComplex.mappingCone.triangle`) with Mathlib's sign. On a factor $z$ in $C_q(Z, Z')$, the
cross product and `circleChains.pairCross` are both $(-1)^q$ times the shuffle maps: the Koszul
sign of the shift by one in `circleChains.chainsFunctor` passing $z$ (see
`circleChains.crossProduct`). So both sides send $c \otimes z$ to $(-1)^q$ times the shuffle map
applied to $\pi^!(c) \otimes z$, where $\pi^!$ is the transfer of `P`. -/
theorem transfer_crossProduct :
    crossProduct R P Q ≫ (transfer R).app (prodObj P Q) =
      (transfer R).app P ▷ (chainsFunctorZero (ModuleCat.{u} R)).obj (ModuleCat.of R R, Q) ≫
        (CochainComplex.mapBifunctorShift₁Iso _ _ (curriedTensor (ModuleCat.{u} R)) 1).hom ≫
          (pairCross R P Q)⟦(1 : ℤ)⟧' := by
  have hnat := CochainComplex.mapBifunctorShift₁Iso_hom_naturality₁
    ((chainsFunctor (ModuleCat.{u} R)).map
      ((𝟙 _, forget.map (proj.app P)) :
        (ModuleCat.of R R, forget.obj (total.obj P)) ⟶ (ModuleCat.of R R, forget.obj P)))
    ((chainsFunctorZero (ModuleCat.{u} R)).obj (ModuleCat.of R R, Q))
    (curriedTensor (ModuleCat.{u} R)) 1
  rw [← whiskerRight_eq_mapBifunctorMap, ← whiskerRight_eq_mapBifunctorMap] at hnat
  rw [transfer_app, transfer_app, bifunctorTransfer_app, bifunctorTransfer_app]
  -- Reduce the projections `(M, P).1` and `(M, P).2` that `bifunctorTransfer_app` leaves.
  dsimp only
  -- The cone is presented as `(bifunctor _).obj (M, P)` here and as `(circleChains R).obj P` in
  -- `crossProduct_triangle_mor₃`, so `rw` cannot match it.
  erw [comp_whiskerRight, Category.assoc, crossProduct_triangle_mor₃_assoc, Category.assoc,
    Category.assoc]
  rw [← CategoryTheory.Functor.map_comp, totalCross_comp_chainsFunctor_map_proj,
    CategoryTheory.Functor.map_comp]
  exact (congrArg (_ ≫ ·) ((reassoc_of% hnat) ((pairCross R P Q)⟦(1 : ℤ)⟧'))).symm.trans
    (Category.assoc _ _ _).symm

end Transfer

end circleChains

end SymplecticGeometry
