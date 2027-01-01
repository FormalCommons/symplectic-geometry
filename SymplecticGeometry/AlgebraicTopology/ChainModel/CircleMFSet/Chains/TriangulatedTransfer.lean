/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.Embedding.TruncateCocycle
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Section
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Transfer
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Simplicial
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.ToSimplicial
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Basic

/-!
# The transfer through a triangulation, into the chains of the Borel total space

Let `Y` be a circle MF-set, `X` a space with an action of the circle, and $F = ES^1$. For a
circle pair `P` with ambient space `X`, such as the pair $(X, \emptyset)$, the product
$E(X) = X \times F$ is its Borel total space (`SymplecticGeometry.circleBorel.totalSpace`).
Fix a section `e` of the family of equivariant maps of `Y` to `F`
(`CircleMFSet/Chains/Section.lean`), an ordered triangulation `τ` of the MF-set of total cells
`Y.toMFSet`, and an orientation `w` of the model circle. Since `Y.toMFSet` is an MF-set in
universe `0`, and `SymplecticGeometry.MFSet.simplicialChainsIso` compares its chains with
singular chains in one universe, the circle MF-set, the space, the pair and the ring are in
universe `0`, as for
`SymplecticGeometry.CircleMFSet.simplexFundamentalChain`.

An equivariant chain of `Y` on `X` of degree `n` is sent to a singular chain of $E(X)$ of degree
`n + 1` by the composite (`SymplecticGeometry.CircleMFSet.transferTriangulation`) of

* the pairing with `e` (`SymplecticGeometry.CircleMFSet.pairSection`), to the equivariant chains
  on $X \times F$;
* the transfer `SymplecticGeometry.CircleMFSet.transfer` for the orientation `w`, to the chains of
  `Y.toMFSet` on $X \times F$;
* the chain map `SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial` of `τ`, and the
  isomorphism `SymplecticGeometry.MFSet.simplicialChainsIso` of the chains of the standard
  simplicial MF-set with singular chains.

It is a morphism of complexes into the truncation of the singular chains of $X \times F$, and its
component in degree `0` is killed by the differential from degree `1` to degree `0`
(`SymplecticGeometry.CircleMFSet.transferTriangulation_f_zero_comp_d`), since the transfer is
(`SymplecticGeometry.CircleMFSet.transfer_f_zero_comp_d`). Followed by the quotient map to the
relative chains of the Borel total pair of `P`, and with the equivariant chains read as
`SymplecticGeometry.circleChains.baseChains` places chains (degree `n` in cochain degree
$-(n+1)$) and the chains of the total pair as `SymplecticGeometry.circleChains.chainsFunctor … 1`
places them in the cone `SymplecticGeometry.circleChains R` (degree `m` in cochain degree
$1 - m$), it is therefore a cocycle of degree `1`, with the sign $(-1)^{n+1}$ on the component
from degree `n` (`SymplecticGeometry.CircleMFSet.transferTriangulationCocycle`, built from
`ChainComplex.extendTruncateCochain`). This is the component in the chains of the total space of
the chain map into the cone in the proof of [Pardon2016, Lemma 8.7.10].

Followed by the map of chains of the first projection $X \times F \to X$, the composite is the
transfer for `X` followed by the triangulation map of `τ` for `X`
(`SymplecticGeometry.CircleMFSet.transferTriangulation_comp_truncate_map_fst`). So, followed by
the map of chains of the projection $E(X) \to X$ (`SymplecticGeometry.circleBorel.proj`), the
cocycle is the cochain of the transfer for `X` followed by the triangulation map of `τ` for `X`
(`SymplecticGeometry.CircleMFSet.transferTriangulationCocycle_comp_proj`): the projection
undoes the pairing (`SymplecticGeometry.CircleMFSet.pairSection_comp_equivariantFamilyMap_fst`),
and the transfer, the triangulation map, the isomorphism with singular chains and the quotient
map are natural in the space.

## Main definitions

* `SymplecticGeometry.CircleMFSet.transferTriangulation`: the composite above, a morphism of
  complexes into the truncation of the singular chains of $X \times F$.
* `SymplecticGeometry.CircleMFSet.transferTriangulationCocycle`: the cocycle of degree `1` from
  the equivariant chains to the relative chains of the Borel total pair.

## Main results

* `SymplecticGeometry.CircleMFSet.transferTriangulation_comp_truncate_map_fst`: the composite
  with the chains of the first projection $X \times F \to X$.
* `SymplecticGeometry.CircleMFSet.transferTriangulationCocycle_v`: the components of the cocycle.
* `SymplecticGeometry.CircleMFSet.transferTriangulationCocycle_comp_proj`: the composite of the
  cocycle with the chains of the projection $E(X) \to X$.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

open CategoryTheory CochainComplex.HomComplex ComplexShape TauCeti
open scoped CategoryTheory.Prod

namespace SymplecticGeometry

open circleBorel

namespace CircleMFSet

variable {Y : CircleMFSet.{0}}

section Space

variable (X : Type) [TopologicalSpace X] [MulAction Circle X] (R : Type) [CommRing R]
  (e : (Y.equivariantFamily (ULift.{0} circleUniversalSpace)).Section)
  (τ : Y.toMFSet.Triangulation) (hτ : τ.IsOrdered) (w : PLCell.circle.orientation ⊤)

/-- **The transfer through a triangulation, into the chains of `X × F`.** For a space `X` with
an action of the circle, a section `e` of the family of equivariant maps of `Y` to $F = ES^1$, an
ordered triangulation `τ` of `Y.toMFSet` and an orientation `w` of the model circle: the pairing
with `e`, the transfer for `w` on $X \times F$, the triangulation map of `τ` and the isomorphism
with singular chains. In degree `n` it maps the equivariant chains of degree `n` to the singular
chains of degree `n + 1` of $X \times F$. -/
def transferTriangulation :
    Y.chains X R ⟶ ChainComplex.truncate.obj
      ((singularChains R).obj (TopCat.of (X × ULift.{0} circleUniversalSpace))) :=
  MFSet.Family.chainsMap R (pairSection X e) ≫
    transfer (X × ULift.{0} circleUniversalSpace) R w ≫
      ChainComplex.truncate.map (τ.chainsToSimplicial _ R hτ ≫
        (MFSet.simplicialChainsIso (TopCat.of (X × ULift.{0} circleUniversalSpace)) R).hom)

lemma transferTriangulation_def :
    transferTriangulation X R e τ hτ w =
      MFSet.Family.chainsMap R (pairSection X e) ≫
        transfer (X × ULift.{0} circleUniversalSpace) R w ≫
          ChainComplex.truncate.map (τ.chainsToSimplicial _ R hτ ≫
            (MFSet.simplicialChainsIso (TopCat.of (X × ULift.{0} circleUniversalSpace)) R).hom) :=
  (rfl)

/-- `transferTriangulation` in degree `0` is killed by the differential of the singular chains
from degree `1` to degree `0`, since the transfer is (`transfer_f_zero_comp_d`). -/
@[reassoc (attr := simp)]
theorem transferTriangulation_f_zero_comp_d :
    (transferTriangulation X R e τ hτ w).f 0 ≫
      ((singularChains R).obj (TopCat.of (X × ULift.{0} circleUniversalSpace))).d 1 0 = 0 := by
  rw [transferTriangulation_def, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    ChainComplex.truncate_map_f, Category.assoc, Category.assoc, HomologicalComplex.Hom.comm,
    transfer_f_zero_comp_d_assoc, Limits.zero_comp, Limits.comp_zero]

/-- `transferTriangulation` followed by the map of singular chains of the first projection
$X \times F \to X$ is the transfer for `X` followed by the triangulation map of `τ` and the
isomorphism with singular chains: the projection undoes the pairing with the section, and the
other maps are natural in the space. -/
theorem transferTriangulation_comp_truncate_map_fst :
    transferTriangulation X R e τ hτ w ≫ ChainComplex.truncate.map ((singularChains R).map
        (TopCat.ofHom (X := TopCat.of (X × ULift.{0} circleUniversalSpace)) (Y := TopCat.of X)
          ContinuousMap.fst)) =
      transfer X R w ≫ ChainComplex.truncate.map
        (τ.chainsToSimplicial _ R hτ ≫ (MFSet.simplicialChainsIso (TopCat.of X) R).hom) := by
  have hfst : ∀ (c : Circle) (x : X × ULift.{0} circleUniversalSpace),
      ContinuousMap.fst (c • x) = c • ContinuousMap.fst x := fun _ _ => rfl
  rw [transferTriangulation_def, Category.assoc, Category.assoc, ← Functor.map_comp,
    Category.assoc, ← MFSet.chainsMap_comp_simplicialChainsIso_hom, TopCat.hom_ofHom,
    ← MFSet.Triangulation.chainsMap_comp_chainsToSimplicial_assoc, Functor.map_comp,
    reassoc_of% (transfer_comp_truncate_map_chainsMap w _ hfst),
    ← MFSet.Family.chainsMap_comp_assoc, pairSection_comp_equivariantFamilyMap_fst,
    MFSet.Family.chainsMap_id, Category.id_comp]

end Space

attribute [local instance] CirclePair.mulAction

variable (P : CirclePair.{0}) (R : Type) [CommRing R]
  (e : (Y.equivariantFamily (ULift.{0} circleUniversalSpace)).Section)
  (τ : Y.toMFSet.Triangulation) (hτ : τ.IsOrdered) (w : PLCell.circle.orientation ⊤)

/-- **The cocycle of the transfer through a triangulation.** For a circle pair `P` with ambient
space `X`: the morphism `transferTriangulation X R e τ hτ w` to the singular chains of
$X \times F$, which is the Borel total space $E(X)$, followed by the quotient map to the relative
chains of the Borel total pair of `P`, as a cocycle of degree `1` from the equivariant chains of
`Y` on `X`, with degree `n` in cochain degree $-(n+1)$, to the relative chains of the total pair
placed as `circleChains.chainsFunctor … 1` places them, degree `m` in cochain degree $1 - m$: the
cochain `ChainComplex.extendTruncateCochain` of `transferTriangulation`, followed by the
identification of $X \times F$ with the ambient space of the total pair
(`circleBorel.forget_obj_total_fst`) and `circleChains.chainsFunctorπ`. Its component from
cochain degree $-(n+1)$ is $(-1)^{n+1}$ times the component of `transferTriangulation` in degree
`n` (`transferTriangulationCocycle_v`). -/
def transferTriangulationCocycle :
    Cocycle ((Y.chains (CirclePair.forget.obj P).fst R).extend (embeddingUpIntLE (-1)))
      ((circleChains.chainsFunctor (ModuleCat.{0} R) 1).obj
        (ModuleCat.of R R, CirclePair.forget.obj (total.obj P))) 1 :=
  Cocycle.mk ((ChainComplex.extendTruncateCochain
      (transferTriangulation (CirclePair.forget.obj P).fst R e τ hτ w)).comp
      (Cochain.ofHom (HomologicalComplex.extendMap
        ((singularChains R).map (eqToHom (forget_obj_total_fst P).symm)) (embeddingUpIntLE 1) ≫
          circleChains.chainsFunctorπ R 1 (CirclePair.forget.obj (total.obj P))))
      (add_zero 1)) 2 rfl (by
    rw [δ_comp_ofHom, ChainComplex.δ_extendTruncateCochain _
      (transferTriangulation_f_zero_comp_d _ R e τ hτ w), Cochain.zero_comp])

/-- The cocycle of the transfer through a triangulation is the cochain
`ChainComplex.extendTruncateCochain` of `transferTriangulation`, followed by the identification
of $X \times F$ with the ambient space of the total pair and the quotient map
`circleChains.chainsFunctorπ` to the relative chains of the Borel total pair. -/
theorem transferTriangulationCocycle_coe :
    (transferTriangulationCocycle P R e τ hτ w : Cochain _ _ 1) =
      (ChainComplex.extendTruncateCochain
          (transferTriangulation (CirclePair.forget.obj P).fst R e τ hτ w)).comp
        (Cochain.ofHom (HomologicalComplex.extendMap
          ((singularChains R).map (eqToHom (forget_obj_total_fst P).symm)) (embeddingUpIntLE 1) ≫
            circleChains.chainsFunctorπ R 1 (CirclePair.forget.obj (total.obj P))))
        (add_zero 1) :=
  (rfl)

/-- **The components of the cocycle of the transfer through a triangulation**: from the cochain
degree $-(n+1)$ of the equivariant chains of degree `n` to the cochain degree $-n$ of the
relative chains of degree `n + 1`, it is $(-1)^{n+1}$ times the component of
`transferTriangulation` in degree `n`, read through the identifications of the terms of the
extensions, followed by the identification of $X \times F$ with the ambient space of the total
pair and the quotient map to the relative chains. -/
theorem transferTriangulationCocycle_v (n : ℕ) {p q : ℤ} (hp : (embeddingUpIntLE (-1)).f n = p)
    (hq : (embeddingUpIntLE 1).f (n + 1) = q) (hpq : p + 1 = q) :
    (transferTriangulationCocycle P R e τ hτ w : Cochain _ _ 1).v p q hpq =
      ((n : ℤ) + 1).negOnePow •
        (((Y.chains (CirclePair.forget.obj P).fst R).extendXIso _ hp).hom ≫
          (transferTriangulation (CirclePair.forget.obj P).fst R e τ hτ w).f n ≫
            (((singularChains R).obj (TopCat.of
              ((CirclePair.forget.obj P).fst × ULift.{0} circleUniversalSpace))).extendXIso _
                hq).inv ≫
              (HomologicalComplex.extendMap
                ((singularChains R).map (eqToHom (forget_obj_total_fst P).symm))
                (embeddingUpIntLE 1)).f q ≫
              (circleChains.chainsFunctorπ R 1 (CirclePair.forget.obj (total.obj P))).f q) := by
  rw [transferTriangulationCocycle_coe, Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
    ChainComplex.extendTruncateCochain_v _ n hp hq hpq, Units.smul_def, Units.smul_def,
    Preadditive.zsmul_comp, Category.assoc, Category.assoc, HomologicalComplex.comp_f]

/-- **The cocycle of the transfer through a triangulation, followed by the projection to `X`.**
Followed by the map of relative chains of the projection $E(X) \to X$ of Borel pairs, the cocycle
`transferTriangulationCocycle P R e τ hτ w` is the cochain `ChainComplex.extendTruncateCochain` of
the transfer for `X` followed by the triangulation map of `τ` and the isomorphism with singular
chains, followed by the quotient map to the relative chains of `P`. So its component from the
cochain degree of degree `n` is $(-1)^{n+1}$ times the transfer for `X` followed by the
triangulation map of `τ` for `X`, in degree `n` (`ChainComplex.extendTruncateCochain_v`). -/
theorem transferTriangulationCocycle_comp_proj :
    (transferTriangulationCocycle P R e τ hτ w : Cochain _ _ 1).comp
        (Cochain.ofHom ((circleChains.chainsFunctor (ModuleCat.{0} R) 1).map
          (𝟙 (ModuleCat.of R R) ×ₘ CirclePair.forget.map (proj.app P)))) (add_zero 1) =
      (ChainComplex.extendTruncateCochain (transfer (CirclePair.forget.obj P).fst R w ≫
          ChainComplex.truncate.map (τ.chainsToSimplicial _ R hτ ≫
            (MFSet.simplicialChainsIso (CirclePair.forget.obj P).fst R).hom))).comp
        (Cochain.ofHom (circleChains.chainsFunctorπ R 1 (CirclePair.forget.obj P)))
        (add_zero 1) := by
  -- The identification of `X × F` with the Borel total space, followed by the projection of
  -- Borel pairs, is the first projection of the product.
  have hproj : eqToHom (forget_obj_total_fst P).symm ≫
      TopPair.Hom.fst (CirclePair.forget.map (proj.app P)) =
      TopCat.ofHom
        (X := TopCat.of ((CirclePair.forget.obj P).fst × ULift.{0} circleUniversalSpace))
        ContinuousMap.fst :=
    ConcreteCategory.hom_ext _ _ fun x => proj_app_fst_apply x
  rw [transferTriangulationCocycle_coe, Cochain.comp_assoc_of_third_is_zero_cochain,
    ← Cochain.ofHom_comp, Category.assoc, circleChains.chainsFunctorπ_naturality,
    ← Category.assoc, ← HomologicalComplex.extendMap_comp, ← Functor.map_comp, hproj,
    Cochain.ofHom_comp, ← Cochain.comp_assoc_of_third_is_zero_cochain,
    ChainComplex.extendTruncateCochain_comp_ofHom_extendMap,
    transferTriangulation_comp_truncate_map_fst]
  -- `circleChains.chainsFunctorπ_naturality` writes its target pair as the image of `P` under
  -- the identity functor, the target of `proj.app P`.
  rfl

end CircleMFSet

end SymplecticGeometry
