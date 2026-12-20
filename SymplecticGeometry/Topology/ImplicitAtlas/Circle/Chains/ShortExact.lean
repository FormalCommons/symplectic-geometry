/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Category.CirclePair.EmptySubspace
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Comparison
import SymplecticGeometry.AlgebraicTopology.Singular.Triple
import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Sequence
import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact

/-!
# Short exact sequences of equivariant chains of a circle pair

For a circle pair `P` with pair $(Y, Y')$, the equivariant maps of circle pairs
$(Y', \emptyset) \to (Y, \emptyset) \to (Y, Y')$ (`CirclePair.sndPairHom P` and
`CirclePair.fstPairHom P`) induce short exact sequences of the cones `circleChains R`
(`SymplecticGeometry.shortExact_circleChains_map_sndPairHom_map_fstPairHom`) and of the shifted
chains of the orbit pairs `circleChains.baseChains R`
(`SymplecticGeometry.circleChains.shortExact_baseChains_map_sndPairHom_map_fstPairHom`).

The Borel constructions of the three circle pairs are, up to isomorphism, the pairs of the triples
$(E(Y), E(Y'), \emptyset)$ and $(B(Y), B(Y'), \emptyset)$: the maps of ambient spaces that
`CirclePair.sndPairHom P` induces are embeddings, those of `CirclePair.fstPairHom P` are
homeomorphisms, and the image of the composite is the subspace $E(Y')$, respectively $B(Y')$.
So the relative singular chains of the three pairs form short exact sequences
(`TopPair.shortExact_singularChainComplexFunctor_obj_map`, from Tau Ceti's
`TauCeti.TopTriple.shortExact_singularChainComplexShortComplex`). Extension by zero keeps them
short exact (Tau Ceti's `CategoryTheory.ShortComplex.ShortExact.extend`), which gives the
statement for `circleChains.baseChains R`. The Borel projection `circleChains.borelChainMap` is a
morphism from the sequence of the total pairs to that of the orbit pairs, and Tau Ceti's
`CochainComplex.mappingCone.shortExact_mapShortComplex` makes the sequence of their mapping
cones, the values of `circleChains R`, short exact.

## Main results

* `SymplecticGeometry.shortExact_circleChains_map_sndPairHom_map_fstPairHom`: the sequence
  `(circleChains R).obj (sndPair P) ⟶ (circleChains R).obj (fstPair P) ⟶ (circleChains R).obj P`
  is short exact.
* `SymplecticGeometry.circleChains.shortExact_baseChains_map_sndPairHom_map_fstPairHom`: the same
  for `circleChains.baseChains R`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016] (equivariant homology
  of pairs through the Borel construction).
* [S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*][EilenbergSteenrod1952],
  Chapters I–III, the exact sequence of a triple.
-/

public section

noncomputable section

universe u

namespace SymplecticGeometry

open CategoryTheory Limits CirclePair circleBorel
open scoped CategoryTheory.Prod

namespace circleChains

variable (P : CirclePair.{u})

/-! ### The Borel pairs of `(Y', ∅) ⟶ (Y, ∅) ⟶ (Y, Y')` -/

private instance isIso_fst_forget_map_fstPairHom :
    IsIso (TopPair.Hom.fst (forget.map (fstPairHom P))) := by
  rw [fst_forget_map_fstPairHom]
  exact inferInstanceAs (IsIso (𝟙 (forget.obj P).fst))

private lemma isEmbedding_fst_forget_map_sndPairHom :
    Topology.IsEmbedding (TopPair.Hom.fst (forget.map (sndPairHom P))) := by
  rw [fst_forget_map_sndPairHom]
  exact (forget.obj P).isEmbedding_map

private instance isIso_fst_forget_map_total_map_fstPairHom :
    IsIso (TopPair.Hom.fst (forget.map (total.map (fstPairHom P)))) := by
  rw [total_map_fst]
  exact isIso_totalSpaceMap

private instance isIso_fst_base_map_fstPairHom :
    IsIso (TopPair.Hom.fst (base.map (fstPairHom P))) := by
  rw [base_map_fst]
  exact isIso_baseSpaceMap

/-- The image of $E(Y') \to E(Y)$ is $E(Y')$. -/
private lemma range_fst_forget_map_total_map :
    Set.range (TopPair.Hom.fst (forget.map (total.map (sndPairHom P)) ≫
      forget.map (total.map (fstPairHom P)))) = Set.range (forget.obj (total.obj P)).map := by
  rw [← Functor.map_comp, ← Functor.map_comp, total_map_fst]
  refine range_totalSpaceMap.trans ?_
  rw [fst_forget_map_sndPairHom_comp_fstPairHom]
  exact (Set.ext fun z ↦ (mem_totalSubset_iff z).symm).trans
    (TopPair.range_ofSubset_map (B := totalSubset P)).symm

/-- The image of $B(Y') \to B(Y)$ is $B(Y')$. -/
private lemma range_fst_base_map :
    Set.range (TopPair.Hom.fst (base.map (sndPairHom P) ≫ base.map (fstPairHom P))) =
      Set.range (base.obj P).map := by
  rw [← Functor.map_comp, base_map_fst]
  refine range_baseSpaceMap.trans ?_
  rw [range_totalSpaceMap, fst_forget_map_sndPairHom_comp_fstPairHom]
  exact (congrArg (quotientMap P '' ·) (Set.ext fun z ↦ (mem_totalSubset_iff z).symm)).trans
    ((baseSubset_def P).symm.trans (TopPair.range_ofSubset_map (B := baseSubset P)).symm)

variable (C : Type*) [Category* C] [HasCoproducts.{u} C] [Abelian C] (M : C)

/-- The relative singular chains of the Borel total pairs form a short complex. -/
private lemma total_zero :
    ((TopPair.singularChainComplexFunctor C).obj M).map (forget.map (total.map (sndPairHom P))) ≫
      ((TopPair.singularChainComplexFunctor C).obj M).map
        (forget.map (total.map (fstPairHom P))) = 0 := by
  rw [← Functor.map_comp]
  exact TopPair.singularChainComplexFunctor_obj_map_eq_zero M _
    (range_fst_forget_map_total_map P).subset

/-- The relative singular chains of the Borel orbit pairs form a short complex. -/
private lemma base_zero :
    ((TopPair.singularChainComplexFunctor C).obj M).map (base.map (sndPairHom P)) ≫
      ((TopPair.singularChainComplexFunctor C).obj M).map (base.map (fstPairHom P)) = 0 := by
  rw [← Functor.map_comp]
  exact TopPair.singularChainComplexFunctor_obj_map_eq_zero M _ (range_fst_base_map P).subset

private lemma shortExact_total : (ShortComplex.mk _ _ (total_zero P C M)).ShortExact :=
  TopPair.shortExact_singularChainComplexFunctor_obj_map M
    (total_map_fst (sndPairHom P) ▸ isEmbedding_totalSpaceMap
      (isEmbedding_fst_forget_map_sndPairHom P))
    (fun b ↦ isEmptyElim b) (range_fst_forget_map_total_map P) _

private lemma shortExact_base : (ShortComplex.mk _ _ (base_zero P C M)).ShortExact :=
  TopPair.shortExact_singularChainComplexFunctor_obj_map M
    (base_map_fst (sndPairHom P) ▸ isEmbedding_baseSpaceMap
      (isEmbedding_fst_forget_map_sndPairHom P))
    (fun b ↦ isEmptyElim b) (range_fst_base_map P) _

/-! ### The sequences of extended chains and their map -/

/-- The extended relative singular chains of the Borel total pairs, as a short complex. -/
private def totalShortComplex : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk ((chainsFunctor C 1).map (𝟙 M ×ₘ forget.map (total.map (sndPairHom P))))
    ((chainsFunctor C 1).map (𝟙 M ×ₘ forget.map (total.map (fstPairHom P)))) (by
      rw [chainsFunctor_map_id_prod, chainsFunctor_map_id_prod]
      exact ((ShortComplex.mk _ _ (total_zero P C M)).map
        ((ComplexShape.embeddingUpIntLE 1).extendFunctor C)).zero)

/-- The extended relative singular chains of the Borel orbit pairs, as a short complex. -/
private def baseShortComplex : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk ((chainsFunctor C 1).map (𝟙 M ×ₘ base.map (sndPairHom P)))
    ((chainsFunctor C 1).map (𝟙 M ×ₘ base.map (fstPairHom P))) (by
      rw [chainsFunctor_map_id_prod, chainsFunctor_map_id_prod]
      exact ((ShortComplex.mk _ _ (base_zero P C M)).map
        ((ComplexShape.embeddingUpIntLE 1).extendFunctor C)).zero)

private lemma shortExact_totalShortComplex : (totalShortComplex P C M).ShortExact :=
  ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := (ShortComplex.mk _ _ (total_zero P C M)).map
        ((ComplexShape.embeddingUpIntLE 1).extendFunctor C)) (S₂ := totalShortComplex P C M)
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.id_comp _).trans ((chainsFunctor_map_id_prod C 1 M _).trans
        (Category.comp_id _).symm))
      ((Category.id_comp _).trans ((chainsFunctor_map_id_prod C 1 M _).trans
        (Category.comp_id _).symm)))
    ((shortExact_total P C M).extend (ComplexShape.embeddingUpIntLE 1))

private lemma shortExact_baseShortComplex : (baseShortComplex P C M).ShortExact :=
  ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := (ShortComplex.mk _ _ (base_zero P C M)).map
        ((ComplexShape.embeddingUpIntLE 1).extendFunctor C)) (S₂ := baseShortComplex P C M)
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.id_comp _).trans ((chainsFunctor_map_id_prod C 1 M _).trans
        (Category.comp_id _).symm))
      ((Category.id_comp _).trans ((chainsFunctor_map_id_prod C 1 M _).trans
        (Category.comp_id _).symm)))
    ((shortExact_base P C M).extend (ComplexShape.embeddingUpIntLE 1))

/-- The Borel projection, as a map from the sequence of the total pairs to that of the orbit
pairs. -/
private def borelShortComplexMap : totalShortComplex P C M ⟶ baseShortComplex P C M where
  τ₁ := (borelChainMap C).app (M, sndPair P)
  τ₂ := (borelChainMap C).app (M, fstPair P)
  τ₃ := (borelChainMap C).app (M, P)
  comm₁₂ := ((borelChainMap C).naturality (𝟙 M ×ₘ sndPairHom P)).symm
  comm₂₃ := ((borelChainMap C).naturality (𝟙 M ×ₘ fstPairHom P)).symm

end circleChains

/-! ### The short exact sequences -/

open circleChains

variable (R : Type u) [Ring R] (P : CirclePair.{u})

/-- The maps `(circleChains R).obj (sndPair P) ⟶ (circleChains R).obj (fstPair P) ⟶
(circleChains R).obj P` induced by `(Y', ∅) ⟶ (Y, ∅) ⟶ (Y, Y')` compose to zero. -/
theorem circleChains_map_sndPairHom_comp_map_fstPairHom :
    (circleChains R).map (sndPairHom P) ≫ (circleChains R).map (fstPairHom P) = 0 :=
  (CochainComplex.mappingCone.mapShortComplex
    (borelShortComplexMap P (ModuleCat.{u} R) (ModuleCat.of R R))).zero

/-- **Short exact sequence of the cones of a circle pair.** For a circle pair `P` with pair
$(Y, Y')$, the maps of equivariant chains induced by the equivariant maps of circle pairs
$(Y', \emptyset) \to (Y, \emptyset) \to (Y, Y')$ form a short exact sequence. -/
theorem shortExact_circleChains_map_sndPairHom_map_fstPairHom :
    (ShortComplex.mk _ _ (circleChains_map_sndPairHom_comp_map_fstPairHom R P)).ShortExact :=
  CochainComplex.mappingCone.shortExact_mapShortComplex
    (borelShortComplexMap P (ModuleCat.{u} R) (ModuleCat.of R R))
    (shortExact_totalShortComplex P _ _) (shortExact_baseShortComplex P _ _)

namespace circleChains

variable (R : Type u) [CommRing R] (P : CirclePair.{u})

/-- The maps `(baseChains R).obj (sndPair P) ⟶ (baseChains R).obj (fstPair P) ⟶
(baseChains R).obj P` induced by `(Y', ∅) ⟶ (Y, ∅) ⟶ (Y, Y')` compose to zero. -/
theorem baseChains_map_sndPairHom_comp_map_fstPairHom :
    (baseChains R).map (sndPairHom P) ≫ (baseChains R).map (fstPairHom P) = 0 :=
  (((ShortComplex.mk _ _ (base_zero P (ModuleCat.{u} R) (ModuleCat.of R R))).map
    ((ComplexShape.embeddingDownNatAdd (Module.finrank ℝ (ULift.{u} ℂ))).extendFunctor _)).map
      ((ComplexShape.embeddingUpIntLE 1).extendFunctor _)).zero

/-- **Short exact sequence of the chains of the orbit pairs.** For a circle pair `P` with pair
$(Y, Y')$, the maps of shifted relative chains of the Borel orbit pairs induced by the equivariant
maps of circle pairs $(Y', \emptyset) \to (Y, \emptyset) \to (Y, Y')$ form a short exact
sequence. -/
theorem shortExact_baseChains_map_sndPairHom_map_fstPairHom :
    (ShortComplex.mk _ _ (baseChains_map_sndPairHom_comp_map_fstPairHom R P)).ShortExact :=
  ((shortExact_base P (ModuleCat.{u} R) (ModuleCat.of R R)).extend _).extend _

end circleChains

end SymplecticGeometry

end
