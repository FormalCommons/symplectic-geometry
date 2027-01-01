/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Comparison
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import SymplecticGeometry.AlgebraicTopology.Singular.Empty
import SymplecticGeometry.Topology.ImplicitAtlas.Circle.LineBundle.QuasiIso
import TauCeti.Algebra.Homology.DerivedCategory.MappingCone
import TauCeti.Algebra.Homology.Embedding.HomotopyEquiv
import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Sequence
import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact
import TauCeti.AlgebraicTopology.Singular.Empty
import TauCeti.Topology.VectorBundle.Thom.Homology

/-!
# The comparison map is a quasi-isomorphism when the subspace is empty

For a commutative ring `R` and a circle pair `P` with pair $(Y, \emptyset)$, the comparison map
`circleChains.thomComparison R` of `Circle/Chains/Comparison.lean`, from the cone of the Borel
projection $\pi_* : C_\bullet(E(Y)) \to C_\bullet(B(Y))$ to the chains of $B(Y)$ shifted by the
rank of the Borel line bundle $L = L_Y$, is a quasi-isomorphism
(`SymplecticGeometry.circleChains.quasiIso_thomComparison_app`).

The proof writes the comparison map as a composite of two quasi-isomorphisms. Write $L_0$ for the
complement of the zero section of $L$, $s$ for the zero section and $j : E(Y) \to L_0$ for the
inclusion as the unit circle bundle (`circleBorel.sphereBundleComplIncl`).

* The square formed by $\pi_*$, the inclusion $\iota : C_\bullet(L_0) \to C_\bullet(L)$, $s_*$
  and $j_*$ commutes up to the chain homotopy of `circleBorel.sphereBundleHomotopy`, and $s_*$ and
  $j_*$ are quasi-isomorphisms (`Circle/LineBundle/QuasiIso.lean`). So the induced map of cones,
  Mathlib's `CochainComplex.mappingCone.mapOfHomotopy`, is a quasi-isomorphism by Tau Ceti's
  `CochainComplex.mappingCone.quasiIso_mapOfHomotopy`. Since the subspaces are empty, the absolute
  chains of $E(Y)$ and $L$ are identified with the relative chains of their pairs by the inverse of
  the quotient map (`TopPair.singularChainsIsoOfIsEmpty`).
* The cone of $\iota$ maps to the base by zero on $C_\bullet(L_0)$ and by `thomCapMap` on
  $C_\bullet(L)$. This map factors through the cokernel of $\iota$, the relative chains of Tau
  Ceti's Thom pair $(L, L_0)$, by the short exact sequence of that pair
  (`TopPair.shortExact_singularChainComplexShortComplex`); on the cokernel it is Tau Ceti's cap
  with the relative Thom cocycle (`circleChains.thomCapMap_eq_pushforwardCapChainMap_thomPair`),
  which is a quasi-isomorphism by `TauCeti.quasiIso_pushforwardCapChainMap_thomPair`. So the map
  is a quasi-isomorphism by Tau Ceti's `CochainComplex.mappingCone.quasiIso_desc_of_shortExact`.

That the composite is the comparison map is checked on the two summands of the cone
(`circleChains.ext_from`): on the chains of $B(Y)$ both are $s_*$ followed by
`thomCapMap`, and on the chains of $E(Y)$ both are the extended homotopy
`circleChains.thomComparisonHomotopy`, by Tau Ceti's `Homotopy.extend_hom_comm`.

## Main results

* `SymplecticGeometry.circleChains.quasiIso_thomComparison_app`: for a circle pair with empty
  subspace, `(circleChains.thomComparison R).app P` is a quasi-isomorphism.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 and §10 (the Thom isomorphism, as capping with the Thom class).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016] (equivariant homology
  through the Borel construction).
-/

public section

noncomputable section

universe u

open Bundle CategoryTheory Limits Module TauCeti HomologicalComplex
open scoped CategoryTheory.Prod

namespace SymplecticGeometry

namespace circleChains

open circleBorel CirclePair

variable (R : Type u) [CommRing R] (P : CirclePair.{u})

/-- The singular chains of the complement of the zero section, mapped into the relative chains
of the Borel line bundle pair. -/
private def complChainMap :
    (TopCat.toSSet.obj (thomPair (ULift.{u} ℂ) (lineBundle P)).snd).chainComplex
        (ModuleCat.of R R) ⟶
      (lineBundlePair.obj P).singularChainComplex (ModuleCat.of R R) :=
  SSet.chainComplexMap (TopCat.toSSet.map (thomPair (ULift.{u} ℂ) (lineBundle P)).map) _ ≫
    (lineBundlePair.obj P).singularChainComplexπ _

/-- The zero section on extended chains, from the chains of the Borel pair to those of the Borel
line bundle pair. -/
private def zeroSectionMap :
    (chainsFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R, base.obj P) ⟶
      ((lineBundlePair.obj P).singularChainComplex (ModuleCat.of R R)).extend
        (ComplexShape.embeddingUpIntLE 1) :=
  extendMap (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) ≫
    TopPair.singularChainComplexMap (lineBundleZeroSection.app P) (ModuleCat.of R R)) _

private theorem borelChainMap_app_comp_zeroSectionMap :
    (borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P) ≫ zeroSectionMap R P =
      extendMap (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) ≫
        TopPair.singularChainComplexMap (circleBorel.app P ≫ lineBundleZeroSection.app P)
          (ModuleCat.of R R)) (ComplexShape.embeddingUpIntLE 1) := by
  rw [borelChainMap_app, chainsFunctor_map_id_prod, zeroSectionMap]
  refine (extendMap_comp _ _ _).symm.trans (congrArg (extendMap · _) ?_)
  rw [TopPair.singularChainComplexFunctor_obj_map, TopPair.singularChainComplexMap_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- `thomCapMap`, extended to cochain complexes, from the chains of the Borel line bundle pair to
`baseChains`. -/
private def thomCapChains :
    ((lineBundlePair.obj P).singularChainComplex (ModuleCat.of R R)).extend
        (ComplexShape.embeddingUpIntLE 1) ⟶ (baseChains R).obj P :=
  extendMap (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫ thomCapMap R P) _

private theorem zeroSectionMap_comp_thomCapChains :
    zeroSectionMap R P ≫ thomCapChains R P = thomComparisonInr R P := by
  rw [zeroSectionMap, thomCapChains, thomComparisonInr_def]
  refine (extendMap_comp _ _ _).symm.trans (congrArg (extendMap · _) ?_)
  rw [TopPair.singularChainComplexFunctor_obj_map]
  simp only [Category.assoc]

variable [IsEmpty (CirclePair.forget.obj P).snd]

/-- The sequence $C_\bullet(L_0) \to C_\bullet(L, L|_{B(Y')}) \to C_\bullet(L, L_0)$ of the
inclusion of the complement of the zero section and of the map into the Thom pair. -/
private def thomShortComplex : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk (complChainMap R P)
    (TopPair.singularChainComplexMap (lineBundlePairToThomPair P) (ModuleCat.of R R))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (TopPair.singularChainComplexπ_comp_singularChainComplexMap_of_fst_eq_id (ModuleCat.of R R)
        (lineBundlePairToThomPair P) (lineBundlePairToThomPair_fst P))).trans
      (TopPair.chainComplexMap_comp_singularChainComplexπ _ _)))

/-- It is short exact: up to the quotient map of the Borel line bundle pair, an isomorphism, it is
the short exact sequence of the Thom pair. -/
private theorem thomShortComplex_shortExact : (thomShortComplex R P).ShortExact := by
  refine ShortComplex.shortExact_of_iso ?_
    ((thomPair (ULift.{u} ℂ) (lineBundle P)).shortExact_singularChainComplexShortComplex
      (ModuleCat.of R R))
  -- The ascription elaborates `asIso` before unifying with the middle object of the sequence,
  -- so that instance search sees the quotient map itself.
  refine ShortComplex.isoMk (Iso.refl _)
    (asIso ((lineBundlePair.obj P).singularChainComplexπ (ModuleCat.of R R)) :) (Iso.refl _) ?_ ?_
  · exact Category.id_comp _
  · exact (TopPair.singularChainComplexπ_comp_singularChainComplexMap_of_fst_eq_id
      (ModuleCat.of R R) (lineBundlePairToThomPair P) (lineBundlePairToThomPair_fst P)).trans
      (Category.comp_id _).symm

/-- Tau Ceti's cap with the relative Thom cocycle, pushed forward to the base and read in the
extended relative chains of the Borel pair. -/
private def thomPairCapMap :
    (thomPair (ULift.{u} ℂ) (lineBundle P)).singularChainComplex (ModuleCat.of R R) ⟶
      (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (base.obj P)).extend (ComplexShape.embeddingDownAdd (finrank ℝ (ULift.{u} ℂ))) :=
  (thomPair (ULift.{u} ℂ) (lineBundle P)).pushforwardCapChainMap
      (Y := (base.obj P).fst) (thomPairProj (ULift.{u} ℂ) (lineBundle P)) (ModuleCat.of R R) _
      (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
        (ModuleCat.of R R) R (ModuleCat.of R R)).iCycles _ (thomCocycle R P))
      (ChainComplex.d_comp_linearYonedaObj_iCycles _ _ (thomCocycle R P)) ≫
    extendMap ((base.obj P).singularChainComplexπ (ModuleCat.of R R)) _ ≫
    extendMap (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm) _

/-- `thomPairCapMap` is a quasi-isomorphism, by Tau Ceti's chain-level Thom isomorphism. -/
private theorem quasiIso_thomPairCapMap : QuasiIso (thomPairCapMap R P) := by
  have h₁ := quasiIso_pushforwardCapChainMap_thomPair (thomCocycle R P)
    (isThomClass_thomCocycle R P)
  have h₂ := (quasiIso_extendMap_iff ((base.obj P).singularChainComplexπ (ModuleCat.of R R))
    (ComplexShape.embeddingDownAdd (finrank ℝ (ULift.{u} ℂ)))).2 inferInstance
  have h₃ := (quasiIso_extendMap_iff
    (eqToHom (TopPair.singularChainComplexFunctor_obj_obj (C := ModuleCat.{u} R)
      (base.obj P) (ModuleCat.of R R)).symm)
    (ComplexShape.embeddingDownAdd (finrank ℝ (ULift.{u} ℂ)))).2 inferInstance
  exact quasiIso_comp _ _ (hφ := h₁) (hφ' := quasiIso_comp _ _ (hφ := h₂) (hφ' := h₃))

/-- `thomCapMap` vanishes on the chains of the complement of the zero section. -/
private theorem complChainMap_comp_thomCapMap :
    complChainMap R P ≫ eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫
      thomCapMap R P = 0 := by
  rw [eqToHom_comp_thomCapMap, ← Category.assoc]
  exact ((congrArg (· ≫ _) (thomShortComplex R P).zero).trans zero_comp)


/-- The map from the cone of the chains of the complement of the zero section to `baseChains`:
zero on the complement, and `thomCapChains` on the line bundle. It is Mathlib's
`CochainComplex.mappingCone.descShortComplex` for these two maps, whose composite vanishes. -/
private def complConeDesc :
    CochainComplex.mappingCone (extendMap (complChainMap R P) (ComplexShape.embeddingUpIntLE 1)) ⟶
      (baseChains R).obj P :=
  CochainComplex.mappingCone.descShortComplex (ShortComplex.mk _ (thomCapChains R P)
    ((extendMap_comp _ _ _).symm.trans <|
      (congrArg (extendMap · _) (complChainMap_comp_thomCapMap R P)).trans (extendMap_zero _ _ _)))

private theorem quasiIso_complConeDesc : QuasiIso (complConeDesc R P) := by
  have := (quasiIso_extendMap_iff (thomPairCapMap R P) (ComplexShape.embeddingUpIntLE 1)).2
    (quasiIso_thomPairCapMap R P)
  rw [complConeDesc, CochainComplex.mappingCone.descShortComplex]
  exact @CochainComplex.mappingCone.quasiIso_desc_of_shortExact _ _ _ _
    ((thomShortComplex_shortExact R P).extend (ComplexShape.embeddingUpIntLE 1))
    _ (extendMap (thomPairCapMap R P) _) this _
    -- The right side of `eqToHom_comp_thomCapMap` is `thomPairCapMap` unfolded.
    ((extendMap_comp _ _ _).symm.trans
      (congrArg (extendMap · _) (eqToHom_comp_thomCapMap R P).symm)) _

private theorem inl_v_complConeDesc_f (p q : ℤ) (hpq : p + -1 = q) :
    (CochainComplex.mappingCone.inl (extendMap (complChainMap R P)
      (ComplexShape.embeddingUpIntLE 1))).v p q hpq ≫ (complConeDesc R P).f q = 0 :=
  CochainComplex.mappingCone.inl_v_descShortComplex_f
    (ShortComplex.mk _ (thomCapChains R P) _) _ _ _

private theorem inr_f_complConeDesc_f (p : ℤ) :
    (CochainComplex.mappingCone.inr (extendMap (complChainMap R P)
      (ComplexShape.embeddingUpIntLE 1))).f p ≫ (complConeDesc R P).f p =
      (thomCapChains R P).f p :=
  CochainComplex.mappingCone.inr_f_descShortComplex_f
    (ShortComplex.mk _ (thomCapChains R P) _) _

private theorem inr_complConeDesc :
    CochainComplex.mappingCone.inr (extendMap (complChainMap R P)
      (ComplexShape.embeddingUpIntLE 1)) ≫ complConeDesc R P = thomCapChains R P :=
  CochainComplex.mappingCone.inr_descShortComplex (ShortComplex.mk _ (thomCapChains R P) _)


/-- The chains of $(E(Y), \emptyset)$, mapped into the chains of the complement of the zero section
by the inclusion of $E(Y)$ as the unit circle bundle. -/
private def totalComplMap :
    ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (forget.obj (total.obj P)) ⟶
      (TopCat.toSSet.obj (thomPair (ULift.{u} ℂ) (lineBundle P)).snd).chainComplex
        (ModuleCat.of R R) :=
  eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) ≫
    ((forget.obj (total.obj P)).singularChainsIsoOfIsEmpty (ModuleCat.of R R)).inv ≫
    SSet.chainComplexMap (TopCat.toSSet.map (sphereBundleComplIncl P)) (ModuleCat.of R R)

private theorem quasiIso_totalComplMap : QuasiIso (totalComplMap R P) :=
  quasiIso_comp _ _ (hφ := quasiIso_of_isIso _) (hφ' := quasiIso_comp _ _
    (hφ := quasiIso_of_isIso _)
    (hφ' := quasiIso_chainComplexMap_sphereBundleComplIncl P (ModuleCat.of R R)))

private theorem totalComplMap_comp_complChainMap :
    totalComplMap R P ≫ complChainMap R P =
      eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) ≫
        TopPair.singularChainComplexMap (sphereBundleIncl.app P) (ModuleCat.of R R) := by
  have h : SSet.chainComplexMap (TopCat.toSSet.map (sphereBundleComplIncl P)) (ModuleCat.of R R) ≫
      SSet.chainComplexMap (TopCat.toSSet.map (thomPair (ULift.{u} ℂ) (lineBundle P)).map)
        (ModuleCat.of R R) =
      SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst (sphereBundleIncl.app P)))
        (ModuleCat.of R R) := by
    refine (Functor.map_comp _ _ _).symm.trans ?_
    refine congrArg (SSet.chainComplexMap · _) ?_
    refine (Functor.map_comp _ _ _).symm.trans ?_
    exact congrArg _ ((sphereBundleComplIncl_comp_map P).trans (sphereBundleIncl_app_fst P).symm)
  rw [totalComplMap, complChainMap, Category.assoc]
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_)
  -- `h` and the naturality of `TopPair.singularChainsIsoOfIsEmpty`, whose map of singular chains
  -- is `SSet.chainComplexMap` only up to unfolding `singularChainComplexFunctor`, so the two are
  -- composed as terms.
  exact (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h))).trans
    (TopPair.singularChainsIsoOfIsEmpty_inv_comp_map_comp_singularChainComplexπ _)

/-- The square of the zero section and the inclusion of $E(Y)$ into the complement of the zero
section commutes up to the chain homotopy of `sphereBundleHomotopy`. -/
private def squareHomotopy :
    Homotopy ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P) ≫ zeroSectionMap R P)
      (extendMap (totalComplMap R P) (ComplexShape.embeddingUpIntLE 1) ≫
        extendMap (complChainMap R P) (ComplexShape.embeddingUpIntLE 1)) :=
  (Homotopy.ofEq (borelChainMap_app_comp_zeroSectionMap R P)).trans <|
    ((((sphereBundleHomotopy P).singularChainComplexMap (ModuleCat.of R R)).compLeft
      (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _))).extend
        (ComplexShape.embeddingUpIntLE 1)).trans <|
      Homotopy.ofEq ((congrArg (extendMap · _) (totalComplMap_comp_complChainMap R P).symm).trans
        (extendMap_comp _ _ _))

/-- The map of cones of `squareHomotopy` followed by `complConeDesc`, with its source written as
`(circleChains R).obj P`, so that it composes with `circleChains.inl` and `circleChains.inr`. -/
private def coneComplConeDesc : (circleChains R).obj P ⟶ (baseChains R).obj P :=
  CochainComplex.mappingCone.mapOfHomotopy (squareHomotopy R P) ≫ complConeDesc R P

/-- It is a quasi-isomorphism, since both of its factors are. -/
private theorem quasiIso_coneComplConeDesc : QuasiIso (coneComplConeDesc R P) := by
  have := (quasiIso_extendMap_iff (totalComplMap R P) (ComplexShape.embeddingUpIntLE 1)).2
    (quasiIso_totalComplMap R P)
  have : QuasiIso (zeroSectionMap R P) := by
    have := quasiIso_singularChainComplexMap_lineBundleZeroSection P (ModuleCat.of R R)
    exact (quasiIso_extendMap_iff _ _).2 (quasiIso_comp _ _ (hφ := quasiIso_of_isIso _))
  rw [coneComplConeDesc]
  exact quasiIso_comp _ _
    (hφ := CochainComplex.mappingCone.quasiIso_mapOfHomotopy (squareHomotopy R P))
    (hφ' := quasiIso_complConeDesc R P)

/-- On the chains of $E(Y)$, from cochain degree `p + 1` to `p`, `coneComplConeDesc` is the
component of the extended homotopy `thomComparisonHomotopy R P`, by Tau Ceti's
`Homotopy.extend_hom_comm`. -/
private theorem inl_v_coneComplConeDesc_f (p : ℤ) :
    (inl R P).v (p + 1) p (add_neg_cancel_right p 1) ≫ (coneComplConeDesc R P).f p =
      ((thomComparisonHomotopy R P).extend (ComplexShape.embeddingUpIntLE 1)).hom (p + 1) p := by
  -- Mathlib's lemmas about `mapOfHomotopy` write the composite through the cone, which is
  -- `(circleChains R).obj P` only by definition, so they do not match the goal: `h` states it
  -- through the cone.
  have h : (CochainComplex.mappingCone.inl ((borelChainMap (ModuleCat.{u} R)).app
        (ModuleCat.of R R, P))).v (p + 1) p (add_neg_cancel_right p 1) ≫
      (CochainComplex.mappingCone.mapOfHomotopy (squareHomotopy R P) ≫ complConeDesc R P).f p =
      ((thomComparisonHomotopy R P).extend (ComplexShape.embeddingUpIntLE 1)).hom (p + 1) p := by
    -- `simp only` rather than `rw`: the left side depends on the morphisms being rewritten.
    simp only [HomologicalComplex.comp_f, CochainComplex.mappingCone.inl_v_mapOfHomotopy_f_assoc,
      Preadditive.add_comp, Category.assoc, inl_v_complConeDesc_f, inr_f_complConeDesc_f,
      comp_zero, zero_add, squareHomotopy, Homotopy.trans_hom, Homotopy.ofEq_hom, Pi.zero_apply,
      add_zero]
    have h := Homotopy.extend_hom_comm
      (((sphereBundleHomotopy P).singularChainComplexMap (ModuleCat.of R R)).compLeft
        (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _)))
      (thomComparisonHomotopy R P) (𝟙 _)
      (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫ thomCapMap R P)
      (ComplexShape.embeddingUpIntLE 1) (fun i j ↦ by
        rw [thomComparisonHomotopy_def, Homotopy.compRight_hom, HomologicalComplex.id_f,
          Category.id_comp]) (p + 1) p
    rw [extendMap_id, HomologicalComplex.id_f, Category.id_comp] at h
    exact h.symm
  rw [inl_v, coneComplConeDesc]
  exact h

/-- On the chains of $B(Y)$, `coneComplConeDesc` is `thomComparisonInr R P`. -/
private theorem inr_coneComplConeDesc :
    inr R P ≫ coneComplConeDesc R P = thomComparisonInr R P := by
  -- As for `inl_v_coneComplConeDesc_f`, `triangleMapOfHomotopy_comm₂` writes the target of `inr`
  -- as the cone, so `h` states the equation through the cone.
  have h : CochainComplex.mappingCone.inr ((borelChainMap (ModuleCat.{u} R)).app
        (ModuleCat.of R R, P)) ≫
      CochainComplex.mappingCone.mapOfHomotopy (squareHomotopy R P) ≫ complConeDesc R P =
      thomComparisonInr R P := by
    rw [← Category.assoc, CochainComplex.mappingCone.triangleMapOfHomotopy_comm₂, Category.assoc,
      inr_complConeDesc, zeroSectionMap_comp_thomCapChains]
  rw [inr_def, coneComplConeDesc]
  exact h

/-- The comparison map is the map of cones of `squareHomotopy` followed by `complConeDesc`. -/
private theorem thomComparison_app_eq : (thomComparison R).app P = coneComplConeDesc R P := by
  refine HomologicalComplex.hom_ext _ _ fun p ↦ ext_from (p + 1) p rfl ?_ ?_
  · rw [inl_v_thomComparison_app_f, inl_v_coneComplConeDesc_f]
  · rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, inr_thomComparison_app,
      inr_coneComplConeDesc]

/-- **The comparison map is a quasi-isomorphism for circle pairs with empty subspace.** -/
theorem quasiIso_thomComparison_app : QuasiIso ((thomComparison R).app P) := by
  rw [thomComparison_app_eq]
  exact quasiIso_coneComplConeDesc R P

end circleChains

end SymplecticGeometry
