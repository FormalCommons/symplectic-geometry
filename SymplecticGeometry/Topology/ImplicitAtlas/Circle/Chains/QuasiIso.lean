/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Comparison
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import SymplecticGeometry.Topology.ImplicitAtlas.Circle.LineBundle.QuasiIso
import TauCeti.Algebra.Homology.DerivedCategory.MappingCone
import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Sequence
import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact
import TauCeti.AlgebraicTopology.Singular.Empty
import TauCeti.Topology.VectorBundle.Thom.Homology

/-!
# DOC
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

variable [IsEmpty (CirclePair.forget.obj P).snd]

private theorem isEmpty_lineBundlePair_snd : IsEmpty (lineBundlePair.obj P).snd := by
  rw [lineBundlePair_obj]
  exact Set.isEmpty_coe_sort.2 (lineBundleSubset_eq_empty P)

private theorem isIso_lineBundlePair_singularChainComplexπ :
    IsIso ((lineBundlePair.obj P).singularChainComplexπ (ModuleCat.of R R)) :=
  have := isEmpty_lineBundlePair_snd P
  SSetPair.isIso_chainComplexπ _ _

/-- On relative chains, the map of pairs from `(L, ∅)` to the Thom pair turns the quotient map of
`(L, ∅)` into that of the Thom pair. -/
private theorem singularChainComplexπ_comp_lineBundlePairToThomPair :
    (lineBundlePair.obj P).singularChainComplexπ (ModuleCat.of R R) ≫
        TopPair.singularChainComplexMap (lineBundlePairToThomPair P) (ModuleCat.of R R) =
      (thomPair (ULift.{u} ℂ) (lineBundle P)).singularChainComplexπ (ModuleCat.of R R) := by
  have hid : SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst
      (lineBundlePairToThomPair P))) (ModuleCat.of R R) = 𝟙 _ := by
    rw [lineBundlePairToThomPair_fst]
    exact (congrArg (SSet.chainComplexMap · _) (TopCat.toSSet.map_id _)).trans
      (SSet.chainComplexMap_id _ _)
  exact (TopPair.singularChainComplexπ_pair_naturality _ _).symm.trans
    ((congrArg (· ≫ _) hid).trans (Category.id_comp _))

/-- The sequence `C(L_0) ⟶ C(L, ∅) ⟶ C(L, L_0)`. -/
private def thomShortComplex : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk (complChainMap R P)
    (TopPair.singularChainComplexMap (lineBundlePairToThomPair P) (ModuleCat.of R R))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (singularChainComplexπ_comp_lineBundlePairToThomPair R P)).trans
      (TopPair.chainComplexMap_comp_singularChainComplexπ _ _)))

private theorem thomShortComplex_shortExact : (thomShortComplex R P).ShortExact := by
  have h := isIso_lineBundlePair_singularChainComplexπ R P
  refine ShortComplex.shortExact_of_iso ?_
    ((thomPair (ULift.{u} ℂ) (lineBundle P)).shortExact_singularChainComplexShortComplex
      (ModuleCat.of R R))
  refine ShortComplex.isoMk (Iso.refl _) (@asIso _ _ _ _ _ h) (Iso.refl _) ?_ ?_
  · exact Category.id_comp _
  · exact (singularChainComplexπ_comp_lineBundlePairToThomPair R P).trans (Category.comp_id _).symm

/-- Tau Ceti's cap with the relative Thom cocycle, pushed forward to the base and read in the
extended relative chains of the Borel pair. -/
private def thomPairCapMap :
    (thomPair (ULift.{u} ℂ) (lineBundle P)).singularChainComplex (ModuleCat.of R R) ⟶
      (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (base.obj P)).extend (ComplexShape.embeddingDownNatAdd (finrank ℝ (ULift.{u} ℂ))) :=
  (thomPair (ULift.{u} ℂ) (lineBundle P)).pushforwardCapChainMap
      (Y := (base.obj P).fst) (thomPairProj (ULift.{u} ℂ) (lineBundle P)) (ModuleCat.of R R) _
      (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
        (ModuleCat.of R R) R (ModuleCat.of R R)).iCycles _ (thomCocycle R P))
      (ChainComplex.d_comp_linearYonedaObj_iCycles _ _ (thomCocycle R P)) ≫
    extendMap ((base.obj P).singularChainComplexπ (ModuleCat.of R R)) _ ≫
    extendMap (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm) _

private theorem quasiIso_thomPairCapMap : QuasiIso (thomPairCapMap R P) := by
  have h₁ := quasiIso_pushforwardCapChainMap_thomPair (thomCocycle R P)
    (isThomClass_thomCocycle R P)
  have : IsEmpty (base.obj P).snd := by
    rw [base_obj]
    exact Set.isEmpty_coe_sort.2 (baseSubset_eq_empty P)
  have : IsIso ((base.obj P).singularChainComplexπ (ModuleCat.of R R)) :=
    SSetPair.isIso_chainComplexπ _ _
  have h₂ := (quasiIso_extendMap_iff ((base.obj P).singularChainComplexπ (ModuleCat.of R R))
    (ComplexShape.embeddingDownNatAdd (finrank ℝ (ULift.{u} ℂ)))).2 inferInstance
  have h₃ := (quasiIso_extendMap_iff
    (eqToHom (TopPair.singularChainComplexFunctor_obj_obj (C := ModuleCat.{u} R)
      (base.obj P) (ModuleCat.of R R)).symm)
    (ComplexShape.embeddingDownNatAdd (finrank ℝ (ULift.{u} ℂ)))).2 inferInstance
  exact quasiIso_comp _ _ (hφ := h₁) (hφ' := quasiIso_comp _ _ (hφ := h₂) (hφ' := h₃))

/-- `thomCapMap` is the map into the Thom pair followed by `thomPairCapMap`. -/
private theorem eqToHom_comp_thomCapMap :
    eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫ thomCapMap R P =
      TopPair.singularChainComplexMap (lineBundlePairToThomPair P) (ModuleCat.of R R) ≫
        thomPairCapMap R P := by
  rw [thomCapMap_eq_pushforwardCapChainMap_thomPair, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, thomPairCapMap]

private theorem complChainMap_comp_thomCapMap :
    complChainMap R P ≫ eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫
      thomCapMap R P = 0 := by
  rw [eqToHom_comp_thomCapMap, ← Category.assoc]
  exact ((congrArg (· ≫ _) (thomShortComplex R P).zero).trans zero_comp)

/-- The map from the cone of the chains of the complement of the zero section to the chains of
the base: zero on the complement, and `thomCapMap` on the line bundle. -/
private def complConeDesc :
    CochainComplex.mappingCone (extendMap (complChainMap R P) (ComplexShape.embeddingUpIntLE 1)) ⟶
      (baseChains R).obj P :=
  CochainComplex.mappingCone.desc _ 0
    (extendMap (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫ thomCapMap R P)
      (ComplexShape.embeddingUpIntLE 1))
    ((CochainComplex.HomComplex.δ_zero _ _).trans <|
      (CochainComplex.HomComplex.Cochain.ofHom_zero _ _).symm.trans <| congrArg _ <|
        ((extendMap_zero _ _ _).symm.trans
          (congrArg (extendMap · _) (complChainMap_comp_thomCapMap R P).symm)).trans
        (extendMap_comp _ _ _))

private theorem quasiIso_complConeDesc : QuasiIso (complConeDesc R P) := by
  have := (quasiIso_extendMap_iff (thomPairCapMap R P) (ComplexShape.embeddingUpIntLE 1)).2
    (quasiIso_thomPairCapMap R P)
  exact @CochainComplex.mappingCone.quasiIso_desc_of_shortExact _ _ _ _
    ((thomShortComplex_shortExact R P).extend (ComplexShape.embeddingUpIntLE 1))
    _ (extendMap (thomPairCapMap R P) _) this _
    ((extendMap_comp _ _ _).symm.trans
      (congrArg (extendMap · _) (eqToHom_comp_thomCapMap R P).symm)) _

private theorem isIso_total_singularChainComplexπ :
    IsIso ((forget.obj (total.obj P)).singularChainComplexπ (ModuleCat.of R R)) :=
  have : IsEmpty (forget.obj (total.obj P)).snd := by
    rw [forget_obj_total]
    exact Set.isEmpty_coe_sort.2 (totalSubset_eq_empty P)
  SSetPair.isIso_chainComplexπ _ _

/-- The chains of $(E(Y), \emptyset)$, mapped into the chains of the complement of the zero section
by the inclusion of $E(Y)$ as the unit circle bundle. -/
private def totalComplMap :
    ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (forget.obj (total.obj P)) ⟶
      (TopCat.toSSet.obj (thomPair (ULift.{u} ℂ) (lineBundle P)).snd).chainComplex
        (ModuleCat.of R R) :=
  eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) ≫
    @inv _ _ _ _ ((forget.obj (total.obj P)).singularChainComplexπ (ModuleCat.of R R))
      (isIso_total_singularChainComplexπ R P) ≫
    SSet.chainComplexMap (TopCat.toSSet.map (sphereBundleComplIncl P)) (ModuleCat.of R R)

private theorem quasiIso_totalComplMap : QuasiIso (totalComplMap R P) := by
  have := isIso_total_singularChainComplexπ R P
  exact quasiIso_comp _ _ (hφ := quasiIso_of_isIso _) (hφ' := quasiIso_comp _ _
    (hφ := quasiIso_of_isIso _)
    (hφ' := quasiIso_chainComplexMap_sphereBundleComplIncl P (ModuleCat.of R R)))

private theorem totalComplMap_comp_complChainMap :
    totalComplMap R P ≫ complChainMap R P =
      eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) ≫
        TopPair.singularChainComplexMap (sphereBundleIncl.app P) (ModuleCat.of R R) := by
  have := isIso_total_singularChainComplexπ R P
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
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((IsIso.inv_comp_eq _).2 ?_))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    (TopPair.singularChainComplexπ_pair_naturality _ _))

end circleChains

end SymplecticGeometry
