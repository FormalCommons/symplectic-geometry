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
  the quotient map (Mathlib's `SSetPair.isIso_chainComplexπ`).
* The cone of $\iota$ maps to the base by zero on $C_\bullet(L_0)$ and by `thomCapMap` on
  $C_\bullet(L)$. This map factors through the cokernel of $\iota$, the relative chains of Tau
  Ceti's Thom pair $(L, L_0)$, by the short exact sequence of that pair
  (`TopPair.shortExact_singularChainComplexShortComplex`); on the cokernel it is Tau Ceti's cap
  with the relative Thom cocycle (`circleChains.thomCapMap_eq_pushforwardCapChainMap_thomPair`),
  which is a quasi-isomorphism by `TauCeti.quasiIso_pushforwardCapChainMap_thomPair`. So the map
  is a quasi-isomorphism by Tau Ceti's `CochainComplex.mappingCone.quasiIso_desc_of_shortExact`.

That the composite is the comparison map is checked on the two summands of the cone
(`CochainComplex.mappingCone.ext_from`): on the chains of $B(Y)$ both are $s_*$ followed by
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

/-- With $Y'$ empty, the subspace of the Borel line bundle pair is empty. -/
private theorem isEmpty_lineBundlePair_snd : IsEmpty (lineBundlePair.obj P).snd := by
  rw [lineBundlePair_obj]
  exact Set.isEmpty_coe_sort.2 (lineBundleSubset_eq_empty P)

/-- So the quotient map onto the relative chains of the Borel line bundle pair is an
isomorphism. -/
private theorem isIso_lineBundlePair_singularChainComplexπ :
    IsIso ((lineBundlePair.obj P).singularChainComplexπ (ModuleCat.of R R)) :=
  have := isEmpty_lineBundlePair_snd P
  SSetPair.isIso_chainComplexπ _ _

/-- On relative chains, the map of pairs from $(L, L|_{B(Y')})$ to the Thom pair turns the quotient
map of the Borel line bundle pair into that of the Thom pair. -/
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

/-- The sequence $C_\bullet(L_0) \to C_\bullet(L, L|_{B(Y')}) \to C_\bullet(L, L_0)$ of the
inclusion of the complement of the zero section and of the map into the Thom pair. -/
private def thomShortComplex : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk (complChainMap R P)
    (TopPair.singularChainComplexMap (lineBundlePairToThomPair P) (ModuleCat.of R R))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (singularChainComplexπ_comp_lineBundlePairToThomPair R P)).trans
      (TopPair.chainComplexMap_comp_singularChainComplexπ _ _)))

/-- It is short exact: up to the quotient map of the Borel line bundle pair, an isomorphism, it is
the short exact sequence of the Thom pair. -/
private theorem thomShortComplex_shortExact : (thomShortComplex R P).ShortExact := by
  have h := isIso_lineBundlePair_singularChainComplexπ R P
  refine ShortComplex.shortExact_of_iso ?_
    ((thomPair (ULift.{u} ℂ) (lineBundle P)).shortExact_singularChainComplexShortComplex
      (ModuleCat.of R R))
  refine ShortComplex.isoMk (Iso.refl _) (@asIso _ _ _ _ _ h) (Iso.refl _) ?_ ?_
  · exact Category.id_comp _
  · exact (singularChainComplexπ_comp_lineBundlePairToThomPair R P).trans
      (Category.comp_id _).symm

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

/-- `thomPairCapMap` is a quasi-isomorphism, by Tau Ceti's chain-level Thom isomorphism. -/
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

/-- `thomCapMap` vanishes on the chains of the complement of the zero section. -/
private theorem complChainMap_comp_thomCapMap :
    complChainMap R P ≫ eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫
      thomCapMap R P = 0 := by
  rw [eqToHom_comp_thomCapMap, ← Category.assoc]
  exact ((congrArg (· ≫ _) (thomShortComplex R P).zero).trans zero_comp)


/-- The map from the cone of the chains of the complement of the zero section to `baseChains`:
zero on the complement, and `thomCapChains` on the line bundle. -/
private def complConeDesc :
    CochainComplex.mappingCone (extendMap (complChainMap R P) (ComplexShape.embeddingUpIntLE 1)) ⟶
      (baseChains R).obj P :=
  CochainComplex.mappingCone.desc _ 0 (thomCapChains R P)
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

private theorem inl_v_complConeDesc_f (p q : ℤ) (hpq : p + -1 = q) :
    (CochainComplex.mappingCone.inl (extendMap (complChainMap R P)
      (ComplexShape.embeddingUpIntLE 1))).v p q hpq ≫ (complConeDesc R P).f q = 0 :=
  (CochainComplex.mappingCone.inl_v_desc_f _ _ _ _ _ _ _).trans
    (CochainComplex.HomComplex.Cochain.zero_v _ _ _)

private theorem inr_f_complConeDesc_f (p : ℤ) :
    (CochainComplex.mappingCone.inr (extendMap (complChainMap R P)
      (ComplexShape.embeddingUpIntLE 1))).f p ≫ (complConeDesc R P).f p =
      (thomCapChains R P).f p :=
  CochainComplex.mappingCone.inr_f_desc_f _ _ _ _ _

private theorem inr_complConeDesc :
    CochainComplex.mappingCone.inr (extendMap (complChainMap R P)
      (ComplexShape.embeddingUpIntLE 1)) ≫ complConeDesc R P = thomCapChains R P :=
  CochainComplex.mappingCone.inr_desc _ _ _ _


/-- With $Y'$ empty, the quotient map onto the relative chains of $(E(Y), E(Y'))$ is an
isomorphism. -/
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

/-- The comparison map is the map of cones of `squareHomotopy` followed by `complConeDesc`. -/
private theorem thomComparison_app_eq :
    (thomComparison R).app P =
      CochainComplex.mappingCone.mapOfHomotopy (squareHomotopy R P) ≫ complConeDesc R P := by
  refine HomologicalComplex.hom_ext _ _ fun p ↦ ?_
  refine CochainComplex.mappingCone.ext_from
    ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)) (p + 1) p rfl ?_ ?_
  · rw [thomComparison_app, inl_v_thomComparisonApp_f]
    conv_rhs => rw [HomologicalComplex.comp_f, CochainComplex.mappingCone.mapOfHomotopy,
      CochainComplex.mappingCone.inl_v_desc_f_assoc, CochainComplex.HomComplex.Cochain.add_v,
      CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,
      CochainComplex.HomComplex.Cochain.comp_zero_cochain_v,
      CochainComplex.HomComplex.Cochain.ofHom_v, CochainComplex.HomComplex.Cochain.ofHom_v,
      Preadditive.add_comp, Category.assoc, Category.assoc, inl_v_complConeDesc_f,
      inr_f_complConeDesc_f, comp_zero, zero_add,
      CochainComplex.HomComplex.Cochain.equivHomotopy_apply_coe]
    simp only [CochainComplex.HomComplex.Cochain.ofHomotopy, CochainComplex.HomComplex.Cochain.mk_v,
      squareHomotopy, Homotopy.trans_hom, Homotopy.ofEq_hom, Pi.zero_apply, zero_add, add_zero]
    have h := Homotopy.extend_hom_comm
      (((sphereBundleHomotopy P).singularChainComplexMap (ModuleCat.of R R)).compLeft
        (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _)))
      (thomComparisonHomotopy R P) (𝟙 _)
      (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫ thomCapMap R P)
      (ComplexShape.embeddingUpIntLE 1) (fun i j ↦ by
        rw [thomComparisonHomotopy_def, Homotopy.compRight_hom, HomologicalComplex.id_f,
          Category.id_comp]) (p + 1) p
    rw [extendMap_id, HomologicalComplex.id_f, Category.id_comp] at h
    exact h
  · have h := HomologicalComplex.congr_hom (inr_thomComparison_app R P) p
    rw [HomologicalComplex.comp_f, inr_def] at h
    refine h.trans ?_
    rw [← HomologicalComplex.comp_f, ← Category.assoc,
      CochainComplex.mappingCone.triangleMapOfHomotopy_comm₂, Category.assoc, inr_complConeDesc,
      zeroSectionMap_comp_thomCapChains]

/-- **The comparison map is a quasi-isomorphism for circle pairs with empty subspace.** -/
theorem quasiIso_thomComparison_app : QuasiIso ((thomComparison R).app P) := by
  have := (quasiIso_extendMap_iff (totalComplMap R P) (ComplexShape.embeddingUpIntLE 1)).2
    (quasiIso_totalComplMap R P)
  have : QuasiIso (zeroSectionMap R P) := by
    have := quasiIso_singularChainComplexMap_lineBundleZeroSection P (ModuleCat.of R R)
    exact (quasiIso_extendMap_iff _ _).2 (quasiIso_comp _ _ (hφ := quasiIso_of_isIso _))
  rw [thomComparison_app_eq]
  exact quasiIso_comp _ _
    (hφ := CochainComplex.mappingCone.quasiIso_mapOfHomotopy (squareHomotopy R P))
    (hφ' := quasiIso_complConeDesc R P)

end circleChains

end SymplecticGeometry
