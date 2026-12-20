/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Cohomology.Cap.RelativePushforward
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.LineBundle.Homotopy
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import SymplecticGeometry.Algebra.Homology.Embedding.Extend

/-!
# Draft
-/

public section

noncomputable section

universe u

open Bundle CategoryTheory Limits Module TauCeti HomologicalComplex
open scoped CategoryTheory.Prod

namespace SymplecticGeometry

namespace circleChains

open circleBorel CirclePair

variable (R : Type u) [CommRing R]

def thomCochain (P : CirclePair.{u}) :
    ((TopCat.toSSet.obj (lineBundlePair.obj P).fst).chainComplex (ModuleCat.of R R)).X
      (finrank ℝ (ULift.{u} ℂ)) ⟶ ModuleCat.of R R :=
  ((thomPair (ULift.{u} ℂ) (lineBundle P)).singularChainComplexπ (ModuleCat.of R R)).f _ ≫
    ((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
      (ModuleCat.of R R) R (ModuleCat.of R R)).iCycles _ (thomCocycle R P)

theorem d_comp_thomCochain (P : CirclePair.{u}) :
    ((TopCat.toSSet.obj (lineBundlePair.obj P).fst).chainComplex (ModuleCat.of R R)).d
      (finrank ℝ (ULift.{u} ℂ) + 1) (finrank ℝ (ULift.{u} ℂ)) ≫ thomCochain R P = 0 :=
  d_comp_f_comp_eq_zero _ (ChainComplex.d_comp_linearYonedaObj_iCycles _ _ (thomCocycle R P))

def thomCapChainMap (P : CirclePair.{u}) :
    (lineBundlePair.obj P).singularChainComplex (ModuleCat.of R R) ⟶
      ((base.obj P).singularChainComplex (ModuleCat.of R R)).extend
        (ComplexShape.embeddingDownNatAdd (finrank ℝ (ULift.{u} ℂ))) :=
  TopPair.absolutePushforwardCapChainMap (lineBundleProj.app P) (ModuleCat.of R R) _
    (thomCochain R P) (d_comp_thomCochain R P)

theorem chainComplexMap_sphereBundleIncl_comp_thomCochain (P : CirclePair.{u}) :
    (SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst (sphereBundleIncl.app P)))
      (ModuleCat.of R R)).f (finrank ℝ (ULift.{u} ℂ)) ≫ thomCochain R P = 0 := by
  let g : TopPair.ofSubset (Set.univ : Set (totalSpace P)) ⟶
      thomPair (ULift.{u} ℂ) (lineBundle P) :=
    TopPair.ofSubsetMap (sphereBundleInclHom P) fun x _ ↦ by
      rw [sphereBundleInclHom_apply]; exact
        mem_zeroSectionCompl.2 (snd_ne_zero_of_mem_sphereBundle (sphereBundleHomeomorph P x).2)
  have hg : TopPair.Hom.fst g = TopPair.Hom.fst (sphereBundleIncl.app P) :=
    (TopPair.ofSubsetMap_fst _ _).trans (sphereBundleIncl_app_fst P).symm
  have hπ : (TopPair.ofSubset (Set.univ : Set (totalSpace P))).singularChainComplexπ
      (ModuleCat.of R R) = 0 :=
    (TopPair.isZero_singularChainComplex_of_surjective_map _ _
      fun x ↦ ⟨(⟨x, trivial⟩ : (Set.univ : Set (totalSpace P))), rfl⟩).eq_of_tgt _ _
  have h : (SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst g)) (ModuleCat.of R R)).f
      (finrank ℝ (ULift.{u} ℂ)) ≫ ((thomPair (ULift.{u} ℂ) (lineBundle P)).singularChainComplexπ
        (ModuleCat.of R R)).f (finrank ℝ (ULift.{u} ℂ)) = 0 := by
    have := HomologicalComplex.congr_hom
      (TopPair.singularChainComplexπ_pair_naturality g (ModuleCat.of R R))
      (finrank ℝ (ULift.{u} ℂ))
    rw [hπ, zero_comp, zero_f] at this
    exact (HomologicalComplex.comp_f _ _ _).symm.trans this
  rw [hg] at h
  rw [thomCochain]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans zero_comp)

/-- capping, functor-typed -/
def thomCapMap (P : CirclePair.{u}) :
    ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (lineBundlePair.obj P) ⟶
      (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (base.obj P)).extend (ComplexShape.embeddingDownNatAdd (finrank ℝ (ULift.{u} ℂ))) :=
  eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) ≫ thomCapChainMap R P ≫
    extendMap (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm) _

/-- target -/
@[expose]
def baseChains : CirclePair.{u} ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  base ⋙ (TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R) ⋙
    (ComplexShape.embeddingDownNatAdd (finrank ℝ (ULift.{u} ℂ))).extendFunctor _ ⋙
      (ComplexShape.embeddingUpIntLE 1).extendFunctor _

theorem baseChains_map {P Q : CirclePair.{u}} (f : P ⟶ Q) :
    (baseChains R).map f = extendMap (extendMap (((TopPair.singularChainComplexFunctor
      (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map (base.map f)) _) _ :=
  (rfl)

def thomComparisonInr (P : CirclePair.{u}) :
    (chainsFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R, base.obj P) ⟶
      (baseChains R).obj P :=
  extendMap (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
    (ModuleCat.of R R)).map (lineBundleZeroSection.app P) ≫ thomCapMap R P) _

def thomComparisonHomotopy (P : CirclePair.{u}) :=
  (((sphereBundleHomotopy P).singularChainComplexMap (ModuleCat.of R R)).compLeft
      (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _))).compRight
    (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫ thomCapMap R P)

theorem borelChainMap_app_comp_thomComparisonInr (P : CirclePair.{u}) :
    (borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P) ≫ thomComparisonInr R P =
      extendMap ((eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) ≫
        TopPair.singularChainComplexMap (circleBorel.app P ≫ lineBundleZeroSection.app P)
          (ModuleCat.of R R)) ≫
        eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫ thomCapMap R P)
        (ComplexShape.embeddingUpIntLE 1) := by
  rw [borelChainMap_app, chainsFunctor_map_id_prod, thomComparisonInr]
  refine (extendMap_comp _ _ _).symm.trans (congrArg (extendMap · _) ?_)
  rw [← Category.assoc, ← Functor.map_comp, TopPair.singularChainComplexFunctor_obj_map]
  simp only [Category.assoc]

theorem sphereBundleIncl_comp_thomCapMap_eq_zero (P : CirclePair.{u}) :
    (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) ≫
        TopPair.singularChainComplexMap (sphereBundleIncl.app P) (ModuleCat.of R R)) ≫
      eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫ thomCapMap R P = 0 := by
  rw [thomCapMap, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc,
    thomCapChainMap, ← Category.assoc (TopPair.singularChainComplexMap _ _),
    TopPair.singularChainComplexMap_comp_absolutePushforwardCapChainMap_eq_zero _ _ _ _ _ _
      (chainComplexMap_sphereBundleIncl_comp_thomCochain R P), zero_comp, comp_zero]

variable {R} in
theorem chainComplexMap_lineBundlePair_map_comp_thomCochain {P Q : CirclePair.{u}} (f : P ⟶ Q) :
    (SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst (lineBundlePair.map f)))
      (ModuleCat.of R R)).f (finrank ℝ (ULift.{u} ℂ)) ≫ thomCochain R Q = thomCochain R P := by
  have h := HomologicalComplex.congr_hom
    (TopPair.singularChainComplexπ_pair_naturality (thomPairMap f) (ModuleCat.of R R))
    (finrank ℝ (ULift.{u} ℂ))
  have h' := singularCochainComplexMap_f_iCycles_thomCocycle R f
  rw [TopPair.singularCochainComplexMap_f_apply] at h'
  rw [lineBundlePair_map_fst, thomCochain, thomCochain]
  exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _)
    (((HomologicalComplex.comp_f _ _ _).symm.trans h).trans (HomologicalComplex.comp_f _ _ _))).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h'))

variable {R} in
theorem thomCapMap_naturality {P Q : CirclePair.{u}} (f : P ⟶ Q) :
    ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
        (lineBundlePair.map f) ≫ thomCapMap R Q =
      thomCapMap R P ≫ extendMap (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
        (ModuleCat.of R R)).map (base.map f)) _ := by
  have h := TopPair.absolutePushforwardCapChainMap_naturality (lineBundleProj.app Q)
    (ModuleCat.of R R) _ (lineBundlePair.map f) (lineBundleProj.app P) (base.map f)
    (lineBundleProj.naturality f) (thomCochain R Q) (d_comp_thomCochain R Q)
  simp only [chainComplexMap_lineBundlePair_map_comp_thomCochain] at h
  rw [thomCapMap, thomCapMap, TopPair.singularChainComplexFunctor_obj_map,
    TopPair.singularChainComplexFunctor_obj_map]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← extendMap_comp, thomCapChainMap, reassoc_of% h]

variable {R} in
theorem thomComparisonInr_naturality {P Q : CirclePair.{u}} (f : P ⟶ Q) :
    (chainsFunctor (ModuleCat.{u} R) 1).map (𝟙 (ModuleCat.of R R) ×ₘ base.map f) ≫
        thomComparisonInr R Q =
      thomComparisonInr R P ≫ (baseChains R).map f := by
  rw [chainsFunctor_map_id_prod, thomComparisonInr, thomComparisonInr, baseChains_map]
  refine (extendMap_comp _ _ _).symm.trans
    ((congrArg (extendMap · _) ?_).trans (extendMap_comp _ _ _))
  rw [← Category.assoc, ← Functor.map_comp, lineBundleZeroSection.naturality, Functor.map_comp,
    Category.assoc, thomCapMap_naturality, Category.assoc]

def thomComparisonApp (P : CirclePair.{u}) :
    CochainComplex.mappingCone ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)) ⟶
      (baseChains R).obj P :=
  CochainComplex.mappingCone.desc ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P))
    (CochainComplex.HomComplex.Cochain.ofHomotopy
      ((thomComparisonHomotopy R P).extend (ComplexShape.embeddingUpIntLE 1)))
    (thomComparisonInr R P) (by
      refine (CochainComplex.HomComplex.δ_ofHomotopy _).trans ?_
      rw [sphereBundleIncl_comp_thomCapMap_eq_zero,
        extendMap_zero]
      exact (congrArg (_ - ·) 
        (CochainComplex.HomComplex.Cochain.ofHom_zero _ _)).trans <| (sub_zero _).trans
        (congrArg _ (borelChainMap_app_comp_thomComparisonInr R P).symm))

variable {R} in
theorem thomComparisonHomotopy_hom_naturality {P Q : CirclePair.{u}} (f : P ⟶ Q) (i j : ℕ) :
    (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
        (CirclePair.forget.map (total.map f))).f i ≫ (thomComparisonHomotopy R Q).hom i j =
      (thomComparisonHomotopy R P).hom i j ≫
        (extendMap (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
          (ModuleCat.of R R)).map (base.map f)) _).f j := by
  rw [thomComparisonHomotopy, thomComparisonHomotopy, Homotopy.compRight_hom,
    Homotopy.compRight_hom, Homotopy.compLeft_hom, Homotopy.compLeft_hom]
  have h₁ := TopPair.singularChainComplexFunctor_obj_map_comp_eqToHom (C := ModuleCat.{u} R)
    (CirclePair.forget.map (total.map f)) (ModuleCat.of R R)
  have h₂ : TopPair.singularChainComplexMap (lineBundlePair.map f) (ModuleCat.of R R) ≫
      eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫ thomCapMap R Q =
      (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫ thomCapMap R P) ≫
        extendMap (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
          (ModuleCat.of R R)).map (base.map f)) _ := by
    rw [Category.assoc, ← thomCapMap_naturality, TopPair.singularChainComplexFunctor_obj_map]
    simp
  rw [← Category.assoc, ← HomologicalComplex.comp_f_assoc, h₁, HomologicalComplex.comp_f,
    Category.assoc, Category.assoc, Category.assoc,
    sphereBundleHomotopy_singularChainComplexMap_hom_comm_assoc, ← HomologicalComplex.comp_f, h₂,
    HomologicalComplex.comp_f, Category.assoc]

variable {R} in
theorem thomComparisonApp_naturality {P Q : CirclePair.{u}} (f : P ⟶ Q) :
    (circleChains R).map f ≫ thomComparisonApp R Q =
      thomComparisonApp R P ≫ (baseChains R).map f := by
  have ha : ((𝟭 (ModuleCat.{u} R)).prod (total ⋙ CirclePair.forget) ⋙
      chainsFunctor (ModuleCat.{u} R) 1).map (𝟙 (ModuleCat.of R R) ×ₘ f) =
      (chainsFunctor (ModuleCat.{u} R) 1).map
        (𝟙 (ModuleCat.of R R) ×ₘ CirclePair.forget.map (total.map f)) := rfl
  have hb : ((𝟭 (ModuleCat.{u} R)).prod base ⋙
      chainsFunctor (ModuleCat.{u} R) 1).map (𝟙 (ModuleCat.of R R) ×ₘ f) =
      (chainsFunctor (ModuleCat.{u} R) 1).map (𝟙 (ModuleCat.of R R) ×ₘ base.map f) := rfl
  -- The map of cones written with the components of `borelChainMap` at `(ModuleCat.of R R, P)`,
  -- which is `circleChains_map` and `bifunctor_map` with the sources and targets of the maps typed
  -- as the cone of `thomComparisonApp`.
  change CochainComplex.mappingCone.map ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P))
      ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, Q)) _ _
      ((borelChainMap (ModuleCat.{u} R)).naturality (𝟙 (ModuleCat.of R R) ×ₘ f)).symm ≫
        thomComparisonApp R Q = thomComparisonApp R P ≫ (baseChains R).map f
  refine HomologicalComplex.hom_ext _ _ fun p ↦ ?_
  refine CochainComplex.mappingCone.ext_from
    ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)) (p + 1) p rfl ?_ ?_
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      CochainComplex.mappingCone.inl_v_map_f_assoc, thomComparisonApp, thomComparisonApp,
      CochainComplex.mappingCone.inl_v_desc_f, CochainComplex.mappingCone.inl_v_desc_f_assoc, ha,
      chainsFunctor_map_id_prod, baseChains_map]
    simp only [CochainComplex.HomComplex.Cochain.ofHomotopy, CochainComplex.HomComplex.Cochain.mk_v]
    exact Homotopy.extendMap_f_comp_extend_hom _ _ _
      (thomComparisonHomotopy_hom_naturality f) _ _
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      CochainComplex.mappingCone.inr_f_map_f_assoc, thomComparisonApp, thomComparisonApp,
      CochainComplex.mappingCone.inr_f_desc_f, CochainComplex.mappingCone.inr_f_desc_f_assoc, hb,
      ← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, thomComparisonInr_naturality]

def thomComparison : circleChains R ⟶ baseChains R where
  app := thomComparisonApp R
  naturality _ _ f := thomComparisonApp_naturality f

end circleChains

end SymplecticGeometry
