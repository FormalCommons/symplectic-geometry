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

end circleChains

end SymplecticGeometry
