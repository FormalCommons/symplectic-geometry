/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.FlatCoefficients

/-!
# Maps of relative cones induced by continuous maps

Let `g : M → M'` be a continuous map that sends `N ⊆ M` into `N' ⊆ M'`, and let `Z`, `Z'` be
monotone maps from the compact subsets of a space `Y` to the subsets of `M` and of `M'` with
`g ⁻¹' Z' K ⊆ Z K` for every `K`. Then `g` and its restriction `N → N'` induce morphisms of the
K-presheaves of relative chains (`TauCeti.localChainKPresheafMap`) that commute with the
inclusions of `N` and `N'` (`SymplecticGeometry.relativeConeInclusion`), so they induce a morphism
of the relative cone K-presheaves `SymplecticGeometry.relativeConeKPresheafOf R N Z p ⟶
SymplecticGeometry.relativeConeKPresheafOf R N' Z' p`
(`SymplecticGeometry.relativeConeKPresheafOfMap`): at each compact set, the map of mapping cones
`CochainComplex.mappingCone.map` of the two chain maps.

These morphisms take the identity to the identity and composites to composites, so that those
induced by a homeomorphism and by its inverse are inverse to each other
(`SymplecticGeometry.relativeConeKPresheafOfMap_homeomorph_hom_inv_id`). They commute with
the inclusions `inr` of the relative chains of `M` and `M'` into the cones. They commute with the
identifications of coefficients `SymplecticGeometry.relativeConeKPresheafOfMapCoefficientsIso`,
with the morphisms induced by a map of coefficients
(`SymplecticGeometry.relativeConeKPresheafOfCoefficientMap`), hence with the isomorphisms
`SymplecticGeometry.relativeConeKPresheafOfCoefficientIso`, and on `H⁰`, for a flat
module `V`, with the identification `SymplecticGeometry.relativeConeHomologyZeroTensorIso`
(`SymplecticGeometry.relativeConeHomologyZeroTensorIso_hom_naturality`), as
`TauCeti.localHomologyTensorIso` commutes with `TauCeti.localHomologyMap`
(`TauCeti.localHomologyTensorIso_hom_naturality`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4), for
  the relative cones.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set TopologicalSpace HomologicalComplex TauCeti
  MonoidalCategory

universe w v v' u u'

namespace SymplecticGeometry

variable {M M' : Type w} [TopologicalSpace M] [TopologicalSpace M'] (g : C(M, M'))
  {N : Set M} {N' : Set M'} (hN : MapsTo g N N') {Y : TopCat.{w}}
  {Z : Compacts Y →o Set M} {Z' : Compacts Y →o Set M'} (hZ : ∀ K, g ⁻¹' Z' K ⊆ Z K) (p : ℤ)

include hZ in
/-- If `g ⁻¹' Z' K ⊆ Z K`, the restriction `N → N'` of `g` pulls `N' ∩ Z' K` back into
`N ∩ Z K`. -/
lemma restrictMapsTo_preimage_relativeConeSupportOf_subset (K : Compacts Y) :
    g.restrictMapsTo hN ⁻¹' relativeConeSupportOf N' Z' K ⊆ relativeConeSupportOf N Z K :=
  fun x hx ↦ by
    simp only [relativeConeSupportOf_apply, mem_preimage,
      ContinuousMap.coe_restrictMapsTo_apply] at hx ⊢
    exact hZ K hx

section Map

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- The morphisms of K-presheaves of relative chains induced by `g` and by its restriction
`N → N'` commute with the inclusions of `N` and `N'`. -/
@[reassoc]
lemma relativeConeInclusion_comp_localChainKPresheafMap :
    relativeConeInclusion R N Z p ≫ localChainKPresheafMap R g hZ p =
      localChainKPresheafMap R (g.restrictMapsTo hN)
          (restrictMapsTo_preimage_relativeConeSupportOf_subset g hN hZ) p ≫
        relativeConeInclusion R N' Z' p := by
  rw [relativeConeInclusion_def, relativeConeInclusion_def, localChainKPresheafMap_comp,
    localChainKPresheafMap_comp]
  simp only [ContinuousMap.subtypeVal_comp_restrictMapsTo]

/-- The morphism of relative cone K-presheaves `relativeConeKPresheafOf R N Z p ⟶
relativeConeKPresheafOf R N' Z' p` induced by a continuous map `g : M → M'` that sends `N` into
`N'`, with `g ⁻¹' Z' K ⊆ Z K` for every `K`: the map of mapping cones of the morphisms of
K-presheaves of relative chains induced by the restriction `N → N'` of `g` and by `g`. -/
def relativeConeKPresheafOfMap :
    relativeConeKPresheafOf R N Z p ⟶ relativeConeKPresheafOf R N' Z' p :=
  NatTrans.mappingConeFunctorMap
    (localChainKPresheafMap R (g.restrictMapsTo hN)
      (restrictMapsTo_preimage_relativeConeSupportOf_subset g hN hZ) p)
    (localChainKPresheafMap R g hZ p)
    (relativeConeInclusion_comp_localChainKPresheafMap g hN hZ p R)

lemma relativeConeKPresheafOfMap_def :
    relativeConeKPresheafOfMap g hN hZ p R =
      NatTrans.mappingConeFunctorMap
        (localChainKPresheafMap R (g.restrictMapsTo hN)
          (restrictMapsTo_preimage_relativeConeSupportOf_subset g hN hZ) p)
        (localChainKPresheafMap R g hZ p)
        (relativeConeInclusion_comp_localChainKPresheafMap g hN hZ p R) :=
  (rfl)

/-- At a compact set `K`, the morphism of relative cones induced by `g` is the map of mapping
cones of the chain maps `C_(p - •)(N, N ∖ Z K) ⟶ C_(p - •)(N', N' ∖ Z' K)` and
`C_(p - •)(M, M ∖ Z K) ⟶ C_(p - •)(M', M' ∖ Z' K)` induced by `g`. -/
lemma relativeConeKPresheafOfMap_app (K : (Compacts Y)ᵒᵖ) :
    (relativeConeKPresheafOfMap g hN hZ p R).app K =
      CochainComplex.mappingCone.map _ _
        ((localChainKPresheafMap R (g.restrictMapsTo hN)
          (restrictMapsTo_preimage_relativeConeSupportOf_subset g hN hZ) p).app K)
        ((localChainKPresheafMap R g hZ p).app K)
        (congr_app (relativeConeInclusion_comp_localChainKPresheafMap g hN hZ p R) K) :=
  (rfl)

/-- The morphism of relative cones induced by `g` commutes with the inclusions `inr` of the
relative chains of `M` and `M'` into the cones: after `inr`, it is the morphism of relative
chains induced by `g`. -/
@[simp, reassoc]
lemma mappingConeInr_comp_relativeConeKPresheafOfMap :
    NatTrans.mappingConeInr (relativeConeInclusion R N Z p) ≫
        relativeConeKPresheafOfMap g hN hZ p R =
      localChainKPresheafMap R g hZ p ≫ NatTrans.mappingConeInr (relativeConeInclusion R N' Z' p) :=
  NatTrans.mappingConeInr_comp_mappingConeFunctorMap _ _ _

/-- The morphism of relative cones induced by the identity of `M` is the identity. -/
@[simp]
lemma relativeConeKPresheafOfMap_id (hN : MapsTo (ContinuousMap.id M) N N)
    (hZ : ∀ K, ContinuousMap.id M ⁻¹' Z K ⊆ Z K) :
    relativeConeKPresheafOfMap (ContinuousMap.id M) hN hZ p R = 𝟙 _ := by
  rw [relativeConeKPresheafOfMap_def]
  refine Eq.trans ?_
    (NatTrans.mappingConeFunctorMap_id (τ := relativeConeInclusion R N Z p) (by simp))
  congr 1
  · simp only [ContinuousMap.restrictMapsTo_id, localChainKPresheafMap_id]
  · exact localChainKPresheafMap_id R hZ p

/-- The morphisms of relative cones induced by `g` and `g'` compose to the one induced by
`g' ∘ g`. -/
@[reassoc (attr := simp)]
lemma relativeConeKPresheafOfMap_comp {M'' : Type w} [TopologicalSpace M''] (g' : C(M', M''))
    {N'' : Set M''} (hN' : MapsTo g' N' N'') {Z'' : Compacts Y →o Set M''}
    (hZ' : ∀ K, g' ⁻¹' Z'' K ⊆ Z' K) :
    relativeConeKPresheafOfMap g hN hZ p R ≫ relativeConeKPresheafOfMap g' hN' hZ' p R =
      relativeConeKPresheafOfMap (g'.comp g) (hN'.comp hN)
        (fun K ↦ (preimage_mono (hZ' K)).trans (hZ K)) p R := by
  rw [relativeConeKPresheafOfMap_def, relativeConeKPresheafOfMap_def,
    relativeConeKPresheafOfMap_def]
  refine (NatTrans.mappingConeFunctorMap_comp _ _ _ _ _ _).symm.trans ?_
  congr 1
  · simp only [localChainKPresheafMap_comp, ← ContinuousMap.restrictMapsTo_comp]
  · exact localChainKPresheafMap_comp R g g' hZ hZ' p

/-- If `g' ∘ g` is the identity of `M`, the morphism of relative cones induced by `g` followed by
the one induced by `g'` is the identity. -/
@[reassoc]
lemma relativeConeKPresheafOfMap_comp_eq_id (g' : C(M', M)) (hN' : MapsTo g' N' N)
    (hZ' : ∀ K, g' ⁻¹' Z K ⊆ Z' K) (hgg' : g'.comp g = ContinuousMap.id M) :
    relativeConeKPresheafOfMap g hN hZ p R ≫ relativeConeKPresheafOfMap g' hN' hZ' p R = 𝟙 _ := by
  rw [relativeConeKPresheafOfMap_comp]
  -- `hgg'` cannot be rewritten in place, since the proofs of the hypotheses depend on `g' ∘ g`
  have key : ∀ (f : C(M, M)) (_ : f = ContinuousMap.id M) (hN : MapsTo f N N)
      (hZ : ∀ K, f ⁻¹' Z K ⊆ Z K), relativeConeKPresheafOfMap f hN hZ p R = 𝟙 _ := by
    rintro f rfl hN hZ
    exact relativeConeKPresheafOfMap_id (p := p) (R := R) hN hZ
  exact key _ hgg' _ _

/-- For a homeomorphism `φ : M ≃ₜ M'` with `φ(N) ⊆ N'` and `φ⁻¹(N') ⊆ N`, the morphism of relative
cones induced by `φ` followed by the one induced by `φ.symm` is the identity. -/
@[reassoc (attr := simp)]
lemma relativeConeKPresheafOfMap_homeomorph_hom_inv_id (φ : M ≃ₜ M') (hN : MapsTo φ N N')
    (hN' : MapsTo φ.symm N' N) (hZ : ∀ K, φ ⁻¹' Z' K ⊆ Z K) (hZ' : ∀ K, φ.symm ⁻¹' Z K ⊆ Z' K) :
    relativeConeKPresheafOfMap φ.toContinuousMap hN hZ p R ≫
        relativeConeKPresheafOfMap φ.symm.toContinuousMap hN' hZ' p R = 𝟙 _ :=
  relativeConeKPresheafOfMap_comp_eq_id _ _ _ p R _ _ _ φ.symm_comp_toContinuousMap

/-- For a homeomorphism `φ : M ≃ₜ M'` with `φ(N) ⊆ N'` and `φ⁻¹(N') ⊆ N`, the morphism of relative
cones induced by `φ.symm` followed by the one induced by `φ` is the identity. -/
@[reassoc (attr := simp)]
lemma relativeConeKPresheafOfMap_homeomorph_inv_hom_id (φ : M ≃ₜ M') (hN : MapsTo φ N N')
    (hN' : MapsTo φ.symm N' N) (hZ : ∀ K, φ ⁻¹' Z' K ⊆ Z K) (hZ' : ∀ K, φ.symm ⁻¹' Z K ⊆ Z' K) :
    relativeConeKPresheafOfMap φ.symm.toContinuousMap hN' hZ' p R ≫
        relativeConeKPresheafOfMap φ.toContinuousMap hN hZ p R = 𝟙 _ :=
  relativeConeKPresheafOfMap_comp_eq_id _ _ _ p R _ _ _ φ.toContinuousMap_comp_symm

end Map

section MapCoefficients

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
  {B : Type u'} [Category.{v'} B] [HasCoproducts.{w} B] [Abelian B]
  (F : A ⥤ B) [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F]
  [PreservesFiniteColimits F] (R : A)

/-- The identification `SymplecticGeometry.relativeConeKPresheafOfMapCoefficientsIso` of the
relative cone mapped termwise by `F` with the relative cone with coefficients `F R` commutes with
the morphisms of relative cones induced by `g`. -/
@[reassoc]
lemma relativeConeKPresheafOfMapCoefficientsIso_hom_naturality :
    Functor.whiskerRight (relativeConeKPresheafOfMap g hN hZ p R) (F.mapHomologicalComplex _) ≫
        (relativeConeKPresheafOfMapCoefficientsIso N' Z' p F R).hom =
      (relativeConeKPresheafOfMapCoefficientsIso N Z p F R).hom ≫
        relativeConeKPresheafOfMap g hN hZ p (F.obj R) := by
  rw [relativeConeKPresheafOfMapCoefficientsIso_def, relativeConeKPresheafOfMapCoefficientsIso_def,
    Iso.trans_hom, Iso.trans_hom, relativeConeKPresheafOfMap_def, relativeConeKPresheafOfMap_def,
    NatTrans.mappingConeFunctorMapIso_hom, NatTrans.mappingConeFunctorMapIso_hom]
  -- the composites are joined with `Eq.trans`: their middle objects are the mapping cone functors,
  -- which `relativeConeKPresheafOf` folds, so the rewriting lemmas do not match them
  refine (NatTrans.mappingConeFunctorCompMapHomologicalComplexIso_hom_map_assoc _ _ _ F _).trans
    ((congrArg (_ ≫ ·) ((NatTrans.mappingConeFunctorMap_comp ..).symm.trans
      (Eq.trans ?_ (NatTrans.mappingConeFunctorMap_comp ..)))).trans (Category.assoc _ _ _).symm)
  congr 1
  · exact whiskerRight_localChainKPresheafMap_comp_localChainKPresheafMapCoefficientsIso_hom ..
  · exact whiskerRight_localChainKPresheafMap_comp_localChainKPresheafMapCoefficientsIso_hom ..

end MapCoefficients

section CoefficientMap

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] {R R' : A} (f : R ⟶ R')

/-- The morphisms of relative cones induced by `g` commute with the morphisms
`SymplecticGeometry.relativeConeKPresheafOfCoefficientMap` induced by a morphism of coefficients
`f : R ⟶ R'`. -/
@[reassoc]
lemma relativeConeKPresheafOfCoefficientMap_naturality :
    relativeConeKPresheafOfMap g hN hZ p R ≫ relativeConeKPresheafOfCoefficientMap N' Z' p f =
      relativeConeKPresheafOfCoefficientMap N Z p f ≫ relativeConeKPresheafOfMap g hN hZ p R' := by
  rw [relativeConeKPresheafOfCoefficientMap_def, relativeConeKPresheafOfCoefficientMap_def,
    relativeConeKPresheafOfMap_def, relativeConeKPresheafOfMap_def]
  refine (NatTrans.mappingConeFunctorMap_comp ..).symm.trans
    (Eq.trans ?_ (NatTrans.mappingConeFunctorMap_comp ..))
  congr 1
  · exact localChainKPresheafMap_comp_localChainKPresheafCoefficientMap ..
  · exact localChainKPresheafMap_comp_localChainKPresheafCoefficientMap ..

end CoefficientMap

section Flat

variable {k : Type w} [CommRing k] (V : ModuleCat.{w} k) [Module.Flat k V]

/-- **Naturality of `H⁰` of relative cones with flat coefficients.** The identification
`SymplecticGeometry.relativeConeHomologyZeroTensorIso` of `H⁰(cone; k) ⊗ V` with `H⁰(cone; V)`
commutes with the maps that the morphisms of relative cones induced by `g` give on `H⁰`. -/
@[reassoc]
theorem relativeConeHomologyZeroTensorIso_hom_naturality :
    Functor.whiskerRight (Functor.whiskerRight (relativeConeKPresheafOfMap g hN hZ p
        (ModuleCat.of k k)) (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0))
        (tensorRight V) ≫ (relativeConeHomologyZeroTensorIso N' Z' p V).hom =
      (relativeConeHomologyZeroTensorIso N Z p V).hom ≫
        Functor.whiskerRight (relativeConeKPresheafOfMap g hN hZ p V)
          (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0) := by
  refine (whiskerRight_whiskerRight_comp_relativeConeHomologyZeroTensorIso_hom N' Z' p V _).trans
    ?_
  rw [relativeConeKPresheafOfMapCoefficientsIso_hom_naturality_assoc,
    relativeConeKPresheafOfCoefficientIso_hom,
    relativeConeKPresheafOfCoefficientMap_naturality]
  ext K : 2
  simp [relativeConeHomologyZeroTensorIso_hom_app, homologyMap_comp]

end Flat

end SymplecticGeometry

end
