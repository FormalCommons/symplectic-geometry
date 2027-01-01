/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.HomeomorphFinrank
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Homeomorph
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Interior.Basic

/-!
# The comparison map of the relative cone commutes with transport along homeomorphisms

Let `M` and `M'` be Hausdorff `(n + 1)`-manifolds with boundary, with tame boundary subsets `N`
and `N'`, models `I` of `M` and `I'` of `M'` on spaces `E` and `E'` of dimension `n + 1` with
`N ⊆ I.boundary M` and `N' ⊆ I'.boundary M'`, and let `φ : M ≃ₜ M'` be a homeomorphism with
`φ(N) ⊆ N'` and `φ⁻¹(N') ⊆ N`. This file shows that the comparison maps
`SymplecticGeometry.relativeConeHomologyZeroSheafToOrientationSheaf` from the cohomology sheaf of
the relative cone to the orientation sheaf, of `M` and of `M'`, commute with the transports along
`φ`: `SymplecticGeometry.relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph` for the cones
and `SymplecticGeometry.orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` for the orientation
sheaves: this is
`SymplecticGeometry.relativeConeHomologyZeroSheafToOrientationSheaf_naturality_homeomorph`.

As for `SymplecticGeometry.orientationRelBoundarySheafToOrientationSheaf_naturality_homeomorph`,
whose proof this one follows, both sides are morphisms into the orientation sheaf of `M'`, so they
are compared on the stalks at the interior points `y` of `M'`
(`SymplecticGeometry.orientationSheaf_hom_ext`), read in local homology. There, by
`SymplecticGeometry.relativeConeHomologyZeroSheafToOrientationSheaf_hom_app_comp_germ` on both
manifolds, both sides send the germ at `y` of a section to the image under the map of local
homology of `φ` of its germ at `φ⁻¹(y)`: on one side by the germ lemma
`SymplecticGeometry.relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph_hom_app_germ_comp` of
`RelativeCone/Homeomorph`, on the other by the computation of the stalk isomorphism
`SymplecticGeometry.orientationSheafStalkIsoOfFinrankEqOfHomeomorph` at interior points in local
homology.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition A.6.2 and Lemma A.6.4 (Lemma A.6.3 in
  arXiv:1309.2370v4).
-/

public section

noncomputable section

open CategoryTheory Opposite Set TopologicalSpace TauCeti Module

universe w v u

namespace SymplecticGeometry

section Orientation

variable {n : ℕ} {M M' : Type w} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [TopologicalSpace M'] [T2Space M']
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M'] {N : Set M} {N' : Set M'}

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' M']
  (k : Type w) [Ring k]

/-- **Naturality of `relativeConeHomologyZeroSheafToOrientationSheaf` for a homeomorphism.** Let
`M`, `M'` be Hausdorff `(n + 1)`-manifolds with boundary with tame boundary subsets `N`, `N'`, and
models `I`, `I'` on spaces of dimension `n + 1` with `N ⊆ I.boundary M` and
`N' ⊆ I'.boundary M'`. For a homeomorphism `φ : M ≃ₜ M'` with `φ(N) ⊆ N'` and `φ⁻¹(N') ⊆ N`, the
transport `relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph` of the cohomology sheaves of
the relative cones followed by the comparison map of `M'` is the pushforward along
`(TopCat.isoOfHomeo φ).hom` of the comparison map of `M` followed by the transport
`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` of the orientation sheaves. -/
@[reassoc]
theorem relativeConeHomologyZeroSheafToOrientationSheaf_naturality_homeomorph
    (hE : finrank ℝ E = n + 1) (hE' : finrank ℝ E' = n + 1) (hNI : N ⊆ I.boundary M)
    (hNI' : N' ⊆ I'.boundary M') (hN : IsTameBoundarySubset n N)
    (hN' : IsTameBoundarySubset n N') (φ : M ≃ₜ M') (hφN : MapsTo φ N N')
    (hφN' : MapsTo φ.symm N' N) :
    (relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph (ModuleCat.of k k) φ hN hN' hφN
        hφN').hom ≫ relativeConeHomologyZeroSheafToOrientationSheaf k hE' hNI' hN' =
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of M') φ).hom).map
          (relativeConeHomologyZeroSheafToOrientationSheaf k hE hNI hN) ≫
        (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I I' (hE.trans hE'.symm)
          φ).hom := by
  refine orientationSheaf_hom_ext k M' I' ?_
  rintro ⟨q, hqI⟩
  obtain ⟨p, rfl⟩ : ∃ p : M, φ p = q := ⟨φ.symm q, φ.apply_symm_apply q⟩
  have hpI : p ∈ I.interior M := by
    simpa using φ.symm.isOpenEmbedding.isLocalHomeomorph.mapsTo_modelWithCorners_interior I' I
      (hE'.trans hE.symm) hqI
  rw [← cancel_mono ((orientationSheafStalkIsoOfMemInterior k M' I' ⟨φ p, hqI⟩).hom ≫
    eqToHom (congrArg (localHomology (ModuleCat.of k k) ({φ p} : Set M')) hE'))]
  refine TopCat.Presheaf.stalk_hom_ext _ fun W hW ↦ ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc,
    TopCat.Presheaf.stalkFunctor_map_germ_assoc]
  rw [relativeConeHomologyZeroSheafToOrientationSheaf_hom_app_comp_germ k hE' hNI' hN' W
      ⟨φ p, hqI⟩ hW,
    ← germ_orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom_assoc k I I' (hE.trans hE'.symm) φ W
      p hW]
  have hfin :=
  orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
    k I I' (hE.trans hE'.symm) φ ⟨p, hpI⟩ (φ p) rfl hqI
  rw [eqToHom_refl, Category.id_comp] at hfin
  rw [reassoc_of% hfin]
  have hdeg : ∀ (a b c : ℕ) (hab : a = b) (hbc : b = c),
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({p} : Set M)) hab) ≫
        localHomologyMap (ModuleCat.of k k) φ.toContinuousMap (S := {p}) (T := {φ p})
          (fun _ hx ↦ φ.injective (Set.mem_singleton_iff.1 hx)) b ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({φ p} : Set M')) hbc) =
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({p} : Set M)) (hab.trans hbc)) ≫
        localHomologyMap (ModuleCat.of k k) φ.toContinuousMap (S := {p}) (T := {φ p})
          (fun _ hx ↦ φ.injective (Set.mem_singleton_iff.1 hx)) c := by
    rintro a _ _ rfl rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [hdeg _ _ _ (hE.trans hE'.symm) hE']
  -- both sides are now the germ at `p` of the section, read in local homology, followed by the
  -- map of local homology of `φ`
  refine Eq.trans ?_ ((reassoc_of%
    (relativeConeHomologyZeroSheafToOrientationSheaf_hom_app_comp_germ k hE hNI hN
      ((Opens.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of M') φ).hom).obj W)
      ⟨p, hpI⟩ hW)) _).symm
  exact relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph_hom_app_germ_comp (ModuleCat.of k k)
    hN hN' φ hφN hφN' W (I.notMem_of_mem_interior_of_subset_boundary hpI hNI) hW

end Orientation

end SymplecticGeometry

end
