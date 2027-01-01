/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Map

/-!
# Relative cones along a support map that misses `N`

Let `Z` be a monotone map from the compact subsets of a space `Y` to the subsets of `M`, and
`N ⊆ M` a set that meets no `Z L`, such as the empty set. Then the first term
`C_(p - •)(N, N ∖ Z L)` of the relative cone `SymplecticGeometry.relativeConeKPresheafOf R N Z p`
vanishes at every compact set, so the inclusion `inr` of the second term is an isomorphism of
K-presheaves (`SymplecticGeometry.isIso_mappingConeInr_relativeConeInclusion_of_disjoint`), and the
cohomology of the cone in degree `p - m` is, naturally in the compact set, the local homology
`Hₘ(M, M ∖ Z L)`: this is `SymplecticGeometry.relativeConeKPresheafOfHomologyNatIsoOfDisjoint`,
whose components are the isomorphisms
`SymplecticGeometry.relativeConeKPresheafOfHomologyIsoOfDisjoint` of a single compact set.
It commutes with the maps induced by a continuous map `g : M → M'`
(`SymplecticGeometry.relativeConeKPresheafOfHomologyNatIsoOfDisjoint_hom_naturality`):
on the cone, the morphism `SymplecticGeometry.relativeConeKPresheafOfMap`, and on local homology,
Tau Ceti's `TauCeti.localHomologyMap`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4), for
  the relative cones.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set TopologicalSpace HomologicalComplex TauCeti

universe w v u

namespace SymplecticGeometry

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M : Type w} [TopologicalSpace M] {N : Set M} {Y : TopCat.{w}} {Z : Compacts Y →o Set M}
  (p : ℤ)

/-- If `N` meets no `Z L`, the inclusion `inr` of the relative chains of `M` along `Z` into the
relative cone is an isomorphism of K-presheaves, as the first term of the cone vanishes at every
compact set. -/
lemma isIso_mappingConeInr_relativeConeInclusion_of_disjoint (hN : ∀ L, Disjoint N (Z L)) :
    IsIso (NatTrans.mappingConeInr (relativeConeInclusion R N Z p)) := by
  have (K : (Compacts Y)ᵒᵖ) :
      IsIso ((NatTrans.mappingConeInr (relativeConeInclusion R N Z p)).app K) := by
    rw [NatTrans.mappingConeInr_app]
    exact isIso_inr_relativeConeInclusion_app_of_disjoint R p (hN K.unop)
  exact NatIso.isIso_of_isIso_app (NatTrans.mappingConeInr (relativeConeInclusion R N Z p))

/-- **Away from `N`, the relative cone computes local homology, naturally in the compact set.**
If `N` meets no `Z L`, then for `m : ℕ` with `p - m = i`, the cohomology in degree `i` of the
relative cone `relativeConeKPresheafOf R N Z p` is isomorphic, as a K-presheaf on `Y`, to
`L ↦ Hₘ(M, M ∖ Z L)`: the inverse of the inclusion `inr` of the second term, on cohomology,
followed by `TauCeti.localChainKPresheafHomologyIsoOf`. Its components are
`relativeConeKPresheafOfHomologyIsoOfDisjoint`
(`relativeConeKPresheafOfHomologyNatIsoOfDisjoint_hom_app`). -/
def relativeConeKPresheafOfHomologyNatIsoOfDisjoint (hN : ∀ L, Disjoint N (Z L)) (m : ℕ)
    {i : ℤ} (hi : p - m = i) :
    relativeConeKPresheafOf R N Z p ⋙ homologyFunctor A (ComplexShape.up ℤ) i ≅
      Z.monotone.functor.op ⋙ localHomologyFunctor R M m :=
  haveI := isIso_mappingConeInr_relativeConeInclusion_of_disjoint R p hN
  (Functor.isoWhiskerRight (asIso (NatTrans.mappingConeInr (relativeConeInclusion R N Z p)))
      (homologyFunctor A (ComplexShape.up ℤ) i)).symm ≪≫
    localChainKPresheafHomologyIsoOf R Z p m hi

lemma relativeConeKPresheafOfHomologyNatIsoOfDisjoint_def (hN : ∀ L, Disjoint N (Z L)) (m : ℕ)
    {i : ℤ} (hi : p - m = i) :
    relativeConeKPresheafOfHomologyNatIsoOfDisjoint R p hN m hi =
      haveI := isIso_mappingConeInr_relativeConeInclusion_of_disjoint R p hN
      (Functor.isoWhiskerRight (asIso (NatTrans.mappingConeInr (relativeConeInclusion R N Z p)))
          (homologyFunctor A (ComplexShape.up ℤ) i)).symm ≪≫
        localChainKPresheafHomologyIsoOf R Z p m hi :=
  (rfl)

/-- After the inclusion `inr` of the second term into the cone, on cohomology,
`relativeConeKPresheafOfHomologyNatIsoOfDisjoint` is the identification
`TauCeti.localChainKPresheafHomologyIsoOf` of the cohomology of the relative chains of `M` with
local homology. -/
@[reassoc]
lemma whiskerRight_mappingConeInr_comp_relativeConeKPresheafOfHomologyNatIsoOfDisjoint_hom
    (hN : ∀ L, Disjoint N (Z L)) (m : ℕ) {i : ℤ} (hi : p - m = i) :
    Functor.whiskerRight (NatTrans.mappingConeInr (relativeConeInclusion R N Z p))
        (homologyFunctor A (ComplexShape.up ℤ) i) ≫
        (relativeConeKPresheafOfHomologyNatIsoOfDisjoint R p hN m hi).hom =
      (localChainKPresheafHomologyIsoOf R Z p m hi).hom := by
  rw [relativeConeKPresheafOfHomologyNatIsoOfDisjoint_def, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerRight_inv, ← Category.assoc, ← Functor.whiskerRight_comp, asIso_inv,
    IsIso.hom_inv_id, Functor.whiskerRight_id', Category.id_comp]

/-- The components of `relativeConeKPresheafOfHomologyNatIsoOfDisjoint` are the isomorphisms
`relativeConeKPresheafOfHomologyIsoOfDisjoint` at each compact set. -/
lemma relativeConeKPresheafOfHomologyNatIsoOfDisjoint_hom_app (hN : ∀ L, Disjoint N (Z L))
    (m : ℕ) {i : ℤ} (hi : p - m = i) (L : Compacts Y) :
    (relativeConeKPresheafOfHomologyNatIsoOfDisjoint R p hN m hi).hom.app (op L) =
      (relativeConeKPresheafOfHomologyIsoOfDisjoint R p (hN L) m hi).hom := by
  have := isIso_inr_relativeConeInclusion_app_of_disjoint R p (hN L)
  refine (cancel_epi (homologyMap (CochainComplex.mappingCone.inr
    ((relativeConeInclusion R N Z p).app (op L))) i)).1 ?_
  -- the two sides are composed through the values of the cone, read once as values of
  -- `relativeConeKPresheafOf` and once as mapping cones, so the steps are joined by `Eq.trans`
  exact (congr_app
    (whiskerRight_mappingConeInr_comp_relativeConeKPresheafOfHomologyNatIsoOfDisjoint_hom R p hN m
      hi) (op L)).trans ((localChainKPresheafHomologyIsoOf_hom_app R Z p m hi (op L)).trans
      (homologyMap_inr_comp_relativeConeKPresheafOfHomologyIsoOfDisjoint_hom R p (hN L) m hi).symm)

variable {M' : Type w} [TopologicalSpace M'] (g : C(M, M')) {N' : Set M'} (hN : MapsTo g N N')
  {Z' : Compacts Y →o Set M'} (hZ : ∀ K, g ⁻¹' Z' K ⊆ Z K)

/-- **`relativeConeKPresheafOfHomologyNatIsoOfDisjoint` commutes with maps.** For a continuous
map `g : M → M'` that sends `N` into `N'`, with `g ⁻¹' Z' K ⊆ Z K`, where `N` meets no `Z L` and
`N'` no `Z' L`, the map on cohomology of the morphism of relative cones induced by `g`, read in
local homology at both ends, is the map `Hₘ(M, M ∖ Z K) ⟶ Hₘ(M', M' ∖ Z' K)` induced by `g`. -/
@[reassoc]
theorem relativeConeKPresheafOfHomologyNatIsoOfDisjoint_hom_naturality
    (h₀ : ∀ L, Disjoint N (Z L)) (h₀' : ∀ L, Disjoint N' (Z' L)) (m : ℕ) {i : ℤ}
    (hi : p - m = i) (K : (Compacts Y)ᵒᵖ) :
    homologyMap ((relativeConeKPresheafOfMap g hN hZ p R).app K) i ≫
        (relativeConeKPresheafOfHomologyNatIsoOfDisjoint R p h₀' m hi).hom.app K =
      (relativeConeKPresheafOfHomologyNatIsoOfDisjoint R p h₀ m hi).hom.app K ≫
        localHomologyMap R g (hZ K.unop) m := by
  have := isIso_mappingConeInr_relativeConeInclusion_of_disjoint R p h₀
  refine (cancel_epi (homologyMap ((NatTrans.mappingConeInr
    (relativeConeInclusion R N Z p)).app K) i)).1 ?_
  have h₁ : homologyMap ((NatTrans.mappingConeInr (relativeConeInclusion R N Z p)).app K) i ≫
      (relativeConeKPresheafOfHomologyNatIsoOfDisjoint R p h₀ m hi).hom.app K =
        (localChainKPresheafHomologyIsoOf R Z p m hi).hom.app K :=
    congr_app (whiskerRight_mappingConeInr_comp_relativeConeKPresheafOfHomologyNatIsoOfDisjoint_hom
      R p h₀ m hi) K
  have h₂ : homologyMap ((NatTrans.mappingConeInr (relativeConeInclusion R N' Z' p)).app K) i ≫
      (relativeConeKPresheafOfHomologyNatIsoOfDisjoint R p h₀' m hi).hom.app K =
        (localChainKPresheafHomologyIsoOf R Z' p m hi).hom.app K :=
    congr_app (whiskerRight_mappingConeInr_comp_relativeConeKPresheafOfHomologyNatIsoOfDisjoint_hom
      R p h₀' m hi) K
  have h₃ : (NatTrans.mappingConeInr (relativeConeInclusion R N Z p)).app K ≫
      (relativeConeKPresheafOfMap g hN hZ p R).app K =
        (localChainKPresheafMap R g hZ p).app K ≫
          (NatTrans.mappingConeInr (relativeConeInclusion R N' Z' p)).app K :=
    congr_app (mappingConeInr_comp_relativeConeKPresheafOfMap g hN hZ p R) K
  -- the values of the cones appear both as values of `relativeConeKPresheafOf` and as mapping
  -- cones, so the steps are joined by `Eq.trans` rather than rewritten
  have h₄ : homologyMap ((NatTrans.mappingConeInr (relativeConeInclusion R N Z p)).app K) i ≫
      homologyMap ((relativeConeKPresheafOfMap g hN hZ p R).app K) i ≫
        (relativeConeKPresheafOfHomologyNatIsoOfDisjoint R p h₀' m hi).hom.app K =
      homologyMap ((localChainKPresheafMap R g hZ p).app K) i ≫
        (localChainKPresheafHomologyIsoOf R Z' p m hi).hom.app K := by
    refine (homologyMap_comp_assoc _ _ _ _).symm.trans ?_
    rw [h₃]
    exact (homologyMap_comp_assoc _ _ _ _).trans (congrArg (_ ≫ ·) h₂)
  have h₅ : homologyMap ((localChainKPresheafMap R g hZ p).app K) i ≫
      (localChainKPresheafHomologyIsoOf R Z' p m hi).hom.app K =
        (localChainKPresheafHomologyIsoOf R Z p m hi).hom.app K ≫
          localHomologyMap R g (hZ K.unop) m :=
    (congrArg (_ ≫ ·) (localChainKPresheafHomologyIsoOf_hom_app R Z' p m hi K)).trans
      ((homologyMap_localChainKPresheafMap_app_comp_extendHomologyIso_hom R g hZ p m hi K).trans
        (congrArg (· ≫ _) (localChainKPresheafHomologyIsoOf_hom_app R Z p m hi K).symm))
  exact h₄.trans (h₅.trans ((congrArg (· ≫ _) h₁.symm).trans (Category.assoc _ _ _)))

end SymplecticGeometry

end
