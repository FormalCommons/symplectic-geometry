/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SliceHomologyOrientation
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SliceHomologyZero
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.AbsoluteSliceConeHomologyZero
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SliceConeHomologyOrientation

/-!
# `H⁰` of the partial complexes over `V_I ∩ V_J`

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on a Hausdorff space `X`,
`k` a commutative ring where each isotropy group `Γ_α` has invertible order, `I ⊆ J ⊆ B` finite
sets of indices and `W = V_I ⊓ V_J`, the intersection of the footprints of `I` and `J`. For
`a = d + dim E_I` a natural number, this file identifies the cohomology in degree `0` of Tau
Ceti's partial virtual complex `R_IJ = TauCeti.ImplicitAtlas.Core.partialVirtualComplex`,
restricted to the compact sets of `W` by `TopCat.KPresheaf.pullback` along the inclusion
`W → X`, with the K-presheaf of the restriction to `W` of the virtual orientation sheaf relative
to the boundary, `virtualOrientationRelBoundary 𝒜 k`.

The isomorphism, `TauCeti.ImplicitAtlasWithBoundary.partialVirtualComplexHomologyZeroOverlapIso`,
is the pullback to `W` of the composite of

* the inverse of `H⁰` of `partialVirtualSliceComplexHom`, the map from the partial slice complex,
  an isomorphism at every compact set by `quasiIso_partialVirtualSliceComplexHom_app`;
* `partialVirtualSliceComplexHomologyZeroIso`, with `n = d + dim E_B`, the natural number
  `regLocusDim B` since it is at least `a`;

followed by `regLocusSliceTwistedLocalHomologyVirtualRelBoundaryIso`, which covers every natural
`a`, the case `a = 0` included. Its components are given by
`partialVirtualComplexHomologyZeroOverlapIso_hom_app`.

The absolute counterpart,
`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualComplexHomologyZeroOverlapIso`,
identifies the pullback to `W` of the cohomology in degree `0` of the absolute partial virtual
complex `TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualComplex` with the K-presheaf of
the restriction to `W` of the virtual orientation sheaf `virtualOrientationSheaf 𝒜 k`. It is
built in the same way, from `absolutePartialVirtualSliceComplexHom`
(`quasiIso_absolutePartialVirtualSliceComplexHom_app`),
`absolutePartialVirtualSliceComplexHomologyZeroIso` and
`regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso`, and its components are given by
`absolutePartialVirtualComplexHomologyZeroOverlapIso_hom_app`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Section 4.3
  (Lemma 4.3.1 and Lemma 4.3.2, the local computation of the partial virtual complexes).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopCat TopologicalSpace SymplecticGeometry

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core

variable {A : Type w} [DecidableEq A] {Γ : A → Type w} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (k : Type w) [CommRing k]

variable {I J B : Finset A}

/-- **`H⁰` of the partial complex over `V_I ∩ V_J` as the relative virtual orientation sheaf.**
Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on a Hausdorff space `X`,
`k` a commutative ring where each isotropy group `Γ_α` has invertible order, `I ⊆ J ⊆ B` and
`W = V_I ⊓ V_J`. For a natural number `a = d + dim E_I`, the cohomology in degree `0` of the
partial virtual complex `R_IJ`, pulled back to the compact sets of `W`, is isomorphic, as a
K-presheaf on `W`, to the K-presheaf of the restriction to `W` of
`virtualOrientationRelBoundary 𝒜 k`. -/
def partialVirtualComplexHomologyZeroOverlapIso [T2Space X]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (hIJ : I ⊆ J) (hJB : J ⊆ B) {a : ℕ}
    (ha : (a : ℤ) = d + Module.finrank ℝ ((α : I) → E α)) :
    (KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).subtypeVal)).obj
        (𝒜.partialVirtualComplex k d I hJB ⋙ HomologicalComplex.homologyFunctor _ _ 0) ≅
      Presheaf.toKPresheaf ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).sheafRestrict.obj (𝒜.virtualOrientationRelBoundary k)).obj :=
  haveI := 𝒜.isIso_whiskerRight_partialVirtualSliceComplexHom_homologyFunctor k hΓ hIJ hJB 0
  (KPresheaf.pullback _).mapIso
      ((asIso (Functor.whiskerRight (𝒜.partialVirtualSliceComplexHom k hIJ hJB)
          (HomologicalComplex.homologyFunctor _ _ 0))).symm ≪≫
        𝒜.partialVirtualSliceComplexHomologyZeroIso k hΓ hIJ hJB ha
          (𝒜.natCast_regLocusDim_of_subset (hIJ.trans hJB) ha)) ≪≫
    𝒜.regLocusSliceTwistedLocalHomologyVirtualRelBoundaryIso k hIJ hJB ha

/-- The components of `partialVirtualComplexHomologyZeroOverlapIso`: at a compact set `K` of
`W = V_I ⊓ V_J`, with image `K'` in `X`, it is the inverse of the map induced on `H⁰` by
`partialVirtualSliceComplexHom` at `K'`, then `partialVirtualSliceComplexHomologyZeroIso` at `K'`
(for `n = regLocusDim B`), then `regLocusSliceTwistedLocalHomologyVirtualRelBoundaryIso` at
`K`. -/
theorem partialVirtualComplexHomologyZeroOverlapIso_hom_app [T2Space X]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (hIJ : I ⊆ J) (hJB : J ⊆ B) {a : ℕ}
    (ha : (a : ℤ) = d + Module.finrank ℝ ((α : I) → E α))
    (K : (Compacts (TopCat.of (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
      Opens (TopCat.of X))))ᵒᵖ) :
    haveI := 𝒜.quasiIso_partialVirtualSliceComplexHom_app k hΓ hIJ hJB
      (op (K.unop.map (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J).subtypeVal
        (map_continuous _)))
    (𝒜.partialVirtualComplexHomologyZeroOverlapIso k hΓ hIJ hJB ha).hom.app K =
      inv (HomologicalComplex.homologyMap ((𝒜.partialVirtualSliceComplexHom k hIJ hJB).app
          (op (K.unop.map (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J).subtypeVal
        (map_continuous _)))) 0) ≫
        (𝒜.partialVirtualSliceComplexHomologyZeroIso k hΓ hIJ hJB ha
          (𝒜.natCast_regLocusDim_of_subset (hIJ.trans hJB) ha)).hom.app
            (op (K.unop.map (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J).subtypeVal
        (map_continuous _))) ≫
        (𝒜.regLocusSliceTwistedLocalHomologyVirtualRelBoundaryIso k hIJ hJB ha).hom.app K := by
  simp only [partialVirtualComplexHomologyZeroOverlapIso, Iso.trans_hom, Functor.mapIso_hom,
    NatTrans.comp_app, KPresheaf.pullback_map_app, Iso.symm_hom, asIso_inv,
    NatIso.isIso_inv_app, Functor.whiskerRight_app, HomologicalComplex.homologyFunctor_map,
    TopCat.hom_ofHom]
  exact Category.assoc _ _ _

/-- **`H⁰` of the absolute partial complex over `V_I ∩ V_J` as the virtual orientation sheaf.**
Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on a Hausdorff space `X`,
`k` a commutative ring where each isotropy group `Γ_α` has invertible order, `I ⊆ J ⊆ B` and
`W = V_I ⊓ V_J`. For a natural number `a = d + dim E_I`, the cohomology in degree `0` of the
absolute partial virtual complex, pulled back to the compact sets of `W`, is isomorphic, as a
K-presheaf on `W`, to the K-presheaf of the restriction to `W` of `virtualOrientationSheaf 𝒜 k`. -/
def absolutePartialVirtualComplexHomologyZeroOverlapIso [T2Space X]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (hIJ : I ⊆ J) (hJB : J ⊆ B) {a : ℕ}
    (ha : (a : ℤ) = d + Module.finrank ℝ ((α : I) → E α)) :
    (KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).subtypeVal)).obj
        (𝒜.absolutePartialVirtualComplex k I hJB ⋙ HomologicalComplex.homologyFunctor _ _ 0) ≅
      Presheaf.toKPresheaf ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).sheafRestrict.obj (𝒜.virtualOrientationSheaf k)).obj :=
  haveI := 𝒜.isIso_whiskerRight_absolutePartialVirtualSliceComplexHom_homologyFunctor k hΓ hIJ hJB 0
  (KPresheaf.pullback _).mapIso
      ((asIso (Functor.whiskerRight (𝒜.absolutePartialVirtualSliceComplexHom k hIJ hJB)
          (HomologicalComplex.homologyFunctor _ _ 0))).symm ≪≫
        𝒜.absolutePartialVirtualSliceComplexHomologyZeroIso k hΓ hIJ hJB ha
          (𝒜.natCast_regLocusDim_of_subset (hIJ.trans hJB) ha)) ≪≫
    𝒜.regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso k hIJ hJB ha

/-- The components of `absolutePartialVirtualComplexHomologyZeroOverlapIso`: at a compact set `K`
of `W = V_I ⊓ V_J`, with image `K'` in `X`, it is the inverse of the map induced on `H⁰` by
`absolutePartialVirtualSliceComplexHom` at `K'`, then
`absolutePartialVirtualSliceComplexHomologyZeroIso` at `K'` (for `n = regLocusDim B`), then
`regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso` at `K`. -/
theorem absolutePartialVirtualComplexHomologyZeroOverlapIso_hom_app [T2Space X]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (hIJ : I ⊆ J) (hJB : J ⊆ B) {a : ℕ}
    (ha : (a : ℤ) = d + Module.finrank ℝ ((α : I) → E α))
    (K : (Compacts (TopCat.of (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
      Opens (TopCat.of X))))ᵒᵖ) :
    haveI := 𝒜.quasiIso_absolutePartialVirtualSliceComplexHom_app k hΓ hIJ hJB
      (op (K.unop.map (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J).subtypeVal
        (map_continuous _)))
    (𝒜.absolutePartialVirtualComplexHomologyZeroOverlapIso k hΓ hIJ hJB ha).hom.app K =
      inv (HomologicalComplex.homologyMap ((𝒜.absolutePartialVirtualSliceComplexHom k hIJ hJB).app
          (op (K.unop.map (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J).subtypeVal
        (map_continuous _)))) 0) ≫
        (𝒜.absolutePartialVirtualSliceComplexHomologyZeroIso k hΓ hIJ hJB ha
          (𝒜.natCast_regLocusDim_of_subset (hIJ.trans hJB) ha)).hom.app
            (op (K.unop.map (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J).subtypeVal
        (map_continuous _))) ≫
        (𝒜.regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso k hIJ hJB ha).hom.app
          K := by
  simp only [absolutePartialVirtualComplexHomologyZeroOverlapIso, Iso.trans_hom,
    Functor.mapIso_hom, NatTrans.comp_app, KPresheaf.pullback_map_app, Iso.symm_hom, asIso_inv,
    NatIso.isIso_inv_app, Functor.whiskerRight_app, HomologicalComplex.homologyFunctor_map,
    TopCat.hom_ofHom]
  exact Category.assoc _ _ _

end TauCeti.ImplicitAtlasWithBoundary
