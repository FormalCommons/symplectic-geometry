/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.HomologyZeroOverlap
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Purity
public import SymplecticGeometry.Topology.Sheaves.ExtensionByZero
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Restrict
import SymplecticGeometry.LinearAlgebra.Dimension.Constructions
import SymplecticGeometry.Topology.Sheaves.SheafCondition.Sites

/-!
# `H⁰` of the partial complex as the relative virtual orientation sheaf

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on a Hausdorff, locally
compact space `X`, `k` a commutative ring where each isotropy group `Γ_α` has invertible order,
`I ⊆ J ⊆ B` finite sets of indices and `W = V_I ⊓ V_J`, the intersection of the footprints of
`I` and `J`. This file identifies the cohomology in degree `0` of Tau Ceti's partial virtual
complex `R_IJ = TauCeti.ImplicitAtlas.Core.partialVirtualComplex`, a K-presheaf on `X`, with the
K-presheaf of `j_! j^* 𝔬_(X rel ∂X)`, the extension by zero from `W` of the restriction to `W` of
the virtual orientation sheaf relative to the boundary, `virtualOrientationRelBoundary 𝒜 k`.

`R_IJ` is pure (`isPure_partialVirtualComplex`), so its cohomology in degree `0` is the K-sheaf of
a sheaf `𝓗⁰` on `X`, and the isomorphism is read from an isomorphism of sheaves
`𝓗⁰ ≅ j_! j^* 𝔬_(X rel ∂X)` (`TopCat.KPresheaf.IsPure.homologyZeroIsoOfSheafIso`). The stalks of
`𝓗⁰` vanish off `W` (`isZero_stalk_homologyZeroSheaf_partialVirtualComplex`), so `𝓗⁰` is the
extension by zero of its restriction to `W` (`TopologicalSpace.Opens.isoExtendByZeroObj`), and it
remains to compare the restrictions to `W`,
`TauCeti.ImplicitAtlasWithBoundary.partialVirtualComplexHomologyZeroSheafRestrictIso`:

* if `a = d + dim E_I` is not negative, the restriction of `𝓗⁰` to `W` is the sheaf of the
  pullback to `W` of its K-sheaf (`TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso`), and
  that pullback is identified with the K-presheaf of the restriction of `𝔬_(X rel ∂X)` by
  `partialVirtualComplexHomologyZeroOverlapIso`;
* if `a < 0`, the regular locus `X_I^reg` is empty (`regLocus_eq_empty_of_neg`), so is the
  footprint `V_I` (`TauCeti.ImplicitAtlas.Core.footprint_eq_empty_of_regLocus_eq_empty`), hence
  so is `W`, and any two sheaves on `W` are isomorphic (`TopCat.Sheaf.isTerminalOfIsEmpty`).

## Main definitions

* `TauCeti.ImplicitAtlasWithBoundary.partialVirtualComplexHomologyZeroIso`: the isomorphism of
  K-presheaves `𝓗⁰(R_IJ) ≅ j_! j^* 𝔬_(X rel ∂X)` on `X`.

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

variable [T2Space X] [LocallyCompactSpace X]

/-- **`H⁰` of the partial complex and the relative virtual orientation sheaf agree on
`V_I ∩ V_J`.** Let `𝒜` be an implicit atlas with boundary on a Hausdorff, locally compact space
`X`, `k` a commutative ring where each isotropy group `Γ_α` has invertible order, `I ⊆ J ⊆ B`
and `W = V_I ⊓ V_J`. The restriction to `W` of the sheaf `𝓗⁰` of the pure partial virtual
complex `R_IJ` is isomorphic to the restriction to `W` of `virtualOrientationRelBoundary 𝒜 k`.
If `d + dim E_I` is not negative, this is the sheaf form of
`partialVirtualComplexHomologyZeroOverlapIso`; otherwise `W` is empty. -/
def partialVirtualComplexHomologyZeroSheafRestrictIso (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))
    (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrict.obj
        (𝒜.isPure_partialVirtualComplex k hΓ hIJ hJB).homologyZeroSheaf ≅
      (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrict.obj
        (𝒜.virtualOrientationRelBoundary k) :=
  if ha : 0 ≤ d + Module.finrank ℝ ((α : I) → E α) then
    let W : Opens (TopCat.of X) := 𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J
    let hF := 𝒜.isPure_partialVirtualComplex k hΓ hIJ hJB
    W.sheafRestrict.mapIso (eqToIso hF.homologyZeroSheaf_def) ≪≫
      (Sheaf.sheafEquivKSheafInverseSheafRestrictIso W).app hF.homologyZeroKSheaf ≪≫
      (sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of W)).inverse.mapIso
        (ObjectProperty.isoMk _
          (eqToIso (congrArg (KPresheaf.pullback _).obj hF.homologyZeroKSheaf_obj) ≪≫
            𝒜.partialVirtualComplexHomologyZeroOverlapIso k hΓ hIJ hJB
              (a := (d + Module.finrank ℝ ((α : I) → E α)).toNat) (Int.toNat_of_nonneg ha) ≪≫
            eqToIso (sheafEquivKSheaf_functor_obj_obj _ _ _).symm)) ≪≫
      ((sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of W)).unitIso.app _).symm
  else
    haveI : IsEmpty (TopCat.of (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X))) :=
      ⟨fun x ↦ by
        have hI := not_le.1 ha
        rw [Module.natCast_finrank_pi_finset] at hI
        simpa [𝒜.footprint_eq_empty_of_regLocus_eq_empty (𝒜.regLocus_eq_empty_of_neg hI)] using
          x.property.1⟩
    (Sheaf.isTerminalOfIsEmpty _).uniqueUpToIso (Sheaf.isTerminalOfIsEmpty _)

/-- If `d + dim E_I` is not negative, `partialVirtualComplexHomologyZeroSheafRestrictIso` compares
the restriction to `W = V_I ⊓ V_J` of the sheaf `𝓗⁰` with the sheaf of the pullback to `W` of its
K-sheaf (`TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso`), applies the sheaf functor to
`partialVirtualComplexHomologyZeroOverlapIso`, for `a` the natural number `d + dim E_I`, and
comes back by the unit of the equivalence of sheaves and K-sheaves. -/
theorem partialVirtualComplexHomologyZeroSheafRestrictIso_of_nonneg
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (ha : 0 ≤ d + Module.finrank ℝ ((α : I) → E α)) :
    𝒜.partialVirtualComplexHomologyZeroSheafRestrictIso k hΓ hIJ hJB =
      (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrict.mapIso
          (eqToIso (𝒜.isPure_partialVirtualComplex k hΓ hIJ hJB).homologyZeroSheaf_def) ≪≫
        (Sheaf.sheafEquivKSheafInverseSheafRestrictIso _).app
          (𝒜.isPure_partialVirtualComplex k hΓ hIJ hJB).homologyZeroKSheaf ≪≫
        (sheafEquivKSheaf (ModuleCat.{w} k) _).inverse.mapIso
          (ObjectProperty.isoMk _
            (eqToIso (congrArg (KPresheaf.pullback _).obj
                (𝒜.isPure_partialVirtualComplex k hΓ hIJ hJB).homologyZeroKSheaf_obj) ≪≫
              𝒜.partialVirtualComplexHomologyZeroOverlapIso k hΓ hIJ hJB
                (a := (d + Module.finrank ℝ ((α : I) → E α)).toNat) (Int.toNat_of_nonneg ha) ≪≫
              eqToIso (sheafEquivKSheaf_functor_obj_obj _ _ _).symm)) ≪≫
        ((sheafEquivKSheaf (ModuleCat.{w} k) _).unitIso.app _).symm :=
  dite_eq_left ha

/-- **`H⁰` of the partial complex as the relative virtual orientation sheaf.** Let `𝒜` be an
implicit atlas with boundary of virtual dimension `d` on a Hausdorff, locally compact space `X`,
`k` a commutative ring where each isotropy group `Γ_α` has invertible order, `I ⊆ J ⊆ B` and
`W = V_I ⊓ V_J`. The cohomology in degree `0` of the partial virtual complex `R_IJ`,
`K ↦ H⁰(R_IJ(K))`, is isomorphic, as a K-presheaf on `X`, to the K-presheaf of
`j_! j^* 𝔬_(X rel ∂X)`, the extension by zero from `W` of the restriction to `W` of
`virtualOrientationRelBoundary 𝒜 k`. -/
def partialVirtualComplexHomologyZeroIso (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (hIJ : I ⊆ J)
    (hJB : J ⊆ B) :
    𝒜.partialVirtualComplex k d I hJB ⋙ HomologicalComplex.homologyFunctor _ _ 0 ≅
      ((Sheaf.extendByZeroRestrictFunctor (𝒜.virtualOrientationRelBoundary k)).obj
        (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J)).presheaf.toKPresheaf :=
  (𝒜.isPure_partialVirtualComplex k hΓ hIJ hJB).homologyZeroIsoOfSheafIso
    ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).isoExtendByZeroObj
      (𝒜.isZero_stalk_homologyZeroSheaf_partialVirtualComplex k hΓ hIJ hJB)
      (𝒜.partialVirtualComplexHomologyZeroSheafRestrictIso k hΓ hIJ hJB))

theorem partialVirtualComplexHomologyZeroIso_def (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))
    (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.partialVirtualComplexHomologyZeroIso k hΓ hIJ hJB =
      (𝒜.isPure_partialVirtualComplex k hΓ hIJ hJB).homologyZeroIsoOfSheafIso
        ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).isoExtendByZeroObj
          (𝒜.isZero_stalk_homologyZeroSheaf_partialVirtualComplex k hΓ hIJ hJB)
          (𝒜.partialVirtualComplexHomologyZeroSheafRestrictIso k hΓ hIJ hJB)) :=
  (rfl)

end TauCeti.ImplicitAtlasWithBoundary
