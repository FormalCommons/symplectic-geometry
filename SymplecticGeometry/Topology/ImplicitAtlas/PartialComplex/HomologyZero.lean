/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.HomologyZeroOverlap
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Purity
public import SymplecticGeometry.Topology.Sheaves.ExtensionByZero
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Pure.HomologyZero.Pullback

/-!
# `H⁰` of the partial complexes as the virtual orientation sheaves

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on a Hausdorff, locally
compact space `X`, `k` a commutative ring where each isotropy group `Γ_α` has invertible order,
`I ⊆ J ⊆ B` finite sets of indices and `W = V_I ⊓ V_J`, the intersection of the footprints of
`I` and `J`. This file identifies the cohomology in degree `0` of Tau Ceti's partial virtual
complex `R_IJ = TauCeti.ImplicitAtlas.Core.partialVirtualComplex`, a K-presheaf on `X`, with the
K-presheaf of `j_! j^* 𝔬_(X rel ∂X)`, the extension by zero from `W` of the restriction to `W` of
the virtual orientation sheaf relative to the boundary, `virtualOrientationRelBoundary 𝒜 k`; and
that of the absolute partial virtual complex
`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualComplex` with the K-presheaf of
`j_! j^* 𝔬_X`, for the virtual orientation sheaf `virtualOrientationSheaf 𝒜 k`.

Both complexes are pure (`isPure_partialVirtualComplex`, `isPure_absolutePartialVirtualComplex`),
so their cohomology in degree `0` is the K-sheaf of a sheaf `𝓗⁰` on `X`, and each isomorphism is
read from an isomorphism of sheaves `𝓗⁰ ≅ j_! j^* 𝔬`
(`TopCat.KPresheaf.IsPure.homologyZeroIsoOfSheafIso`). The stalks of `𝓗⁰` vanish off `W`
(`isZero_stalk_homologyZeroSheaf_partialVirtualComplex`,
`isZero_stalk_homologyZeroSheaf_absolutePartialVirtualComplex`), so `𝓗⁰` is the extension by
zero of its restriction to `W` (`TopologicalSpace.Opens.isoExtendByZeroObj`), and it remains to
compare the restrictions to `W`,
`TauCeti.ImplicitAtlasWithBoundary.partialVirtualComplexHomologyZeroSheafRestrictIso` and
`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualComplexHomologyZeroSheafRestrictIso`:

* if `a = d + dim E_I` is not negative
  (`TauCeti.ImplicitAtlasWithBoundary.partialVirtualComplexHomologyZeroSheafRestrictIsoOfNonneg`,
  `absolutePartialVirtualComplexHomologyZeroSheafRestrictIsoOfNonneg`), the restriction of `𝓗⁰`
  to `W` is the sheaf of the pullback to `W` of its K-sheaf, and that pullback is identified
  with the K-presheaf of the restriction of `𝔬_(X rel ∂X)`, resp. `𝔬_X`
  (`TopCat.KPresheaf.IsPure.sheafRestrictHomologyZeroSheafIso`), by
  `partialVirtualComplexHomologyZeroOverlapIso`, resp.
  `absolutePartialVirtualComplexHomologyZeroOverlapIso`;
* if `a < 0`, the footprint `V_I` is empty (`footprintOpens_eq_bot_of_neg`), since the regular
  locus `X_I^reg` is, hence so is `W`, and any two sheaves on `W` are isomorphic
  (`TopCat.Sheaf.isTerminalOfIsEmpty`).

Local orientability of the atlas is not used.

The two isomorphisms of sheaves `𝓗⁰ ≅ j_! j^* 𝔬` are named
`TauCeti.ImplicitAtlasWithBoundary.partialVirtualComplexHomologyZeroSheafIso` and
`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualComplexHomologyZeroSheafIso`, so that
their stalks can be computed: at a point `p` of `W`, when `d + dim E_I` is not negative, the map of
stalks is the component at the compact set `{p}` of `W` of the isomorphism of K-presheaves on `W`
that gives the restriction
(`stalkFunctor_map_partialVirtualComplexHomologyZeroSheafIso_hom`,
`stalkFunctor_map_absolutePartialVirtualComplexHomologyZeroSheafIso_hom`). This follows from the
stalk descriptions of `TopologicalSpace.Opens.isoExtendByZeroObj` and of
`TopCat.KPresheaf.IsPure.sheafRestrictHomologyZeroSheafIso`.

## Main definitions

* `TauCeti.ImplicitAtlasWithBoundary.partialVirtualComplexHomologyZeroIso`: the isomorphism of
  K-presheaves `𝓗⁰(R_IJ) ≅ j_! j^* 𝔬_(X rel ∂X)` on `X`.
* `TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualComplexHomologyZeroIso`: the
  isomorphism of K-presheaves from `𝓗⁰` of the absolute partial virtual complex to
  `j_! j^* 𝔬_X` on `X`.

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

/-- The restrictions to `W = V_I ⊓ V_J` of the sheaf `𝓗⁰` of the pure partial virtual complex
`R_IJ` and of `virtualOrientationRelBoundary 𝒜 k` are isomorphic when `d + dim E_I` is not
negative: this is `partialVirtualComplexHomologyZeroOverlapIso`, for `a` the natural number
`d + dim E_I`, read as an isomorphism of sheaves on `W`
(`TopCat.KPresheaf.IsPure.sheafRestrictHomologyZeroSheafIso`). -/
def partialVirtualComplexHomologyZeroSheafRestrictIsoOfNonneg
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (ha : 0 ≤ d + Module.finrank ℝ ((α : I) → E α)) :
    (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrict.obj
        (𝒜.isPure_partialVirtualComplex k hΓ hIJ hJB).homologyZeroSheaf ≅
      (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrict.obj
        (𝒜.virtualOrientationRelBoundary k) :=
  (𝒜.isPure_partialVirtualComplex k hΓ hIJ hJB).sheafRestrictHomologyZeroSheafIso _
    (𝒜.partialVirtualComplexHomologyZeroOverlapIso k hΓ hIJ hJB
      (a := (d + Module.finrank ℝ ((α : I) → E α)).toNat) (Int.toNat_of_nonneg ha))

theorem partialVirtualComplexHomologyZeroSheafRestrictIsoOfNonneg_def
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (ha : 0 ≤ d + Module.finrank ℝ ((α : I) → E α)) :
    𝒜.partialVirtualComplexHomologyZeroSheafRestrictIsoOfNonneg k hΓ hIJ hJB ha =
      (𝒜.isPure_partialVirtualComplex k hΓ hIJ hJB).sheafRestrictHomologyZeroSheafIso _
        (𝒜.partialVirtualComplexHomologyZeroOverlapIso k hΓ hIJ hJB
          (a := (d + Module.finrank ℝ ((α : I) → E α)).toNat) (Int.toNat_of_nonneg ha)) :=
  (rfl)

/-- **`H⁰` of the partial complex and the relative virtual orientation sheaf agree on
`V_I ∩ V_J`.** Let `𝒜` be an implicit atlas with boundary on a Hausdorff, locally compact space
`X`, `k` a commutative ring where each isotropy group `Γ_α` has invertible order, `I ⊆ J ⊆ B`
and `W = V_I ⊓ V_J`. The restriction to `W` of the sheaf `𝓗⁰` of the pure partial virtual
complex `R_IJ` is isomorphic to the restriction to `W` of `virtualOrientationRelBoundary 𝒜 k`.
If `d + dim E_I` is not negative, this is
`partialVirtualComplexHomologyZeroSheafRestrictIsoOfNonneg`; otherwise `W` is empty. -/
def partialVirtualComplexHomologyZeroSheafRestrictIso (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))
    (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrict.obj
        (𝒜.isPure_partialVirtualComplex k hΓ hIJ hJB).homologyZeroSheaf ≅
      (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrict.obj
        (𝒜.virtualOrientationRelBoundary k) :=
  if ha : 0 ≤ d + Module.finrank ℝ ((α : I) → E α) then
    𝒜.partialVirtualComplexHomologyZeroSheafRestrictIsoOfNonneg k hΓ hIJ hJB ha
  else
    haveI := 𝒜.isEmpty_footprintOpens_inf_of_neg (𝒜.footprintOpens J) (not_le.1 ha)
    (Sheaf.isTerminalOfIsEmpty _).uniqueUpToIso (Sheaf.isTerminalOfIsEmpty _)

/-- If `d + dim E_I` is not negative, `partialVirtualComplexHomologyZeroSheafRestrictIso` is
`partialVirtualComplexHomologyZeroSheafRestrictIsoOfNonneg`. -/
theorem partialVirtualComplexHomologyZeroSheafRestrictIso_of_nonneg
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (ha : 0 ≤ d + Module.finrank ℝ ((α : I) → E α)) :
    𝒜.partialVirtualComplexHomologyZeroSheafRestrictIso k hΓ hIJ hJB =
      𝒜.partialVirtualComplexHomologyZeroSheafRestrictIsoOfNonneg k hΓ hIJ hJB ha :=
  dite_eq_left ha

/-- The sheaf `𝓗⁰` of the pure partial virtual complex `R_IJ` is isomorphic to
`j_! j^* 𝔬_(X rel ∂X)`, the extension by zero from `W = V_I ⊓ V_J` of the restriction to `W` of
`virtualOrientationRelBoundary 𝒜 k`: the stalks of `𝓗⁰` vanish off `W`, and on `W` the
isomorphism is `partialVirtualComplexHomologyZeroSheafRestrictIso`. -/
def partialVirtualComplexHomologyZeroSheafIso (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))
    (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    (𝒜.isPure_partialVirtualComplex k hΓ hIJ hJB).homologyZeroSheaf ≅
      (Sheaf.extendByZeroRestrictFunctor (𝒜.virtualOrientationRelBoundary k)).obj
        (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J) :=
  (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).isoExtendByZeroObj
    (𝒜.isZero_stalk_homologyZeroSheaf_partialVirtualComplex k hΓ hIJ hJB)
    (𝒜.partialVirtualComplexHomologyZeroSheafRestrictIso k hΓ hIJ hJB)

theorem partialVirtualComplexHomologyZeroSheafIso_def (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))
    (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.partialVirtualComplexHomologyZeroSheafIso k hΓ hIJ hJB =
      (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).isoExtendByZeroObj
        (𝒜.isZero_stalk_homologyZeroSheaf_partialVirtualComplex k hΓ hIJ hJB)
        (𝒜.partialVirtualComplexHomologyZeroSheafRestrictIso k hΓ hIJ hJB) :=
  (rfl)

/-- **`H⁰` of the partial complex on stalks.** Let `p` be a point of `W = V_I ⊓ V_J`, and
suppose `d + dim E_I` is not negative. Read through `homologyZeroSheafStalkIso` on the source and
`extendByZeroRestrictStalkIso` on the target, the map of stalks at `p` of
`partialVirtualComplexHomologyZeroSheafIso` is the component on the compact set `{p}` of `W` of
`partialVirtualComplexHomologyZeroOverlapIso` (described by
`partialVirtualComplexHomologyZeroOverlapIso_hom_app`), followed by the identification of the
value on `{p}` of the K-presheaf of the restriction to `W` of `virtualOrientationRelBoundary 𝒜 k`
with its stalk at `p`, and of that stalk with the stalk of `virtualOrientationRelBoundary 𝒜 k`. -/
@[reassoc]
theorem stalkFunctor_map_partialVirtualComplexHomologyZeroSheafIso_hom
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (ha : 0 ≤ d + Module.finrank ℝ ((α : I) → E α))
    (p : (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X))) :
    (Presheaf.stalkFunctor _ (p : X)).map
          (𝒜.partialVirtualComplexHomologyZeroSheafIso k hΓ hIJ hJB).hom.hom ≫
        ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
          Opens (TopCat.of X)).extendByZeroRestrictStalkIso
            (𝒜.virtualOrientationRelBoundary k) p.property).hom =
      ((𝒜.isPure_partialVirtualComplex k hΓ hIJ hJB).homologyZeroSheafStalkIso (p : X)).hom ≫
        eqToHom (show ((𝒜.partialVirtualComplex k d I hJB).obj (op {(p : X)})).homology 0 =
            ((KPresheaf.pullback (ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
              Opens (TopCat.of X)).subtypeVal)).obj
              (𝒜.partialVirtualComplex k d I hJB ⋙
                HomologicalComplex.homologyFunctor _ _ 0)).obj (op {p}) from
          congrArg
            (fun K : Compacts X ↦ ((𝒜.partialVirtualComplex k d I hJB).obj (op K)).homology 0)
            (Compacts.map_singleton continuous_subtypeVal p).symm) ≫
        (𝒜.partialVirtualComplexHomologyZeroOverlapIso k hΓ hIJ hJB
          (a := (d + Module.finrank ℝ ((α : I) → E α)).toNat) (Int.toNat_of_nonneg ha)).hom.app
          (op {p}) ≫
        (Presheaf.stalkIsoToKPresheafObj (X := TopCat.of _)
          ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrict.obj
            (𝒜.virtualOrientationRelBoundary k)).obj p).inv ≫
        ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrictStalkIso
          (𝒜.virtualOrientationRelBoundary k) p).hom := by
  rw [partialVirtualComplexHomologyZeroSheafIso_def,
    Opens.stalkFunctor_map_isoExtendByZeroObj_hom_comp_extendByZeroRestrictStalkIso_hom,
    partialVirtualComplexHomologyZeroSheafRestrictIso_of_nonneg _ _ _ _ _ ha,
    partialVirtualComplexHomologyZeroSheafRestrictIsoOfNonneg_def,
    KPresheaf.IsPure.sheafRestrictStalkMap_sheafRestrictHomologyZeroSheafIso_hom]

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
    (𝒜.partialVirtualComplexHomologyZeroSheafIso k hΓ hIJ hJB)

theorem partialVirtualComplexHomologyZeroIso_def (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))
    (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.partialVirtualComplexHomologyZeroIso k hΓ hIJ hJB =
      (𝒜.isPure_partialVirtualComplex k hΓ hIJ hJB).homologyZeroIsoOfSheafIso
        (𝒜.partialVirtualComplexHomologyZeroSheafIso k hΓ hIJ hJB) :=
  (rfl)

/-- The restrictions to `W = V_I ⊓ V_J` of the sheaf `𝓗⁰` of the pure absolute partial virtual
complex and of `virtualOrientationSheaf 𝒜 k` are isomorphic when `d + dim E_I` is not negative:
this is `absolutePartialVirtualComplexHomologyZeroOverlapIso`, for `a` the natural number
`d + dim E_I`, read as an isomorphism of sheaves on `W`
(`TopCat.KPresheaf.IsPure.sheafRestrictHomologyZeroSheafIso`). -/
def absolutePartialVirtualComplexHomologyZeroSheafRestrictIsoOfNonneg
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (ha : 0 ≤ d + Module.finrank ℝ ((α : I) → E α)) :
    (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrict.obj
        (𝒜.isPure_absolutePartialVirtualComplex k hΓ hIJ hJB).homologyZeroSheaf ≅
      (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrict.obj
        (𝒜.virtualOrientationSheaf k) :=
  (𝒜.isPure_absolutePartialVirtualComplex k hΓ hIJ hJB).sheafRestrictHomologyZeroSheafIso _
    (𝒜.absolutePartialVirtualComplexHomologyZeroOverlapIso k hΓ hIJ hJB
      (a := (d + Module.finrank ℝ ((α : I) → E α)).toNat) (Int.toNat_of_nonneg ha))

theorem absolutePartialVirtualComplexHomologyZeroSheafRestrictIsoOfNonneg_def
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (ha : 0 ≤ d + Module.finrank ℝ ((α : I) → E α)) :
    𝒜.absolutePartialVirtualComplexHomologyZeroSheafRestrictIsoOfNonneg k hΓ hIJ hJB ha =
      (𝒜.isPure_absolutePartialVirtualComplex k hΓ hIJ hJB).sheafRestrictHomologyZeroSheafIso _
        (𝒜.absolutePartialVirtualComplexHomologyZeroOverlapIso k hΓ hIJ hJB
          (a := (d + Module.finrank ℝ ((α : I) → E α)).toNat) (Int.toNat_of_nonneg ha)) :=
  (rfl)

/-- **`H⁰` of the absolute partial complex and the virtual orientation sheaf agree on
`V_I ∩ V_J`.** Let `𝒜` be an implicit atlas with boundary on a Hausdorff, locally compact space
`X`, `k` a commutative ring where each isotropy group `Γ_α` has invertible order, `I ⊆ J ⊆ B`
and `W = V_I ⊓ V_J`. The restriction to `W` of the sheaf `𝓗⁰` of the pure absolute partial
virtual complex is isomorphic to the restriction to `W` of `virtualOrientationSheaf 𝒜 k`.
If `d + dim E_I` is not negative, this is
`absolutePartialVirtualComplexHomologyZeroSheafRestrictIsoOfNonneg`; otherwise `W` is empty. -/
def absolutePartialVirtualComplexHomologyZeroSheafRestrictIso
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrict.obj
        (𝒜.isPure_absolutePartialVirtualComplex k hΓ hIJ hJB).homologyZeroSheaf ≅
      (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrict.obj
        (𝒜.virtualOrientationSheaf k) :=
  if ha : 0 ≤ d + Module.finrank ℝ ((α : I) → E α) then
    𝒜.absolutePartialVirtualComplexHomologyZeroSheafRestrictIsoOfNonneg k hΓ hIJ hJB ha
  else
    haveI := 𝒜.isEmpty_footprintOpens_inf_of_neg (𝒜.footprintOpens J) (not_le.1 ha)
    (Sheaf.isTerminalOfIsEmpty _).uniqueUpToIso (Sheaf.isTerminalOfIsEmpty _)

/-- If `d + dim E_I` is not negative, `absolutePartialVirtualComplexHomologyZeroSheafRestrictIso`
is `absolutePartialVirtualComplexHomologyZeroSheafRestrictIsoOfNonneg`. -/
theorem absolutePartialVirtualComplexHomologyZeroSheafRestrictIso_of_nonneg
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (ha : 0 ≤ d + Module.finrank ℝ ((α : I) → E α)) :
    𝒜.absolutePartialVirtualComplexHomologyZeroSheafRestrictIso k hΓ hIJ hJB =
      𝒜.absolutePartialVirtualComplexHomologyZeroSheafRestrictIsoOfNonneg k hΓ hIJ hJB ha :=
  dite_eq_left ha

/-- The sheaf `𝓗⁰` of the pure absolute partial virtual complex is isomorphic to
`j_! j^* 𝔬_X`, the extension by zero from `W = V_I ⊓ V_J` of the restriction to `W` of
`virtualOrientationSheaf 𝒜 k`: the stalks of `𝓗⁰` vanish off `W`, and on `W` the
isomorphism is `absolutePartialVirtualComplexHomologyZeroSheafRestrictIso`. -/
def absolutePartialVirtualComplexHomologyZeroSheafIso (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))
    (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    (𝒜.isPure_absolutePartialVirtualComplex k hΓ hIJ hJB).homologyZeroSheaf ≅
      (Sheaf.extendByZeroRestrictFunctor (𝒜.virtualOrientationSheaf k)).obj
        (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J) :=
  (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).isoExtendByZeroObj
    (𝒜.isZero_stalk_homologyZeroSheaf_absolutePartialVirtualComplex k hΓ hIJ hJB)
    (𝒜.absolutePartialVirtualComplexHomologyZeroSheafRestrictIso k hΓ hIJ hJB)

theorem absolutePartialVirtualComplexHomologyZeroSheafIso_def
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))
    (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.absolutePartialVirtualComplexHomologyZeroSheafIso k hΓ hIJ hJB =
      (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).isoExtendByZeroObj
        (𝒜.isZero_stalk_homologyZeroSheaf_absolutePartialVirtualComplex k hΓ hIJ hJB)
        (𝒜.absolutePartialVirtualComplexHomologyZeroSheafRestrictIso k hΓ hIJ hJB) :=
  (rfl)

/-- **`H⁰` of the absolute partial complex on stalks.** Let `p` be a point of `W = V_I ⊓ V_J`,
and suppose `d + dim E_I` is not negative. Read through `homologyZeroSheafStalkIso` on the source
and `extendByZeroRestrictStalkIso` on the target, the map of stalks at `p` of
`absolutePartialVirtualComplexHomologyZeroSheafIso` is the component on the compact set `{p}` of
`W` of `absolutePartialVirtualComplexHomologyZeroOverlapIso` (described by
`absolutePartialVirtualComplexHomologyZeroOverlapIso_hom_app`), followed by the identification
of the value on `{p}` of the K-presheaf of the restriction to `W` of `virtualOrientationSheaf 𝒜 k`
with its stalk at `p`, and of that stalk with the stalk of `virtualOrientationSheaf 𝒜 k`. -/
@[reassoc]
theorem stalkFunctor_map_absolutePartialVirtualComplexHomologyZeroSheafIso_hom
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (ha : 0 ≤ d + Module.finrank ℝ ((α : I) → E α))
    (p : (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X))) :
    (Presheaf.stalkFunctor _ (p : X)).map
          (𝒜.absolutePartialVirtualComplexHomologyZeroSheafIso k hΓ hIJ hJB).hom.hom ≫
        ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
          Opens (TopCat.of X)).extendByZeroRestrictStalkIso
            (𝒜.virtualOrientationSheaf k) p.property).hom =
      ((𝒜.isPure_absolutePartialVirtualComplex k hΓ hIJ hJB).homologyZeroSheafStalkIso
          (p : X)).hom ≫
        eqToHom (show ((𝒜.absolutePartialVirtualComplex k I hJB).obj (op {(p : X)})).homology 0 =
            ((KPresheaf.pullback (ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
              Opens (TopCat.of X)).subtypeVal)).obj
              (𝒜.absolutePartialVirtualComplex k I hJB ⋙
                HomologicalComplex.homologyFunctor _ _ 0)).obj (op {p}) from
          congrArg
            (fun K : Compacts X ↦
              ((𝒜.absolutePartialVirtualComplex k I hJB).obj (op K)).homology 0)
            (Compacts.map_singleton continuous_subtypeVal p).symm) ≫
        (𝒜.absolutePartialVirtualComplexHomologyZeroOverlapIso k hΓ hIJ hJB
          (a := (d + Module.finrank ℝ ((α : I) → E α)).toNat) (Int.toNat_of_nonneg ha)).hom.app
          (op {p}) ≫
        (Presheaf.stalkIsoToKPresheafObj (X := TopCat.of _)
          ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrict.obj
            (𝒜.virtualOrientationSheaf k)).obj p).inv ≫
        ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrictStalkIso
          (𝒜.virtualOrientationSheaf k) p).hom := by
  rw [absolutePartialVirtualComplexHomologyZeroSheafIso_def,
    Opens.stalkFunctor_map_isoExtendByZeroObj_hom_comp_extendByZeroRestrictStalkIso_hom,
    absolutePartialVirtualComplexHomologyZeroSheafRestrictIso_of_nonneg _ _ _ _ _ ha,
    absolutePartialVirtualComplexHomologyZeroSheafRestrictIsoOfNonneg_def,
    KPresheaf.IsPure.sheafRestrictStalkMap_sheafRestrictHomologyZeroSheafIso_hom]

/-- **`H⁰` of the absolute partial complex as the virtual orientation sheaf.** Let `𝒜` be an
implicit atlas with boundary of virtual dimension `d` on a Hausdorff, locally compact space `X`,
`k` a commutative ring where each isotropy group `Γ_α` has invertible order, `I ⊆ J ⊆ B` and
`W = V_I ⊓ V_J`. The cohomology in degree `0` of the absolute partial virtual complex, the
mapping cone of the inclusion `N'_IJ ⟶ R_IJ` of the boundary chains, is isomorphic, as a
K-presheaf on `X`, to the K-presheaf of `j_! j^* 𝔬_X`, the extension by zero from `W` of the
restriction to `W` of `virtualOrientationSheaf 𝒜 k`. -/
def absolutePartialVirtualComplexHomologyZeroIso (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))
    (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.absolutePartialVirtualComplex k I hJB ⋙ HomologicalComplex.homologyFunctor _ _ 0 ≅
      ((Sheaf.extendByZeroRestrictFunctor (𝒜.virtualOrientationSheaf k)).obj
        (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J)).presheaf.toKPresheaf :=
  (𝒜.isPure_absolutePartialVirtualComplex k hΓ hIJ hJB).homologyZeroIsoOfSheafIso
    (𝒜.absolutePartialVirtualComplexHomologyZeroSheafIso k hΓ hIJ hJB)

theorem absolutePartialVirtualComplexHomologyZeroIso_def (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))
    (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.absolutePartialVirtualComplexHomologyZeroIso k hΓ hIJ hJB =
      (𝒜.isPure_absolutePartialVirtualComplex k hΓ hIJ hJB).homologyZeroIsoOfSheafIso
        (𝒜.absolutePartialVirtualComplexHomologyZeroSheafIso k hΓ hIJ hJB) :=
  (rfl)

end TauCeti.ImplicitAtlasWithBoundary
