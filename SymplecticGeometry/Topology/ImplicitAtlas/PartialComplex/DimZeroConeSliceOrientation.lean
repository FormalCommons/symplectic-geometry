/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Disjoint
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.ConeSliceTwist
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.DimZeroSliceOrientation

/-!
# The invariants of the twisted `H⁰` of the relative cone of the slice, in dimension `0`

Let `𝒜` be an implicit atlas with boundary, `k` a commutative ring and `I ⊆ J ⊆ B` with
`regLocusDim I = 0`. Write `Y_IJ = regLocusSlice hIJ`, `∂Y_IJ ⊆ Y_IJ` for its boundary (the range
of `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceBoundaryAtlasInclusion`), `L_K ⊆ Y_IJ` for the
points over a compact set `K` (`TauCeti.ImplicitAtlasWithBoundary.deformationSliceZeroSupportHom`),
`o_I = k ⊗ o(E_I)` and `W = V_I ⊓ V_J`. This file identifies, naturally in the compact `K ⊆ W`,
the `Γ_J`-invariants of `H⁰(cone(∂Y_IJ ⊆ Y_IJ) along L_K; k) ⊗ o_I^∨`
(`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceTwistedRelativeConeHomology` in degree `0`) with
the sections over `K` of the restriction to `W` of the virtual orientation sheaf
`virtualOrientationSheaf 𝒜 k`. It is the case `a = 0` of the absolute counterpart of
`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceTwistedLocalHomologyVirtualRelBoundaryIso`.

The isomorphism is a composite of three steps:

* in dimension `0` the slice of the boundary atlas is empty
  (`TauCeti.ImplicitAtlasWithBoundary.isEmpty_regLocusSlice_boundaryAtlas_of_eq_zero`), so
  `∂Y_IJ` is empty and meets no `L_K`
  (`disjoint_range_regLocusSliceBoundaryAtlasInclusion_of_eq_zero`).
  Then `H⁰` of the relative cone along `L_K` is `H₀(Y_IJ, Y_IJ ∖ L_K; k)`, naturally in `K`
  (`SymplecticGeometry.relativeConeKPresheafOfHomologyNatIsoOfDisjoint`) and compatibly with the
  action of `Γ_J` (`relativeConeKPresheafOfHomologyNatIsoOfDisjoint_hom_naturality`):
  this is `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceRelativeConeLocalHomologyIso`, and
  twisted by `o_I^∨`,
  `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceTwistedRelativeConeLocalHomologyIso`;
* the limit of the twisted local homology, read at the compacts of `W`, as the restriction to `W`
  of the virtual orientation sheaf relative to the boundary,
  `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceTwistedLocalHomologyZeroLimIso`
  (`PartialComplex/DimZeroSliceOrientation.lean`);
* the restriction to `W` of `virtualOrientationRelBoundaryι`, an isomorphism since `W` misses
  the boundary of `X` in dimension `0`
  (`TauCeti.ImplicitAtlasWithBoundary.footprintOpens_inf_footprintOpens_le_baseInteriorOpens`,
  `TauCeti.ImplicitAtlasWithBoundary.isIso_sheafRestrict_map_virtualOrientationRelBoundaryι_of_le`).

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceTwistedRelativeConeHomologyZeroLimIso`: the
  isomorphism of K-presheaves on `W` from `K ↦ lim (regLocusSliceTwistedRelativeConeHomology k hIJ
  hJB 0)(K)`, `K` read in `X`, to the K-presheaf of the restriction to `W` of
  `virtualOrientationSheaf 𝒜 k`.
* `regLocusSliceTwistedRelativeConeHomologyZeroLimIso_hom_app_apply`:
  on sections, it is the map induced on limits by the components of
  `regLocusSliceTwistedRelativeConeLocalHomologyIso`
  (`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceTwistedRelativeConeLocalHomologyIso_hom_app_app`,
  the isomorphisms `SymplecticGeometry.relativeConeKPresheafOfHomologyIsoOfDisjoint` tensored with
  `o_I^∨`), followed by `regLocusSliceTwistedLocalHomologyZeroLimIso`, which
  `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceTwistedLocalHomologyZeroLimIso_hom_app_apply`
  describes, and by `virtualOrientationRelBoundaryι`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Section 4.3 (the
  local computation of the partial virtual complexes) and Lemma A.6.4 (the relative cone), as
  context.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set TopCat TopologicalSpace SymplecticGeometry
open scoped MonoidalCategory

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

/-- In dimension `0`, the boundary `∂Y_IJ` of the slice, the range of
`regLocusSliceBoundaryAtlasInclusion`, meets no `L_K`: it is empty, as the slice of the boundary
atlas is (`isEmpty_regLocusSlice_boundaryAtlas_of_eq_zero`). -/
theorem disjoint_range_regLocusSliceBoundaryAtlasInclusion_of_eq_zero {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) (h0 : 𝒜.regLocusDim I = 0) (L : Compacts (TopCat.of X)) :
    Disjoint (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
      (𝒜.deformationSliceZeroSupportHom hIJ hJB L) := by
  have := 𝒜.isEmpty_regLocusSlice_boundaryAtlas_of_eq_zero hIJ
    (by rw [h0, halfSpaceFunctionalOrZero_zero])
  rw [range_eq_empty]
  exact empty_disjoint _

/-- **`H⁰` of the relative cone of the slice as its local homology, in dimension `0`**: for
`regLocusDim I = 0`, the isomorphism of functors `(Compacts X)ᵒᵖ ⥤ (SingleObj Γ_J ⥤ ModuleCat k)`
from `K ↦ H⁰(cone(∂Y_IJ ⊆ Y_IJ) along L_K; k)` (`regLocusSliceRelativeConeHomology` in degree `0`)
to `K ↦ H₀(Y_IJ, Y_IJ ∖ L_K; k)` (`regLocusSliceLocalHomology` in degree `0`), both with the
action of `Γ_J` induced by its action on `Y_IJ`. As `∂Y_IJ` is empty, its components are the
isomorphisms `SymplecticGeometry.relativeConeKPresheafOfHomologyIsoOfDisjoint`
(`regLocusSliceRelativeConeLocalHomologyIso_hom_app_app`). -/
def regLocusSliceRelativeConeLocalHomologyIso {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (h0 : 𝒜.regLocusDim I = 0) :
    𝒜.regLocusSliceRelativeConeHomology k hIJ hJB 0 ≅ 𝒜.regLocusSliceLocalHomology k hIJ hJB 0 :=
  NatIso.ofComponents
    (fun K ↦ NatIso.ofComponents
      (fun _ ↦ (relativeConeKPresheafOfHomologyNatIsoOfDisjoint (ModuleCat.of k k) 0
        (𝒜.disjoint_range_regLocusSliceBoundaryAtlasInclusion_of_eq_zero hIJ hJB h0) 0
        (by simp)).app K)
      (fun {x y} g ↦ by
        obtain rfl : x = SingleObj.star _ := rfl
        obtain rfl : y = SingleObj.star _ := rfl
        exact relativeConeKPresheafOfHomologyNatIsoOfDisjoint_hom_naturality
          (ModuleCat.of k k) 0 _
          (𝒜.mapsTo_regLocusAct_range_regLocusSliceBoundaryAtlasInclusion hIJ g)
          (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB g)
          (𝒜.disjoint_range_regLocusSliceBoundaryAtlasInclusion_of_eq_zero hIJ hJB h0)
          (𝒜.disjoint_range_regLocusSliceBoundaryAtlasInclusion_of_eq_zero hIJ hJB h0) 0
          (by simp) K))
    (fun f ↦ by
      ext : 2
      exact (relativeConeKPresheafOfHomologyNatIsoOfDisjoint (ModuleCat.of k k) 0
        (𝒜.disjoint_range_regLocusSliceBoundaryAtlasInclusion_of_eq_zero hIJ hJB h0) 0
        (by simp)).hom.naturality f)

/-- The components of `regLocusSliceRelativeConeLocalHomologyIso` at a compact set `L` are the
isomorphisms `relativeConeKPresheafOfHomologyIsoOfDisjoint` from `H⁰` of the relative cone along
`L_L` to `H₀(Y_IJ, Y_IJ ∖ L_L; k)`. -/
theorem regLocusSliceRelativeConeLocalHomologyIso_hom_app_app {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (h0 : 𝒜.regLocusDim I = 0) (L : Compacts (TopCat.of X))
    (Y : SingleObj ((α : J) → Γ α)) :
    ((𝒜.regLocusSliceRelativeConeLocalHomologyIso k hIJ hJB h0).hom.app (op L)).app Y =
      (relativeConeKPresheafOfHomologyIsoOfDisjoint (ModuleCat.of k k) 0
        (𝒜.disjoint_range_regLocusSliceBoundaryAtlasInclusion_of_eq_zero hIJ hJB h0 L) 0
        (by simp)).hom :=
  relativeConeKPresheafOfHomologyNatIsoOfDisjoint_hom_app _ _ _ _ _ L

/-- **The twisted `H⁰` of the relative cone of the slice as its twisted local homology, in
dimension `0`**: `regLocusSliceRelativeConeLocalHomologyIso` tensored with `o_I^∨`, an isomorphism
from `regLocusSliceTwistedRelativeConeHomology` to `regLocusSliceTwistedLocalHomology`, both in
degree `0`, of functors `(Compacts X)ᵒᵖ ⥤ (SingleObj Γ_J ⥤ ModuleCat k)`. -/
def regLocusSliceTwistedRelativeConeLocalHomologyIso {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (h0 : 𝒜.regLocusDim I = 0) :
    𝒜.regLocusSliceTwistedRelativeConeHomology k hIJ hJB 0 ≅
      𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB 0 :=
  Functor.isoWhiskerRight (𝒜.regLocusSliceRelativeConeLocalHomologyIso k hIJ hJB h0)
    (MonoidalCategory.tensorRight (SingleObj.mapHom _ _
      (Finset.restrict₂MonoidHom Γ hIJ) ⋙ partialVirtualCoefficients ρ k I))

theorem regLocusSliceTwistedRelativeConeLocalHomologyIso_def {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (h0 : 𝒜.regLocusDim I = 0) :
    𝒜.regLocusSliceTwistedRelativeConeLocalHomologyIso k hIJ hJB h0 =
      Functor.isoWhiskerRight (𝒜.regLocusSliceRelativeConeLocalHomologyIso k hIJ hJB h0)
        (MonoidalCategory.tensorRight (SingleObj.mapHom _ _
          (Finset.restrict₂MonoidHom Γ hIJ) ⋙ partialVirtualCoefficients ρ k I)) :=
  (rfl)

/-- The components of `regLocusSliceTwistedRelativeConeLocalHomologyIso` at a compact set `L` are
the isomorphisms `relativeConeKPresheafOfHomologyIsoOfDisjoint` tensored with the identity of
`o_I^∨`. -/
theorem regLocusSliceTwistedRelativeConeLocalHomologyIso_hom_app_app {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) (h0 : 𝒜.regLocusDim I = 0) (L : Compacts (TopCat.of X))
    (Y : SingleObj ((α : J) → Γ α)) :
    ((𝒜.regLocusSliceTwistedRelativeConeLocalHomologyIso k hIJ hJB h0).hom.app (op L)).app Y =
      (relativeConeKPresheafOfHomologyIsoOfDisjoint (ModuleCat.of k k) 0
        (𝒜.disjoint_range_regLocusSliceBoundaryAtlasInclusion_of_eq_zero hIJ hJB h0 L) 0
        (by simp)).hom ▷ (partialVirtualCoefficients ρ k I).obj (SingleObj.star _) := by
  rw [regLocusSliceTwistedRelativeConeLocalHomologyIso_def, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, ← regLocusSliceRelativeConeLocalHomologyIso_hom_app_app]
  -- `tensorRight` is an abbreviation through `curriedTensor`, and the component of the whiskering
  -- of a morphism of functors is the whiskering of its component by definition
  rfl

/-- **The `Γ_J`-invariants of the twisted `H⁰` of the relative cone of the slice as the sections
of the virtual orientation sheaf, in dimension `0`.** For `I ⊆ J ⊆ B` with `regLocusDim I = 0`,
the isomorphism of K-presheaves on `W = V_I ⊓ V_J`, natural in the compact `K ⊆ W`, from the limit
of the action of `Γ_J` on `H⁰(cone(∂Y_IJ ⊆ Y_IJ) along L_K; k) ⊗ o_I^∨`
(`regLocusSliceTwistedRelativeConeHomology` in degree `0`, with `K` read as a compact set of `X`)
to the sections over `K` of the restriction to `W` of `virtualOrientationSheaf 𝒜 k`. It is the
limit of `regLocusSliceTwistedRelativeConeLocalHomologyIso`, followed by
`regLocusSliceTwistedLocalHomologyZeroLimIso` and by the restriction to `W` of
`virtualOrientationRelBoundaryι`, an isomorphism as `W` misses the boundary of `X`. On sections it
is described by `regLocusSliceTwistedRelativeConeHomologyZeroLimIso_hom_app_apply`. -/
def regLocusSliceTwistedRelativeConeHomologyZeroLimIso {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (h0 : 𝒜.regLocusDim I = 0) :
    (KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).subtypeVal)).obj
        (𝒜.regLocusSliceTwistedRelativeConeHomology k hIJ hJB 0 ⋙ lim) ≅
      Presheaf.toKPresheaf ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).sheafRestrict.obj (𝒜.virtualOrientationSheaf k)).obj :=
  (KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).subtypeVal)).mapIso
      (Functor.isoWhiskerRight (𝒜.regLocusSliceTwistedRelativeConeLocalHomologyIso k hIJ hJB h0)
        lim) ≪≫
    𝒜.regLocusSliceTwistedLocalHomologyZeroLimIso k hIJ hJB h0 ≪≫
    Presheaf.toKPresheafFunctor.mapIso ((sheafToPresheaf _ _).mapIso
      (@asIso _ _ _ _ ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
          Opens (TopCat.of X)).sheafRestrict.map (𝒜.virtualOrientationRelBoundaryι k))
        (𝒜.isIso_sheafRestrict_map_virtualOrientationRelBoundaryι_of_le k
          (𝒜.footprintOpens_inf_footprintOpens_le_baseInteriorOpens hIJ h0))))

theorem regLocusSliceTwistedRelativeConeHomologyZeroLimIso_def {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (h0 : 𝒜.regLocusDim I = 0) :
    𝒜.regLocusSliceTwistedRelativeConeHomologyZeroLimIso k hIJ hJB h0 =
      (KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
            Opens (TopCat.of X)).subtypeVal)).mapIso
          (Functor.isoWhiskerRight
            (𝒜.regLocusSliceTwistedRelativeConeLocalHomologyIso k hIJ hJB h0) lim) ≪≫
        𝒜.regLocusSliceTwistedLocalHomologyZeroLimIso k hIJ hJB h0 ≪≫
        Presheaf.toKPresheafFunctor.mapIso ((sheafToPresheaf _ _).mapIso
          (@asIso _ _ _ _ ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
              Opens (TopCat.of X)).sheafRestrict.map (𝒜.virtualOrientationRelBoundaryι k))
            (𝒜.isIso_sheafRestrict_map_virtualOrientationRelBoundaryι_of_le k
              (𝒜.footprintOpens_inf_footprintOpens_le_baseInteriorOpens hIJ h0)))) :=
  (rfl)

/-- **`regLocusSliceTwistedRelativeConeHomologyZeroLimIso` on sections.** At a compact `K ⊆ W`, an
invariant `x` of `H⁰(cone(∂Y_IJ ⊆ Y_IJ) along L_K; k) ⊗ o_I^∨` goes to the image under the
restriction to `W` of `virtualOrientationRelBoundaryι` of the image under
`regLocusSliceTwistedLocalHomologyZeroLimIso` of the invariant of
`H₀(Y_IJ, Y_IJ ∖ L_K; k) ⊗ o_I^∨` that the components of
`regLocusSliceTwistedRelativeConeLocalHomologyIso` give on limits: its projection is the image
of that of `x` under `relativeConeKPresheafOfHomologyIsoOfDisjoint` tensored with `o_I^∨`
(`regLocusSliceTwistedRelativeConeLocalHomologyIso_hom_app_app`). -/
theorem regLocusSliceTwistedRelativeConeHomologyZeroLimIso_hom_app_apply {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) (h0 : 𝒜.regLocusDim I = 0)
    (K : (Compacts (TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
      Opens (TopCat.of X)))))ᵒᵖ)
    (x : ((KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).subtypeVal)).obj
        (𝒜.regLocusSliceTwistedRelativeConeHomology k hIJ hJB 0 ⋙ lim)).obj K) :
    (𝒜.regLocusSliceTwistedRelativeConeHomologyZeroLimIso k hIJ hJB h0).hom.app K x =
      (Presheaf.toKPresheafFunctor.map ((sheafToPresheaf _ _).map
        ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrict.map
          (𝒜.virtualOrientationRelBoundaryι k)))).app K
        ((𝒜.regLocusSliceTwistedLocalHomologyZeroLimIso k hIJ hJB h0).hom.app K
          (lim.map ((𝒜.regLocusSliceTwistedRelativeConeLocalHomologyIso k hIJ hJB h0).hom.app
            (op (K.unop.map Subtype.val continuous_subtypeVal))) x)) := by
  rw [regLocusSliceTwistedRelativeConeHomologyZeroLimIso_def, Iso.trans_hom, Iso.trans_hom,
    NatTrans.comp_app, NatTrans.comp_app, Functor.mapIso_hom, Functor.mapIso_hom,
    Functor.mapIso_hom, asIso_hom, KPresheaf.pullback_map_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app]
  -- `ConcreteCategory.comp_apply` does not rewrite here: the compact set is carried to `X` by
  -- `TopCat.ofHom` of the inclusion of `W` on the left and by `Subtype.val` on the right, equal
  -- only by definition
  rfl

end TauCeti.ImplicitAtlasWithBoundary

end
