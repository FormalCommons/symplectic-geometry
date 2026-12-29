/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceOrientation
public import SymplecticGeometry.LinearAlgebra.TensorProduct.Invertible
public import SymplecticGeometry.Topology.Sheaves.Compose
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PicardGroup

/-!
# Orientation data of a cell-like stratified implicit atlas

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a preorder `S`
with dimension function `dim` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`), and
let `k` be a commutative ring. Write `X_I^reg = 𝒜.regLocus I` for the regular locus of the
thickening at `I`, with its orientation sheaf `o_(X_I^reg)` for the charts `regLocusChartedSpace`,
`Y_I^s = σ.regStratumIic I s` for its closed stratum of `s`, a manifold with boundary
(`isManifoldBoundaryPair_regStratumIic`) with orientation sheaf `o_(Y_I^s)`, and
`m_I = ∑ α ∈ I, dim E_α`.

This file defines the orientation data that Pardon's Definition 6.1.6 adds to a cell-like
stratified atlas, `CellLikeStratification.Orientation σ k`:

* a line `o_s` for each stratum, an invertible `ℤ`-module (`invertible_line`), that is a free
  `ℤ`-module of rank one (`Orientation.free_line`, `Orientation.finrank_line`), without parity;
* for `s < t` with `dim t = dim s + 1`, a coboundary isomorphism `o_s ≅ o_t`;
* condition 3: for each `I` and `s`, an isomorphism of sheaves of `k`-modules on `Y_I^s`
  `normalIso I s : Hom(k ⊗ o_s, j^* o_(X_I^reg)) ≅ o_(Y_I^s)`, for the inclusion
  `j : Y_I^s → X_I^reg`. Since `k ⊗ o_s` is free of rank one, this is the same as Pardon's
  `o_(Y_I^s) ⊗ o_s ≅ j^* o_(X_I^reg)`;
* `normalIso_footprintMap`: on the part `C_IJ ∩ Y_J^s` of the slice (`regStratumSlice`), the
  pullback of `normalIso J s` and the pullback along the footprint map of `normalIso I s`
  correspond under the slice comparisons `regLocusSliceNormalOrientationIso` (restricted to
  `C_IJ ∩ Y_J^s`) and `regStratumSliceNormalOrientationIso`, once the twists by `k ⊗ o_s` and
  by `k ⊗ o(E_(J∖I))` are swapped;
* `normalIso_coboundary`: for `s < t` with `dim t = dim s + 1`, `normalIso I s` is `(-1)^(m_I)`
  times the composite of the precomposition with the coboundary, the pullback of
  `normalIso I t` to `Y_I^s`, and the boundary map `regStratumBoundaryMap`.

## Conventions

The lines carry no parity, and all identifications are those of ungraded modules: the swap of the
two twists has no sign. The sign `(-1)^(m_I)` in `normalIso_coboundary` is the one that the
library's boundary maps of the regular loci carry on the chart at `I`
(`chartOrientationSheafBoundaryMap`). The slice comparisons commute with the boundary maps of the
regular loci only up to `(-1)^(dim E_(J∖I))`
(`regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryMap`); the closed
strata are manifolds with boundary read in the same local models, with the normal coordinate
`s_(J∖I)` written first, so the same local computation gives that sign for their slice
comparisons. Without the sign in `normalIso_coboundary`, the two compatibilities, applied
around the square of `s < t` and `I ⊆ J`, would ask that sign to be `1` where the slices
meet the interiors of the strata, so they could not both hold there when `dim E_(J∖I)` is odd.
`ERRATA.md` says how a datum of Pardon's definition, with its parities and Koszul signs, gives
one of the library.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6, the orientation data and condition 3).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology TopCat SymplecticGeometry
  TensorProduct

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)
  (k : Type u) [CommRing k]

/-- **Orientation data of a cell-like stratified implicit atlas**, over a commutative ring `k`.
For each stratum `s` a line `line s`, an invertible, so free rank-one, `ℤ`-module; for `s < t`
with `dim t = dim s + 1` a coboundary isomorphism `line s ≅ line t`; and for each `I` and `s` an
isomorphism of sheaves of `k`-modules `normalIso I s` on the closed stratum `Y_I^s` of the
regular locus `X_I^reg`, from `Hom(k ⊗ line s, j^* o_(X_I^reg))`, for the inclusion
`j : Y_I^s → X_I^reg`, to the orientation sheaf of the manifold with boundary `Y_I^s`. These
isomorphisms are compatible with the footprint maps (`normalIso_footprintMap`) and, up to the
sign `(-1)^(∑ α ∈ I, dim E_α)`, with the coboundaries and the boundary maps of the closed strata
(`normalIso_coboundary`). The lines have no parity; see the module docstring for the signs.

Milestone: *Implicit atlas with cell-like stratification* (`M6EWJ`, `6DN98@1`), the orientation
lines, the coboundaries and condition 3. -/
@[ext]
structure Orientation where
  /-- The orientation line `o_s` of the normal directions of the stratum `s`. -/
  line : S → ModuleCat.{u} ℤ
  /-- Each line is an invertible `ℤ`-module, that is free of rank one. -/
  [invertible_line : ∀ s, Module.Invertible ℤ (line s)]
  /-- The coboundary isomorphism `o_s ≅ o_t` for `s < t` with `dim t = dim s + 1`. -/
  coboundary : ∀ {s t : S}, s < t → dim t = dim s + 1 → (line s ≅ line t)
  /-- Condition 3: the isomorphism `Hom(k ⊗ o_s, j^* o_(X_I^reg)) ≅ o_(Y_I^s)` of sheaves of
  `k`-modules on the closed stratum `Y_I^s`, for the inclusion `j : Y_I^s → X_I^reg`. -/
  normalIso : ∀ (I : Finset A) (s : S),
    letI := 𝒜.regLocusChartedSpace I
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] line s)))).obj
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)))).obj
          (orientationSheaf k (𝒜.regLocus I)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))) ≅
      (σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k
  /-- The compatibility of `normalIso` with the footprint maps: on `C_IJ ∩ Y_J^s`, the pullback
  of `normalIso J s` followed by the slice comparison of the closed strata agrees with the swap
  of the twists, the slice comparison of the regular loci restricted to `C_IJ ∩ Y_J^s`, and the
  pullback along the footprint map of `normalIso I s`. -/
  normalIso_footprintMap : ∀ {I J : Finset A} (h : I ⊆ J) (s : S),
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace I
    (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] line s)))
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumSlice h s)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumSlice h s)))).map
            (normalIso J s).hom) ≫
      (σ.regStratumSliceNormalOrientationIso k h s).hom =
    (Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k (k ⊗[ℤ] line s)) (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))).inv.app _ ≫
      (sheafCompose_map _ (pre (β_ (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))
        (ModuleCat.of k (k ⊗[ℤ] line s))).hom)).app _ ≫
      (Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))
        (ModuleCat.of k (k ⊗[ℤ] line s))).hom.app _ ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] line s)))).map
        ((sheafCompose _ (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
            (((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) rfl).app _).hom ≫
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                (f := ofHom (σ.regStratumSliceToRegLocusSlice h s))
                (g := ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))
                (by ext; simp)).app _).inv) ≫
          (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
              (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
              (ofHom (σ.regStratumSliceToRegLocusSlice h s))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumSliceToRegLocusSlice h s))).map
            (𝒜.regLocusSliceNormalOrientationIso k h).hom ≫
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
              (f := ofHom (σ.regStratumSliceToRegLocusSlice h s))
              (g := ofHom (𝒜.regLocusSliceFootprint h)) rfl).app _).hom ≫
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
              (f := ofHom (σ.regStratumSliceFootprint h s))
              (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)))
              (by ext; simp)).app _).inv) ≫
      (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] line s)))
          (ofHom (σ.regStratumSliceFootprint h s))).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumSliceFootprint h s))).map
        (normalIso I s).hom
  /-- The compatibility of `normalIso` with the coboundaries: for `s < t` with
  `dim t = dim s + 1`, `normalIso I s` is `(-1)^(∑ α ∈ I, dim E_α)` times the precomposition
  with the coboundary `o_s ≅ o_t`, followed by the pullback to `Y_I^s` of `normalIso I t` and
  the boundary map `regStratumBoundaryMap` of the closed strata. -/
  normalIso_coboundary : ∀ (I : Finset A) {s t : S} (hst : s < t) (hdim : dim t = dim s + 1),
    letI := 𝒜.regLocusChartedSpace I
    (normalIso I s).hom =
      (-1 : ℤ) ^ (∑ α ∈ I, Module.finrank ℝ (E α)) •
        ((sheafCompose_map _ (pre (ModuleCat.ofHom
            ((coboundary hst hdim).inv.hom.baseChange k)))).app _ ≫
          (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] line t)))).map
            ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
              (f := ofHom (ContinuousMap.inclusion
                (regStratumIic_subset_regStratumIic (σ := σ) (I := I) hst.le)))
              (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t)))
              (by ext; simp)).app _).inv ≫
          (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] line t)))
              (ofHom (ContinuousMap.inclusion
                (regStratumIic_subset_regStratumIic (σ := σ) (I := I) hst.le)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ) (I := I) hst.le)))).map
            (normalIso I t).hom ≫
          σ.regStratumBoundaryMap I k hst hdim)

namespace Orientation

attribute [instance] invertible_line

variable {σ k} (o : Orientation σ k)

/-- The lines of orientation data are free `ℤ`-modules. -/
instance free_line (s : S) : Module.Free ℤ (o.line s) :=
  Module.free_of_finite_type_torsion_free'

/-- The lines of orientation data have rank one. -/
theorem finrank_line (s : S) : Module.finrank ℤ (o.line s) = 1 :=
  Module.Invertible.finrank_eq_one ℤ (o.line s)

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
