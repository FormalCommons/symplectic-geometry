/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceOrientation
public import SymplecticGeometry.LinearAlgebra.TensorProduct.Invertible
public import SymplecticGeometry.Topology.Sheaves.Compose
public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Hom
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant

/-!
# Orientation data of a cell-like stratified implicit atlas

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a preorder `S`
with dimension function `dim` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`), and
let `k` be a commutative ring. Write `X_I^reg = 𝒜.regLocus I` for the regular locus of the
thickening at `I`, with its orientation sheaf `o_(X_I^reg)` for the charts `regLocusChartedSpace`,
`Y_I^s = σ.regStratumIic I s` for its closed stratum of `s`, a manifold with boundary
(`isManifoldBoundaryPair_regStratumIic`) with orientation sheaf `o_(Y_I^s)`, and
`m_I = dim ((α : I) → E_α) = ∑ α ∈ I, dim E_α`.

This file defines the orientation data that Pardon's Definition 6.1.6 adds to a cell-like
stratified atlas, `CellLikeStratification.Orientation σ k`:

* a line `o_s` for each stratum, an invertible `ℤ`-module (`invertible_line`), without parity;
  so it is free (Mathlib's instance `CommRing.Pic.instFreeOfSubsingleton`, as `ℤ` has trivial
  Picard group) of rank one (`Module.Invertible.finrank_eq_one`);
* for `s < t` with `dim t = dim s + 1`, a coboundary isomorphism `o_s ≅ o_t`;
* condition 3: for each `I` and `s`, an isomorphism of sheaves of `k`-modules on `Y_I^s`
  `normalIso I s : Hom(k ⊗ o_s, j^* o_(X_I^reg)) ≅ o_(Y_I^s)`, for the inclusion
  `j : Y_I^s → X_I^reg`. Since `k ⊗ o_s` is free of rank one, this is the same as Pardon's
  `o_(Y_I^s) ⊗ o_s ≅ j^* o_(X_I^reg)`;
* `normalIso_isHom`: `normalIso I s` is `Γ_I`-equivariant, for the action of `Γ_I` on `Y_I^s`
  (which it maps to itself, `mapsTo_regLocusAct_regStratumIic`): from the restriction to `Y_I^s`
  of the equivariant structure of `o_(X_I^reg)`, twisted by `k ⊗ o_s` with the trivial action,
  to the equivariant structure of `o_(Y_I^s)` by transport along the homeomorphisms of `Γ_I`;
* `normalIso_footprintMap`: on the part `C_IJ ∩ Y_J^s` of the slice (`Y_J^s ↓∩ C_IJ`), the
  pullback of `normalIso J s` and the pullback along the footprint map of `normalIso I s`
  correspond under the slice comparisons `regLocusSliceNormalOrientationIso` (restricted to
  `C_IJ ∩ Y_J^s`) and `regStratumSliceNormalOrientationIso`, once the twists by `k ⊗ o_s` and
  by `k ⊗ o(E_(J∖I))` are swapped (`Sheaf.sheafComposeIhomCompIhomIso`);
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

Pardon does not write the `Γ_I`-equivariance of the isomorphisms of condition 3, but his
Proposition 6.2.3 passes them to the quotients by `Γ_I`, as his Definition 4.1.3 asks of the
isomorphisms of the virtual orientation sheaf. Without `normalIso_isHom`, `normalIso` need not
induce a map of virtual orientation sheaves: take one index `α` with `Γ_α` of order two and
`E_α = 0`, `X` a point with one top stratum of dimension zero, `X_∅^reg` empty and
`X_{α}^reg = Γ_α` with the translation action. The slice of `∅ ⊆ {α}` is empty, and the other
conditions compare each point of `Γ_α` only with itself, so if `normalIso {α} s` is a datum, so
is its product with `1` on one point and `-1` on the other, which is not equivariant.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6, the orientation data and condition 3), with Definition 4.1.3 and
  Proposition 6.2.3 for the `Γ_I`-equivariance of condition 3.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology TopCat SymplecticGeometry
  TensorProduct Set.Notation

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

/-- The action of `Γ_I` on the regular locus `X_I^reg` maps each closed stratum `Y_I^s` to itself,
as the stratification of `X_I` is invariant under `Γ_I`. -/
theorem mapsTo_regLocusAct_regStratumIic (I : Finset A) (s : S) (g : (α : I) → Γ α) :
    MapsTo (𝒜.regLocusAct I g) (σ.regStratumIic I s) (σ.regStratumIic I s) := fun x hx ↦ by
  rw [mem_regStratumIic_iff, ImplicitAtlas.Core.coe_regLocusAct_apply, σ.stratum_act]
  exact mem_regStratumIic_iff.1 hx

/-- **Orientation data of a cell-like stratified implicit atlas**, over a commutative ring `k`.
For each stratum `s` a line `line s`, an invertible, so free rank-one, `ℤ`-module; for `s < t`
with `dim t = dim s + 1` a coboundary isomorphism `line s ≅ line t`; and for each `I` and `s` an
isomorphism of sheaves of `k`-modules `normalIso I s` on the closed stratum `Y_I^s` of the
regular locus `X_I^reg`, from `Hom(k ⊗ line s, j^* o_(X_I^reg))`, for the inclusion
`j : Y_I^s → X_I^reg`, to the orientation sheaf of the manifold with boundary `Y_I^s`. These
isomorphisms are `Γ_I`-equivariant (`normalIso_isHom`), compatible with the footprint maps
(`normalIso_footprintMap`) and, up to the sign `(-1)^(∑ α ∈ I, dim E_α)`, with the coboundaries
and the boundary maps of the closed strata (`normalIso_coboundary`). The lines have no parity;
see the module docstring for the signs.

Milestone: *Implicit atlas with cell-like stratification* (`M6EWJ`, `6DN98@1`), the orientation
lines, the coboundaries and condition 3. -/
@[ext]
structure Orientation where
  /-- The line `o_s` of the stratum `s`, which orients the directions normal to it. -/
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
  /-- `normalIso I s` is `Γ_I`-equivariant: from the restriction to `Y_I^s` of the equivariant
  structure of `o_(X_I^reg)`, twisted by `k ⊗ o_s` with the trivial action, to the equivariant
  structure of the orientation sheaf of `Y_I^s` for the restricted action of `Γ_I`. -/
  normalIso_isHom : ∀ (I : Finset A) (s : S),
    letI := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
    EquivariantStructure.IsHom
      (((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict (σ.regStratumIic I s)
          (σ.mapsTo_regLocusAct_regStratumIic I s)).twist
        (Representation.trivial k ((α : I) → Γ α) (k ⊗[ℤ] line s)))
      (orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf _)
        (restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (σ.regStratumIic I s)
          (σ.mapsTo_regLocusAct_regStratumIic I s)))
      ((normalIso I s).hom ≫
        eqToHom ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf_def k))
  /-- The compatibility of `normalIso` with the footprint maps: on `C_IJ ∩ Y_J^s`, the pullback
  of `normalIso J s` followed by the slice comparison of the closed strata agrees with the swap
  of the twists (`Sheaf.sheafComposeIhomCompIhomIso`), the slice comparison of the regular loci
  restricted to `C_IJ ∩ Y_J^s`, and the pullback along the footprint map of `normalIso I s`. -/
  normalIso_footprintMap : ∀ {I J : Finset A} (h : I ⊆ J) (s : S),
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace I
    (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] line s)))
            (ofHom (ContinuousMap.subtypeVal
              (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
            (normalIso J s).hom) ≫
      (σ.regStratumSliceNormalOrientationIso k h s).hom =
    (Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] line s)) (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))).hom.app _ ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] line s)))).map
        ((sheafCompose _ (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
            (((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) rfl).app _).hom ≫
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                (f := ofHom ((ContinuousMap.subtypeVal (σ.regStratumIic J s)).restrictPreimage
                  (𝒜.regLocusSlice h)))
                (g := ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))
                -- Both sides are `x ↦ x.1.1`. The domain of `restrictPreimage` is written with
                -- `⇑(ContinuousMap.subtypeVal _)` and not `Subtype.val`, so `simp` cannot match
                -- `TopCat.hom_comp` on the right side.
                (by rfl)).app _).inv) ≫
          (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
              (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
              (ofHom ((ContinuousMap.subtypeVal (σ.regStratumIic J s)).restrictPreimage
                (𝒜.regLocusSlice h)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom
              ((ContinuousMap.subtypeVal (σ.regStratumIic J s)).restrictPreimage
                (𝒜.regLocusSlice h)))).map
            (𝒜.regLocusSliceNormalOrientationIso k h).hom ≫
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
              (f := ofHom ((ContinuousMap.subtypeVal (σ.regStratumIic J s)).restrictPreimage
                (𝒜.regLocusSlice h)))
              (g := ofHom (𝒜.regLocusSliceFootprint h)) rfl).app _).hom ≫
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
              (f := ofHom (𝒜.regLocusSliceInterFootprint h
                  (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))
              (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)))
              (by
                ext x
                exact congrArg Subtype.val (𝒜.coe_regLocusSliceInterFootprint_apply h _ x))).app
                _).inv) ≫
      (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] line s)))
          (ofHom (𝒜.regLocusSliceInterFootprint h
              (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
        (normalIso I s).hom
  /-- The compatibility of `normalIso` with the coboundaries: for `s < t` with
  `dim t = dim s + 1`, `normalIso I s` is `(-1)^(∑ α ∈ I, dim E_α)` times the precomposition
  with the coboundary `o_s ≅ o_t`, followed by the pullback to `Y_I^s` of `normalIso I t` and
  the boundary map `regStratumBoundaryMap` of the closed strata. -/
  normalIso_coboundary : ∀ (I : Finset A) {s t : S} (hst : s < t) (hdim : dim t = dim s + 1),
    letI := 𝒜.regLocusChartedSpace I
    (normalIso I s).hom =
      (-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α) •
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

attribute [instance] Orientation.invertible_line

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
