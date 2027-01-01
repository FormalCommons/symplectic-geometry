/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.ConeSliceTwist
import SymplecticGeometry.CategoryTheory.Limits.Final
public import SymplecticGeometry.CategoryTheory.SingleObj

/-!
# `H⁰` of the absolute partial slice complex

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on a Hausdorff space `X`,
`k` a commutative ring where each isotropy group `Γ_α` has invertible order, and `I ⊆ J ⊆ B`
finite sets of indices. Write `Y_IJ = regLocusSlice hIJ`, `∂Y_IJ ⊆ Y_IJ` for its boundary (the
range of `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceBoundaryAtlasInclusion`), `L_K ⊆ Y_IJ`
for the points over a compact set `K ⊆ X`
(`TauCeti.ImplicitAtlasWithBoundary.deformationSliceZeroSupportHom`), `o_I = k ⊗ o(E_I)`,
`a = d + dim E_I` and `n = d + dim E_B`. This file identifies the cohomology in degree `0` of the
absolute partial slice complex
`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualSliceComplex` with the K-presheaf
`K ↦ (H⁰(cone(∂Y_IJ ⊆ Y_IJ) along L_K; k) ⊗ o_I^∨)^(Γ_J)`, the `Γ_J`-invariants of `H⁰` of the
relative cone of the slice along `L_K` in degree `a`, twisted by the dual orientation line of
`E_I`. It is the absolute counterpart of
`TauCeti.ImplicitAtlasWithBoundary.partialVirtualSliceComplexHomologyZeroIso`
(`PartialComplex/SliceHomologyZero.lean`), and is built in the same way.

* `TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualSliceComplexHomologyZeroIso` is the
  composite of the cohomology of the absolute partial slice complex as the invariants of the
  cohomology of the cones of the chain actions
  (`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualSliceComplexHomologyIso`, in
  `PartialComplex/AbsoluteSliceHomology.lean`), the limit of the slice isomorphism on `H⁰` of
  relative cones as representations of `Γ_B`
  (`TauCeti.ImplicitAtlasWithBoundary.deformationSliceRelativeConeHomologyActionIso`, in
  `PartialComplex/ConeSliceTwist.lean`, built from the cross product with the orientation line of
  `E_(B ∖ I)` along the closed sets `L_K` and the Koszul-signed splitting of `o_B`), and the
  comparison of the `Γ_B`-invariants of the pulled-back action with the `Γ_J`-invariants, as the
  restriction `Γ_B → Γ_J` is surjective (`Finset.initial_toFunctor_restrict₂MonoidHom`, Mathlib's
  `CategoryTheory.Functor.Initial.limIso`).
* `TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualSliceComplexHomologyZeroIso_hom_app`
  gives its components, and
  `TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualSliceComplexHomologyZeroIso_hom_app_π`
  describes it on sections: followed by the projection from the `Γ_J`-invariants, it is the map
  induced on `H⁰` by the map of mapping cones whose components are the inclusions of the
  invariant chains, followed by the component of the slice isomorphism.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Section 4.3
  (Lemma 4.3.2, the local description of the partial virtual complexes) and Lemma A.6.4 (the
  relative cone).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Module TopologicalSpace

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core SymplecticGeometry

variable {A : Type w} [DecidableEq A] {Γ : A → Type w} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (k : Type w) [CommRing k]

/-- **`H⁰` of the absolute partial slice complex.** Let `𝒜` be an implicit atlas with boundary
of virtual dimension `d` on a Hausdorff space `X`, `k` a commutative ring where each isotropy
group `Γ_α` has invertible order, and `I ⊆ J ⊆ B`. For natural numbers `a = d + dim E_I` and
`n = d + dim E_B`, the cohomology in degree `0` of the absolute partial slice complex
`absolutePartialVirtualSliceComplex` is isomorphic, as a K-presheaf on `X`, to
`K ↦ (H⁰(cone(∂Y_IJ ⊆ Y_IJ) along L_K; k) ⊗ o_I^∨)^(Γ_J)`, the limit of the action of `Γ_J` of
`regLocusSliceTwistedRelativeConeHomology`. Here `Y_IJ` is the slice `regLocusSlice hIJ`,
`∂Y_IJ` its boundary, `L_K` the points of `Y_IJ` over `K`, the relative cone is taken in
degree `a`, and `o_I = k ⊗ o(E_I)`. -/
def absolutePartialVirtualSliceComplexHomologyZeroIso [T2Space X]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) :
    𝒜.absolutePartialVirtualSliceComplex k hIJ hJB ⋙ HomologicalComplex.homologyFunctor _ _ 0 ≅
      𝒜.regLocusSliceTwistedRelativeConeHomology k hIJ hJB a ⋙ lim :=
  haveI := Finset.initial_toFunctor_restrict₂MonoidHom Γ hJB
  𝒜.absolutePartialVirtualSliceComplexHomologyIso k hΓ hIJ hJB 0 ≪≫
    Functor.isoWhiskerRight (𝒜.deformationSliceRelativeConeHomologyActionIso k hIJ hJB ha hn)
      lim ≪≫
    Functor.isoWhiskerLeft _ (Functor.Initial.limIso (Finset.restrict₂MonoidHom Γ hJB).toFunctor)

/-- The component of `absolutePartialVirtualSliceComplexHomologyZeroIso` at a compact set `K`:
the cohomology of the absolute partial slice complex as the invariants of the cohomology of the
cones (`absolutePartialVirtualSliceComplexHomologyIso`), then the map of invariants induced by
the slice isomorphism `deformationSliceRelativeConeHomologyActionIso`, then the comparison of
`Γ_B`-invariants with `Γ_J`-invariants (`CategoryTheory.Functor.Initial.limIso`). -/
theorem absolutePartialVirtualSliceComplexHomologyZeroIso_hom_app [T2Space X]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    haveI := Finset.initial_toFunctor_restrict₂MonoidHom Γ hJB
    (𝒜.absolutePartialVirtualSliceComplexHomologyZeroIso k hΓ hIJ hJB ha hn).hom.app K =
      (𝒜.absolutePartialVirtualSliceComplexHomologyIso k hΓ hIJ hJB 0).hom.app K ≫
        limMap ((𝒜.deformationSliceRelativeConeHomologyActionIso k hIJ hJB ha hn).hom.app K) ≫
        (Functor.Initial.limIso (Finset.restrict₂MonoidHom Γ hJB).toFunctor).hom.app
          ((𝒜.regLocusSliceTwistedRelativeConeHomology k hIJ hJB a).obj K) :=
  (rfl)

/-- **`absolutePartialVirtualSliceComplexHomologyZeroIso` on sections.** At a compact set `K`,
the isomorphism followed by the projection of the `Γ_J`-invariants to
`H⁰(cone(∂Y_IJ ⊆ Y_IJ) along L_K; k) ⊗ o_I^∨` is the map induced on `H⁰` by the map of mapping
cones whose components are the inclusions of the invariant chains, extended to `ℤ`, of the pairs
on the boundary slice and on the slice into their relative chains, followed by the component at
`K` of the slice isomorphism `deformationSliceRelativeConeHomologyActionIso`. -/
theorem absolutePartialVirtualSliceComplexHomologyZeroIso_hom_app_π [T2Space X]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.absolutePartialVirtualSliceComplexHomologyZeroIso k hΓ hIJ hJB ha hn).hom.app K ≫
        limit.π ((𝒜.regLocusSliceTwistedRelativeConeHomology k hIJ hJB a).obj K)
          (SingleObj.star _) =
      HomologicalComplex.homologyMap
          (CochainComplex.mappingCone.map
            ((𝒜.boundaryPartialSliceComplexInclusion k hIJ hJB).app K)
            (((𝒜.absolutePartialSliceChainActionInclusion k hIJ hJB).app K).app
              (SingleObj.star _))
            (((ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor
              (ModuleCat.{w} k)).map (limit.π _ (SingleObj.star _)))
            (((ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor
              (ModuleCat.{w} k)).map (limit.π _ (SingleObj.star _)))
            (𝒜.boundaryPartialSliceComplexInclusion_app_comp_extendFunctor_map_π k hIJ hJB K))
          0 ≫
        ((𝒜.deformationSliceRelativeConeHomologyActionIso k hIJ hJB ha hn).hom.app K).app
          (SingleObj.star _) := by
  have := Finset.initial_toFunctor_restrict₂MonoidHom Γ hJB
  rw [absolutePartialVirtualSliceComplexHomologyZeroIso_hom_app]
  -- The source of `limMap` is the invariant cohomology of the cones only after unfolding
  -- `absolutePartialSliceInvariantHomology_obj`, so `Category.assoc` is applied by unification,
  -- not by `rw` or `simp`.
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Functor.Initial.limIso_hom_app_π _ _ (SingleObj.star _))))).trans ?_)
  refine (congrArg (_ ≫ ·) (limMap_π _ _)).trans ?_
  exact 𝒜.absolutePartialVirtualSliceComplexHomologyIso_hom_app_π_assoc k hΓ hIJ hJB 0 K _

/-- `absolutePartialVirtualSliceComplexHomologyZeroIso_hom_app_π` followed by a further map.

It is stated by hand: `@[reassoc]` cannot put the composite in this form, since `simp` does not
rewrite with `Category.assoc` in a composite that typechecks only after unfolding
`absolutePartialSliceInvariantHomology_obj`. -/
theorem absolutePartialVirtualSliceComplexHomologyZeroIso_hom_app_π_assoc [T2Space X]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) (K : (Compacts (TopCat.of X))ᵒᵖ)
    {Z : ModuleCat.{w} k} (h : _ ⟶ Z) :
    (𝒜.absolutePartialVirtualSliceComplexHomologyZeroIso k hΓ hIJ hJB ha hn).hom.app K ≫
        limit.π ((𝒜.regLocusSliceTwistedRelativeConeHomology k hIJ hJB a).obj K)
          (SingleObj.star _) ≫ h =
      HomologicalComplex.homologyMap
          (CochainComplex.mappingCone.map
            ((𝒜.boundaryPartialSliceComplexInclusion k hIJ hJB).app K)
            (((𝒜.absolutePartialSliceChainActionInclusion k hIJ hJB).app K).app
              (SingleObj.star _))
            (((ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor
              (ModuleCat.{w} k)).map (limit.π _ (SingleObj.star _)))
            (((ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor
              (ModuleCat.{w} k)).map (limit.π _ (SingleObj.star _)))
            (𝒜.boundaryPartialSliceComplexInclusion_app_comp_extendFunctor_map_π k hIJ hJB K))
          0 ≫
        ((𝒜.deformationSliceRelativeConeHomologyActionIso k hIJ hJB ha hn).hom.app K).app
          (SingleObj.star _) ≫ h :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h)
    (𝒜.absolutePartialVirtualSliceComplexHomologyZeroIso_hom_app_π k hΓ hIJ hJB ha hn K)).trans
      (Category.assoc _ _ _))

end TauCeti.ImplicitAtlasWithBoundary

end
