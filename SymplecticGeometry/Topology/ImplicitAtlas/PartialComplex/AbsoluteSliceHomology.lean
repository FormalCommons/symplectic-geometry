/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Local
public import SymplecticGeometry.Algebra.Homology.HomotopyCategory.MappingCone
import SymplecticGeometry.Algebra.Homology.Embedding.Extend
import SymplecticGeometry.SetTheory.Cardinal.Finite
import TauCeti.CategoryTheory.Limits.Preserves.Shapes.SingleObj

/-!
# Cohomology of the absolute partial slice complex as invariants

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on `X`, `I ⊆ J ⊆ B` finite
sets of indices, and `n = d + dim E_B`. The absolute partial slice complex
`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualSliceComplex` is, on a compact set `K`,
the mapping cone of the map of invariant chains induced by the inclusion of the pairs on the
boundary slice `(N, N ∖ {0} × L_K)` in the pairs on the slice
`(E_(B ∖ I) × Y_IJ, E_(B ∖ I) × Y_IJ ∖ {0} × L_K)`. This file takes the invariants out of the
mapping cone and out of its cohomology: when the orders of the groups `Γ_α` are units of `k`, its
cohomology in degree `q` is the module of invariants of the action of `Γ_B` on the cohomology in
degree `q` of the mapping cone of the map of all relative chains, with coefficients in
`o_(E_B)^∨` and extended to `ℤ` in the cochain degrees `n - •`, naturally in `K`.

* `TauCeti.ImplicitAtlasWithBoundary.absolutePartialSliceConeAction`: the K-presheaf, with values
  in actions of `Γ_B` on cochain complexes, of these mapping cones of relative chains;
* `TauCeti.ImplicitAtlasWithBoundary.absolutePartialSliceInvariantHomology`: the K-presheaf of the
  invariants of the action on their cohomology in degree `q`;
* `TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualSliceComplexHomologyIso`: the
  isomorphism from the cohomology of the absolute partial slice complex to it, and
  `TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualSliceComplexHomologyIso_hom_app_π`,
  which describes it on sections: followed by the projection from the invariants, it is the map
  induced on cohomology by the map of mapping cones whose components are the inclusions of the
  invariant chains.

The isomorphism is a composite of three natural isomorphisms: extension by zero commutes with
the invariants, as it preserves limits; mapping cones commute with limits
(`CategoryTheory.NatTrans.mappingConeFunctorWhiskerRightLimIso`, from
`CochainComplex.mappingCone.isLimitCone`); and the cohomology functor, which is `k`-linear,
commutes with the invariants of a finite group whose order is a unit of `k` (Tau Ceti's
`CategoryTheory.Limits.SingleObj.preservesLimitsOfShape_of_isUnit`), as in
`TauCeti.ImplicitAtlas.invariantChainsFunctorHomologyIso` for the invariant chains of one pair.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Section 4.3
  (invariant chains, obtained by averaging over the finite isotropy groups).
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Cambridge University Press, 2002,
  Proposition 3G.1 (the averaging argument).
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Module

universe u

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (k : Type u) [CommRing k]

/-- **The map of chain actions of the boundary slice**: on a compact set `K`, the map of the
diagonal actions of `Γ_B` on the relative chains with coefficients in `o_(E_B)^∨`, extended to `ℤ`
in the cochain degrees `d + m_B - •`, induced by the inclusion of the pair on the boundary slice
`(N, N ∖ {0} × L_K)` in the pair on the slice. -/
def absolutePartialSliceChainActionInclusion {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB ⋙
        TopPair.diagonalChainActionFunctor (partialVirtualCoefficients ρ k B) ⋙
          (Functor.whiskeringRight _ _ _).obj
            ((ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor
              (ModuleCat.{u} k)) ⟶
      𝒜.deformationSlicePairPresheaf hIJ hJB ⋙
        TopPair.diagonalChainActionFunctor (partialVirtualCoefficients ρ k B) ⋙
          (Functor.whiskeringRight _ _ _).obj
            ((ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor
              (ModuleCat.{u} k)) :=
  Functor.whiskerRight (𝒜.deformationSliceBoundaryPairInclusion hIJ hJB) _

/-- The component at `K` of the map of chain actions of the boundary slice is the extension to
`ℤ` of the map of diagonal chain actions induced by the inclusion of the pairs. -/
theorem absolutePartialSliceChainActionInclusion_app {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.absolutePartialSliceChainActionInclusion k hIJ hJB).app K =
      Functor.whiskerRight (TopPair.diagonalChainActionMap (partialVirtualCoefficients ρ k B)
        ((𝒜.deformationSliceBoundaryPairInclusion hIJ hJB).app K))
        ((ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor
          (ModuleCat.{u} k)) :=
  (rfl)

/-- **The invariant cohomology of the cones of the boundary slice**, a K-presheaf on `X`: its
value on a compact set `K` is the limit of the action of `Γ_B` on the cohomology in degree `q` of
the mapping cone of the component at `K` of `absolutePartialSliceChainActionInclusion`, that is,
its invariants, and its restrictions are induced by the restrictions of the pairs. -/
-- The body is exposed so that the values are definitionally limits: the statement of
-- `absolutePartialVirtualSliceComplexHomologyIso_hom_app_π`, which projects from them, typechecks
-- only then.
@[expose]
def absolutePartialSliceInvariantHomology {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (q : ℤ) : TopCat.KPresheaf (ModuleCat.{u} k) (TopCat.of X) :=
  NatTrans.mappingConeFunctorFunctor (𝒜.absolutePartialSliceChainActionInclusion k hIJ hJB) ⋙
    (Functor.whiskeringRight _ _ _).obj
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) q) ⋙ lim

/-- The invariant cohomology of the cones of the boundary slice is the limit of the cohomology of
the mapping cone functors of `absolutePartialSliceChainActionInclusion`. -/
theorem absolutePartialSliceInvariantHomology_def {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (q : ℤ) :
    𝒜.absolutePartialSliceInvariantHomology k hIJ hJB q =
      NatTrans.mappingConeFunctorFunctor (𝒜.absolutePartialSliceChainActionInclusion k hIJ hJB) ⋙
        (Functor.whiskeringRight _ _ _).obj
          (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) q) ⋙ lim :=
  (rfl)

/-- The value of the invariant cohomology of the cones of the boundary slice on a compact set `K`
is the limit of the action of `Γ_B` on the cohomology in degree `q` of the mapping cones of the
component at `K` of `absolutePartialSliceChainActionInclusion`. -/
@[simp]
theorem absolutePartialSliceInvariantHomology_obj {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (q : ℤ) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.absolutePartialSliceInvariantHomology k hIJ hJB q).obj K =
      limit (NatTrans.mappingConeFunctor
          ((𝒜.absolutePartialSliceChainActionInclusion k hIJ hJB).app K) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) q) :=
  (rfl)

/-- **The cohomology of the absolute partial slice complex is the invariants of the cohomology of
the cones.** When the orders of the groups `Γ_α` are units of `k`, the cohomology in degree `q`
of the absolute partial slice complex is, naturally in the compact set `K`, the module of
invariants of the action of `Γ_B` on the cohomology in degree `q` of the mapping cone of the map
of relative chains, extended to `ℤ`, induced by the inclusion of the pair on the boundary slice
in the pair on the slice. -/
def absolutePartialVirtualSliceComplexHomologyIso (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))
    {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) (q : ℤ) :
    𝒜.absolutePartialVirtualSliceComplex k hIJ hJB ⋙
        HomologicalComplex.homologyFunctor _ _ q ≅
      𝒜.absolutePartialSliceInvariantHomology k hIJ hJB q :=
  letI := Fintype.ofFinite ((α : B) → Γ α)
  -- the order of `Γ_B = ∏_(α ∈ B) Γ_α` is a unit, as the orders of the `Γ_α` are
  have hB : IsUnit (Fintype.card ((α : B) → Γ α) : k) :=
    Fintype.isUnit_card_pi_iff.2 fun α ↦ hΓ α
  -- the cohomology functor is `k`-linear, so it commutes with the invariants
  haveI := SingleObj.preservesLimitsOfShape_of_isUnit hB
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) q)
  Functor.isoWhiskerRight
      (NatTrans.mappingConeFunctorMapIso
          (τ' := Functor.whiskerRight (𝒜.absolutePartialSliceChainActionInclusion k hIJ hJB) lim)
          -- extension by zero commutes with the invariants
          (Functor.isoWhiskerLeft (𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB ⋙
              TopPair.diagonalChainActionFunctor (partialVirtualCoefficients ρ k B))
            (preservesLimitNatIso _))
          (Functor.isoWhiskerLeft (𝒜.deformationSlicePairPresheaf hIJ hJB ⋙
              TopPair.diagonalChainActionFunctor (partialVirtualCoefficients ρ k B))
            (preservesLimitNatIso _))
          (by
            refine NatTrans.ext (funext fun K ↦ ?_)
            refine (congrArg (· ≫ _)
              (𝒜.boundaryPartialSliceComplexInclusion_app k hIJ hJB K)).trans ?_
            exact (preservesLimitNatIso ((ComplexShape.embeddingUpIntLE
              (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor (ModuleCat.{u} k))).hom.naturality
                _) ≪≫
        -- mapping cones commute with the invariants
        NatTrans.mappingConeFunctorWhiskerRightLimIso
          (𝒜.absolutePartialSliceChainActionInclusion k hIJ hJB)) _ ≪≫
    Functor.associator _ _ _ ≪≫
    -- and so does cohomology
    Functor.isoWhiskerLeft _ (preservesLimitNatIso _)

end TauCeti.ImplicitAtlasWithBoundary

end
