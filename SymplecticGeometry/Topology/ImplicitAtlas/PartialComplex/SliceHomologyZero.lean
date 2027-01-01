/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SliceTwist
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SupportPair.Homology
import SymplecticGeometry.CategoryTheory.Limits.Final
import SymplecticGeometry.LinearAlgebra.Dimension.Constructions
public import SymplecticGeometry.CategoryTheory.SingleObj

/-!
# `H⁰` of the partial slice complex

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on a Hausdorff space `X`,
`k` a commutative ring where each isotropy group `Γ_α` has invertible order, and `I ⊆ J ⊆ B`
finite sets of indices. Write `Y_IJ = regLocusSlice hIJ`, `L_K ⊆ Y_IJ` for the points over a
compact set `K ⊆ X` (`TauCeti.ImplicitAtlasWithBoundary.deformationSliceZeroSupportHom`),
`o_I = k ⊗ o(E_I)`, `a = d + dim E_I` and `n = d + dim E_B`. This file identifies the cohomology
in degree `0` of the partial slice complex
`TauCeti.ImplicitAtlasWithBoundary.partialVirtualSliceComplex` with the K-presheaf
`K ↦ (Hₐ(Y_IJ, Y_IJ ∖ L_K; k) ⊗ o_I^∨)^(Γ_J)`, the `Γ_J`-invariants of the local homology of the
slice along `L_K`, twisted by the dual orientation line of `E_I`.

* **The action of `Γ_J`.** The twisted local homology of the slice as representations of
  `Γ_J`, `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceTwistedLocalHomology`, is built in
  `SymplecticGeometry/Topology/ImplicitAtlas/PartialComplex/SliceTwist.lean`, where the slice
  isomorphism of representations of `Γ_B` lands in its pullback along `Γ_B → Γ_J`.
* **The isomorphism.**
  `TauCeti.ImplicitAtlasWithBoundary.partialVirtualSliceComplexHomologyZeroIso` is the composite
  of the cohomology of invariant chains as invariant homology
  (`TauCeti.ImplicitAtlas.invariantChainsFunctorHomologyIso`, with the orders of `Γ_α` units
  of `k`), the limit of the slice isomorphism of representations of `Γ_B`
  (`TauCeti.ImplicitAtlasWithBoundary.deformationSliceLocalHomologyActionIso`, built from the
  cross product with the orientation line of `E_(B ∖ I)` and the Koszul-signed splitting
  `o_B ≅ o_(B ∖ I) ⊗ o_I`), and the comparison of the `Γ_B`-invariants of the pulled-back action
  with the `Γ_J`-invariants, as the restriction `Γ_B → Γ_J` is surjective
  (`Finset.initial_toFunctor_restrict₂MonoidHom`, Mathlib's
  `CategoryTheory.Functor.Initial.limIso`).
  `TauCeti.ImplicitAtlasWithBoundary.partialVirtualSliceComplexHomologyZeroIso_hom_app` gives its
  components, and
  `extendHomologyIso_inv_comp_partialVirtualSliceComplexHomologyZeroIso_hom_app_comp_π`
  describes it on sections: followed by the projection to `Hₐ(Y_IJ, Y_IJ ∖ L_K; k) ⊗ o_I^∨`, it is
  the map induced on `H_n` by the inclusion of the invariant chains of the pair on the slice,
  followed by the component of the slice isomorphism.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Section 4.3
  (Lemma 4.3.2, the local description of the partial virtual complexes).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Limits Opposite Set Module TopologicalSpace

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

omit [DecidableEq A] in
/-- The degree `n = d + dim E_B` of the homology of the invariant chains on the slice is the one
that `ComplexShape.embeddingUpIntLE (d + ∑_(α ∈ B) dim E_α)` sends to degree `0`. -/
theorem embeddingUpIntLE_f_eq_zero {B : Finset A} {n : ℕ}
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) :
    (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f n = 0 := by
  rw [ComplexShape.embeddingUpIntLE_f, hn, natCast_finrank_pi_finset, sub_self]

/-- **`H⁰` of the partial slice complex.** Let `𝒜` be an implicit atlas with boundary of virtual
dimension `d` on a Hausdorff space `X`, `k` a commutative ring where each isotropy group `Γ_α`
has invertible order, and `I ⊆ J ⊆ B`. For natural numbers `a = d + dim E_I` and
`n = d + dim E_B`, the cohomology in degree `0` of the partial slice complex
`partialVirtualSliceComplex` is isomorphic, as a K-presheaf on `X`, to
`K ↦ (Hₐ(Y_IJ, Y_IJ ∖ L_K; k) ⊗ o_I^∨)^(Γ_J)`, the limit of the action of `Γ_J` of
`regLocusSliceTwistedLocalHomology`. Here `Y_IJ` is the slice `regLocusSlice hIJ`, `L_K` the
points of `Y_IJ` over `K` and `o_I = k ⊗ o(E_I)`. -/
def partialVirtualSliceComplexHomologyZeroIso [T2Space X]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) :
    𝒜.partialVirtualSliceComplex k hIJ hJB ⋙ HomologicalComplex.homologyFunctor _ _ 0 ≅
      𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a ⋙ lim :=
  haveI := Finset.initial_toFunctor_restrict₂MonoidHom Γ hJB
  Functor.isoWhiskerLeft (𝒜.deformationSlicePairPresheaf hIJ hJB)
      (invariantChainsFunctorHomologyIso ρ hΓ B _ (embeddingUpIntLE_f_eq_zero hn)) ≪≫
    Functor.isoWhiskerRight (𝒜.deformationSliceLocalHomologyActionIso k hIJ hJB ha hn) lim ≪≫
    Functor.isoWhiskerLeft _ (Functor.Initial.limIso (Finset.restrict₂MonoidHom Γ hJB).toFunctor)

/-- The component of `partialVirtualSliceComplexHomologyZeroIso` at a compact set `K`: the
cohomology of the invariant chains as invariant homology (`invariantChainsFunctorHomologyIso`),
then the map of invariants induced by the slice isomorphism
`deformationSliceLocalHomologyActionIso`, then the comparison of `Γ_B`-invariants with
`Γ_J`-invariants (`CategoryTheory.Functor.Initial.limIso`). -/
theorem partialVirtualSliceComplexHomologyZeroIso_hom_app [T2Space X]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    haveI := Finset.initial_toFunctor_restrict₂MonoidHom Γ hJB
    (𝒜.partialVirtualSliceComplexHomologyZeroIso k hΓ hIJ hJB ha hn).hom.app K =
      (invariantChainsFunctorHomologyIso ρ hΓ B _ (embeddingUpIntLE_f_eq_zero hn)).hom.app
          ((𝒜.deformationSlicePairPresheaf hIJ hJB).obj K) ≫
        limMap ((𝒜.deformationSliceLocalHomologyActionIso k hIJ hJB ha hn).hom.app K) ≫
        (Functor.Initial.limIso (Finset.restrict₂MonoidHom Γ hJB).toFunctor).hom.app
          ((𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a).obj K) :=
  (rfl)

/-- **`partialVirtualSliceComplexHomologyZeroIso` on sections.** At a compact set `K`, once
`H⁰` of the partial slice complex is identified with `H_n` of the invariant chains of the pair on
the slice (`HomologicalComplex.extendHomologyIso`), the isomorphism followed by the projection of
the `Γ_J`-invariants to `Hₐ(Y_IJ, Y_IJ ∖ L_K; k) ⊗ o_I^∨` is the map induced on `H_n` by the
inclusion of the invariant chains, followed by the component at `K` of the slice isomorphism
`deformationSliceLocalHomologyActionIso`. -/
theorem extendHomologyIso_inv_comp_partialVirtualSliceComplexHomologyZeroIso_hom_app_comp_π
    [T2Space X] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          ((𝒜.deformationSlicePairPresheaf hIJ hJB).obj K))).extendHomologyIso
            (ComplexShape.embeddingUpIntLE _) (embeddingUpIntLE_f_eq_zero hn)).inv ≫
        (𝒜.partialVirtualSliceComplexHomologyZeroIso k hΓ hIJ hJB ha hn).hom.app K ≫
          limit.π ((𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a).obj K) (SingleObj.star _) =
      HomologicalComplex.homologyMap (limit.π _ (SingleObj.star _)) n ≫
        ((𝒜.deformationSliceLocalHomologyActionIso k hIJ hJB ha hn).hom.app K).app
          (SingleObj.star _) := by
  have := Finset.initial_toFunctor_restrict₂MonoidHom Γ hJB
  rw [partialVirtualSliceComplexHomologyZeroIso_hom_app]
  refine (congrArg (_ ≫ ·) ?_).trans
    (extendHomologyIso_inv_comp_invariantChainsFunctorHomologyIso_hom_app_comp_π_assoc ρ hΓ B _
      (embeddingUpIntLE_f_eq_zero hn) _ _)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (Functor.Initial.limIso_hom_app_π _ _ (SingleObj.star _))).trans ?_
  exact limMap_π _ _

/-- `extendHomologyIso_inv_comp_partialVirtualSliceComplexHomologyZeroIso_hom_app_comp_π` followed
by a further map.

It is stated by hand: `@[reassoc]` cannot put the composite in this form, since `simp` does not
rewrite with `Category.assoc` in a composite that typechecks only after unfolding the objects of
`partialVirtualSliceComplexHomologyZeroIso`. -/
theorem extendHomologyIso_inv_comp_partialVirtualSliceComplexHomologyZeroIso_hom_app_comp_π_assoc
    [T2Space X] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) (K : (Compacts (TopCat.of X))ᵒᵖ)
    {Z : ModuleCat.{w} k} (h : _ ⟶ Z) :
    ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          ((𝒜.deformationSlicePairPresheaf hIJ hJB).obj K))).extendHomologyIso
            (ComplexShape.embeddingUpIntLE _) (embeddingUpIntLE_f_eq_zero hn)).inv ≫
        (𝒜.partialVirtualSliceComplexHomologyZeroIso k hΓ hIJ hJB ha hn).hom.app K ≫
          limit.π ((𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a).obj K) (SingleObj.star _) ≫
            h =
      HomologicalComplex.homologyMap (limit.π _ (SingleObj.star _)) n ≫
        ((𝒜.deformationSliceLocalHomologyActionIso k hIJ hJB ha hn).hom.app K).app
          (SingleObj.star _) ≫ h := by
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ h) ?_).trans (Category.assoc _ _ _)))
  exact 𝒜.extendHomologyIso_inv_comp_partialVirtualSliceComplexHomologyZeroIso_hom_app_comp_π
    k hΓ hIJ hJB ha hn K

end TauCeti.ImplicitAtlasWithBoundary

end
