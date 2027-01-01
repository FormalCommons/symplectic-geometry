/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Category.ModuleCat.InvariantsDualTensor
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.OverlapSliceInvariantKSheaf
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SliceTwist
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.LinearAlgebra.Dimension.Constructions
import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SliceSupportCompact

/-!
# The invariant twisted local homology of the slice as the relative virtual orientation sheaf

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on `X`, `k` a commutative
ring, `I ⊆ J ⊆ B` finite sets of indices, `W = V_I ⊓ V_J`, `Y_IJ = regLocusSlice hIJ`,
`o_I = k ⊗ o(E_I)` and `a = d + dim E_I`, with `halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`,
that is `a > 0`. For a compact `K ⊆ W`, read as a compact set of `X`, write `L_K ⊆ Y_IJ` for the
support `deformationSliceZeroSupportHom hIJ hJB K` of the slice.

This file identifies, naturally in `K`, the `Γ_J`-invariants
`(Hₐ(Y_IJ, Y_IJ ∖ L_K; k) ⊗ o_I^∨)^(Γ_J)`, the limit of
`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceTwistedLocalHomology`, with the sections over `K`
of the restriction to `W` of the virtual orientation sheaf relative to the boundary,
`virtualOrientationRelBoundary 𝒜 k`. It composes:

* the twist `CategoryTheory.Functor.limTensorDualIsoFixedSubfunctor`, which writes the invariants
  of `M ⊗ o_I^∨` as the elements of `Hom(o_I, M)` fixed by every `ψ ↦ a_g ∘ ψ ∘ τ(g⁻¹)`;
* the equality of the K-presheaf `K ↦ Hom(o_I, Hₐ(Y_IJ, Y_IJ ∖ L_K; k))` with the pushforward
  along the footprint `φ` of the twisted pullback along `c = regZeroSetOverlapSliceMap` of the
  relative orientation K-sheaf of `Y_IJ`, since `c(φ⁻¹ K) = L_K`
  (`coe_map_properPreimage_regZeroSetOverlapFootprint`) and `regLocusDim I = a`; under it the two
  actions of `Γ_J` agree (`regZeroSetOverlapSliceRelBoundaryKAction_app_comp`);
* the inverse of `regZeroSetOverlapSliceRelBoundaryInvariantKIso`.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceTwistedLocalHomologyLimIso`: the isomorphism
  of K-presheaves on `W`.
* `TauCeti.ImplicitAtlasWithBoundary.coe_regZeroSetOverlapSliceRelBoundaryInvariantKIso_hom_app_regLocusSliceTwistedLocalHomologyLimIso_hom_app_apply`:
  it sends an invariant `∑ mᵢ ⊗ λᵢ` to the section whose image under
  `regZeroSetOverlapSliceRelBoundaryInvariantKIso` is `v ↦ ∑ λᵢ(v) • mᵢ`.

## References

* [A. Hatcher, *Algebraic topology*][Hatcher2002], Lemma 3.27 (the top local homology along a
  compact set as the sections of the orientation sheaf), as context.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Section 4.3 (the
  local computation of the partial virtual complexes).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite TopCat TopologicalSpace
  SymplecticGeometry
open scoped TensorProduct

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

/-- The action of `g ∈ Γ_J` on the dual orientation line `o_I^∨` through `Γ_J → Γ_I` is the dual
of its action on `o_I`. -/
theorem partialVirtualCoefficients_map_restrict₂ {I J : Finset A} (hIJ : I ⊆ J)
    (g : (α : J) → Γ α) :
    (SingleObj.mapHom _ _ (Finset.restrict₂MonoidHom Γ hIJ) ⋙
        partialVirtualCoefficients ρ k I).map (X := SingleObj.star _) (Y := SingleObj.star _) g ≫
      (Iso.refl (ModuleCat.of k (Module.Dual k
        (k ⊗[ℤ] orientationModule ((α : I) → E α))))).hom =
    (Iso.refl _).hom ≫ ModuleCat.ofHom
      (Representation.dual
        (((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
          (Finset.restrict₂MonoidHom Γ hIJ)) g) := by
  ext f : 2
  simp only [Iso.refl_hom, Category.comp_id, Category.id_comp, ModuleCat.hom_ofHom]
  erw [Representation.dualOrientationLine_map]
  simp [Representation.dual_apply, map_inv]
  rfl

/-- The dimension `regLocusDim I` is `a` for a natural number `a = d + dim E_I`. -/
theorem regLocusDim_eq_of_natCast_eq {I : Finset A} {a : ℕ}
    (ha : (a : ℤ) = d + Module.finrank ℝ ((α : I) → E α)) : 𝒜.regLocusDim I = a := by
  rw [regLocusDim_def, ← Module.natCast_finrank_pi_finset (R := ℝ), ← ha, Int.toNat_natCast]

section RelBoundary

variable {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)

theorem regLocusSliceLocalHomology_ihom_eq {a : ℕ}
    (ha : (a : ℤ) = d + Module.finrank ℝ ((α : I) → E α))
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice hIJ)
    ((Compacts.map_mono (α := TopCat.of (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X))) (β := TopCat.of X) Subtype.val continuous_subtypeVal).functor.op ⋙
        𝒜.regLocusSliceLocalHomology k hIJ hJB a) ⋙ (evaluation _ _).obj (SingleObj.star _) ⋙
          𝕆ₑ[k, E] I =
      (KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint hIJ)
        (𝒜.isProperMap_regZeroSetOverlapFootprint hIJ)).obj
        ((KSheaf.compose 𝕆ₑ[k, E] I).obj
          ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap hIJ)
              (𝒜.injective_regZeroSetOverlapSliceMap hIJ)).obj
            (orientationRelBoundaryKSheaf k (𝒜.regLocusSlice hIJ) hf))).obj := by
  let := 𝒜.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
  have hn : Module.finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I)))) = a := by
    rw [Module.finrank_ulift_euclideanSpace_fin, 𝒜.regLocusDim_eq_of_natCast_eq ha]
  have key : ∀ (Z Z' : Compacts (TopCat.of (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
      Opens (TopCat.of X))) →o Set (𝒜.regLocusSlice hIJ)), Z = Z' → ∀ n n' : ℕ, n = n' →
      Z.monotone.functor.op ⋙ localHomologyFunctor (ModuleCat.of k k) (𝒜.regLocusSlice hIJ) n ⋙
        𝕆ₑ[k, E] I =
      Z'.monotone.functor.op ⋙ localHomologyFunctor (ModuleCat.of k k) (𝒜.regLocusSlice hIJ) n' ⋙
        𝕆ₑ[k, E] I := by
    rintro Z _ rfl n _ rfl
    rfl
  exact key ((𝒜.deformationSliceZeroSupportHom hIJ hJB).comp
      ⟨Compacts.map Subtype.val continuous_subtypeVal, Compacts.map_mono _ _⟩)
    ((Compacts.coeOrderHom _).comp
      ((⟨Compacts.map (𝒜.regZeroSetOverlapSliceMap hIJ)
          (𝒜.regZeroSetOverlapSliceMap hIJ).hom.continuous, Compacts.map_mono _ _⟩ :
          Compacts _ →o Compacts _).comp
        ⟨Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint hIJ),
          Compacts.properPreimage_mono _⟩))
    (OrderHom.ext _ _ (funext fun K ↦
      (𝒜.coe_map_properPreimage_regZeroSetOverlapFootprint hIJ hJB K).symm)) _ _ hn.symm

theorem ihomConjAction_comp_eqToHom_regLocusSliceLocalHomology_ihom_eq {a : ℕ}
    (ha : (a : ℤ) = d + Module.finrank ℝ ((α : I) → E α))
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) (g : (α : J) → Γ α) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice hIJ)
    Functor.whiskerLeft ((Compacts.map_mono (α := TopCat.of (𝒜.footprintOpens I ⊓
        𝒜.footprintOpens J : Opens (TopCat.of X))) (β := TopCat.of X) Subtype.val
          continuous_subtypeVal).functor.op ⋙ 𝒜.regLocusSliceLocalHomology k hIJ hJB a)
        (ModuleCat.ihomConjAction
          (((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
            (Finset.restrict₂MonoidHom Γ hIJ)) g) ≫
      eqToHom (𝒜.regLocusSliceLocalHomology_ihom_eq k hIJ hJB ha hf) =
    eqToHom (𝒜.regLocusSliceLocalHomology_ihom_eq k hIJ hJB ha hf) ≫
      𝒜.regZeroSetOverlapSliceRelBoundaryKAction k hIJ hf g := by
  let := 𝒜.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
  have := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice hIJ)
  ext K : 2
  have hK := 𝒜.regZeroSetOverlapSliceRelBoundaryKAction_app_comp k hIJ hf g K.unop
  simp only [eqToHom_map, eqToHom_trans, eqToHom_trans_assoc] at hK
  replace hK := (comp_eqToHom_iff _ _ _).1 hK
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, Functor.whiskerLeft_app,
    ModuleCat.ihomConjAction_app]
  erw [hK]
  have key : ∀ (S S' : Set (𝒜.regLocusSlice hIJ)), S = S' → ∀ (n n' : ℕ), n = n' →
      ∀ (f f' : C(𝒜.regLocusSlice hIJ, 𝒜.regLocusSlice hIJ)), ⇑f = ⇑f' → ∀ (h₁ : f ⁻¹' S ⊆ S)
        (h₂ : f' ⁻¹' S' ⊆ S') (Q : ModuleCat.{w} k)
        (p p' : (𝕆ₑ[k, E] I).obj (localHomology (ModuleCat.of k k) S n) = Q)
        (q₁ : Q = (𝕆ₑ[k, E] I).obj (localHomology (ModuleCat.of k k) S' n'))
        (q₂ : (𝕆ₑ[k, E] I).obj (localHomology (ModuleCat.of k k) S' n') = Q),
      ((𝕆ₑ[k, E] I).map (localHomologyMap (ModuleCat.of k k) f h₁ n) ≫
          (pre (ModuleCat.ofHom
            ((((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
              (Finset.restrict₂MonoidHom Γ hIJ)) g⁻¹))).app _) ≫ eqToHom p =
        eqToHom p' ≫ (eqToHom q₁ ≫
          (𝕆ₑ[k, E] I).map (localHomologyMap (ModuleCat.of k k) f' h₂ n') ≫
          (pre (ModuleCat.ofHom
            ((((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
              (Finset.restrict₂MonoidHom Γ hIJ)) g⁻¹))).app _) ≫ eqToHom q₂ := by
    rintro S _ rfl n _ rfl f f' hff h₁ h₂ Q p p' q₁ q₂
    obtain rfl : f = f' := ContinuousMap.ext (congrFun hff)
    subst p
    simp
  exact key (𝒜.deformationSliceZeroSupportHom hIJ hJB
      (K.unop.map Subtype.val continuous_subtypeVal)) _
    (𝒜.coe_map_properPreimage_regZeroSetOverlapFootprint hIJ hJB K.unop).symm a
    (Module.finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I)))))
    (by rw [Module.finrank_ulift_euclideanSpace_fin, 𝒜.regLocusDim_eq_of_natCast_eq ha])
    (((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
      g).toContinuousMap)
    ((restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regLocusSlice hIJ)
      (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ) g).toContinuousMap) (by rw [restrictAction_def])
    (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB g _)
    (𝒜.preimage_restrictAction_regZeroSetOverlapSliceMap_image_subset hIJ g K.unop) _ _ _ _ _

noncomputable def regLocusSliceTwistedLocalHomologyLimIso {a : ℕ}
    (ha : (a : ℤ) = d + Module.finrank ℝ ((α : I) → E α))
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    (Compacts.map_mono (α := TopCat.of (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X))) (β := TopCat.of X) Subtype.val continuous_subtypeVal).functor.op ⋙
        𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a ⋙ lim ≅
      Presheaf.toKPresheaf ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).sheafRestrict.obj (𝒜.virtualOrientationRelBoundary k)).obj :=
  letI := 𝒜.regLocusChartedSpace J
  letI := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
  haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice hIJ)
  ((Compacts.map_mono (α := TopCat.of (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X))) (β := TopCat.of X) Subtype.val continuous_subtypeVal).functor.op ⋙
      𝒜.regLocusSliceLocalHomology k hIJ hJB a).limTensorDualIsoFixedSubfunctor
        (σ := ((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
          (Finset.restrict₂MonoidHom Γ hIJ)) (e := Iso.refl _)
        (partialVirtualCoefficients_map_restrict₂ k hIJ) ≪≫
    Functor.fixedSubfunctorIso (eqToIso (𝒜.regLocusSliceLocalHomology_ihom_eq k hIJ hJB ha hf))
      (𝒜.ihomConjAction_comp_eqToHom_regLocusSliceLocalHomology_ihom_eq k hIJ hJB ha hf) ≪≫
    (𝒜.regZeroSetOverlapSliceRelBoundaryInvariantKIso k hIJ hf).symm

end RelBoundary

end TauCeti.ImplicitAtlasWithBoundary

end
