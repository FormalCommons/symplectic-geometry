/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Local
public import TauCeti.Topology.Sheaves.KSheaf.Pure.Basic
import SymplecticGeometry.Algebra.Homology.Retract
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.LocalChain.Finite
import SymplecticGeometry.Topology.ImplicitAtlas.DeformationSpace.SliceLocalHomology
import TauCeti.Algebra.Homology.Embedding.ExtendHomology.ExactAt
import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact
import TauCeti.Topology.ImplicitAtlas.PartialComplex.HomotopyKSheaf
import TauCeti.Topology.ImplicitAtlas.PartialComplex.LowerBound

/-!
# Purity of the partial virtual complexes

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on a Hausdorff, locally
compact space `X`, `k` a commutative ring in which the orders of the isotropy groups `Γ_α` are
units, and `I ⊆ J ⊆ B` finite sets of indices. This file shows that the partial virtual complex
`R_IJ` (`TauCeti.ImplicitAtlas.Core.partialVirtualComplex`) and the absolute partial virtual
complex (`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualComplex`) are pure K-presheaves
of cochain complexes on `X` (Tau Ceti's `TopCat.KPresheaf.IsPure`, Pardon's Definition A.5.1):
`TauCeti.ImplicitAtlasWithBoundary.isPure_partialVirtualComplex` and
`TauCeti.ImplicitAtlasWithBoundary.isPure_absolutePartialVirtualComplex`.

Tau Ceti proves that both are homotopy K-sheaves
(`TauCeti.ImplicitAtlas.Core.isHomotopyKSheaf_partialVirtualComplex`,
`TauCeti.ImplicitAtlasWithBoundary.isHomotopyKSheaf_absolutePartialVirtualComplex`) and that they
are bounded below (`TauCeti.ImplicitAtlas.Core.locallyBoundedBelow_partialVirtualComplex`,
`TauCeti.ImplicitAtlasWithBoundary.locallyBoundedBelow_absolutePartialVirtualComplex`). What is
left is the stalk condition: at every point `p` of `X` the stalk complexes are exact outside
cochain degree `0`. It is checked on the slice `t = 1_I`, through the quasi-isomorphisms
`TauCeti.ImplicitAtlasWithBoundary.quasiIso_partialVirtualSliceComplexHom_app` and
`TauCeti.ImplicitAtlasWithBoundary.quasiIso_absolutePartialVirtualSliceComplexHom_app` of
`SymplecticGeometry/Topology/ImplicitAtlas/PartialComplex/Local.lean`.

* **The support at a point is finite.** The fibre of the footprint map `Z_J → X` over `p` is a
  single orbit of the finite group `Γ_J`
  (`TauCeti.ImplicitAtlas.Core.finite_setOf_regZeroSetFootprint_eq`, from the atlas axiom
  `footprintMap_eq_footprintMap_iff`), so the support `{0} × L_{p}` of the slice complexes at `p`
  is finite (`TauCeti.ImplicitAtlasWithBoundary.finite_deformationSliceSupportHom_singleton`).
* **Exactness of the chains on the slice.** The domain `M = E_(B ∖ I) × Y_IJ` of the slice is a
  manifold of dimension `d + m_B` with boundary the boundary slice `N`, so its local homology at
  a point vanishes outside degree `d + m_B`, and that of `N` outside degree `d + m_B - 1`
  (`SymplecticGeometry/Topology/ImplicitAtlas/DeformationSpace/SliceLocalHomology.lean`).
  The chains along a finite set are exact where they are at each of its points
  (`TauCeti.localChainComplex_extend_exactAt_of_finite`), so the relative chains of
  `(M, M ∖ {0} × L_{p})` are exact outside cochain degree `0`
  (`exactAt_localChainComplex_deformationSliceSupportHom_singleton`),
  and so is the library's relative cone of `N ⊆ M` along these supports
  (`exactAt_relativeConeKPresheafOf_deformationSliceSupportHom_singleton`),
  by Tau Ceti's `CochainComplex.exactAt_mappingCone`.
* **The slice complexes.** The partial slice complex and the absolute partial slice complex are
  retracts of these complexes (Tau Ceti's `TauCeti.ImplicitAtlas.supportPairInvariantChainsRetract`
  and `TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualSliceComplexRetract`), so their
  stalks are exact outside degree `0` too
  (`TauCeti.ImplicitAtlasWithBoundary.exactAt_partialVirtualSliceComplex_obj_singleton`,
  `TauCeti.ImplicitAtlasWithBoundary.exactAt_absolutePartialVirtualSliceComplex_obj_singleton`).

Local orientability of the atlas is not used.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.5.1
  (pure homotopy K-sheaves) and Section 4.3 (the local computation of the partial virtual
  complexes), as context.
-/

public section

open CategoryTheory Limits TopologicalSpace Module Set Opposite HomologicalComplex

universe u

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] (𝒜 : ImplicitAtlas.Core Γ E ρ T act X)

/-- **The fibres of the footprint map are finite.** The points of the regular zero set `Z_J` with
a given footprint `p ∈ X` form a finite set: they form one orbit of the finite group `Γ_J`. -/
theorem finite_setOf_regZeroSetFootprint_eq (J : Finset A) (p : X) :
    {z : 𝒜.regZeroSet J | (𝒜.regZeroSetFootprint J z : X) = p}.Finite := by
  obtain h | ⟨z₀, hz₀⟩ := eq_empty_or_nonempty
    {z : 𝒜.regZeroSet J | (𝒜.regZeroSetFootprint J z : X) = p}
  · exact h ▸ finite_empty
  refine ((finite_range fun g : (α : J) → Γ α ↦ 𝒜.regLocusAct J g z₀.val).preimage
    Subtype.val_injective.injOn).subset fun z hz ↦ ?_
  have hz : 𝒜.footprintMap (Finset.empty_subset J) ⟨z₀.val, 𝒜.mem_regZeroSet.1 z₀.property⟩ =
      𝒜.footprintMap (Finset.empty_subset J) ⟨z.val, 𝒜.mem_regZeroSet.1 z.property⟩ :=
    𝒜.baseHomeomorph.injective (by
      rw [← coe_regZeroSetFootprint_apply, ← coe_regZeroSetFootprint_apply]
      exact hz₀.trans hz.symm)
  obtain ⟨g, -, hg⟩ := (𝒜.footprintMap_eq_footprintMap_iff _ _ _).1 hz
  exact ⟨g, Subtype.ext ((𝒜.coe_regLocusAct_apply J g _).trans hg)⟩

end TauCeti.ImplicitAtlas.Core

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core
open SymplecticGeometry (relativeConeSupportOf_apply relativeConeKPresheafOf
  relativeConeKPresheafOf_obj)

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}

/-- **The support on the slice at a point is finite.** For `I ⊆ J ⊆ B` and a point `p` of `X`,
the support `deformationSlice⁻¹ Z_{p} = {0} × L_{p}` on `E_(B ∖ I) × Y_IJ` is a finite set. -/
theorem finite_deformationSliceSupportHom_singleton {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (p : X) : (𝒜.deformationSliceSupportHom hIJ hJB {p}).Finite := by
  rw [deformationSliceSupportHom_apply, preimage_deformationSlice_deformationSupport]
  refine (finite_singleton _).prod (Finite.image _ ?_)
  refine ((𝒜.finite_setOf_regZeroSetFootprint_eq J p).preimage
    Subtype.val_injective.injOn).subset fun z hz ↦ ?_
  simpa using hz

section Chains

variable {C : Type*} [Category C] [HasCoproducts.{u} C] [Abelian C] (R : C)

/-- **The chains on the slice at a point.** For `I ⊆ J ⊆ B` and a point `p` of `X`, the relative
singular chains `C_(d + m_B - •)(M, M ∖ {0} × L_{p})` of `M = E_(B ∖ I) × Y_IJ`, with coefficients
in any object `R` of an abelian category with coproducts, are exact in every cochain degree
`i ≠ 0`. -/
theorem exactAt_localChainComplex_deformationSliceSupportHom_singleton {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) (p : X) {i : ℤ} (hi : i ≠ 0) :
    ((localChainComplex R (𝒜.deformationSliceSupportHom hIJ hJB {p})).extend
      (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))).ExactAt i := by
  refine localChainComplex_extend_exactAt_of_finite R
    (finite_deformationSliceSupportHom_singleton hIJ hJB p) _ fun y _ ↦
      (extend_exactAt_iff_forall _ _ _).2 fun k hk ↦ ?_
  simp at hk
  by_cases hy : y ∈ 𝒜.deformationSliceBoundary hIJ hJB
  · exact 𝒜.acyclic_singularChainComplex_deformationSlice_of_mem R hy k
  · exact 𝒜.exactAt_singularChainComplex_deformationSlice_of_notMem R hy (by omega)

/-- **The relative cone on the slice at a point.** For `I ⊆ J ⊆ B` and a point `p` of `X`, the
library's relative cone of the boundary slice `N` in `M = E_(B ∖ I) × Y_IJ`, along the supports
`{0} × L_K` and in degree `d + m_B`, is exact at `{p}` in every cochain degree `i ≠ 0`: the
mapping cone of `C_(d + m_B - •)(N, N ∖ {0} × L_{p}) ⟶ C_(d + m_B - •)(M, M ∖ {0} × L_{p})`. -/
theorem exactAt_relativeConeKPresheafOf_deformationSliceSupportHom_singleton {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) (p : X) {i : ℤ} (hi : i ≠ 0) :
    ((relativeConeKPresheafOf R (𝒜.deformationSliceBoundary hIJ hJB)
      (𝒜.deformationSliceSupportHom hIJ hJB) (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).obj
        (op {p})).ExactAt i := by
  rw [relativeConeKPresheafOf_obj]
  refine CochainComplex.exactAt_mappingCone _ rfl
    (exactAt_localChainComplex_deformationSliceSupportHom_singleton R hIJ hJB p hi) ?_
  rw [localChainKPresheaf_obj, unop_op, relativeConeSupportOf_apply]
  refine localChainComplex_extend_exactAt_of_finite R
    ((finite_deformationSliceSupportHom_singleton hIJ hJB p).preimage
      Subtype.val_injective.injOn) _ fun y _ ↦ (extend_exactAt_iff_forall _ _ _).2 fun k hk ↦ ?_
  simp at hk
  exact 𝒜.exactAt_singularChainComplex_deformationSliceBoundary R y (by omega)

end Chains

variable (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

include hΓ

/-- **The stalks of the partial slice complex.** When the orders of the isotropy groups are units
of `k`, the partial slice complex at a point `p` of `X`, the invariant relative chains
`C_(d + m_B - •)(M, M ∖ {0} × L_{p}; o_(E_B)^∨)^(Γ_B)` of `M = E_(B ∖ I) × Y_IJ`, is exact in
every cochain degree `i ≠ 0`. -/
theorem exactAt_partialVirtualSliceComplex_obj_singleton {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (p : X) {i : ℤ} (hi : i ≠ 0) :
    ((𝒜.partialVirtualSliceComplex k hIJ hJB).obj (op {p})).ExactAt i := by
  let := 𝒜.deformationSliceMulAction hIJ hJB
  have := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
  rw [partialVirtualSliceComplex_def, deformationSlicePairPresheaf_def]
  -- averaging over `Γ_B` makes the invariant chains a retract of all relative chains
  exact ExactAt.of_retract ((supportPairInvariantChainsRetract ρ _ _
    (𝒜.mapsTo_smul_compl_deformationSliceSupportHom hIJ hJB) hΓ _).app (op {p}))
    (exactAt_localChainComplex_deformationSliceSupportHom_singleton _ hIJ hJB p hi)

/-- **The stalks of the absolute partial slice complex.** When the orders of the isotropy groups
are units of `k`, the absolute partial slice complex at a point `p` of `X` is exact in every
cochain degree `i ≠ 0`. -/
theorem exactAt_absolutePartialVirtualSliceComplex_obj_singleton {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) (p : X) {i : ℤ} (hi : i ≠ 0) :
    ((𝒜.absolutePartialVirtualSliceComplex k hIJ hJB).obj (op {p})).ExactAt i :=
  ExactAt.of_retract ((𝒜.absolutePartialVirtualSliceComplexRetract hΓ hIJ hJB).app (op {p}))
    (exactAt_relativeConeKPresheafOf_deformationSliceSupportHom_singleton _ hIJ hJB p hi)

variable [T2Space X] [LocallyCompactSpace X]

variable (𝒜) in
/-- **The partial virtual complexes are pure.** For an implicit atlas with
boundary of virtual dimension `d` on a Hausdorff, locally compact space `X`, when the orders of
the isotropy groups are units of `k`, the partial virtual complex `R_IJ` of `I ⊆ J ⊆ B`, in the
degrees of the virtual dimension `d`, is a pure K-presheaf of cochain complexes on `X`
(`TopCat.KPresheaf.IsPure`). -/
theorem isPure_partialVirtualComplex {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    (𝒜.partialVirtualComplex k d I hJB).IsPure where
  toIsHomotopyKSheaf := 𝒜.isHomotopyKSheaf_partialVirtualComplex hΓ d I hJB
  exactAt_singleton p _ hi :=
    have := 𝒜.quasiIso_partialVirtualSliceComplexHom_app k hΓ hIJ hJB (op {p})
    (exactAt_iff_of_quasiIsoAt ((𝒜.partialVirtualSliceComplexHom k hIJ hJB).app (op {p})) _).1
      (exactAt_partialVirtualSliceComplex_obj_singleton k hΓ hIJ hJB p hi)
  locallyBoundedBelow := 𝒜.locallyBoundedBelow_partialVirtualComplex hΓ I hJB

variable (𝒜) in
/-- **The absolute partial virtual complexes are pure.** For an implicit atlas with boundary on a
Hausdorff, locally compact space `X`, when the orders of the isotropy groups are units of `k`,
the absolute partial virtual complex of `I ⊆ J ⊆ B` is a pure K-presheaf of cochain complexes on
`X` (`TopCat.KPresheaf.IsPure`). -/
theorem isPure_absolutePartialVirtualComplex {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    (𝒜.absolutePartialVirtualComplex k I hJB).IsPure where
  toIsHomotopyKSheaf := 𝒜.isHomotopyKSheaf_absolutePartialVirtualComplex hΓ I hJB
  exactAt_singleton p _ hi :=
    have := 𝒜.quasiIso_absolutePartialVirtualSliceComplexHom_app k hΓ hIJ hJB (op {p})
    (exactAt_iff_of_quasiIsoAt
      ((𝒜.absolutePartialVirtualSliceComplexHom k hIJ hJB).app (op {p})) _).1
      (exactAt_absolutePartialVirtualSliceComplex_obj_singleton k hΓ hIJ hJB p hi)
  locallyBoundedBelow := 𝒜.locallyBoundedBelow_absolutePartialVirtualComplex hΓ I hJB

end TauCeti.ImplicitAtlasWithBoundary

end
