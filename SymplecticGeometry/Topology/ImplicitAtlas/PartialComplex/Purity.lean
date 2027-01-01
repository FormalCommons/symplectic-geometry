/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Local
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Pure.HomologyZero.Basic
public import TauCeti.Topology.Sheaves.KSheaf.Pure.Basic
import SymplecticGeometry.Algebra.Homology.Retract
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.LocalChain.Finite
import SymplecticGeometry.Topology.ImplicitAtlas.DeformationSpace.Slice.LocalHomology
import SymplecticGeometry.Topology.ImplicitAtlas.FootprintOverlap
import TauCeti.Algebra.Homology.Embedding.ExtendHomology.ExactAt
import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact
import TauCeti.Topology.ImplicitAtlas.PartialComplex.HomotopyKSheaf
import TauCeti.Topology.ImplicitAtlas.PartialComplex.LowerBound

/-!
# Purity of the partial virtual complexes

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on a Hausdorff, locally
compact space `X`, `k` a commutative ring such that each `Nat.card (Γ α)` is invertible in `k`,
and `I ⊆ J ⊆ B` finite sets of indices. This file shows that the partial virtual complex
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

* **The support at a point is finite.** The fibre of the footprint map `Z_J → X` over `p` is
  finite, being a single orbit of the finite group `Γ_J`
  (`TauCeti.ImplicitAtlas.Core.finite_setOf_regZeroSetFootprint_eq`, in
  `SymplecticGeometry/Topology/ImplicitAtlas/OrientationSheaf.lean`), so the support
  `{0} × L_{p}` of the slice complexes at `p` is finite
  (`TauCeti.ImplicitAtlasWithBoundary.finite_deformationSliceSupportHom_singleton`).
* **Exactness of the chains on the slice.** The domain `M = E_(B ∖ I) × Y_IJ` of the slice is a
  manifold of dimension `d + m_B` with boundary the boundary slice `N`, so its local homology at
  a point vanishes outside degree `d + m_B`, and that of `N` outside degree `d + m_B - 1`
  (`SymplecticGeometry/Topology/ImplicitAtlas/DeformationSpace/Slice/LocalHomology.lean`).
  The chains along a finite set are exact where they are at each of its points
  (`TauCeti.localChainComplex_extend_exactAt_of_finite`), so the relative chains of
  `(M, M ∖ {0} × L_{p})` are exact outside cochain degree `0`
  (`exactAt_localChainComplex_deformationSliceSupportHom_singleton`),
  and so is the library's relative cone of `N ⊆ M` along these supports
  (`exactAt_relativeConeKPresheafOf_deformationSliceSupportHom_singleton`),
  by Tau Ceti's `CochainComplex.exactAt_mappingCone`.
* **The slice complexes.** The partial slice complex is the complex of `Γ_B`-invariant chains of
  the first of these complexes, so its stalks are exact where those chains are (Tau Ceti's
  `TauCeti.ImplicitAtlas.exactAt_supportPairPresheaf_comp_invariantChainsFunctor_obj`). The
  absolute partial slice complex is a retract of the relative cone
  (`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualSliceComplexRetract`). So the
  stalks of both are exact outside degree `0` too
  (`TauCeti.ImplicitAtlasWithBoundary.exactAt_partialVirtualSliceComplex_obj_singleton`,
  `TauCeti.ImplicitAtlasWithBoundary.exactAt_absolutePartialVirtualSliceComplex_obj_singleton`).

Off the overlap `V_I ∩ V_J` the support `{0} × L_{p}` is empty
(`TauCeti.ImplicitAtlasWithBoundary.deformationSliceSupportHom_singleton_eq_empty`), since the
footprint of a zero of `s_J` in `Y_IJ` lies in both `V_I` and `V_J`. The relative chains of
`(M, M)` vanish, and so do those of the boundary slice, so there the stalks of `R_IJ` and of
the absolute partial virtual complex are exact in degree `0` too
(`TauCeti.ImplicitAtlasWithBoundary.exactAt_partialVirtualComplex_obj_singleton_of_notMem`,
`TauCeti.ImplicitAtlasWithBoundary.exactAt_absolutePartialVirtualComplex_obj_singleton_of_notMem`),
and the sheaves `𝓗⁰` of both have zero stalks outside `V_I ∩ V_J`
(`TauCeti.ImplicitAtlasWithBoundary.isZero_stalk_homologyZeroSheaf_partialVirtualComplex`,
`TauCeti.ImplicitAtlasWithBoundary.isZero_stalk_homologyZeroSheaf_absolutePartialVirtualComplex`),
the hypothesis of `TopologicalSpace.Opens.isoExtendByZeroObj`.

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

/-- **The support on the slice is empty off the overlap.** For `I ⊆ J ⊆ B` and a point `p` of `X`
outside `V_I ∩ V_J`, the support `{0} × L_{p}` on `E_(B ∖ I) × Y_IJ` is empty: the footprint of a
zero of `s_J` in `Y_IJ` lies in both `V_I` and `V_J`. -/
theorem deformationSliceSupportHom_singleton_eq_empty {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) {p : X}
    (hp : p ∉ (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens X)) :
    𝒜.deformationSliceSupportHom hIJ hJB {p} = ∅ := by
  rw [deformationSliceSupportHom_apply, preimage_deformationSlice_deformationSupport]
  refine prod_eq_empty_iff.2 (Or.inr (image_eq_empty.2
    (eq_empty_of_forall_notMem fun z hz ↦ hp ?_)))
  have hz : (𝒜.regZeroSetFootprint J z.val : X) = p := by simpa using hz
  rw [← hz]
  exact ⟨(𝒜.mem_regZeroSetSlice_iff_footprint_mem hIJ _).1 z.property,
    (𝒜.regZeroSetFootprint J z.val).property⟩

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

/-- **The chains on the slice at a point off the overlap.** For `I ⊆ J ⊆ B` and a point `p` of
`X` outside `V_I ∩ V_J`, the relative singular chains `C_(d + m_B - •)(M, M ∖ {0} × L_{p})` of
`M = E_(B ∖ I) × Y_IJ` are exact in every cochain degree, since the support is empty
(`deformationSliceSupportHom_singleton_eq_empty`). -/
theorem exactAt_localChainComplex_deformationSliceSupportHom_singleton_of_notMem
    {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) {p : X}
    (hp : p ∉ (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens X)) (i : ℤ) :
    ((localChainComplex R (𝒜.deformationSliceSupportHom hIJ hJB {p})).extend
      (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))).ExactAt i :=
  localChainComplex_extend_exactAt_of_finite R
    (finite_deformationSliceSupportHom_singleton hIJ hJB p) _ fun y hy ↦
      by rw [deformationSliceSupportHom_singleton_eq_empty hIJ hJB hp] at hy; exact hy.elim

/-- **The relative cone on the slice at a point off the overlap.** For `I ⊆ J ⊆ B` and a point
`p` of `X` outside `V_I ∩ V_J`, the library's relative cone of the boundary slice `N` in
`M = E_(B ∖ I) × Y_IJ`, along the supports `{0} × L_K` and in degree `d + m_B`, is exact at `{p}`
in every cochain degree, since both supports are empty
(`deformationSliceSupportHom_singleton_eq_empty`). -/
theorem exactAt_relativeConeKPresheafOf_deformationSliceSupportHom_singleton_of_notMem
    {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) {p : X}
    (hp : p ∉ (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens X)) (i : ℤ) :
    ((relativeConeKPresheafOf R (𝒜.deformationSliceBoundary hIJ hJB)
      (𝒜.deformationSliceSupportHom hIJ hJB) (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).obj
        (op {p})).ExactAt i := by
  rw [relativeConeKPresheafOf_obj]
  refine CochainComplex.exactAt_mappingCone _ rfl
    (exactAt_localChainComplex_deformationSliceSupportHom_singleton_of_notMem R hIJ hJB hp i) ?_
  rw [localChainKPresheaf_obj, unop_op, relativeConeSupportOf_apply,
    deformationSliceSupportHom_singleton_eq_empty hIJ hJB hp, preimage_empty]
  exact localChainComplex_extend_exactAt_of_finite R finite_empty _ fun _ hy ↦ hy.elim

end Chains

variable (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

include hΓ

/-- **The partial slice complex is exact where the chains are.** When the orders of the isotropy
groups are units of `k`, the partial slice complex at a compact set `K` of `X`, the invariant
relative chains `C_(d + m_B - •)(M, M ∖ {0} × L_K; o_(E_B)^∨)^(Γ_B)` of `M = E_(B ∖ I) × Y_IJ`, is
exact in degree `i` if the relative chains `C_(d + m_B - •)(M, M ∖ {0} × L_K; o_(E_B)^∨)` are. -/
theorem exactAt_partialVirtualSliceComplex_obj_of_exactAt {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : Compacts (TopCat.of X)) {i : ℤ}
    (h : ((localChainComplex ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
      (𝒜.deformationSliceSupportHom hIJ hJB K)).extend
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))).ExactAt i) :
    ((𝒜.partialVirtualSliceComplex k hIJ hJB).obj (op K)).ExactAt i := by
  let := 𝒜.deformationSliceMulAction hIJ hJB
  have := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
  rw [partialVirtualSliceComplex_def, deformationSlicePairPresheaf_def]
  -- the invariant chains of a support pair are exact where all relative chains are
  refine exactAt_supportPairPresheaf_comp_invariantChainsFunctor_obj ρ hΓ _
    (𝒜.deformationSliceSupportHom hIJ hJB)
    (𝒜.mapsTo_smul_compl_deformationSliceSupportHom hIJ hJB) _ (op K) ?_
  rw [localChainComplex_extend_exactAt_iff] at h
  exact h

/-- **The stalks of the partial slice complex.** When the orders of the isotropy groups are units
of `k`, the partial slice complex at a point `p` of `X`, the invariant relative chains
`C_(d + m_B - •)(M, M ∖ {0} × L_{p}; o_(E_B)^∨)^(Γ_B)` of `M = E_(B ∖ I) × Y_IJ`, is exact in
every cochain degree `i ≠ 0`. -/
theorem exactAt_partialVirtualSliceComplex_obj_singleton {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (p : X) {i : ℤ} (hi : i ≠ 0) :
    ((𝒜.partialVirtualSliceComplex k hIJ hJB).obj (op {p})).ExactAt i :=
  exactAt_partialVirtualSliceComplex_obj_of_exactAt k hΓ hIJ hJB {p}
    (exactAt_localChainComplex_deformationSliceSupportHom_singleton _ hIJ hJB p hi)

/-- **The stalks of the partial slice complex off the overlap.** When the orders of the isotropy
groups are units of `k`, the partial slice complex at a point `p` of `X` outside `V_I ∩ V_J` is
exact in every cochain degree. -/
theorem exactAt_partialVirtualSliceComplex_obj_singleton_of_notMem {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) {p : X}
    (hp : p ∉ (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens X)) (i : ℤ) :
    ((𝒜.partialVirtualSliceComplex k hIJ hJB).obj (op {p})).ExactAt i :=
  exactAt_partialVirtualSliceComplex_obj_of_exactAt k hΓ hIJ hJB {p}
    (exactAt_localChainComplex_deformationSliceSupportHom_singleton_of_notMem _ hIJ hJB hp i)

/-- **The stalks of the absolute partial slice complex.** When the orders of the isotropy groups
are units of `k`, the absolute partial slice complex at a point `p` of `X` is exact in every
cochain degree `i ≠ 0`. -/
theorem exactAt_absolutePartialVirtualSliceComplex_obj_singleton {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) (p : X) {i : ℤ} (hi : i ≠ 0) :
    ((𝒜.absolutePartialVirtualSliceComplex k hIJ hJB).obj (op {p})).ExactAt i :=
  ExactAt.of_retract ((𝒜.absolutePartialVirtualSliceComplexRetract hΓ hIJ hJB).app (op {p}))
    (exactAt_relativeConeKPresheafOf_deformationSliceSupportHom_singleton _ hIJ hJB p hi)

/-- **The stalks of the absolute partial slice complex off the overlap.** When the orders of the
isotropy groups are units of `k`, the absolute partial slice complex at a point `p` of `X` outside
`V_I ∩ V_J` is exact in every cochain degree. -/
theorem exactAt_absolutePartialVirtualSliceComplex_obj_singleton_of_notMem {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) {p : X}
    (hp : p ∉ (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens X)) (i : ℤ) :
    ((𝒜.absolutePartialVirtualSliceComplex k hIJ hJB).obj (op {p})).ExactAt i :=
  ExactAt.of_retract ((𝒜.absolutePartialVirtualSliceComplexRetract hΓ hIJ hJB).app (op {p}))
    (exactAt_relativeConeKPresheafOf_deformationSliceSupportHom_singleton_of_notMem _ hIJ hJB hp i)

variable [T2Space X]

/-- **The stalks of the partial virtual complex off the overlap.** When the orders of the isotropy
groups are units of `k`, the partial virtual complex `R_IJ` of `I ⊆ J ⊆ B` at a point `p` of `X`
outside `V_I ∩ V_J` is exact in every cochain degree, degree `0` included. -/
theorem exactAt_partialVirtualComplex_obj_singleton_of_notMem {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) {p : X}
    (hp : p ∉ (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens X)) (i : ℤ) :
    ((𝒜.partialVirtualComplex k d I hJB).obj (op {p})).ExactAt i :=
  have := 𝒜.quasiIso_partialVirtualSliceComplexHom_app k hΓ hIJ hJB (op {p})
  (exactAt_iff_of_quasiIsoAt ((𝒜.partialVirtualSliceComplexHom k hIJ hJB).app (op {p})) _).1
    (exactAt_partialVirtualSliceComplex_obj_singleton_of_notMem k hΓ hIJ hJB hp i)

/-- **The stalks of the absolute partial virtual complex off the overlap.** When the orders of the
isotropy groups are units of `k`, the absolute partial virtual complex of `I ⊆ J ⊆ B` at a point
`p` of `X` outside `V_I ∩ V_J` is exact in every cochain degree, degree `0` included. -/
theorem exactAt_absolutePartialVirtualComplex_obj_singleton_of_notMem {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) {p : X}
    (hp : p ∉ (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens X)) (i : ℤ) :
    ((𝒜.absolutePartialVirtualComplex k I hJB).obj (op {p})).ExactAt i :=
  have := 𝒜.quasiIso_absolutePartialVirtualSliceComplexHom_app k hΓ hIJ hJB (op {p})
  (exactAt_iff_of_quasiIsoAt ((𝒜.absolutePartialVirtualSliceComplexHom k hIJ hJB).app (op {p}))
    _).1 (exactAt_absolutePartialVirtualSliceComplex_obj_singleton_of_notMem k hΓ hIJ hJB hp i)

variable [LocallyCompactSpace X]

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

/-- **The stalks of `H⁰` of `R_IJ` vanish off the overlap.** For an implicit atlas with boundary
on a Hausdorff, locally compact space `X`, when the orders of the isotropy groups are units of
`k`, the sheaf `𝓗⁰` of the pure partial virtual complex `R_IJ` of `I ⊆ J ⊆ B`
(`TopCat.KPresheaf.IsPure.homologyZeroSheaf`) has zero stalk at every point outside
`V_I ∩ V_J`. -/
theorem isZero_stalk_homologyZeroSheaf_partialVirtualComplex {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) :
    ∀ p ∉ (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens X),
      IsZero ((𝒜.isPure_partialVirtualComplex k hΓ hIJ hJB).homologyZeroSheaf.presheaf.stalk p) :=
  fun _ hp ↦ (𝒜.isPure_partialVirtualComplex k hΓ hIJ hJB).isZero_stalk_homologyZeroSheaf_of_exactAt
    (exactAt_partialVirtualComplex_obj_singleton_of_notMem k hΓ hIJ hJB hp 0)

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

/-- **The stalks of `H⁰` of the absolute partial complex vanish off the overlap.** For an implicit
atlas with boundary on a Hausdorff, locally compact space `X`, when the orders of the isotropy
groups are units of `k`, the sheaf `𝓗⁰` of the pure absolute partial virtual complex of
`I ⊆ J ⊆ B` (`TopCat.KPresheaf.IsPure.homologyZeroSheaf`) has zero stalk at every point outside
`V_I ∩ V_J`. -/
theorem isZero_stalk_homologyZeroSheaf_absolutePartialVirtualComplex {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    ∀ p ∉ (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens X),
      IsZero ((𝒜.isPure_absolutePartialVirtualComplex k hΓ hIJ hJB).homologyZeroSheaf.presheaf.stalk
        p) :=
  fun _ hp ↦
    (𝒜.isPure_absolutePartialVirtualComplex k hΓ hIJ hJB).isZero_stalk_homologyZeroSheaf_of_exactAt
      (exactAt_absolutePartialVirtualComplex_obj_singleton_of_notMem k hΓ hIJ hJB hp 0)

end TauCeti.ImplicitAtlasWithBoundary

end
