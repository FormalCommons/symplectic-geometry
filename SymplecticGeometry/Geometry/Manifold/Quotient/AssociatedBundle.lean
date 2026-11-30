/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Quotient.AssociatedBundle
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Linearizations of sections of an associated bundle

Let `p : E → X` be a quotient covering map for a group `G` and `ρ` a representation of `G` on
`F`. Tau Ceti's `IsQuotientCoveringMap.associatedSectionEquiv` turns a section `σ` of the
associated bundle `hp.associatedCore ρ` into a `ρ`-equivariant function `f : E → F`. This file
reads the linearization of `σ` at a zero `p y` through `f`: precomposed with the differential of
`p` at `y`, it is the derivative of `f` at `y` carried to the fibre over `p y` by the chart
`(hp.associatedCore ρ).localTriv y`
(`IsQuotientCoveringMap.sectionLinearization_comp_mfderiv`). When `p` is a local diffeomorphism
at `y`, the zero is therefore regular exactly when the derivative of `f` at `y` is surjective
(`IsQuotientCoveringMap.surjective_sectionLinearization_iff`), and its linearization there is
injective exactly when that derivative is injective
(`IsQuotientCoveringMap.injective_sectionLinearization_iff`). Both read off the factorization
`IsQuotientCoveringMap.coe_sectionLinearization_comp_mfderiv`.

The linearization is Tau Ceti's `TauCeti.sectionLinearization`, with the convention of
[McDuff and Salamon, Appendix A.3][McDuffSalamon2012].

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix A.3.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace IsQuotientCoveringMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners 𝕜 EM HM}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB}
  {E X G : Type*} [TopologicalSpace E] [ChartedSpace HM E] [TopologicalSpace X]
  [ChartedSpace HB X] [Group G] [MulAction G E] {p : E → X} (hp : IsQuotientCoveringMap p G)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (ρ : G →* (F →L[𝕜] F)ˣ)

/-- At a zero `p y` of a section `σ` of the associated bundle that is differentiable there, with
`p` differentiable at `y`, the linearization of `σ` composed with the differential of `p` at `y`
is the derivative at `y` of the equivariant function of `σ`, carried to the fibre over `p y` by
the chart through `y`. -/
theorem sectionLinearization_comp_mfderiv {y : E} (hpd : MDifferentiableAt I IB p y)
    {σ : ∀ x, (hp.associatedCore ρ).Fiber x}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(𝕜, F)) (fun x ↦ TotalSpace.mk' F x (σ x)) (p y))
    (hzero : σ (p y) = 0) :
    (TauCeti.sectionLinearization (F := F) IB id σ (p y)).comp (mfderiv I IB p y) =
      (((hp.associatedCore ρ).localTriv y).symmL 𝕜 (p y)).comp
        (mvfderiv I (hp.associatedSectionEquiv ρ σ : E → F) y) := by
  have : MemTrivializationAtlas ((hp.associatedCore ρ).localTriv y) := ⟨⟨y, rfl⟩⟩
  have hy := hp.mem_associatedCore_baseSet_self ρ y
  have hfy := hp.eventuallyEq_localTriv_associatedSectionEquiv ρ σ y
  have hs : MDifferentiableAt IB 𝓘(𝕜, F)
      (fun x ↦ (trivializationAt F (hp.associatedCore ρ).Fiber (p y) ⟨x, σ x⟩).2) (p y) :=
    (Trivialization.mdifferentiableAt_section_iff IB _ σ
      (FiberBundle.mem_baseSet_trivializationAt' (p y))).1 hσ
  have he : MDifferentiableAt I 𝓘(𝕜, F)
      ((fun x ↦ ((hp.associatedCore ρ).localTriv y ⟨x, σ x⟩).2) ∘ p) y :=
    (hp.mdifferentiableAt_associatedSectionEquiv ρ hpd hσ).congr_of_eventuallyEq hfy
  rw [← TauCeti.sectionLinearization_comp hpd hs,
    TauCeti.sectionLinearization_eq_symmL_comp (b := id ∘ p) hpd.continuousAt hy he hzero]
  exact congrArg (_ ∘L ·) hfy.mvfderiv_eq

/-- At a zero `p y` of a section `σ` of the associated bundle that is differentiable there, with
`p` differentiable at `y`, the linearization of `σ` after the differential of `p` at `y` is, as a
function, the derivative at `y` of the equivariant function of `σ` followed by the inverse of the
fibrewise linear equivalence of the chart through `y` at `p y`. -/
theorem coe_sectionLinearization_comp_mfderiv {y : E} (hpd : MDifferentiableAt I IB p y)
    {σ : ∀ x, (hp.associatedCore ρ).Fiber x}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(𝕜, F)) (fun x ↦ TotalSpace.mk' F x (σ x)) (p y))
    (hzero : σ (p y) = 0) :
    TauCeti.sectionLinearization (F := F) IB id σ (p y) ∘ mfderiv I IB p y =
      (((hp.associatedCore ρ).localTriv y).continuousLinearEquivAt 𝕜 (p y)
          (hp.mem_associatedCore_baseSet_self ρ y)).symm ∘
        mvfderiv I (hp.associatedSectionEquiv ρ σ : E → F) y := by
  have h := congrArg DFunLike.coe <| hp.sectionLinearization_comp_mfderiv ρ hpd hσ hzero
  rwa [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp,
    ← Trivialization.symm_continuousLinearEquivAt_eq' _
      (hp.mem_associatedCore_baseSet_self ρ y)] at h

/-- If `p` is a `C^n` local diffeomorphism at `y` with `n ≠ 0`, a section `σ` of the associated
bundle that vanishes at `p y` and is differentiable there has surjective linearization at `p y`
exactly when the derivative at `y` of its equivariant function is surjective. -/
theorem surjective_sectionLinearization_iff {n : ℕ∞ω} {y : E}
    (hpd : IsLocalDiffeomorphAt I IB n p y) (hn : n ≠ 0)
    {σ : ∀ x, (hp.associatedCore ρ).Fiber x}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(𝕜, F)) (fun x ↦ TotalSpace.mk' F x (σ x)) (p y))
    (hzero : σ (p y) = 0) :
    Function.Surjective (TauCeti.sectionLinearization (F := F) IB id σ (p y)) ↔
      Function.Surjective (mvfderiv I (hp.associatedSectionEquiv ρ σ : E → F) y) := by
  rw [← Function.Surjective.of_comp_iff _ (hpd.isInvertible_mfderiv hn).surjective,
    hp.coe_sectionLinearization_comp_mfderiv ρ (hpd.mdifferentiableAt hn) hσ hzero]
  exact Function.Surjective.of_comp_iff' (ContinuousLinearEquiv.bijective _) _

/-- If `p` is a `C^n` local diffeomorphism at `y` with `n ≠ 0`, a section `σ` of the associated
bundle that vanishes at `p y` and is differentiable there has injective linearization at `p y`
exactly when the derivative at `y` of its equivariant function is injective. -/
theorem injective_sectionLinearization_iff {n : ℕ∞ω} {y : E}
    (hpd : IsLocalDiffeomorphAt I IB n p y) (hn : n ≠ 0)
    {σ : ∀ x, (hp.associatedCore ρ).Fiber x}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(𝕜, F)) (fun x ↦ TotalSpace.mk' F x (σ x)) (p y))
    (hzero : σ (p y) = 0) :
    Function.Injective (TauCeti.sectionLinearization (F := F) IB id σ (p y)) ↔
      Function.Injective (mvfderiv I (hp.associatedSectionEquiv ρ σ : E → F) y) := by
  rw [← Function.Injective.of_comp_iff' _ (hpd.isInvertible_mfderiv hn).bijective,
    hp.coe_sectionLinearization_comp_mfderiv ρ (hpd.mdifferentiableAt hn) hσ hzero]
  exact Function.Injective.of_comp_iff (ContinuousLinearEquiv.injective _) _

end IsQuotientCoveringMap

end
