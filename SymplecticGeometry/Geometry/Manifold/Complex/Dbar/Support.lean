/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Weak
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.MeasureTheory.Function.L2Space
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.AdjointCutoff.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.DomainCutoff
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.MeasureTheory.Measure.LocallyNull
import SymplecticGeometry.Geometry.Manifold.ContMDiff.OfReal

/-!
# The adjoint of the weak `∂̄` and the weak `∂̄` on `(0,1)`-forms do not enlarge supports

Let `M` be a complex manifold with a continuous Riemannian metric and its volume `μ`, `Ω ⊆ M`
open, `ψ₁`, `ψ₂`, `ψ₃` weights continuous on `Ω`, `T = SymplecticGeometry.weakDbar E Ω ψ₁ ψ₂`
the weak `∂̄` on functions, with Hilbert adjoint `T†`, and
`S = SymplecticGeometry.weakDbarOne E Ω ψ₂ ψ₃` the weak `∂̄` on `(0,1)`-forms. Let `U ⊆ M` be
open and `F` a square-integrable `(0,1)`-form of weight `ψ₂` that vanishes almost everywhere on
`U`. Then `T† F`, if `F` is in the domain of `T†`, and `S F`, if `F` is in the domain of `S`,
vanish almost everywhere on `U`: both operators are local. Taking for `U` the complement of a
closed set `K`, the two operators send forms that vanish off `K` to forms that vanish off `K`.

The proof follows Hörmander's use of cut-offs in §4.1. Let `L ⊆ U ∩ Ω` be compact, and take a
smooth real cut-off `η` equal to `1` near `L`, whose support is a compact subset of `U ∩ Ω`
(`IsCompact.exists_contMDiff_one_nhds_tsupport_subset`). Then `η F = 0` almost everywhere, and
`∂̄η` vanishes off `U`, where `F` lives. The cut-off formulas
`SymplecticGeometry.adjoint_weakDbar_apply_of_ae_eq_smul` (`Dbar/AdjointCutoff/Basic.lean`) and
`SymplecticGeometry.weakDbarOne_apply_of_ae_eq_smul` (`Dbar/DomainCutoff.lean`), applied to the
class `0` of `η F`, give `η T† F = 0` and `η S F = 0` almost everywhere, since their error terms
pair `∂̄η` with `F`. So both vanish almost everywhere on `L`. As `M` is locally compact and
second countable, Tau Ceti's `TauCeti.ae_notMem_imp_of_forall_isCompact` turns this into the
statement on `U ∩ Ω`.

## Main results

* `SymplecticGeometry.adjoint_weakDbar_ae_eq_zero_of_ae_eq_zero`: `T† F` vanishes almost
  everywhere on `U`.
* `SymplecticGeometry.weakDbarOne_ae_eq_zero_of_ae_eq_zero`: `S F` vanishes almost everywhere
  on `U`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapter IV, §4.1.
-/

public section

noncomputable section

open Bundle ComplexConjugate MeasureTheory Set Filter TauCeti
open scoped ContDiff Manifold InnerProductSpace Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {Ω : Set M}
  {ψ₁ ψ₂ ψ₃ : M → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The common step of `adjoint_weakDbar_ae_eq_zero_of_ae_eq_zero` and
`weakDbarOne_ae_eq_zero_of_ae_eq_zero`. Let `U` be open and `F` a `(0,1)`-form of weight `ψ₂`
vanishing almost everywhere on `U`. Suppose that, for every real-valued `η : M → ℂ` smooth on
`Ω`, with `|η| ≤ 1` on `Ω` and with support a compact subset of `U ∩ Ω`, a property `p` holds
almost everywhere, for the weight `ψ`, where `η = 1`; in proving this one may use that the class
`0` represents `η F` and that `F` vanishes almost everywhere on `U` for the weight `ψ`. Then
`p` holds almost everywhere on `U` for the weight `ψ`. -/
private theorem ae_imp_of_forall_cutoff (hΩ : IsOpen Ω) (hψ₂ : ContinuousOn ψ₂ Ω) {ψ : M → ℝ}
    (hψ : ContinuousOn ψ Ω) {U : Set M} (hU : IsOpen U)
    {F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂)}
    (hFU : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂, x ∈ U → F.val x = 0)
    {p : M → Prop}
    (h : ∀ η : M → ℂ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ η Ω → (∀ y ∈ Ω, ‖η y‖ ≤ 1) →
      (fun y ↦ conj (η y)) = η → IsCompact (tsupport η) → tsupport η ⊆ U ∩ Ω →
      (∀ᵐ y ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂,
        (0 : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
          ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂)).val y = η y • F.val y) →
      (∀ᵐ y ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ, y ∈ U → F.val y = 0) →
      ∀ᵐ y ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ, η y = 1 → p y) :
    ∀ᵐ y ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ, y ∈ U → p y := by
  have : FiniteDimensional ℝ E := .complexToReal E
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hFU' := (ae_weightedRestrict_iff (hψ.aemeasurable hΩ.measurableSet)).2
    ((ae_weightedRestrict_iff (hψ₂.aemeasurable hΩ.measurableSet)).1 hFU)
  have hp : ∀ L, IsCompact L → Disjoint L (U ∩ Ω)ᶜ →
      ∀ᵐ y ∂((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ).restrict L, p y := by
    intro L hL hLs
    obtain ⟨σ, hσ, hσ1, hσc, hσU, hσI⟩ := hL.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, E)
      (hU.inter hΩ) (subset_compl_iff_disjoint_right.2 hLs |>.trans (compl_compl _).subset)
    set η : M → ℂ := fun y ↦ (σ y : ℂ)
    have hts : tsupport η = tsupport σ := by
      simp only [tsupport, Function.support, η, ne_eq, Complex.ofReal_eq_zero]
    have hv : ∀ᵐ y ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂,
        (0 : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
          ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂)).val y = η y • F.val y := by
      filter_upwards [hFU, ComplexL2Form.coeFn_zero 𝓘(ℝ, E) M (0 + 1) _] with y hy h0
      rw [ZeroMemClass.coe_zero, h0]
      by_cases hyU : y ∈ U
      · rw [hy hyU, smul_zero]
      · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hyU (hσU (hts ▸ h)).1, zero_smul]
    have hp := h η hσ.ofReal.contMDiffOn
      (fun y _ ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (hσI y).1]; exact (hσI y).2)
      (funext fun y ↦ Complex.conj_ofReal _) (hts ▸ hσc) (hts ▸ hσU) hv hFU'
    filter_upwards [ae_restrict_of_ae hp, ae_restrict_mem hL.measurableSet] with y hy hyL
    exact hy (by simp [η, hσ1.self_of_nhdsSet y hyL])
  filter_upwards [ae_notMem_imp_of_forall_isCompact (hU.inter hΩ).isClosed_compl hp,
    ae_weightedRestrict_mem hΩ.measurableSet] with y hy hyΩ hyU
  exact hy fun h ↦ h ⟨hyU, hyΩ⟩

/-- **The adjoint of the weak `∂̄` is local.** Let `Ω` and `U` be open and `ψ₁`, `ψ₂` weights
continuous on `Ω`. If `F` is in the domain of the Hilbert adjoint `T†` of
`T = weakDbar E Ω ψ₁ ψ₂` and vanishes almost everywhere on `U`, then so does `T† F`. -/
theorem adjoint_weakDbar_ae_eq_zero_of_ae_eq_zero (hΩ : IsOpen Ω) (hψ₁ : ContinuousOn ψ₁ Ω)
    (hψ₂ : ContinuousOn ψ₂ Ω) {U : Set M} (hU : IsOpen U)
    {F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂)}
    (hF : F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain)
    (hFU : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂, x ∈ U → F.val x = 0) :
    ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₁, x ∈ U →
      (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hF⟩ :
        Lp ℂ 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₁)) x = 0 := by
  refine ae_imp_of_forall_cutoff hΩ hψ₂ hψ₁ hU hFU fun η hη hηB hηc hηK hηU hv hFU' ↦ ?_
  obtain ⟨C, hC⟩ := exists_norm_dbarRoughForm_sq_mul_exp_le hΩ hψ₁ hψ₂ hη hηK
    (hηU.trans inter_subset_right)
  have key := adjoint_weakDbar_apply_of_ae_eq_smul hΩ hψ₁ hψ₂ hη hηB (C := C)
    (by rw [hηc]; exact hC) hF hv (Submodule.zero_mem _)
  filter_upwards [key, hFU', Lp.coeFn_zero ℂ 2 (Measure.weightedRestrict _ Ω ψ₁)]
    with y hy hyF h0 hy1
  rw [(Submodule.mk_eq_zero _ _).2 rfl, LinearPMap.map_zero, h0, Pi.zero_apply, hy1, one_mul,
    eq_comm, sub_eq_zero, hηc] at hy
  rw [hy]
  by_cases hyU : y ∈ U
  · rw [hyF hyU, inner_zero_right, mul_zero]
  · rw [SmoothAlmostComplexStructure.dbarRoughForm_of_notMem_tsupport _
      fun h ↦ hyU (hηU h).1, map_zero, inner_zero_left, mul_zero]

/-- **The weak `∂̄` on `(0,1)`-forms is local.** Let `Ω` and `U` be open and `ψ₂`, `ψ₃` weights
continuous on `Ω`. If `f` is in the domain of `S = weakDbarOne E Ω ψ₂ ψ₃` and vanishes almost
everywhere on `U`, then so does `S f`. -/
theorem weakDbarOne_ae_eq_zero_of_ae_eq_zero (hΩ : IsOpen Ω) (hψ₂ : ContinuousOn ψ₂ Ω)
    (hψ₃ : ContinuousOn ψ₃ Ω) {U : Set M} (hU : IsOpen U)
    {f : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂)}
    (hf : f ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain)
    (hfU : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂, x ∈ U → f.val x = 0) :
    ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₃, x ∈ U →
      (weakDbarOne E Ω ψ₂ ψ₃ ⟨f, hf⟩).val x = 0 := by
  refine ae_imp_of_forall_cutoff hΩ hψ₂ hψ₃ hU hfU fun η hη hηB _ hηK hηU hv hfU' ↦ ?_
  obtain ⟨C, hC⟩ := exists_norm_dbarRoughForm_sq_mul_exp_le hΩ hψ₂ hψ₃ hη hηK
    (hηU.trans inter_subset_right)
  have key := weakDbarOne_apply_of_ae_eq_smul hΩ (hψ₂.aemeasurable hΩ.measurableSet)
    (hψ₃.aemeasurable hΩ.measurableSet) hη hηB hC hf hv (Submodule.zero_mem _)
  filter_upwards [key, hfU', ComplexL2Form.coeFn_zero 𝓘(ℝ, E) M (0 + 2) _] with y hy hyf h0 hy1
  rw [← (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) y).symm.map_eq_zero_iff]
  rw [(Submodule.mk_eq_zero _ _).2 rfl, LinearPMap.map_zero, ZeroMemClass.coe_zero, h0, map_zero,
    hy1, one_smul, eq_comm, add_eq_zero_iff_eq_neg, RoughForm.wedgeWith_apply'] at hy
  rw [hy, neg_eq_zero]
  by_cases hyU : y ∈ U
  · rw [hyf hyU, map_zero, ContinuousAlternatingMap.pairedWedge_zero_right]
  · rw [SmoothAlmostComplexStructure.dbarRoughForm_of_notMem_tsupport _
      fun h ↦ hyU (hηU h).1, ContinuousAlternatingMap.pairedWedge_zero_left]

end SymplecticGeometry

end
