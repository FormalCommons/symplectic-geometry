/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Elements of `W^{1,p}` with a `C¹` value

An element `x = (ξ, ξ_s, ξ_t)` of the closure `TauCeti.StripSobolev.jetClosure p S` of the `Lᵖ`
jets of test sections of the strip `ℝ × [0, 1]` is an `Lᵖ` jet whose last two components are the
weak partial derivatives of the first on the open strip `ℝ × (0, 1)`. This file shows that when the
value `ξ` agrees almost everywhere on the strip with a `C¹` map `ζ₀ : ℝ × ℝ → V`, the whole jet of
`x` agrees almost everywhere with the classical jet `TauCeti.StripSobolev.jet ζ₀`, for every
`1 ≤ p ≤ ∞` and without any Sobolev embedding.

## Main results

* `TauCeti.StripSobolev.apply_ae_eq_fderiv_apply_of_fst_ae_eq`: the component of `x` recording the
  derivative in a coordinate direction `e` agrees almost everywhere on the strip with `∂ₑζ₀`.
* `TauCeti.StripSobolev.ae_eq_jet_of_fst_ae_eq`: for `x` in `W^{1,p}` of the strip with any
  boundary conditions, `x =ᵐ jet ζ₀` on the strip.
* `TauCeti.CylinderSobolev.ae_eq_jet_of_fst_ae_eq`: the same for `W^{1,p}` of the cylinder
  `ℝ × S¹`.

## Proof

Tau Ceti's `TauCeti.StripSobolev.hasWeakLineDerivOn_of_mem_jetClosure` says that the derivative
components of `x` are weak derivatives of `ξ` on the open strip for the strip measure, hence for
Lebesgue measure (`TauCeti.HasWeakLineDerivOn.of_restrict`), and they stay weak derivatives of `ζ₀`
since `ξ = ζ₀` almost everywhere there. The classical partial derivatives of `ζ₀` are weak
derivatives too (`TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt`), and weak derivatives agree almost
everywhere (`TauCeti.HasWeakLineDerivOn.ae_eq`). The boundary lines `t = 0` and `t = 1` are null
for the strip measure (`TauCeti.StripSobolev.ae_mem_openStrip`). Neither periodicity of `ζ₀` nor
any decay in `s` is used: the identification is local.

The argument is standard and follows no particular published source; weak derivatives and
Sobolev spaces on surfaces are treated in Appendix B.1 of [McDuffSalamon2012].

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012]
-/

public section

open MeasureTheory Set Filter

namespace TauCeti.StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {F₀ F₁ : Submodule ℝ V} {p : ENNReal} [Fact (1 ≤ p)]

/-- **The derivative components of an element of `W^{1,p}` with a `C¹` value.** Let
`x = (ξ, ξ_s, ξ_t)` lie in the closure of the `Lᵖ` jets of test sections of the strip, and let
`ζ₀` be a `C¹` map with `ξ = ζ₀` almost everywhere on the strip. For a coordinate direction `e`
and the component `P` of the jet recording the derivative in the direction `e`, `P x` agrees
almost everywhere on the strip with the classical partial derivative `∂ₑζ₀`. -/
theorem apply_ae_eq_fderiv_apply_of_fst_ae_eq {x : Lp (V × V × V) p stripMeasure}
    (hx : x ∈ jetClosure p (testSection F₀ F₁)) {ζ₀ : ℝ × ℝ → V} (hζ₀ : ContDiff ℝ 1 ζ₀)
    (hxζ₀ : ∀ᵐ z ∂stripMeasure, (x z).1 = ζ₀ z) {e : ℝ × ℝ} (he : e = (1, 0) ∨ e = (0, 1))
    {P : V × V × V →L[ℝ] V} (hP : ∀ (ξ : ℝ × ℝ → V) z, P (jet ξ z) = fderiv ℝ ξ z e) :
    ∀ᵐ z ∂stripMeasure, P (x z) = fderiv ℝ ζ₀ z e := by
  set Ω : TopologicalSpace.Opens (ℝ × ℝ) := ⟨univ ×ˢ Ioo 0 1, isOpen_univ.prod isOpen_Ioo⟩
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hΩ : MeasurableSet (Ω : Set (ℝ × ℝ)) := Ω.isOpen.measurableSet
  -- The derivative component of `x` is a weak derivative of `ζ₀` on the open strip.
  have hweak : HasWeakLineDerivOn volume Ω ζ₀ (fun z ↦ P (x z)) e :=
    ((hasWeakLineDerivOn_of_mem_jetClosure hx he hP).of_restrict
      (MeasurableSet.univ.prod measurableSet_Icc)
      (prod_mono subset_rfl Ioo_subset_Icc_self)).congr_ae
      (ae_restrict_openStrip_of_ae_stripMeasure hxζ₀)
  -- So is its classical partial derivative.
  have hclass : HasWeakLineDerivOn volume Ω ζ₀ (fun z ↦ fderiv ℝ ζ₀ z e) e :=
    hasWeakLineDerivOn_of_hasLineDerivAt (hζ₀.continuous.locallyIntegrable.locallyIntegrableOn _)
      (((hζ₀.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).locallyIntegrable.locallyIntegrableOn _)
      fun z _ ↦ ((hζ₀.differentiable one_ne_zero) z).hasFDerivAt.hasLineDerivAt e
  have hae := (ae_restrict_iff' hΩ).1 (hweak.ae_eq hclass)
  filter_upwards [ae_restrict_of_ae hae, ae_mem_openStrip] with z hz hzΩ using hz hzΩ

/-- **An element of `W^{1,p}` with a `C¹` value has the classical jet.** Let
`x = (ξ, ξ_s, ξ_t)` lie in the closure of the `Lᵖ` jets of test sections of the strip, for any
boundary conditions and any `1 ≤ p ≤ ∞`, and let `ζ₀` be a `C¹` map with `ξ = ζ₀` almost everywhere
on the strip. Then `x` agrees almost everywhere on the strip with the jet `(ζ₀, ∂ₛζ₀, ∂ₜζ₀)`. -/
theorem ae_eq_jet_of_fst_ae_eq {x : Lp (V × V × V) p stripMeasure}
    (hx : x ∈ jetClosure p (testSection F₀ F₁)) {ζ₀ : ℝ × ℝ → V} (hζ₀ : ContDiff ℝ 1 ζ₀)
    (hxζ₀ : ∀ᵐ z ∂stripMeasure, (x z).1 = ζ₀ z) :
    (x : ℝ × ℝ → V × V × V) =ᵐ[stripMeasure] jet ζ₀ := by
  have hs := apply_ae_eq_fderiv_apply_of_fst_ae_eq hx hζ₀ hxζ₀ (Or.inl rfl)
    (P := (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)))
    fun _ _ ↦ by simp [jet_apply]
  have ht := apply_ae_eq_fderiv_apply_of_fst_ae_eq hx hζ₀ hxζ₀ (Or.inr rfl)
    (P := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)))
    fun _ _ ↦ by simp [jet_apply]
  filter_upwards [hxζ₀, hs, ht] with z h₀ h₁ h₂
  rw [jet_apply]
  exact Prod.ext h₀ (Prod.ext (by simpa using h₁) (by simpa using h₂))

end TauCeti.StripSobolev

namespace TauCeti.CylinderSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {p : ENNReal} [Fact (1 ≤ p)]

/-- **An element of `W^{1,p}` of the cylinder with a `C¹` value has the classical jet.** Let
`x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}(ℝ × S¹, V)`, `1 ≤ p ≤ ∞`, and let `ζ₀` be a `C¹` map with `ξ = ζ₀`
almost everywhere on the strip `ℝ × [0, 1]`. Then `x` agrees almost everywhere on the strip with
the jet `(ζ₀, ∂ₛζ₀, ∂ₜζ₀)`. No periodicity of `ζ₀` is needed. -/
theorem ae_eq_jet_of_fst_ae_eq {x : Lp (V × V × V) p StripSobolev.stripMeasure}
    (hx : x ∈ W1p V p) {ζ₀ : ℝ × ℝ → V} (hζ₀ : ContDiff ℝ 1 ζ₀)
    (hxζ₀ : ∀ᵐ z ∂StripSobolev.stripMeasure, (x z).1 = ζ₀ z) :
    (x : ℝ × ℝ → V × V × V) =ᵐ[StripSobolev.stripMeasure] StripSobolev.jet ζ₀ :=
  StripSobolev.ae_eq_jet_of_fst_ae_eq (W1p_le_stripW1p V p hx) hζ₀ hxζ₀

end TauCeti.CylinderSobolev

end
