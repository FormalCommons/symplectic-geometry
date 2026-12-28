/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Linearization
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Chart

/-!
# The vertical linearization at a zero is the linearized Cauchy–Riemann operator

Let `u` be a smooth family of maps from the normalization `Σ i, C i` of a nodal curve to `M`
(`SymplecticGeometry.StableMap.IsSmoothFamily`), and let `f : C i → M` be a smooth map that
agrees with `u 0` on the component `C i`, such as its restriction
`SymplecticGeometry.StableMap.componentMap (hu.contMDiff_apply 0) i`. At a point `x` of `C i`
where `∂bar_J (u 0)` vanishes, the derivative at `t = 0` of `∂bar_J (u t)` at `⟨i, x⟩`
(`SymplecticGeometry.StableMap.sectionDeriv`) is Tau Ceti's linearized operator of `f`, applied
to the variation `∂_t u t` at `t = 0` along `C i`, read as a section `ξ` of the pullback of `TM`
along `f`:

* `sectionDeriv_delbar_eq_normalizedManifoldCauchyRiemannLinearization`: with `ξ` a section of
  the real bundle `f *ᵖ TM`, it is Tau Ceti's
  `TauCeti.normalizedManifoldCauchyRiemannLinearization` of `f` in the direction of `ξ`;
* `sectionDeriv_delbar_eq_fiberEquiv_linearizedCauchyRiemannOperator`: with `ξ` a section of the
  complex bundle `f^*(TM, J)`, it is Tau Ceti's operator `D_f ξ`
  (`TauCeti.linearizedCauchyRiemannOperator`), read in `f *ᵖ TM` through `fiberEquiv`;
* `linearization_zero_eq_fiberEquiv_linearizedCauchyRiemannOperator`: the same for the vertical
  linearization `SymplecticGeometry.StableMap.linearization` of the thickened operator with the
  zero perturbation term.

`deriv_extChartAt_eventuallyEq_sectionCoord_comp_extChartAt_symm` states the step shared with
`SymplecticGeometry.Geometry.Symplectic.StableMap.InhomogeneousLinearizedOperator`: near the
chart centre, the chart reading of the variation is the coordinate reading of `ξ`.

The map `f` is any smooth map with `f y = u 0 ⟨i, y⟩` for every `y`, not the restriction
itself, so that every smooth family through `u 0` meets the same operator `D_f`: the bundle
`f *ᵖ TM`, and so the type of `ξ`, would otherwise depend on the family and on its proof of
smoothness. Likewise `ξ` is given with the hypothesis that its value at each `y` is the
variation at `⟨i, y⟩`, which holds by `rfl` for the variation itself when `f` is the
restriction. This form is more general, and avoids terms where a fibre of `f *ᵖ TM` is a fibre
of `TM` only after unfolding `Bundle.Pullback`, which `rw` and `simp` handle badly.

The proof compares two chart readings. The library's
`SymplecticGeometry.StableMap.sectionDeriv_delbar_eq_normalizedCauchyRiemannLinearization` reads
the derivative as Tau Ceti's coordinate linearization
`TauCeti.normalizedCauchyRiemannLinearization` of `f` in the extended charts at `x` and at
`f x`, in the direction of `w ↦ ∂_t (φ ∘ u t ∘ ψ⁻¹) w` at `t = 0`. Tau Ceti's operator is the
same coordinate linearization, in the direction of the coordinates of `ξ` in the tangent
trivialization at `f x`. Near the chart centre the two directions agree, since that
trivialization is the derivative of the chart
(`TangentBundle.continuousLinearMapAt_trivializationAt`),
and the coordinate linearization depends only on the germ of its direction.

When `u 0` is pseudoholomorphic on `C i`
(`SymplecticGeometry.StableMap.forall_delbar_mk_eq_zero_iff`), this holds at every point of
`C i`: the vertical linearization along `C i` is the operator `D_u` of McDuff and Salamon,
for which Tau Ceti proves that it is a real Cauchy–Riemann operator
(`TauCeti.isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator`).

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Proposition 3.1.1.
-/

public section

open Bundle Filter Set
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace StableMap

open TauCeti

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M]
  {ι : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
  {u : ℝ → (Σ i, C i) → M}

variable [IsManifold I ∞ M] [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)]

/-- **The chart reading of the variation is the coordinate reading of `ξ`.** Let `u` be a smooth
family, `f` a smooth map that agrees with `u 0` on the component `C i`, and `ξ` a section of
`f *ᵖ TM` whose value at each `y` is the variation `∂_t u t` at `⟨i, y⟩` at `t = 0`. Near the
chart image of `x`, the reading `w ↦ ∂_t (φ ∘ u t ∘ ψ⁻¹) w` at `t = 0` of the variation, in the
extended charts `ψ` of `C i` at `x` and `φ` of `M` at `u 0 ⟨i, x⟩`, is the coordinate reading of
`ξ` in the tangent trivialization at `u 0 ⟨i, x⟩`, composed with `ψ⁻¹`. -/
theorem deriv_extChartAt_eventuallyEq_sectionCoord_comp_extChartAt_symm
    (hu : IsSmoothFamily I u) {i : ι} (x : C i) {f : C^∞⟮𝓘(ℝ, ℂ), C i; I, M⟯}
    (hf : ∀ y, f y = u 0 ⟨i, y⟩) {ξ : ∀ y, ((f : C i → M) *ᵖ (TangentSpace I)) y}
    (hξ : ∀ y, ξ y = variation I u ⟨i, y⟩) :
    (fun w ↦ deriv (fun t ↦
        extChartAt I (u 0 ⟨i, x⟩) (u t ⟨i, (extChartAt 𝓘(ℝ, ℂ) x).symm w⟩)) 0) =ᶠ[
        𝓝 (extChartAt 𝓘(ℝ, ℂ) x x)]
      Manifold.sectionCoord ℝ (F := E') (V := TangentSpace I) f ξ
        (u 0 ⟨i, x⟩) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm := by
  set ψ := extChartAt 𝓘(ℝ, ℂ) x
  have hψ : Tendsto ψ.symm (𝓝 (ψ x)) (𝓝 x) := by
    simpa only [ψ, extChartAt_to_inv] using
      (continuousAt_extChartAt_symm (I := 𝓘(ℝ, ℂ)) x).tendsto
  have hu2 := hu.contMDiffAt (n := 2) i (0, x)
  -- Near `x`, `f` stays in the chart of `M` at `f x = u 0 ⟨i, x⟩`.
  have hsrc : ∀ᶠ y in 𝓝 x, f y ∈ (chartAt H' (u 0 ⟨i, x⟩)).source :=
    f.contMDiff.continuous.continuousAt.preimage_mem_nhds (hf x ▸ chart_source_mem_nhds H' _)
  -- The tangent trivialization at `u 0 ⟨i, x⟩` is the derivative of the chart there.
  filter_upwards [hψ.eventually (ContMDiffAt.eventually_deriv_extChartAt_apply_eq
    (f := fun t y ↦ u t ⟨i, y⟩) (hu2.of_le one_le_two) (mem_extChartAt_source _)),
    hψ.eventually hsrc] with w h1 h2
  refine h1.trans ?_
  rw [← Manifold.curveVelocity_apply, ← variation_apply, ← hξ]
  -- The coordinate reading of `ξ` is its image under the trivialization at `u 0 ⟨i, x⟩`.
  have hc := DFunLike.congr_fun (TangentBundle.continuousLinearMapAt_trivializationAt (𝕜 := ℝ)
    (I := I) (x₀ := u 0 ⟨i, x⟩) h2) (ξ (ψ.symm w))
  rw [Function.comp_apply, ← hf (ψ.symm w)]
  exact ((Manifold.sectionCoord_apply (𝕜 := ℝ) (F := E') (V := TangentSpace I)
    f ξ (u 0 ⟨i, x⟩) (ψ.symm w)).trans hc).symm

/-- **The derivative of `∂bar_J` at a zero is Tau Ceti's linearization.** Let `u` be a smooth
family, `f` a smooth map that agrees with `u 0` on the component `C i`, and `ξ` the section of
`f *ᵖ TM` given by the variation `∂_t u t` at `t = 0` along `C i`. At a point `x` of `C i` where
`∂bar_J (u 0)` vanishes, the derivative at `t = 0` of `∂bar_J (u t)` at `⟨i, x⟩` is Tau Ceti's
normalized linearization of `f` in the direction of `ξ` at `x`. -/
theorem sectionDeriv_delbar_eq_normalizedManifoldCauchyRiemannLinearization [I.Boundaryless]
    (J : SmoothAlmostComplexStructure I M) (hu : IsSmoothFamily I u) {i : ι} {x : C i}
    (h0 : delbar J (u 0) ⟨i, x⟩ = 0) {f : C^∞⟮𝓘(ℝ, ℂ), C i; I, M⟯}
    (hf : ∀ y, f y = u 0 ⟨i, y⟩) {ξ : ∀ y, ((f : C i → M) *ᵖ (TangentSpace I)) y}
    (hξ : ∀ y, ξ y = variation I u ⟨i, y⟩) :
    sectionDeriv u (fun t z ↦ delbar J (u t) z) ⟨i, x⟩ =
      normalizedManifoldCauchyRiemannLinearization f J ξ x := by
  have hj : (ContinuousLinearMap.lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ) =
      Complex.I • ContinuousLinearMap.id ℝ ℂ := by
    ext v
    simp
  have hw : writtenInExtChartAt 𝓘(ℝ, ℂ) I x f =
      writtenInExtChartAt 𝓘(ℝ, ℂ) I x fun y ↦ u 0 ⟨i, y⟩ := by
    rw [funext hf]
  rw [sectionDeriv_delbar_eq_normalizedCauchyRiemannLinearization J (hu.contMDiffAt i (0, x)) h0,
    normalizedManifoldCauchyRiemannLinearization_def,
    (deriv_extChartAt_eventuallyEq_sectionCoord_comp_extChartAt_symm hu x hf hξ
      ).normalizedCauchyRiemannLinearization_eq (Filter.EventuallyEq.of_eq hw.symm), hj, hf x]

/-- **The vertical linearization at a zero is Tau Ceti's linearized operator.** Let `u` be a
smooth family, `f` a smooth map that agrees with `u 0` on the component `C i`, and `ξ` the
section of the complex bundle `f^*(TM, J)` given by the variation `∂_t u t` at `t = 0` along
`C i`. At a point `x` of `C i` where `∂bar_J (u 0)` vanishes, the derivative at `t = 0` of
`∂bar_J (u t)` at `⟨i, x⟩` is the linearized Cauchy–Riemann operator `D_f ξ` at `x`, read in
`f *ᵖ TM` through `fiberEquiv`.

This is the operator `D_u` of McDuff–Salamon, Proposition 3.1.1, at one point, with Tau Ceti's
chart formula for `D_f`. Where `u 0` is pseudoholomorphic on `C i`
(`SymplecticGeometry.StableMap.forall_delbar_mk_eq_zero_iff`), it holds at every point of
`C i`. -/
theorem sectionDeriv_delbar_eq_fiberEquiv_linearizedCauchyRiemannOperator [I.Boundaryless]
    [FiniteDimensional ℝ E'] (J : SmoothAlmostComplexStructure I M) (hu : IsSmoothFamily I u)
    {i : ι} {x : C i} (h0 : delbar J (u 0) ⟨i, x⟩ = 0)
    {f : C^∞⟮𝓘(ℝ, ℂ), C i; I, M⟯} (hf : ∀ y, f y = u 0 ⟨i, y⟩)
    {ξ : ∀ y, (J.pullbackComplexStructure f).Fiber y}
    (hξ : ∀ y, (J.pullbackComplexStructure f).fiberEquiv y (ξ y) =
      variation I u ⟨i, y⟩) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    sectionDeriv u (fun t z ↦ delbar J (u t) z) ⟨i, x⟩ v =
      (J.pullbackComplexStructure f).fiberEquiv x
        (linearizedCauchyRiemannOperator f J ξ x v) := by
  rw [fiberEquiv_linearizedCauchyRiemannOperator_apply]
  exact DFunLike.congr_fun
    (sectionDeriv_delbar_eq_normalizedManifoldCauchyRiemannLinearization J hu h0 hf hξ) v

/-- **The vertical linearization of the unperturbed operator at a zero.** With the zero
perturbation term, and for any parameter family `e`, the vertical linearization along a smooth
family `u` at a point `⟨i, x⟩` where `∂bar_J (u 0)` vanishes is the linearized Cauchy–Riemann
operator `D_f ξ` at `x`, read in `f *ᵖ TM` through `fiberEquiv`, for `f` a smooth map that agrees
with `u 0` on `C i` and `ξ` the section of `f^*(TM, J)` given by the variation `∂_t u t` at
`t = 0` along `C i`. -/
theorem linearization_zero_eq_fiberEquiv_linearizedCauchyRiemannOperator [I.Boundaryless]
    [FiniteDimensional ℝ E'] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : SmoothAlmostComplexStructure I M} (hu : IsSmoothFamily I u) (e : ℝ → E) {i : ι}
    {x : C i} (h0 : delbar J (u 0) ⟨i, x⟩ = 0)
    {f : C^∞⟮𝓘(ℝ, ℂ), C i; I, M⟯} (hf : ∀ y, f y = u 0 ⟨i, y⟩)
    {ξ : ∀ y, (J.pullbackComplexStructure f).Fiber y}
    (hξ : ∀ y, (J.pullbackComplexStructure f).fiberEquiv y (ξ y) =
      variation I u ⟨i, y⟩) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    linearization (0 : Perturbation C E J) u e ⟨i, x⟩ v =
      (J.pullbackComplexStructure f).fiberEquiv x
        (linearizedCauchyRiemannOperator f J ξ x v) := by
  rw [← sectionDeriv_delbar_eq_fiberEquiv_linearizedCauchyRiemannOperator J hu h0 hf hξ,
    linearization_def]
  simp only [Perturbation.toFun_zero, zero_apply, add_zero]

end StableMap

end SymplecticGeometry

end
