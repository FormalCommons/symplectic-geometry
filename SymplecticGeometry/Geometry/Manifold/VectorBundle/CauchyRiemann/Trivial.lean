/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Locality of `∂` and `∂̄` on functions, `∂̄` of a glued sum, and `∂̄` of a real function

For a smooth almost complex structure `j` on `M` and a function `f : M → F` into a complex normed
space, Tau Ceti's operators `j.delFunction f x` and `j.dbarFunction f x` are the `(1,0)`- and
`(0,1)`-parts of the differential `mvfderiv I f x`. Taking norms in Tau Ceti's
`dbarFunction_apply` gives `‖∂̄ f x v‖ = 2⁻¹ * ‖df_x v + i df_x (j v)‖`
(`TauCeti.SmoothAlmostComplexStructure.norm_dbarFunction_apply`). Since the differential at
`x` depends only on the germ of `f` at `x` (`Filter.EventuallyEq.mvfderiv_eq`), so do both
operators:

* `TauCeti.SmoothAlmostComplexStructure.dbarFunction_congr_of_eventuallyEq`,
* `TauCeti.SmoothAlmostComplexStructure.delFunction_congr_of_eventuallyEq`.

In particular, `∂̄ f` vanishes off the closed support of `f`
(`TauCeti.SmoothAlmostComplexStructure.dbarFunction_of_notMem_tsupport`).

Together with Tau Ceti's Leibniz rule `dbarFunction_smul`, locality computes `∂̄` of a sum
`∑ᵢ χᵢ Fᵢ` glued by real functions `χᵢ` whose sum is constant near `x`. Then `∑ᵢ ∂̄ χᵢ = 0` at `x`,
so for every `w : F`, `∂̄ (∑ᵢ χᵢ Fᵢ) = ∑ᵢ χᵢ ∂̄ Fᵢ + ∑ᵢ (∂̄ χᵢ) ⊗ (Fᵢ - w)` at `x`:

* `TauCeti.SmoothAlmostComplexStructure.dbarFunction_fun_sum`: `∂̄` of a finite sum;
* `TauCeti.SmoothAlmostComplexStructure.sum_dbarFunction_eq_zero`: the `∂̄` of functions whose
  sum is constant near `x` sum to zero at `x`;
* `TauCeti.SmoothAlmostComplexStructure.dbarFunction_fun_sum_smul`: the Leibniz rule for a
  finite sum of products by complex functions;
* `TauCeti.SmoothAlmostComplexStructure.dbarFunction_fun_sum_ofReal_smul`: the identity above;
* `TauCeti.SmoothAlmostComplexStructure.norm_dbarFunction_fun_sum_ofReal_smul_le`: the
  pointwise bound on its norm that follows.

For a real function `h` read as a complex one, the differential is that of `h` with values read
in `ℂ` (`mvfderiv_ofReal_comp_apply`, the manifold form of Tau Ceti's
`TauCeti.fderiv_ofReal_comp_apply`, whose proof it adapts), so
`∂̄h` sends `v` to `(dh(v) + i dh(j v)) / 2`. Its real and imaginary parts are `dh / 2` and
`dh ∘ j / 2`:

* `TauCeti.SmoothAlmostComplexStructure.dbarFunction_ofReal_apply`,
* `TauCeti.SmoothAlmostComplexStructure.reCLM_comp_dbarFunction_ofReal`,
* `TauCeti.SmoothAlmostComplexStructure.imCLM_comp_dbarFunction_ofReal`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix C.1.
-/

public section

open scoped Topology ContDiff Manifold

section OfReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The differential at `x` of a real function `h` read as a complex function is the
differential of `h` with values read in `ℂ`. Both sides vanish where `h` is not
differentiable. -/
theorem mvfderiv_ofReal_comp_apply (h : M → ℝ) (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ (h y : ℂ)) x v = mvfderiv I h x v := by
  by_cases hh : MDifferentiableAt I 𝓘(ℝ) h x
  · rw [show (fun y ↦ (h y : ℂ)) = Complex.ofRealCLM ∘ h from
        funext fun y ↦ (Complex.ofRealCLM_apply (h y)).symm,
      Complex.ofRealCLM.mvfderiv_comp_apply hh, Complex.ofRealCLM_apply]
  · have hh' : ¬MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ (h y : ℂ)) x := fun h' ↦
      hh (by simpa [Function.comp_def] using Complex.reCLM.mdifferentiableAt.comp x h')
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
      mfderiv_zero_of_not_mdifferentiableAt hh, mfderiv_zero_of_not_mdifferentiableAt hh',
      zero_apply, zero_apply]
    exact Complex.ofReal_zero.symm

end OfReal

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (j : SmoothAlmostComplexStructure I M)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {f g : M → F} {x : M}

/-- The norm of `∂̄ f x v` is half the norm of `df_x v + i df_x (j v)`. -/
theorem norm_dbarFunction_apply (v : TangentSpace I x) :
    ‖j.dbarFunction f x v‖ = 2⁻¹ * ‖mvfderiv I f x v + Complex.I • mvfderiv I f x (j x v)‖ := by
  rw [dbarFunction_apply, norm_smul, norm_inv, Real.norm_ofNat]

/-- `∂̄ f` at `x` depends only on the germ of `f` at `x`. -/
theorem dbarFunction_congr_of_eventuallyEq (h : f =ᶠ[𝓝 x] g) :
    j.dbarFunction f x = j.dbarFunction g x := by
  rw [dbarFunction_eq_zeroOnePart, dbarFunction_eq_zeroOnePart, h.mvfderiv_eq]

/-- `∂̄ f` vanishes at every point outside the closed support of `f`. -/
theorem dbarFunction_of_notMem_tsupport (h : x ∉ tsupport f) : j.dbarFunction f x = 0 := by
  rw [j.dbarFunction_congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 h),
    dbarFunction_zero]

/-- `∂ f` at `x` depends only on the germ of `f` at `x`. -/
theorem delFunction_congr_of_eventuallyEq (h : f =ᶠ[𝓝 x] g) :
    j.delFunction f x = j.delFunction g x := by
  rw [delFunction_eq_sub, delFunction_eq_sub, h.mvfderiv_eq,
    j.dbarFunction_congr_of_eventuallyEq h]

/-- `∂̄` of a finite sum of functions differentiable at `x` is the sum of their `∂̄` at `x`. -/
theorem dbarFunction_fun_sum {ι : Type*} {s : Finset ι} {f : ι → M → F}
    (hf : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ, F) (f i) x) :
    j.dbarFunction (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, j.dbarFunction (f i) x := by
  simp only [dbarFunction_eq_zeroOnePart, mvfderiv_fun_sum hf, zeroOnePart_sum]

/-- If finitely many functions differentiable at `x` have a sum that is constant near `x`, then
their `∂̄` at `x` sum to zero. -/
theorem sum_dbarFunction_eq_zero {ι : Type*} {s : Finset ι} {f : ι → M → F}
    (hf : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ, F) (f i) x) {c : F}
    (hsum : ∀ᶠ y in 𝓝 x, ∑ i ∈ s, f i y = c) :
    ∑ i ∈ s, j.dbarFunction (f i) x = 0 := by
  rw [← j.dbarFunction_fun_sum hf, j.dbarFunction_congr_of_eventuallyEq hsum,
    dbarFunction_const]

/-- The Leibniz rule for `∂̄` of a finite sum `∑ᵢ χᵢ Fᵢ` of products of complex functions `χᵢ`
and functions `Fᵢ`, all differentiable at `x`: at `x` it is
`∑ᵢ χᵢ ∂̄ Fᵢ + ∑ᵢ (∂̄ χᵢ) ⊗ Fᵢ`. -/
theorem dbarFunction_fun_sum_smul {ι : Type*} {s : Finset ι} {χ : ι → M → ℂ}
    {f : ι → M → F} (hχ : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ, ℂ) (χ i) x)
    (hf : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ, F) (f i) x) :
    j.dbarFunction (fun y ↦ ∑ i ∈ s, χ i y • f i y) x =
      ∑ i ∈ s, χ i x • j.dbarFunction (f i) x +
        ∑ i ∈ s, (j.dbarFunction (χ i) x).smulRight (f i x) := by
  rw [j.dbarFunction_fun_sum fun i hi ↦ (hχ i hi).fun_smul_algebra (hf i hi),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ j.dbarFunction_smul (hχ i hi) (hf i hi)

/-- `∂̄` of a sum `∑ᵢ χᵢ Fᵢ` glued by real functions `χᵢ` whose sum is constant near `x`, all
functions being differentiable at `x`: for every `w : F`, at `x` it is
`∑ᵢ χᵢ ∂̄ Fᵢ + ∑ᵢ (∂̄ χᵢ) ⊗ (Fᵢ - w)`. -/
theorem dbarFunction_fun_sum_ofReal_smul {ι : Type*} {s : Finset ι} {χ : ι → M → ℝ}
    {f : ι → M → F} (hχ : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ, ℝ) (χ i) x)
    (hf : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ, F) (f i) x) {c : ℝ}
    (hsum : ∀ᶠ y in 𝓝 x, ∑ i ∈ s, χ i y = c) (w : F) :
    j.dbarFunction (fun y ↦ ∑ i ∈ s, (χ i y : ℂ) • f i y) x =
      ∑ i ∈ s, (χ i x : ℂ) • j.dbarFunction (f i) x +
        ∑ i ∈ s, (j.dbarFunction (fun y ↦ (χ i y : ℂ)) x).smulRight (f i x - w) := by
  have hχℂ : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ (χ i y : ℂ)) x := fun i hi ↦
    Complex.ofRealCLM.differentiableAt.comp_mdifferentiableAt (hχ i hi)
  have hzero := j.sum_dbarFunction_eq_zero hχℂ (c := (c : ℂ)) <| by
    filter_upwards [hsum] with y hy
    rw [← hy, Complex.ofReal_sum]
  rw [j.dbarFunction_fun_sum_smul hχℂ hf, add_right_inj]
  ext v
  have hv := congr($hzero v)
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, zero_apply] at hv ⊢
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hv, zero_smul, sub_zero]

/-- A pointwise bound on `∂̄` of a sum `∑ᵢ χᵢ Fᵢ` glued by real functions `χᵢ` whose sum is
constant near `x`, all functions being differentiable at `x`: for every `w : F` and tangent
vector `v` at `x`,
`‖∂̄ (∑ᵢ χᵢ Fᵢ) v‖ ≤ ∑ᵢ |χᵢ x| ‖∂̄ Fᵢ v‖ + ∑ᵢ ‖∂̄ χᵢ v‖ ‖Fᵢ x - w‖`. -/
theorem norm_dbarFunction_fun_sum_ofReal_smul_le {ι : Type*} {s : Finset ι} {χ : ι → M → ℝ}
    {f : ι → M → F} (hχ : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ, ℝ) (χ i) x)
    (hf : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ, F) (f i) x) {c : ℝ}
    (hsum : ∀ᶠ y in 𝓝 x, ∑ i ∈ s, χ i y = c) (w : F) (v : TangentSpace I x) :
    ‖j.dbarFunction (fun y ↦ ∑ i ∈ s, (χ i y : ℂ) • f i y) x v‖ ≤
      ∑ i ∈ s, |χ i x| * ‖j.dbarFunction (f i) x v‖ +
        ∑ i ∈ s, ‖j.dbarFunction (fun y ↦ (χ i y : ℂ)) x v‖ * ‖f i x - w‖ := by
  rw [j.dbarFunction_fun_sum_ofReal_smul hχ hf hsum w]
  simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_) <;>
    simp [norm_smul]

section OfReal

/-- For a real function `h`, read as a complex function, `∂̄h` at `x`
sends `v` to `(dh(v) + i dh(j v)) / 2`. -/
theorem dbarFunction_ofReal_apply (h : M → ℝ) (x : M) (v : TangentSpace I x) :
    j.dbarFunction (fun y ↦ (h y : ℂ)) x v =
      (2⁻¹ : ℝ) • ((mvfderiv I h x v : ℂ) + Complex.I * mvfderiv I h x (j x v)) := by
  rw [dbarFunction_apply, mvfderiv_ofReal_comp_apply, mvfderiv_ofReal_comp_apply, smul_eq_mul]

/-- For a real function `h`, read as a complex function, the real part of
`∂̄h` at `x` is `dh / 2`. -/
theorem reCLM_comp_dbarFunction_ofReal (h : M → ℝ) (x : M) :
    Complex.reCLM.comp (j.dbarFunction (fun y ↦ (h y : ℂ)) x) = (2⁻¹ : ℝ) • mvfderiv I h x := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, j.dbarFunction_ofReal_apply, Complex.reCLM_apply,
    Complex.real_smul, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, smul_apply, smul_eq_mul]
  ring

/-- For a real function `h`, read as a complex function, the imaginary
part of `∂̄h` at `x` is `dh ∘ j / 2`. -/
theorem imCLM_comp_dbarFunction_ofReal (h : M → ℝ) (x : M) :
    Complex.imCLM.comp (j.dbarFunction (fun y ↦ (h y : ℂ)) x) =
      (2⁻¹ : ℝ) • (mvfderiv I h x).comp (j.toEndomorphism x) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, j.dbarFunction_ofReal_apply, Complex.imCLM_apply,
    Complex.real_smul, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, smul_apply, smul_eq_mul]
  ring

end OfReal

end TauCeti.SmoothAlmostComplexStructure

end
