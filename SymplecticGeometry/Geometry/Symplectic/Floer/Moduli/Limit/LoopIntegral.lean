/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
import TauCeti.Geometry.Symplectic.Manifold.Energy
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Line integrals along the loops of a pseudoholomorphic cylinder

Fix almost complex structures `J_t` on `M`, for `t ∈ [0, 1]`, and a nondegenerate `ω`; let the
structures be tamed by `ω` and continuous in a chart at `p` over a compact set `K` of
chart coordinates. For a one-form `α`, continuous in the same chart over `K`, this file bounds the
line integral of `α` along a loop `t ↦ v (b, t)` of a `C¹` map `v : ℝ × ℝ → M` that solves
`∂ₛ v + J_t(v) ∂ₜ v = 0` on `{b} × [0, 1]` with values in `K`:

`|∫_{v(b, ·)} α| ≤ C √(∫₀¹ ω(∂ₛ v, ∂ₜ v)(b, t) dt)`,

with `C` depending only on `ω`, `J`, `α` and `K` (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_forall_abs_pathIntegral_le_mul_sqrt_integral_eval₂`).
The family `J_t` may depend on `t`; this is needed after untwisting a Floer cylinder by the
Hamiltonian flow (Tau Ceti's `Floer/Untwisting/`), where the Floer energy density becomes the area
density `ω(∂ₛ v, ∂ₜ v)`
(`TauCeti.SmoothTwoForm.IsSymplectic.floerEnergyDensity_timeDependentFlowOf`).

**The proof.** First, `exists_forall_abs_apply_le_mul_sqrt_eval₂` bounds a one-form by
the square root of the energy form: for structures `J z` with `z` in a compact parameter set `D`,
`|α(w)| ≤ C √(ω(w, J z w))` over `K`. By compactness, Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_mul_norm_sq_le_eval₂_le_mul_norm_sq`
gives `c > 0` with `c ‖ξ‖² ≤ ω(w, J z w)` for every tangent vector `w` at a point over `K` with
tangent coordinate `ξ`, and `α` read in the chart is bounded by some `B` on `K`, so
`|α(w)| ≤ B ‖ξ‖ ≤ B c^{-1/2} √(ω(w, J z w))`. For a solution, `∂ₜ v = J_t ∂ₛ v`, so
`ω(∂ₜ v, J_t ∂ₜ v) = ω(∂ₛ v, ∂ₜ v)`; taking `D = [0, 1]` and `w = ∂ₜ v` bounds the integrand
pointwise, and the Cauchy–Schwarz inequality on `[0, 1]`
(`TauCeti.integral_le_sqrt_mul_sqrt_integral_sq`) gives the bound.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 2.2 (the energy identity for tame almost complex structures)
-/

public section

open Set MeasureTheory Bundle
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}

/-- **A one-form is bounded by the square root of the energy form, uniformly on a compact set.**
Let the structures `J z`, for `z` in a compact set `D` of parameters, be tamed by `ω` at the points
with chart coordinate in a compact set `K`, and continuous on `D × K` when read in the chart at `p`,
and let `α` be a one-form whose chart expression is continuous on `K`. There is `C ≥ 0` such that
at every point `x` with chart coordinate in `K`, for every `z ∈ D` and every tangent vector `w`,
the energy form `ω_x(w, J z w)` is nonnegative and `|α_x(w)| ≤ C √(ω_x(w, J z w))`. -/
theorem exists_forall_abs_apply_le_mul_sqrt_eval₂ {P : Type*} [TopologicalSpace P]
    (hω : ω.IsNondegenerate) (p : M)
    {J : P → (x : M) → AlmostComplexStructure (TangentSpace I x)} {D : Set P} {K : Set E}
    (hD : IsCompact D) (hK : IsCompact K) (hKp : K ⊆ (extChartAt I p).target)
    (hJ : ContinuousOn (Floer.almostComplexInChartAt I p J) (D ×ˢ K))
    (hJt : ∀ z ∈ D, ∀ y ∈ K,
      (hω.symplecticFormAt ((extChartAt I p).symm y)).Tames (J z ((extChartAt I p).symm y)))
    {α : RoughForm I M ℝ 1} (hα : ContinuousOn (α.inChartAt p) K) :
    ∃ C ≥ 0, ∀ z ∈ D, ∀ x ∈ (extChartAt I p).source, extChartAt I p x ∈ K →
      ∀ w : TangentSpace I x, 0 ≤ SmoothBundleForm.eval₂ ω x w (J z x w) ∧
        |α x (fun _ ↦ w)| ≤ C * √(SmoothBundleForm.eval₂ ω x w (J z x w)) := by
  set e := extChartAt I p
  set T := trivializationAt E (TangentSpace I) p
  obtain ⟨c, hc, _C, hcb⟩ :=
    hω.exists_pos_forall_mul_norm_sq_le_eval₂_le_mul_norm_sq p hD hK hKp hJ hJt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hα
  refine ⟨max B 0 / √c, by positivity, fun z hz x hx hxK w ↦ ?_⟩
  have hxc : x ∈ (chartAt H p).source := by simpa only [e, extChartAt_source] using hx
  have hxT : x ∈ T.baseSet := by simpa only [T, TangentBundle.trivializationAt_baseSet] using hxc
  set ξ : E := T.continuousLinearMapAt ℝ x w
  have hw : T.symmL ℝ x ξ = w := T.symmL_continuousLinearMapAt hxT w
  have hsymmL : T.symmL ℝ x = tangentCoordChange I p x x :=
    TangentBundle.symmL_trivializationAt_eq_core hxc
  -- The pairing with `α` is the chart expression of `α` on the tangent coordinate.
  have hαξ : |α x (fun _ ↦ w)| ≤ max B 0 * ‖ξ‖ := by
    have h := α.inChartAt_chart_apply p hx (fun _ ↦ ξ)
    rw [← hsymmL] at h
    have hαw : α x (fun _ ↦ w) = α.inChartAt p (e x) (fun _ ↦ ξ) := by
      rw [h]
      congr 1
      exact funext fun _ ↦ hw.symm
    rw [← Real.norm_eq_abs, hαw]
    refine ((α.inChartAt p (e x)).le_opNorm _).trans ?_
    simp only [Finset.univ_unique, Finset.prod_singleton]
    exact mul_le_mul_of_nonneg_right ((hB _ hxK).trans (le_max_left _ _)) (norm_nonneg _)
  -- Taming bounds the tangent coordinate by the energy form.
  have hcξ : c * ‖ξ‖ ^ 2 ≤ SmoothBundleForm.eval₂ ω x w (J z x w) := by
    have h := (hcb z hz (e x) hxK ξ).1
    rwa [e.left_inv hx, hw] at h
  have hξ : ‖ξ‖ ≤ √(SmoothBundleForm.eval₂ ω x w (J z x w)) / √c := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 hc), ← Real.sqrt_sq (norm_nonneg ξ), ← Real.sqrt_mul' _ hc.le,
      mul_comm]
    exact Real.sqrt_le_sqrt hcξ
  refine ⟨(by positivity : 0 ≤ c * ‖ξ‖ ^ 2).trans hcξ, ?_⟩
  calc |α x (fun _ ↦ w)| ≤ max B 0 * ‖ξ‖ := hαξ
    _ ≤ max B 0 * (√(SmoothBundleForm.eval₂ ω x w (J z x w)) / √c) :=
      mul_le_mul_of_nonneg_left hξ (le_max_right _ _)
    _ = max B 0 / √c * √(SmoothBundleForm.eval₂ ω x w (J z x w)) := by ring

/-- **The line integral along a loop of a pseudoholomorphic cylinder is bounded by the square root
of the energy of the loop.** Let `ω` be a nondegenerate two-form, `K` a compact set of coordinates
of the chart at `p`, and `J_t`, `t ∈ [0, 1]`, almost complex structures tamed by `ω` over `K` and
continuous in the chart on `[0, 1] × K`. Let `α` be a one-form whose chart expression is continuous
on `K`, as every continuous form's is (`TauCeti.IsSmoothForm.continuousOn_inChartAt`). There is
`C ≥ 0` such that for every `C¹` map `v : ℝ × ℝ → M` and every `b` for which
`v (b, t)` lies over `K` and `∂ₛ v + J_t ∂ₜ v = 0` at `(b, t)`, for all `t ∈ [0, 1]`,

`|∫_{v(b, ·)} α| ≤ C √(∫₀¹ ω(∂ₛ v, ∂ₜ v)(b, t) dt)`. -/
theorem exists_forall_abs_pathIntegral_le_mul_sqrt_integral_eval₂ (hω : ω.IsNondegenerate)
    (p : M) {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {K : Set E}
    (hK : IsCompact K) (hKp : K ⊆ (extChartAt I p).target)
    (hJ : ContinuousOn (Floer.almostComplexInChartAt I p J) (Icc 0 1 ×ˢ K))
    (hJt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
      (hω.symplecticFormAt ((extChartAt I p).symm y)).Tames (J t ((extChartAt I p).symm y)))
    {α : RoughForm I M ℝ 1} (hα : ContinuousOn (α.inChartAt p) K) :
    ∃ C ≥ 0, ∀ ⦃v : ℝ × ℝ → M⦄ ⦃b : ℝ⦄, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v →
      (∀ t ∈ Icc (0 : ℝ) 1,
        v (b, t) ∈ (extChartAt I p).source ∧ extChartAt I p (v (b, t)) ∈ K) →
      (∀ t ∈ Icc (0 : ℝ) 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J t (v (b, t))) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v (b, t)).toLinearMap) →
      |pathIntegral α (fun t ↦ v (b, t)) 0 1| ≤
        C * √(∫ t in (0 : ℝ)..1, SmoothBundleForm.eval₂ ω (v (b, t))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I v (b, t) stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I v (b, t) stdComplexLineImag)) := by
  obtain ⟨C, hC, hpt⟩ :=
    exists_forall_abs_apply_le_mul_sqrt_eval₂ hω p isCompact_Icc hK hKp hJ hJt hα
  refine ⟨C, hC, fun v b hv hvK hvJ ↦ ?_⟩
  set f : ℝ → ℝ := fun t ↦ SmoothBundleForm.eval₂ ω (v (b, t))
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I v (b, t) stdComplexLineReal)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I v (b, t) stdComplexLineImag)
  have hfc : Continuous f :=
    (SmoothTwoForm.continuous_eval₂_mfderiv ω hv).comp (continuous_const.prodMk continuous_id)
  -- On the loop, `∂ₜ v = J_t ∂ₛ v`.
  have hJv : ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I v (b, t) stdComplexLineImag =
      J t (v (b, t)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v (b, t) stdComplexLineReal) :=
    fun t ht ↦ (hvJ t ht).apply_stdComplexLineImag
  -- Since `J_t² = -1`, the energy form at `∂ₜ v = J_t ∂ₛ v` is the area density `f`.
  have hE : ∀ t ∈ Icc (0 : ℝ) 1, SmoothBundleForm.eval₂ ω (v (b, t))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I v (b, t) stdComplexLineImag)
      (J t (v (b, t)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v (b, t) stdComplexLineImag)) = f t := by
    intro t ht
    rw [hJv t ht, (J t (v (b, t))).apply_apply, SmoothBundleForm.eval₂_neg_right,
      SmoothBundleForm.eval₂_swap, neg_neg]
    simp only [f, hJv t ht]
  -- Pointwise, the integrand is at most `C √f`.
  have hle : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖α (v (b, t)) fun _ ↦ Manifold.curveVelocity I (fun t ↦ v (b, t)) t‖ ≤ C * √(f t) := by
    intro t ht
    have hvt : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I v (b, t) := hv.mdifferentiableAt one_ne_zero
    have hvel : Manifold.curveVelocity I (fun t ↦ v (b, t)) t =
        mfderiv 𝓘(ℝ, ℝ × ℝ) I v (b, t) stdComplexLineImag := by
      rw [Manifold.curveVelocity_eq_mfderiv_snd (f := fun a s ↦ v (a, s)) hvt,
        stdComplexLineImag_eq]
    rw [hvel, Real.norm_eq_abs, ← hE t ht]
    exact (hpt t ht _ (hvK t ht).1 (hvK t ht).2 _).2
  have hf0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t := fun t ht ↦
    hE t ht ▸ (hpt t ht _ (hvK t ht).1 (hvK t ht).2 _).1
  -- Integrate, and apply the Cauchy–Schwarz inequality to `√f` on `[0, 1]`.
  have hsq : ∫ t in (0 : ℝ)..1, √(f t) ^ 2 = ∫ t in (0 : ℝ)..1, f t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      exact Real.sq_sqrt (hf0 t ht)
  have hCS := integral_le_sqrt_mul_sqrt_integral_sq zero_le_one
    (((hfc.sqrt).pow 2).intervalIntegrable 0 1)
  rw [hsq, sub_zero, Real.sqrt_one, one_mul] at hCS
  rw [pathIntegral_def, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun t ht ↦ hle t (Ioc_subset_Icc_self ht))
    ((continuous_const.mul hfc.sqrt).intervalIntegrable 0 1)).trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left hCS hC

end TauCeti.SmoothTwoForm.IsNondegenerate
