/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMap
public import SymplecticGeometry.Geometry.Manifold.Flow.LevelCrossing
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import SymplecticGeometry.Geometry.Manifold.Flow.Basic
import SymplecticGeometry.Geometry.Manifold.Flow.LevelFlowOut

/-!
# Extending a function off a level crossed upwards, with small derivative along the field

Let `v` be a complete smooth vector field on a boundaryless manifold `M`, with flow `Φ`, and let
`O` be an open set invariant under `Φ` in which the level `{G = 0}` of a smooth function `G` is
crossed upwards by `v` (`dG (v) > 0` there). A smooth function `f` whose support meets the level
in a compact subset of `O` can then be replaced by a smooth function `g` that agrees with `f` on
the level inside `O`, whose derivative along `v` is everywhere smaller than a given `ε > 0`, and
that vanishes on each invariant set on whose part of the level `f` vanishes
(`TauCeti.exists_contMDiffMap_eq_abs_mvfderiv_lt_of_level`).

The construction is the flow-out of `f` from the level, damped in the time. Each orbit of a point
of `O` meets the level at most once; on the open, invariant set `W` of points of `O` whose orbit
meets it, let `s = Flow.levelCrossingTime Φ G 0` be the crossing time and `π y = Φ (s y) y` the
point reached. Take a smooth bump `β` on `ℝ` with `β = 1` near `0` and support in `(-1, 1)`, a
constant `c > 0`, and put `g = (f ∘ π) · β (-s / c)` on `W` and `g = 0` off `W`: this is the
weighted flow-out `Flow.levelFlowOut Φ G O f (β (· / c))` of `LevelFlowOut.lean`. Its support lies
in the compact flow-out `⋃_{|t| ≤ c} Φ t '' (tsupport f ∩ G ⁻¹' {0})`, which is inside `W`, where
`s` and `π` are smooth, so `g` is smooth on `M` (`TauCeti.contMDiff_levelFlowOut`). Along an orbit
`π` is constant and `s` decreases at unit speed, so the derivative of `g` along `v` is
`(f ∘ π) · β' (-s / c) / c` (`TauCeti.mvfderiv_levelFlowOut`), which is small once `c` is large.
Cutting off on both sides of the level means that nothing is needed about orbits that never come
back.

Through `w = exp (-g)`, it gives the positive functions by which the proof of Corollary 18 of
[Giroux2017] rescales a family of Liouville forms, which Giroux says are easy to find: there `v`
points out of a compact sublevel and `f` is the logarithm of the factor to be corrected on its
boundary.

## Main results

* `TauCeti.exists_contMDiffMap_eq_abs_mvfderiv_lt_of_level`: the extension.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017]
-/

public section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x} {Φ : Flow ℝ M}

/-- **Extension off a level crossed upwards, with small derivative along the field.** Let `v` be
a complete smooth vector field on a boundaryless manifold, with flow `Φ`, let `O` be an open set
invariant under `Φ`, and let `G` be a smooth function with `dG (v) > 0` at the points of `O` on
the level `{G = 0}`. Let `f` be a smooth function such that `tsupport f ∩ G ⁻¹' {0}` is compact
and contained in `O`. Then for every `ε > 0` there is a smooth function `g` that
* agrees with `f` at the points of `O` on the level `{G = 0}`;
* has derivative along `v` of absolute value less than `ε` everywhere;
* vanishes on every set `S` invariant under `Φ` such that `f` vanishes on `S ∩ G ⁻¹' {0}`. -/
theorem exists_contMDiffMap_eq_abs_mvfderiv_lt_of_level
    (hv : CMDiff ∞ (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hcomplete : IsCompleteVectorField v)
    (hΦ : flowOf v = ⇑Φ) {G f : M → ℝ} (hG : ContMDiff I 𝓘(ℝ) ∞ G)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {O : Set M} (hO : IsOpen O) (hOinv : IsInvariant Φ O)
    (hGv : ∀ x ∈ O, G x = 0 → 0 < mvfderiv I G x (v x))
    (hK : IsCompact (tsupport f ∩ G ⁻¹' {0})) (hKO : tsupport f ∩ G ⁻¹' {0} ⊆ O)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C^∞⟮I, M; ℝ⟯, (∀ x ∈ O, G x = 0 → g x = f x) ∧
      (∀ x, |mvfderiv I g x (v x)| < ε) ∧
      ∀ S : Set M, IsInvariant Φ S → (∀ x ∈ S, G x = 0 → f x = 0) → ∀ x ∈ S, g x = 0 := by
  have hv1 : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) := hv.of_le (by simp)
  have hcurve := isMIntegralCurve_flow_of_flowOf_eq hv1 hcomplete hΦ
  have huniq (y : M) (hy : y ∈ O) : {t | G (Φ t y) = 0}.Subsingleton :=
    subsingleton_setOf_flow_apply_eq_of_isInvariant hv1 hcomplete hΦ
      (hG.mdifferentiable (by simp)) hOinv hGv hy
  set s := Flow.levelCrossingTime Φ G 0
  set W := O ∩ {x | ∃ t, G (Φ t x) = 0}
  -- The constants: a bound `|Hf|` for `f` on the level, a bump `β` with `|β'| ≤ |B|`, the width
  -- `c`, and the weight `w = β (· / c)`.
  obtain ⟨Hf, hHf⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hβd : Continuous (deriv β) := (β.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := hβd.bounded_above_of_compact_support β.hasCompactSupport.deriv
  set c := (|Hf| * |B| + 1) / ε with hc_def
  have hc : 0 < c := by positivity
  set w : ℝ → ℝ := fun r ↦ β (r / c) with hw_def
  have hw : ContDiff ℝ ∞ w := β.contDiff.comp (contDiff_id.div_const c)
  have hwc : HasCompactSupport w := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -c) (b := c)) fun r hr ↦ ?_
    by_contra h0
    have hr' : r / c ∈ Metric.ball (0 : ℝ) 1 := β.support_eq ▸ h0
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_div, abs_of_pos hc, div_lt_one hc] at hr'
    exact hr (abs_le.1 hr'.le)
  have hwd (r : ℝ) : HasDerivAt w (deriv β (r / c) * (1 / c)) r :=
    (((β.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt).comp _
      ((hasDerivAt_id _).div_const c)
  have hg₀ : ContMDiff I 𝓘(ℝ) ∞ (Flow.levelFlowOut Φ G O f w) :=
    contMDiff_levelFlowOut le_top hv hcomplete hΦ hG hO hOinv hGv (fun x _ _ ↦ hf.contMDiffAt)
      hK hKO hw hwc
  refine ⟨⟨_, hg₀⟩, fun x hxO hx ↦ ?_, fun x ↦ ?_, fun S hS hSf x hx ↦ ?_⟩
  · -- On the level in `O`, the flow-out is `f x * w 0`, and `w 0 = β 0 = 1`.
    have h := Flow.levelFlowOut_flow_apply_of_mem (f := f) (β := w) hOinv huniq hxO hx 0
    rw [Φ.map_zero_apply] at h
    rw [ContMDiffMap.coeFn_mk, h]
    simp only [hw_def, zero_div]
    rw [β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le), mul_one]
  · -- The derivative along `v` is `f (π x) · β' (-s x / c) / c`.
    rw [ContMDiffMap.coeFn_mk, mvfderiv_levelFlowOut hOinv huniq (hcurve x)
      (hg₀.mdifferentiableAt (by simp)) fun r ↦ (hwd r).differentiableAt]
    by_cases hxW : x ∈ W
    swap
    · rw [Flow.levelFlowOut_of_notMem hxW, abs_zero]
      exact hε
    rw [Flow.levelFlowOut_of_mem hxW, (hwd _).deriv]
    have hA : |f (Φ (s x) x)| ≤ |Hf| := by
      by_cases hA0 : f (Φ (s x) x) = 0
      · rw [hA0, abs_zero]
        exact abs_nonneg _
      · exact (hHf _ ⟨subset_tsupport f hA0, Flow.apply_flow_levelCrossingTime hxW.2⟩).trans
          (le_abs_self _)
    have hβB : |deriv β (-s x / c)| ≤ |B| := (hB _).trans (le_abs_self _)
    have hεc : ε * c = |Hf| * |B| + 1 := by
      rw [hc_def]
      field_simp
    rw [abs_mul, abs_mul, abs_div, abs_one, abs_of_pos hc]
    calc _ ≤ |Hf| * (|B| * (1 / c)) := by gcongr
      _ = |Hf| * |B| / c := by ring
      _ < ε := by
          rw [div_lt_iff₀ hc, hεc]
          linarith
  · -- On an invariant set where `f` vanishes on the level, so does `f ∘ π`.
    rw [ContMDiffMap.coeFn_mk]
    by_cases hxW : x ∈ W
    · rw [Flow.levelFlowOut_of_mem hxW,
        hSf _ (hS _ hx) (Flow.apply_flow_levelCrossingTime hxW.2), zero_mul]
    · exact Flow.levelFlowOut_of_notMem hxW

end TauCeti

end
