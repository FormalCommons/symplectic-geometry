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
import Mathlib.Geometry.Manifold.Algebra.Structures
import SymplecticGeometry.Dynamics.Flow.Invariant
import SymplecticGeometry.Dynamics.Flow.LevelCrossing
import TauCeti.Dynamics.Flow.Stable
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.MFDeriv.Curve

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
constant `c > 0`, and put `g = (f ∘ π) · β (s / c)` on `W` and `g = 0` off `W`. Both `s` and `π`
are smooth on `W` (`TauCeti.contMDiffOn_levelCrossingTime_of_isInvariant` and
`TauCeti.contMDiffOn_flow_levelCrossingTime_of_isInvariant`), and the support of `g` lies in the
compact flow-out `⋃_{|t| ≤ c} Φ t '' (tsupport f ∩ G ⁻¹' {0})`, which is inside `W`, so `g` is
smooth on `M` (Mathlib's `contMDiff_of_tsupport`). Along an orbit `π` is constant and `s`
decreases at unit speed (`Flow.flow_levelCrossingTime_flow_of_subsingleton` and
`Flow.levelCrossingTime_flow_of_subsingleton`), so the derivative of `g` along `v` is
`-(f ∘ π) · β' (s / c) / c`, which is small once `c` is large. Cutting off on
both sides of the level means that nothing is needed about orbits that never come back.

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

/-- The flow-out from the level `{G = 0}`, weighted by a function of the crossing time, is smooth
when the weight vanishes at times beyond `c`: the support then lies in a compact flow-out of the
part of the level where `f` is nonzero, inside the open set of points whose orbits cross it. -/
private theorem contMDiff_indicator_flowOut
    (hv : CMDiff ∞ (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hcomplete : IsCompleteVectorField v)
    (hΦ : flowOf v = ⇑Φ) {G f : M → ℝ} (hG : ContMDiff I 𝓘(ℝ) ∞ G)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {O : Set M} (hO : IsOpen O) (hOinv : IsInvariant Φ O)
    (hGv : ∀ x ∈ O, G x = 0 → 0 < mvfderiv I G x (v x))
    (hK : IsCompact (tsupport f ∩ G ⁻¹' {0})) (hKO : tsupport f ∩ G ⁻¹' {0} ⊆ O)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {c : ℝ} (hβc : ∀ r, β r ≠ 0 → |r| ≤ c) :
    ContMDiff I 𝓘(ℝ) ∞ ((O ∩ {x | ∃ t, G (Φ t x) = 0}).indicator fun y ↦
      f (Φ (Flow.levelCrossingTime Φ G 0 y) y) * β (Flow.levelCrossingTime Φ G 0 y)) := by
  have hn : (1 : ℕ∞) ≤ ⊤ := le_top
  set s := Flow.levelCrossingTime Φ G 0
  set W := O ∩ {x | ∃ t, G (Φ t x) = 0}
  have hWinv : IsInvariant Φ W := hOinv.inter (Flow.isInvariant_setOf_exists_apply_eq Φ G 0)
  have hWopen : IsOpen W := isOpen_inter_setOf_exists_flow_apply_eq_of_isInvariant
    (hv.of_le (by simp)) hcomplete hΦ (hG.mdifferentiable (by simp)) hO hOinv hGv
  have hsmooth : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ f (Φ (s y) y) * β (s y)) W :=
    (hf.comp_contMDiffOn
      (contMDiffOn_flow_levelCrossingTime_of_isInvariant hn hv hcomplete hΦ hG hO hOinv hGv)).mul
      (hβ.contMDiff.comp_contMDiffOn
        (contMDiffOn_levelCrossingTime_of_isInvariant hn hv hcomplete hΦ hG hO hOinv hGv))
  -- The support lies in the flow-out `K'` of `tsupport f ∩ G ⁻¹' {0}` for times in `[-c, c]`.
  set K' := (fun p : ℝ × M ↦ Φ p.1 p.2) '' (Icc (-c) c ×ˢ (tsupport f ∩ G ⁻¹' {0}))
  have hK'c : IsCompact K' :=
    (isCompact_Icc.prod hK).image (Φ.continuous continuous_fst continuous_snd)
  have hK'W : K' ⊆ W := by
    rintro _ ⟨⟨t, y⟩, ⟨-, hyK⟩, rfl⟩
    exact hWinv t ⟨hKO hyK, 0, by rw [Φ.map_zero_apply]; exact hyK.2⟩
  have hsupp : Function.support (W.indicator fun y ↦ f (Φ (s y) y) * β (s y)) ⊆ K' := by
    rintro y hy
    rw [support_indicator] at hy
    obtain ⟨hyW, hy⟩ := hy
    obtain ⟨hf0, hβ0⟩ := mul_ne_zero_iff.1 hy
    obtain ⟨hsc₁, hsc₂⟩ := abs_le.1 (hβc _ hβ0)
    refine ⟨(-s y, Φ (s y) y), ⟨⟨by linarith, by linarith⟩, subset_tsupport f hf0,
      Flow.apply_flow_levelCrossingTime hyW.2⟩, ?_⟩
    dsimp only
    rw [← Φ.map_add, neg_add_cancel, Φ.map_zero_apply]
  exact contMDiff_of_tsupport fun x hx ↦
    (hsmooth.congr fun y hy ↦ indicator_of_mem hy _).contMDiffAt
      (hWopen.mem_nhds (hK'W (closure_minimal hsupp hK'c.isClosed hx)))

omit [T2Space M] in
/-- Along an orbit, the weighted flow-out from the level `{G = 0}` is the value of `f` at the
point where the orbit crosses the level, times the weight at the remaining time. -/
private theorem indicator_flowOut_flow {O : Set M} (hOinv : IsInvariant Φ O) {G : M → ℝ}
    (huniq : ∀ y ∈ O, {t | G (Φ t y) = 0}.Subsingleton) (f : M → ℝ) (β : ℝ → ℝ) (x : M)
    (t : ℝ) :
    (O ∩ {x | ∃ t, G (Φ t x) = 0}).indicator
        (fun y ↦ f (Φ (Flow.levelCrossingTime Φ G 0 y) y) * β (Flow.levelCrossingTime Φ G 0 y))
        (Φ t x) =
      (O ∩ {x | ∃ t, G (Φ t x) = 0}).indicator
        (fun y ↦ f (Φ (Flow.levelCrossingTime Φ G 0 y) y)) x *
        β (Flow.levelCrossingTime Φ G 0 x - t) := by
  have hWinv := hOinv.inter (Flow.isInvariant_setOf_exists_apply_eq Φ G 0)
  by_cases hx : x ∈ O ∩ {x | ∃ t, G (Φ t x) = 0}
  · rw [indicator_of_mem (hWinv t hx), indicator_of_mem hx,
      Flow.flow_levelCrossingTime_flow_of_subsingleton (huniq x hx.1) hx.2,
      Flow.levelCrossingTime_flow_of_subsingleton (huniq x hx.1) hx.2]
  · have hxt : Φ t x ∉ O ∩ {x | ∃ t, G (Φ t x) = 0} := by
      rwa [hWinv.flow_apply_mem_iff]
    rw [indicator_of_notMem hxt, indicator_of_notMem hx, zero_mul]

omit [CompleteSpace E] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- The derivative along `v` of the weighted flow-out from the level `{G = 0}` is minus the value
of `f` at the crossing point times the derivative of the weight at the crossing time. -/
private theorem mvfderiv_indicator_flowOut {O : Set M} (hOinv : IsInvariant Φ O) {G : M → ℝ}
    (huniq : ∀ y ∈ O, {t | G (Φ t y) = 0}.Subsingleton) {f : M → ℝ} {β : ℝ → ℝ} {x : M}
    (hcurve : IsMIntegralCurve (fun t ↦ Φ t x) v)
    (hd : MDifferentiableAt I 𝓘(ℝ) ((O ∩ {x | ∃ t, G (Φ t x) = 0}).indicator fun y ↦
      f (Φ (Flow.levelCrossingTime Φ G 0 y) y) * β (Flow.levelCrossingTime Φ G 0 y)) x)
    (hβ : DifferentiableAt ℝ β (Flow.levelCrossingTime Φ G 0 x)) :
    mvfderiv I ((O ∩ {x | ∃ t, G (Φ t x) = 0}).indicator fun y ↦
      f (Φ (Flow.levelCrossingTime Φ G 0 y) y) * β (Flow.levelCrossingTime Φ G 0 y)) x (v x) =
      -((O ∩ {x | ∃ t, G (Φ t x) = 0}).indicator
        (fun y ↦ f (Φ (Flow.levelCrossingTime Φ G 0 y) y)) x *
        deriv β (Flow.levelCrossingTime Φ G 0 x)) := by
  set s := Flow.levelCrossingTime Φ G 0
  set W := O ∩ {x | ∃ t, G (Φ t x) = 0}
  have hcomp : (W.indicator fun y ↦ f (Φ (s y) y) * β (s y)) ∘ (fun t ↦ Φ t x) =
      fun t ↦ W.indicator (fun y ↦ f (Φ (s y) y)) x * β (s x - t) :=
    funext (indicator_flowOut_flow hOinv huniq f β x)
  have h := Manifold.hasDerivAt_comp_curve (γ := fun t ↦ Φ t x) (t := 0)
    (by rwa [Φ.map_zero_apply]) (hcurve 0)
  beta_reduce at h
  rw [Φ.map_zero_apply, hcomp] at h
  have hβ' : HasDerivAt β (deriv β (s x)) (s x - 0) := by
    rw [sub_zero]
    exact hβ.hasDerivAt
  rw [h.unique ((hβ'.comp_const_sub _ _).const_mul _), mul_neg]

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
  have hcurve (x : M) : IsMIntegralCurve (fun t ↦ Φ t x) v := by
    have h := isMIntegralCurve_globalFlow hv1 hcomplete x
    rwa [← flowOf_eq_globalFlow hv1 hcomplete, hΦ] at h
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
  have hw : ContDiff ℝ ∞ fun r ↦ β (r / c) := β.contDiff.comp (contDiff_id.div_const c)
  have hwc (r : ℝ) (hr : β (r / c) ≠ 0) : |r| ≤ c := by
    have hr : r / c ∈ Metric.ball (0 : ℝ) 1 := β.support_eq ▸ hr
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_div, abs_of_pos hc, div_lt_one hc] at hr
    exact hr.le
  have hg₀ := contMDiff_indicator_flowOut hv hcomplete hΦ hG hf hO hOinv hGv hK hKO hw hwc
  refine ⟨⟨_, hg₀⟩, fun x hxO hx ↦ ?_, fun x ↦ ?_, fun S hS hSf x hx ↦ ?_⟩
  · -- On the level in `O`, the crossing time is `0`, the crossing point is `x`, and `β 0 = 1`.
    rw [ContMDiffMap.coeFn_mk, indicator_of_mem (⟨hxO, 0, by rwa [Φ.map_zero_apply]⟩ : x ∈ W),
      Flow.levelCrossingTime_eq_zero_of_subsingleton (huniq x hxO) hx, Φ.map_zero_apply,
      zero_div, β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le), mul_one]
  · -- The derivative along `v` is `-(f (π x)) · β' (s x / c) / c`.
    have hwd : HasDerivAt (fun r ↦ β (r / c)) (deriv β (s x / c) * (1 / c)) (s x) :=
      (((β.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt).comp _
        ((hasDerivAt_id _).div_const c)
    rw [ContMDiffMap.coeFn_mk, mvfderiv_indicator_flowOut hOinv huniq (hcurve x)
      (hg₀.mdifferentiableAt (by simp)) hwd.differentiableAt, hwd.deriv]
    have hA : |W.indicator (fun y ↦ f (Φ (s y) y)) x| ≤ |Hf| := by
      by_cases hA0 : W.indicator (fun y ↦ f (Φ (s y) y)) x = 0
      · rw [hA0, abs_zero]
        exact abs_nonneg _
      · have hxW := mem_of_indicator_ne_zero hA0
        rw [indicator_of_mem hxW] at hA0 ⊢
        exact (hHf _ ⟨subset_tsupport f hA0, Flow.apply_flow_levelCrossingTime hxW.2⟩).trans
          (le_abs_self _)
    have hβB : |deriv β (s x / c)| ≤ |B| := (hB _).trans (le_abs_self _)
    have hεc : ε * c = |Hf| * |B| + 1 := by
      rw [hc_def]
      field_simp
    rw [abs_neg, abs_mul, abs_mul, abs_div, abs_one, abs_of_pos hc]
    calc _ ≤ |Hf| * (|B| * (1 / c)) := by gcongr
      _ = |Hf| * |B| / c := by ring
      _ < ε := by
          rw [div_lt_iff₀ hc, hεc]
          linarith
  · -- On an invariant set where `f` vanishes on the level, so does `f ∘ π`.
    rw [ContMDiffMap.coeFn_mk]
    by_cases hxW : x ∈ W
    · rw [indicator_of_mem hxW, hSf _ (hS _ hx) (Flow.apply_flow_levelCrossingTime hxW.2),
        zero_mul]
    · exact indicator_of_notMem hxW _

end TauCeti

end
