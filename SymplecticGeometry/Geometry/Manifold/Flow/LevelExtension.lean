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
import SymplecticGeometry.Dynamics.Flow.LevelCrossing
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
smooth on `M`. Along an orbit `π` is constant and `s` decreases at unit speed, so the derivative
of `g` along `v` is `-(f ∘ π) · β' (s / c) / c`, which is small once `c` is large. Cutting off on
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
  have hn : (1 : ℕ∞) ≤ ⊤ := le_top
  have hv1 : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) :=
    hv.of_le (by exact_mod_cast hn)
  have hcurve (x : M) : IsMIntegralCurve (fun t ↦ Φ t x) v := by
    have h := isMIntegralCurve_globalFlow hv1 hcomplete x
    rwa [← flowOf_eq_globalFlow hv1 hcomplete, hΦ] at h
  set s := Flow.levelCrossingTime Φ G 0
  set W := O ∩ {x | ∃ t, G (Φ t x) = 0}
  set K := tsupport f ∩ G ⁻¹' {0}
  -- Orbits in `O` meet the level at most once, so the crossing time and point behave well on `W`.
  have huniq (y : M) (hy : y ∈ O) : {t | G (Φ t y) = 0}.Subsingleton :=
    subsingleton_setOf_flow_apply_eq_of_isInvariant hv1 hcomplete hΦ
      (hG.mdifferentiable (by simp)) hOinv hGv hy
  have hW_inv : IsInvariant Φ W := fun t y ⟨hyO, u, hu⟩ ↦
    ⟨hOinv t hyO, u - t, by rwa [← Φ.map_add, sub_add_cancel]⟩
  have hW_flow {y : M} (hy : y ∈ W) (t : ℝ) : s (Φ t y) = s y - t :=
    Flow.levelCrossingTime_eq_of_subsingleton (huniq _ (hOinv t hy.1))
      (by rw [← Φ.map_add, sub_add_cancel]; exact Flow.apply_flow_levelCrossingTime hy.2)
  have hπ_flow {y : M} (hy : y ∈ W) (t : ℝ) : Φ (s (Φ t y)) (Φ t y) = Φ (s y) y := by
    rw [hW_flow hy t, ← Φ.map_add, sub_add_cancel]
  have hW_level {y : M} (hyO : y ∈ O) (hy : G y = 0) : y ∈ W ∧ s y = 0 :=
    ⟨⟨hyO, 0, by rwa [Φ.map_zero_apply]⟩,
      Flow.levelCrossingTime_eq_of_subsingleton (huniq y hyO) (by rwa [Φ.map_zero_apply])⟩
  have hWopen : IsOpen W :=
    isOpen_inter_setOf_exists_flow_apply_eq_of_contMDiff hn hv hcomplete hΦ hG hO hOinv hGv
  -- The constants: a bound `|H|` for `f` on `K`, a bump `β` with `|β'| ≤ |B|`, and the width `c`.
  obtain ⟨Hf, hHf⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hβd : Continuous (deriv β) := (β.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := hβd.bounded_above_of_compact_support β.hasCompactSupport.deriv
  set c := (|Hf| * |B| + 1) / ε with hc_def
  have hc : 0 < c := by positivity
  set g₀ : M → ℝ := W.indicator fun y ↦ f (Φ (s y) y) * β (s y / c) with hg₀_def
  -- `g₀` is smooth on `W` ...
  have hsmoothW : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ f (Φ (s y) y) * β (s y / c)) W := by
    have h1 := contMDiffOn_levelCrossingTime_of_isInvariant hn hv hcomplete hΦ hG hO hOinv hGv
    have h2 :=
      contMDiffOn_flow_levelCrossingTime_of_isInvariant hn hv hcomplete hΦ hG hO hOinv hGv
    exact (hf.comp_contMDiffOn h2).mul
      ((β.contDiff.comp (contDiff_id.div_const c)).contMDiff.comp_contMDiffOn h1)
  -- ... and vanishes off a compact flow-out of `K` inside `W`.
  set K' := (fun p : ℝ × M ↦ Φ p.1 p.2) '' (Icc (-c) c ×ˢ K)
  have hK'c : IsCompact K' :=
    (isCompact_Icc.prod hK).image (Φ.continuous continuous_fst continuous_snd)
  have hK'W : K' ⊆ W := by
    rintro _ ⟨⟨t, y⟩, ⟨-, hyK⟩, rfl⟩
    exact hW_inv t ⟨hKO hyK, 0, by rw [Φ.map_zero_apply]; exact hyK.2⟩
  have hsupp : Function.support g₀ ⊆ K' := by
    intro y hy
    have hyW : y ∈ W := by
      by_contra h
      exact hy (indicator_of_notMem h _)
    rw [Function.mem_support, hg₀_def, indicator_of_mem hyW] at hy
    obtain ⟨hf0, hβ0⟩ := mul_ne_zero_iff.1 hy
    have hsc : s y / c ∈ Metric.ball (0 : ℝ) 1 := by
      rw [← β.support_eq]
      exact hβ0
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_div, abs_of_pos hc, div_lt_one hc] at hsc
    obtain ⟨hsc₁, hsc₂⟩ := abs_lt.1 hsc
    refine ⟨(-s y, Φ (s y) y), ⟨⟨by linarith, by linarith⟩, subset_tsupport f hf0,
      Flow.apply_flow_levelCrossingTime hyW.2⟩, ?_⟩
    dsimp only
    rw [← Φ.map_add, neg_add_cancel, Φ.map_zero_apply]
  have htsupp : tsupport g₀ ⊆ K' := closure_minimal hsupp hK'c.isClosed
  have hg₀ : ContMDiff I 𝓘(ℝ) ∞ g₀ := by
    intro x
    by_cases hx : x ∈ W
    · refine ((hsmoothW x hx).contMDiffAt (hWopen.mem_nhds hx)).congr_of_eventuallyEq ?_
      filter_upwards [hWopen.mem_nhds hx] with y hy using indicator_of_mem hy _
    · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (hK'W (htsupp h)))
  refine ⟨⟨g₀, hg₀⟩, fun x hxO hx ↦ ?_, fun x ↦ ?_, fun S hS hSf x hx ↦ ?_⟩
  · -- On the level in `O`, the crossing time is `0`, the crossing point is `x`, and `β 0 = 1`.
    obtain ⟨hxW, hs0⟩ := hW_level hxO hx
    rw [ContMDiffMap.coeFn_mk, hg₀_def, indicator_of_mem hxW, hs0, Φ.map_zero_apply, zero_div,
      β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le), mul_one]
  · -- The derivative along `v` is that of `g₀` along the orbit of `x`.
    rw [ContMDiffMap.coeFn_mk]
    have hd := Manifold.hasDerivAt_comp_curve (hg₀.mdifferentiableAt (by simp)) (hcurve x 0)
    beta_reduce at hd
    rw [Φ.map_zero_apply] at hd
    by_cases hxW : x ∈ W
    · -- Along the orbit, `g₀` is `f (π x) · β ((s x - t) / c)`.
      set A := f (Φ (s x) x)
      have hcomp : g₀ ∘ (fun t ↦ Φ t x) = fun t ↦ A * β ((s x - t) / c) := by
        funext t
        rw [Function.comp_apply, hg₀_def, indicator_of_mem (hW_inv t hxW), hπ_flow hxW t,
          hW_flow hxW t]
      have hlin : HasDerivAt (fun t ↦ (s x - t) / c) (-1 / c) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_sub (s x)).div_const c
      have hβ' : HasDerivAt β (deriv β ((s x - 0) / c)) ((s x - 0) / c) :=
        ((β.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      have hd' := (hβ'.comp (0 : ℝ) hlin).const_mul A
      rw [hcomp] at hd
      rw [hd.unique hd']
      have hA : |A| ≤ |Hf| := by
        by_cases hA0 : A = 0
        · rw [hA0, abs_zero]
          exact abs_nonneg _
        · have := hHf _ ⟨subset_tsupport f hA0, Flow.apply_flow_levelCrossingTime hxW.2⟩
          rw [Real.norm_eq_abs] at this
          exact this.trans (le_abs_self _)
      have hβB : |deriv β ((s x - 0) / c)| ≤ |B| := by
        have := hB ((s x - 0) / c)
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_abs_self _)
      have hεc : ε * c = |Hf| * |B| + 1 := by
        rw [hc_def]
        field_simp
      rw [abs_mul, abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hc]
      calc |A| * (|deriv β ((s x - 0) / c)| * (1 / c)) ≤ |Hf| * (|B| * (1 / c)) := by
            gcongr
        _ = |Hf| * |B| / c := by ring
        _ < ε := by
            rw [div_lt_iff₀ hc, hεc]
            linarith
    · -- Off `W`, the whole orbit of `x` is off `W`, where `g₀` vanishes.
      have hcomp : g₀ ∘ (fun t ↦ Φ t x) = fun _ ↦ 0 := by
        funext t
        rw [Function.comp_apply, hg₀_def]
        refine indicator_of_notMem (fun h ↦ hxW ?_) _
        have := hW_inv (-t) h
        rwa [← Φ.map_add, neg_add_cancel, Φ.map_zero_apply] at this
      rw [hcomp] at hd
      rw [hd.unique (hasDerivAt_const _ _), abs_zero]
      exact hε
  · -- On an invariant set where `f` vanishes on the level, so does `f ∘ π`.
    rw [ContMDiffMap.coeFn_mk, hg₀_def]
    by_cases hxW : x ∈ W
    · rw [indicator_of_mem hxW, hSf _ (hS _ hx) (Flow.apply_flow_levelCrossingTime hxW.2),
        zero_mul]
    · exact indicator_of_notMem hxW _

end TauCeti

end
