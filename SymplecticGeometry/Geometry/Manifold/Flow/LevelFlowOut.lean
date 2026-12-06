/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Flow.LevelCrossing
import Mathlib.Geometry.Manifold.Algebra.Structures
import SymplecticGeometry.Dynamics.Flow.Invariant
import SymplecticGeometry.Dynamics.Flow.LevelCrossing
import TauCeti.Dynamics.Flow.Stable
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# The weighted flow-out of a function from a level crossed upwards

Let `Φ` be a flow on `M`, `G : M → ℝ`, `O` a set invariant under `Φ`, `f : M → ℝ` and
`β : ℝ → ℝ`. On a point `x` of `O` whose orbit meets the level `{G = 0}`, at the time
`s = Flow.levelCrossingTime Φ G 0 x` and the point `π x = Φ s x`, the function
`Flow.levelFlowOut Φ G O f β` is `f (π x) * β (-s)`, and it is `0` elsewhere. Thus
`x = Φ (-s) (π x)`, and the weight is taken at the time of `x` along the orbit of its crossing
point: when the orbits of `O` meet the level at most once, the function is `f y * β t` at
`Φ t y`, for `y` on the level in `O` (`Flow.levelFlowOut_flow_apply_of_mem`).

Its support lies in the image of `Function.support β ×ˢ (Function.support f ∩ G ⁻¹' {0})` under
`(t, y) ↦ Φ t y`, so it has compact support when `β` does and `tsupport f` meets the level in a
compact set. For the flow of a complete smooth field `v` crossing the level upwards in an open
invariant set `O`, the crossing time and the crossing point are smooth on the open set of points
of `O` whose orbits meet the level (`TauCeti.contMDiffOn_levelCrossingTime_of_isInvariant`,
`TauCeti.contMDiffOn_flow_levelCrossingTime_of_isInvariant`). When that compact set lies in `O`,
the closed support lies there too, so the flow-out is smooth on `M`
(`TauCeti.contMDiff_levelFlowOut`, by Mathlib's `contMDiff_of_tsupport`); only the smoothness of
`f` near the level in `O` is used. Along an orbit the crossing point is constant and the time
shifts, so the derivative along `v` is the flow-out of `f` with weight `deriv β`
(`TauCeti.mvfderiv_levelFlowOut`).

## Main definitions

* `Flow.levelFlowOut`: the weighted flow-out of `f` from the level `{G = 0}` inside `O`.

## Main results

* `Flow.levelFlowOut_flow_apply`, `Flow.levelFlowOut_flow_apply_of_mem`: its values along an
  orbit.
* `Flow.support_levelFlowOut_subset`, `Flow.tsupport_levelFlowOut_subset`,
  `Flow.hasCompactSupport_levelFlowOut`: its support lies in the flow-out of the part of the level
  where `f` is nonzero, for the times where `β` is nonzero.
* `TauCeti.contMDiff_levelFlowOut`: it is smooth.
* `TauCeti.mvfderiv_levelFlowOut`: its derivative along the field.
-/

public section

open Function Set
open scoped ContDiff Manifold Topology

namespace Flow

variable {M : Type*} [TopologicalSpace M] {Φ : Flow ℝ M} {G : M → ℝ} {O : Set M} {f : M → ℝ}
  {β : ℝ → ℝ} {x : M}

variable (Φ G O f β) in
/-- **The weighted flow-out from a level.** For a flow `Φ`, a function `G`, a set `O`, a function
`f` and a weight `β : ℝ → ℝ`, the function that is `f (Φ s x) * β (-s)` at a point `x` of `O`
whose orbit meets the level `{G = 0}`, with `s = Flow.levelCrossingTime Φ G 0 x`, and `0`
elsewhere: the value of `f` where the orbit crosses the level, times the weight at the time of `x`
along the orbit of that point. -/
noncomputable def levelFlowOut : M → ℝ :=
  (O ∩ {x | ∃ t, G (Φ t x) = 0}).indicator fun x ↦
    f (Φ (levelCrossingTime Φ G 0 x) x) * β (-levelCrossingTime Φ G 0 x)

variable (Φ G O f β) in
/-- The definition of `Flow.levelFlowOut`. -/
theorem levelFlowOut_def : levelFlowOut Φ G O f β = (O ∩ {x | ∃ t, G (Φ t x) = 0}).indicator
    fun x ↦ f (Φ (levelCrossingTime Φ G 0 x) x) * β (-levelCrossingTime Φ G 0 x) :=
  (rfl)

/-- The weighted flow-out at a point of `O` whose orbit meets the level `{G = 0}`. -/
theorem levelFlowOut_of_mem (hx : x ∈ O ∩ {x | ∃ t, G (Φ t x) = 0}) :
    levelFlowOut Φ G O f β x =
      f (Φ (levelCrossingTime Φ G 0 x) x) * β (-levelCrossingTime Φ G 0 x) := by
  rw [levelFlowOut_def, indicator_of_mem hx]

/-- The weighted flow-out vanishes off the points of `O` whose orbits meet the level `{G = 0}`. -/
theorem levelFlowOut_of_notMem (hx : x ∉ O ∩ {x | ∃ t, G (Φ t x) = 0}) :
    levelFlowOut Φ G O f β x = 0 := by
  rw [levelFlowOut_def, indicator_of_notMem hx]

/-- **The weighted flow-out along an orbit.** If `O` is invariant and the orbits of its points
meet the level `{G = 0}` at most once, then the weighted flow-out at `Φ t x` is the weighted
flow-out at `x` with the weight shifted by `t`. -/
theorem levelFlowOut_flow_apply (hOinv : IsInvariant Φ O)
    (huniq : ∀ y ∈ O, {t | G (Φ t y) = 0}.Subsingleton) (t : ℝ) (x : M) :
    levelFlowOut Φ G O f β (Φ t x) = levelFlowOut Φ G O f (fun r ↦ β (t + r)) x := by
  have hWinv := hOinv.inter (isInvariant_setOf_exists_apply_eq Φ G 0)
  by_cases hx : x ∈ O ∩ {x | ∃ t, G (Φ t x) = 0}
  · rw [levelFlowOut_of_mem (hWinv t hx), levelFlowOut_of_mem hx,
      flow_levelCrossingTime_flow_of_subsingleton (huniq x hx.1) hx.2,
      levelCrossingTime_flow_of_subsingleton (huniq x hx.1) hx.2, neg_sub, sub_eq_add_neg]
  · rw [levelFlowOut_of_notMem (by rwa [hWinv.flow_apply_mem_iff]), levelFlowOut_of_notMem hx]

/-- **The weighted flow-out along the orbit of a point of the level.** If `O` is invariant and the
orbits of its points meet the level `{G = 0}` at most once, then for `y` on the level in `O` the
weighted flow-out at `Φ t y` is `f y * β t`. -/
theorem levelFlowOut_flow_apply_of_mem (hOinv : IsInvariant Φ O)
    (huniq : ∀ y ∈ O, {t | G (Φ t y) = 0}.Subsingleton) {y : M} (hyO : y ∈ O) (hy : G y = 0)
    (t : ℝ) : levelFlowOut Φ G O f β (Φ t y) = f y * β t := by
  rw [levelFlowOut_flow_apply hOinv huniq, levelFlowOut_of_mem ⟨hyO, 0, by rwa [map_zero_apply]⟩,
    levelCrossingTime_eq_zero_of_subsingleton (huniq y hyO) hy, map_zero_apply, neg_zero,
    add_zero]

/-- **The support of the weighted flow-out.** A point where `Flow.levelFlowOut Φ G O f β` does not
vanish is `Φ t y` for a point `y` of the level `{G = 0}` with `f y ≠ 0` and a time `t` with
`β t ≠ 0`. -/
theorem support_levelFlowOut_subset :
    support (levelFlowOut Φ G O f β) ⊆
      (fun p : ℝ × M ↦ Φ p.1 p.2) '' (support β ×ˢ (support f ∩ G ⁻¹' {0})) := by
  intro x hx
  have hxW : x ∈ O ∩ {x | ∃ t, G (Φ t x) = 0} := by
    by_contra h
    exact hx (levelFlowOut_of_notMem h)
  rw [mem_support, levelFlowOut_of_mem hxW] at hx
  obtain ⟨hf0, hβ0⟩ := mul_ne_zero_iff.1 hx
  exact ⟨(-levelCrossingTime Φ G 0 x, Φ (levelCrossingTime Φ G 0 x) x),
    ⟨hβ0, hf0, apply_flow_levelCrossingTime hxW.2⟩, map_neg_apply_map _ _ _⟩

/-- **The closed support of the weighted flow-out.** If `β` has compact support and
`tsupport f ∩ G ⁻¹' {0}` is compact, then the closed support of `Flow.levelFlowOut Φ G O f β` lies
in the image of the compact set `tsupport β ×ˢ (tsupport f ∩ G ⁻¹' {0})` under
`(t, y) ↦ Φ t y`. -/
theorem tsupport_levelFlowOut_subset [T2Space M] (hβ : HasCompactSupport β)
    (hK : IsCompact (tsupport f ∩ G ⁻¹' {0})) :
    tsupport (levelFlowOut Φ G O f β) ⊆
      (fun p : ℝ × M ↦ Φ p.1 p.2) '' (tsupport β ×ˢ (tsupport f ∩ G ⁻¹' {0})) :=
  closure_minimal (support_levelFlowOut_subset.trans (image_mono
      (prod_mono (subset_tsupport β) (inter_subset_inter_left _ (subset_tsupport f)))))
    ((hβ.isCompact.prod hK).image (Φ.continuous continuous_fst continuous_snd)).isClosed

/-- **The weighted flow-out has compact support**, if `β` has compact support and
`tsupport f ∩ G ⁻¹' {0}` is compact. -/
theorem hasCompactSupport_levelFlowOut [T2Space M] (hβ : HasCompactSupport β)
    (hK : IsCompact (tsupport f ∩ G ⁻¹' {0})) : HasCompactSupport (levelFlowOut Φ G O f β) :=
  ((hβ.isCompact.prod hK).image (Φ.continuous continuous_fst continuous_snd)).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_levelFlowOut_subset hβ hK)

end Flow

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x} {Φ : Flow ℝ M} {G : M → ℝ} {O : Set M} {f : M → ℝ}
  {β : ℝ → ℝ}

/-- **The weighted flow-out is smooth.** Let `v` be a complete `C^n` field (`1 ≤ n`) with flow
`Φ`, let `O` be an open set invariant under `Φ`, and let `G` be `C^n` with `dG (v) > 0` at the
points of `O` on the level `{G = 0}`. Let `f` be `C^n` at those points, with
`tsupport f ∩ G ⁻¹' {0}` compact and contained in `O`, and let `β` be `C^n` with compact support.
Then `Flow.levelFlowOut Φ G O f β` is `C^n`. -/
theorem contMDiff_levelFlowOut {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    (hv : CMDiff n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hcomplete : IsCompleteVectorField v)
    (hΦ : flowOf v = ⇑Φ) (hG : ContMDiff I 𝓘(ℝ) n G) (hO : IsOpen O) (hOinv : IsInvariant Φ O)
    (hGv : ∀ x ∈ O, G x = 0 → 0 < mvfderiv I G x (v x))
    (hf : ∀ x ∈ O, G x = 0 → ContMDiffAt I 𝓘(ℝ) n f x)
    (hK : IsCompact (tsupport f ∩ G ⁻¹' {0})) (hKO : tsupport f ∩ G ⁻¹' {0} ⊆ O)
    (hβ : ContDiff ℝ n β) (hβc : HasCompactSupport β) :
    ContMDiff I 𝓘(ℝ) n (Flow.levelFlowOut Φ G O f β) := by
  have hn' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  set W := O ∩ {x | ∃ t, G (Φ t x) = 0}
  have hWinv : IsInvariant Φ W := hOinv.inter (Flow.isInvariant_setOf_exists_apply_eq Φ G 0)
  have hWopen : IsOpen W := isOpen_inter_setOf_exists_flow_apply_eq_of_isInvariant
    (hv.of_le hn') hcomplete hΦ ((hG.of_le hn').mdifferentiable one_ne_zero) hO hOinv hGv
  have hπ := contMDiffOn_flow_levelCrossingTime_of_isInvariant hn hv hcomplete hΦ hG hO hOinv hGv
  have hs := contMDiffOn_levelCrossingTime_of_isInvariant hn hv hcomplete hΦ hG hO hOinv hGv
  -- On `W`, the flow-out is `f` at the smooth crossing point times `β` at the crossing time.
  have hsmooth : ContMDiffOn I 𝓘(ℝ) n (fun y ↦ f (Φ (Flow.levelCrossingTime Φ G 0 y) y) *
      β (-Flow.levelCrossingTime Φ G 0 y)) W := fun y hy ↦
    (((hf _ (hOinv _ hy.1) (Flow.apply_flow_levelCrossingTime hy.2)).comp y
      (f := fun y ↦ Φ (Flow.levelCrossingTime Φ G 0 y) y)
      (hπ.contMDiffAt (hWopen.mem_nhds hy))).contMDiffWithinAt).mul
      ((hβ.contMDiff.comp_contMDiffOn hs.neg) y hy)
  -- Its closed support lies in a compact flow-out of the level inside `O`, hence in `W`.
  refine contMDiff_of_tsupport fun x hx ↦
    (hsmooth.congr fun y hy ↦ Flow.levelFlowOut_of_mem hy).contMDiffAt (hWopen.mem_nhds ?_)
  obtain ⟨⟨t, y⟩, ⟨-, hyK⟩, rfl⟩ := Flow.tsupport_levelFlowOut_subset hβc hK hx
  exact hWinv t ⟨hKO hyK, 0, by rw [Φ.map_zero_apply]; exact hyK.2⟩

omit [CompleteSpace E] [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] in
/-- **The derivative of the weighted flow-out along the field.** Let `O` be invariant under `Φ`,
with orbits that meet the level `{G = 0}` at most once, and let the orbit of `x` be an integral
curve of `v`. If the weighted flow-out is differentiable at `x` and `β` is differentiable, then
its derivative along `v` at `x` is the weighted flow-out with the weight `deriv β`. -/
theorem mvfderiv_levelFlowOut (hOinv : IsInvariant Φ O)
    (huniq : ∀ y ∈ O, {t | G (Φ t y) = 0}.Subsingleton) {x : M}
    (hcurve : IsMIntegralCurve (fun t ↦ Φ t x) v)
    (hd : MDifferentiableAt I 𝓘(ℝ) (Flow.levelFlowOut Φ G O f β) x)
    (hβ : Differentiable ℝ β) :
    mvfderiv I (Flow.levelFlowOut Φ G O f β) x (v x) = Flow.levelFlowOut Φ G O f (deriv β) x := by
  have hcomp : Flow.levelFlowOut Φ G O f β ∘ (fun t ↦ Φ t x) =
      fun t ↦ Flow.levelFlowOut Φ G O f (fun r ↦ β (t + r)) x :=
    funext fun t ↦ Flow.levelFlowOut_flow_apply hOinv huniq t x
  have h := Manifold.hasDerivAt_comp_curve (γ := fun t ↦ Φ t x) (t := 0)
    (by rwa [Φ.map_zero_apply]) (hcurve 0)
  beta_reduce at h
  rw [Φ.map_zero_apply, hcomp] at h
  refine h.unique ?_
  by_cases hx : x ∈ O ∩ {x | ∃ t, G (Φ t x) = 0}
  · simp only [Flow.levelFlowOut_of_mem hx]
    have h' := ((hβ (0 + -Flow.levelCrossingTime Φ G 0 x)).hasDerivAt.comp_add_const 0
      (-Flow.levelCrossingTime Φ G 0 x)).const_mul (f (Φ (Flow.levelCrossingTime Φ G 0 x) x))
    rwa [zero_add] at h'
  · simp only [Flow.levelFlowOut_of_notMem hx]
    exact hasDerivAt_const _ _

end TauCeti

end
