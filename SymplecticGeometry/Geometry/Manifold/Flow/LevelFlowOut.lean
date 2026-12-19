/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.LevelFlowOut
public import SymplecticGeometry.Geometry.Manifold.Flow.LevelCrossing
import Mathlib.Geometry.Manifold.Algebra.Structures
import SymplecticGeometry.Dynamics.Flow.Invariant
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Smoothness of the weighted flow-out of a function from a level crossed upwards

The weighted flow-out `Flow.levelFlowOut Φ G O f β` of
`SymplecticGeometry.Dynamics.Flow.LevelFlowOut` is `f (Φ s x) * β (-s)` at a point `x` of `O`
whose orbit meets the level `{G = 0}`, with `s = Flow.levelCrossingTime Φ G 0 x`, and `0`
elsewhere. This file treats it for the flow `Φ` of a complete smooth field `v` crossing the level
upwards in an open invariant set `O`.

There the crossing time and the crossing point are smooth on the open set of points of `O` whose
orbits meet the level (`TauCeti.contMDiffOn_levelCrossingTime_of_isInvariant`,
`TauCeti.contMDiffOn_flow_levelCrossingTime_of_isInvariant`). When `tsupport f` meets the level in
a compact subset of `O`, the closed support of the flow-out lies in that open set, so the flow-out
is smooth on `M` (`TauCeti.contMDiff_levelFlowOut`, by Mathlib's `contMDiff_of_tsupport`); only
the smoothness of `f` near the level in `O` is used. Along an orbit the crossing point is constant
and the time shifts, so the derivative along `v` is the flow-out of `f` with weight `deriv β`
(`TauCeti.mvfderiv_levelFlowOut`).

## Main results

* `TauCeti.contMDiff_levelFlowOut`: the weighted flow-out is smooth.
* `TauCeti.mvfderiv_levelFlowOut`: its derivative along the field.
-/

public section

open Function Set
open scoped ContDiff Manifold Topology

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
  have hWinv : IsInvariant Φ W := hOinv.inter (Flow.isInvariant_setOfPred_exists_apply_eq Φ G 0)
  have hWopen : IsOpen W := isOpen_inter_setOfPred_exists_flow_apply_eq_of_isInvariant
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
curve of `v`. If the weighted flow-out is differentiable at `x` and `β` is differentiable at
minus the crossing time `Flow.levelCrossingTime Φ G 0 x`, then its derivative along `v` at `x` is
the weighted flow-out with the weight `deriv β`. -/
theorem mvfderiv_levelFlowOut (hOinv : IsInvariant Φ O)
    (huniq : ∀ y ∈ O, {t | G (Φ t y) = 0}.Subsingleton) {x : M}
    (hcurve : IsMIntegralCurve (fun t ↦ Φ t x) v)
    (hd : MDifferentiableAt I 𝓘(ℝ) (Flow.levelFlowOut Φ G O f β) x)
    (hβ : DifferentiableAt ℝ β (-Flow.levelCrossingTime Φ G 0 x)) :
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
    rw [← zero_add (-Flow.levelCrossingTime Φ G 0 x)] at hβ
    have h' := (hβ.hasDerivAt.comp_add_const 0
      (-Flow.levelCrossingTime Φ G 0 x)).const_mul (f (Φ (Flow.levelCrossingTime Φ G 0 x) x))
    rwa [zero_add] at h'
  · simp only [Flow.levelFlowOut_of_notMem hx]
    exact hasDerivAt_const _ _

end TauCeti

end
