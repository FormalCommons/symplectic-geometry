/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Transition
public import TauCeti.Geometry.Manifold.RegularValue

/-!
# Flow transitions: the time map on the level, regularity and smoothness

Let `v` be a `C¹` vector field on a boundaryless manifold, and let `Ψ = flowTransition v g T p`
be Tau Ceti's transition, which flows each point near `p` to the level of `g` through
`q = flowOf v T p`. If a map `R` is regular at `q` (its derivative there is onto) and its
derivative kills the field `v q`, then `R ∘ Ψ` is regular at `p`.

The derivative of `Ψ` at `p` is that of the flow for time `T`, a linear isomorphism
(`TauCeti.bijective_mfderiv_flowOf`), plus a multiple of `v q`
(`TauCeti.mfderiv_flowTransition_apply`), for every level function `g`, transverse or not. The
derivative of `R` kills the second term, so the derivative of `R ∘ Ψ` has the image of that
of `R`.

The transition is `C¹` at `p` (`TauCeti.contMDiffAt_one_flowTransition`), so a map `C¹` at `q`,
composed with it and read in the extended chart at `p`, is `C¹` at the point of `p`.

When the level of `g` is transverse to the flow at `q`, the transition agrees near `p` with the
flow for time `T` at each point that this flow carries into the level, since the hitting time
there is unique (`TauCeti.eventually_eq_flowHittingTime_iff`). This is the time-`T` form of Tau
Ceti's `TauCeti.eventually_flowTransition_zero`, whose proof it follows.

## Main results

* `TauCeti.IsRegularPoint.comp_flowTransition`: a map regular at `flowOf v T p` whose derivative
  kills the field there stays regular at `p` after a transition.
* `TauCeti.ContMDiffAt.comp_flowTransition_extChartAt_symm`: a map `C¹` at `flowOf v T p` stays
  `C¹` at `p` after a transition, read in the extended chart at `p`.
* `TauCeti.eventually_flowTransition_eq_flowOf`: near `p`, the transition is the flow for time
  `T` at the points that this flow carries into the level of `g` through `flowOf v T p`.
-/

public section

open Filter Function
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {v : (x : M) → TangentSpace I x} {T : ℝ} {p q : M}

/-- **A map that kills the field stays regular after a flow transition.** Let `v` be a `C¹`
vector field, `(T, p)` in its flow domain, and `q = flowOf v T p`. If `R` is regular at `q` and
its derivative at `q` sends `v q` to `0`, then for every `g : M → ℝ` the map
`R ∘ flowTransition v g T p` is regular at `p`. -/
theorem IsRegularPoint.comp_flowTransition
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hT : (T, p) ∈ flowDomain v)
    (hq : flowOf v T p = q) {R : M → N} (hR : IsRegularPoint I J R q)
    (hRv : mfderiv I J R q (v q) = 0) (g : M → ℝ) :
    IsRegularPoint I J (R ∘ flowTransition v g T p) p := by
  subst hq
  have hΨp : flowTransition v g T p p = flowOf v T p := flowTransition_self v g T p
  by_cases hRd : MDifferentiableAt I J R (flowOf v T p)
  · rw [isRegularPoint_iff]
    intro u
    obtain ⟨a, rfl⟩ := isRegularPoint_iff.1 hR u
    obtain ⟨b, rfl⟩ := (bijective_mfderiv_flowOf hv hT).2 a
    refine ⟨b, ?_⟩
    rw [mfderiv_comp_apply_of_eq p hRd (mdifferentiableAt_flowTransition hv hT) hΨp b,
      mfderiv_flowTransition_apply hv hT b, map_add, map_smul, hRv, smul_zero, zero_add]
  · -- Without differentiability the derivative of `R` is `0`, so the target space is trivial.
    rw [isRegularPoint_iff, mfderiv_zero_of_not_mdifferentiableAt hRd] at hR
    have : Subsingleton (TangentSpace J (R (flowOf v T p))) := ⟨fun a b ↦ by
      obtain ⟨_, ha⟩ := hR a
      obtain ⟨_, hb⟩ := hR b
      exact ha.symm.trans hb⟩
    exact isRegularPoint_iff.2
      (surjective_to_subsingleton (β := TangentSpace J (R (flowOf v T p))) _)

/-- **A `C¹` map stays `C¹` after a flow transition, read in a chart.** Let `v` be a `C¹` vector
field, `(T, p)` in its flow domain, and `q = flowOf v T p`. If `R` is `C¹` at `q`, then for every
`g : M → ℝ` the map `R ∘ flowTransition v g T p`, read in the extended chart at `p`, is `C¹` at
the point of `p`. -/
theorem ContMDiffAt.comp_flowTransition_extChartAt_symm
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hT : (T, p) ∈ flowDomain v)
    (hq : flowOf v T p = q) {R : M → N} (hR : ContMDiffAt I J 1 R q) (g : M → ℝ) :
    ContMDiffAt 𝓘(ℝ, E) J 1 (fun x ↦ R (flowTransition v g T p ((extChartAt I p).symm x)))
      (extChartAt I p p) := by
  have hσ : ContMDiffAt 𝓘(ℝ, E) I 1 (extChartAt I p).symm (extChartAt I p p) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt (extChartAt_target_mem_nhds_of_mem_interior
      (mem_extChartAt_target p) BoundarylessManifold.isInteriorPoint)
  exact (hR.comp_of_eq (contMDiffAt_one_flowTransition hv hT)
    ((flowTransition_self v g T p).trans hq)).comp_of_eq hσ (extChartAt_to_inv p)

/-- **On the level, the transition is the time map.** Let `v` be a `C¹` vector field, `(T, p)` in
its flow domain, and `g` `C¹` at `flowOf v T p` with derivative along `v` nonzero there. Then for
every `z` near `p` that the flow for time `T` carries into the level of `g` through
`flowOf v T p`, the transition `flowTransition v g T p` sends `z` to `flowOf v T z`. -/
theorem eventually_flowTransition_eq_flowOf
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hT : (T, p) ∈ flowDomain v)
    {g : M → ℝ} (hg : ContMDiffAt I 𝓘(ℝ) 1 g (flowOf v T p))
    (hgv : mvfderiv I g (flowOf v T p) (v (flowOf v T p)) ≠ 0) :
    ∀ᶠ z in 𝓝 p, g (flowOf v T z) = g (flowOf v T p) →
      flowTransition v g T p z = flowOf v T z := by
  have hpair : Tendsto (fun z : M ↦ (T, z)) (𝓝 p) (𝓝 (T, p)) :=
    (continuous_const.prodMk continuous_id).tendsto p
  filter_upwards [hpair.eventually (eventually_eq_flowHittingTime_iff hv hT hg hgv)]
    with z hz hzg
  rw [flowTransition_apply, ← hz.1 hzg]

end TauCeti

end
