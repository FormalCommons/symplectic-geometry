/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Homotopy.AsymptoticCylinder
public import TauCeti.Topology.Homotopy.CylinderLoops
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Topology.Compactness.Compact
import TauCeti.Algebra.Order.Floor.Ring

/-!
# The two free homotopies of loops traced by a cylinder

Tau Ceti has two ways of reading a continuous cylinder `u : ℝ × ℝ → M`, with closed loops
`t ↦ u (s, t)` that converge to loops `γ₀` as `s → -∞` and `γ₁` as `s → ∞`, as a free homotopy of
loops:

* `TauCeti.cylinderLoopHomotopy`, from `γ₁` to `γ₀`, for convergence of the loops in `C(I, M)`
  (`TauCeti.cylinderLoops`), which passes through the loop at height `s` at the time
  `1 - sigmoid s`;
* `TauCeti.asymptoticLoopHomotopy`, from `γ₀` to `γ₁`, for convergence of `u (s, t')` to `γ₀ t`
  and `γ₁ t` as `s → ∓∞` and `t' → t` together, which passes through the loop at height
  `log (r / (1 - r))` at the time `r`.

This file compares them.

* `TauCeti.tendsto_cylinderLoops_of_forall_tendsto`: the joint convergence asked by
  `TauCeti.asymptoticLoopHomotopy` implies the convergence of the loops in `C(I, M)`, since
  `[0, 1]` is compact (Tau Ceti's `IsCompact.eventually_forall_mem_of_tendsto_prod_nhds`).
* `TauCeti.tendsto_prod_nhds_of_periodic`: for a cylinder and a limit loop that are both
  `1`-periodic in time, the joint convergence at the times in `[0, 1]` gives it at every time.
* `TauCeti.cylinderLoopHomotopy_eq_symm_asymptoticLoopHomotopy`: the two homotopies are reverse
  to each other. The sigmoid and the logit coordinate are inverse to each other, so the two
  reparametrizations of the heights of `u` by the unit interval agree. The computation of the
  reversed homotopy at the time `r` is the one in the proof of Tau Ceti's
  `TauCeti.Floer.SphericalCapClass.tendsto_rectangleIntegral_area_transportAlong_sub_area`, for
  the upper half of a cylinder.
-/

public section

open Filter Set Topology
open scoped unitInterval

namespace TauCeti

variable {M : Type*} [TopologicalSpace M] {u : ℝ × ℝ → M}

/-- **Joint convergence of a cylinder gives convergence of its loops.** If `u (s, t')` tends to
`γ t` as `s` tends along `l` and `t'` to `t` together, for every `t ∈ [0, 1]`, then the loops
`t ↦ u (s, t)` tend to `γ` along `l` in `C(I, M)`. -/
theorem tendsto_cylinderLoops_of_forall_tendsto (hu : Continuous u) {l : Filter ℝ}
    {γ : C(I, M)} (h : ∀ t : I, Tendsto u (l ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    Tendsto (cylinderLoops u hu) l (𝓝 γ) :=
  ContinuousMap.tendsto_nhds_compactOpen.2 fun _ hK _ hU hKU ↦
    hK.eventually_forall_mem_of_tendsto_prod_nhds hU (fun t _ ↦
      ((h t).comp (tendsto_id.prodMap continuous_subtypeVal.continuousAt.tendsto)).congr fun p ↦
        (cylinderLoops_apply u hu p.1 p.2).symm) hKU

/-- **Joint limits of a periodic cylinder at every time.** Let `u` and `γ` be `1`-periodic in
the time `t`. If `u (s, t')` tends to `γ t` as `s` tends along `l` and `t'` to `t` together, for
every `t ∈ [0, 1]`, then it does so for every real `t`. -/
theorem tendsto_prod_nhds_of_periodic {l : Filter ℝ} {γ : ℝ → M}
    (hu : ∀ s t, u (s, t + 1) = u (s, t)) (hγ : Function.Periodic γ 1)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto u (l ×ˢ 𝓝 t) (𝓝 (γ t))) (t : ℝ) :
    Tendsto u (l ×ˢ 𝓝 t) (𝓝 (γ t)) := by
  -- translating the time by `-⌊t⌋` moves `t` to `fract t ∈ [0, 1)` and changes neither `u`
  -- nor `γ`
  have hφ : Tendsto (fun z : ℝ × ℝ ↦ (z.1, z.2 - ⌊t⌋)) (l ×ˢ 𝓝 t) (l ×ˢ 𝓝 (Int.fract t)) := by
    rw [← Int.self_sub_floor]
    exact tendsto_fst.prodMk (((continuous_sub_right _).tendsto t).comp tendsto_snd)
  rw [← hγ.apply_fract]
  refine (h _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ |>.comp hφ).congr fun z ↦ ?_
  simpa only [Function.comp_apply, mul_one] using
    (Function.Periodic.sub_int_mul_eq (f := fun t ↦ u (z.1, t)) (hu z.1) (x := z.2) ⌊t⌋)

variable {a b : M} {γ₀ : Path a a} {γ₁ : Path b b}

/-- **The two free homotopies of loops traced by a cylinder are reverse to each other.** The free
homotopy `TauCeti.cylinderLoopHomotopy` from `γ₁` to `γ₀` swept out by the loops of `u` is the
reverse of the free homotopy `TauCeti.asymptoticLoopHomotopy` from `γ₀` to `γ₁` that they trace. -/
theorem cylinderLoopHomotopy_eq_symm_asymptoticLoopHomotopy (hu : Continuous u)
    (hper : ∀ s, u (s, 0) = u (s, 1))
    (h₀ : Tendsto (cylinderLoops u hu) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu) atTop (𝓝 γ₁.toContinuousMap))
    (h₀' : ∀ t : I, Tendsto u (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (h₁' : ∀ t : I, Tendsto u (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t))) :
    cylinderLoopHomotopy hu hper h₀ h₁ = (asymptoticLoopHomotopy hu hper h₀' h₁').symm := by
  rw [← eq_asymptoticLoopHomotopy hu hper h₀' h₁' (F := (cylinderLoopHomotopy hu hper h₀ h₁).symm)
    fun r t hr ↦ ?_, ContinuousMap.HomotopyWith.symm_symm]
  -- At the time `r`, the reversed homotopy is at the height whose sigmoid is `r`.
  rw [ContinuousMap.HomotopyWith.symm_apply]
  conv_lhs => rw [← unitInterval.sigmoid_log_div_one_sub hr.1 hr.2]
  rw [cylinderLoopHomotopy_apply_symm_sigmoid]

end TauCeti
