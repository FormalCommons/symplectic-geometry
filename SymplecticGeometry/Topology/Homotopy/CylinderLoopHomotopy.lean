/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Homotopy.AsymptoticCylinder
public import TauCeti.Topology.Homotopy.AddCircle
public import TauCeti.Topology.Homotopy.CylinderLoops
import SymplecticGeometry.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.UniformSpace.UniformConvergence.Periodic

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
* `TauCeti.tendstoUniformly_comp_of_forall_tendsto`: the uniform form of this convergence, for a
  cylinder of period `1` in `t` read through a continuous map into a uniform space: its loops
  converge uniformly on all of `ℝ`. They do on `[0, 1]` by
  `IsCompact.tendstoUniformlyOn_of_forall_tendsto`, and so on `ℝ` by Tau Ceti's
  `Function.Periodic.tendstoUniformly_of_tendstoUniformlyOn_Icc`.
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

/-- **Joint convergence of a periodic cylinder gives uniform convergence of its loops.** Let
`w : ℝ × ℝ → X` be of period `1` in `t`, and suppose that `w (s, t')` tends to the value of the
loop of `x` at `t` as `s` tends along `l` and `t'` to `t` together, for every `t ∈ [0, 1]`. Then,
read through a continuous map `e` into a uniform space, the loops `t ↦ e (w (s, t))` tend to
`t ↦ e (x t)` uniformly on `ℝ` as `s` tends along `l`. -/
theorem tendstoUniformly_comp_of_forall_tendsto {X F : Type*} [TopologicalSpace X]
    [UniformSpace F] {e : X → F} (he : Continuous e) {w : ℝ × ℝ → X}
    (hper : ∀ s t, w (s, t + 1) = w (s, t)) {x : C(AddCircle (1 : ℝ), X)} {l : Filter ℝ}
    (h : ∀ t : I, Tendsto w (l ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t))) :
    TendstoUniformly (fun s t ↦ e (w (s, t))) (fun t ↦ e (x t)) l := by
  refine Function.Periodic.tendstoUniformly_of_tendstoUniformlyOn_Icc (fun s t ↦ by
    simp only [hper]) (fun t ↦ by simp only [AddCircle.coe_add_period]) one_pos
    (isCompact_Icc.tendstoUniformlyOn_of_forall_tendsto fun t ht ↦ ?_)
  have hx : x t = x.toLoop ⟨t, ht⟩ := by rw [ContinuousMap.toLoop_apply, mul_one]
  rw [hx]
  exact (he.tendsto _).comp ((h ⟨t, ht⟩).mono_left (Filter.prod_mono le_rfl nhdsWithin_le_nhds))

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
