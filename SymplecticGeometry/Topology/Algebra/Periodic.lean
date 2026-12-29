/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Field.Periodic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Algebra.Ring.Real
import TauCeti.Topology.Instances.Real.Periodic

/-!
# Periodicity of a joint limit

If the slices `t ↦ u (s, t)` of a map `u : α × β → X` into a Hausdorff space are eventually
periodic with period `c` along a nontrivial filter `l` on `s`, and `u (s, t') → x t` as `s` runs
along `l` and `t' → t`, then `x` is periodic with period `c`.

Conversely, let `f : α × ℝ → γ` have period `c > 0` in its second coordinate and `g` have period
`c`. If `f` tends to `g t` along `l ×ˢ 𝓝 t`
for every `t ∈ [0, c)`, then it does so for every real `t`. If `f` tends to a filter `L` along
`l ×ˢ 𝓝 t` for every `t ∈ [0, c]`, then it tends to `L` along `l ×ˢ ⊤`, uniformly in the second
coordinate, since `[0, c]` is compact; the proof applies Tau Ceti's
`TauCeti.eventually_forall_of_periodic_of_forall_eventually_prod_nhds` to the property `f · ∈ S`.
A property of `α × ℝ` that is invariant under the shift by `c` in the second coordinate, and holds
at every point whose second coordinate lies in `[0, c]`, holds everywhere.

## Main results

* `Function.Periodic.of_tendsto_prod`: the first statement above.
* `Function.Periodic.tendsto_prod_nhds_of_forall_mem_Ico`: the second.
* `Function.Periodic.tendsto_prod_top_of_forall_mem_Icc`: the third.
* `Function.Periodic.forall_of_forall_mem_Icc`: the last.
-/

public section

open Filter Topology

namespace Function.Periodic

variable {α β X : Type*} [TopologicalSpace β] [Add β] [ContinuousAdd β] [TopologicalSpace X]
  [T2Space X]

/-- A joint limit of eventually `c`-periodic slices is `c`-periodic: if `t ↦ u (s, t)` has period
`c` for `s` far out along a nontrivial filter `l`, and `u` tends to `x t` along `l ×ˢ 𝓝 t` for
every `t`, then `x` has period `c`. -/
theorem of_tendsto_prod {l : Filter α} [l.NeBot] {u : α × β → X} {x : β → X} {c : β}
    (hu : ∀ᶠ s in l, Periodic (fun t ↦ u (s, t)) c) (hx : ∀ t, Tendsto u (l ×ˢ 𝓝 t) (𝓝 (x t))) :
    Periodic x c := fun t ↦ by
  have hm : Tendsto (fun p : α × β ↦ (p.1, p.2 + c)) (l ×ˢ 𝓝 t) (l ×ˢ 𝓝 (t + c)) :=
    tendsto_fst.prodMk (tendsto_snd.add_const c)
  refine tendsto_nhds_unique (((hx (t + c)).comp hm).congr' ?_) (hx t)
  filter_upwards [hu.prod_inl (𝓝 t)] with p hp
  exact hp p.2

/-- Convergence on full neighbourhoods over one period gives it at every time: let `f : α × ℝ → γ`
have period `c > 0` in its second coordinate and `g` have period `c`. If `f` tends to `g t` along
`l ×ˢ 𝓝 t` for every `t ∈ [0, c)`, then it does so for every real `t`. -/
theorem tendsto_prod_nhds_of_forall_mem_Ico {γ : Type*} [TopologicalSpace γ] {f : α × ℝ → γ}
    {g : ℝ → γ} {l : Filter α} {c : ℝ} (hg : Periodic g c) (hc : 0 < c)
    (hf : ∀ z : α × ℝ, f (z.1, z.2 + c) = f z)
    (h : ∀ t ∈ Set.Ico 0 c, Tendsto f (l ×ˢ 𝓝 t) (𝓝 (g t))) (t : ℝ) :
    Tendsto f (l ×ˢ 𝓝 t) (𝓝 (g t)) := by
  -- translating the time by an integer multiple of `c` moves `t` into `[0, c)`
  set n := toIcoDiv hc 0 t
  have hmem : t - n • c ∈ Set.Ico 0 c := by
    simpa only [zero_add] using sub_toIcoDiv_zsmul_mem_Ico hc 0 t
  have hφ : Tendsto (fun z : α × ℝ ↦ (z.1, z.2 - n • c)) (l ×ˢ 𝓝 t) (l ×ˢ 𝓝 (t - n • c)) :=
    by simpa only [sub_eq_add_neg] using tendsto_fst.prodMk (tendsto_snd.add_const (-(n • c)))
  rw [← hg.sub_zsmul_eq n]
  exact ((h _ hmem).comp hφ).congr fun z ↦
    Periodic.sub_zsmul_eq (f := fun t ↦ f (z.1, t)) (fun t ↦ hf (z.1, t)) n

/-- A property that holds over one period holds at every time: let `p : α × ℝ → Prop` be invariant
under the shift by `c > 0` in its second coordinate. If `p (a, t)` holds for every `a` and every
`t ∈ [0, c]`, then `p` holds everywhere. -/
theorem forall_of_forall_mem_Icc {p : α × ℝ → Prop} {c : ℝ} (hc : 0 < c)
    (hp : ∀ z : α × ℝ, p (z.1, z.2 + c) ↔ p z) (h : ∀ a, ∀ t ∈ Set.Icc 0 c, p (a, t))
    (z : α × ℝ) : p z := by
  obtain ⟨a, t⟩ := z
  obtain ⟨y, hy, he⟩ :=
    Periodic.exists_mem_Ico₀ (f := fun t ↦ p (a, t)) (fun t ↦ propext (hp (a, t))) hc t
  rw [show p (a, t) = p (a, y) from he]
  exact h a y (Set.Ico_subset_Icc_self hy)

/-- Convergence at every time of one period is uniform in time: let `f : α × ℝ → γ` have period
`c > 0` in its second coordinate. If `f` tends to `L` along `l ×ˢ 𝓝 t` for every `t ∈ [0, c]`,
then it tends to `L` along `l ×ˢ ⊤`. -/
theorem tendsto_prod_top_of_forall_mem_Icc {γ : Type*} {f : α × ℝ → γ} {l : Filter α}
    {L : Filter γ} {c : ℝ} (hc : 0 < c) (hf : ∀ z : α × ℝ, f (z.1, z.2 + c) = f z)
    (h : ∀ t ∈ Set.Icc 0 c, Tendsto f (l ×ˢ 𝓝 t) L) : Tendsto f (l ×ˢ ⊤) L := fun S hS ↦
  mem_prod_top.2 <| TauCeti.eventually_forall_of_periodic_of_forall_eventually_prod_nhds hc
    (p := (f · ∈ S)) (fun a t ↦ congrArg (· ∈ S) (hf (a, t))) fun t ht ↦ h t ht hS

end Function.Periodic

end
