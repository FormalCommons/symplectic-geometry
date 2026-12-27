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
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Periodicity of a joint limit

If the slices `t ↦ u (s, t)` of a map `u : α × β → X` into a Hausdorff space are eventually
periodic with period `c` along a nontrivial filter `l` on `s`, and `u (s, t') → x t` as `s` runs
along `l` and `t' → t`, then `x` is periodic with period `c`.

Conversely, let `f : α × ℝ → γ` have period `c > 0` in its second coordinate and `g` have period
`c`. If `f` tends to `g t` along `l ×ˢ 𝓝[Icc 0 c] t` for every `t ∈ [0, c]`, then it also tends
to `g t` along `l ×ˢ 𝓝 t`, at the ends of `[0, c]` too. If `f` tends to `g t` along `l ×ˢ 𝓝 t`
for every `t ∈ [0, c)`, then it does so for every real `t`. If `f` tends to a filter `L` along
`l ×ˢ 𝓝 t` for every `t ∈ [0, c]`, then it tends to `L` along `l ×ˢ ⊤`, uniformly in the second
coordinate, since `[0, c]` is compact. In the same way, a property of `α × ℝ` that is invariant
under the shift by `c` in the second coordinate, and holds eventually along `l ×ˢ 𝓝 t` for every
`t ∈ [0, c]`, holds eventually along `l` at every time; one that holds at every point whose
second coordinate lies in `[0, c]` holds everywhere.

## Main results

* `Function.Periodic.of_tendsto_prod`: the first statement above.
* `Function.Periodic.tendsto_prod_nhds_of_tendsto_prod_nhdsWithin_Icc`: the second.
* `Function.Periodic.tendsto_prod_nhds_of_forall_mem_Ico`: the third.
* `Function.Periodic.tendsto_prod_top_of_forall_mem_Icc`: the fourth.
* `Function.Periodic.eventually_forall_of_forall_mem_Icc`: the fifth, from which the fourth
  follows.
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

/-- A shift by `d` in the second coordinate, under which `f` is invariant, carries convergence
within `s` at `a + d` to convergence within `(· + d) ⁻¹' s` at `a`. -/
private lemma tendsto_prod_nhdsWithin_of_add {γ : Type*} [TopologicalSpace γ] {l : Filter α}
    {f : α × ℝ → γ} {d a : ℝ} {s : Set ℝ} {y : γ} (hf : ∀ z : α × ℝ, f (z.1, z.2 + d) = f z)
    (h : Tendsto f (l ×ˢ 𝓝[s] (a + d)) (𝓝 y)) :
    Tendsto f (l ×ˢ 𝓝[(· + d) ⁻¹' s] a) (𝓝 y) := by
  have hm : Tendsto (fun p : α × ℝ ↦ (p.1, p.2 + d)) (l ×ˢ 𝓝[(· + d) ⁻¹' s] a)
      (l ×ˢ 𝓝[s] (a + d)) :=
    tendsto_id.prodMap
      ((continuous_add_const d).continuousWithinAt.tendsto_nhdsWithin (Set.mapsTo_preimage _ _))
  exact (h.comp hm).congr hf

/-- Convergence within one period gives convergence on full neighbourhoods: let `f : α × ℝ → γ`
have period `c > 0` in its second coordinate and `g` have period `c`. If `f` tends to `g t`
along `l ×ˢ 𝓝[Icc 0 c] t` for every `t ∈ [0, c]`, then it tends to `g t` along `l ×ˢ 𝓝 t` for
every `t ∈ [0, c]`. -/
theorem tendsto_prod_nhds_of_tendsto_prod_nhdsWithin_Icc {γ : Type*} [TopologicalSpace γ]
    {f : α × ℝ → γ} {g : ℝ → γ} {l : Filter α} {c : ℝ} (hg : Periodic g c) (hc : 0 < c)
    (hf : ∀ z : α × ℝ, f (z.1, z.2 + c) = f z)
    (h : ∀ t ∈ Set.Icc 0 c, Tendsto f (l ×ˢ 𝓝[Set.Icc 0 c] t) (𝓝 (g t))) {t : ℝ}
    (ht : t ∈ Set.Icc 0 c) : Tendsto f (l ×ˢ 𝓝 t) (𝓝 (g t)) := by
  have hf' (z : α × ℝ) : f (z.1, z.2 + -c) = f z := by
    simpa [← sub_eq_add_neg] using (hf (z.1, z.2 - c)).symm
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [← nhdsLE_sup_nhdsGE, prod_sup]
    refine .sup ?_ ?_
    · have h1 := tendsto_prod_nhdsWithin_of_add hf (a := 0) (by
        simpa using h c ⟨hc.le, le_rfl⟩)
      rwa [Set.preimage_add_const_Icc, zero_sub, sub_self,
        nhdsWithin_Icc_eq_nhdsLE (neg_lt_zero.2 hc), hg.eq] at h1
    · rw [← nhdsWithin_Icc_eq_nhdsGE hc]
      exact h 0 ht
  rcases ht.2.eq_or_lt with rfl | h1
  · rw [← nhdsLE_sup_nhdsGE, prod_sup]
    refine .sup ?_ ?_
    · rw [← nhdsWithin_Icc_eq_nhdsLE h0]
      exact h t ht
    · have h2 := tendsto_prod_nhdsWithin_of_add hf' (a := t) (by
        simpa using h 0 ⟨le_rfl, h0.le⟩)
      rwa [Set.preimage_add_const_Icc, sub_neg_eq_add, zero_add, sub_neg_eq_add,
        nhdsWithin_Icc_eq_nhdsGE (lt_add_of_pos_right t h0), ← hg.eq] at h2
  rw [← nhdsWithin_eq_nhds.2 (Icc_mem_nhds h0 h1)]
  exact h t ht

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

/-- A property that holds near every time of one period holds uniformly in time: let
`p : α × ℝ → Prop` be invariant under the shift by `c > 0` in its second coordinate. If `p` holds
eventually along `l ×ˢ 𝓝 t` for every `t ∈ [0, c]`, then for `a` far out along `l`, `p (a, t)`
holds for every real `t`. -/
theorem eventually_forall_of_forall_mem_Icc {p : α × ℝ → Prop} {l : Filter α} {c : ℝ}
    (hc : 0 < c) (hp : ∀ z : α × ℝ, p (z.1, z.2 + c) ↔ p z)
    (h : ∀ t ∈ Set.Icc 0 c, ∀ᶠ z in l ×ˢ 𝓝 t, p z) : ∀ᶠ a in l, ∀ t, p (a, t) := by
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 <| isCompact_Icc.mem_prod_nhdsSet_of_forall h
  filter_upwards [hA] with a ha t
  obtain ⟨y, hy, he⟩ :=
    Periodic.exists_mem_Ico₀ (f := fun t ↦ p (a, t)) (fun t ↦ propext (hp (a, t))) hc t
  rw [he]
  exact hAB (Set.mk_mem_prod ha (subset_of_mem_nhdsSet hB (Set.Ico_subset_Icc_self hy)))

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
  mem_prod_top.2 <| eventually_forall_of_forall_mem_Icc (p := (f · ∈ S)) hc
    (fun z ↦ by rw [hf]) fun t ht ↦ h t ht hS

end Function.Periodic

end
