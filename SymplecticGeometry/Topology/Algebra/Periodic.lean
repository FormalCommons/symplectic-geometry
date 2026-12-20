/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Periodicity of a joint limit

If the slices `t ↦ u (s, t)` of a map `u : α × β → X` into a Hausdorff space are eventually
periodic with period `c` along a nontrivial filter `l` on `s`, and `u (s, t') → x t` as `s` runs
along `l` and `t' → t`, then `x` is periodic with period `c`.

## Main results

* `Function.Periodic.of_tendsto_prod`: the statement above.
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

end Function.Periodic

end
