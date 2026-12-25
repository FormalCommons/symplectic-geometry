/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Tactic.Ring
import TauCeti.Topology.Algebra.Order.Field

/-!
# Ratios of scales tending to zero from above

When a second scale `ε'ₙ` tends to `0⁺` and a first scale `εₙ` is eventually positive, the
composed scale `εₙ ε'ₙ` is small against `εₙ`: for every `k > 0`, the ratio `k (εₙ ε'ₙ) / εₙ`
tends to `0⁺`. This is the ratio of an inner scale to an outer one when a rescaling at scales
`εₙ` is rescaled again at scales `ε'ₙ`, as for the levels of a bubble tree.

## Main results

* `Filter.Tendsto.const_mul_mul_div_nhdsGT_zero`: if `ε' → 0⁺` along `l`, `ε` is eventually
  positive along `l` and `k > 0`, then `k (ε ε') / ε → 0⁺` along `l`.

The proof applies Tau Ceti's `TauCeti.tendsto_mul_nhdsGT_zero` to the constant scales `k`.
-/

public section

open Filter Topology

namespace Filter.Tendsto

/-- **The ratio of a composed scale to its outer scale.** If `ε' → 0⁺` along `l`, the scales
`ε` are eventually positive along `l` and `k > 0`, then the ratio `k (ε ε') / ε` of `k` times the
composed scale to the scale `ε` tends to `0⁺` along `l`. -/
theorem const_mul_mul_div_nhdsGT_zero {𝕜 ι : Type*} [Semifield 𝕜] [Preorder 𝕜]
    [PosMulStrictMono 𝕜] [TopologicalSpace 𝕜] [ContinuousMul 𝕜] {l : Filter ι} {ε ε' : ι → 𝕜}
    {k : 𝕜} (hε' : Tendsto ε' l (𝓝[>] 0)) (hε : ∀ᶠ n in l, 0 < ε n) (hk : 0 < k) :
    Tendsto (fun n ↦ k * (ε n * ε' n) / ε n) l (𝓝[>] 0) :=
  (TauCeti.tendsto_mul_nhdsGT_zero (.of_forall fun _ ↦ hk) tendsto_const_nhds hε').congr'
    (hε.mono fun n hn ↦ by rw [eq_div_iff hn.ne']; ring)

end Filter.Tendsto

end
