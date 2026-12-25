/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Order.Filter.AtTopBot.Group
public import Mathlib.Order.Filter.Prod
import TauCeti.Topology.Order.ProjIcc

/-!
# The ends of a product in its first coordinate

Let `f : ι × α → β`, with `ι` linearly ordered, tend to `l'` as the first coordinate tends to
`-∞` and the second along a filter `l`. Stopping the first coordinate at a value `b`, that is
`(s, t) ↦ f (min s b, t)`, does not change the map for `s ≤ b`, so the stopped map has the same
limit (`Filter.Tendsto.comp_min_fst_atBot`). The same holds at `+∞` for the map started at `b`,
`(s, t) ↦ f (max s b, t)` (`Filter.Tendsto.comp_max_fst_atTop`).

These are the versions on a product of Tau Ceti's one-variable `Filter.Tendsto.comp_min_atBot`
and `Filter.Tendsto.comp_max_atTop` (`TauCeti/Topology/Order/ProjIcc.lean`), from which they are
proved.

On `G × β`, with `G` a linearly ordered additive group, the filter of `|z.1| → ∞` is the sum of
the two ends `atBot ×ˢ ⊤` and `atTop ×ˢ ⊤` (`Filter.comap_abs_fst_atTop`), so a limit as
`|z.1| → ∞` can be proved at each end separately. This is the version on a product of Mathlib's
`Filter.comap_abs_atTop`, from which it is proved.
-/

public section

open Filter

namespace Filter.Tendsto

variable {ι α β : Type*} [LinearOrder ι] {f : ι × α → β} {l : Filter α} {l' : Filter β}

/-- A map `f` on `ι × α` stopped at `b` in its first coordinate, `(s, t) ↦ f (min s b, t)`, has
the same limit as `f` as `s → -∞` and `t` tends along `l`. -/
theorem comp_min_fst_atBot (h : Tendsto f (atBot ×ˢ l) l') (b : ι) :
    Tendsto (fun q : ι × α ↦ f (min q.1 b, q.2)) (atBot ×ˢ l) l' :=
  h.comp ((tendsto_id.comp_min_atBot b).prodMap tendsto_id)

/-- A map `f` on `ι × α` started at `b` in its first coordinate, `(s, t) ↦ f (max s b, t)`, has
the same limit as `f` as `s → +∞` and `t` tends along `l`. -/
theorem comp_max_fst_atTop (h : Tendsto f (atTop ×ˢ l) l') (b : ι) :
    Tendsto (fun q : ι × α ↦ f (max q.1 b, q.2)) (atTop ×ˢ l) l' :=
  h.comp ((tendsto_id.comp_max_atTop b).prodMap tendsto_id)

end Filter.Tendsto

namespace Filter

/-- On `G × β`, the filter of `|z.1| → ∞` is the sum of the two ends, `z.1 → -∞` and
`z.1 → +∞`, with no condition on `z.2`. -/
theorem comap_abs_fst_atTop {G β : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] :
    comap (fun z : G × β ↦ |z.1|) atTop = atBot ×ˢ ⊤ ⊔ atTop ×ˢ ⊤ := by
  rw [prod_top, prod_top, ← comap_sup, ← comap_abs_atTop, comap_comap, Function.comp_def]

end Filter

end
