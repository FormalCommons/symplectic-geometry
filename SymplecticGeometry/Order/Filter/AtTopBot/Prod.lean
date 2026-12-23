/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Prod
import TauCeti.Topology.Order.ProjIcc

/-!
# Limits of a map on a product clamped in its first coordinate

Let `f : ι × α → β`, with `ι` linearly ordered, tend to `l'` as the first coordinate tends to
`-∞` and the second along a filter `l`. Stopping the first coordinate at a value `b`, that is
`(s, t) ↦ f (min s b, t)`, does not change the map for `s ≤ b`, so the stopped map has the same
limit (`Filter.Tendsto.comp_min_fst_atBot`). The same holds at `+∞` for the map started at `b`,
`(s, t) ↦ f (max s b, t)` (`Filter.Tendsto.comp_max_fst_atTop`).

These are the versions on a product of Tau Ceti's one-variable `Filter.Tendsto.comp_min_atBot`
and `Filter.Tendsto.comp_max_atTop` (`TauCeti/Topology/Order/ProjIcc.lean`), from which they are
proved.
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

end
