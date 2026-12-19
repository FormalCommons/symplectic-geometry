/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Sort

/-!
# Increasing enumerations of images

Mathlib's `StrictMonoOn.map_finsetSort` says that sorting the image of a finset along a map that is
increasing on it gives the image of the sorted list. This file states the same for the increasing
enumeration `Finset.orderEmbOfFin`.

## Main results

* `Finset.orderEmbOfFin_map_of_strictMonoOn`: the increasing enumeration of `s.map e`, for an
  embedding `e` that is increasing on `s`, is `e` applied to that of `s`.
-/

public section

namespace Finset

/-- The increasing enumeration of the image of `s` along an embedding `e` that is increasing on
`s` is the image of the increasing enumeration of `s`. -/
theorem orderEmbOfFin_map_of_strictMonoOn {α β : Type*} [LinearOrder α] [LinearOrder β]
    {s : Finset α} {e : α ↪ β} (he : StrictMonoOn e s) {k : ℕ} (h : #(s.map e) = k)
    (i : Fin k) :
    (s.map e).orderEmbOfFin h i = e (s.orderEmbOfFin (by rwa [card_map] at h) i) := by
  refine (congrFun (orderEmbOfFin_unique h (f := fun i ↦ e (s.orderEmbOfFin _ i))
    (fun i ↦ mem_map_of_mem _ (orderEmbOfFin_mem ..)) fun i j hij ↦ ?_) i).symm
  exact he (orderEmbOfFin_mem ..) (orderEmbOfFin_mem ..) ((orderEmbOfFin _ _).strictMono hij)

end Finset

end
