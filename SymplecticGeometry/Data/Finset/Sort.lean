/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Sort
import TauCeti.Data.Finset.Sort
import SymplecticGeometry.Data.Finset.Card

/-!
# Increasing enumerations of images and of sets with an element removed

Mathlib's `StrictMonoOn.map_finsetSort` says that sorting the image of a finset along a map that is
increasing on it gives the image of the sorted list. This file states the same for the increasing
enumeration `Finset.orderEmbOfFin`, and describes a finset with one element, given by its index,
removed: its cardinality and its increasing enumeration.

## Main results

* `Finset.orderEmbOfFin_map_of_strictMonoOn`: the increasing enumeration of `s.map e`, for an
  embedding `e` that is increasing on `s`, is `e` applied to that of `s`.
* `Finset.card_erase_orderEmbOfFin`: removing the `i`-th smallest element of a set of `m + 1`
  elements leaves `m` elements.
* `Finset.orderEmbOfFin_erase_orderEmbOfFin`: removing the `i`-th smallest element of `s` leaves
  the elements of `s` at the positions `i.succAbove l`. It specializes Tau Ceti's
  `Finset.removeNth_orderEmbOfFin_symm_eq` to an element given by its index.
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

/-- Removing the `i`-th smallest element of a finite set of `m + 1` elements of a linear order
leaves `m` elements. -/
theorem card_erase_orderEmbOfFin {α : Type*} [LinearOrder α] {s : Finset α} {m : ℕ}
    (h : #s = m + 1) (i : Fin (m + 1)) : #(s.erase (s.orderEmbOfFin h i)) = m :=
  card_erase_of_mem_of_card_eq_add_one (orderEmbOfFin_mem ..) h

/-- Removing the `i`-th smallest element of a finite set of a linear order: the `l`-th smallest
element of what remains is the `i.succAbove l`-th smallest element of the set. This is Tau Ceti's
`Finset.removeNth_orderEmbOfFin_symm_eq` for the element `s.orderEmbOfFin h i`. -/
theorem orderEmbOfFin_erase_orderEmbOfFin {α : Type*} [LinearOrder α] {s : Finset α} {m : ℕ}
    (h : #s = m + 1) (i : Fin (m + 1)) (h' : #(s.erase (s.orderEmbOfFin h i)) = m)
    (l : Fin m) :
    (s.erase (s.orderEmbOfFin h i)).orderEmbOfFin h' l = s.orderEmbOfFin h (i.succAbove l) := by
  rw [← removeNth_orderEmbOfFin_symm_eq _ s (s.orderEmbOfFin_mem h i) h h']
  simp [Fin.removeNth, ← coe_orderIsoOfFin_apply]

end Finset

end
