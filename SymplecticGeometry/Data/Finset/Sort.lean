/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Finset.Sort
import TauCeti.Data.Finset.Sort
import SymplecticGeometry.Data.Finset.Card
import SymplecticGeometry.Data.Finset.Preimage

/-!
# Increasing enumerations of images, of subsets and of sets with an element removed

Mathlib's `StrictMonoOn.map_finsetSort` says that sorting the image of a finset along a map that is
increasing on it gives the image of the sorted list. This file states the same for the increasing
enumeration `Finset.orderEmbOfFin`, and describes a finset with one element, given by its index,
removed: its cardinality and its increasing enumeration. It also describes the subsets of a finset
`t` of `m` elements as the images of the subsets of `Fin m` under the increasing enumeration
of `t`. Finally, Mathlib's increasing enumeration `Fintype.orderIsoFinOfCardEq` of a finset, seen
as a type, is `Finset.orderIsoOfFin`.

## Main results

* `Finset.orderIsoFinOfCardEq_eq_orderIsoOfFin`: `Fintype.orderIsoFinOfCardEq` on a finset `s`,
  seen as a type, is `Finset.orderIsoOfFin`, the only order isomorphism from `Fin k` onto `s`.
* `Finset.coe_orderIsoFinOfCardEq_apply`: pointwise, `Fintype.orderIsoFinOfCardEq` on `s` is
  the increasing enumeration `Finset.orderEmbOfFin` of `s`.
* `Finset.orderEmbOfFin_map_of_strictMonoOn`: the increasing enumeration of `s.map e`, for an
  embedding `e` that is increasing on `s`, is `e` applied to that of `s`.
* `Finset.card_erase_orderEmbOfFin`: removing the `i`-th smallest element of a set of `m + 1`
  elements leaves `m` elements.
* `Finset.orderEmbOfFin_erase_orderEmbOfFin`: removing the `i`-th smallest element of `s` leaves
  the elements of `s` at the positions `i.succAbove l`. It specializes Tau Ceti's
  `Finset.removeNth_orderEmbOfFin_symm_eq` to an element given by its index.
* `Finset.removeNth_orderEmbOfFin`: dropping the `i`-th entry of the increasing enumeration of `s`
  gives the increasing enumeration of `s` with its `i`-th smallest element removed: Tau Ceti's
  `Finset.removeNth_orderEmbOfFin_symm_eq` for an element given by its index.
* `Finset.map_preimage_orderEmbOfFin`: a subset of `t` is the image of the positions of its
  elements.
* `Finset.map_compl_orderEmbOfFin`: the image of the complement of a set of positions is the
  rest of `t`.
* `Finset.eq_univ_of_card_ulift_fin`: a finset of `ULift (Fin n)` with `n` elements is all of
  it.
* `Finset.orderEmbOfFin_univ_ulift`: the increasing enumeration of a finset of
  `ULift (Fin (n + 1))` with `n + 1` elements is `ULift.up`.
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

/-- Mathlib's increasing enumeration `Fintype.orderIsoFinOfCardEq` of a finset `s` of a linear
order, seen as a type, is `Finset.orderIsoOfFin`: there is only one order isomorphism
`Fin k ≃o s`. -/
theorem orderIsoFinOfCardEq_eq_orderIsoOfFin {α : Type*} [LinearOrder α] {s : Finset α} {k : ℕ}
    (h : Fintype.card s = k) :
    Fintype.orderIsoFinOfCardEq s h = s.orderIsoOfFin ((Fintype.card_coe s).symm.trans h) :=
  Subsingleton.elim _ _

/-- The increasing enumeration `Fintype.orderIsoFinOfCardEq` of a finset `s` of a linear order,
seen as a type, is the increasing enumeration `Finset.orderEmbOfFin` of `s`. -/
@[simp]
theorem coe_orderIsoFinOfCardEq_apply {α : Type*} [LinearOrder α] {s : Finset α} {k : ℕ}
    (h : Fintype.card s = k) (i : Fin k) :
    (Fintype.orderIsoFinOfCardEq s h i : α) =
      s.orderEmbOfFin ((Fintype.card_coe s).symm.trans h) i := by
  rw [orderIsoFinOfCardEq_eq_orderIsoOfFin, coe_orderIsoOfFin_apply]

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

/-- Removing the `i`-th entry from the increasing enumeration of a finite set of a linear order
gives the increasing enumeration of the set with its `i`-th smallest element removed. This is Tau
Ceti's `Finset.removeNth_orderEmbOfFin_symm_eq` with the removed element given by its index. -/
theorem removeNth_orderEmbOfFin {α : Type*} [LinearOrder α] {s : Finset α} {m : ℕ}
    (h : #s = m + 1) (i : Fin (m + 1)) (h' : #(s.erase (s.orderEmbOfFin h i)) = m) :
    i.removeNth (s.orderEmbOfFin h) = (s.erase (s.orderEmbOfFin h i)).orderEmbOfFin h' := by
  ext l
  simp [Fin.removeNth_apply, orderEmbOfFin_erase_orderEmbOfFin h i h']

/-- The image of a set of positions under the increasing enumeration of `t` is contained in
`t`. -/
theorem map_orderEmbOfFin_subset {α : Type*} [LinearOrder α] {t : Finset α} {m : ℕ}
    (h : #t = m) (c : Finset (Fin m)) : c.map (t.orderEmbOfFin h).toEmbedding ⊆ t := fun a ha ↦ by
  obtain ⟨i, -, rfl⟩ := mem_map.1 ha
  exact orderEmbOfFin_mem _ _ i

/-- If `u ⊆ t`, then `u` is the image, under the increasing enumeration of `t`, of the positions
of its elements. -/
theorem map_preimage_orderEmbOfFin {α : Type*} [LinearOrder α] {t u : Finset α} {m : ℕ}
    (h : #t = m) (hu : u ⊆ t) :
    (u.preimage (t.orderEmbOfFin h) (t.orderEmbOfFin h).injective.injOn).map
      (t.orderEmbOfFin h).toEmbedding = u :=
  map_preimage_of_subset_range fun x hx ↦ by simpa [range_orderEmbOfFin] using hu hx

/-- The image under the increasing enumeration of `t` of the complement of `c` is `t` minus the
image of `c`. -/
theorem map_compl_orderEmbOfFin {α : Type*} [LinearOrder α] {t : Finset α} {m : ℕ} (h : #t = m)
    (c : Finset (Fin m)) :
    cᶜ.map (t.orderEmbOfFin h).toEmbedding = t \ c.map (t.orderEmbOfFin h).toEmbedding := by
  rw [compl_eq_univ_sdiff, map_sdiff, map_orderEmbOfFin_univ]

/-- A finset of `ULift (Fin n)` with `n` elements is all of it. -/
theorem eq_univ_of_card_ulift_fin.{u} {n : ℕ} {s : Finset (ULift.{u} (Fin n))} (h : #s = n) :
    s = univ :=
  eq_univ_of_card s (by rw [h, Fintype.card_ulift, Fintype.card_fin])

/-- A finset of `ULift (Fin (n + 1))` with `n + 1` elements is all of it, so its elements, listed
in increasing order, are `ULift.up i` for `i : Fin (n + 1)`, in the order of `i`. -/
theorem orderEmbOfFin_univ_ulift.{u} {n : ℕ} {s : Finset (ULift.{u} (Fin (n + 1)))}
    (h : #s = n + 1) (i : Fin (n + 1)) : s.orderEmbOfFin h i = ULift.up i :=
  congrFun (orderEmbOfFin_unique h
    (fun _ => eq_univ_of_card_ulift_fin h ▸ mem_univ _)
    (fun _ _ hij => ULift.up_lt.mpr hij)).symm i

end Finset

end
