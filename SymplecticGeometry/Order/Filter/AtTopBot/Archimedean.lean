/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Interval.Finset.Nat
import SymplecticGeometry.Order.SuccPred.LinearLocallyFinite

/-!
# Strictly increasing sequences tending to infinity

In an archimedean linearly ordered ring, a set `C` whose part below each level is finite, and
which lies above `a`, is contained in the range of a strictly increasing sequence that starts at
`a` and tends to `+∞` (`exists_strictMono_tendsto_atTop_subset_range`).

The sequence enumerates `C ∪ {a + n | n : ℕ}` in increasing order: this set is infinite, and its
part below each level is finite, so it is order isomorphic to `ℕ`
(`Set.Infinite.nonempty_orderIso_nat_of_finite_inter_Iic`); its least element is `a`.

In a linearly ordered field, the terms of a strictly increasing sequence `v` tending to `+∞` that
lie in an interval `(r, u)` can be moved down into a smaller interval `(r, r')`, with the other
terms kept, so that the new sequence still increases strictly and tends to `+∞`
(`StrictMono.exists_strictMono_tendsto_atTop_mem_Ioo_of_mem_Ioo`). The terms in `(r, u)` are
moved by the increasing affine map `x ↦ r + (r' - r) / (u - r) * (x - r)`, which sends `(r, u)`
into `(r, r')`; the map that is this one on `(r, u)` and the identity elsewhere is strictly
increasing.
-/

public section

open Filter Set

variable {α : Type*} [Ring α] [LinearOrder α] [IsStrictOrderedRing α] [Archimedean α]

/-- In an archimedean linearly ordered ring, a set `C` lying above `a`, whose part below each
level is finite, is contained in the range of a strictly increasing sequence `u` with `u 0 = a`
that tends to `+∞`. -/
theorem exists_strictMono_tendsto_atTop_subset_range {C : Set α} {a : α}
    (hC : ∀ r, (C ∩ Iic r).Finite) (ha : ∀ x ∈ C, a ≤ x) :
    ∃ u : ℕ → α, StrictMono u ∧ Tendsto u atTop atTop ∧ u 0 = a ∧ C ⊆ range u := by
  set S : Set α := C ∪ range fun n : ℕ ↦ a + n
  have haS : a ∈ S := Or.inr ⟨0, by simp⟩
  have hnS (n : ℕ) : a + n ∈ S := Or.inr ⟨n, rfl⟩
  have hle : ∀ x ∈ S, a ≤ x := by
    rintro x (hx | ⟨n, rfl⟩)
    · exact ha x hx
    · simp
  have hfin (r : α) : (S ∩ Iic r).Finite := by
    obtain ⟨N, hN⟩ := exists_nat_ge (r - a)
    refine (hC r).union ((finite_Iic N).image fun n : ℕ ↦ a + n) |>.subset ?_
    rintro x ⟨hx | ⟨n, rfl⟩, hxr⟩
    · exact Or.inl ⟨hx, hxr⟩
    · refine Or.inr ⟨n, mem_Iic.2 ?_, rfl⟩
      exact Nat.cast_le.1 ((le_sub_iff_add_le'.2 (mem_Iic.1 hxr)).trans hN)
  obtain ⟨e⟩ := Infinite.nonempty_orderIso_nat_of_finite_inter_Iic
    (infinite_of_injective_forall_mem (fun m n h ↦ by simpa using h) hnS) hfin
  refine ⟨fun n ↦ e.symm n, Subtype.val_strictMono _ |>.comp e.symm.strictMono, ?_, ?_,
    fun x hx ↦ ⟨e ⟨x, Or.inl hx⟩, by simp⟩⟩
  · refine (Subtype.val_monotone _ |>.comp e.symm.monotone).tendsto_atTop_atTop fun r ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (r - a)
    refine ⟨e ⟨a + n, hnS n⟩, ?_⟩
    rw [Function.comp_apply, e.symm_apply_apply]
    exact sub_le_iff_le_add'.1 hn
  · -- `e.symm 0` is the least element of `S`, and `a` is one.
    refine le_antisymm ?_ (hle _ (e.symm 0).property)
    simpa using Subtype.coe_le_coe.2 (e.symm.monotone (Nat.zero_le (e ⟨a, haS⟩)))

/-- **Moving the terms in an interval down.** For a strictly increasing sequence `v` tending to
`+∞` in a linearly ordered field, and `r < r' ≤ u`, there is a strictly increasing sequence `v'`
tending to `+∞` that agrees with `v` at every `j` with `v j ∉ (r, u)`, and that, at every `j`
with `v j ∈ (r, u)`, lies in `(r, r')` and is at most `v j`. -/
theorem StrictMono.exists_strictMono_tendsto_atTop_mem_Ioo_of_mem_Ioo {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {v : ℕ → K} (hv : StrictMono v)
    (hvt : Tendsto v atTop atTop) {r r' u : K} (hrr' : r < r') (hr'u : r' ≤ u) :
    ∃ v' : ℕ → K, StrictMono v' ∧ Tendsto v' atTop atTop ∧
      (∀ j, v j ∉ Ioo r u → v' j = v j) ∧ ∀ j, v j ∈ Ioo r u → v' j ∈ Ioo r r' ∧ v' j ≤ v j := by
  have hru : 0 < u - r := sub_pos.2 (hrr'.trans_le hr'u)
  set l := (r' - r) / (u - r)
  have hl : 0 < l := div_pos (sub_pos.2 hrr') hru
  have hl₁ : l ≤ 1 := (div_le_one hru).2 (sub_le_sub_right hr'u r)
  have hlu : l * (u - r) = r' - r := div_mul_cancel₀ _ hru.ne'
  -- The map that moves `(r, u)` into `(r, r')` and fixes the rest.
  set φ : K → K := fun x ↦ if x ∈ Ioo r u then r + l * (x - r) else x
  have hφin (x : K) (hx : x ∈ Ioo r u) : φ x = r + l * (x - r) :=
    ite_eq_left_iff.2 fun h ↦ absurd hx h
  have hφout (x : K) (hx : x ∉ Ioo r u) : φ x = x :=
    ite_eq_right_iff.2 fun h ↦ absurd h hx
  have hφ (x : K) (hx : x ∈ Ioo r u) : φ x ∈ Ioo r r' ∧ φ x ≤ x := by
    rw [hφin x hx]
    refine ⟨⟨lt_add_of_pos_right r (mul_pos hl (sub_pos.2 hx.1)), ?_⟩, ?_⟩
    · nlinarith [hx.2]
    · nlinarith [hx.1]
  have hφmono : StrictMono φ := by
    intro x y hxy
    by_cases hx : x ∈ Ioo r u <;> by_cases hy : y ∈ Ioo r u
    · rw [hφin x hx, hφin y hy]
      exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy r) hl) r
    · -- `u ≤ y`, since `r < x < y`.
      have hyu : u ≤ y := not_lt.1 fun h ↦ hy ⟨hx.1.trans hxy, h⟩
      rw [hφout y hy]
      exact (hφ x hx).1.2.trans_le (hr'u.trans hyu)
    · -- `x ≤ r`, since `x < y < u`.
      have hxr : x ≤ r := not_lt.1 fun h ↦ hx ⟨h, hxy.trans hy.2⟩
      rw [hφout x hx]
      exact hxr.trans_lt (hφ y hy).1.1
    · rwa [hφout x hx, hφout y hy]
  refine ⟨φ ∘ v, hφmono.comp hv, ?_, fun j hj ↦ hφout _ hj, fun j hj ↦ hφ _ hj⟩
  refine hvt.congr' ?_
  filter_upwards [hvt.eventually_ge_atTop u] with j hj
  exact (hφout _ fun h ↦ (not_lt.2 hj) h.2).symm

end
