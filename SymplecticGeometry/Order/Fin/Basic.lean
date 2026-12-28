/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Interval.Set.Basic

/-!
# Intervals between the values of an antitone sequence indexed by `Fin`

An antitone map `x : Fin (n + 1) → α` takes its greatest value at `0` and its least value at
`Fin.last n`. So for each step `i : Fin n`, the open interval between `x (i + 1)` and `x i` lies
in the open interval between `x (Fin.last n)` and `x 0` (`Antitone.Ioo_succ_castSucc_subset`),
and likewise for closed intervals (`Antitone.Icc_succ_castSucc_subset`). These are the antitone
forms of Tau Ceti's `Monotone.Icc_castSucc_succ_subset`, and have the same proof.
-/

public section

open Set

/-- For an antitone `x : Fin (n + 1) → α`, every open interval `(x (i + 1), x i)` lies in
`(x (Fin.last n), x 0)`. -/
theorem Antitone.Ioo_succ_castSucc_subset {α : Type*} [Preorder α] {n : ℕ}
    {x : Fin (n + 1) → α} (hx : Antitone x) (i : Fin n) :
    Ioo (x i.succ) (x i.castSucc) ⊆ Ioo (x (Fin.last n)) (x 0) :=
  Ioo_subset_Ioo (hx (Fin.le_last _)) (hx (Fin.zero_le _))

/-- For an antitone `x : Fin (n + 1) → α`, every closed interval `[x (i + 1), x i]` lies in
`[x (Fin.last n), x 0]`. -/
theorem Antitone.Icc_succ_castSucc_subset {α : Type*} [Preorder α] {n : ℕ}
    {x : Fin (n + 1) → α} (hx : Antitone x) (i : Fin n) :
    Icc (x i.succ) (x i.castSucc) ⊆ Icc (x (Fin.last n)) (x 0) :=
  Icc_subset_Icc (hx (Fin.le_last _)) (hx (Fin.zero_le _))

end
