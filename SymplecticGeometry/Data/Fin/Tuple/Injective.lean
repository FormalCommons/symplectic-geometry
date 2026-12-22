/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Set.Function
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Injectivity of short tuples

A triple `f : Fin 3 → α` is injective exactly when its three entries are pairwise distinct
(`Fin.injective_three_iff`), and a quadruple `f : Fin 4 → α` exactly when its four entries are
pairwise distinct (`Fin.injective_four_iff`). A quadruple is injective on the complement of the
last index exactly when its first three entries are pairwise distinct
(`Fin.injOn_compl_singleton_three_iff`). The first and the last of these are the forms in which
the hypothesis of Tau Ceti's `OnePoint.crossRatio_bijective` and of the extended cross ratio arise
from an injective triple.
-/

public section

namespace Fin

variable {α : Type*}

/-- A triple is injective exactly when its three entries are pairwise distinct. -/
theorem injective_three_iff {f : Fin 3 → α} :
    Function.Injective f ↔ f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 1 ≠ f 2 := by
  refine ⟨fun h ↦ ⟨h.ne (by decide), h.ne (by decide), h.ne (by decide)⟩, ?_⟩
  rintro ⟨h01, h02, h12⟩ m n hmn
  fin_cases m <;> fin_cases n <;> simp_all [eq_comm]

/-- A quadruple is injective exactly when its four entries are pairwise distinct. -/
theorem injective_four_iff {f : Fin 4 → α} :
    Function.Injective f ↔
      f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3 ∧ f 2 ≠ f 3 := by
  refine ⟨fun h ↦ ⟨h.ne (by decide), h.ne (by decide), h.ne (by decide), h.ne (by decide),
    h.ne (by decide), h.ne (by decide)⟩, ?_⟩
  rintro ⟨h01, h02, h03, h12, h13, h23⟩ m n hmn
  fin_cases m <;> fin_cases n <;> simp_all [eq_comm]

/-- A quadruple is injective away from its last entry exactly when its first three entries are
pairwise distinct. -/
theorem injOn_compl_singleton_three_iff {f : Fin 4 → α} :
    Set.InjOn f {3}ᶜ ↔ f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 1 ≠ f 2 := by
  refine ⟨fun h ↦ ⟨h.ne (by decide) (by decide) (by decide), h.ne (by decide) (by decide)
    (by decide), h.ne (by decide) (by decide) (by decide)⟩, ?_⟩
  rintro ⟨h01, h02, h12⟩ m hm n hn hmn
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hm hn
  fin_cases m <;> fin_cases n <;> simp_all [eq_comm]

end Fin

end
