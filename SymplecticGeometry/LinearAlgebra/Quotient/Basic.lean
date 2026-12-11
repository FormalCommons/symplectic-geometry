/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Maps of quotient modules induced by linear maps

A linear map `f : M → M₂` and submodules `p` of `M` and `q` of `M₂` induce a map
`M ⧸ p → M₂ ⧸ q` with `[v] ↦ [f v]` only when `f` sends `p` into `q`. This file shows that the
existence of any function `c : M ⧸ p → M₂ ⧸ q` with `c [v] = [f v]`, linear or not, already
forces `p ≤ q.comap f`. For a linear `c` this is Tau Ceti's `Submodule.le_comap_of_mkQ_apply_eq`.

## Main results

* `Submodule.le_comap_of_forall_mk_eq`: a function of quotients that lifts `f` forces
  `p ≤ q.comap f`.
-/

public section

namespace Submodule

variable {R R₂ M M₂ : Type*} [Ring R] [Ring R₂] [AddCommGroup M] [Module R M] [AddCommGroup M₂]
  [Module R₂ M₂] {τ₁₂ : R →+* R₂}
  {p : Submodule R M} {q : Submodule R₂ M₂}

/-- If some function `c : M ⧸ p → M₂ ⧸ q`, not necessarily linear, satisfies `c [v] = [f v]` for
all `v`, then the (semi)linear map `f` sends `p` into `q`. -/
theorem le_comap_of_forall_mk_eq {f : M →ₛₗ[τ₁₂] M₂} {c : M ⧸ p → M₂ ⧸ q}
    (h : ∀ v, c (Quotient.mk v) = Quotient.mk (f v)) : p ≤ q.comap f := by
  intro v hv
  have := h v
  rw [(Quotient.mk_eq_zero p).2 hv, ← Quotient.mk_zero, h, map_zero] at this
  exact (Quotient.mk_eq_zero q).1 this.symm

end Submodule

end
