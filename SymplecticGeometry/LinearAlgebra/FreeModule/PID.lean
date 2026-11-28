/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Linear forms onto the ring on a finitely generated module over a PID

A finitely generated module `M` over a principal ideal domain `R` that is not torsion has a
surjective linear form `M →ₗ[R] R`. The quotient of `M` by its torsion submodule is free of
finite rank (`Module.free_of_finite_type_torsion_free'`), and nonzero since `M` is not torsion,
so a coordinate function of one of its bases, composed with the quotient map, is onto.

## Main results

* `Module.exists_surjective_linearMap_of_not_isTorsion`: such a linear form exists.
-/

public section

open Submodule

namespace Module

variable {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M]
  [Module R M]

/-- A finitely generated module over a principal ideal domain that is not a torsion module has
a linear form onto the ring. For `R = ℤ`, a finitely generated abelian group that is not a
torsion group maps onto `ℤ`. -/
theorem exists_surjective_linearMap_of_not_isTorsion [Module.Finite R M]
    (h : ¬ IsTorsion R M) : ∃ f : M →ₗ[R] R, Function.Surjective f := by
  obtain ⟨x, hx⟩ : ∃ x : M, x ∉ torsion R M := by
    by_contra! hall
    exact h fun x ↦ (mem_torsion_iff x).1 (hall x)
  have : Nontrivial (M ⧸ torsion R M) :=
    ⟨⟨(torsion R M).mkQ x, 0, by simpa [Submodule.Quotient.mk_eq_zero] using hx⟩⟩
  let b := Free.chooseBasis R (M ⧸ torsion R M)
  obtain ⟨i⟩ := b.index_nonempty
  obtain ⟨m, hm⟩ := (torsion R M).mkQ_surjective (b i)
  refine ⟨b.coord i ∘ₗ (torsion R M).mkQ, fun r ↦ ⟨r • m, ?_⟩⟩
  simp [hm]

end Module

end
