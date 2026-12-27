/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.ODE.ReturnMap
public import TauCeti.Geometry.Symplectic.ConleyZehnder.Parity

/-!
# The Conley–Zehnder index of the propagator of a nondegenerate loop

Let `(V, ω)` be a finite-dimensional symplectic vector space and `S` a loop of operators of `V`
whose propagator `dysonSeriesLeft S` is nondegenerate at time one
(`IsNondegenerateDysonSeriesLeft S 1`). A path of linear symplectic maps that agrees on `[0, 1]`
with the propagator starts at the identity and ends at a map without eigenvalue one, so Tau Ceti's
`TauCeti.SymplecticForm.exists_int_conleyZehnderIndex_eq_of_one` says that its Conley–Zehnder
index is an integer (`IsNondegenerateDysonSeriesLeft.exists_int_conleyZehnderIndex_eq`).
-/

public section

open TauCeti

namespace SymplecticGeometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V}

/-- A path of linear symplectic maps that agrees on `[0, 1]` with the propagator of a loop `S`
that is nondegenerate at time one has an integer Conley–Zehnder index. -/
theorem IsNondegenerateDysonSeriesLeft.exists_int_conleyZehnderIndex_eq {S : ℝ → V →L[ℝ] V}
    (hS : IsNondegenerateDysonSeriesLeft S 1) {A B : V →L[ℝ] V} (P : Path A B)
    (hP : ∀ t u v, ω (P t u) (P t v) = ω u v)
    (hPS : ∀ t : unitInterval, P t = dysonSeriesLeft S t) :
    ∃ k : ℤ, ω.conleyZehnderIndex P hP = k := by
  obtain rfl : A = 1 := by rw [← P.source, hPS, Set.Icc.coe_zero, dysonSeriesLeft_zero]
  obtain rfl : B = dysonSeriesLeft S 1 := by rw [← P.target, hPS, Set.Icc.coe_one]
  obtain ⟨k, hk, -⟩ := ω.exists_int_conleyZehnderIndex_eq_of_one P hP hS.eigenspace_one_eq_bot
  exact ⟨k, hk⟩

end SymplecticGeometry

end
