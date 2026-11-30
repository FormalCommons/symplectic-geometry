/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import TauCeti.LinearAlgebra.Projectivization.AffineChart
import Mathlib.Topology.Separation.Basic
import SymplecticGeometry.Data.Set.Finite
import SymplecticGeometry.LinearAlgebra.Projectivization.Basic

/-!
# Choosing the constants that separate the critical values of a pencil

In Donaldson's construction of Lefschetz pencils, the pencil map is changed near each of its
finitely many critical points `a`: in an affine chart `affineChart (i a)` of the projective line,
the critical value becomes `q a + c a` for a small constant `c a`, where `q a` is the value before
the change. For a Lefschetz pencil, the critical values must be pairwise distinct, and they must
also avoid finitely many prescribed points (in the construction, the two coordinate points
`[1 : 0]` and `[0 : 1]`). This file shows that constants of norm at most any `δ > 0` can be chosen
to achieve this.

## Main results

* `SymplecticGeometry.exists_injOn_affineChart_symm_add`: for finitely many indices `a`, chart
  indices `i a`, values `q a` and `δ > 0`, and a finite set `F` of points of the projective line,
  there are constants `c a` with `‖c a‖ ≤ δ` such that the points of affine coordinate
  `q a + c a` in the chart at `i a` lie outside `F` and are pairwise distinct. It follows from
  `Set.Infinite.exists_injOn_apply_notMem`, since a closed ball of positive radius is infinite
  and `c ↦ (affineChart i).symm ![v + c]` is injective
  (`Projectivization.injective_affineChart_symm_add`). A point of the affine open `U_i` whose
  affine coordinate is `w` is `(affineChart i).symm ![w]`
  (`Projectivization.eq_affineChart_symm_of_apply_zero_eq`).

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
-/

public section

open Metric Projectivization Set

open scoped LinearAlgebra.Projectivization

namespace SymplecticGeometry

/-- Over a nontrivially normed field `𝕜`, for a finite set `S` of indices, a chart index `i a` and
a value `q a` for each index, `δ > 0` and a finite set `F` of points of the projective line, there
are constants `c a` with `‖c a‖ ≤ δ` for `a ∈ S` such that the points
`(affineChart (i a)).symm ![q a + c a]`, of affine coordinate `q a + c a` in the chart at `i a`,
lie outside `F` and are pairwise distinct for `a ∈ S`. -/
theorem exists_injOn_affineChart_symm_add {𝕜 κ : Type*} [NontriviallyNormedField 𝕜]
    (S : Finset κ) {δ : ℝ} (hδ : 0 < δ) (i : κ → Fin 2) (q : κ → 𝕜)
    {F : Set (ℙ 𝕜 (Fin 2 → 𝕜))} (hF : F.Finite) :
    ∃ c : κ → 𝕜, (∀ a ∈ S, ‖c a‖ ≤ δ) ∧
      (∀ a ∈ S, (affineChart (i a)).symm ![q a + c a] ∉ F) ∧
      InjOn (fun a ↦ (affineChart (i a)).symm ![q a + c a]) S := by
  obtain ⟨c, hc, hcF, hinj⟩ :=
    (infinite_of_mem_nhds (0 : 𝕜) (closedBall_mem_nhds 0 hδ)).exists_injOn_apply_notMem S
      (g := fun a c ↦ (affineChart (i a)).symm ![q a + c])
      (fun a _ ↦ (injective_affineChart_symm_add (i a) (q a)).injOn) hF
  exact ⟨c, fun a ha ↦ mem_closedBall_zero_iff.1 (hc a ha), hcF, hinj⟩

end SymplecticGeometry

end
