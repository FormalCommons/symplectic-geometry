/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.Basis
import TauCeti.LinearAlgebra.Orientation.Basic

/-!
# An orientation as a signed basis orientation

Tau Ceti's `Orientation.signBasis o b : ℤˣ` is `1` when the orientation `o` is that of the basis
`b`, and `-1` otherwise. Since every orientation is that of `b` or its opposite, this unit times
the orientation of `b` is `o` (`Orientation.signBasis_smul_orientation`), and it is the only unit
with that property (`Orientation.signBasis_eq_iff_eq_smul`); in particular it is `1` exactly when
`o` is the orientation of `b` (`Orientation.signBasis_eq_one_iff`). The units act on orientations
through `Units.map (Int.castRingHom R)`, as in Tau Ceti.

The proof of `Orientation.signBasis_smul_orientation` is the case analysis that closes the proof
of Tau Ceti's `Orientation.reindex_prod_of_left_eq_zero`.
-/

public section

namespace Orientation

variable {R E ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E] [Fintype ι] [DecidableEq ι]

/-- An orientation is its sign relative to a basis times the orientation of that basis. -/
theorem signBasis_smul_orientation (o : Orientation R E ι) (b : Module.Basis ι R E) :
    Units.map (Int.castRingHom R).toMonoidHom (signBasis o b) • b.orientation = o := by
  rcases b.orientation_eq_or_eq_neg o with rfl | rfl
  · rw [signBasis_orientation, map_one, one_smul]
  · rw [signBasis_neg, signBasis_orientation, intCast_units_smul_eq_ite, ite_eq_right (by decide)]

/-- The sign of an orientation relative to a basis is the only unit that carries the orientation
of the basis to it. -/
theorem signBasis_eq_iff_eq_smul {o : Orientation R E ι} {b : Module.Basis ι R E} {u : ℤˣ} :
    signBasis o b = u ↔ o = Units.map (Int.castRingHom R).toMonoidHom u • b.orientation := by
  refine ⟨fun h ↦ h ▸ (signBasis_smul_orientation o b).symm, fun h ↦ ?_⟩
  exact intCast_units_smul_injective b.orientation ((signBasis_smul_orientation o b).trans h)

/-- The sign of an orientation relative to a basis is `1` exactly when it is the orientation of
the basis. -/
theorem signBasis_eq_one_iff {o : Orientation R E ι} {b : Module.Basis ι R E} :
    signBasis o b = 1 ↔ o = b.orientation := by
  rw [signBasis_eq_iff_eq_smul, map_one, one_smul]

end Orientation

end
