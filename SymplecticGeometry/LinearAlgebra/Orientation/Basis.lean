/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.Basis
import TauCeti.Algebra.Ring.Parity
import TauCeti.GroupTheory.Perm.Fin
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

The file also reorders a basis made of two blocks `(a, v)` and `(c, γ)` into
`(γ, a, c, v)`: the new basis has the orientation of the old one times `(-1) ^ (m₁ + 1)`, where
`m₁` is the length of `a` (`Module.Basis.exists_coe_eq_snoc_cons_append_and_orientation_eq`).
Moving `γ` to the front and then `v` to the end are cycles, whose signs Tau Ceti's
`Module.Basis.orientation_reindex_cycleRange` and
`Module.Basis.orientation_reindex_cycleRange_symm` give.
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

namespace Module.Basis

variable {R E : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E]

/-- **Reordering two blocks of a basis.** Let `B` be a basis made of `a 0, …, a (m₁ - 1)`, then
`v`, then `c 0, …, c (m₂ - 1)`, then `γ`. The vectors `γ`, the `a i`, the `c j` and `v`, in this
order, form a basis whose orientation is `(-1) ^ (m₁ + 1)` times that of `B`: moving `γ` to the
front costs `(-1) ^ (m₁ + m₂ + 1)`, and then moving `v` past the `c j` to the end costs
`(-1) ^ m₂`. -/
theorem exists_coe_eq_snoc_cons_append_and_orientation_eq {m₁ m₂ : ℕ}
    (B : Basis (Fin (m₁ + 1 + (m₂ + 1))) R E) {a : Fin m₁ → E} {v : E} {c : Fin m₂ → E} {γ : E}
    (hB : ⇑B = Fin.append (Fin.snoc a v) (Fin.snoc c γ)) :
    ∃ P : Basis (Fin (m₁ + m₂ + 1 + 1)) R E,
      ⇑P = Fin.snoc (Fin.cons γ (Fin.append a c) : Fin (m₁ + m₂ + 1) → E) v ∧
      P.orientation = (-1 : Rˣ) ^ (m₁ + 1) • (B.reindex (finCongr (by omega))).orientation := by
  have hn : m₁ + 1 + (m₂ + 1) = m₁ + m₂ + 1 + 1 := by omega
  let i : Fin (m₁ + m₂ + 1 + 1) := ⟨m₁ + 1, by omega⟩
  let σ := ((finCongr hn).trans (Fin.last _).cycleRange).trans
    (i.cycleRange.trans (Fin.last _).cycleRange.symm)
  -- The vector of `B.reindex σ` at `j` is that of `B` at `k` once `σ k = j`, read through the
  -- last cycle.
  have key : ∀ k j, (i.cycleRange ((Fin.last _).cycleRange (Fin.cast hn k)) : ℕ) =
      (Fin.last (m₁ + m₂ + 1)).cycleRange j → B.reindex σ j = B k := by
    intro k j hkj
    rw [reindex_apply, (Equiv.symm_apply_eq σ).2]
    simp only [σ, Equiv.trans_apply, finCongr_apply]
    rw [Equiv.eq_symm_apply]
    exact (Fin.ext hkj).symm
  refine ⟨B.reindex σ, ?_, ?_⟩
  · funext j
    induction j using Fin.lastCases with
    | last =>
      rw [key (Fin.castAdd _ (Fin.last m₁)), hB, Fin.append_left, Fin.snoc_last, Fin.snoc_last]
      simp only [Fin.coe_cycleRange, Fin.val_cast, Fin.val_castAdd, Fin.val_last, i]
      split_ifs <;> omega
    | cast j =>
      induction j using Fin.cases with
      | zero =>
        rw [key (Fin.natAdd _ (Fin.last m₂)), hB, Fin.append_right, Fin.snoc_last,
          Fin.snoc_castSucc, Fin.cons_zero]
        simp only [Fin.coe_cycleRange, Fin.val_cast, Fin.val_natAdd, Fin.val_last,
          Fin.val_castSucc, Fin.val_zero, i]
        split_ifs <;> omega
      | succ s =>
        induction s using Fin.addCases with
        | left t =>
          rw [key (Fin.castAdd _ (Fin.castSucc t)), hB, Fin.append_left, Fin.snoc_castSucc,
            Fin.snoc_castSucc, Fin.cons_succ, Fin.append_left]
          simp only [Fin.coe_cycleRange, Fin.val_cast, Fin.val_castAdd, Fin.val_last,
            Fin.val_castSucc, Fin.val_succ, i]
          split_ifs <;> omega
        | right t =>
          rw [key (Fin.natAdd _ (Fin.castSucc t)), hB, Fin.append_right, Fin.snoc_castSucc,
            Fin.snoc_castSucc, Fin.cons_succ, Fin.append_right]
          simp only [Fin.coe_cycleRange, Fin.val_cast, Fin.val_natAdd, Fin.val_last,
            Fin.val_castSucc, Fin.val_succ, i]
          split_ifs <;> omega
  · rw [show B.reindex σ = (((B.reindex (finCongr hn)).reindex (Fin.last _).cycleRange).reindex
        i.cycleRange).reindex (Fin.last _).cycleRange.symm from
        eq_of_apply_eq fun _ ↦ by simp [σ, reindex_apply],
      orientation_reindex_cycleRange_symm, orientation_reindex_cycleRange,
      orientation_reindex_cycleRange, smul_smul, smul_smul, mul_right_comm,
      TauCeti.neg_one_pow_mul_neg_one_pow, one_mul]

end Module.Basis

end
