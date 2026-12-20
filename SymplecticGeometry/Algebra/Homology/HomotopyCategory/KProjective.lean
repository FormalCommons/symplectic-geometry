/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
import TauCeti.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Cocycles from a K-projective complex to an acyclic complex

If `K` is a K-projective cochain complex and `L` is acyclic, every cocycle in the complex of
morphisms from `K` to `L` is a coboundary (`CochainComplex.IsKProjective.eq_δ_of_cocycle`).
This is the dual of Mathlib's `CochainComplex.IsKInjective.eq_δ_of_cocycle`, whose proof it
follows: an `n`-cocycle is a morphism from `K` to the shift `L⟦n⟧`, which is acyclic again
(Tau Ceti's `CochainComplex.acyclic_shift_iff`), and a homotopy from that morphism to zero gives
the cochain.
-/

public section

namespace CochainComplex

open CategoryTheory HomComplex

variable {C : Type*} [Category* C] [Abelian C]

/-- Every cocycle of degree `n` from a K-projective cochain complex to an acyclic one is the
coboundary of a cochain of degree `m`, where `m + 1 = n`. -/
lemma IsKProjective.eq_δ_of_cocycle {K L : CochainComplex C ℤ} {n : ℤ}
    (z : Cocycle K L n) [K.IsKProjective] (hL : L.Acyclic) (m : ℤ) (hm : m + 1 = n) :
    ∃ (α : Cochain K L m), δ m n α = z.val := by
  obtain ⟨φ, hφ⟩ := (Cocycle.equivHom ..).surjective (z.rightShift n 0 (zero_add n))
  rw [Cocycle.ext_iff] at hφ
  dsimp at hφ
  obtain ⟨h⟩ := IsKProjective.nonempty_homotopy_zero φ ((L.acyclic_shift_iff n).2 hL)
  obtain ⟨f, hf⟩ := Cochain.equivHomotopy _ _ h
  simp only [Cochain.ofHom_zero, add_zero] at hf
  refine ⟨n.negOnePow • Cochain.rightUnshift f m (by lia), ?_⟩
  apply (Cochain.rightShiftAddEquiv _ _ _ n 0 (by simp)).injective
  dsimp
  rw [← hφ, hf, δ_units_smul, Cochain.rightShift_units_smul,
    Cochain.δ_rightUnshift _ _ _ _ 0 (by simp)]
  simp [smul_smul]

end CochainComplex

end
