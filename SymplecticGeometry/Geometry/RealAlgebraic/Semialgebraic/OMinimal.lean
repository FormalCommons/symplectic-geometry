/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.OMinimal
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Uniform.RealClosed
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Semialgebraic maps as definable maps

Tau Ceti's o-minimal structure `TauCeti.OMinimalStructure.semialgebraic R` has the semialgebraic
sets as its definable sets. This file says the same of maps, so that Tau Ceti's theorems on
definable maps of o-minimal structures (definable choice, curve selection, the monotonicity
theorem) apply to semialgebraic maps.

* `TauCeti.OMinimalStructure.definableMapOn_semialgebraic_iff`: a map `(Fin m → R) → Fin k → R`
  is definable on `A` in the semialgebraic structure if and only if it is semialgebraic on `A`.
* `TauCeti.OMinimalStructure.definableFunOn_semialgebraic_iff`: the same for a function with
  values in `R`.
* `TauCeti.OMinimalStructure.definable_semialgebraic_setOf_eq_add`: the graph of addition is
  definable in the semialgebraic structure, the hypothesis of Tau Ceti's definable choice and
  curve selection.

## References

* L. van den Dries, *Tame Topology and o-minimal Structures*, Cambridge University Press, 1998,
  Chapter 2.
-/

public section

open Set MvPolynomial

namespace TauCeti.OMinimalStructure

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- A map between coordinate spaces is definable on `A` in the semialgebraic o-minimal structure
if and only if it is semialgebraic on `A`. -/
@[simp]
theorem definableMapOn_semialgebraic_iff {m k : ℕ} {f : (Fin m → R) → Fin k → R}
    {A : Set (Fin m → R)} : (semialgebraic R).DefinableMapOn f A ↔ IsSemialgebraicOn f A := by
  rw [definableMapOn_def, definable_semialgebraic_iff, isSemialgebraicOn_iff_graph,
    ← isSemialgebraic_preimage_comp_equiv (finSumFinEquiv (m := m) (n := k))]
  congr! 1
  ext z
  rw [mem_preimage, mem_preimage_sumArrowEquivProdArrow_graphOn]
  have hl : z ∘ finSumFinEquiv ∘ Sum.inl = fun i ↦ z (Fin.castAdd k i) := by ext; simp
  have hr : z ∘ finSumFinEquiv ∘ Sum.inr = fun i ↦ z (Fin.natAdd m i) := by ext; simp
  simp only [Function.comp_assoc, hl, hr, mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · rintro ⟨hz, hfz⟩
    exact ⟨_, hz, hfz ▸ Fin.append_castAdd_natAdd⟩

/-- A function with values in `R` is definable on `A` in the semialgebraic o-minimal structure if
and only if it is semialgebraic on `A`, as a map to `Fin 1 → R`. -/
@[simp]
theorem definableFunOn_semialgebraic_iff {m : ℕ} {f : (Fin m → R) → R} {A : Set (Fin m → R)} :
    (semialgebraic R).DefinableFunOn f A ↔ IsSemialgebraicOn (fun x (_ : Fin 1) ↦ f x) A := by
  rw [definableFunOn_def, definableMapOn_semialgebraic_iff]

variable (R) in
/-- The graph of addition is definable in the semialgebraic o-minimal structure. -/
theorem definable_semialgebraic_setOf_eq_add :
    (semialgebraic R).Definable 3 {x | x 2 = x 0 + x 1} := by
  rw [definable_semialgebraic_iff]
  convert isSemialgebraic_eval_eq (X 2 : MvPolynomial (Fin 3) R) (X 0 + X 1) using 3
  simp

end TauCeti.OMinimalStructure

end
