/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function
import SymplecticGeometry.Geometry.RealAlgebraic.Semialgebraic.OMinimal
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
import TauCeti.ModelTheory.OMinimal.DefinableChoice

/-!
# Semialgebraic choice

A semialgebraic family of subsets of `ℝ^τ`, `τ` finite, given as a semialgebraic set
`S : Set (σ ⊕ τ → ℝ)` whose fiber over `x : σ → ℝ` is `{y | Sum.elim x y ∈ S}`, has a
semialgebraic section: a function `f`, semialgebraic on the set of parameters with nonempty fiber,
with `Sum.elim x (f x) ∈ S` there (`TauCeti.IsSemialgebraic.exists_isSemialgebraicOn_sumElim_mem`).
The parameters `σ` need not be finite.

## Proof

Semialgebraic choice is Tau Ceti's definable choice,
`TauCeti.OMinimalStructure.exists_definableMapOn_section`, for the o-minimal structure of
semialgebraic sets. Membership in `S` depends on finitely many parameters
(`TauCeti.IsSemialgebraic.exists_sumElim_mem_iff`); after numbering these and the coordinates `τ`,
`S` becomes a semialgebraic subset of some `Fin (N + n) → ℝ`, definable choice gives a section,
and `TauCeti.OMinimalStructure.definableMapOn_semialgebraic_iff` says that it is semialgebraic.

## References

* L. van den Dries, *Tame Topology and o-minimal Structures*, Cambridge University Press, 1998,
  Chapter 6, Section 1.
* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, Sections 2.3–2.4.
-/

public section

open Set Topology MvPolynomial

namespace TauCeti

variable {σ τ : Type*}

open OMinimalStructure in
/-- **Semialgebraic choice**: a semialgebraic family `S` of subsets of `ℝ^τ`, `τ` finite,
indexed by `x : σ → ℝ`, has a semialgebraic section over the set of parameters whose fiber is
nonempty. -/
theorem IsSemialgebraic.exists_isSemialgebraicOn_sumElim_mem [Finite τ] {S : Set (σ ⊕ τ → ℝ)}
    (hS : IsSemialgebraic S) :
    ∃ f : (σ → ℝ) → (τ → ℝ), IsSemialgebraicOn f {x | ∃ y, Sum.elim x y ∈ S} ∧
      ∀ x ∈ {x | ∃ y, Sum.elim x y ∈ S}, Sum.elim x (f x) ∈ S := by
  -- Keep the finitely many parameters that `S` depends on, and number the coordinates.
  obtain ⟨N, a, T, hT, hST⟩ := hS.exists_sumElim_mem_iff
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin τ
  set A : Set (Fin (N + n) → ℝ) :=
    (fun w ↦ w ∘ Sum.elim (Fin.castAdd n) (Fin.natAdd N ∘ e)) ⁻¹' T
  have hmem (x : Fin N → ℝ) (y : Fin n → ℝ) : Fin.append x y ∈ A ↔ Sum.elim x (y ∘ e) ∈ T := by
    have : Fin.append x y ∘ Sum.elim (Fin.castAdd n) (Fin.natAdd N ∘ e) = Sum.elim x (y ∘ e) := by
      ext (i | i) <;> simp
    rw [mem_preimage, this]
  obtain ⟨g, hg, hgA, -⟩ := (semialgebraic ℝ).exists_definableMapOn_section
    (definable_semialgebraic_setOf_eq_add ℝ)
    (definable_semialgebraic_iff.2 (hT.preimage_comp _) : (semialgebraic ℝ).Definable (N + n) A)
  refine ⟨fun x ↦ g (x ∘ a) ∘ e, (isSemialgebraicOn_comp_equiv_iff e).2 ?_, fun x ⟨y, hy⟩ ↦ ?_⟩
  · exact (definableMapOn_semialgebraic_iff.1 hg).comp
      (by simpa [Function.comp_def] using
        isSemialgebraicOn_eval (fun j ↦ X (a j)) hS.setOf_exists_sumElim)
      (mapsTo_univ _ _)
  · refine (hST _ _).2 ((hmem _ _).1 (hgA _ ⟨y ∘ e.symm, (hmem _ _).2 ?_⟩))
    simpa [Function.comp_def] using (hST x y).1 hy

end TauCeti

end
