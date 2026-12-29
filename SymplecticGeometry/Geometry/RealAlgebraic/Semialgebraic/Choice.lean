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
import SymplecticGeometry.Order.Interval.Set.IsoIoo

/-!
# Semialgebraic choice

A semialgebraic family of subsets of `ℝ^τ`, `τ` finite, given as a semialgebraic set
`S : Set (σ ⊕ τ → ℝ)` whose fiber over `x : σ → ℝ` is `{y | Sum.elim x y ∈ S}`, has a
semialgebraic section: a function `f`, semialgebraic on the set of parameters with nonempty fiber,
with `Sum.elim x (f x) ∈ S` there (`TauCeti.IsSemialgebraic.exists_isSemialgebraicOn_sumElim_mem`).
The parameters `σ` need not be finite.

The file also proves tools for showing that a set described by a formula is semialgebraic:

* `TauCeti.IsSemialgebraic.setOfPred_sumElim_mem`: the fibers of a semialgebraic set are
  semialgebraic.
* `TauCeti.isSemialgebraic_setOfPred_apply_lt`: the set where one coordinate is less than another.
* `TauCeti.IsSemialgebraic.setOfPred_exists_scalar`,
  `TauCeti.IsSemialgebraic.setOfPred_forall_scalar`: a quantifier over one more coordinate.
* `TauCeti.isSemialgebraicOn_of_setOfPred_iff`: a function is semialgebraic on `D` if a
  semialgebraic relation cuts out its graph over `D`.
* `TauCeti.isSemialgebraic_setOfPred_mul_one_add_abs_eq` and
  `TauCeti.isSemialgebraicOn_div_one_sub_abs`: over an ordered field `R`, the
  bijection `t ↦ t / (1 + |t|)` of `R` onto `(-1, 1)` has a semialgebraic graph, and its inverse
  `u ↦ u / (1 - |u|)` is semialgebraic. The graph is described by `mul_one_add_abs_eq_iff`.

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

variable {σ τ R : Type*}

/-! ### Sets cut out by formulas in one more coordinate -/

section Formula

variable [CommRing R] [LinearOrder R]

private theorem isSemialgebraic_setOfPred_of_iff {P : (σ → R) → Prop} {s : Set (σ → R)}
    (hs : IsSemialgebraic s) (h : ∀ z, P z ↔ z ∈ s) : IsSemialgebraic {z | P z} := by
  convert hs using 1
  ext z
  exact h z

private theorem isSemialgebraic_setOfPred_mem_of_eq_comp {s : Set (τ → R)}
    (hs : IsSemialgebraic s) (e : τ → σ) {g : (σ → R) → τ → R} (hg : ∀ z, g z = z ∘ e) :
    IsSemialgebraic {z | g z ∈ s} :=
  isSemialgebraic_setOfPred_of_iff (hs.preimage_comp e) fun z ↦ by simp [hg]

private theorem isSemialgebraic_setOfPred_and {P Q : (σ → R) → Prop}
    (hP : IsSemialgebraic {z | P z}) (hQ : IsSemialgebraic {z | Q z}) :
    IsSemialgebraic {z | P z ∧ Q z} :=
  hP.inter hQ

private theorem isSemialgebraic_setOfPred_or {P Q : (σ → R) → Prop}
    (hP : IsSemialgebraic {z | P z}) (hQ : IsSemialgebraic {z | Q z}) :
    IsSemialgebraic {z | P z ∨ Q z} :=
  hP.union hQ

private theorem isSemialgebraic_setOfPred_not {P : (σ → R) → Prop}
    (hP : IsSemialgebraic {z | P z}) : IsSemialgebraic {z | ¬ P z} :=
  hP.compl

private theorem isSemialgebraic_setOfPred_imp {P Q : (σ → R) → Prop}
    (hP : IsSemialgebraic {z | P z}) (hQ : IsSemialgebraic {z | Q z}) :
    IsSemialgebraic {z | P z → Q z} :=
  isSemialgebraic_setOfPred_of_iff (hP.compl.union hQ) fun z ↦ by
    simp [imp_iff_not_or]

/-- A fiber `{y | Sum.elim x y ∈ S}` of a semialgebraic set `S` of points `σ ⊕ τ → R` is
semialgebraic. -/
theorem IsSemialgebraic.setOfPred_sumElim_mem {S : Set (σ ⊕ τ → R)} (hS : IsSemialgebraic S)
    (x : σ → R) : IsSemialgebraic {y : τ → R | Sum.elim x y ∈ S} := by
  refine isSemialgebraic_setOfPred_of_iff
    (hS.preimage_eval (Sum.elim (fun i ↦ C (x i)) X)) fun y ↦ ?_
  rw [mem_preimage]
  convert Iff.rfl using 2
  ext (i | i) <;> simp

/-- The set of points `z : σ → R` with `z i < z j` is semialgebraic. -/
theorem isSemialgebraic_setOfPred_apply_lt [IsOrderedAddMonoid R] (i j : σ) :
    IsSemialgebraic {z : σ → R | z i < z j} :=
  isSemialgebraic_setOfPred_of_iff (isSemialgebraic_eval_lt (X i) (X j)) fun z ↦ by simp

variable [HasSemialgebraicProjections R]

/-- If a relation `P x t` between `x : σ → R` and one more coordinate `t : R` cuts out a
semialgebraic subset of `σ ⊕ Unit → R`, then `{x | ∃ t, P x t}` is semialgebraic. -/
theorem IsSemialgebraic.setOfPred_exists_scalar {P : (σ → R) → R → Prop}
    (h : IsSemialgebraic {z : σ ⊕ Unit → R | P (z ∘ Sum.inl) (z (Sum.inr ()))}) :
    IsSemialgebraic {x : σ → R | ∃ t, P x t} :=
  isSemialgebraic_setOfPred_of_iff h.setOf_exists_sumElim fun x ↦ by
    simp only [mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inr]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨fun _ ↦ t, ht⟩, fun ⟨y, hy⟩ ↦ ⟨y (), hy⟩⟩

/-- If a relation `P x t` between `x : σ → R` and one more coordinate `t : R` cuts out a
semialgebraic subset of `σ ⊕ Unit → R`, then `{x | ∀ t, P x t}` is semialgebraic. -/
theorem IsSemialgebraic.setOfPred_forall_scalar {P : (σ → R) → R → Prop}
    (h : IsSemialgebraic {z : σ ⊕ Unit → R | P (z ∘ Sum.inl) (z (Sum.inr ()))}) :
    IsSemialgebraic {x : σ → R | ∀ t, P x t} :=
  isSemialgebraic_setOfPred_of_iff h.setOf_forall_sumElim fun x ↦ by
    simp only [mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inr]
    exact ⟨fun h y ↦ h (y ()), fun h t ↦ h fun _ ↦ t⟩

/-- A function `f : (σ → R) → (τ → R)`, `τ` finite, is semialgebraic on `D` if a relation `G`,
which holds for `x` and `y` exactly when `x ∈ D` and `y = f x`, cuts out a semialgebraic subset
of `σ ⊕ τ → R`. -/
theorem isSemialgebraicOn_of_setOfPred_iff [Finite τ] {D : Set (σ → R)} {f : (σ → R) → τ → R}
    {G : (σ → R) → (τ → R) → Prop}
    (hG : IsSemialgebraic {z : σ ⊕ τ → R | G (z ∘ Sum.inl) (z ∘ Sum.inr)})
    (h : ∀ x y, G x y ↔ x ∈ D ∧ f x = y) : IsSemialgebraicOn f D :=
  isSemialgebraicOn_iff_graph.2 (isSemialgebraic_setOfPred_of_iff hG fun _ ↦
    mem_preimage_sumArrowEquivProdArrow_graphOn.trans (h _ _).symm)

end Formula

/-- The graph `u * (1 + |t|) = t` of `t ↦ t / (1 + |t|)`, in two coordinates `u = z i` and
`t = z j`, is semialgebraic. -/
theorem isSemialgebraic_setOfPred_mul_one_add_abs_eq [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (i j : σ) :
    IsSemialgebraic {z : σ → R | z i * (1 + |z j|) = z j} := by
  refine isSemialgebraic_setOfPred_of_iff (((isSemialgebraic_eval_nonneg (X j)).inter
    (isSemialgebraic_eval_eq (X i * (1 + X j)) (X j))).union ((isSemialgebraic_eval_neg (X j)).inter
    (isSemialgebraic_eval_eq (X i * (1 - X j)) (X j)))) fun z ↦ ?_
  rcases le_or_gt 0 (z j) with h | h
  · simp [abs_of_nonneg h, h, h.not_gt]
  · simp [abs_of_neg h, h, h.not_ge, sub_eq_add_neg]

/-- The map `u ↦ u / (1 - |u|)`, on the points `u : Unit → R` with `|u ()| < 1`, is
semialgebraic. -/
theorem isSemialgebraicOn_div_one_sub_abs [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [HasSemialgebraicProjections R] :
    IsSemialgebraicOn (fun (u : Unit → R) (_ : Unit) ↦ u () / (1 - |u ()|)) {u | |u ()| < 1} :=
  isSemialgebraicOn_of_setOfPred_iff (G := fun u t ↦ u () * (1 + |t ()|) = t ())
    (isSemialgebraic_setOfPred_mul_one_add_abs_eq (Sum.inl ()) (Sum.inr ())) fun u t ↦ by
      simp [mul_one_add_abs_eq_iff, funext_iff, Unique.forall_iff]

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
