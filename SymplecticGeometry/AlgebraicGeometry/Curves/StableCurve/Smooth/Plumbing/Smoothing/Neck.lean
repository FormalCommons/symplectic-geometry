/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Matrix
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Classes

/-!
# The necks of a partly smoothed tree of spheres

The plumbing of a tree of spheres `C : TreeCurve L` at its nodes, in the coordinates of
`Smooth/Plumbing/Matrix.lean`, depends on positions `x p ∈ ℂ` of the special points, each in the
coordinate of its component, and on one gluing parameter `t f ∈ ℂ` for each node `f`. The nodes
that it smooths are those with `t f ≠ 0`. Near a node `f`, with flag points at `a` and `b`, the
plumbing glues the annuli around `a` and `b` along `(z - a) (w - b) = t f`, as in McDuff–Salamon's
Appendix D and Pardon's §C.1. This file states when these necks stay away from one another and
from the other special points, and what this gives before any analysis.

`TreeCurve.NeckDiscs C x t r` says that radii `r f`, one for each node, fit the positions and
gluing parameters: `0 < r f` and `‖t f‖ < r f ^ 2`; the closed disc of radius `r f` around each
flag point of `f` misses every other special point of its component; and on one component the
closed discs of two different nodes are disjoint. The condition `‖t f‖ < r f ^ 2` makes the
Möbius map `z ↦ a + t f / (z - b)` of the plumbing matrix send the complement of the open disc of
radius `r f` around `b` into the open disc of radius `r f` around `a`.

For positions that are pairwise distinct on each component, one radius smaller than a third of
the distances between the special points of each component fits all gluing parameters near `0`
(`TreeCurve.exists_eventually_neckDiscs`).

Two components in one class of the curve smoothed at the nodes where `t f ≠ 0` are joined by a
path in the tree that crosses only such nodes (`FlagPairData.contractClass_eq_iff`), whose plumbing
matrices have determinant `-t f ≠ 0` (`TreeCurve.det_plumbingMatrix`). So the transition matrix
between them is invertible
(`TreeCurve.det_transitionMatrix_plumbingMatrix_ne_zero_of_contractClass_eq`), even where other
gluing parameters vanish: this is the general step
`TreeCurve.det_transitionMatrix_ne_zero_of_crosses` of `Smooth/Plumbing/Matrix.lean`.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.NeckDiscs`: radii that fit positions and gluing
  parameters.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.exists_eventually_neckDiscs`: for positions distinct
  on each component, some radii fit all gluing parameters near `0`.
* `TreeCurve.det_transitionMatrix_plumbingMatrix_ne_zero_of_contractClass_eq`:
  the transition matrix between two components of one class is invertible.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open Set Filter Topology Metric TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} (C : TreeCurve L)

/-! ### The discs around the nodes -/

/-- **Discs around the nodes that fit the necks.** For positions `x p` of the special points of
`C`, each in the coordinate of its component, gluing parameters `t f` and radii `r f`, one for
each node:
* `0 < r f` and `‖t f‖ < r f ^ 2` for every node `f`;
* the closed disc of radius `r f` around the position of a flag point of `f` contains the
  position of no other special point of the component of that flag point;
* on one component, the closed discs around the flag points of two different nodes are
  disjoint. -/
structure NeckDiscs (x : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) (r : C.Flag → ℝ) : Prop where
  /-- The radii are positive. -/
  pos : ∀ f, 0 < r f
  /-- Each gluing parameter is smaller than the square of the radius of its node. -/
  norm_lt_sq : ∀ f, ‖t f‖ < r f ^ 2
  /-- The closed disc around a flag point misses the other special points of its component. -/
  notMem_closedBall : ∀ (e : C.Flag × Bool) (q : C.Flag × Bool ⊕ L),
    (C.marking.specialPoint q).1 = (C.marking.specialPoint (.inl e)).1 → q ≠ .inl e →
      x q ∉ closedBall (x (.inl e)) (r e.1)
  /-- On one component, the closed discs of two different nodes are disjoint. -/
  disjoint_closedBall : ∀ e e' : C.Flag × Bool, e.1 ≠ e'.1 →
    (C.marking.specialPoint (.inl e)).1 = (C.marking.specialPoint (.inl e')).1 →
      Disjoint (closedBall (x (.inl e)) (r e.1)) (closedBall (x (.inl e')) (r e'.1))

namespace NeckDiscs

variable {C} {x : C.Flag × Bool ⊕ L → ℂ} {t : C.Flag → ℂ} {r : C.Flag → ℝ}

/-- Another special point of the component of a flag point of `f` lies farther than `r f` from
it. -/
theorem lt_norm_sub (h : C.NeckDiscs x t r) {e : C.Flag × Bool} {q : C.Flag × Bool ⊕ L}
    (hq : (C.marking.specialPoint q).1 = (C.marking.specialPoint (.inl e)).1)
    (hne : q ≠ .inl e) : r e.1 < ‖x q - x (.inl e)‖ := by
  simpa [mem_closedBall, dist_eq_norm] using h.notMem_closedBall e q hq hne

/-- The gluing parameter of a node divided by its radius is smaller than the radius. -/
theorem norm_div_lt (h : C.NeckDiscs x t r) (f : C.Flag) : ‖t f‖ / r f < r f := by
  rw [div_lt_iff₀ (h.pos f), ← sq]
  exact h.norm_lt_sq f

end NeckDiscs

/-- **Discs for small gluing parameters.** For positions of the special points that are pairwise
distinct on each component, there are radii that fit all gluing parameters near `0`. -/
theorem exists_eventually_neckDiscs [Finite L] (x : C.Flag × Bool ⊕ L → ℂ)
    (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      x p = x q → p = q) :
    ∃ r : C.Flag → ℝ, ∀ᶠ t in 𝓝 (0 : C.Flag → ℂ), C.NeckDiscs x t r := by
  -- A radius `ρ` with `3 * ρ` below the distance of any two special points of one component.
  have hρ : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ p q, (C.marking.specialPoint p).1 =
      (C.marking.specialPoint q).1 → p ≠ q → 3 * ρ < ‖x p - x q‖ := by
    refine eventually_all.2 fun p ↦ eventually_all.2 fun q ↦ ?_
    by_cases h : (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 ∧ p ≠ q
    · have hd : 0 < ‖x p - x q‖ := norm_pos_iff.2 (sub_ne_zero.2 fun he ↦ h.2 (hx p q h.1 he))
      have hc : Tendsto (fun ρ : ℝ ↦ 3 * ρ) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_const_mul (3 : ℝ)).tendsto 0
      filter_upwards [hc.eventually_lt_const hd] with ρ hρ _ _ using hρ
    · exact Eventually.of_forall fun ρ hp hne ↦ absurd ⟨hp, hne⟩ h
  obtain ⟨ρ, hρ, hρ0⟩ :=
    ((hρ.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  refine ⟨fun _ ↦ ρ, ?_⟩
  have ht : ∀ᶠ t in 𝓝 (0 : C.Flag → ℂ), ∀ f, ‖t f‖ < ρ ^ 2 := by
    refine eventually_all.2 fun f ↦ Tendsto.eventually_lt_const (pow_pos hρ0 2) ?_
    simpa using ((continuous_apply f).norm).tendsto (0 : C.Flag → ℂ)
  filter_upwards [ht] with t ht
  refine ⟨fun _ ↦ hρ0, ht, fun e q hq hne hmem ↦ ?_, fun e e' hee' he ↦ ?_⟩
  · rw [mem_closedBall, dist_eq_norm] at hmem
    linarith [hρ q (.inl e) hq hne]
  · refine closedBall_disjoint_closedBall ?_
    rw [dist_eq_norm]
    have := hρ (.inl e) (.inl e') he fun h ↦ hee' (by rw [Sum.inl_injective h])
    linarith

/-! ### The transition matrices within a class -/

section Class

variable {C} {K : Type*} [Field K] {x : C.Flag × Bool ⊕ L → K} {t : C.Flag → K}
  {S : Set C.Flag}

/-- **The transition matrices within a class are invertible.** If the gluing parameters of the
nodes of `S` do not vanish, the transition matrix of the plumbing matrices between two components
in one class of the curve smoothed at `S` has nonzero determinant. -/
theorem det_transitionMatrix_plumbingMatrix_ne_zero_of_contractClass_eq
    (ht : ∀ f ∈ S, t f ≠ 0) {u w : C.V} (h : C.data.contractClass S u = C.data.contractClass S w) :
    (C.transitionMatrix (C.plumbingMatrix x t) u w).det ≠ 0 :=
  C.det_transitionMatrix_ne_zero_of_crosses fun e he ↦ by
    rw [det_plumbingMatrix, neg_ne_zero]
    exact ht _ ((FlagPairData.contractClass_eq_iff C.isTree).1 h e he)

end Class

end TreeCurve

end SymplecticGeometry.StableCurve

end
