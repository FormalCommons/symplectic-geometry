/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Basic

/-!
# Reconstruction of a tree of spheres from its cross ratios

The cross ratios of a tree of spheres `C : TreeCurve L` determine it up to isomorphism, when it is
stable. This file starts that reconstruction by reading off the tree from the cross ratios that
take one of the three values `0`, `1`, `∞`.

Let `q : Fin 4 ↪ L` be a quadruple of distinct labels, and `v` a component onto which the marks
of `q 0`, `q 1`, `q 2` project to pairwise distinct points; the median of the components of these
three marks in the tree is one (`TreeCurve.exists_injOn_pointToward`). There `C.crossRatios q` is
the cross ratio `OnePoint.crossRatio x₀ x₁ x₂ x₃` of the four projections
(`TreeCurve.crossRatios_eq_crossRatio`). In Tau Ceti's normalization this sends `x₀`, `x₁`, `x₂`
to `0`, `1`, `∞` and is injective in `x₃`, so:

* `C.crossRatios q = 0` exactly when the mark of `q 3` projects onto `v` where that of `q 0` does;
* `C.crossRatios q = 1` exactly when it projects where that of `q 1` does;
* `C.crossRatios q = ∞` exactly when it projects where that of `q 2` does;
* the cross ratio takes none of these values exactly when the four projections onto `v` are
  pairwise distinct.

Each holds on every such component, and also in the form "on some component on which the first
three projections are pairwise distinct". Since a projection onto `v` is a mark on `v` or the
flag point of a branch out of `v` (`TreeCurve.pointToward_eq_flagPoint_iff`), and two marks are
distinct points, a coincidence of two projections onto `v` means that the two marks lie beyond
the same branch out of `v`.

This is the first step of the reconstruction in McDuff–Salamon, Appendix D. Their cross ratio
is normalized differently: their `w_{ijkl}` is `OnePoint.crossRatio z_i z_k z_j z_l`, so a
statement there about the values `0`, `1`, `∞` translates into one here by exchanging the second
and third of the four points.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_eq_zero_iff_of_pairwise_ne`,
  `crossRatios_eq_one_iff_of_pairwise_ne`, `crossRatios_eq_infty_iff_of_pairwise_ne`: on a
  component on which the first three projections are pairwise distinct, the cross ratio is `0`,
  `1` or `∞` exactly when the fourth projection is the first, second or third.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_ne_zero_one_infty_iff_of_pairwise_ne`: on
  such a component, the cross ratio takes none of these values exactly when the four projections
  are pairwise distinct.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_eq_zero_iff`, `crossRatios_eq_one_iff`,
  `crossRatios_eq_infty_iff`, `crossRatios_ne_zero_one_infty_iff`: the same, with the component
  quantified existentially.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Function

namespace SymplecticGeometry.StableCurve.TreeCurve

universe u

variable {L : Type u} {C : TreeCurve L} {q : Fin 4 ↪ L} {v : C.V}

/-! ### The values `0`, `1` and `∞` on a given component -/

/-- **The cross ratio is `0` where the fourth mark projects onto the first.** On a component `v`
onto which the marks of `q 0`, `q 1`, `q 2` project to pairwise distinct points,
`C.crossRatios q = 0` exactly when the projection of the mark of `q 3` onto `v` is that of
`q 0`. -/
theorem crossRatios_eq_zero_iff_of_pairwise_ne
    (h01 : C.pointToward v (q 0) ≠ C.pointToward v (q 1))
    (h02 : C.pointToward v (q 0) ≠ C.pointToward v (q 2))
    (h12 : C.pointToward v (q 1) ≠ C.pointToward v (q 2)) :
    C.crossRatios q = (0 : ℂ) ↔ C.pointToward v (q 3) = C.pointToward v (q 0) := by
  rw [crossRatios_eq_crossRatio h01 h02 h12, OnePoint.crossRatio_eq_zero_iff]
  exact and_iff_right ⟨h01, h02, h12⟩

/-- **The cross ratio is `1` where the fourth mark projects onto the second.** On a component
`v` onto which the marks of `q 0`, `q 1`, `q 2` project to pairwise distinct points,
`C.crossRatios q = 1` exactly when the projection of the mark of `q 3` onto `v` is that of
`q 1`. -/
theorem crossRatios_eq_one_iff_of_pairwise_ne
    (h01 : C.pointToward v (q 0) ≠ C.pointToward v (q 1))
    (h02 : C.pointToward v (q 0) ≠ C.pointToward v (q 2))
    (h12 : C.pointToward v (q 1) ≠ C.pointToward v (q 2)) :
    C.crossRatios q = (1 : ℂ) ↔ C.pointToward v (q 3) = C.pointToward v (q 1) := by
  rw [crossRatios_eq_crossRatio h01 h02 h12, OnePoint.crossRatio_eq_one_iff]
  exact and_iff_right ⟨h01, h02, h12⟩

/-- **The cross ratio is `∞` where the fourth mark projects onto the third.** On a component
`v` onto which the marks of `q 0`, `q 1`, `q 2` project to pairwise distinct points,
`C.crossRatios q = ∞` exactly when the projection of the mark of `q 3` onto `v` is that of
`q 2`. -/
theorem crossRatios_eq_infty_iff_of_pairwise_ne
    (h01 : C.pointToward v (q 0) ≠ C.pointToward v (q 1))
    (h02 : C.pointToward v (q 0) ≠ C.pointToward v (q 2))
    (h12 : C.pointToward v (q 1) ≠ C.pointToward v (q 2)) :
    C.crossRatios q = OnePoint.infty ↔ C.pointToward v (q 3) = C.pointToward v (q 2) := by
  rw [crossRatios_eq_crossRatio h01 h02 h12, OnePoint.crossRatio_eq_infty_iff]
  exact or_iff_right (not_not_intro ⟨h01, h02, h12⟩)

/-- **The cross ratio takes none of the values `0`, `1`, `∞` where the four marks project to
distinct points.** On a component `v` onto which the marks of `q 0`, `q 1`, `q 2` project to
pairwise distinct points, `C.crossRatios q` is none of `0`, `1`, `∞` exactly when the
projections of the four marks onto `v` are pairwise distinct. -/
theorem crossRatios_ne_zero_one_infty_iff_of_pairwise_ne
    (h01 : C.pointToward v (q 0) ≠ C.pointToward v (q 1))
    (h02 : C.pointToward v (q 0) ≠ C.pointToward v (q 2))
    (h12 : C.pointToward v (q 1) ≠ C.pointToward v (q 2)) :
    (C.crossRatios q ≠ (0 : ℂ) ∧ C.crossRatios q ≠ (1 : ℂ) ∧ C.crossRatios q ≠ OnePoint.infty) ↔
      Injective fun k ↦ C.pointToward v (q k) := by
  rw [Ne, Ne, Ne, crossRatios_eq_zero_iff_of_pairwise_ne h01 h02 h12,
    crossRatios_eq_one_iff_of_pairwise_ne h01 h02 h12,
    crossRatios_eq_infty_iff_of_pairwise_ne h01 h02 h12]
  refine ⟨fun h k l hkl ↦ ?_, fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · fin_cases k <;> fin_cases l <;> simp_all [eq_comm]
  all_goals exact fun h' ↦ absurd (h h') (by decide)

/-! ### The values `0`, `1` and `∞` on some component -/

/-- **When the cross ratio is `0`.** `C.crossRatios q = 0` exactly when on some component the
marks of `q 0`, `q 1`, `q 2` project to pairwise distinct points and the mark of `q 3` projects
where that of `q 0` does. -/
theorem crossRatios_eq_zero_iff :
    C.crossRatios q = (0 : ℂ) ↔ ∃ v, (C.pointToward v (q 0) ≠ C.pointToward v (q 1) ∧
      C.pointToward v (q 0) ≠ C.pointToward v (q 2) ∧
      C.pointToward v (q 1) ≠ C.pointToward v (q 2)) ∧
      C.pointToward v (q 3) = C.pointToward v (q 0) := by
  refine ⟨fun h ↦ ?_, fun ⟨v, ⟨h01, h02, h12⟩, h⟩ ↦
    (crossRatios_eq_zero_iff_of_pairwise_ne h01 h02 h12).2 h⟩
  obtain ⟨v, hv⟩ := C.exists_injOn_pointToward q
  have h01 := hv.ne (by simp) (by simp) (by decide : (0 : Fin 4) ≠ 1)
  have h02 := hv.ne (by simp) (by simp) (by decide : (0 : Fin 4) ≠ 2)
  have h12 := hv.ne (by simp) (by simp) (by decide : (1 : Fin 4) ≠ 2)
  exact ⟨v, ⟨h01, h02, h12⟩, (crossRatios_eq_zero_iff_of_pairwise_ne h01 h02 h12).1 h⟩

/-- **When the cross ratio is `1`.** `C.crossRatios q = 1` exactly when on some component the
marks of `q 0`, `q 1`, `q 2` project to pairwise distinct points and the mark of `q 3` projects
where that of `q 1` does. -/
theorem crossRatios_eq_one_iff :
    C.crossRatios q = (1 : ℂ) ↔ ∃ v, (C.pointToward v (q 0) ≠ C.pointToward v (q 1) ∧
      C.pointToward v (q 0) ≠ C.pointToward v (q 2) ∧
      C.pointToward v (q 1) ≠ C.pointToward v (q 2)) ∧
      C.pointToward v (q 3) = C.pointToward v (q 1) := by
  refine ⟨fun h ↦ ?_, fun ⟨v, ⟨h01, h02, h12⟩, h⟩ ↦
    (crossRatios_eq_one_iff_of_pairwise_ne h01 h02 h12).2 h⟩
  obtain ⟨v, hv⟩ := C.exists_injOn_pointToward q
  have h01 := hv.ne (by simp) (by simp) (by decide : (0 : Fin 4) ≠ 1)
  have h02 := hv.ne (by simp) (by simp) (by decide : (0 : Fin 4) ≠ 2)
  have h12 := hv.ne (by simp) (by simp) (by decide : (1 : Fin 4) ≠ 2)
  exact ⟨v, ⟨h01, h02, h12⟩, (crossRatios_eq_one_iff_of_pairwise_ne h01 h02 h12).1 h⟩

/-- **When the cross ratio is `∞`.** `C.crossRatios q = ∞` exactly when on some component the
marks of `q 0`, `q 1`, `q 2` project to pairwise distinct points and the mark of `q 3` projects
where that of `q 2` does. -/
theorem crossRatios_eq_infty_iff :
    C.crossRatios q = OnePoint.infty ↔ ∃ v, (C.pointToward v (q 0) ≠ C.pointToward v (q 1) ∧
      C.pointToward v (q 0) ≠ C.pointToward v (q 2) ∧
      C.pointToward v (q 1) ≠ C.pointToward v (q 2)) ∧
      C.pointToward v (q 3) = C.pointToward v (q 2) := by
  refine ⟨fun h ↦ ?_, fun ⟨v, ⟨h01, h02, h12⟩, h⟩ ↦
    (crossRatios_eq_infty_iff_of_pairwise_ne h01 h02 h12).2 h⟩
  obtain ⟨v, hv⟩ := C.exists_injOn_pointToward q
  have h01 := hv.ne (by simp) (by simp) (by decide : (0 : Fin 4) ≠ 1)
  have h02 := hv.ne (by simp) (by simp) (by decide : (0 : Fin 4) ≠ 2)
  have h12 := hv.ne (by simp) (by simp) (by decide : (1 : Fin 4) ≠ 2)
  exact ⟨v, ⟨h01, h02, h12⟩, (crossRatios_eq_infty_iff_of_pairwise_ne h01 h02 h12).1 h⟩

/-- **When the cross ratio takes none of the values `0`, `1`, `∞`.** This happens exactly when
on some component the marks of the four labels of `q` project to pairwise distinct points. -/
theorem crossRatios_ne_zero_one_infty_iff :
    (C.crossRatios q ≠ (0 : ℂ) ∧ C.crossRatios q ≠ (1 : ℂ) ∧ C.crossRatios q ≠ OnePoint.infty) ↔
      ∃ v, Injective fun k ↦ C.pointToward v (q k) := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := C.exists_injOn_pointToward q
    have h01 := hv.ne (by simp) (by simp) (by decide : (0 : Fin 4) ≠ 1)
    have h02 := hv.ne (by simp) (by simp) (by decide : (0 : Fin 4) ≠ 2)
    have h12 := hv.ne (by simp) (by simp) (by decide : (1 : Fin 4) ≠ 2)
    exact ⟨v, (crossRatios_ne_zero_one_infty_iff_of_pairwise_ne h01 h02 h12).1 h⟩
  · exact (crossRatios_ne_zero_one_infty_iff_of_pairwise_ne (hv.ne (by decide))
      (hv.ne (by decide)) (hv.ne (by decide))).2 hv

end SymplecticGeometry.StableCurve.TreeCurve

end
