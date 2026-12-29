/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Basic
import SymplecticGeometry.Logic.Embedding.Option

/-!
# Regluing with an extra point at a mark is the section of that mark

Let `C` be a stable tree of spheres, `Z e` invertible matrices and `y` homogeneous coordinates of
its special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero`. This file shows that,
for `((σ, τ), x)` near `((0, 0), x₀)`, `x₀ j = y (inr (inr j))`, the regluing with an extra point
`TreeCurve.reglueMove`, taken on the component `v` of a mark `l` at the coordinates
`C.reglueMarks y x l` of that mark, is `StableCurve.markSection l` of the regluing
`TreeCurve.reglueBase`: the point of the fibre where the extra point has come together with `l`
(`TreeCurve.eventually_reglueMove_reglueMarks_eq_markSection`). For a mark `inl k` these
coordinates are `y (inr (inl k))`, and for a mark `inr j` they are `x j`.

Near such a point both sides are given by cross ratios: those of the regluing with an extra point
by `TreeCurve.reglueMoveCrossRatios` (`TreeCurve.eventually_coe_reglueMove_of_mark`), and those of
the regluing by `TreeCurve.reglueCrossRatios` (`TreeCurve.eventually_coe_reglueBase`). The new mark
has the coordinates of `l`, so on a quadruple in which the new mark can stand in for `l` its cross
ratio is that of the regluing (`TreeCurve.branchCrossRatios_markAt_eq_getD`), as for
`markSection l` (`StableCurve.markSection_apply_of_injective`); on a quadruple with the new mark and
`l` at the positions `a` and `b`, it is `OnePoint.crossRatioOfPair ℂ a b`
(`TreeCurve.eventually_branchCrossRatios_markAt_eq_crossRatioOfPair`), again as for
`markSection l` (`StableCurve.markSection_apply_of_eq_none_of_eq_some`).

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.eventually_reglueMove_reglueMarks_eq_markSection`:
  near `((0, 0), x₀)` the regluing with an extra point at the coordinates of a mark `l` is the
  section of `l` over the regluing.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_reglueMove_inl_eq_markSection`,
  `SymplecticGeometry.StableCurve.TreeCurve.eventually_reglueMove_inr_eq_markSection`: the same
  for a mark `inl k` and for a moved mark `inr j`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public noncomputable section

open Filter Topology TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
  (C : TreeCurve (K ⊕ M))

section MarkSection

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])
  {v : C.V}

include hy hZ in
/-- **Near `((0, 0), x₀)` the regluing with an extra point at a mark is the section of that
mark.** Let `C` be stable, let the matrices `Z e` be invertible, let `y` be homogeneous
coordinates of the special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero`, and let
`l` be a mark of the component `v`. For `((σ, τ), x)` near `((0, 0), x₀)`, where
`x₀ j = y (inr (inr j))`, the regluing with an extra point on `v` at the coordinates
`C.reglueMarks y x l` of `l` is `markSection l` of the regluing `C.reglueBase hC y Z σ τ x`. -/
theorem eventually_reglueMove_reglueMarks_eq_markSection (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) {l : K ⊕ M} (hl : (C.marking.point l).1 = v) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      C.reglueMove hC y Z p.1.1 p.1.2 p.2 v (C.reglueMarks y p.2 l) =
        markSection l (C.reglueBase hC y Z p.1.1 p.1.2 p.2) := by
  -- A point of `v` that is not special, on which the tree with the new mark is built.
  obtain ⟨z, hz⟩ := C.marking.nonempty_compl_specialPoints v
  -- The coordinates of `l` tend to `y (inr l)`.
  have ht : Tendsto (fun p ↦ (p, C.reglueMarks y p.2 l))
      (𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))))
      (𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        y (.inr l))) := by
    refine (continuous_id.prodMk (((continuous_apply l).comp (C.continuous_reglueMarks y)).comp
      continuous_snd)).tendsto' _ _ ?_
    rw [Function.comp_apply, Function.comp_apply, reglueMarks_self, id_eq]
  filter_upwards [ht.eventually (C.eventually_coe_reglueMove_of_mark y hy hZ hz hl
      (ne_zero_of_det_eq_zero_imp_eq hC y hy (.inr l)) rfl hC hdet),
    C.eventually_coe_reglueBase y hy hZ hC hdet,
    (C.tendsto_prodMap_reglueMarks y).eventually
      (C.eventually_branchCrossRatios_markAt_eq_crossRatioOfPair y hy hZ hz hl)]
    with p hm hb hpair
  ext q
  rw [hm, reglueMoveCrossRatios_def]
  by_cases hq : Function.Injective fun k ↦ (q k).getD l
  · -- The new mark stands in for `l` in `q`.
    rw [markSection_apply_of_injective _ _ hq, hb, reglueCrossRatios_def,
      C.branchCrossRatios_markAt_eq_getD hz hl _ _ _ rfl q hq]
    simp only [Option.elim_some]
  · -- The quadruple `q` has the new mark and `l`.
    obtain ⟨a, b, ha, hb'⟩ := q.exists_eq_none_eq_some_of_not_injective_getD hq
    rw [markSection_apply_of_eq_none_of_eq_some _ _ ha hb']
    exact hpair q a b ha hb'

include hy hZ in
/-- **Near `((0, 0), x₀)` the regluing with an extra point at a mark `inl k` is the section of
that mark.** Under the hypotheses of
`TreeCurve.eventually_reglueMove_reglueMarks_eq_markSection`, for a mark `inl k` of the component
`v`, the regluing with an extra point on `v` at the coordinates `y (inr (inl k))` of that mark is
`markSection (inl k)` of the regluing, for `((σ, τ), x)` near `((0, 0), x₀)`. -/
theorem eventually_reglueMove_inl_eq_markSection (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) {k : K} (hk : (C.marking.point (.inl k)).1 = v) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      C.reglueMove hC y Z p.1.1 p.1.2 p.2 v (y (.inr (.inl k))) =
        markSection (.inl k) (C.reglueBase hC y Z p.1.1 p.1.2 p.2) := by
  simpa only [reglueMarks_inl] using
    C.eventually_reglueMove_reglueMarks_eq_markSection y hy hZ hC hdet hk

include hy hZ in
/-- **Near `((0, 0), x₀)` the regluing with an extra point at a moved mark `inr j` is the section
of that mark.** Under the hypotheses of
`TreeCurve.eventually_reglueMove_reglueMarks_eq_markSection`, for a mark `inr j` of the component
`v`, the regluing with an extra point on `v` at the coordinates `x j` of that mark is
`markSection (inr j)` of the regluing, for `((σ, τ), x)` near `((0, 0), x₀)`. -/
theorem eventually_reglueMove_inr_eq_markSection (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) {j : M} (hj : (C.marking.point (.inr j)).1 = v) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      C.reglueMove hC y Z p.1.1 p.1.2 p.2 v (p.2 j) =
        markSection (.inr j) (C.reglueBase hC y Z p.1.1 p.1.2 p.2) := by
  simpa only [reglueMarks_inr] using
    C.eventually_reglueMove_reglueMarks_eq_markSection y hy hZ hC hdet hj

end MarkSection

end TreeCurve

end SymplecticGeometry.StableCurve

end
