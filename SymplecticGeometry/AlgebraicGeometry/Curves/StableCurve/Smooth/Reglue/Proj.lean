/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Plumbed
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.OffThick

/-!
# Forgetting the extra point of the regluing

The regluing with an extra point `TreeCurve.reglueMove` (`Smooth/Reglue/Basic.lean`) is a point of
the universal curve `Moduli (Option (K ⊕ M))`, and the regluing `TreeCurve.reglueBase` a point of
`Moduli (K ⊕ M)`. This file shows that the first lies over the second: under separated
coordinates, for `((σ, τ), x)` near `((0, 0), x₀)`, at every nonzero point `w` of the plumbed
domain that is at no node that stays, `proj h (C.reglueMove hC y Z σ τ x v w)` is
`C.reglueBase hC y Z σ τ x`
(`TreeCurve.eventually_forall_proj_reglueMove_of_mem_regluePlumbedDomain`). This is the base
coordinate of the regluing with an extra point in a product chart of the smooth locus of the
universal curve, as `proj_remarkMove` (`Smooth/Remark/Basic.lean`) is for `remarkMove`.

The proof compares cross ratios. There, the cross ratios of the regluing with an extra point are
`TreeCurve.reglueMoveCrossRatios`
(`TreeCurve.eventually_forall_coe_reglueMove_of_mem_regluePlumbedDomain`,
`Smooth/Reglue/OffThick.lean`), the cross ratios `TreeCurve.branchCrossRatios` of the tree
`C.markAt v z hz` with a new mark. At a quadruple of old marks these are the cross ratios of `C`
(`TreeCurve.branchCrossRatios_markAt_some`), which are `TreeCurve.reglueCrossRatios`, the cross
ratios of the regluing near `((0, 0), x₀)` (`TreeCurve.eventually_coe_reglueBase`).

## Main results

* `TreeCurve.eventually_forall_proj_reglueMove_of_mem_regluePlumbedDomain`: near `((0, 0), x₀)`,
  forgetting the extra mark of the regluing with an extra point gives the regluing, at the nonzero
  points of the plumbed domain at no node that stays.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open Set Filter Topology Matrix TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} (C : TreeCurve (K ⊕ M))

variable [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
  {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

include hy hZ in
/-- **Forgetting the extra point of the regluing gives the regluing.** Let `C` be stable, let the
matrices `Z e` be invertible and separated: for distinct branches `e ≠ e₂` on one component,
`b = adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])` has `‖b 1‖ < ‖b 0‖`. Let `y` be homogeneous coordinates
of the special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero` that are coordinates
of the actual special points of `C` (`hyC`). Then for `((σ, τ), x)` near `((0, 0), x₀)`, where
`x₀ j = y (inr (inr j))`, for every component `v` and every `w ≠ 0` in the plumbed domain of
`(σ, τ)` on `v` that is at no node that stays, the image of `C.reglueMove hC y Z σ τ x v w` under
the projection `proj h` of the universal curve is `C.reglueBase hC y Z σ τ x`. -/
theorem eventually_forall_proj_reglueMove_of_mem_regluePlumbedDomain
    (h : 3 ≤ Fintype.card (K ⊕ M)) (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hsep : ∀ e e₂ : (serreGraph C.data).E, (flagPoint C.data e).1 = (flagPoint C.data e₂).1 →
      e ≠ e₂ →
      ‖(adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])) 1‖ < ‖(adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])) 0‖) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v : C.V) (w : Fin 2 → ℂ), w ≠ 0 → w ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v →
        ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v w →
        proj h (C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w) = C.reglueBase hC y Z p.1.1 p.1.2 p.2 := by
  filter_upwards [C.eventually_forall_coe_reglueMove_of_mem_regluePlumbedDomain y hy hZ hC hdet
    hyC hsep, C.eventually_coe_reglueBase y hy hZ hC hdet] with p hM hB v w hw hwP hns
  obtain ⟨z, hz⟩ := (C.marking.finite_specialPoints v).infinite_compl.nonempty
  refine Subtype.ext <| funext fun q ↦ ?_
  rw [proj_apply, hM v w hw hwP hns z hz, hB, reglueMoveCrossRatios_def,
    branchCrossRatios_markAt_some, reglueCrossRatios_def]
  simp only [Option.elim_some]

end TreeCurve

end SymplecticGeometry.StableCurve

end
