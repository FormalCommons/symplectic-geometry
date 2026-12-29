/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Plumbed
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.UniversalCurve
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.OffNodeLocus

/-!
# The regluing with an extra point, read on the smooth locus

The regluing with an extra point `TreeCurve.reglueMove` (`Smooth/Reglue/Basic.lean`) takes values
in `Moduli (Option (K ⊕ M))`. This file reads it on the smooth locus `curveSmoothLocus (K ⊕ M)` of
the universal curve: `TreeCurve.reglueMoveLift C hC y Z d σ τ x v w` is the regluing where that is
off the node locus, and a fixed point `d` of the smooth locus elsewhere, as `remarkMoveLift`
(`Smooth/Remark/Smooth.lean`) reads `remarkMove`.

Where the regluing is off the node locus, the lift, read in `Moduli (Option (K ⊕ M))`, is the
regluing (`TreeCurve.coe_reglueMoveLift_of_notMem_nodeLocus`). Under separated coordinates, this
holds for `((σ, τ), x)` near `((0, 0), x₀)` at every nonzero point of the plumbed domain that is at
no node that stays (`TreeCurve.eventually_coe_reglueMoveLift`), by
`TreeCurve.eventually_forall_reglueMove_notMem_nodeLocus_of_mem_regluePlumbedDomain`
(`Smooth/Reglue/OffNodeLocus.lean`). The choice of `d` matters only off that set.

## Main definitions

* `TreeCurve.reglueMoveLift`: the regluing with an extra point, read on the smooth locus.

## Main results

* `TreeCurve.coe_reglueMoveLift_of_notMem_nodeLocus`: off the node locus, the lift is the regluing.
* `TreeCurve.eventually_coe_reglueMoveLift`: near `((0, 0), x₀)`, the lift is the regluing at the
  nonzero points of the plumbed domain at no node that stays.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set Filter Topology Matrix TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} (C : TreeCurve (K ⊕ M))

variable [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]

/-- **The regluing with an extra point, read on the smooth locus.** With the data of
`TreeCurve.reglueMove` and a point `d` of the smooth locus of the universal curve, this is
`C.reglueMove hC y Z σ τ x v w` where that lies off the node locus, and `d` otherwise
(`Subtype.mkD`). -/
def reglueMoveLift (hC : C.IsStable) (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (d : curveSmoothLocus (K ⊕ M))
    (σ : (serreGraph C.data).E → ℂ) (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) (v : C.V)
    (w : Fin 2 → ℂ) : curveSmoothLocus (K ⊕ M) :=
  Subtype.mkD (C.reglueMove hC y Z σ τ x v w) d

/-- The definition of `TreeCurve.reglueMoveLift`. -/
theorem reglueMoveLift_def (hC : C.IsStable) (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (d : curveSmoothLocus (K ⊕ M))
    (σ : (serreGraph C.data).E → ℂ) (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) (v : C.V)
    (w : Fin 2 → ℂ) :
    C.reglueMoveLift hC y Z d σ τ x v w = Subtype.mkD (C.reglueMove hC y Z σ τ x v w) d :=
  (rfl)

/-- **Off the node locus, the lift is the regluing.** Where the regluing with an extra point
`C.reglueMove hC y Z σ τ x v w` lies off the node locus, its lift to the smooth locus, read in
`Moduli (Option (K ⊕ M))`, is the regluing. -/
theorem coe_reglueMoveLift_of_notMem_nodeLocus {hC : C.IsStable}
    {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {x : M → Fin 2 → ℂ} {v : C.V} {w : Fin 2 → ℂ}
    (h : C.reglueMove hC y Z σ τ x v w ∉ nodeLocus (K ⊕ M)) (d : curveSmoothLocus (K ⊕ M)) :
    (C.reglueMoveLift hC y Z d σ τ x v w : Moduli (Option (K ⊕ M))) =
      C.reglueMove hC y Z σ τ x v w := by
  rw [reglueMoveLift_def]
  exact Subtype.coe_mkD_of_pos (Set.mem_compl h) d

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

include hy hZ in
/-- **The lift is the regluing on the plumbed domain.** Let `C` be stable, let the matrices `Z e`
be invertible and separated: for distinct branches `e ≠ e₂` on one component,
`b = adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])` has `‖b 1‖ < ‖b 0‖`. Let `y` be homogeneous coordinates
of the special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero` that are coordinates
of the actual special points of `C` (`hyC`). Then for `((σ, τ), x)` near `((0, 0), x₀)`, where
`x₀ j = y (inr (inr j))`, for every component `v` and every `w ≠ 0` in the plumbed domain of
`(σ, τ)` on `v` that is at no node that stays, the lift `C.reglueMoveLift hC y Z d σ τ x v w`, read
in `Moduli (Option (K ⊕ M))`, is `C.reglueMove hC y Z σ τ x v w`, whatever the point `d`. -/
theorem eventually_coe_reglueMoveLift
    (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hsep : ∀ e e₂ : (serreGraph C.data).E, (flagPoint C.data e).1 = (flagPoint C.data e₂).1 →
      e ≠ e₂ →
      ‖(adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])) 1‖ < ‖(adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])) 0‖) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (d : curveSmoothLocus (K ⊕ M)) (v : C.V) (w : Fin 2 → ℂ), w ≠ 0 →
        w ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v → ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v w →
        (C.reglueMoveLift hC y Z d p.1.1 p.1.2 p.2 v w : Moduli (Option (K ⊕ M))) =
          C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w := by
  filter_upwards [C.eventually_forall_reglueMove_notMem_nodeLocus_of_mem_regluePlumbedDomain y hy
    hZ hC hdet hyC hsep] with p hp d v w hw hwP hns
  exact C.coe_reglueMoveLift_of_notMem_nodeLocus (hp v w hw hwP hns) d

end TreeCurve

end SymplecticGeometry.StableCurve

end
