/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Plumbed
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Related
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.GluedNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.ModuliSet
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Separated

/-!
# The cross ratios of the regluing with an extra point on the plumbed domain

Let `C` be a stable tree of spheres, `y` homogeneous coordinates of its actual special points as
in `TreeCurve.markVector_branchMatrix_zero_ne_zero`, and `Z e` invertible matrices of Möbius
coordinates at the branches, separated as in
`TreeCurve.eventually_not_isAtStayingNode_and_mem_reglueThickDomain_of_regluePlumbingRel`. This
file shows that for `((σ, τ), x)` near `((0, 0), x₀)`, `x₀ j = y (inr (inr j))`, the cross ratios
`TreeCurve.reglueMoveCrossRatios` of the regluing with an extra point lie in
`moduliSet (Option (K ⊕ M))` at every nonzero point of the plumbed domain
`TreeCurve.regluePlumbedDomain` of every component that is at no node that stays, with one
neighbourhood for all of them
(`TreeCurve.eventually_forall_reglueMoveCrossRatios_mem_moduliSet_of_mem_regluePlumbedDomain`).
So there the regluing `TreeCurve.reglueMove` is given by these cross ratios
(`TreeCurve.eventually_forall_coe_reglueMove_of_mem_regluePlumbedDomain`).

On the thick domain this is `TreeCurve.eventually_forall_reglueMoveCrossRatios_mem_moduliSet`
(`Smooth/Reglue/ModuliSet.lean`). Off it, the argument is that of
`TreeCurve.eventually_forall_reglueMove_notMem_nodeLocus_of_notMem_reglueThickDomain`
(`Smooth/Reglue/OffNodeLocus.lean`): the point `w` lies in the neck of a glued branch `e`, and is
related by the plumbing at the node of `e` to a point `w'` of the other component
(`TreeCurve.exists_regluePlumbingRel_of_notMem_reglueThickDomain`, from
`TreeCurve.regluePlumbingRel_mulVec_vecCons_div`), which is in the thick domain and at no node
that stays
(`TreeCurve.eventually_not_isAtStayingNode_and_mem_reglueThickDomain_of_regluePlumbingRel`). The
cross ratios at `w` are those at `w'` (`TreeCurve.reglueMoveCrossRatios_eq_of_branch`), which lie
in `moduliSet` by the thick case.

## Main results

* `TreeCurve.exists_regluePlumbingRel_of_notMem_reglueThickDomain`: a point of the plumbed domain
  outside the thick domain is related to a point of a neighbouring component by the plumbing at a
  glued node.
* `TreeCurve.eventually_forall_reglueMoveCrossRatios_mem_moduliSet_of_mem_regluePlumbedDomain`:
  near `((0, 0), x₀)`, the cross ratios lie in `moduliSet` at every nonzero point of the plumbed
  domain at no node that stays, on every component.
* `TreeCurve.eventually_forall_coe_reglueMove_of_mem_regluePlumbedDomain`: at those points, the
  regluing with an extra point has these cross ratios.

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

/-- **A point in a neck is related to a point of the next component.** Let `‖τ f‖ < 1` for every
node `f` and let the matrices `Z e` be invertible. If `w` is in the plumbed domain of `(σ, τ)` on
the component `v` but not in its thick domain, then there are a branch `e` from `v` whose node is
glued (`τ e.1 ≠ 0`) and a point `w'` of the component of `e.rev` that is related to `w` by the
plumbing at the node of `e`. -/
theorem exists_regluePlumbingRel_of_notMem_reglueThickDomain
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {v : C.V} {w : Fin 2 → ℂ} (hτ : ∀ f, ‖τ f‖ < 1)
    (hdet : ∀ e, (Z e).det ≠ 0) (hwP : w ∈ C.regluePlumbedDomain Z σ τ v)
    (hwT : w ∉ C.reglueThickDomain Z σ τ v) :
    ∃ (e : (serreGraph C.data).E) (w' : Fin 2 → ℂ), (serreGraph C.data).src e = v ∧
      τ e.1 ≠ 0 ∧ C.RegluePlumbingRel Z σ τ e w w' := by
  -- `w` fails the thick condition at a branch `e` on `v`, whose node is then glued.
  obtain ⟨e, he, hlt⟩ : ∃ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v ∧
      ‖(adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 0‖ ^ 2 <
        ‖τ e.1‖ * ‖(adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1‖ ^ 2 := by
    simpa [C.mem_reglueThickDomain_iff] using hwT
  have hτ₀ : τ e.1 ≠ 0 := fun h ↦ by
    rw [h, norm_zero, zero_mul] at hlt
    nlinarith [norm_nonneg ((adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 0)]
  exact ⟨e, _, (serreGraph_src e).trans he, hτ₀, C.regluePlumbingRel_mulVec_vecCons_div (hτ e.1)
    (hdet _) (C.mem_regluePlumbedDomain_iff.1 hwP e he hτ₀) hlt⟩

variable [Fintype K] [Fintype M]
  {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

include hy hZ in
/-- **The cross ratios of the regluing with an extra point lie in `moduliSet` on the plumbed
domain.** Let `C` be stable, let the matrices `Z e` be invertible and separated: for distinct
branches `e ≠ e₂` on one component, `b = adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])` has
`‖b 1‖ < ‖b 0‖`. Let `y` be homogeneous coordinates of the special points as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero` that are coordinates of the actual special points
of `C` (`hyC`). Then for `((σ, τ), x)` near `((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`, for
every component `v`, every `w ≠ 0` in the plumbed domain of `(σ, τ)` on `v` that is at no node
that stays, and every point `z` of `v` that is not special, the cross ratios
`C.reglueMoveCrossRatios hz y Z σ τ x w` lie in `moduliSet (Option (K ⊕ M))`. -/
theorem eventually_forall_reglueMoveCrossRatios_mem_moduliSet_of_mem_regluePlumbedDomain
    (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hsep : ∀ e e₂ : (serreGraph C.data).E, (flagPoint C.data e).1 = (flagPoint C.data e₂).1 →
      e ≠ e₂ →
      ‖(adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])) 1‖ < ‖(adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])) 0‖) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v : C.V) (w : Fin 2 → ℂ), w ≠ 0 → w ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v →
        ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v w →
        ∀ (z : OnePoint ℂ) (hz : z ∉ C.marking.specialPoints v),
          C.reglueMoveCrossRatios hz y Z p.1.1 p.1.2 p.2 w ∈ moduliSet (Option (K ⊕ M)) := by
  set p₀ : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ) :=
    (0, fun j ↦ y (.inr (.inr j)))
  have hτ : ∀ᶠ p in 𝓝 p₀, ∀ f, ‖p.1.2 f‖ < 1 :=
    eventually_all.2 fun f ↦ Tendsto.eventually_lt_const one_pos <| by
      simpa [p₀] using
        ((continuous_apply f).comp (continuous_snd.comp continuous_fst)).norm.tendsto p₀
  have hS := (continuous_fst.tendsto p₀).eventually
    (C.eventually_not_isAtStayingNode_and_mem_reglueThickDomain_of_regluePlumbingRel hdet hsep)
  filter_upwards [hτ, hS, C.eventually_forall_reglueMoveCrossRatios_mem_moduliSet y hy hZ hC hdet
    hyC] with p hτ hS hM v w hw hwP hns z hz
  by_cases hwT : w ∈ C.reglueThickDomain Z p.1.1 p.1.2 v
  · exact hM v w hw hwT hns z hz
  obtain ⟨e, w', hv, hτ₀, hr⟩ :=
    C.exists_regluePlumbingRel_of_notMem_reglueThickDomain hτ hdet hwP hwT
  obtain ⟨-, hn', hT⟩ := hS v _ e hv rfl hτ₀ w w' hr
  -- `w'` is nonzero, since the second coordinate of `w'` in the coordinate of `e.rev` is.
  have hw' : w' ≠ 0 := by
    rintro rfl
    exact (C.regluePlumbingRel_iff.1 hr).2.1 (by simp)
  have hz' := (C.marking.finite_specialPoints ((serreGraph C.data).tgt e)).infinite_compl.nonempty
  obtain ⟨h1, h1', -, -, h, -⟩ := C.regluePlumbingRel_iff.1 hr
  rw [C.reglueMoveCrossRatios_eq_of_branch hv rfl hz hz'.some_mem y Z p.1.1 p.1.2 p.2 hτ₀
    (hdet _) (hdet _) h1 h1' h]
  exact hM _ w' hw' (hT.resolve_left hwT) hn' _ hz'.some_mem

include hy hZ in
/-- **The regluing with an extra point has the cross ratios of the regluing on the plumbed
domain.** Under the hypotheses of
`TreeCurve.eventually_forall_reglueMoveCrossRatios_mem_moduliSet_of_mem_regluePlumbedDomain`, for
`((σ, τ), x)` near `((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`, for every component `v`, every
`w ≠ 0` in the plumbed domain of `(σ, τ)` on `v` that is at no node that stays, and every point
`z` of `v` that is not special, the cross ratios of `C.reglueMove hC y Z σ τ x v w` are
`C.reglueMoveCrossRatios hz y Z σ τ x w`. -/
theorem eventually_forall_coe_reglueMove_of_mem_regluePlumbedDomain
    [DecidableEq K] [DecidableEq M] (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hsep : ∀ e e₂ : (serreGraph C.data).E, (flagPoint C.data e).1 = (flagPoint C.data e₂).1 →
      e ≠ e₂ →
      ‖(adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])) 1‖ < ‖(adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])) 0‖) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v : C.V) (w : Fin 2 → ℂ), w ≠ 0 → w ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v →
        ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v w →
        ∀ (z : OnePoint ℂ) (hz : z ∉ C.marking.specialPoints v),
          (C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) =
            C.reglueMoveCrossRatios hz y Z p.1.1 p.1.2 p.2 w := by
  filter_upwards [C.eventually_forall_reglueMoveCrossRatios_mem_moduliSet_of_mem_regluePlumbedDomain
    y hy hZ hC hdet hyC hsep] with p hp v w hw hwP hns z hz
  exact C.coe_reglueMove_of_mem hC hz hns (hp v w hw hwP hns z hz)

end TreeCurve

end SymplecticGeometry.StableCurve

end
