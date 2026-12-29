/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Plumbed
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Related
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.NodeLocus
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.ModuliSet
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.NodeLocus
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Separated
import SymplecticGeometry.LinearAlgebra.Matrix.Adjugate

/-!
# Regluing with an extra point off the node locus on the plumbed domain

Let `C` be a stable tree of spheres, `y` homogeneous coordinates of its actual special points as
in `TreeCurve.markVector_branchMatrix_zero_ne_zero`, and `Z e` invertible matrices of Möbius
coordinates at the branches, which are separated: for distinct branches `e ≠ e₂` on one
component, the flag point of `e₂` lies outside the closed unit disc of the coordinate
`u ↦ Z e *ᵥ ![u, 1]` of `e` (the hypothesis of
`TreeCurve.eventually_not_isAtStayingNode_and_mem_reglueThickDomain_of_regluePlumbingRel`).
This file shows that for `((σ, τ), x)` near `((0, 0), x₀)`, `x₀ j = y (inr (inr j))`, the regluing
with an extra point `TreeCurve.reglueMove` is off the node locus of the universal curve at every
`w ≠ 0` of the plumbed domain `TreeCurve.regluePlumbedDomain` of every component that is at no
node that stays, with one neighbourhood for all of them
(`TreeCurve.eventually_forall_reglueMove_notMem_nodeLocus_of_mem_regluePlumbedDomain`).

On the thick domain this is `TreeCurve.eventually_forall_reglueMove_notMem_nodeLocus`
(`Smooth/Reglue/NodeLocus.lean`). A point `w` of the plumbed domain of `v` outside the thick domain
lies in the neck of a branch `e` from `v` to `v'` whose node is glued: with
`a = adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w` and `u = a 0 / a 1`, it has
`‖τ e.1‖ < ‖u‖` and `‖u‖ ^ 2 < ‖τ e.1‖`. The point
`w' = (Z e.rev * !![1, σ e.rev; 0, 1]) *ᵥ ![τ e.1 / u, 1]` of `v'` is then related to `w` by the
plumbing at the node of `e` (`TreeCurve.exists_regluePlumbingRel_of_lt_of_lt`). Under separated
coordinates one of `w`, `w'` is in the thick domain of its component and neither is at a node that
stays (`TreeCurve.eventually_not_isAtStayingNode_and_mem_reglueThickDomain_of_regluePlumbingRel`);
since `w` is not, `w'` is. There the cross ratios of the regluing lie in `moduliSet`
(`TreeCurve.eventually_forall_reglueMoveCrossRatios_mem_moduliSet`), so the regluing at `w` is the
one at `w'` (`TreeCurve.reglueMove_eq_of_regluePlumbingRel_of_ne_zero`), and that one is off the
node locus by the thick case. This gives the statement outside the thick domain
(`TreeCurve.eventually_forall_reglueMove_notMem_nodeLocus_of_notMem_reglueThickDomain`), which
needs no hypothesis on the nodes that stay, since there `w` is at none of them.

## Main results

* `TreeCurve.exists_regluePlumbingRel_of_lt_of_lt`: a point in the neck of a glued branch is
  related by the plumbing to a point of the other component.
* `TreeCurve.eventually_forall_reglueMove_notMem_nodeLocus_of_notMem_reglueThickDomain`: under
  separated coordinates, near `((0, 0), x₀)`, the regluing with an extra point is off the node locus
  at the points of the plumbed domain outside the thick domain.
* `TreeCurve.eventually_forall_reglueMove_notMem_nodeLocus_of_mem_regluePlumbedDomain`: the same at
  every nonzero point of the plumbed domain at no node that stays.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

open Set Filter Topology Matrix TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} (C : TreeCurve (K ⊕ M))

/-- **A point in the neck of a glued branch is related to a point of the other component.** Let
`a = adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w` with `‖τ e.1‖ * ‖a 1‖ < ‖a 0‖` (the plumbed domain at
`e`) and `‖a 0‖ ^ 2 < ‖τ e.1‖ * ‖a 1‖ ^ 2` (outside the thick domain at `e`), where
`‖τ e.1‖ < 1` and `Z e.rev` is invertible. Then some `w'` is related to `w` by the plumbing at the
node of `e`: with `u = a 0 / a 1`, the point
`w' = (Z e.rev * !![1, σ e.rev; 0, 1]) *ᵥ ![τ e.1 / u, 1]` is one. -/
theorem exists_regluePlumbingRel_of_lt_of_lt
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {e : (serreGraph C.data).E} {w : Fin 2 → ℂ} (hτ : ‖τ e.1‖ < 1)
    (hZ : (Z ((serreGraph C.data).rev e)).det ≠ 0)
    (hP : ‖τ e.1‖ * ‖(adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1‖ <
      ‖(adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 0‖)
    (hT : ‖(adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 0‖ ^ 2 <
      ‖τ e.1‖ * ‖(adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1‖ ^ 2) :
    ∃ w', C.RegluePlumbingRel Z σ τ e w w' := by
  refine ⟨(Z ((serreGraph C.data).rev e) * !![1, σ ((serreGraph C.data).rev e); 0, 1]) *ᵥ
    ![τ e.1 / ((adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 0 /
      (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1), 1], ?_⟩
  -- In the coordinate of `e.rev`, the point `w'` is `det (Z e.rev) • ![τ e.1 / u, 1]`.
  rw [C.regluePlumbingRel_iff, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
    det_mul_fin_two_of_one_zero_one]
  generalize adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w = a at hP hT ⊢
  simp only [Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, cons_val_fin_one,
    mul_one, mul_div_cancel_left₀ _ hZ]
  have h₁ : a 1 ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hT
    nlinarith [norm_nonneg (a 0)]
  have hτ₀ : τ e.1 ≠ 0 := fun h ↦ by
    rw [h, norm_zero, zero_mul] at hT
    nlinarith [norm_nonneg (a 0)]
  have h₀ : a 0 ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hP
    nlinarith [norm_nonneg (τ e.1), norm_nonneg (a 1)]
  have hn₁ : 0 < ‖a 1‖ := norm_pos_iff.2 h₁
  have hu : a 0 / a 1 ≠ 0 := div_ne_zero h₀ h₁
  refine ⟨h₁, hZ, ?_, ?_, mul_div_cancel₀ _ hu, fun h ↦ (hτ₀ h).elim⟩
  · -- `‖a 0‖ < ‖a 1‖`, since `‖a 0‖ ^ 2 < ‖τ e.1‖ * ‖a 1‖ ^ 2 < ‖a 1‖ ^ 2`.
    rw [norm_div, div_lt_one hn₁]
    nlinarith [norm_nonneg (a 0), norm_nonneg (τ e.1)]
  · -- `‖τ e.1 / u‖ < 1`, since `‖τ e.1‖ < ‖u‖` on the plumbed domain.
    rw [norm_div, div_lt_one (norm_pos_iff.2 hu), norm_div, lt_div_iff₀ hn₁]
    exact hP

variable [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
  {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

include hy hZ in
/-- **The regluing with an extra point is off the node locus in the necks.** Let `C` be stable,
let the matrices `Z e` be invertible and separated: for distinct branches `e ≠ e₂` on one
component, `b = adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])` has `‖b 1‖ < ‖b 0‖`. Let `y` be homogeneous
coordinates of the special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero` that are
coordinates of the actual special points of `C` (`hyC`). Then for `((σ, τ), x)` near
`((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`, for every component `v` and every `w` in the
plumbed domain of `(σ, τ)` on `v` but not in its thick domain,
`C.reglueMove hC y Z σ τ x v w` lies off the node locus of the universal curve. -/
theorem eventually_forall_reglueMove_notMem_nodeLocus_of_notMem_reglueThickDomain
    (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hsep : ∀ e e₂ : (serreGraph C.data).E, (flagPoint C.data e).1 = (flagPoint C.data e₂).1 →
      e ≠ e₂ →
      ‖(adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])) 1‖ < ‖(adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])) 0‖) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v : C.V) (w : Fin 2 → ℂ), w ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v →
        w ∉ C.reglueThickDomain Z p.1.1 p.1.2 v →
        C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w ∉ nodeLocus (K ⊕ M) := by
  set p₀ : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ) :=
    (0, fun j ↦ y (.inr (.inr j)))
  have hτ : ∀ᶠ p in 𝓝 p₀, ∀ f, ‖p.1.2 f‖ < 1 :=
    eventually_all.2 fun f ↦ Tendsto.eventually_lt_const one_pos <| by
      simpa [p₀] using
        ((continuous_apply f).comp (continuous_snd.comp continuous_fst)).norm.tendsto p₀
  have hS := (continuous_fst.tendsto p₀).eventually
    (C.eventually_not_isAtStayingNode_and_mem_reglueThickDomain_of_regluePlumbingRel hdet hsep)
  filter_upwards [hτ, hS, C.eventually_forall_reglueMove_notMem_nodeLocus y hy hZ hC hdet hyC,
    C.eventually_forall_reglueMoveCrossRatios_mem_moduliSet y hy hZ hC hdet hyC]
    with p hτ hS hN hM v w hwP hwT
  -- `w` fails the thick condition at a branch `e` on `v`, whose node is then glued.
  obtain ⟨e, he, hlt⟩ : ∃ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v ∧
      ‖(adjugate (Z e * !![1, p.1.1 e; 0, 1]) *ᵥ w) 0‖ ^ 2 <
        ‖p.1.2 e.1‖ * ‖(adjugate (Z e * !![1, p.1.1 e; 0, 1]) *ᵥ w) 1‖ ^ 2 := by
    simpa [C.mem_reglueThickDomain_iff] using hwT
  have hτ₀ : p.1.2 e.1 ≠ 0 := fun h ↦ by
    rw [h, norm_zero, zero_mul] at hlt
    nlinarith [norm_nonneg ((adjugate (Z e * !![1, p.1.1 e; 0, 1]) *ᵥ w) 0)]
  obtain ⟨w', hr⟩ := C.exists_regluePlumbingRel_of_lt_of_lt (hτ e.1) (hdet _)
    (C.mem_regluePlumbedDomain_iff.1 hwP e he hτ₀) hlt
  have hv : (serreGraph C.data).src e = v := (serreGraph_src e).trans he
  obtain ⟨hn, hn', hT⟩ := hS v _ e hv rfl hτ₀ w w' hr
  have hw'T := hT.resolve_left hwT
  -- `w'` is nonzero, since the second coordinate of `w'` in the coordinate of `e.rev` is.
  have hw' : w' ≠ 0 := by
    rintro rfl
    exact (C.regluePlumbingRel_iff.1 hr).2.1 (by simp)
  have hz := (C.marking.finite_specialPoints ((serreGraph C.data).tgt e)).infinite_compl.nonempty
  have hτ' : p.1.2 ((serreGraph C.data).rev e).1 ≠ 0 := by rwa [serreGraph_rev_fst]
  have heq := C.reglueMove_eq_of_regluePlumbingRel_of_ne_zero hC (SerreGraph.src_rev _ e)
    ((SerreGraph.tgt_rev _ e).trans hv) hz.some_mem y p.2 hτ' (hdet _) (hdet _)
    (C.regluePlumbingRel_rev_iff.2 hr) hn' hn (hM _ w' hw' hw'T hn' _ hz.some_mem)
  exact heq ▸ hN _ w' hw' hw'T hn'

include hy hZ in
/-- **The regluing with an extra point is off the node locus on the plumbed domain.** Let `C` be
stable, let the matrices `Z e` be invertible and separated: for distinct branches `e ≠ e₂` on one
component, `b = adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])` has `‖b 1‖ < ‖b 0‖`. Let `y` be homogeneous
coordinates of the special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero` that are
coordinates of the actual special points of `C` (`hyC`). Then for `((σ, τ), x)` near
`((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`, for every component `v` and every `w ≠ 0` in the
plumbed domain of `(σ, τ)` on `v` that is at no node that stays,
`C.reglueMove hC y Z σ τ x v w` lies off the node locus of the universal curve. -/
theorem eventually_forall_reglueMove_notMem_nodeLocus_of_mem_regluePlumbedDomain
    (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hsep : ∀ e e₂ : (serreGraph C.data).E, (flagPoint C.data e).1 = (flagPoint C.data e₂).1 →
      e ≠ e₂ →
      ‖(adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])) 1‖ < ‖(adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])) 0‖) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v : C.V) (w : Fin 2 → ℂ), w ≠ 0 → w ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v →
        ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v w →
        C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w ∉ nodeLocus (K ⊕ M) := by
  filter_upwards [C.eventually_forall_reglueMove_notMem_nodeLocus y hy hZ hC hdet hyC,
    C.eventually_forall_reglueMove_notMem_nodeLocus_of_notMem_reglueThickDomain y hy hZ hC hdet
      hyC hsep] with p hT hN v w hw hwP hns
  by_cases hwT : w ∈ C.reglueThickDomain Z p.1.1 p.1.2 v
  · exact hT v w hw hwT hns
  · exact hN v w hwP hwT

end TreeCurve

end SymplecticGeometry.StableCurve

end
