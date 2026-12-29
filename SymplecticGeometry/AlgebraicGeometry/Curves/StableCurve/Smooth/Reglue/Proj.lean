/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Plumbed
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Separated
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.OffThick
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Thick
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic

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

The same holds at the points at a node that stays, with one neighbourhood of `((0, 0), x₀)` for
all of them (`TreeCurve.eventually_forall_proj_reglueMove_of_isAtStayingNode`). Such a point is a
nonzero multiple of the moved flag point `a = Z e *ᵥ ![σ e, 1]` of a branch `e` whose node stays,
and rescaling does not change the regluing (`TreeCurve.reglueMove_smul`). Near `a`, the regluing
is continuous in the extra point
(`TreeCurve.eventually_continuousAt_reglueMove_extraPoint_of_flagPoint`, `Smooth/Reglue/Thick.lean`)
and the plumbed domain contains a neighbourhood of `a`. Along a line `t ↦ a + t • k` through `a`
with `k` independent of `a`, the points with `t ≠ 0` near `0` are at no node that stays, so the
first result applies to them; since `Moduli (K ⊕ M)` is Hausdorff and `proj h` continuous, the
limit at `t = 0` gives the claim at `a`.

## Main results

* `TreeCurve.eventually_forall_proj_reglueMove_of_mem_regluePlumbedDomain`: near `((0, 0), x₀)`,
  forgetting the extra mark of the regluing with an extra point gives the regluing, at the nonzero
  points of the plumbed domain at no node that stays.
* `TreeCurve.eventually_forall_proj_reglueMove_of_isAtStayingNode`: the same at the nonzero points
  at a node that stays.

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
matrices `Z e` be invertible and the branch coordinates separated
(`TreeCurve.BranchCoordsSeparated`): for distinct branches `e ≠ e₂` on one component,
`b =adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])` has `‖b 1‖ < ‖b 0‖`. Let `y` be homogeneous coordinates
of the special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero` that are coordinates
of the actual special points of `C` (`hyC`). Then for `((σ, τ), x)` near `((0, 0), x₀)`, where
`x₀ j = y (inr (inr j))`, for every component `v` and every `w ≠ 0` in the plumbed domain of
`(σ, τ)` on `v` that is at no node that stays, the image of `C.reglueMove hC y Z σ τ x v w` under
the projection `proj h` of the universal curve is `C.reglueBase hC y Z σ τ x`. -/
theorem eventually_forall_proj_reglueMove_of_mem_regluePlumbedDomain
    (h : 3 ≤ Fintype.card (K ⊕ M)) (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hsep : C.BranchCoordsSeparated Z) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v : C.V) (w : Fin 2 → ℂ), w ≠ 0 → w ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v →
        ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v w →
        proj h (C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w) = C.reglueBase hC y Z p.1.1 p.1.2 p.2 := by
  filter_upwards [C.eventually_forall_coe_reglueMove_of_mem_regluePlumbedDomain y hy hZ hC hdet
    hyC hsep, C.eventually_coe_reglueBase y hy hZ hC hdet] with p hM hB v w hw hwP hns
  obtain ⟨z, hz⟩ := C.marking.nonempty_compl_specialPoints v
  refine Subtype.ext <| funext fun q ↦ ?_
  rw [proj_apply, hM v w hw hwP hns z hz, hB, reglueMoveCrossRatios_def,
    branchCrossRatios_markAt_some, reglueCrossRatios_def]
  simp only [Option.elim_some]

include hy hZ in
/-- **Forgetting the extra point of the regluing gives the regluing, at a node that stays.** Under
the hypotheses of `TreeCurve.eventually_forall_proj_reglueMove_of_mem_regluePlumbedDomain`, for
`((σ, τ), x)` near `((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`, for every component `v` and
every `w ≠ 0` at a node that stays (`TreeCurve.IsAtStayingNode`), the image of
`C.reglueMove hC y Z σ τ x v w` under the projection `proj h` of the universal curve is
`C.reglueBase hC y Z σ τ x`. -/
theorem eventually_forall_proj_reglueMove_of_isAtStayingNode
    (h : 3 ≤ Fintype.card (K ⊕ M)) (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hsep : C.BranchCoordsSeparated Z) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v : C.V) (w : Fin 2 → ℂ), w ≠ 0 → C.IsAtStayingNode Z p.1.1 p.1.2 v w →
        proj h (C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w) = C.reglueBase hC y Z p.1.1 p.1.2 p.2 := by
  -- The moved flag point `Z e *ᵥ ![σ e, 1]` of a branch is nonzero.
  have hne (e : (serreGraph C.data).E) (c : ℂ) : Z e *ᵥ ![c, 1] ≠ 0 := fun h0 ↦
    hdet e (Matrix.exists_mulVec_eq_zero_iff.1
      ⟨![c, 1], fun h1 ↦ one_ne_zero (congrFun h1 1), h0⟩)
  -- Along `p ↦ (p, Z e *ᵥ ![σ e, 1])`, the base point goes to `(((0, 0), x₀), y (inl e))`.
  have hT (e : (serreGraph C.data).E) : Tendsto
      (fun p : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ) ↦
        (p, Z e *ᵥ ![p.1.1 e, 1]))
      (𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))))
      (𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        y (.inl e))) := by
    have hc : Continuous fun p : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
        (M → Fin 2 → ℂ) ↦ (p, Z e *ᵥ ![p.1.1 e, 1]) :=
      continuous_id.prodMk (continuous_const.matrix_mulVec
        (((continuous_apply e).comp continuous_fst.fst).matrixVecCons continuous_const))
    convert hc.tendsto _ using 2
    rw [hZ e]
    simp only [Prod.fst_zero, Pi.zero_apply]
  -- At the moved flag point of a branch whose node stays, the regluing with an extra point is
  -- continuous in the extra point, and the extra point lies in the thick domain.
  have hA (e : (serreGraph C.data).E) : ∀ᶠ p in
      𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      p.1.2 e.1 = 0 →
        ContinuousAt (fun w ↦ C.reglueMove hC y Z p.1.1 p.1.2 p.2 (flagPoint C.data e).1 w)
          (Z e *ᵥ ![p.1.1 e, 1]) ∧
        Z e *ᵥ ![p.1.1 e, 1] ∈ C.reglueThickDomain Z p.1.1 p.1.2 (flagPoint C.data e).1 := by
    obtain ⟨f, s⟩ := e
    have hw₀ : y (.inl (f, s)) ≠ 0 := by rw [hZ]; exact hne _ 0
    have hd₀ : (Matrix.of ![y (.inl (f, s)), y (.inl (f, s))]).det = 0 := by
      simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]; ring
    filter_upwards [(hT (f, s)).eventually
      (C.eventually_continuousAt_reglueMove_extraPoint_of_flagPoint y hy hZ hC rfl hdet hw₀ hd₀),
      (hT (f, s)).eventually (C.eventually_mem_reglueThickDomain_of_flagPoint y hy hZ rfl hw₀ hd₀)]
      with p hc hm hτ
    exact ⟨hc hτ, hm hτ⟩
  have hτ : ∀ᶠ p in
      𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ f, ‖p.1.2 f‖ < 1 := by
    refine eventually_all.2 fun f ↦ ?_
    have hc : Continuous fun p : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
        (M → Fin 2 → ℂ) ↦ ‖p.1.2 f‖ := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simp)
  filter_upwards [C.eventually_forall_proj_reglueMove_of_mem_regluePlumbedDomain y hy hZ h hC
    hdet hyC hsep, eventually_all.2 hA, hτ] with p hP hA hτ v w hw hst
  obtain ⟨e, rfl, hτe, hd⟩ := (C.isAtStayingNode_def Z p.1.1 p.1.2 v w).1 hst
  obtain ⟨hc, hm⟩ := hA e hτe
  set a := Z e *ᵥ ![p.1.1 e, 1]
  have ha : a ≠ 0 := hne e _
  -- The point `w` is a nonzero multiple of `a`, and rescaling does not change the regluing.
  obtain ⟨k, hk⟩ := exists_det_ne_zero_of_ne_zero ha
  have hka : (Matrix.of ![k, a]).det ≠ 0 := by rwa [det_of_swap, neg_ne_zero]
  have hw' : w = ((Matrix.of ![k, w]).det / (Matrix.of ![k, a]).det) • a := by
    have := det_of_smul_eq_det_of_smul_sub (u := a) (v := w) k
    rw [hd, zero_smul, sub_zero] at this
    rw [div_eq_inv_mul, mul_smul, ← this, inv_smul_smul₀ hka]
  have hc0 : (Matrix.of ![k, w]).det / (Matrix.of ![k, a]).det ≠ 0 := fun h0 ↦
    hw (by rw [hw', h0, zero_smul])
  rw [hw', C.reglueMove_smul hC y Z _ _ _ _ _ hc0]
  -- Approach `a` along the line `t ↦ a + t • k`, which leaves the nodes that stay at once.
  let γ : ℂ → Fin 2 → ℂ := fun t ↦ a + t • k
  have hγc : Continuous γ := by fun_prop
  have hγ : Tendsto γ (𝓝[≠] 0) (𝓝 a) := by
    have := (hγc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa [γ] using this
  have hdγ (b : Fin 2 → ℂ) (t : ℂ) :
      (Matrix.of ![b, γ t]).det = (Matrix.of ![b, a]).det + t * (Matrix.of ![b, k]).det := by
    simp only [γ, det_fin_two, of_apply, cons_val_zero, cons_val_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hns : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ¬ C.IsAtStayingNode Z p.1.1 p.1.2 (flagPoint C.data e).1
      (γ t) := by
    simp_rw [not_isAtStayingNode_iff]
    refine eventually_all.2 fun e' ↦ ?_
    by_cases h0 : (Matrix.of ![Z e' *ᵥ ![p.1.1 e', 1], a]).det = 0
    · -- Then `k` is independent of the moved flag point of `e'`, which is nonzero.
      have h1 : (Matrix.of ![Z e' *ᵥ ![p.1.1 e', 1], k]).det ≠ 0 := fun h1 ↦
        hne e' (p.1.1 e') (eq_zero_of_det_ne_zero_of_det_eq_zero hk
          (by rw [det_of_swap, h0, neg_zero]) (by rw [det_of_swap, h1, neg_zero]))
      filter_upwards [self_mem_nhdsWithin] with t ht _ _
      rw [hdγ, h0, zero_add]
      exact mul_ne_zero ht h1
    · have hc' : Continuous fun t ↦ (Matrix.of ![Z e' *ᵥ ![p.1.1 e', 1], γ t]).det := by
        simp_rw [hdγ]; fun_prop
      have := hc'.continuousAt.eventually_ne (x := 0) (by rwa [hdγ, zero_mul, add_zero])
      exact (eventually_nhdsWithin_of_eventually_nhds this).mono fun _ ht _ _ ↦ ht
  -- Near `a`, points are nonzero and in the plumbed domain, which is open and contains `a`.
  have haP : a ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 (flagPoint C.data e).1 :=
    C.mem_regluePlumbedDomain_of_mem_reglueThickDomain_of_ne_zero hτ (fun e _ _ ↦ hdet e) hm ha
  have hP' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), γ t ≠ 0 ∧
      γ t ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 (flagPoint C.data e).1 :=
    hγ.eventually ((eventually_ne_nhds ha).and
      ((C.isOpen_regluePlumbedDomain _ _ _ _).eventually_mem haP))
  -- The projection of the regluing is constant along the line and continuous at `a`.
  have hlim := ((continuous_proj h).continuousAt.comp hc).tendsto.comp hγ
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [hns, hP'] with t hn ⟨h0, hPt⟩
  exact (hP _ _ h0 hPt hn).symm

end TreeCurve

end SymplecticGeometry.StableCurve

end
