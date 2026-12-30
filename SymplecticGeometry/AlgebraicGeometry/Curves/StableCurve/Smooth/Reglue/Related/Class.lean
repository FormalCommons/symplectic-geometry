/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Plumbed
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Related.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Incl

/-!
# Points of one class with the same image are related by the plumbing

Let `C` be a tree of spheres with matrices `Z e` of Möbius coordinates at the branches `e` of its
nodes, node positions `σ` and gluing parameters `τ`, and write `Ẑ e = Z e * !![1, σ e; 0, 1]` and
`T v v'` for the transition matrix of the branch matrices of the `Ẑ e` from the component `v'` to
the component `v`. Suppose that the radii `1` fit the necks of these coordinates
(`TreeCurve.NeckDiscs`). The condition of the plumbed domain
`TreeCurve.regluePlumbedDomain Z σ τ v` is that of the points off the necks `TreeCurve.offNecks`
of radius `1`, so a nonzero vector of the plumbed domain gives a point off the necks
(`TreeCurve.mk_ofHomogeneous_mem_offNecks_of_mem_regluePlumbedDomain`), and conversely
(`TreeCurve.mk_ofHomogeneous_mem_offNecks_iff`).

Let `v` and `v'` lie in one class of the curve smoothed at the nodes with `τ f ≠ 0`, that is, let
every node that the path from `v` to `v'` crosses be glued (`FlagPairData.contractClass_eq_iff`).
If two different points, `w` in the plumbed domain of `v` and `w'` in that of `v'`, have the same
image `T v v' *ᵥ w'` and `w` on `v`, then they lie on the two ends of a branch `e` over a glued
node and are related by the plumbing at `e`
(`TreeCurve.NeckDiscs.exists_regluePlumbingRel_of_det_eq_zero`). The branch comes from
`TreeCurve.NeckDiscs.eq_or_exists_mul_eq_of_ofHomogeneous_eq` of
`Smooth/Plumbing/Smoothing/Incl.lean`, which gives the equation `a 0 * a' 0 = τ e.1 * a 1 * a' 1`
for the coordinates `a`, `a'` of the two points at `e` and at its reverse. The plumbed domain
makes `a 0` and `a' 0` nonzero, hence `a 1` and `a' 1` too, and the ratios `u = a 0 / a 1`,
`u' = a' 0 / a' 1` have `u * u' = τ e.1` and norms greater than `‖τ e.1‖`, so both have norm less
than `1`. No condition on the nodes that stay is needed.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.NeckDiscs.exists_regluePlumbingRel_of_det_eq_zero`:
  within one class, two different points of the plumbed domains with the same image are related
  by the plumbing at a branch over a glued node.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open Matrix TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} {C : TreeCurve (K ⊕ M)}
  {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
  {τ : C.Flag → ℂ}

/-- A nonzero point `w` of the plumbed domain of `v` gives a point off the necks of radius `1`
for the coordinates `Z e * !![1, σ e; 0, 1]`. -/
theorem mk_ofHomogeneous_mem_offNecks_of_mem_regluePlumbedDomain {v : C.V} {w : Fin 2 → ℂ}
    (hw : w ∈ C.regluePlumbedDomain Z σ τ v) (hw₀ : w ≠ 0) :
    (⟨v, OnePoint.ofHomogeneous w⟩ : Σ _ : C.V, OnePoint ℂ) ∈
      C.offNecks (fun e ↦ Z e * !![1, σ e; 0, 1]) τ (fun _ ↦ 1) := by
  obtain ⟨c, hc, hcw⟩ := OnePoint.exists_toHomogeneous_ofHomogeneous_eq_smul hw₀
  rw [mem_offNecks_iff]
  intro e he hev
  rw [one_mul, hcw, ← branchCoord_def]
  exact C.mem_regluePlumbedDomain_iff.1 (C.smul_mem_regluePlumbedDomain hc hw) e
    ((serreGraph_src e).symm.trans ((Marking.fst_specialPoint_inl _ e).symm.trans hev)) he

/-- **The plumbed domain is the set of points off the necks.** A nonzero vector `w` lies in the
plumbed domain of `v` exactly when the point `⟨v, ofHomogeneous w⟩` lies off the necks of
radius `1` for the coordinates `Z e * !![1, σ e; 0, 1]`. -/
theorem mk_ofHomogeneous_mem_offNecks_iff {v : C.V} {w : Fin 2 → ℂ} (hw₀ : w ≠ 0) :
    (⟨v, OnePoint.ofHomogeneous w⟩ : Σ _ : C.V, OnePoint ℂ) ∈
        C.offNecks (fun e ↦ Z e * !![1, σ e; 0, 1]) τ (fun _ ↦ 1) ↔
      w ∈ C.regluePlumbedDomain Z σ τ v := by
  refine ⟨fun h ↦ ?_, fun h ↦ C.mk_ofHomogeneous_mem_offNecks_of_mem_regluePlumbedDomain h hw₀⟩
  obtain ⟨c, hc, hcw⟩ := OnePoint.exists_toHomogeneous_ofHomogeneous_eq_smul hw₀
  have hcw' : c • w ∈ C.regluePlumbedDomain Z σ τ v := by
    refine C.mem_regluePlumbedDomain_iff.2 fun e he hτ ↦ ?_
    have := mem_offNecks_iff.1 h e hτ
      (((Marking.fst_specialPoint_inl _ e).trans (serreGraph_src e)).trans he)
    rwa [one_mul, hcw, ← branchCoord_def] at this
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using
    C.smul_mem_regluePlumbedDomain (inv_ne_zero hc) hcw'

/-- **Points of one class with the same image are related by the plumbing.** Let the radii `1`
fit the coordinates `Z e * !![1, σ e; 0, 1]`, vectors `y` of the special points and the gluing
parameters `τ`. Let every node crossed by the path from `v` to `v'` be glued, and let `w` in the
plumbed domain of `v` and `w'` in that of `v'` be nonzero, and different points: `v ≠ v'`, or
`w` and `w'` not proportional. If the transition matrix `T v v'` of the branch matrices sends
`w'` to a multiple of `w`, then there is a branch `e` from `v` to `v'` over a glued node at which
`w` and `w'` are related by the plumbing. -/
theorem NeckDiscs.exists_regluePlumbingRel_of_det_eq_zero
    {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    (h : C.NeckDiscs (fun e ↦ Z e * !![1, σ e; 0, 1]) y τ (fun _ ↦ 1)) {v v' : C.V}
    (hvv' : ∀ e, (serreGraph C.data).Crosses v v' e → τ e.1 ≠ 0) {w w' : Fin 2 → ℂ}
    (hw : w ∈ C.regluePlumbedDomain Z σ τ v) (hw' : w' ∈ C.regluePlumbedDomain Z σ τ v')
    (hw₀ : w ≠ 0) (hw₀' : w' ≠ 0) (hne : v ≠ v' ∨ (Matrix.of ![w, w']).det ≠ 0)
    (hdet : (Matrix.of ![C.transitionMatrix
      (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) v v' *ᵥ w', w]).det = 0) :
    ∃ e : (serreGraph C.data).E, (serreGraph C.data).src e = v ∧
      (serreGraph C.data).tgt e = v' ∧ τ e.1 ≠ 0 ∧ C.RegluePlumbingRel Z σ τ e w w' := by
  set Z' : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ := fun e ↦ Z e * !![1, σ e; 0, 1]
  have hcl : C.data.contractClass {f | τ f ≠ 0} v = C.data.contractClass {f | τ f ≠ 0} v' :=
    (FlagPairData.contractClass_eq_iff C.isTree).2 hvv'
  have hT := C.det_transitionMatrix_branchMatrix_ne_zero_of_contractClass_eq h.det_ne_zero
    (fun _ hf ↦ hf) hcl
  have hTw' : C.transitionMatrix (C.branchMatrix Z' τ) v v' *ᵥ w' ≠ 0 :=
    fun h0 ↦ hw₀' (eq_zero_of_mulVec_eq_zero hT h0)
  -- The two points have the same image on `v`.
  have heq : OnePoint.ofHomogeneous (C.transitionMatrix (C.branchMatrix Z' τ) v v *ᵥ
        OnePoint.toHomogeneous (OnePoint.ofHomogeneous w)) =
      OnePoint.ofHomogeneous (C.transitionMatrix (C.branchMatrix Z' τ) v v' *ᵥ
        OnePoint.toHomogeneous (OnePoint.ofHomogeneous w')) := by
    rw [OnePoint.ofHomogeneous_mulVec_toHomogeneous_ofHomogeneous _ hw₀,
      OnePoint.ofHomogeneous_mulVec_toHomogeneous_ofHomogeneous _ hw₀', C.transitionMatrix_self,
      one_mulVec]
    exact ((OnePoint.ofHomogeneous_eq_ofHomogeneous_iff hTw' hw₀).2 hdet).symm
  rcases h.eq_or_exists_mul_eq_of_ofHomogeneous_eq
      (C.mk_ofHomogeneous_mem_offNecks_of_mem_regluePlumbedDomain hw hw₀)
      (C.mk_ofHomogeneous_mem_offNecks_of_mem_regluePlumbedDomain hw' hw₀') rfl hcl heq with
    hpq | ⟨e, hτ, hs, ht, hrel⟩
  · -- Equal points are excluded.
    obtain ⟨rfl, hz⟩ := Sigma.mk.inj_iff.1 hpq
    refine ((hne.resolve_left (not_not.2 rfl)) ?_).elim
    exact (OnePoint.ofHomogeneous_eq_ofHomogeneous_iff hw₀ hw₀').1 (eq_of_heq hz)
  dsimp only at hs ht hrel
  subst hs ht
  refine ⟨e, rfl, rfl, hτ, C.regluePlumbingRel_iff.2 ?_⟩
  simp only [branchAffineCoord_def]
  obtain ⟨c, hc, hcw⟩ := OnePoint.exists_toHomogeneous_ofHomogeneous_eq_smul hw₀
  obtain ⟨c', hc', hcw'⟩ := OnePoint.exists_toHomogeneous_ofHomogeneous_eq_smul hw₀'
  rw [hcw, hcw'] at hrel
  simp only [Z', ← branchCoord_def, branchCoord_smul, Pi.smul_apply, smul_eq_mul] at hrel
  have hev : (flagPoint C.data e).1 = (serreGraph C.data).src e := (serreGraph_src e).symm
  have hev' : (flagPoint C.data ((serreGraph C.data).rev e)).1 = (serreGraph C.data).tgt e :=
    (serreGraph_src _).symm.trans (SerreGraph.src_rev _ e)
  have hτ' : τ ((serreGraph C.data).rev e).1 ≠ 0 := by rwa [serreGraph_rev_fst]
  have ha0 := C.ne_zero_of_mem_regluePlumbedDomain hw hev hτ
  have ha0' := C.ne_zero_of_mem_regluePlumbedDomain hw' hev' hτ'
  -- Write `a`, `a'` for the coordinates of `w`, `w'` at `e` and at its reverse.
  generalize ha : C.branchCoord Z σ e w = a at hrel ha0 ⊢
  generalize ha' : C.branchCoord Z σ ((serreGraph C.data).rev e) w' = a' at hrel ha0' ⊢
  have hrel' : a 0 * a' 0 = τ e.1 * a 1 * a' 1 := by
    apply mul_left_cancel₀ (mul_ne_zero hc hc')
    linear_combination hrel
  have hprod : τ e.1 * a 1 * a' 1 ≠ 0 := hrel' ▸ mul_ne_zero ha0 ha0'
  have ha1 : a 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod)
  have ha1' : a' 1 ≠ 0 := right_ne_zero_of_mul hprod
  have hu := C.lt_norm_branchAffineCoord_of_mem_regluePlumbedDomain hw hev hτ (by rwa [ha])
  have hu' := C.lt_norm_branchAffineCoord_of_mem_regluePlumbedDomain hw' hev' hτ' (by rwa [ha'])
  rw [branchAffineCoord_def, ha] at hu
  rw [branchAffineCoord_def, ha', serreGraph_rev_fst] at hu'
  have hmul : a 0 / a 1 * (a' 0 / a' 1) = τ e.1 := by
    field_simp
    linear_combination hrel'
  have hn : ‖a 0 / a 1‖ * ‖a' 0 / a' 1‖ = ‖τ e.1‖ := by rw [← norm_mul, hmul]
  have ht0 : 0 < ‖τ e.1‖ := norm_pos_iff.2 hτ
  refine ⟨ha1, ha1', ?_, ?_, hmul, fun h0 ↦ (hτ h0).elim⟩ <;> nlinarith

end TreeCurve

end SymplecticGeometry.StableCurve

end
