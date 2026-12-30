/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Incl
import SymplecticGeometry.LinearAlgebra.Matrix.Adjugate

/-!
# Carrying a point across a smoothed node

Let `C : TreeCurve L` be a tree of spheres with invertible coordinate matrices `Z e` at its
branches and gluing parameters `τ f`. The map `TreeCurve.smoothingIncl C τ h hy` of
`Smoothing/Incl.lean` sends a point `⟨u, z⟩` of the normalization to the class of `u` in the
smoothed tree, at `C.smoothingMoebius Z τ u • z`. This file shows how a point in the core of a
smoothed node is seen from the other end of the node, the step of the argument that the points off
the necks cover the glued curve of the smoothed tree, as in McDuff–Salamon's Appendix D and
Pardon's §C.1.

Within one class the Möbius transformations of two components `u` and `w` differ by the
transition matrix between them; across a single branch `e` with `τ e.1 ≠ 0` this is its branch
matrix: the Möbius transformation of the target of `e` is that of its source after the branch
matrix of `e` (`TreeCurve.smoothingMoebius_tgt_smul`), by
`TreeCurve.ofHomogeneous_transitionMatrix_mulVec_mulVec_of_contractClass_eq`.

For components `u` and `w` of one class, the point
`(C.smoothingMoebius Z τ w)⁻¹ • (C.smoothingMoebius Z τ u • z)` of `w` has the image of `⟨u, z⟩`
under `TreeCurve.smoothingIncl` (`TreeCurve.smoothingIncl_mk_inv_smul_smul`). For `u` the source
and `w` the target of a branch `e` with `τ e.1 ≠ 0`, if `z` has coordinates `![a, b]` at `e` in
the core, `r e.1 * ‖a‖ ≤ ‖τ e.1‖ * ‖b‖`, that point has coordinates `![a', b']` at the reverse of
`e` outside the open disc of radius `r e.1`, `r e.1 * ‖b'‖ ≤ ‖a'‖`, and, when the radii fit the
necks (`TreeCurve.NeckDiscs`), outside the core there, `‖τ e.1‖ * ‖b'‖ < r e.1 * ‖a'‖`
(`TreeCurve.NeckDiscs.mul_norm_le_and_norm_mul_lt_of_mul_norm_le`). By
`adjugate_mulVec_branchMatrix_mulVec`, `![a, b]` is a nonzero multiple of `![τ e.1 * b', a']`.
On the boundary circle of the core, `r e.1 * ‖a‖ = ‖τ e.1‖ * ‖b‖`, the point lands on the circle
`r e.1 * ‖b'‖ = ‖a'‖`, so the first bound cannot be made strict.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.smoothingMoebius_tgt_smul`: across a smoothed node,
  the Möbius transformations of its two ends differ by its branch matrix.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothingIncl_mk_inv_smul_smul`: moving a point to
  another component of its class by the Möbius transformations keeps its image.
* `SymplecticGeometry.StableCurve.TreeCurve.NeckDiscs.mul_norm_le_and_norm_mul_lt_of_mul_norm_le`:
  a point in the core at a smoothed node, moved to the other end, lies off the neck there.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open TauCeti NodalGluing

open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} {C : TreeCurve L} {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  {y : C.Flag × Bool ⊕ L → Fin 2 → ℂ} {τ : C.Flag → ℂ}

/-- **The Möbius transformations across a smoothed node.** For invertible coordinate matrices and
a branch `e` with `τ e.1 ≠ 0`, the Möbius transformation of the target of `e` onto its class sends
`z` where that of the source of `e` sends the point of the branch matrix of `e` applied to the
homogeneous coordinates of `z`. -/
theorem smoothingMoebius_tgt_smul (hZ : ∀ e, (Z e).det ≠ 0) {e : (serreGraph C.data).E}
    (he : τ e.1 ≠ 0) (z : OnePoint ℂ) :
    C.smoothingMoebius Z τ ((serreGraph C.data).tgt e) • z =
      C.smoothingMoebius Z τ ((serreGraph C.data).src e) •
        OnePoint.ofHomogeneous (C.branchMatrix Z τ e *ᵥ OnePoint.toHomogeneous z) := by
  have hc : C.data.contractClass {f | τ f ≠ 0} ((serreGraph C.data).src e) =
      C.data.contractClass {f | τ f ≠ 0} ((serreGraph C.data).tgt e) := by
    obtain ⟨f, _ | _⟩ := e
    · rw [serreGraph_src_false, serreGraph_tgt_false]
      exact FlagPairData.contractClass_fst_eq_snd he
    · rw [serreGraph_src_true, serreGraph_tgt_true]
      exact (FlagPairData.contractClass_fst_eq_snd he).symm
  have hv : C.branchMatrix Z τ e *ᵥ OnePoint.toHomogeneous z ≠ 0 := fun h0 ↦
    OnePoint.toHomogeneous_ne_zero z
      (Matrix.eq_zero_of_mulVec_eq_zero (C.det_branchMatrix_ne_zero he (hZ _) (hZ _)) h0)
  rw [C.smoothingMoebius_smul_ofHomogeneous τ hZ _ hv, C.smoothingMoebius_smul τ hZ, ← hc,
    ← C.transitionMatrix_src_tgt (C.branchMatrix Z τ) e]
  exact (ofHomogeneous_transitionMatrix_mulVec_mulVec_of_contractClass_eq hZ (fun _ hf ↦ hf)
    (FlagPairData.contractClass_contractBase _ _ _) _ _).symm

variable (τ) in
/-- **Moving a point within its class keeps its image in the smoothed tree.** If the components
`u` and `w` lie in one class of the curve smoothed at the nodes with `τ f ≠ 0`, the point of `w`
that the Möbius transformation of `w` sends where that of `u` sends `z` has the image of `⟨u, z⟩`
under `TreeCurve.smoothingIncl`. -/
theorem smoothingIncl_mk_inv_smul_smul (h : ∃ r, C.NeckDiscs Z y τ r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q) {u w : C.V}
    (huw : C.data.contractClass {f | τ f ≠ 0} u = C.data.contractClass {f | τ f ≠ 0} w)
    (z : OnePoint ℂ) :
    C.smoothingIncl τ h hy ⟨w, (C.smoothingMoebius Z τ w)⁻¹ • C.smoothingMoebius Z τ u • z⟩ =
      C.smoothingIncl τ h hy ⟨u, z⟩ := by
  rw [smoothingIncl_def, smoothingIncl_def]
  dsimp only
  rw [smul_inv_smul, huw]

/-- **A point in the core of a smoothed node, seen from the other end.** Let the radii `r` fit the
necks, and let `e` be a branch with `τ e.1 ≠ 0`. If the coordinates `![a, b]` at `e` of a point
`z` of the source of `e` lie in the core, `r e.1 * ‖a‖ ≤ ‖τ e.1‖ * ‖b‖`, then the point `z'` of
the target of `e` that the Möbius transformation of the target sends where that of the source
sends `z` has coordinates `![a', b']` at the reverse of `e` outside the open disc of radius
`r e.1`, `r e.1 * ‖b'‖ ≤ ‖a'‖`, and outside the core there, `‖τ e.1‖ * ‖b'‖ < r e.1 * ‖a'‖`. -/
theorem NeckDiscs.mul_norm_le_and_norm_mul_lt_of_mul_norm_le {r : C.Flag → ℝ}
    (hr : C.NeckDiscs Z y τ r) {e : (serreGraph C.data).E} (he : τ e.1 ≠ 0) {z : OnePoint ℂ}
    (hz : r e.1 * ‖((Z e).adjugate *ᵥ OnePoint.toHomogeneous z) 0‖ ≤
      ‖τ e.1‖ * ‖((Z e).adjugate *ᵥ OnePoint.toHomogeneous z) 1‖) :
    r e.1 * ‖((Z ((serreGraph C.data).rev e)).adjugate *ᵥ OnePoint.toHomogeneous
        ((C.smoothingMoebius Z τ ((serreGraph C.data).tgt e))⁻¹ •
          C.smoothingMoebius Z τ ((serreGraph C.data).src e) • z)) 1‖ ≤
        ‖((Z ((serreGraph C.data).rev e)).adjugate *ᵥ OnePoint.toHomogeneous
          ((C.smoothingMoebius Z τ ((serreGraph C.data).tgt e))⁻¹ •
            C.smoothingMoebius Z τ ((serreGraph C.data).src e) • z)) 0‖ ∧
      ‖τ e.1‖ * ‖((Z ((serreGraph C.data).rev e)).adjugate *ᵥ OnePoint.toHomogeneous
          ((C.smoothingMoebius Z τ ((serreGraph C.data).tgt e))⁻¹ •
            C.smoothingMoebius Z τ ((serreGraph C.data).src e) • z)) 1‖ <
        r e.1 * ‖((Z ((serreGraph C.data).rev e)).adjugate *ᵥ OnePoint.toHomogeneous
          ((C.smoothingMoebius Z τ ((serreGraph C.data).tgt e))⁻¹ •
            C.smoothingMoebius Z τ ((serreGraph C.data).src e) • z)) 0‖ := by
  set z' := (C.smoothingMoebius Z τ ((serreGraph C.data).tgt e))⁻¹ •
    C.smoothingMoebius Z τ ((serreGraph C.data).src e) • z
  set v := OnePoint.toHomogeneous z'
  -- `z` is the point of the branch matrix of `e` applied to `v`.
  have hM : C.smoothingMoebius Z τ ((serreGraph C.data).tgt e) • z' =
      C.smoothingMoebius Z τ ((serreGraph C.data).src e) • z := smul_inv_smul _ _
  rw [smoothingMoebius_tgt_smul hr.det_ne_zero he, smul_left_cancel_iff] at hM
  have hv : C.branchMatrix Z τ e *ᵥ v ≠ 0 := fun h0 ↦
    OnePoint.toHomogeneous_ne_zero z'
      (Matrix.eq_zero_of_mulVec_eq_zero
        (C.det_branchMatrix_ne_zero he (hr.det_ne_zero _) (hr.det_ne_zero _)) h0)
  obtain ⟨c, hc, hcz⟩ := OnePoint.exists_toHomogeneous_ofHomogeneous_eq_smul hv
  rw [hM] at hcz
  have hw : (Z ((serreGraph C.data).rev e)).adjugate *ᵥ v ≠ 0 :=
    Matrix.adjugate_mulVec_ne_zero (hr.det_ne_zero _) (OnePoint.toHomogeneous_ne_zero z')
  rw [hcz, Matrix.mulVec_smul, adjugate_mulVec_branchMatrix_mulVec] at hz
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_mul] at hz
  set a' := ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ v) 0
  set b' := ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ v) 1
  have hk : 0 < ‖c‖ * ‖(Z e).det‖ * ‖τ e.1‖ :=
    mul_pos (mul_pos (norm_pos_iff.2 hc) (norm_pos_iff.2 (hr.det_ne_zero e))) (norm_pos_iff.2 he)
  have hle : r e.1 * ‖b'‖ ≤ ‖a'‖ :=
    le_of_mul_le_mul_left (by linarith [hz]) hk
  have ha : a' ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hle
    have hb : b' = 0 := norm_le_zero_iff.1
      (nonpos_of_mul_nonpos_right hle (hr.pos e.1))
    exact hw (funext fun i ↦ by fin_cases i <;> assumption)
  refine ⟨hle, ?_⟩
  have hpos := hr.pos e.1
  have ha' := norm_pos_iff.2 ha
  nlinarith [hr.norm_lt_sq e.1, mul_le_mul_of_nonneg_left hle (norm_nonneg (τ e.1)),
    norm_nonneg b']

end TreeCurve

end SymplecticGeometry.StableCurve

end
