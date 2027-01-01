/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Centered

/-!
# The closed neck discs in the centred coordinates

Let `C` be a tree of spheres and `r` radii that fit the necks of some gluing parameters in the
coordinates centred at the flag points (`TreeCurve.NeckDiscs` for `TreeCurve.centeredCoord`). The
closed disc of radius `r e.1` at a branch `e` is the set of the points
`C.centeredPoint e w` with `‖w‖ ≤ r e.1`. This file shows that these discs, over all branches, are
pairwise disjoint and that the centred coordinate `w` of a point in one of them is unique: a point
of the normalization lies in the closed disc of at most one branch, at one coordinate. So a map on
the normalization may be defined disc by disc, in the centred coordinate of each disc.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.exists_adjugate_centeredCoord_mulVec_eq_smul`: the
  coordinates at `e` of the point at the centred coordinate `w` are a nonzero multiple of
  `![w, 1]`.
* `SymplecticGeometry.StableCurve.TreeCurve.NeckDiscs.eq_of_centeredPoint_eq`: two points of
  closed neck discs at the centred coordinates are equal only if their branches and their
  coordinates are.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} (C : TreeCurve L)

/-- **The point at a centred coordinate, in the coordinates of its branch.** The vector
`adjugate (C.centeredCoord e) *ᵥ toHomogeneous z` at the point `z` at the centred coordinate `w`
is a nonzero multiple of `![w, 1]`. -/
theorem exists_adjugate_centeredCoord_mulVec_eq_smul (e : (serreGraph C.data).E) (w : ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ (C.centeredCoord e).adjugate *ᵥ
      OnePoint.toHomogeneous (C.centeredPoint e w).2 = c • ![w, 1] := by
  classical
  obtain ⟨a, ha, h⟩ := OnePoint.exists_toHomogeneous_smul_eq_smul_mulVec (C.centeredMoebius e)
    (w : OnePoint ℂ)
  refine ⟨a * (C.centeredCoord e).det, mul_ne_zero ha (C.det_centeredCoord_ne_zero e), ?_⟩
  rw [snd_centeredPoint, h, coe_centeredMoebius, OnePoint.toHomogeneous_coe, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]

variable {C}

/-- **The closed neck discs are disjoint, with unique centred coordinates.** If the radii `r` fit
the necks in the centred coordinates, and the points at the centred coordinates `w` at `e` and
`w'` at `e'`, with `‖w‖ ≤ r e.1` and `‖w'‖ ≤ r e'.1`, are equal, then `e = e'` and `w = w'`. -/
theorem NeckDiscs.eq_of_centeredPoint_eq {y : C.Flag × Bool ⊕ L → Fin 2 → ℂ} {τ : C.Flag → ℂ}
    {r : C.Flag → ℝ} (h : C.NeckDiscs C.centeredCoord y τ r) {e e' : (serreGraph C.data).E}
    {w w' : ℂ} (hw : ‖w‖ ≤ r e.1) (hw' : ‖w'‖ ≤ r e'.1)
    (he : C.centeredPoint e w = C.centeredPoint e' w') : e = e' ∧ w = w' := by
  have hv : (flagPoint C.data e).1 = (flagPoint C.data e').1 := by
    rw [← fst_centeredPoint C e w, ← fst_centeredPoint C e' w', he]
  by_cases hf : e.1 = e'.1
  · have hee : e = e' := by
      by_contra hne
      have h2 : e' = (e.1, !e.2) := by
        obtain ⟨f, b⟩ := e
        obtain ⟨f', b'⟩ := e'
        simp only at hf
        subst hf
        cases b <;> cases b' <;> simp_all
      exact C.isTree.isAcyclic.src_ne_tgt e (by
        rw [SerreGraph.tgt_def, serreGraph_src, serreGraph_rev, serreGraph_src, ← h2]
        exact hv)
    subst hee
    refine ⟨rfl, ?_⟩
    have h2 := congrArg Sigma.snd he
    simp only [snd_centeredPoint] at h2
    exact OnePoint.coe_injective (smul_left_cancel _ h2)
  · exfalso
    obtain ⟨c, -, hce⟩ := C.exists_adjugate_centeredCoord_mulVec_eq_smul e w
    obtain ⟨c', hc', hce'⟩ := C.exists_adjugate_centeredCoord_mulVec_eq_smul e' w'
    rw [← he] at hce'
    have hlt := h.lt_norm_of_norm_le e e' hf
      (by rw [C.marking.specialPoint_inl, C.marking.specialPoint_inl]; exact hv)
      _ (OnePoint.toHomogeneous_ne_zero _) (by
        rw [hce]
        simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
          norm_mul, mul_one]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hw (norm_nonneg c))
    rw [hce'] at hlt
    simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, norm_mul,
      mul_one] at hlt
    have hc'' := norm_pos_iff.2 hc'
    nlinarith

end TreeCurve

end SymplecticGeometry.StableCurve

end
