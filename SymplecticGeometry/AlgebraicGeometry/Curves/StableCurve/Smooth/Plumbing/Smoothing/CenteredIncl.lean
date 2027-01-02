/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Centered
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Incl

/-!
# The points off the necks that the plumbing identifies, in centred coordinates

`Smoothing/Incl.lean` describes the points off the necks that the map
`TreeCurve.smoothingIncl` into the smoothed tree of spheres identifies
(`TreeCurve.NeckDiscs.smoothingIncl_eq_smoothingIncl_iff`), in the coordinates of any invertible
coordinate matrices. This file reads that description in the coordinates
`TreeCurve.centeredCoord` centred at the flag points, with the vectors `TreeCurve.specialVector`
of `Smoothing/Centered.lean`, where the plumbing at a node is `w * w' = τ f`, as in Pardon's
§C.1.

A point at the centred coordinate `w` at a branch `e` that lies off the necks satisfies
`‖τ e.1‖ < r e.1 * ‖w‖` when `τ e.1 ≠ 0`
(`TreeCurve.norm_lt_mul_norm_of_centeredPoint_mem_offNecks`). The points at centred coordinates
`w` at `e` and `w'` at its reverse have the same image when `w * w' = τ e.1`
(`TreeCurve.smoothingIncl_centeredPoint_eq_smoothingIncl_centeredPoint_rev`, which reads
`TreeCurve.smoothingIncl_eq_smoothingIncl_of_mul_eq_centered` in these coordinates).

So, when the radii `r` fit the necks, two points `p` and `q` off the necks on the source and the
target of a branch `e` with `τ e.1 ≠ 0` have the same image exactly when they are the points at
centred coordinates `w` at `e` and `w'` at its reverse with `w * w' = τ e.1`
(`TreeCurve.NeckDiscs.smoothingIncl_eq_smoothingIncl_iff_centeredPoint`): the other cases of the
plumbing relation cannot occur, since a tree has no loops and no two branches with the same ends,
and off the necks neither coordinate `b` nor `b'` vanishes, so the points are at the centred
coordinates `a / b` and `a' / b'` (`TreeCurve.eq_centeredPoint_div`). Then both coordinates lie
in the annulus `‖τ e.1‖ / r e.1 < ‖w‖ < r e.1`
(`TreeCurve.NeckDiscs.exists_centeredPoint_of_smoothingIncl_eq`). This is the converse of
`TreeCurve.smoothingIncl_eq_smoothingIncl_of_mul_eq_centered`.

## Main results

* `TreeCurve.smoothingIncl_centeredPoint_eq_smoothingIncl_centeredPoint_rev`:
  the points at centred coordinates with `w * w' = τ e.1` have the same image.
* `TreeCurve.NeckDiscs.smoothingIncl_eq_smoothingIncl_iff_centeredPoint`:
  the points off the necks at the two ends of a smoothed node that the map identifies are those
  at centred coordinates with `w * w' = τ e.1`.
* `TreeCurve.NeckDiscs.exists_centeredPoint_of_smoothingIncl_eq`:
  their centred coordinates lie in the open annulus of the neck.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open TauCeti NodalGluing

open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} {C : TreeCurve L}

/-- **The point at a centred coordinate off the necks.** If the point at the centred coordinate
`w` at a branch `e` with `τ e.1 ≠ 0` lies off the necks of the radii `r`, then
`‖τ e.1‖ < r e.1 * ‖w‖`. -/
theorem norm_lt_mul_norm_of_centeredPoint_mem_offNecks {τ : C.Flag → ℂ} {r : C.Flag → ℝ}
    {e : (serreGraph C.data).E} {w : ℂ}
    (hp : C.centeredPoint e w ∈ C.offNecks C.centeredCoord τ r) (ht : τ e.1 ≠ 0) :
    ‖τ e.1‖ < r e.1 * ‖w‖ := by
  have h := mem_offNecks_iff.1 hp e ht
    (by rw [Marking.fst_specialPoint_inl, fst_centeredPoint, serreGraph_src])
  obtain ⟨c, hc, hce⟩ := C.exists_adjugate_centeredCoord_mulVec_eq_smul e w
  rw [hce] at h
  simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, norm_mul,
    mul_one] at h
  exact lt_of_mul_lt_mul_right (by linarith) (norm_nonneg c)

/-- **The plumbing relation at centred coordinates.** At a branch `e` with `τ e.1 ≠ 0`, the point
at the centred coordinate `w` at `e` and the point at the centred coordinate `w'` at the reverse
branch have the same image in the glued curve of the smoothed tree when `w * w' = τ e.1`. -/
theorem smoothingIncl_centeredPoint_eq_smoothingIncl_centeredPoint_rev {τ : C.Flag → ℂ}
    {h : ∃ r, C.NeckDiscs C.centeredCoord C.specialVector τ r} {e : (serreGraph C.data).E}
    (ht : τ e.1 ≠ 0) {w w' : ℂ} (hw : w * w' = τ e.1) :
    C.smoothingIncl τ h C.eq_of_det_specialVector_eq_zero (C.centeredPoint e w) =
      C.smoothingIncl τ h C.eq_of_det_specialVector_eq_zero
        (C.centeredPoint ((serreGraph C.data).rev e) w') := by
  have := smoothingIncl_eq_smoothingIncl_of_mul_eq_centered (h := h)
    (hy := C.eq_of_det_specialVector_eq_zero) C.det_centeredCoord_ne_zero ht hw
  rwa [centeredPoint_def, centeredPoint_def, ← serreGraph_src, ← serreGraph_src,
    SerreGraph.src_rev]

namespace NeckDiscs

variable {τ : C.Flag → ℂ} {r : C.Flag → ℝ}
  {h : ∃ r, C.NeckDiscs C.centeredCoord C.specialVector τ r}

/-- **The plumbing relation in centred coordinates, off the necks.** Let the radii `r` fit the
necks in the centred coordinates, and let `p` and `q` be points off the necks on the source and
the target of a branch `e` with `τ e.1 ≠ 0`. Then `p` and `q` have the same image in the glued
curve of the smoothed tree exactly when they are the points at the centred coordinates `w` at `e`
and `w'` at its reverse, with `w * w' = τ e.1`. -/
theorem smoothingIncl_eq_smoothingIncl_iff_centeredPoint
    (hr : C.NeckDiscs C.centeredCoord C.specialVector τ r) {p q : Σ _ : C.V, OnePoint ℂ}
    (hp : p ∈ C.offNecks C.centeredCoord τ r) (hq : q ∈ C.offNecks C.centeredCoord τ r)
    {e : (serreGraph C.data).E} (ht : τ e.1 ≠ 0) (hs : (serreGraph C.data).src e = p.1)
    (htg : (serreGraph C.data).tgt e = q.1) :
    C.smoothingIncl τ h C.eq_of_det_specialVector_eq_zero p =
        C.smoothingIncl τ h C.eq_of_det_specialVector_eq_zero q ↔
      ∃ w w' : ℂ, p = C.centeredPoint e w ∧
        q = C.centeredPoint ((serreGraph C.data).rev e) w' ∧ w * w' = τ e.1 := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases (hr.smoothingIncl_eq_smoothingIncl_iff C.specialVector_ne_zero hp hq).1 heq with
      rfl | ⟨f, s, hf, rfl, rfl⟩ | ⟨e', -, hs', htg', hrel⟩
    · -- A tree has no loops.
      exact (C.isTree.isAcyclic.src_ne_tgt e (hs.trans htg.symm)).elim
    · -- The branch between the components of the two flag points of `f` is `(f, s)`.
      refine (ht ?_).elim
      rw [C.isTree.isAcyclic.eq_of_src_eq_of_tgt_eq (f := (f, s))
        (hs.trans (Marking.fst_specialPoint_inl _ _)) (htg.trans (by
          rw [Marking.fst_specialPoint_inl, serreGraph_src, serreGraph_tgt]))]
      exact hf
    · obtain rfl := C.isTree.isAcyclic.eq_of_src_eq_of_tgt_eq (hs'.trans hs.symm)
        (htg'.trans htg.symm)
      have h1 := mem_offNecks_iff.1 hp e' ht (by rw [Marking.fst_specialPoint_inl, hs'])
      have h2 := mem_offNecks_iff.1 hq ((serreGraph C.data).rev e')
        (by rwa [serreGraph_rev_fst])
        (by rw [Marking.fst_specialPoint_inl, SerreGraph.src_rev, htg'])
      rw [serreGraph_rev_fst] at h2
      set a := ((C.centeredCoord e').adjugate *ᵥ OnePoint.toHomogeneous p.2) 0
      set b := ((C.centeredCoord e').adjugate *ᵥ OnePoint.toHomogeneous p.2) 1
      set a' := ((C.centeredCoord ((serreGraph C.data).rev e')).adjugate *ᵥ
        OnePoint.toHomogeneous q.2) 0
      set b' := ((C.centeredCoord ((serreGraph C.data).rev e')).adjugate *ᵥ
        OnePoint.toHomogeneous q.2) 1
      -- Off the necks, the coordinates `a` and `a'` do not vanish, so neither do `b` and `b'`.
      have ha : a ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero, mul_zero] at h1
        exact (by positivity : (0 : ℝ) ≤ ‖τ e'.1‖ * ‖b‖).not_gt h1
      have ha' : a' ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero, mul_zero] at h2
        exact (by positivity : (0 : ℝ) ≤ ‖τ e'.1‖ * ‖b'‖).not_gt h2
      have hbb : τ e'.1 * b * b' ≠ 0 := hrel ▸ mul_ne_zero ha ha'
      have hb : b ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hbb)
      have hb' : b' ≠ 0 := right_ne_zero_of_mul hbb
      refine ⟨a / b, a' / b', C.eq_centeredPoint_div hs' hb,
        C.eq_centeredPoint_div (by rw [SerreGraph.src_rev, htg']) hb', ?_⟩
      rw [div_mul_div_comm, hrel]
      field_simp
  · rintro ⟨w, w', rfl, rfl, hw⟩
    exact smoothingIncl_centeredPoint_eq_smoothingIncl_centeredPoint_rev ht hw

/-- **Identified points off the necks lie in the open annulus of the neck.** Let the radii `r`
fit the necks in the centred coordinates, and let `p` and `q` be points off the necks on the
source and the target of a branch `e` with `τ e.1 ≠ 0` that have the same image in the glued curve
of the smoothed tree. Then they are the points at centred coordinates `w` at `e` and `w'` at its
reverse with `w * w' = τ e.1`, and both `w` and `w'` lie in the open annulus
`‖τ e.1‖ / r e.1 < ‖·‖ < r e.1`. -/
theorem exists_centeredPoint_of_smoothingIncl_eq
    (hr : C.NeckDiscs C.centeredCoord C.specialVector τ r) {p q : Σ _ : C.V, OnePoint ℂ}
    (hp : p ∈ C.offNecks C.centeredCoord τ r) (hq : q ∈ C.offNecks C.centeredCoord τ r)
    {e : (serreGraph C.data).E} (ht : τ e.1 ≠ 0) (hs : (serreGraph C.data).src e = p.1)
    (htg : (serreGraph C.data).tgt e = q.1)
    (heq : C.smoothingIncl τ h C.eq_of_det_specialVector_eq_zero p =
      C.smoothingIncl τ h C.eq_of_det_specialVector_eq_zero q) :
    ∃ w w' : ℂ, p = C.centeredPoint e w ∧
      q = C.centeredPoint ((serreGraph C.data).rev e) w' ∧ w * w' = τ e.1 ∧
      ‖τ e.1‖ / r e.1 < ‖w‖ ∧ ‖w‖ < r e.1 ∧ ‖τ e.1‖ / r e.1 < ‖w'‖ ∧ ‖w'‖ < r e.1 := by
  obtain ⟨w, w', rfl, rfl, hw⟩ :=
    (hr.smoothingIncl_eq_smoothingIncl_iff_centeredPoint hp hq ht hs htg).1 heq
  have h1 := norm_lt_mul_norm_of_centeredPoint_mem_offNecks hp ht
  have h2 := norm_lt_mul_norm_of_centeredPoint_mem_offNecks hq
    (by rwa [serreGraph_rev_fst])
  rw [serreGraph_rev_fst] at h2
  have hn : ‖w‖ * ‖w'‖ = ‖τ e.1‖ := by rw [← norm_mul, hw]
  have hpos := hr.pos e.1
  have hw0 : 0 < ‖w‖ := pos_of_mul_pos_right ((norm_nonneg _).trans_lt h1) hpos.le
  have hw0' : 0 < ‖w'‖ := pos_of_mul_pos_right ((norm_nonneg _).trans_lt h2) hpos.le
  refine ⟨w, w', rfl, rfl, hw, (div_lt_iff₀ hpos).2 (by linarith), ?_,
    (div_lt_iff₀ hpos).2 (by linarith), ?_⟩
  · exact lt_of_mul_lt_mul_right (by linarith) hw0'.le
  · exact lt_of_mul_lt_mul_left (by linarith) hw0.le

end NeckDiscs

end TreeCurve

end SymplecticGeometry.StableCurve

end
