/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Incl
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.LinearAlgebra.Matrix.Adjugate
import TauCeti.AlgebraicGeometry.Curves.NodalGluing.SerreGraph

/-!
# The points off the necks cover the smoothed tree

Let `C : TreeCurve L` be a tree of spheres with invertible coordinate matrices `Z e` at its
branches and gluing parameters `τ f`. The map `TreeCurve.smoothingIncl C τ h hy` of
`Smoothing/Incl.lean` sends a point `⟨u, z⟩` of the normalization to the class of `u` in the
smoothed tree, at `C.smoothingMoebius Z τ u • z`. This file shows that, when the radii fit the
necks, the points off the necks already cover the glued curve of the smoothed tree, as in
McDuff–Salamon's Appendix D and Pardon's §C.1, by first seeing how a point in the core of a
smoothed node looks from the other end of the node.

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
(`TreeCurve.NeckDiscs.mul_norm_le_and_norm_mul_lt_of_mul_norm_le`), from
`TreeCurve.NeckDiscs.le_norm_of_branchMatrix_mulVec` and
`TreeCurve.NeckDiscs.norm_mul_lt_of_le`. By `adjugate_mulVec_branchMatrix_mulVec`, `![a, b]` is a
nonzero multiple of `![τ e.1 * b', a']`.
On the boundary circle of the core, `r e.1 * ‖a‖ = ‖τ e.1‖ * ‖b‖`, the point lands on the circle
`r e.1 * ‖b'‖ = ‖a'‖`, so the first bound cannot be made strict.

Every point of the glued curve of the smoothed tree is the image of a point off the necks
(`TreeCurve.NeckDiscs.smoothingIncl_image_offNecks`). It is the class of `⟨c, w⟩` for a class `c`
with base component `b`, and each component `u` of `c` has a point
`(C.smoothingMoebius Z τ u)⁻¹ • w` with that image. Take, among the components at which this point
lies outside the core of the first branch of the path toward `b`, one farthest from `b` in the
tree (`TauCeti.SerreGraph.dist`); the base component itself qualifies. Its point is off the necks:
a smoothed node away from `b` (`TauCeti.SerreGraph.IsTree.crosses_src_or_crosses_tgt`) whose core
held the point would, by the step above, give a component one step farther from `b` that
qualifies too.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.smoothingMoebius_tgt_smul`: across a smoothed node,
  the Möbius transformations of its two ends differ by its branch matrix.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothingIncl_mk_inv_smul_smul`: moving a point to
  another component of its class by the Möbius transformations keeps its image.
* `SymplecticGeometry.StableCurve.TreeCurve.NeckDiscs.mul_norm_le_and_norm_mul_lt_of_mul_norm_le`:
  a point in the core at a smoothed node, moved to the other end, lies off the neck there.
* `SymplecticGeometry.StableCurve.TreeCurve.NeckDiscs.smoothingIncl_image_offNecks`,
  `SymplecticGeometry.StableCurve.TreeCurve.NeckDiscs.surjective_domRestrict_smoothingIncl`: the
  points off the necks cover the glued curve of the smoothed tree.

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
    rw [FlagPairData.contractClass_def, FlagPairData.contractClass_def]
    exact SerreGraph.collapseVertex_src_eq_tgt _ (e := e) he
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
  rw [hcz, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul,
    mul_left_comm, mul_left_comm ‖τ e.1‖] at hz
  have hle := hr.le_norm_of_branchMatrix_mulVec he (le_of_mul_le_mul_left hz (norm_pos_iff.2 hc))
  refine ⟨hle, hr.norm_mul_lt_of_le e.1 hle fun h0 ↦ ?_⟩
  rw [h0, norm_zero] at hle
  have hb := norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right hle (hr.pos e.1))
  exact Matrix.adjugate_mulVec_ne_zero (hr.det_ne_zero _) (OnePoint.toHomogeneous_ne_zero z')
    (funext (Fin.forall_fin_two.2 ⟨h0, hb⟩))

variable (τ) in
/-- **The points off the necks cover the glued curve of the smoothed tree.** If the radii `r` fit
the necks, every point of the glued curve of `C.smoothing τ h hy` is the image under
`TreeCurve.smoothingIncl` of a point off the necks.

A point of the glued curve is the class of `⟨c, w⟩`, `c` a class of components of `C`; each
component `u` of `c` carries the point `(C.smoothingMoebius Z τ u)⁻¹ • w` over it. Among the
components of `c` at which this point lies off the core of the branch toward the base component
`b` of `c`, one at the greatest distance from `b` will do: at a branch `e` out of it away from
`b`, with `τ e.1 ≠ 0`, a point in the core would put the point of the target of `e` off the core
of the reverse of `e`, the branch toward `b` there
(`TreeCurve.NeckDiscs.mul_norm_le_and_norm_mul_lt_of_mul_norm_le`), at a component of `c` one step
farther from `b`. -/
theorem NeckDiscs.smoothingIncl_image_offNecks (h : ∃ r, C.NeckDiscs Z y τ r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q) {r : C.Flag → ℝ} (hr : C.NeckDiscs Z y τ r) :
    C.smoothingIncl τ h hy '' C.offNecks Z τ r = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  induction x using Quotient.inductionOn with | h q => ?_
  obtain ⟨c, w⟩ := q
  set c' := C.smoothingComponentEquiv τ h hy c
  set b := C.data.contractBase {f | τ f ≠ 0} c'
  set pt : C.V → OnePoint ℂ := fun u ↦ (C.smoothingMoebius Z τ u)⁻¹ • w with hpt
  -- The components of `c` at which the point over `w` lies off the core of the branch toward `b`.
  set K := {u | C.data.contractClass {f | τ f ≠ 0} u = c' ∧ ∀ e, (serreGraph C.data).src e = u →
    (serreGraph C.data).Crosses u b e →
      ‖τ e.1‖ * ‖((Z e).adjugate *ᵥ OnePoint.toHomogeneous (pt u)) 1‖ <
        r e.1 * ‖((Z e).adjugate *ᵥ OnePoint.toHomogeneous (pt u)) 0‖}
  have hb : b ∈ K := ⟨FlagPairData.contractClass_contractBase _ _ _,
    fun e _ he ↦ (SerreGraph.not_crosses_self _ e he).elim⟩
  obtain ⟨u, ⟨hu, huK⟩, hmax⟩ :=
    Set.exists_max_image K (fun u ↦ (serreGraph C.data).dist u b) (Set.toFinite K)
      ⟨b, hb⟩
  refine ⟨⟨u, pt u⟩, mem_offNecks_iff.2 fun e he hs ↦ ?_, ?_⟩
  · have hs' : (serreGraph C.data).src e = u := by
      rw [serreGraph_src, ← Marking.specialPoint_inl]
      exact hs
    subst hs'
    rcases C.isTree.crosses_src_or_crosses_tgt e b with hc | hc
    · exact huK e rfl hc
    -- Otherwise `e` leads away from `b`, and its target would be a farther component of `K`.
    by_contra hlt
    have hrc : (serreGraph C.data).Crosses ((serreGraph C.data).tgt e) b
        ((serreGraph C.data).rev e) :=
      SerreGraph.crosses_rev.2 hc
    have ht : C.data.contractClass {f | τ f ≠ 0} ((serreGraph C.data).tgt e) = c' :=
      ((FlagPairData.contractClass_eq_iff C.isTree).2 fun e' he' ↦ by
        rw [(C.isTree.isAcyclic.crosses_src_tgt_iff e).1 he']
        exact he).symm.trans hu
    have hcore := (hr.mul_norm_le_and_norm_mul_lt_of_mul_norm_le he (not_lt.1 hlt)).2
    rw [hpt] at hcore
    dsimp only at hcore
    rw [smul_inv_smul] at hcore
    have htK : (serreGraph C.data).tgt e ∈ K := ⟨ht, fun e' hs'' hc' ↦ by
      obtain rfl := C.isTree.isAcyclic.eq_of_crosses_of_src_eq hc' hrc
        (hs''.trans (SerreGraph.src_rev _ e).symm)
      exact hcore⟩
    have hd := hrc.dist_src_eq
    rw [SerreGraph.src_rev, SerreGraph.tgt_rev] at hd
    have := hmax _ htK
    omega
  · rw [smoothingIncl_def]
    dsimp only [pt]
    rw [smul_inv_smul, hu, Equiv.symm_apply_apply]

variable (τ) in
/-- **The map off the necks onto the glued curve of the smoothed tree.** If the radii `r` fit the
necks, the restriction of `TreeCurve.smoothingIncl` to the points off the necks is surjective
(`TreeCurve.NeckDiscs.smoothingIncl_image_offNecks`). -/
theorem NeckDiscs.surjective_domRestrict_smoothingIncl (h : ∃ r, C.NeckDiscs Z y τ r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q) {r : C.Flag → ℝ} (hr : C.NeckDiscs Z y τ r) :
    Function.Surjective ((C.offNecks Z τ r).domRestrict (C.smoothingIncl τ h hy)) := by
  rw [← Set.range_eq_univ, Set.range_domRestrict]
  exact hr.smoothingIncl_image_offNecks τ h hy

end TreeCurve

end SymplecticGeometry.StableCurve

end
