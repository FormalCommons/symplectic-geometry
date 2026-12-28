/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Basic
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

/-!
# The points off the necks and their map into the smoothed tree of spheres

Let `C : TreeCurve L` be a tree of spheres, `x p ∈ ℂ` positions of its special points, `t f ∈ ℂ`
gluing parameters and `r f` radii, one for each node. The plumbing of `C` at the nodes with
`t f ≠ 0`, as in McDuff–Salamon's Appendix D and Pardon's §C.1, glues the annuli
`‖t f‖ / r f < ‖z - a‖ < r f` around the flag points of such a node, at `a` on one side and `b` on
the other, along `(z - a) (z' - b) = t f`, and leaves out the cores, the closed discs of radius
`‖t f‖ / r f` around the two flag points.

`TreeCurve.offNecks C x t r` is the set of points of the normalization `Σ _ : C.V, OnePoint ℂ`
that lie in none of these closed discs, for the nodes with `t f ≠ 0`; a node with `t f = 0`
removes nothing. It is open (`TreeCurve.isOpen_offNecks`), and when the radii fit the necks
(`TreeCurve.NeckDiscs`) it contains the special points that survive the smoothing, the marks and
the flag points of the nodes with `t f = 0`
(`TreeCurve.NeckDiscs.mk_specialPoint_mem_offNecks`).

`TreeCurve.smoothingIncl C x t h hx` sends a point `⟨u, z⟩` of the normalization to the glued
curve of the smoothed tree `C.smoothing x t h hx` of `Smoothing/Basic.lean`: to the class of `u`,
at the image of `z` under the transition matrix of the plumbing matrices from `u` to the base
component of the class, as `TreeCurve.smoothingPoint` does for the special points. In homogeneous
coordinates `OnePoint.toHomogeneous z`, `z` is `![z, 1]` for `z ∈ ℂ` and `![1, 0]` for `∞`
(`TreeCurve.smoothingIncl_coe`, `TreeCurve.smoothingIncl_infty`). The transition matrix within a
class is invertible (`TreeCurve.det_transitionMatrix_plumbingMatrix_ne_zero_of_contractClass_eq`),
so on each component this is a Möbius transformation (`TreeCurve.smoothingIncl_mk_eq_smul`),
which is continuous; hence the map is continuous (`TreeCurve.continuous_smoothingIncl`). It sends
each surviving special point of `C`, at its position `x p`, to the corresponding special point of
the smoothed tree (`TreeCurve.smoothingIncl_smoothingSpecialPointIndex`): the marks to the marks
(`TreeCurve.smoothingIncl_mark`), and the flag points of a node with `t f = 0` to its node
(`TreeCurve.smoothingIncl_flag_of_eq_zero`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.offNecks`: the points off the necks.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothingIncl`: their map into the glued curve of the
  smoothed tree.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.isOpen_offNecks`: the points off the necks form an
  open set.
* `SymplecticGeometry.StableCurve.TreeCurve.continuous_smoothingIncl`: the map is continuous.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothingIncl_mark`,
  `SymplecticGeometry.StableCurve.TreeCurve.smoothingIncl_flag_of_eq_zero`: it sends the marks of
  `C` to those of the smoothed tree, and the flag points of the nodes with vanishing gluing
  parameter to the nodes of the smoothed tree.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open Set Metric TauCeti NodalGluing

open scoped Matrix OnePoint

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} (C : TreeCurve L)

/-! ### The points off the necks -/

section OffNecks

variable (x : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) (r : C.Flag → ℝ)

/-- **The points off the necks.** The points `⟨u, z⟩` of the normalization of `C` such that, for
every node `f` with `t f ≠ 0` and each of its flag points on `u`, `z` lies outside the closed disc
of radius `‖t f‖ / r f` around the position of that flag point. -/
def offNecks : Set (Σ _ : C.V, OnePoint ℂ) :=
  {p | ∀ e : C.Flag × Bool, t e.1 ≠ 0 → (C.marking.specialPoint (.inl e)).1 = p.1 →
    p.2 ∉ ((↑) : ℂ → OnePoint ℂ) '' closedBall (x (.inl e)) (‖t e.1‖ / r e.1)}

variable {C x t r} in
theorem mem_offNecks_iff {p : Σ _ : C.V, OnePoint ℂ} :
    p ∈ C.offNecks x t r ↔ ∀ e : C.Flag × Bool, t e.1 ≠ 0 →
      (C.marking.specialPoint (.inl e)).1 = p.1 →
        p.2 ∉ ((↑) : ℂ → OnePoint ℂ) '' closedBall (x (.inl e)) (‖t e.1‖ / r e.1) :=
  Iff.rfl

/-- **The points off the necks form an open set**, since finitely many closed discs are left
out on each component. -/
theorem isOpen_offNecks : IsOpen (C.offNecks x t r) := by
  rw [isOpen_sigma_iff]
  intro u
  have : Sigma.mk u ⁻¹' C.offNecks x t r = ⋂ (e : C.Flag × Bool) (_ : t e.1 ≠ 0)
      (_ : (C.marking.specialPoint (.inl e)).1 = u),
        (((↑) : ℂ → OnePoint ℂ) '' closedBall (x (.inl e)) (‖t e.1‖ / r e.1))ᶜ := by
    ext z
    simp only [mem_preimage, mem_offNecks_iff, mem_iInter, mem_compl_iff]
  rw [this]
  exact isOpen_iInter_of_finite fun e ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_iInter_of_finite fun _ ↦
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl

variable {C x t r} in
/-- **The surviving special points lie off the necks.** If the radii fit the necks, a mark or a
flag point of a node with `t f = 0`, at its position, lies off the necks: the other special points
of a component lie outside the closed disc of radius `r f` around a flag point of `f`, which
contains the one of radius `‖t f‖ / r f`. -/
theorem NeckDiscs.mk_specialPoint_mem_offNecks (h : C.NeckDiscs x t r)
    {p : C.Flag × Bool ⊕ L} (hp : ∀ e, p = .inl e → t e.1 = 0) :
    (⟨(C.marking.specialPoint p).1, x p⟩ : Σ _ : C.V, OnePoint ℂ) ∈ C.offNecks x t r := by
  rintro e he hu ⟨z, hz, hzp⟩
  rw [OnePoint.coe_eq_coe] at hzp
  subst hzp
  refine h.notMem_closedBall e p hu.symm (fun hpe ↦ he (hp e hpe)) ?_
  exact closedBall_subset_closedBall (h.norm_div_lt e.1).le hz

end OffNecks

/-! ### The map into the smoothed tree -/

section Incl

variable (x : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) (h : ∃ r, C.NeckDiscs x t r)
  (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 → x p = x q → p = q)

/-- **The map of the normalization into the smoothed tree.** It sends a point `⟨u, z⟩` to the
class of `u` in the glued curve of `C.smoothing x t h hx`, at the image of `z` under the
transition matrix of the plumbing matrices from `u` to the base component of that class, on the
homogeneous coordinates `OnePoint.toHomogeneous z`. It is defined on the whole normalization,
though the plumbing uses only its restriction to the points off the necks. -/
noncomputable def smoothingIncl (p : Σ _ : C.V, OnePoint ℂ) :
    GluedCurve (C.smoothing x t h hx).data :=
  Quotient.mk _ ⟨(C.smoothingComponentEquiv x t h hx).symm (C.data.contractClass _ p.1),
    OnePoint.ofHomogeneous (C.transitionMatrix (C.plumbingMatrix x t)
      (C.data.contractBase {f | t f ≠ 0} (C.data.contractClass {f | t f ≠ 0} p.1)) p.1 *ᵥ
        OnePoint.toHomogeneous p.2)⟩

theorem smoothingIncl_def (p : Σ _ : C.V, OnePoint ℂ) :
    C.smoothingIncl x t h hx p =
      Quotient.mk _ ⟨(C.smoothingComponentEquiv x t h hx).symm (C.data.contractClass _ p.1),
        OnePoint.ofHomogeneous (C.transitionMatrix (C.plumbingMatrix x t)
          (C.data.contractBase {f | t f ≠ 0} (C.data.contractClass {f | t f ≠ 0} p.1)) p.1 *ᵥ
            OnePoint.toHomogeneous p.2)⟩ :=
  (rfl)

/-- The map at a finite point `z` of a component `u`: the transition matrix applied to
`![z, 1]`. -/
theorem smoothingIncl_coe (u : C.V) (z : ℂ) :
    C.smoothingIncl x t h hx ⟨u, z⟩ =
      Quotient.mk _ ⟨(C.smoothingComponentEquiv x t h hx).symm (C.data.contractClass _ u),
        OnePoint.ofHomogeneous (C.transitionMatrix (C.plumbingMatrix x t)
          (C.data.contractBase {f | t f ≠ 0} (C.data.contractClass {f | t f ≠ 0} u)) u *ᵥ
            ![z, 1])⟩ := by
  rw [smoothingIncl_def, OnePoint.toHomogeneous_coe]

/-- The map at the point `∞` of a component `u`: the transition matrix applied to `![1, 0]`. -/
theorem smoothingIncl_infty (u : C.V) :
    C.smoothingIncl x t h hx ⟨u, ∞⟩ =
      Quotient.mk _ ⟨(C.smoothingComponentEquiv x t h hx).symm (C.data.contractClass _ u),
        OnePoint.ofHomogeneous (C.transitionMatrix (C.plumbingMatrix x t)
          (C.data.contractBase {f | t f ≠ 0} (C.data.contractClass {f | t f ≠ 0} u)) u *ᵥ
            ![1, 0])⟩ := by
  rw [smoothingIncl_def, OnePoint.toHomogeneous_infty]

/-- **On each component the map is a Möbius transformation.** On a component `u`, the map sends
`z` to the class of `u`, at the image of `z` under the invertible transition matrix of the
plumbing matrices from `u` to the base component of that class, as an element of
`GL (Fin 2) ℂ`. -/
theorem smoothingIncl_mk_eq_smul (u : C.V) (z : OnePoint ℂ) :
    C.smoothingIncl x t h hx ⟨u, z⟩ =
      Quotient.mk _ ⟨(C.smoothingComponentEquiv x t h hx).symm (C.data.contractClass _ u),
        Matrix.GeneralLinearGroup.mkOfDetNeZero _
          (det_transitionMatrix_plumbingMatrix_ne_zero_of_contractClass_eq (x := x)
            (S := {f | t f ≠ 0}) (fun _ hf ↦ hf)
            (C.data.contractClass_contractBase _ (C.data.contractClass {f | t f ≠ 0} u))) •
          z⟩ := by
  rw [smoothingIncl_def, ← OnePoint.ofHomogeneous_mulVec_toHomogeneous,
    Matrix.GeneralLinearGroup.val_mkOfDetNeZero]

/-- **The map into the smoothed tree is continuous.** On each component it is the Möbius
transformation of an invertible transition matrix (`TreeCurve.smoothingIncl_mk_eq_smul`),
followed by the quotient map. -/
theorem continuous_smoothingIncl : Continuous (C.smoothingIncl x t h hx) := by
  refine continuous_sigma fun u ↦ ?_
  simp_rw [smoothingIncl_mk_eq_smul]
  exact continuous_quotient_mk'.comp (continuous_sigmaMk.comp (continuous_const_smul _))

/-- **The surviving special points go to the special points of the smoothed tree.** The special
point of `C` that a branch or a label of the smoothed tree names, at its position `x p`, goes to
the special point of that branch or label. -/
theorem smoothingIncl_smoothingSpecialPointIndex (q : (C.smoothing x t h hx).Flag × Bool ⊕ L) :
    C.smoothingIncl x t h hx
        ⟨(C.marking.specialPoint (C.smoothingSpecialPointIndex x t h hx q)).1,
          x (C.smoothingSpecialPointIndex x t h hx q)⟩ =
      Quotient.mk _ ((C.smoothing x t h hx).marking.specialPoint q) := by
  rw [smoothingIncl_coe, specialPoint_smoothing, smoothingPoint_def]

/-- **The marks go to the marks.** The mark of a label `l` of `C`, at its position `x (.inr l)`,
goes to the mark of `l` on the smoothed tree. -/
theorem smoothingIncl_mark (l : L) :
    C.smoothingIncl x t h hx ⟨(C.marking.specialPoint (.inr l)).1, x (.inr l)⟩ =
      Quotient.mk _ ((C.smoothing x t h hx).marking.point l) := by
  simpa only [smoothingSpecialPointIndex_inr, Marking.specialPoint_inr] using
    C.smoothingIncl_smoothingSpecialPointIndex x t h hx (.inr l)

/-- **The flag points of a node that stays go to its node.** For a node `f` with `t f = 0`, each of
its flag points, at its position `x (.inl (f, s))`, goes to the node of the smoothed tree that
`f` gives (`TreeCurve.smoothingNodeEquiv`). -/
theorem smoothingIncl_flag_of_eq_zero {f : C.Flag} (hf : t f = 0) (s : Bool) :
    C.smoothingIncl x t h hx ⟨(C.marking.specialPoint (.inl (f, s))).1, x (.inl (f, s))⟩ =
      nodeOfFlag _ ((C.smoothingNodeEquiv x t h hx).symm ⟨f, hf⟩) := by
  simpa only [smoothingSpecialPointIndex_inl, Equiv.apply_symm_apply, Marking.specialPoint_inl,
    mk_flagPoint] using
    C.smoothingIncl_smoothingSpecialPointIndex x t h hx
      (.inl ((C.smoothingNodeEquiv x t h hx).symm ⟨f, hf⟩, s))

end Incl

end TreeCurve

end SymplecticGeometry.StableCurve

end
