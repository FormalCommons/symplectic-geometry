/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo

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

Two points off the necks have the same image exactly when they are equal, or are the two flag
points of a node with `t f = 0`, or lie on the two ends of a branch `e` over a node with
`t f ≠ 0`, at finite points `z` and `z'` with `(z - a) (z' - b) = t f`, `a` and `b` being the
positions of the flag points of `e` and of its reverse
(`TreeCurve.NeckDiscs.smoothingIncl_eq_smoothingIncl_iff`). The images of two points agree on the
glued curve of the smoothed tree either on its normalization, which is the case of two points of
one class, or as the two flag points of a node with `t f = 0`, whose preimages off the necks are
those flag points of `C`. For two points of one class, the argument of
`TreeCurve.NeckDiscs.ofHomogeneous_transitionMatrix_mulVec_ne` in `Smoothing/Neck.lean` carries
over (`TreeCurve.NeckDiscs.eq_or_exists_mul_eq_of_ofHomogeneous_eq`): the transition matrices
split at the median `m` of the two components and the base component
(`TreeCurve.det_transitionMatrix_mulVec_eq_zero_of_isBetween`), and seen from `m` a point off the
necks on another component lands in the open disc at the first neck towards it, and in the core
of that neck unless it lies on the next component
(`TreeCurve.NeckDiscs.exists_transitionMatrix_mulVec_toHomogeneous_eq_smul` of
`Smoothing/Neck.lean`, whose hypothesis at the last neck holds off the necks). So two points on
different components can only meet across one smoothed node, where the condition is the equation
above, the Möbius map of the plumbing matrix being `z' ↦ a + t f / (z' - b)`.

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
* `SymplecticGeometry.StableCurve.TreeCurve.NeckDiscs.smoothingIncl_eq_smoothingIncl_iff`: the
  points off the necks that the map identifies.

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

/-! ### The plumbing relation -/

section Plumbing

variable {C} {x : C.Flag × Bool ⊕ L → ℂ} {t : C.Flag → ℂ} {r : C.Flag → ℝ}

open scoped Matrix

namespace NeckDiscs

/-- A point `z` of `u` off the necks, carried to a component `m` by the transition matrix, where
the path from `m` to `u` crosses only nodes with nonzero gluing parameter: either `u = m` and the
point stays at `z`, or it lands in the open disc at the first neck `e` of the path, and in the core
of that neck if `u` is not the target of `e`. -/
private theorem exists_transitionMatrix_mulVec_eq_smul_of_mem_offNecks (h : C.NeckDiscs x t r)
    {m u : C.V} (hS : ∀ e, (serreGraph C.data).Crosses m u e → t e.1 ≠ 0) {z : OnePoint ℂ}
    (hz : (⟨u, z⟩ : Σ _ : C.V, OnePoint ℂ) ∈ C.offNecks x t r) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ V : Fin 2 → ℂ,
      C.transitionMatrix (C.plumbingMatrix x t) m u *ᵥ OnePoint.toHomogeneous z = c • V ∧
        (u = m ∧ V = OnePoint.toHomogeneous z ∨ ∃ e y, (serreGraph C.data).src e = m ∧
          (serreGraph C.data).Crosses m u e ∧ V = ![y, 1] ∧ ‖y - x (.inl e)‖ < r e.1 ∧
            (u ≠ (serreGraph C.data).tgt e → ‖y - x (.inl e)‖ ≤ ‖t e.1‖ / r e.1)) := by
  refine h.exists_transitionMatrix_mulVec_toHomogeneous_eq_smul fun e he heu w hw ↦ ?_
  -- The last neck of the path is smoothed, so `z` lies outside its core.
  have hoff := hz ((serreGraph C.data).rev e) (by rw [serreGraph_rev_fst]; exact hS e he)
    (by rw [Marking.fst_specialPoint_inl, SerreGraph.src_rev, heu])
  rw [serreGraph_rev_fst, hw] at hoff
  simpa [mem_closedBall, dist_eq_norm] using hoff

end NeckDiscs

/-- The plumbing relation between two points of the normalization is symmetric: a branch `e` from
the component of `p` to that of `q` gives the reverse branch from `q` to `p`. -/
private theorem exists_mul_eq_symm {p q : Σ _ : C.V, OnePoint ℂ}
    (h : ∃ e : (serreGraph C.data).E, t e.1 ≠ 0 ∧ (serreGraph C.data).src e = p.1 ∧
      (serreGraph C.data).tgt e = q.1 ∧ ∃ z z' : ℂ, p.2 = z ∧ q.2 = z' ∧
        (z - x (.inl e)) * (z' - x (.inl ((serreGraph C.data).rev e))) = t e.1) :
    ∃ e : (serreGraph C.data).E, t e.1 ≠ 0 ∧ (serreGraph C.data).src e = q.1 ∧
      (serreGraph C.data).tgt e = p.1 ∧ ∃ z z' : ℂ, q.2 = z ∧ p.2 = z' ∧
        (z - x (.inl e)) * (z' - x (.inl ((serreGraph C.data).rev e))) = t e.1 := by
  obtain ⟨e, ht, hs, htg, z, z', hz, hz', hzz⟩ := h
  refine ⟨(serreGraph C.data).rev e, by rwa [serreGraph_rev_fst], by rwa [SerreGraph.src_rev],
    by rwa [SerreGraph.tgt_rev], z', z, hz', hz, ?_⟩
  rw [SerreGraph.rev_rev, serreGraph_rev_fst, mul_comm, hzz]

namespace NeckDiscs

/-- One point on the median and one beyond it. Let `p` be a point off the necks, `e` a branch out of
the component of `p` over a node with `t e.1 ≠ 0`, on the path to the component of `q`, and let
the transition matrix carry `q` to a multiple of `![y, 1]` with `y` in the core of the neck of
`e` unless the component of `q` is the target of `e`. If `p` sits at `y`, then `p` and `q` are
finite points on the two ends of `e` with `(z - a) * (z' - b) = t e.1`. -/
private theorem exists_mul_eq_of_src_eq (h : C.NeckDiscs x t r) {p q : Σ _ : C.V, OnePoint ℂ}
    (hp : p ∈ C.offNecks x t r) {e : (serreGraph C.data).E} (ht : t e.1 ≠ 0)
    (hs : (serreGraph C.data).src e = p.1)
    (he : (serreGraph C.data).Crosses p.1 q.1 e) {c y : ℂ}
    (hy : C.transitionMatrix (C.plumbingMatrix x t) p.1 q.1 *ᵥ OnePoint.toHomogeneous q.2 =
      c • ![y, 1])
    (hyt : q.1 ≠ (serreGraph C.data).tgt e → ‖y - x (.inl e)‖ ≤ ‖t e.1‖ / r e.1)
    (hpy : p.2 = y) :
    ∃ e : (serreGraph C.data).E, t e.1 ≠ 0 ∧ (serreGraph C.data).src e = p.1 ∧
      (serreGraph C.data).tgt e = q.1 ∧ ∃ z z' : ℂ, p.2 = z ∧ q.2 = z' ∧
        (z - x (.inl e)) * (z' - x (.inl ((serreGraph C.data).rev e))) = t e.1 := by
  -- The point `p` lies outside the core of the neck of `e`.
  have hoff : ‖t e.1‖ / r e.1 < ‖y - x (.inl e)‖ := by
    have := hp e ht (by rw [Marking.fst_specialPoint_inl, hs])
    rw [hpy] at this
    simpa [mem_closedBall, dist_eq_norm] using this
  by_cases hw : q.1 = (serreGraph C.data).tgt e
  swap
  · exact absurd (hyt hw) (not_le.2 hoff)
  obtain ⟨u, z⟩ := p
  obtain ⟨w, z'⟩ := q
  dsimp only at hs hw hy hpy ⊢
  subst hs hw
  rw [C.transitionMatrix_src_tgt] at hy
  induction z' using OnePoint.rec with
  | infty =>
    -- The point `∞` goes to the flag point of `e`, in the core of its neck.
    rw [OnePoint.toHomogeneous_infty, plumbingMatrix_mulVec_one_zero] at hy
    have h1 := congrFun hy 1
    have h0 := congrFun hy 0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
      mul_one] at h0 h1
    rw [← h1, one_mul] at h0
    rw [← h0, sub_self, norm_zero] at hoff
    exact absurd hoff (not_lt.2 (div_nonneg (norm_nonneg _) (h.pos e.1).le))
  | coe z' =>
    rw [OnePoint.toHomogeneous_coe, plumbingMatrix_mulVec_vecCons_one] at hy
    have h1 := congrFun hy 1
    have h0 := congrFun hy 0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
      mul_one] at h0 h1
    refine ⟨e, ht, rfl, rfl, y, z', hpy, rfl, ?_⟩
    rw [← h1] at h0
    linear_combination -h0

/-- **The plumbing relation seen from the components of one class.** Let the radii `r` fit the
positions `x` and the gluing parameters `t`, and let `p` and `q` be points off the necks on
components in the class of `v` in the curve smoothed at the nodes with `t f ≠ 0`. If the
transition matrices of the plumbing matrices carry them to the same point of the projective line
of `v`, then `p = q`, or `p` and `q` lie on the two ends of a branch `e` over a node with
`t e.1 ≠ 0`, at finite points `z` and `z'` with `(z - a) * (z' - b) = t e.1`, where `a` and `b`
are the positions of the flag points of `e` and of its reverse. -/
theorem eq_or_exists_mul_eq_of_ofHomogeneous_eq (h : C.NeckDiscs x t r) {v : C.V}
    {p q : Σ _ : C.V, OnePoint ℂ} (hp : p ∈ C.offNecks x t r) (hq : q ∈ C.offNecks x t r)
    (hu : C.data.contractClass {f | t f ≠ 0} v = C.data.contractClass {f | t f ≠ 0} p.1)
    (hw : C.data.contractClass {f | t f ≠ 0} v = C.data.contractClass {f | t f ≠ 0} q.1)
    (heq : OnePoint.ofHomogeneous (C.transitionMatrix (C.plumbingMatrix x t) v p.1 *ᵥ
        OnePoint.toHomogeneous p.2) =
      OnePoint.ofHomogeneous (C.transitionMatrix (C.plumbingMatrix x t) v q.1 *ᵥ
        OnePoint.toHomogeneous q.2)) :
    p = q ∨ ∃ e : (serreGraph C.data).E, t e.1 ≠ 0 ∧ (serreGraph C.data).src e = p.1 ∧
      (serreGraph C.data).tgt e = q.1 ∧ ∃ z z' : ℂ, p.2 = z ∧ q.2 = z' ∧
        (z - x (.inl e)) * (z' - x (.inl ((serreGraph C.data).rev e))) = t e.1 := by
  -- Split both transition matrices at the median `m` of `v`, `p.1` and `q.1`.
  obtain ⟨m, ⟨hvu, hm, hvw⟩, -⟩ := C.isTree.existsUnique_isBetween v p.1 q.1
  have hdet := det_transitionMatrix_mulVec_eq_zero_of_isBetween (fun _ hf ↦ hf) hu hvu hvw
    (OnePoint.det_eq_zero_of_ofHomogeneous_eq heq)
  rw [FlagPairData.contractClass_eq_iff C.isTree] at hu hw
  obtain ⟨c, hc, V, hV, hVc⟩ := h.exists_transitionMatrix_mulVec_eq_smul_of_mem_offNecks
    (fun e he ↦ hu e (hvu.crosses_of_crosses_right he)) hp
  obtain ⟨d, hd, W, hW, hWc⟩ := h.exists_transitionMatrix_mulVec_eq_smul_of_mem_offNecks
    (fun e he ↦ hw e (hvw.crosses_of_crosses_right he)) hq
  rw [hV, hW, Matrix.det_of_smul_smul] at hdet
  replace hdet := (mul_eq_zero.1 hdet).resolve_left (mul_ne_zero hc hd)
  have hV0 : V ≠ 0 := by
    rcases hVc with ⟨-, rfl⟩ | ⟨_, _, -, -, rfl, -⟩
    · exact OnePoint.toHomogeneous_ne_zero _
    · exact fun h' ↦ one_ne_zero (congrFun h' 1)
  have hW0 : W ≠ 0 := by
    rcases hWc with ⟨-, rfl⟩ | ⟨_, _, -, -, rfl, -⟩
    · exact OnePoint.toHomogeneous_ne_zero _
    · exact fun h' ↦ one_ne_zero (congrFun h' 1)
  have hVW := (OnePoint.ofHomogeneous_eq_ofHomogeneous_iff hV0 hW0).2 hdet
  rcases hVc with ⟨hum, rfl⟩ | ⟨e, y, hse, he, rfl, hye, hyt⟩ <;>
    rcases hWc with ⟨hwm, rfl⟩ | ⟨e₂, z, hse₂, he₂, rfl, hze, hzt⟩
  · -- Both points lie on `m`.
    left
    rw [OnePoint.ofHomogeneous_toHomogeneous, OnePoint.ofHomogeneous_toHomogeneous] at hVW
    exact Sigma.ext (hum.trans hwm.symm) (heq_of_eq hVW)
  · -- `p` lies on `m`, and `q` lands at the first neck towards it.
    rw [OnePoint.ofHomogeneous_toHomogeneous, OnePoint.ofHomogeneous_vecCons_one] at hVW
    subst hum
    right
    exact h.exists_mul_eq_of_src_eq hp (hw e₂ (hvw.crosses_of_crosses_right he₂)) hse₂ he₂
      hW hzt hVW
  · -- `q` lies on `m`, and `p` lands at the first neck towards it.
    rw [OnePoint.ofHomogeneous_toHomogeneous, OnePoint.ofHomogeneous_vecCons_one] at hVW
    subst hwm
    right
    exact exists_mul_eq_symm (h.exists_mul_eq_of_src_eq hq
      (hu e (hvu.crosses_of_crosses_right he)) hse he hV hyt hVW.symm)
  -- The first necks towards `p.1` and towards `q.1` lie over different nodes, since `m` lies
  -- between them; so their closed discs are disjoint.
  rw [OnePoint.ofHomogeneous_vecCons_one, OnePoint.ofHomogeneous_vecCons_one,
    OnePoint.coe_eq_coe] at hVW
  subst hVW
  exact absurd hze (h.lt_norm_sub_of_norm_sub_le (C.fst_ne_fst_of_isBetween hm hse he hse₂ he₂)
    (by rw [Marking.fst_specialPoint_inl, Marking.fst_specialPoint_inl, hse, hse₂])
    hye.le).not_gt

end NeckDiscs

end Plumbing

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

/-! ### The plumbing relation of the map -/

section Relation

variable {C} {x : C.Flag × Bool ⊕ L → ℂ} {t : C.Flag → ℂ} {r : C.Flag → ℝ}

open scoped Matrix

/-- A special point `σ` of `C` that is a mark or a flag point of a node with vanishing gluing
parameter is in no plumbing relation with a point off the necks: across a smoothed node, a point
off the necks meets only points inside the open disc of radius `r` around the flag point at the
other end, which misses the other special points of that component. -/
private theorem not_mul_eq_of_specialPoint (h : C.NeckDiscs x t r) {p : Σ _ : C.V, OnePoint ℂ}
    (hp : p ∈ C.offNecks x t r) {σ : C.Flag × Bool ⊕ L} (hσ : ∀ e, σ = .inl e → t e.1 = 0)
    (e : (serreGraph C.data).E) (ht : t e.1 ≠ 0) (hs : (serreGraph C.data).src e = p.1)
    (htg : (serreGraph C.data).tgt e = (C.marking.specialPoint σ).1) {z z' : ℂ} (hz : p.2 = z)
    (hz' : (x σ : OnePoint ℂ) = z')
    (hzz : (z - x (.inl e)) * (z' - x (.inl ((serreGraph C.data).rev e))) = t e.1) : False := by
  rw [OnePoint.coe_eq_coe] at hz'
  subst hz'
  have hoff := hp e ht (by rw [Marking.fst_specialPoint_inl, hs])
  rw [hz] at hoff
  have h1 : ‖t e.1‖ / r e.1 < ‖z - x (.inl e)‖ := by
    simpa [mem_closedBall, dist_eq_norm] using hoff
  have h2 := h.lt_norm_sub (e := (serreGraph C.data).rev e) (q := σ)
    (by rw [Marking.fst_specialPoint_inl, SerreGraph.src_rev, htg])
    (fun h' ↦ ht (by simpa [serreGraph_rev_fst] using hσ _ h'))
  rw [serreGraph_rev_fst] at h2
  have := mul_lt_mul'' h1 h2 (div_nonneg (norm_nonneg _) (h.pos e.1).le) (h.pos e.1).le
  rw [div_mul_cancel₀ _ (h.pos e.1).ne', ← norm_mul, hzz] at this
  exact lt_irrefl _ this

variable (h : ∃ r, C.NeckDiscs x t r)
  (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 → x p = x q → p = q)

/-- A point off the necks whose image in the normalization of the smoothed tree is the flag point
of a branch `g` of the smoothed tree is the flag point of the corresponding branch of `C`, at its
position. -/
private theorem eq_flagPoint_of_mk_eq (hr : C.NeckDiscs x t r) {p : Σ _ : C.V, OnePoint ℂ}
    (hp : p ∈ C.offNecks x t r) (g : (C.smoothing x t h hx).Flag × Bool)
    (hg : (⟨(C.smoothingComponentEquiv x t h hx).symm (C.data.contractClass _ p.1),
      OnePoint.ofHomogeneous (C.transitionMatrix (C.plumbingMatrix x t)
        (C.data.contractBase {f | t f ≠ 0} (C.data.contractClass {f | t f ≠ 0} p.1)) p.1 *ᵥ
          OnePoint.toHomogeneous p.2)⟩ : Σ _ : (C.smoothing x t h hx).V, OnePoint ℂ) =
      flagPoint (C.smoothing x t h hx).data g) :
    p = ⟨(C.marking.specialPoint (.inl ((C.smoothingNodeEquiv x t h hx g.1 : C.Flag), g.2))).1,
      x (.inl ((C.smoothingNodeEquiv x t h hx g.1 : C.Flag), g.2))⟩ := by
  set σ : C.Flag × Bool ⊕ L := .inl ((C.smoothingNodeEquiv x t h hx g.1 : C.Flag), g.2)
  have hσ : ∀ e, σ = .inl e → t e.1 = 0 := by
    intro e he
    obtain rfl := Sum.inl_injective he
    exact (C.smoothingNodeEquiv x t h hx g.1).property
  rw [← Marking.specialPoint_inl, specialPoint_smoothing, smoothingSpecialPointIndex_inl,
    smoothingPoint_def] at hg
  obtain ⟨hc, h2⟩ := Sigma.mk.inj hg
  replace hc := (C.smoothingComponentEquiv x t h hx).symm.injective hc
  replace h2 := eq_of_heq h2
  rw [← hc, ← OnePoint.toHomogeneous_coe] at h2
  rcases hr.eq_or_exists_mul_eq_of_ofHomogeneous_eq (q := ⟨(C.marking.specialPoint σ).1, x σ⟩) hp
    (hr.mk_specialPoint_mem_offNecks hσ) (FlagPairData.contractClass_contractBase _ _ _)
    ((FlagPairData.contractClass_contractBase _ _ _).trans hc) h2 with h' | h'
  · exact h'
  · obtain ⟨e, ht, hs, htg, z, z', hz, hz', hzz⟩ := h'
    exact (not_mul_eq_of_specialPoint hr hp hσ e ht hs htg hz hz' hzz).elim

variable {h hx} in
/-- **The plumbing relation.** Let the radii `r` fit the positions `x` and the gluing parameters
`t`. Two points `p` and `q` off the necks have the same image in the glued curve of the smoothed
tree exactly when
* `p = q`; or
* they are the two flag points of a node `f` with `t f = 0`, at their positions; or
* they lie on the two ends of a branch `e` over a node with `t e.1 ≠ 0`, at finite points `z` and
  `z'` with `(z - a) * (z' - b) = t e.1`, where `a` and `b` are the positions of the flag points
  of `e` and of its reverse. -/
theorem NeckDiscs.smoothingIncl_eq_smoothingIncl_iff (hr : C.NeckDiscs x t r)
    {p q : Σ _ : C.V, OnePoint ℂ} (hp : p ∈ C.offNecks x t r) (hq : q ∈ C.offNecks x t r) :
    C.smoothingIncl x t h hx p = C.smoothingIncl x t h hx q ↔
      p = q ∨
        (∃ (f : C.Flag) (s : Bool), t f = 0 ∧
          p = ⟨(C.marking.specialPoint (.inl (f, s))).1, x (.inl (f, s))⟩ ∧
          q = ⟨(C.marking.specialPoint (.inl (f, !s))).1, x (.inl (f, !s))⟩) ∨
        ∃ e : (serreGraph C.data).E, t e.1 ≠ 0 ∧ (serreGraph C.data).src e = p.1 ∧
          (serreGraph C.data).tgt e = q.1 ∧ ∃ z z' : ℂ, p.2 = z ∧ q.2 = z' ∧
            (z - x (.inl e)) * (z' - x (.inl ((serreGraph C.data).rev e))) = t e.1 := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rw [smoothingIncl_def, smoothingIncl_def] at heq
    rcases (gluedRel_def _ _ _).1 ((gluedRelSetoid_r _ _ _).1 (Quotient.exact heq)) with
      hrep | hflag
    · -- The images agree on the normalization of the smoothed tree.
      obtain ⟨hc, h2⟩ := Sigma.mk.inj hrep
      replace hc := (C.smoothingComponentEquiv x t h hx).symm.injective hc
      replace h2 := eq_of_heq h2
      rw [← hc] at h2
      rcases hr.eq_or_exists_mul_eq_of_ofHomogeneous_eq hp hq
        (FlagPairData.contractClass_contractBase _ _ _)
        ((FlagPairData.contractClass_contractBase _ _ _).trans hc) h2 with h' | h'
      exacts [.inl h', .inr (.inr h')]
    · -- The images are the two flag points of a node of the smoothed tree.
      obtain ⟨g, h1, h2⟩ := flagRel_iff_exists_flagPoint.1 hflag
      exact .inr (.inl ⟨_, g.2, (C.smoothingNodeEquiv x t h hx g.1).property,
        eq_flagPoint_of_mk_eq h hx hr hp g h1, eq_flagPoint_of_mk_eq h hx hr hq _ h2⟩)
  rintro (rfl | ⟨f, s, hf, rfl, rfl⟩ | ⟨e, ht, hs, htg, z, z', hz, hz', hzz⟩)
  · rfl
  · rw [smoothingIncl_flag_of_eq_zero _ _ _ _ _ hf, smoothingIncl_flag_of_eq_zero _ _ _ _ _ hf]
  obtain ⟨u, z₀⟩ := p
  obtain ⟨w, z₀'⟩ := q
  dsimp only at hs htg hz hz'
  subst hz hz'
  -- The two ends of `e` lie in one class, and the plumbing matrix of `e` carries `z'` to `z`.
  have hc : C.data.contractClass {f | t f ≠ 0} u = C.data.contractClass {f | t f ≠ 0} w :=
    (FlagPairData.contractClass_eq_iff C.isTree).2 fun e' he' ↦ by
      rw [← hs, ← htg] at he'
      rw [(C.isTree.isAcyclic.crosses_src_tgt_iff e).1 he']
      exact ht
  have hT : C.transitionMatrix (C.plumbingMatrix x t) u w = C.plumbingMatrix x t e := by
    rw [← hs, ← htg]
    exact C.transitionMatrix_src_tgt _ e
  have hzb : z' ≠ x (.inl ((serreGraph C.data).rev e)) := fun h' ↦ ht (by simp [← hzz, h'])
  have hz : x (.inl e) + t e.1 / (z' - x (.inl ((serreGraph C.data).rev e))) = z := by
    rw [← hzz, mul_div_cancel_right₀ _ (sub_ne_zero.2 hzb), add_sub_cancel]
  rw [smoothingIncl_coe, smoothingIncl_coe, hc,
    ← ofHomogeneous_transitionMatrix_mulVec_mulVec_of_contractClass_eq (fun _ hf ↦ hf)
      ((FlagPairData.contractClass_contractBase _ _ _).trans hc.symm) w ![z', 1],
    hT, C.plumbingMatrix_mulVec_eq_smul x t e hzb, hz,
    Matrix.mulVec_smul, OnePoint.ofHomogeneous_smul_of_ne_zero (sub_ne_zero.2 hzb)]

end Relation

end TreeCurve

end SymplecticGeometry.StableCurve

end
