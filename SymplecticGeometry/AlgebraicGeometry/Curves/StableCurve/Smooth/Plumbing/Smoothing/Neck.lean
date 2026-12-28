/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Matrix
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Classes
public import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo

/-!
# The necks of a partly smoothed tree of spheres

The plumbing of a tree of spheres `C : TreeCurve L` at its nodes, in the coordinates of
`Smooth/Plumbing/Matrix.lean`, depends on positions `x p ∈ ℂ` of the special points, each in the
coordinate of its component, and on one gluing parameter `t f ∈ ℂ` for each node `f`. The nodes
that it smooths are those with `t f ≠ 0`. Near a node `f`, with flag points at `a` and `b`, the
plumbing glues the annuli around `a` and `b` along `(z - a) (w - b) = t f`, as in McDuff–Salamon's
Appendix D and Pardon's §C.1. This file states when these necks stay away from one another and
from the other special points, and what this gives before any analysis.

`TreeCurve.NeckDiscs C x t r` says that radii `r f`, one for each node, fit the positions and
gluing parameters: `0 < r f` and `‖t f‖ < r f ^ 2`; the closed disc of radius `r f` around each
flag point of `f` misses every other special point of its component; and on one component the
closed discs of two different nodes are disjoint. The condition `‖t f‖ < r f ^ 2` makes the
Möbius map `z ↦ a + t f / (z - b)` of the plumbing matrix send the complement of the closed disc
of radius `‖t f‖ / r f` around `b`, the core of the neck there, into the open disc of radius `r f`
around `a`, and the complement of the open disc of radius `r f` around `b` into the core around
`a` (`TreeCurve.NeckDiscs.exists_plumbingMatrix_mulVec_eq_smul`).

Along the path in the tree from the source of a branch `e` to a component `u`, with `e` its first
branch, the transition matrix of the plumbing matrices then sends each point of `u` outside the
core at the last neck of the path, `∞` included, into the open disc around the flag point of `e`,
and into the core there if the path has more than one branch
(`TreeCurve.NeckDiscs.exists_transitionMatrix_mulVec_toHomogeneous_eq_smul_of_crosses`). The
proof goes by induction along the path, splitting off its first branch
(`TreeCurve.transitionMatrix_eq_mul_of_crosses`): on each intermediate component the open disc at
the node by which the path arrives misses the closed disc at the node by which it leaves, since
the first branches of the paths from one component towards two sides lie over different nodes
(`TreeCurve.fst_ne_fst_of_isBetween`). This needs no gluing parameter to be nonzero, since a
vanishing one sends everything to `a`. Seen from any component `m`, a point of `u` either stays
where it is, when `u = m`, or lands in the disc at the first neck from `m` towards `u`
(`TreeCurve.NeckDiscs.exists_transitionMatrix_mulVec_toHomogeneous_eq_smul`); this holds in
particular for the special points of `u` other than the flag point at the last neck.

For positions that are pairwise distinct on each component, one radius smaller than a third of
the distances between the special points of each component fits all gluing parameters near `0`
(`TreeCurve.exists_eventually_neckDiscs`).

Two components in one class of the curve smoothed at the nodes where `t f ≠ 0` are joined by a
path in the tree that crosses only such nodes (`FlagPairData.contractClass_eq_iff`), whose plumbing
matrices have determinant `-t f ≠ 0` (`TreeCurve.det_plumbingMatrix`). So the transition matrix
between them is invertible
(`TreeCurve.det_transitionMatrix_plumbingMatrix_ne_zero_of_contractClass_eq`), even where other
gluing parameters vanish: this is the general step
`TreeCurve.det_transitionMatrix_ne_zero_of_crosses` of `Smooth/Plumbing/Matrix.lean`.

Together these keep the special points of one class apart. Let `v`, `u` and `w` lie in one class,
and let `p` on `u` and `q` on `w` be different special points, marks or flag points of nodes that
are not smoothed, with positions distinct on each component. Then the transition matrices carry
them to different points of the projective line of `v`
(`TreeCurve.NeckDiscs.ofHomogeneous_transitionMatrix_mulVec_ne`). Both matrices split at the
median `m` of `v`, `u` and `w` in the tree (`TauCeti.SerreGraph.IsTree.existsUnique_isBetween`),
and the common factor from `v` to `m` is invertible
(`TreeCurve.det_transitionMatrix_mulVec_eq_zero_of_isBetween`). Seen from `m`, each point either
stays where it is, when it lies on `m`, or lands in the open disc at the first neck towards its
component. Since `m` lies between `u` and `w`, these first necks lie over different nodes, so
the two points lie in disjoint discs, or one of them is a special point of `m` outside the disc
of the other, or both are special points of `m`.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.NeckDiscs`: radii that fit positions and gluing
  parameters.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.exists_eventually_neckDiscs`: for positions distinct
  on each component, some radii fit all gluing parameters near `0`.
* `TreeCurve.NeckDiscs.exists_transitionMatrix_mulVec_toHomogeneous_eq_smul_of_crosses`,
  `TreeCurve.NeckDiscs.exists_transitionMatrix_mulVec_toHomogeneous_eq_smul`:
  along a path in the tree, the transition matrix sends the points outside the core at the last
  neck into the disc at the first neck.
* `TreeCurve.det_transitionMatrix_plumbingMatrix_ne_zero_of_contractClass_eq`:
  the transition matrix between two components of one class is invertible.
* `TreeCurve.NeckDiscs.ofHomogeneous_transitionMatrix_mulVec_ne`: the special points of the
  components of one class that survive the smoothing go to different points of the projective
  line of any component of the class.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open Set Filter Topology Metric TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} (C : TreeCurve L)

/-! ### Paths in the tree -/

/-- **The first branches towards two sides lie over different nodes.** If `m` lies between `u`
and `w` in the tree, the first branch of the path from `m` to `u` and that of the path from `m`
to `w` lie over different nodes. -/
theorem fst_ne_fst_of_isBetween {u m w : C.V} (hm : (serreGraph C.data).IsBetween u m w)
    {e e₂ : (serreGraph C.data).E} (hse : (serreGraph C.data).src e = m)
    (he : (serreGraph C.data).Crosses m u e) (hse₂ : (serreGraph C.data).src e₂ = m)
    (he₂ : (serreGraph C.data).Crosses m w e₂) : e.1 ≠ e₂.1 := by
  intro hf
  rcases serreGraph_eq_or_eq_rev_of_fst_eq hf with rfl | rfl
  · exact (C.isTree.isAcyclic.isBetween_iff_not_crosses hse he hm.nonempty_path_right).1 hm he₂
  · exact C.isTree.isAcyclic.src_ne_tgt e₂ (by rw [hse₂, ← hse, SerreGraph.src_rev])

/-! ### The discs around the nodes -/

/-- **Discs around the nodes that fit the necks.** For positions `x p` of the special points of
`C`, each in the coordinate of its component, gluing parameters `t f` and radii `r f`, one for
each node:
* `0 < r f` and `‖t f‖ < r f ^ 2` for every node `f`;
* the closed disc of radius `r f` around the position of a flag point of `f` contains the
  position of no other special point of the component of that flag point;
* on one component, the closed discs around the flag points of two different nodes are
  disjoint. -/
structure NeckDiscs (x : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) (r : C.Flag → ℝ) : Prop where
  /-- The radii are positive. -/
  pos : ∀ f, 0 < r f
  /-- Each gluing parameter is smaller than the square of the radius of its node. -/
  norm_lt_sq : ∀ f, ‖t f‖ < r f ^ 2
  /-- The closed disc around a flag point misses the other special points of its component. -/
  notMem_closedBall : ∀ (e : C.Flag × Bool) (q : C.Flag × Bool ⊕ L),
    (C.marking.specialPoint q).1 = (C.marking.specialPoint (.inl e)).1 → q ≠ .inl e →
      x q ∉ closedBall (x (.inl e)) (r e.1)
  /-- On one component, the closed discs of two different nodes are disjoint. -/
  disjoint_closedBall : ∀ e e' : C.Flag × Bool, e.1 ≠ e'.1 →
    (C.marking.specialPoint (.inl e)).1 = (C.marking.specialPoint (.inl e')).1 →
      Disjoint (closedBall (x (.inl e)) (r e.1)) (closedBall (x (.inl e')) (r e'.1))

namespace NeckDiscs

variable {C} {x : C.Flag × Bool ⊕ L → ℂ} {t : C.Flag → ℂ} {r : C.Flag → ℝ}

/-- Another special point of the component of a flag point of `f` lies farther than `r f` from
it. -/
theorem lt_norm_sub (h : C.NeckDiscs x t r) {e : C.Flag × Bool} {q : C.Flag × Bool ⊕ L}
    (hq : (C.marking.specialPoint q).1 = (C.marking.specialPoint (.inl e)).1)
    (hne : q ≠ .inl e) : r e.1 < ‖x q - x (.inl e)‖ := by
  simpa [mem_closedBall, dist_eq_norm] using h.notMem_closedBall e q hq hne


/-- A point of the closed disc around a flag point of a node lies farther than the radius of
another node from a flag point of that node on the same component. -/
theorem lt_norm_sub_of_norm_sub_le (h : C.NeckDiscs x t r) {e e' : C.Flag × Bool}
    (hne : e.1 ≠ e'.1)
    (hsrc : (C.marking.specialPoint (.inl e)).1 = (C.marking.specialPoint (.inl e')).1)
    {y : ℂ} (hy : ‖y - x (.inl e)‖ ≤ r e.1) : r e'.1 < ‖y - x (.inl e')‖ := by
  have := Set.disjoint_left.1 (h.disjoint_closedBall e e' hne hsrc)
    (by rwa [mem_closedBall, dist_eq_norm])
  rwa [mem_closedBall, dist_eq_norm, not_le] at this

/-- The gluing parameter of a node divided by its radius is smaller than the radius. -/
theorem norm_div_lt (h : C.NeckDiscs x t r) (f : C.Flag) : ‖t f‖ / r f < r f := by
  rw [div_lt_iff₀ (h.pos f), ← sq]
  exact h.norm_lt_sq f

open scoped Matrix in
/-- **The neck of one node.** The plumbing matrix of a branch `e` sends `![z, 1]`, for `z` outside
the closed disc of radius `‖t e.1‖ / r e.1` around the position of the flag point of the reverse
of `e`, to a nonzero multiple of `![y, 1]` with `y` in the open disc of radius `r e.1` around the
position of the flag point of `e`. If `z` lies at distance at least `r e.1` from that flag point,
then `y` even lies in the closed disc of radius `‖t e.1‖ / r e.1`, the core of the neck. -/
theorem exists_plumbingMatrix_mulVec_eq_smul (h : C.NeckDiscs x t r) (e : (serreGraph C.data).E)
    {z : ℂ} (hz : ‖t e.1‖ / r e.1 < ‖z - x (.inl ((serreGraph C.data).rev e))‖) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ y : ℂ,
      C.plumbingMatrix x t e *ᵥ ![z, 1] = c • ![y, 1] ∧ ‖y - x (.inl e)‖ < r e.1 ∧
        (r e.1 ≤ ‖z - x (.inl ((serreGraph C.data).rev e))‖ →
          ‖y - x (.inl e)‖ ≤ ‖t e.1‖ / r e.1) := by
  have hpos := (div_nonneg (norm_nonneg _) (h.pos e.1).le).trans_lt hz
  have hzb := norm_pos_iff.1 hpos
  refine ⟨_, hzb, _, C.plumbingMatrix_mulVec_eq_smul x t e (sub_ne_zero.1 hzb), ?_, fun hr ↦ ?_⟩
  · rw [add_sub_cancel_left, norm_div, div_lt_iff₀ hpos, mul_comm]
    rwa [div_lt_iff₀ (h.pos e.1)] at hz
  · rw [add_sub_cancel_left, norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (h.pos e.1) hr

open scoped Matrix in
/-- **The necks along a path.** Let `e` be the first branch of the path in the tree from the
source of `e` to `u`, and let `z` be a point of the projective line of `u` that, if it is finite,
lies outside the closed disc of radius `‖t e'.1‖ / r e'.1` around the position of the flag point
of the reverse of the last branch `e'` of the path. The transition matrix of the plumbing
matrices along the path sends the homogeneous coordinates of `z` to a nonzero multiple of
`![y, 1]` with `y` in the open disc of radius `r e.1` around the position of the flag point of
`e`; if `u` is not the target of `e`, then `y` even lies in the closed disc of radius
`‖t e.1‖ / r e.1` around it, the core of that neck. -/
theorem exists_transitionMatrix_mulVec_toHomogeneous_eq_smul_of_crosses (h : C.NeckDiscs x t r)
    {e : (serreGraph C.data).E} {u : C.V}
    (he : (serreGraph C.data).Crosses ((serreGraph C.data).src e) u e) {z : OnePoint ℂ}
    (hz : ∀ e', (serreGraph C.data).Crosses ((serreGraph C.data).src e) u e' →
      (serreGraph C.data).tgt e' = u → ∀ w : ℂ, z = w →
        ‖t e'.1‖ / r e'.1 < ‖w - x (.inl ((serreGraph C.data).rev e'))‖) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ y : ℂ, C.transitionMatrix (C.plumbingMatrix x t)
        ((serreGraph C.data).src e) u *ᵥ OnePoint.toHomogeneous z = c • ![y, 1] ∧
      ‖y - x (.inl e)‖ < r e.1 ∧
        (u ≠ (serreGraph C.data).tgt e → ‖y - x (.inl e)‖ ≤ ‖t e.1‖ / r e.1) := by
  induction hn : (serreGraph C.data).dist ((serreGraph C.data).src e) u
    using Nat.strong_induction_on generalizing e with
  | _ n ih =>
  rw [C.transitionMatrix_eq_mul_of_crosses _ he]
  by_cases hw : (serreGraph C.data).tgt e = u
  · -- The path is the branch `e` alone.
    subst hw
    rw [C.transitionMatrix_self _ ((serreGraph C.data).tgt e), Matrix.mul_one]
    induction z using OnePoint.rec with
    | infty =>
      refine ⟨1, one_ne_zero, x (.inl e), ?_, by simpa using h.pos e.1, fun h' ↦ absurd rfl h'⟩
      rw [OnePoint.toHomogeneous_infty, plumbingMatrix_mulVec_one_zero, one_smul]
    | coe z =>
      obtain ⟨c, hc, y, hy, hyr, -⟩ := h.exists_plumbingMatrix_mulVec_eq_smul e (hz e he rfl z rfl)
      exact ⟨c, hc, y, by rwa [OnePoint.toHomogeneous_coe], hyr, fun h' ↦ absurd rfl h'⟩
  obtain ⟨e₁, hs₁, he₁⟩ := exists_crosses_of_ne hw
  have hdist : (serreGraph C.data).dist ((serreGraph C.data).src e₁) u < n := by
    rw [hs₁, ← hn, he.dist_src_eq]
    lia
  obtain ⟨c, hc, y, hy, hyr, -⟩ := ih _ hdist (e := e₁) (by rwa [hs₁])
    (fun e' he' ↦ hz e' (he.isBetween_tgt.crosses_of_crosses_right (by rwa [hs₁] at he'))) rfl
  rw [hs₁] at hy
  -- The branch `e₁` that follows `e` lies over another node, so its open disc misses the closed
  -- disc around the flag point of the reverse of `e`, on the same component.
  have hne : ((serreGraph C.data).rev e).1 ≠ e₁.1 :=
    C.fst_ne_fst_of_isBetween he.isBetween_tgt (SerreGraph.src_rev _ e)
      (SerreGraph.crosses_rev.2 ((C.isTree.isAcyclic.crosses_src_tgt_iff e).2 rfl)) hs₁ he₁
  have hyz : r e.1 < ‖y - x (.inl ((serreGraph C.data).rev e))‖ := by
    have := h.lt_norm_sub_of_norm_sub_le hne.symm
      (by rw [Marking.fst_specialPoint_inl, Marking.fst_specialPoint_inl, SerreGraph.src_rev, hs₁])
      hyr.le
    rwa [serreGraph_rev_fst] at this
  obtain ⟨d, hd, y', hy', hy'r, hy't⟩ :=
    h.exists_plumbingMatrix_mulVec_eq_smul e ((h.norm_div_lt e.1).trans hyz)
  refine ⟨c * d, mul_ne_zero hc hd, y', ?_, hy'r, fun _ ↦ hy't hyz.le⟩
  rw [← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul, hy', smul_smul]

end NeckDiscs

/-- **Discs for small gluing parameters.** For positions of the special points that are pairwise
distinct on each component, there are radii that fit all gluing parameters near `0`. -/
theorem exists_eventually_neckDiscs [Finite L] (x : C.Flag × Bool ⊕ L → ℂ)
    (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      x p = x q → p = q) :
    ∃ r : C.Flag → ℝ, ∀ᶠ t in 𝓝 (0 : C.Flag → ℂ), C.NeckDiscs x t r := by
  -- A radius `ρ` with `3 * ρ` below the distance of any two special points of one component.
  have hρ : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ p q, (C.marking.specialPoint p).1 =
      (C.marking.specialPoint q).1 → p ≠ q → 3 * ρ < ‖x p - x q‖ := by
    refine eventually_all.2 fun p ↦ eventually_all.2 fun q ↦ ?_
    by_cases h : (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 ∧ p ≠ q
    · have hd : 0 < ‖x p - x q‖ := norm_pos_iff.2 (sub_ne_zero.2 fun he ↦ h.2 (hx p q h.1 he))
      have hc : Tendsto (fun ρ : ℝ ↦ 3 * ρ) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_const_mul (3 : ℝ)).tendsto 0
      filter_upwards [hc.eventually_lt_const hd] with ρ hρ _ _ using hρ
    · exact Eventually.of_forall fun ρ hp hne ↦ absurd ⟨hp, hne⟩ h
  obtain ⟨ρ, hρ, hρ0⟩ :=
    ((hρ.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  refine ⟨fun _ ↦ ρ, ?_⟩
  have ht : ∀ᶠ t in 𝓝 (0 : C.Flag → ℂ), ∀ f, ‖t f‖ < ρ ^ 2 := by
    refine eventually_all.2 fun f ↦ Tendsto.eventually_lt_const (pow_pos hρ0 2) ?_
    simpa using ((continuous_apply f).norm).tendsto (0 : C.Flag → ℂ)
  filter_upwards [ht] with t ht
  refine ⟨fun _ ↦ hρ0, ht, fun e q hq hne hmem ↦ ?_, fun e e' hee' he ↦ ?_⟩
  · rw [mem_closedBall, dist_eq_norm] at hmem
    linarith [hρ q (.inl e) hq hne]
  · refine closedBall_disjoint_closedBall ?_
    rw [dist_eq_norm]
    have := hρ (.inl e) (.inl e') he fun h ↦ hee' (by rw [Sum.inl_injective h])
    linarith

/-! ### The transition matrices within a class -/

section Class

variable {C} {K : Type*} [Field K] {x : C.Flag × Bool ⊕ L → K} {t : C.Flag → K}
  {S : Set C.Flag}

/-- **The transition matrices within a class are invertible.** If the gluing parameters of the
nodes of `S` do not vanish, the transition matrix of the plumbing matrices between two components
in one class of the curve smoothed at `S` has nonzero determinant. -/
theorem det_transitionMatrix_plumbingMatrix_ne_zero_of_contractClass_eq
    (ht : ∀ f ∈ S, t f ≠ 0) {u w : C.V} (h : C.data.contractClass S u = C.data.contractClass S w) :
    (C.transitionMatrix (C.plumbingMatrix x t) u w).det ≠ 0 :=
  C.det_transitionMatrix_ne_zero_of_crosses fun e he ↦ by
    rw [det_plumbingMatrix, neg_ne_zero]
    exact ht _ ((FlagPairData.contractClass_eq_iff C.isTree).1 h e he)


open scoped Matrix in
/-- **Splitting at a component of the class.** Let the gluing parameters of the nodes of `S` not
vanish, let `v` and `u` lie in one class of the curve smoothed at `S`, and let `m` lie between `v`
and both `u` and `w` in the tree. If the transition matrices of the plumbing matrices from `v`
carry vectors `P` on `u` and `Q` on `w` to dependent vectors, then so do those from `m`: both
transition matrices from `v` begin with the invertible one from `v` to `m`. -/
theorem det_transitionMatrix_mulVec_eq_zero_of_isBetween (ht : ∀ f ∈ S, t f ≠ 0)
    {v m u w : C.V} (hu : C.data.contractClass S v = C.data.contractClass S u)
    (hvu : (serreGraph C.data).IsBetween v m u) (hvw : (serreGraph C.data).IsBetween v m w)
    {P Q : Fin 2 → K}
    (h : (Matrix.of ![C.transitionMatrix (C.plumbingMatrix x t) v u *ᵥ P,
      C.transitionMatrix (C.plumbingMatrix x t) v w *ᵥ Q]).det = 0) :
    (Matrix.of ![C.transitionMatrix (C.plumbingMatrix x t) m u *ᵥ P,
      C.transitionMatrix (C.plumbingMatrix x t) m w *ᵥ Q]).det = 0 := by
  have hvm : C.data.contractClass S v = C.data.contractClass S m :=
    (FlagPairData.contractClass_eq_iff C.isTree).2 fun e he ↦
      (FlagPairData.contractClass_eq_iff C.isTree).1 hu e (hvu.crosses_of_crosses_left he)
  rw [C.transitionMatrix_eq_mul_of_isBetween _ hvu, C.transitionMatrix_eq_mul_of_isBetween _ hvw,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.det_of_mulVec_mulVec] at h
  exact (mul_eq_zero.1 h).resolve_left
    (det_transitionMatrix_plumbingMatrix_ne_zero_of_contractClass_eq ht hvm)

end Class

/-! ### The separation of the special points of a class -/

namespace NeckDiscs

variable {C} {x : C.Flag × Bool ⊕ L → ℂ} {t : C.Flag → ℂ} {r : C.Flag → ℝ} {S : Set C.Flag}

open scoped Matrix in
/-- **A point seen from another component.** Let `z` be a point of the projective line of `u`
that, if it is finite, lies outside the closed disc of radius `‖t e.1‖ / r e.1` around the
position of the flag point of the reverse of the last branch `e` of the path in the tree from `m`
to `u`. The transition matrix of the plumbing matrices from `m` to `u` sends the homogeneous
coordinates of `z` to a nonzero multiple of a vector `V`: either `u = m` and `V` gives `z`, or
`V = ![y, 1]` with `y` in the open disc of radius `r e.1` around the position of the flag point
of the first branch `e` of the path, and in the closed disc of radius `‖t e.1‖ / r e.1` around
it if `u` is not the target of `e`. -/
theorem exists_transitionMatrix_mulVec_toHomogeneous_eq_smul (h : C.NeckDiscs x t r)
    {m u : C.V} {z : OnePoint ℂ}
    (hz : ∀ e, (serreGraph C.data).Crosses m u e → (serreGraph C.data).tgt e = u →
      ∀ w : ℂ, z = w → ‖t e.1‖ / r e.1 < ‖w - x (.inl ((serreGraph C.data).rev e))‖) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ V : Fin 2 → ℂ,
      C.transitionMatrix (C.plumbingMatrix x t) m u *ᵥ OnePoint.toHomogeneous z = c • V ∧
        (u = m ∧ V = OnePoint.toHomogeneous z ∨ ∃ e y, (serreGraph C.data).src e = m ∧
          (serreGraph C.data).Crosses m u e ∧ V = ![y, 1] ∧ ‖y - x (.inl e)‖ < r e.1 ∧
            (u ≠ (serreGraph C.data).tgt e → ‖y - x (.inl e)‖ ≤ ‖t e.1‖ / r e.1)) := by
  by_cases hum : u = m
  · subst hum
    exact ⟨1, one_ne_zero, _, by simp, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨e, hs, he⟩ := exists_crosses_of_ne (Ne.symm hum)
  subst hs
  obtain ⟨c, hc, y, hy, hyr, hyt⟩ :=
    h.exists_transitionMatrix_mulVec_toHomogeneous_eq_smul_of_crosses he hz
  exact ⟨c, hc, _, hy, .inr ⟨e, y, rfl, he, rfl, hyr, hyt⟩⟩

open scoped Matrix in
/-- A special point `p` of `u` that is not a flag point of a node of `S`, carried to a component
`m` by the transition matrix, where the path from `m` to `u` crosses only nodes of `S`: either
`u = m` and the point stays at `x p`, or it lands in the open disc at the first neck of the path. -/
private theorem exists_transitionMatrix_mulVec_eq_smul_of_forall_crosses
    (h : C.NeckDiscs x t r) {m u : C.V}
    (hS : ∀ e, (serreGraph C.data).Crosses m u e → e.1 ∈ S) {p : C.Flag × Bool ⊕ L}
    (hp : (C.marking.specialPoint p).1 = u) (hpS : ∀ e, p = .inl e → e.1 ∉ S) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ y : ℂ, C.transitionMatrix (C.plumbingMatrix x t) m u *ᵥ ![x p, 1] =
      c • ![y, 1] ∧ (u = m ∧ y = x p ∨ ∃ e, (serreGraph C.data).src e = m ∧
        (serreGraph C.data).Crosses m u e ∧ ‖y - x (.inl e)‖ < r e.1) := by
  -- The point `p` lies outside the disc of radius `r e.1` at the last neck `e` of the path.
  have hz : ∀ e, (serreGraph C.data).Crosses m u e → (serreGraph C.data).tgt e = u →
      ∀ w : ℂ, ((x p : ℂ) : OnePoint ℂ) = w →
        ‖t e.1‖ / r e.1 < ‖w - x (.inl ((serreGraph C.data).rev e))‖ := by
    intro e he heu w hw
    rw [OnePoint.coe_eq_coe] at hw
    subst hw
    have := h.lt_norm_sub (e := (serreGraph C.data).rev e) (q := p)
      (by rw [hp, Marking.fst_specialPoint_inl, SerreGraph.src_rev, heu])
      fun hpe ↦ hpS _ hpe (by rw [serreGraph_rev_fst]; exact hS e he)
    rw [serreGraph_rev_fst] at this
    exact (h.norm_div_lt e.1).trans this
  obtain ⟨c, hc, V, hV, hVc⟩ := h.exists_transitionMatrix_mulVec_toHomogeneous_eq_smul hz
  rw [OnePoint.toHomogeneous_coe] at hV
  rcases hVc with ⟨hum, rfl⟩ | ⟨e, y, hse, he, rfl, hyr, -⟩
  · rw [OnePoint.toHomogeneous_coe] at hV
    exact ⟨c, hc, x p, hV, .inl ⟨hum, rfl⟩⟩
  · exact ⟨c, hc, y, hV, .inr ⟨e, hse, he, hyr⟩⟩

open scoped Matrix in
/-- The separation seen from a component `m` between `u` and `w`: the special points `p` of `u`
and `q` of `w`, carried to `m`, have independent homogeneous coordinates. -/
private theorem det_transitionMatrix_mulVec_ne_zero_of_isBetween (h : C.NeckDiscs x t r)
    (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 → x p = x q →
      p = q)
    {m u w : C.V} (hm : (serreGraph C.data).IsBetween u m w)
    (hSu : ∀ e, (serreGraph C.data).Crosses m u e → e.1 ∈ S)
    (hSw : ∀ e, (serreGraph C.data).Crosses m w e → e.1 ∈ S) {p q : C.Flag × Bool ⊕ L}
    (hp : (C.marking.specialPoint p).1 = u) (hq : (C.marking.specialPoint q).1 = w)
    (hpS : ∀ e, p = .inl e → e.1 ∉ S) (hqS : ∀ e, q = .inl e → e.1 ∉ S) (hpq : p ≠ q) :
    (Matrix.of ![C.transitionMatrix (C.plumbingMatrix x t) m u *ᵥ ![x p, 1],
      C.transitionMatrix (C.plumbingMatrix x t) m w *ᵥ ![x q, 1]]).det ≠ 0 := by
  obtain ⟨c, hc, y, hy, hyc⟩ :=
    h.exists_transitionMatrix_mulVec_eq_smul_of_forall_crosses hSu hp hpS
  obtain ⟨d, hd, z, hz, hzc⟩ :=
    h.exists_transitionMatrix_mulVec_eq_smul_of_forall_crosses hSw hq hqS
  rw [hy, hz, Matrix.det_of_smul_smul]
  refine mul_ne_zero (mul_ne_zero hc hd) ?_
  simp only [Matrix.det_fin_two_of, mul_one, one_mul, ne_eq, sub_eq_zero]
  -- A special point `s` of `m` that is not a flag point of a node of `S` lies outside the closed
  -- disc at a neck `e` from `m` over a node of `S`.
  have hout : ∀ {s : C.Flag × Bool ⊕ L} {e : (serreGraph C.data).E},
      (C.marking.specialPoint s).1 = m → (serreGraph C.data).src e = m → e.1 ∈ S →
        (∀ e, s = .inl e → e.1 ∉ S) → r e.1 < ‖x s - x (.inl e)‖ := fun hs he hS hsS ↦
    h.lt_norm_sub (by rw [hs, Marking.fst_specialPoint_inl, he]) fun h' ↦ hsS _ h' hS
  rcases hyc with ⟨hum, rfl⟩ | ⟨e, hse, he, hye⟩ <;>
    rcases hzc with ⟨hwm, rfl⟩ | ⟨e₂, hse₂, he₂, hze⟩
  · exact fun hxe ↦ hpq (hx p q (by rw [hp, hq, hum, hwm]) hxe)
  · rintro rfl
    linarith [hout (hp.trans hum) hse₂ (hSw e₂ he₂) hpS]
  · rintro rfl
    linarith [hout (hq.trans hwm) hse (hSu e he) hqS]
  -- The first necks towards `u` and towards `w` lie over different nodes, since `m` lies between
  -- `u` and `w`; so their closed discs are disjoint.
  rintro rfl
  exact (h.lt_norm_sub_of_norm_sub_le (C.fst_ne_fst_of_isBetween hm hse he hse₂ he₂)
    (by rw [Marking.fst_specialPoint_inl, Marking.fst_specialPoint_inl, hse, hse₂])
    hye.le).not_gt hze

open scoped Matrix in
/-- **The special points of a class stay apart.** Let the gluing parameters of the nodes of `S`
not vanish, and let the radii `r` fit the positions `x` and the gluing parameters `t`, the
positions being pairwise distinct on each component. Take components `v`, `u` and `w` in one
class of the curve smoothed at `S`, and different special points `p` of `u` and `q` of `w`, each
a mark or a flag point of a node outside `S`. Then the transition matrices of the plumbing
matrices carry `p` and `q` to different points of the projective line of `v`, either of which
may be `∞`. -/
theorem ofHomogeneous_transitionMatrix_mulVec_ne (h : C.NeckDiscs x t r)
    (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 → x p = x q →
      p = q)
    (ht : ∀ f ∈ S, t f ≠ 0) {v u w : C.V}
    (hu : C.data.contractClass S v = C.data.contractClass S u)
    (hw : C.data.contractClass S v = C.data.contractClass S w) {p q : C.Flag × Bool ⊕ L}
    (hp : (C.marking.specialPoint p).1 = u) (hq : (C.marking.specialPoint q).1 = w)
    (hpS : ∀ e, p = .inl e → e.1 ∉ S) (hqS : ∀ e, q = .inl e → e.1 ∉ S) (hpq : p ≠ q) :
    OnePoint.ofHomogeneous (C.transitionMatrix (C.plumbingMatrix x t) v u *ᵥ ![x p, 1]) ≠
      OnePoint.ofHomogeneous (C.transitionMatrix (C.plumbingMatrix x t) v w *ᵥ ![x q, 1]) := by
  -- Split both transition matrices at the median `m` of `v`, `u` and `w`.
  obtain ⟨m, ⟨hvu, hm, hvw⟩, -⟩ := C.isTree.existsUnique_isBetween v u w
  intro heq
  have hdet := det_transitionMatrix_mulVec_eq_zero_of_isBetween ht hu hvu hvw
    (OnePoint.det_eq_zero_of_ofHomogeneous_eq heq)
  rw [FlagPairData.contractClass_eq_iff C.isTree] at hu hw
  exact h.det_transitionMatrix_mulVec_ne_zero_of_isBetween hx hm
    (fun e he ↦ hu e (hvu.crosses_of_crosses_right he))
    (fun e he ↦ hw e (hvw.crosses_of_crosses_right he)) hp hq hpS hqS hpq hdet

end NeckDiscs

end TreeCurve

end SymplecticGeometry.StableCurve

end
