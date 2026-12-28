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
Möbius map `z ↦ a + t f / (z - b)` of the plumbing matrix send the complement of the open disc of
radius `r f` around `b` into the closed disc of radius `‖t f‖ / r f` around `a`, the core of
the neck, which lies in the open disc of radius `r f`
(`TreeCurve.NeckDiscs.exists_plumbingMatrix_mulVec_eq_smul`).

Along the path in the tree from the source of a branch `e` to the target of a branch `e'`, with
`e` its first branch and `e'` its last, the transition matrix of the plumbing matrices then sends
each point outside the open disc around the flag point of the reverse of `e'` into the core
around the flag point of `e` (`TreeCurve.NeckDiscs.exists_transitionMatrix_mulVec_eq_smul`). The
proof goes by induction along the path, splitting off its first branch
(`TreeCurve.transitionMatrix_eq_mul_of_crosses`): on each intermediate component the open disc at
the node by which the path arrives misses the closed disc at the node by which it leaves. This
needs no gluing parameter to be nonzero, since a vanishing one sends everything to `a`. In
particular every special point of the target of `e'` other than that flag point lands in the core
around the flag point of `e`
(`TreeCurve.NeckDiscs.exists_transitionMatrix_mulVec_eq_smul_of_specialPoint`).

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
and the common factor from `v` to `m` is invertible. Seen from `m`, each point either stays where
it is, when it lies on `m`, or lands in the open disc at the first neck towards its component.
Since `m` lies between `u` and `w`, these first necks lie over different nodes, so the two
points lie in disjoint discs, or one of them is a special point of `m` outside the disc of the
other, or both are special points of `m`.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.NeckDiscs`: radii that fit positions and gluing
  parameters.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.exists_eventually_neckDiscs`: for positions distinct
  on each component, some radii fit all gluing parameters near `0`.
* `TreeCurve.NeckDiscs.exists_transitionMatrix_mulVec_eq_smul`,
  `TreeCurve.NeckDiscs.exists_transitionMatrix_mulVec_eq_smul_of_specialPoint`:
  along a path in the tree, the transition matrix sends the points beyond the last neck, among
  them the special points there, into the core of the first neck.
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

/-- The gluing parameter of a node divided by its radius is smaller than the radius. -/
theorem norm_div_lt (h : C.NeckDiscs x t r) (f : C.Flag) : ‖t f‖ / r f < r f := by
  rw [div_lt_iff₀ (h.pos f), ← sq]
  exact h.norm_lt_sq f

open scoped Matrix in
/-- **The neck of one node.** The plumbing matrix of a branch `e` sends `![z, 1]`, for `z` at
distance at least `r e.1` from the position of the flag point of the reverse of `e`, to a
nonzero multiple of `![y, 1]` with `y` in the closed disc of radius `‖t e.1‖ / r e.1` around the
position of the flag point of `e`, which lies in the open disc of radius `r e.1`
(`TreeCurve.NeckDiscs.norm_div_lt`). -/
theorem exists_plumbingMatrix_mulVec_eq_smul (h : C.NeckDiscs x t r) (e : (serreGraph C.data).E)
    {z : ℂ} (hz : r e.1 ≤ ‖z - x (.inl ((serreGraph C.data).rev e))‖) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ y : ℂ,
      C.plumbingMatrix x t e *ᵥ ![z, 1] = c • ![y, 1] ∧ ‖y - x (.inl e)‖ ≤ ‖t e.1‖ / r e.1 := by
  have hpos := (h.pos e.1).trans_le hz
  have hzb := norm_pos_iff.1 hpos
  refine ⟨_, hzb, _, C.plumbingMatrix_mulVec_eq_smul x t e (sub_ne_zero.1 hzb), ?_⟩
  rw [add_sub_cancel_left, norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (h.pos e.1) hz

open scoped Matrix in
/-- **The necks along a path.** Let `e` be the first branch and `e'` the last branch of the path
in the tree from the source of `e` to the target of `e'`. The transition matrix of the plumbing
matrices along this path sends `![z, 1]`, for `z` at distance at least `r e'.1` from the position
of the flag point of the reverse of `e'`, to a nonzero multiple of `![y, 1]` with `y` in the closed
disc of radius `‖t e.1‖ / r e.1` around the position of the flag point of `e`. -/
theorem exists_transitionMatrix_mulVec_eq_smul (h : C.NeckDiscs x t r)
    {e e' : (serreGraph C.data).E}
    (he : (serreGraph C.data).Crosses ((serreGraph C.data).src e) ((serreGraph C.data).tgt e') e)
    (he' : (serreGraph C.data).Crosses ((serreGraph C.data).src e) ((serreGraph C.data).tgt e')
      e')
    {z : ℂ} (hz : r e'.1 ≤ ‖z - x (.inl ((serreGraph C.data).rev e'))‖) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ y : ℂ, C.transitionMatrix (C.plumbingMatrix x t)
        ((serreGraph C.data).src e) ((serreGraph C.data).tgt e') *ᵥ ![z, 1] = c • ![y, 1] ∧
      ‖y - x (.inl e)‖ ≤ ‖t e.1‖ / r e.1 := by
  induction hn : (serreGraph C.data).dist ((serreGraph C.data).src e) ((serreGraph C.data).tgt e')
    using Nat.strong_induction_on generalizing e with
  | _ n ih =>
  rw [C.transitionMatrix_eq_mul_of_crosses _ he]
  by_cases hw : (serreGraph C.data).tgt e = (serreGraph C.data).tgt e'
  · -- The path is the branch `e` alone, so `e' = e`.
    obtain rfl : e' = e := (C.isTree.isAcyclic.crosses_src_tgt_iff e).1 (hw ▸ he')
    rw [C.transitionMatrix_self _ ((serreGraph C.data).tgt e'), Matrix.mul_one]
    exact h.exists_plumbingMatrix_mulVec_eq_smul e' hz
  obtain ⟨e₁, hs₁, he₁⟩ := exists_crosses_of_ne hw
  -- The rest of the path, from the target of `e`, still ends with `e'`.
  have he'₁ : (serreGraph C.data).Crosses ((serreGraph C.data).src e₁)
      ((serreGraph C.data).tgt e') e' := by
    rw [hs₁]
    refine (C.isTree.isAcyclic.crosses_or_crosses he'
      he.isBetween_tgt.nonempty_path_left).resolve_left fun h' ↦ hw ?_
    rw [(C.isTree.isAcyclic.crosses_src_tgt_iff e).1 h']
  have hdist : (serreGraph C.data).dist ((serreGraph C.data).src e₁)
      ((serreGraph C.data).tgt e') < n := by
    rw [hs₁, ← hn, he.dist_src_eq]
    lia
  obtain ⟨c, hc, y, hy, hyr⟩ := ih _ hdist (e := e₁) (by rwa [hs₁]) he'₁ rfl
  rw [hs₁] at hy
  -- The branch `e₁` that follows `e` lies over another node, so its open disc misses the closed
  -- disc around the flag point of the reverse of `e`, on the same component.
  have hne : e₁.1 ≠ ((serreGraph C.data).rev e).1 := by
    rw [serreGraph_rev_fst]
    intro hf
    rcases serreGraph_eq_or_eq_rev_of_fst_eq hf with rfl | rfl
    · exact C.isTree.isAcyclic.src_ne_tgt e₁ hs₁
    · exact he.not_crosses_rev (he.isBetween_tgt.crosses_of_crosses_right he₁)
  have hsrc : (C.marking.specialPoint (.inl e₁)).1 =
      (C.marking.specialPoint (.inl ((serreGraph C.data).rev e))).1 :=
    by rw [Marking.fst_specialPoint_inl, Marking.fst_specialPoint_inl, SerreGraph.src_rev, hs₁]
  have hyz : r e.1 ≤ ‖y - x (.inl ((serreGraph C.data).rev e))‖ := by
    have hmem : y ∈ closedBall (x (.inl e₁)) (r e₁.1) := by
      rw [mem_closedBall, dist_eq_norm]
      exact hyr.trans (h.norm_div_lt _).le
    have := Set.disjoint_left.1 (h.disjoint_closedBall _ _ hne hsrc) hmem
    rw [mem_closedBall, dist_eq_norm, not_le, serreGraph_rev_fst] at this
    exact this.le
  obtain ⟨d, hd, y', hy', hy'r⟩ := h.exists_plumbingMatrix_mulVec_eq_smul e hyz
  refine ⟨c * d, mul_ne_zero hc hd, y', ?_, hy'r⟩
  rw [← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul, hy', smul_smul]

open scoped Matrix in
/-- **The special points beyond a path of necks.** Let `e` be the first branch and `e'` the last
branch of the path in the tree from the source of `e` to the target of `e'`. The transition
matrix of the plumbing matrices along this path sends `![x p, 1]`, for every special point `p` of
the target of `e'` other than the flag point of the reverse of `e'`, to a nonzero multiple of
`![y, 1]` with `y` in the closed disc of radius `‖t e.1‖ / r e.1` around the position of the flag
point of `e`. -/
theorem exists_transitionMatrix_mulVec_eq_smul_of_specialPoint (h : C.NeckDiscs x t r)
    {e e' : (serreGraph C.data).E}
    (he : (serreGraph C.data).Crosses ((serreGraph C.data).src e) ((serreGraph C.data).tgt e') e)
    (he' : (serreGraph C.data).Crosses ((serreGraph C.data).src e) ((serreGraph C.data).tgt e')
      e')
    {p : C.Flag × Bool ⊕ L} (hp : (C.marking.specialPoint p).1 = (serreGraph C.data).tgt e')
    (hpe : p ≠ .inl ((serreGraph C.data).rev e')) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ y : ℂ, C.transitionMatrix (C.plumbingMatrix x t)
        ((serreGraph C.data).src e) ((serreGraph C.data).tgt e') *ᵥ ![x p, 1] = c • ![y, 1] ∧
      ‖y - x (.inl e)‖ ≤ ‖t e.1‖ / r e.1 := by
  refine h.exists_transitionMatrix_mulVec_eq_smul he he' ?_
  have hq : (C.marking.specialPoint p).1 =
      (C.marking.specialPoint (.inl ((serreGraph C.data).rev e'))).1 := by
    rw [Marking.fst_specialPoint_inl, SerreGraph.src_rev, hp]
  have := h.lt_norm_sub hq hpe
  rw [serreGraph_rev_fst] at this
  exact this.le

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

end Class

/-! ### The separation of the special points of a class -/

namespace NeckDiscs

variable {C} {x : C.Flag × Bool ⊕ L → ℂ} {t : C.Flag → ℂ} {r : C.Flag → ℝ} {S : Set C.Flag}

open scoped Matrix in
/-- A special point `p` of `u` that is not a flag point of a node of `S`, carried to a component
`m` by the transition matrix, where the path from `m` to `u` crosses only nodes of `S`: either
`u = m` and the point stays at `x p`, or it lands in the closed disc of radius `‖t e.1‖ / r e.1`
around the flag point of the first branch `e` of the path. -/
theorem exists_transitionMatrix_mulVec_eq_smul_of_forall_crosses
    (h : C.NeckDiscs x t r) {m u : C.V}
    (hS : ∀ e, (serreGraph C.data).Crosses m u e → e.1 ∈ S) {p : C.Flag × Bool ⊕ L}
    (hp : (C.marking.specialPoint p).1 = u) (hpS : ∀ e, p = .inl e → e.1 ∉ S) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ y : ℂ, C.transitionMatrix (C.plumbingMatrix x t) m u *ᵥ ![x p, 1] =
      c • ![y, 1] ∧ (u = m ∧ y = x p ∨ ∃ e, (serreGraph C.data).src e = m ∧
        (serreGraph C.data).Crosses m u e ∧ ‖y - x (.inl e)‖ ≤ ‖t e.1‖ / r e.1) := by
  by_cases hum : u = m
  · subst hum
    exact ⟨1, one_ne_zero, x p, by simp, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨e, hs, he⟩ := exists_crosses_of_ne (Ne.symm hum)
  -- The reverse of the first branch `e'` of the path from `u` to `m` is its last branch.
  obtain ⟨e', he', hs'⟩ := SerreGraph.exists_crosses_of_isBetween
    (SerreGraph.isBetween_left (C.isTree.nonempty_path u m)) hum
  replace he' := SerreGraph.crosses_rev.2 he'
  have hpe : p ≠ .inl ((serreGraph C.data).rev ((serreGraph C.data).rev e')) := by
    rintro rfl
    refine hpS _ rfl ?_
    rw [serreGraph_rev_fst]
    exact hS _ he'
  have ht : (serreGraph C.data).tgt ((serreGraph C.data).rev e') = u := by
    rw [SerreGraph.tgt_rev, hs']
  subst hs ht
  obtain ⟨c, hc, y, hy, hyr⟩ :=
    h.exists_transitionMatrix_mulVec_eq_smul_of_specialPoint he he' hp hpe
  exact ⟨c, hc, y, hy, .inr ⟨e, rfl, he, hyr⟩⟩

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
    linarith [hout (hp.trans hum) hse₂ (hSw e₂ he₂) hpS, h.norm_div_lt e₂.1]
  · rintro rfl
    linarith [hout (hq.trans hwm) hse (hSu e he) hqS, h.norm_div_lt e.1]
  -- The first necks towards `u` and towards `w` lie over different nodes, since `m` lies between
  -- `u` and `w`; so their closed discs are disjoint.
  have hne : e.1 ≠ e₂.1 := by
    intro hf
    rcases serreGraph_eq_or_eq_rev_of_fst_eq hf with rfl | rfl
    · exact (hm.crosses_of_crosses_right he₂).not_crosses_rev
        (hm.crosses_of_crosses_left (SerreGraph.crosses_rev.2 he))
    · exact C.isTree.isAcyclic.src_ne_tgt e₂ (by rw [hse₂, ← hse, SerreGraph.src_rev])
  have hdisj := h.disjoint_closedBall e e₂ hne
    (by rw [Marking.fst_specialPoint_inl, Marking.fst_specialPoint_inl, hse, hse₂])
  intro hyz
  have hy' : y ∈ closedBall (x (.inl e)) (r e.1) := by
    rw [mem_closedBall, dist_eq_norm]
    exact hye.trans (h.norm_div_lt _).le
  have hz' : y ∈ closedBall (x (.inl e₂)) (r e₂.1) := by
    rw [mem_closedBall, dist_eq_norm, hyz]
    exact hze.trans (h.norm_div_lt _).le
  exact Set.disjoint_left.1 hdisj hy' hz'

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
  rw [FlagPairData.contractClass_eq_iff C.isTree] at hu hw
  have hvm : C.data.contractClass S v = C.data.contractClass S m :=
    (FlagPairData.contractClass_eq_iff C.isTree).2 fun e he ↦
      hu e (hvu.crosses_of_crosses_left he)
  intro heq
  have hdet := OnePoint.det_eq_zero_of_ofHomogeneous_eq heq
  rw [C.transitionMatrix_eq_mul_of_isBetween _ hvu, C.transitionMatrix_eq_mul_of_isBetween _ hvw,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.det_of_mulVec_mulVec] at hdet
  exact mul_ne_zero (det_transitionMatrix_plumbingMatrix_ne_zero_of_contractClass_eq ht hvm)
    (h.det_transitionMatrix_mulVec_ne_zero_of_isBetween hx hm
      (fun e he ↦ hu e (hvu.crosses_of_crosses_right he))
      (fun e he ↦ hw e (hvw.crosses_of_crosses_right he)) hp hq hpS hqS hpq) hdet

end NeckDiscs

end TreeCurve

end SymplecticGeometry.StableCurve

end
