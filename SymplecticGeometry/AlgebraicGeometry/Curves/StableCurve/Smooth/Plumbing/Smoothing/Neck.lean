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
import SymplecticGeometry.Analysis.Matrix.FinTwoDisc
import SymplecticGeometry.Analysis.Normed.Group.Pi
import SymplecticGeometry.LinearAlgebra.Matrix.Adjugate
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo

/-!
# The necks of a partly smoothed tree of spheres

The plumbing of a tree of spheres `C : TreeCurve L` at its nodes, in the coordinates of
`Smooth/Plumbing/Matrix.lean`, depends on matrices `Z e` of Möbius coordinates at the branches,
on homogeneous coordinates `y p` of the special points, each in the coordinate of its component,
and on one gluing parameter `τ f` for each node `f`; it is made of the branch matrices
`TreeCurve.branchMatrix C Z τ`. The nodes that it smooths are those with `τ f ≠ 0`. The flag
point of a branch `e` sits at `Z e • 0`, and the coordinate of a point `z` at `e` is
`u = (Z e)⁻¹ • z`. In homogeneous coordinates, a vector `v` has the coordinates
`adjugate (Z e) *ᵥ v = ![a, b]` at `e`, and `u = a / b`. Near a node `f` with branches `e` and
`e'`, the plumbing glues the annuli around the two flag points along `u * u' = τ f`, as in
McDuff–Salamon's Appendix D and Pardon's §C.1: in these coordinates the branch matrix of `e` is
`u' ↦ τ f / u'` (`TreeCurve.adjugate_mulVec_branchMatrix_mulVec` of `Smooth/Plumbing/Matrix.lean`).
The special points, and the discs around the flag points, may contain the point `∞` of their
component. This file states when these necks stay away from one another and from the other
special points, and what this gives before any analysis.

All the discs are written in homogeneous coordinates, so that no case distinction at `∞` is
needed: `![a, b]` lies in the closed disc of radius `ρ` when `‖a‖ ≤ ρ * ‖b‖`, and in the open
one when `‖a‖ < ρ * ‖b‖`, which forces `b ≠ 0`.

`TreeCurve.NeckDiscs C Z y τ r` says that radii `r f`, one for each node, fit the coordinates and
the gluing parameters: each `Z e` is invertible; `0 < r f` and `‖τ f‖ < r f ^ 2`; the closed disc
of radius `r f` at each branch `e` over `f` misses every other special point of the component of
its source; and on one component the closed discs of two different nodes are disjoint. The
condition `‖τ f‖ < r f ^ 2` makes the branch matrix of `e` send the vectors outside the core at the
reverse of `e`, the closed disc of radius `‖τ f‖ / r f`, into the open disc of radius `r f` at
`e`, and those outside that open disc into the core at `e`
(`TreeCurve.NeckDiscs.norm_lt_branchMatrix_mulVec`). Conversely, for `τ f ≠ 0`, a vector
whose image lies in the core at `e` lies outside the open disc at the reverse of `e`
(`TreeCurve.NeckDiscs.le_norm_of_branchMatrix_mulVec`), and a vector outside the open disc whose
first coordinate is nonzero lies outside the core (`TreeCurve.NeckDiscs.norm_mul_lt_of_le`).

Along the path in the tree from the source of a branch `e` to a component `u`, with `e` its first
branch, the transition matrix of the branch matrices then sends each vector of `u` outside the core
at the last neck of the path into the open disc at `e`, and into the core there if the path has
more than one branch (`TreeCurve.NeckDiscs.norm_lt_transitionMatrix_mulVec_of_crosses`). The
proof goes by induction along the path, splitting off its first branch
(`TreeCurve.transitionMatrix_eq_mul_of_crosses`): on each intermediate component the open disc at
the node by which the path arrives misses the closed disc at the node by which it leaves, since
the first branches of the paths from one component towards two sides lie over different nodes
(`TauCeti.NodalGluing.fst_ne_fst_of_isBetween`). This needs no gluing parameter to be nonzero.
Seen from any component `m`, a vector of `u` either stays on `m`, when `u = m`, or lands in the
disc at the first neck from `m` towards `u`
(`TreeCurve.NeckDiscs.eq_or_norm_lt_transitionMatrix_mulVec`). The special points of `u` other
than the flag point at the last neck lie outside the closed disc there, so they land in the core
of the first neck (`TreeCurve.NeckDiscs.eq_or_norm_le_transitionMatrix_mulVec_of_forall_crosses`).

The conditions read the positions of the special points only through `Z` and `y`, so moving
the special points by `TreeCurve.moveSpecialPoints` changes nothing
(`TreeCurve.neckDiscs_moveSpecialPoints_iff`).

For invertible coordinate matrices and vectors of the special points such that two special points
of one component with dependent vectors are equal, and such that the flag point of each branch `e`
has the vector `Z e *ᵥ ![0, 1]`, one small radius fits all gluing parameters near `0`
(`TreeCurve.exists_eventually_neckDiscs`): for two branches over different nodes of one component,
the matrix that changes coordinates from one to the other has a large corner entry compared with
a small radius, so it moves the small disc at the first branch off the disc at the second
(`Matrix.lt_norm_mulVec_of_norm_le`).

Radii that fit some coordinates and special points still fit, once made smaller, all nearby
coordinates and special points, with any gluing parameters below the squares of the smaller radii
(`TreeCurve.NeckDiscs.eventually_neckDiscs_lt`, and
`TreeCurve.NeckDiscs.eventually_neckDiscs_half` for the halved radii). The determinants and the
conditions on the special points are open conditions, of which there are finitely many. For the
disjointness, a closed disc of radius `r' f < r f` in nearby coordinates lies in the open disc of
radius `r f` in the old ones (`Matrix.eventually_norm_mulVec_lt_of_norm_le`); so the
disjointness in the old coordinates carries over.

Two components in one class of the curve smoothed at the nodes where `τ f ≠ 0` are joined by a
path in the tree that crosses only such nodes (`FlagPairData.contractClass_eq_iff`), whose branch
matrices have determinant `-τ f * (det (Z e) * det (Z e')) ≠ 0` (`TreeCurve.det_branchMatrix`,
`TreeCurve.det_branchMatrix_ne_zero`).
So the transition matrix between them is invertible
(`TreeCurve.det_transitionMatrix_branchMatrix_ne_zero_of_contractClass_eq`), even where other
gluing parameters vanish: this is the general step
`TreeCurve.det_transitionMatrix_ne_zero_of_crosses` of `Smooth/Plumbing/Matrix.lean`.

Together these keep the special points of one class apart. Let `v`, `u` and `w` lie in one class,
and let `p` on `u` and `q` on `w` be different special points, marks or flag points of nodes that
are not smoothed. Then the transition matrices carry them to different points of the projective
line of `v` (`TreeCurve.NeckDiscs.ofHomogeneous_transitionMatrix_mulVec_ne`). Both matrices split
at the median `m` of `v`, `u` and `w` in the tree
(`TauCeti.SerreGraph.IsTree.existsUnique_isBetween`), and the common factor from `v` to `m` is
invertible (`TreeCurve.det_transitionMatrix_mulVec_eq_zero_of_isBetween`). Seen from `m`, each
point either stays where it is, when it lies on `m`, or lands in the open disc at the first neck
towards its component. Since `m` lies between `u` and `w`, these first necks lie over different
nodes. In each case one of the two points lies in an open disc and the other outside the closed
disc of the same radius, so they differ (`Matrix.det_ne_zero_of_norm_mulVec_lt`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.NeckDiscs`: radii that fit the coordinates and the
  gluing parameters.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.exists_eventually_neckDiscs`: for special points
  distinct on each component, some radii fit all gluing parameters near `0`.
* `TreeCurve.NeckDiscs.mul_dilation`, `TreeCurve.NeckDiscs.mul_dilation_inv_sq_smul`: in the
  coordinates `Z e * !![c, 0; 0, 1]`, the radii divided by `‖c‖` fit, for instance at the gluing
  parameters multiplied by `c⁻²`.
* `TreeCurve.NeckDiscs.eventually_neckDiscs_lt`, `TreeCurve.NeckDiscs.eventually_neckDiscs_half`:
  for coordinates and vectors of the special points near ones that radii `r` fit, any smaller
  radii, such as `r / 2`, fit all gluing parameters below their squares.
* `TreeCurve.NeckDiscs.norm_lt_transitionMatrix_mulVec_of_crosses`,
  `TreeCurve.NeckDiscs.eq_or_norm_lt_transitionMatrix_mulVec`: along a path in the tree, the
  transition matrix sends the points outside the core at the last neck into the disc at the first
  neck.
* `TreeCurve.det_transitionMatrix_branchMatrix_ne_zero_of_contractClass_eq`:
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

open Set Filter Topology TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} (C : TreeCurve L)

open scoped Matrix

/-! ### The discs around the nodes -/

/-- **Discs around the nodes that fit the necks.** For invertible matrices `Z e` of coordinates
at the branches, vectors `y p` of homogeneous coordinates of the special points, each in the
coordinate of its component, gluing parameters `τ f` and radii `r f`, one for each node; the disc
of radius `r f` at a branch `e` over `f` is the set of the points whose coordinate
`u = (Z e)⁻¹ • z` has `‖u‖ ≤ r f`, that is, of the vectors `v ≠ 0` with
`adjugate (Z e) *ᵥ v = ![a, b]` and `‖a‖ ≤ r f * ‖b‖`; it lies around the point `Z e • 0`, and
it may contain the point `∞` of its component:
* `0 < r f` and `‖τ f‖ < r f ^ 2` for every node `f`;
* the closed disc at a branch `e` misses the point of every special point of the component of the
  source of `e` other than the flag point of `e`;
* on one component, the closed discs at the branches over two different nodes are disjoint. -/
structure NeckDiscs (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ)
    (y : C.Flag × Bool ⊕ L → Fin 2 → ℂ) (τ : C.Flag → ℂ) (r : C.Flag → ℝ) : Prop where
  /-- The coordinate matrices are invertible. -/
  det_ne_zero : ∀ e, (Z e).det ≠ 0
  /-- The radii are positive. -/
  pos : ∀ f, 0 < r f
  /-- Each gluing parameter is smaller than the square of the radius of its node. -/
  norm_lt_sq : ∀ f, ‖τ f‖ < r f ^ 2
  /-- The closed disc at a branch misses the other special points of its component. -/
  lt_norm : ∀ (e : (serreGraph C.data).E) (q : C.Flag × Bool ⊕ L),
    (C.marking.specialPoint q).1 = (C.marking.specialPoint (.inl e)).1 → q ≠ .inl e →
      r e.1 * ‖((Z e).adjugate *ᵥ y q) 1‖ < ‖((Z e).adjugate *ᵥ y q) 0‖
  /-- On one component, the closed discs of two different nodes are disjoint. -/
  lt_norm_of_norm_le : ∀ e e' : (serreGraph C.data).E, e.1 ≠ e'.1 →
    (C.marking.specialPoint (.inl e)).1 = (C.marking.specialPoint (.inl e')).1 →
      ∀ v : Fin 2 → ℂ, v ≠ 0 → ‖((Z e).adjugate *ᵥ v) 0‖ ≤ r e.1 * ‖((Z e).adjugate *ᵥ v) 1‖ →
        r e'.1 * ‖((Z e').adjugate *ᵥ v) 1‖ < ‖((Z e').adjugate *ᵥ v) 0‖

variable {C} in
/-- **Neck discs do not see where the special points are.** Radii fit coordinates `Z`, vectors
`y` and gluing parameters `τ` for the tree with moved special points exactly when they fit them
for `C`: both trees have the same components, nodes and incidences, and the conditions read the
positions of the special points only through `Z` and `y`. -/
@[simp]
theorem neckDiscs_moveSpecialPoints_iff {x : C.Flag × Bool ⊕ L → OnePoint ℂ}
    (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      x p = x q → p = q)
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {y : C.Flag × Bool ⊕ L → Fin 2 → ℂ}
    {τ : C.Flag → ℂ} {r : C.Flag → ℝ} :
    (C.moveSpecialPoints x hx).NeckDiscs Z y τ r ↔ C.NeckDiscs Z y τ r := by
  have h₁ (p : C.Flag × Bool ⊕ L) : ((C.moveSpecialPoints x hx).marking.specialPoint p).1 =
      (C.marking.specialPoint p).1 := by
    rw [specialPoint_moveSpecialPoints]
  refine ⟨fun h ↦ ⟨h.det_ne_zero, h.pos, h.norm_lt_sq, fun e q hq ↦ ?_, fun e e' hf he ↦ ?_⟩,
    fun h ↦ ⟨h.det_ne_zero, h.pos, h.norm_lt_sq, fun e q hq ↦ ?_, fun e e' hf he ↦ ?_⟩⟩
  · exact h.lt_norm e q ((h₁ q).trans (hq.trans (h₁ (.inl e)).symm))
  · exact h.lt_norm_of_norm_le e e' hf ((h₁ (.inl e)).trans (he.trans (h₁ (.inl e')).symm))
  · exact h.lt_norm e q ((h₁ q).symm.trans (hq.trans (h₁ (.inl e))))
  · exact h.lt_norm_of_norm_le e e' hf ((h₁ (.inl e)).symm.trans (he.trans (h₁ (.inl e'))))

namespace NeckDiscs

variable {C} {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  {y : C.Flag × Bool ⊕ L → Fin 2 → ℂ} {τ : C.Flag → ℂ} {r : C.Flag → ℝ}

/-- The gluing parameter of a node divided by its radius, the radius of the core, is smaller
than the radius. -/
theorem norm_div_lt (h : C.NeckDiscs Z y τ r) (f : C.Flag) : ‖τ f‖ / r f < r f := by
  rw [div_lt_iff₀ (h.pos f), ← sq]
  exact h.norm_lt_sq f

/-- A point outside the closed disc of radius `r f` lies outside the core of radius `‖τ f‖ / r f`:
`r f * ‖b‖ < ‖a‖` gives `‖τ f‖ * ‖b‖ < r f * ‖a‖`. -/
theorem norm_mul_lt_of_lt (h : C.NeckDiscs Z y τ r) (f : C.Flag) {a b : ℂ}
    (hab : r f * ‖b‖ < ‖a‖) : ‖τ f‖ * ‖b‖ < r f * ‖a‖ := by
  have hr := h.pos f
  nlinarith [h.norm_lt_sq f, norm_nonneg b, mul_lt_mul_of_pos_left hab hr]

/-- A nonzero point outside the open disc of radius `r f` lies outside the core of radius
`‖τ f‖ / r f`: `r f * ‖b‖ ≤ ‖a‖` and `a ≠ 0` give `‖τ f‖ * ‖b‖ < r f * ‖a‖`. -/
theorem norm_mul_lt_of_le (h : C.NeckDiscs Z y τ r) (f : C.Flag) {a b : ℂ}
    (hab : r f * ‖b‖ ≤ ‖a‖) (ha : a ≠ 0) : ‖τ f‖ * ‖b‖ < r f * ‖a‖ := by
  have hr := h.pos f
  have ha' := norm_pos_iff.2 ha
  nlinarith [h.norm_lt_sq f, mul_le_mul_of_nonneg_left hab (norm_nonneg (τ f)), norm_nonneg b]

/-- **The neck of one node.** If the coordinates `![a', b']` at the reverse `e'` of a branch `e`
of a vector `v` lie outside the core, `‖τ f‖ * ‖b'‖ < r f * ‖a'‖`, then the coordinates
`![a, b]` at `e` of its image under the branch matrix lie in the open disc, `‖a‖ < r f * ‖b‖`.
If `![a', b']` lies outside the open disc, `r f * ‖b'‖ ≤ ‖a'‖`, then `![a, b]` lies in the core,
`r f * ‖a‖ ≤ ‖τ f‖ * ‖b‖`. -/
theorem norm_lt_branchMatrix_mulVec (h : C.NeckDiscs Z y τ r) (e : (serreGraph C.data).E)
    {v : Fin 2 → ℂ}
    (hv : ‖τ e.1‖ * ‖((Z ((serreGraph C.data).rev e)).adjugate *ᵥ v) 1‖ <
      r e.1 * ‖((Z ((serreGraph C.data).rev e)).adjugate *ᵥ v) 0‖) :
    ‖((Z e).adjugate *ᵥ (C.branchMatrix Z τ e *ᵥ v)) 0‖ <
        r e.1 * ‖((Z e).adjugate *ᵥ (C.branchMatrix Z τ e *ᵥ v)) 1‖ ∧
      (r e.1 * ‖((Z ((serreGraph C.data).rev e)).adjugate *ᵥ v) 1‖ ≤
          ‖((Z ((serreGraph C.data).rev e)).adjugate *ᵥ v) 0‖ →
        r e.1 * ‖((Z e).adjugate *ᵥ (C.branchMatrix Z τ e *ᵥ v)) 0‖ ≤
          ‖τ e.1‖ * ‖((Z e).adjugate *ᵥ (C.branchMatrix Z τ e *ᵥ v)) 1‖) := by
  have hd := norm_pos_iff.2 (h.det_ne_zero e)
  rw [C.adjugate_mulVec_branchMatrix_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul]
  refine ⟨by nlinarith [mul_lt_mul_of_pos_left hv hd], fun hab ↦ ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hab (mul_nonneg hd.le (norm_nonneg (τ e.1)))]

/-- **The neck of one node, backwards.** For `τ e.1 ≠ 0`, if the coordinates `![a, b]` at `e`
of the image of a vector `v` under the branch matrix lie in the core,
`r e.1 * ‖a‖ ≤ ‖τ e.1‖ * ‖b‖`, then the coordinates `![a', b']` of `v` at the reverse of `e` lie
outside the open disc, `r e.1 * ‖b'‖ ≤ ‖a'‖`. -/
theorem le_norm_of_branchMatrix_mulVec (h : C.NeckDiscs Z y τ r) {e : (serreGraph C.data).E}
    (he : τ e.1 ≠ 0) {v : Fin 2 → ℂ}
    (hv : r e.1 * ‖((Z e).adjugate *ᵥ (C.branchMatrix Z τ e *ᵥ v)) 0‖ ≤
      ‖τ e.1‖ * ‖((Z e).adjugate *ᵥ (C.branchMatrix Z τ e *ᵥ v)) 1‖) :
    r e.1 * ‖((Z ((serreGraph C.data).rev e)).adjugate *ᵥ v) 1‖ ≤
      ‖((Z ((serreGraph C.data).rev e)).adjugate *ᵥ v) 0‖ := by
  have hk := mul_pos (norm_pos_iff.2 (h.det_ne_zero e)) (norm_pos_iff.2 he)
  rw [C.adjugate_mulVec_branchMatrix_mulVec] at hv
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_mul] at hv
  exact le_of_mul_le_mul_left (by linarith [hv]) hk

/-- **The necks along a path.** Let `e` be the first branch of the path in the tree from the
source of `e` to `u`, and let `P` be a vector on `u` whose coordinates at the reverse of the last
branch `e'` of the path lie outside the core there. Then the coordinates at `e` of the image of
`P` under the transition matrix of the branch matrices along the path lie in the open disc at
`e`, and in the core there if `u` is not the target of `e`. -/
theorem norm_lt_transitionMatrix_mulVec_of_crosses (h : C.NeckDiscs Z y τ r)
    {e : (serreGraph C.data).E} {u : C.V}
    (he : (serreGraph C.data).Crosses ((serreGraph C.data).src e) u e) {P : Fin 2 → ℂ}
    (hP : ∀ e', (serreGraph C.data).Crosses ((serreGraph C.data).src e) u e' →
      (serreGraph C.data).tgt e' = u →
        ‖τ e'.1‖ * ‖((Z ((serreGraph C.data).rev e')).adjugate *ᵥ P) 1‖ <
          r e'.1 * ‖((Z ((serreGraph C.data).rev e')).adjugate *ᵥ P) 0‖) :
    ‖((Z e).adjugate *ᵥ (C.transitionMatrix (C.branchMatrix Z τ)
        ((serreGraph C.data).src e) u *ᵥ P)) 0‖ <
        r e.1 * ‖((Z e).adjugate *ᵥ (C.transitionMatrix (C.branchMatrix Z τ)
          ((serreGraph C.data).src e) u *ᵥ P)) 1‖ ∧
      (u ≠ (serreGraph C.data).tgt e →
        r e.1 * ‖((Z e).adjugate *ᵥ (C.transitionMatrix (C.branchMatrix Z τ)
          ((serreGraph C.data).src e) u *ᵥ P)) 0‖ ≤
          ‖τ e.1‖ * ‖((Z e).adjugate *ᵥ (C.transitionMatrix (C.branchMatrix Z τ)
            ((serreGraph C.data).src e) u *ᵥ P)) 1‖) := by
  induction hn : (serreGraph C.data).dist ((serreGraph C.data).src e) u
    using Nat.strong_induction_on generalizing e with
  | _ n ih =>
  rw [C.transitionMatrix_eq_mul_of_crosses _ he, ← Matrix.mulVec_mulVec]
  by_cases hw : (serreGraph C.data).tgt e = u
  · -- The path is the branch `e` alone.
    subst hw
    rw [C.transitionMatrix_self _ ((serreGraph C.data).tgt e), Matrix.one_mulVec]
    exact ⟨(h.norm_lt_branchMatrix_mulVec e (hP e he rfl)).1, fun h' ↦ absurd rfl h'⟩
  obtain ⟨e₁, hs₁, he₁⟩ := exists_crosses_of_ne hw
  have hdist : (serreGraph C.data).dist ((serreGraph C.data).src e₁) u < n := by
    rw [hs₁, ← hn, he.dist_src_eq]
    lia
  have hlt := (ih _ hdist (e := e₁) (by rwa [hs₁])
    (fun e' he' ↦ hP e' (he.isBetween_tgt.crosses_of_crosses_right (by rwa [hs₁] at he'))) rfl).1
  rw [hs₁] at hlt
  -- The branch `e₁` that follows `e` lies over another node, so its open disc misses the closed
  -- disc at the reverse of `e`, on the same component.
  have hne : ((serreGraph C.data).rev e).1 ≠ e₁.1 :=
    fst_ne_fst_of_isBetween C.isTree.isAcyclic he.isBetween_tgt (SerreGraph.src_rev _ e)
      (SerreGraph.crosses_rev.2 ((C.isTree.isAcyclic.crosses_src_tgt_iff e).2 rfl)) hs₁ he₁
  have hout := h.lt_norm_of_norm_le e₁ ((serreGraph C.data).rev e) hne.symm
    (by rw [Marking.fst_specialPoint_inl, Marking.fst_specialPoint_inl, SerreGraph.src_rev, hs₁])
    _ (Matrix.ne_zero_of_norm_mulVec_lt hlt) hlt.le
  rw [serreGraph_rev_fst] at hout
  exact ⟨(h.norm_lt_branchMatrix_mulVec e (h.norm_mul_lt_of_lt e.1 hout)).1,
    fun _ ↦ (h.norm_lt_branchMatrix_mulVec e (h.norm_mul_lt_of_lt e.1 hout)).2 hout.le⟩

/-- **A vector seen from another component.** Let `P` be a vector on `u` whose coordinates at the
reverse of the last branch `e'` of the path in the tree from `m` to `u` lie outside the core
there. Then either `u = m`, or the coordinates of the image of `P` under the transition matrix of
the branch matrices from `m` to `u` at the first branch `e` of the path lie in the open disc at
`e`, and in the core there if `u` is not the target of `e`. -/
theorem eq_or_norm_lt_transitionMatrix_mulVec (h : C.NeckDiscs Z y τ r) {m u : C.V}
    {P : Fin 2 → ℂ}
    (hP : ∀ e', (serreGraph C.data).Crosses m u e' → (serreGraph C.data).tgt e' = u →
      ‖τ e'.1‖ * ‖((Z ((serreGraph C.data).rev e')).adjugate *ᵥ P) 1‖ <
        r e'.1 * ‖((Z ((serreGraph C.data).rev e')).adjugate *ᵥ P) 0‖) :
    u = m ∨ ∃ e, (serreGraph C.data).src e = m ∧ (serreGraph C.data).Crosses m u e ∧
      ‖((Z e).adjugate *ᵥ (C.transitionMatrix (C.branchMatrix Z τ) m u *ᵥ P)) 0‖ <
        r e.1 * ‖((Z e).adjugate *ᵥ (C.transitionMatrix (C.branchMatrix Z τ) m u *ᵥ P)) 1‖ ∧
      (u ≠ (serreGraph C.data).tgt e →
        r e.1 * ‖((Z e).adjugate *ᵥ (C.transitionMatrix (C.branchMatrix Z τ) m u *ᵥ P)) 0‖ ≤
          ‖τ e.1‖ *
            ‖((Z e).adjugate *ᵥ (C.transitionMatrix (C.branchMatrix Z τ) m u *ᵥ P)) 1‖) := by
  by_cases hum : u = m
  · exact .inl hum
  obtain ⟨e, hs, he⟩ := exists_crosses_of_ne (Ne.symm hum)
  subst hs
  exact .inr ⟨e, rfl, he, h.norm_lt_transitionMatrix_mulVec_of_crosses he hP⟩

/-- A special point `p` of `u` that is not a flag point of a node of `S`, carried to a component
`m` by the transition matrix of the branch matrices, where the path from `m` to `u` crosses only
nodes of `S`: either `u = m`, or its coordinates at the first branch `e` of the path lie in the
core there. -/
theorem eq_or_norm_le_transitionMatrix_mulVec_of_forall_crosses (h : C.NeckDiscs Z y τ r)
    {S : Set C.Flag} {m u : C.V} (hS : ∀ e, (serreGraph C.data).Crosses m u e → e.1 ∈ S)
    {p : C.Flag × Bool ⊕ L} (hp : (C.marking.specialPoint p).1 = u)
    (hpS : ∀ e, p = .inl e → e.1 ∉ S) :
    u = m ∨ ∃ e, (serreGraph C.data).src e = m ∧ (serreGraph C.data).Crosses m u e ∧
      ‖((Z e).adjugate *ᵥ (C.transitionMatrix (C.branchMatrix Z τ) m u *ᵥ y p)) 0‖ <
        r e.1 * ‖((Z e).adjugate *ᵥ (C.transitionMatrix (C.branchMatrix Z τ) m u *ᵥ y p)) 1‖ ∧
      r e.1 * ‖((Z e).adjugate *ᵥ (C.transitionMatrix (C.branchMatrix Z τ) m u *ᵥ y p)) 0‖ ≤
        ‖τ e.1‖ * ‖((Z e).adjugate *ᵥ (C.transitionMatrix (C.branchMatrix Z τ) m u *ᵥ y p)) 1‖ := by
  -- The point `p` lies outside the closed disc at the reverse of the last branch `e` of the path.
  have hz : ∀ e, (serreGraph C.data).Crosses m u e → (serreGraph C.data).tgt e = u →
      r e.1 * ‖((Z ((serreGraph C.data).rev e)).adjugate *ᵥ y p) 1‖ <
        ‖((Z ((serreGraph C.data).rev e)).adjugate *ᵥ y p) 0‖ := by
    intro e he heu
    have := h.lt_norm ((serreGraph C.data).rev e) p
      (by rw [hp, Marking.fst_specialPoint_inl, SerreGraph.src_rev, heu])
      fun hpe ↦ hpS _ hpe (by rw [serreGraph_rev_fst]; exact hS e he)
    rwa [serreGraph_rev_fst] at this
  rcases h.eq_or_norm_lt_transitionMatrix_mulVec (τ := τ) (P := y p)
    (fun e he heu ↦ h.norm_mul_lt_of_lt e.1 (hz e he heu)) with hum | ⟨e, hse, he, hlt, hle⟩
  · exact .inl hum
  by_cases heu : u = (serreGraph C.data).tgt e
  · -- The path is the branch `e` alone, and `p` lies outside the open disc at its far end.
    subst hse heu
    have hpe := hz e he rfl
    rw [C.transitionMatrix_src_tgt]
    exact .inr ⟨e, rfl, he, (h.norm_lt_branchMatrix_mulVec e (h.norm_mul_lt_of_lt e.1 hpe)).1,
      (h.norm_lt_branchMatrix_mulVec e (h.norm_mul_lt_of_lt e.1 hpe)).2 hpe.le⟩
  · exact .inr ⟨e, hse, he, hlt, hle heu⟩

/-- **Rescaled coordinates.** If radii `r` fit the coordinates `Z e`, then in the coordinates
`Z e * !![c, 0; 0, 1]`, which give the point of coordinate `c * u` in `Z e` the coordinate `u`,
radii `r'` with `r' f * ‖c‖ ≤ r f` fit any gluing parameters `τ'` with `‖τ' f‖ < r' f ^ 2`. -/
theorem mul_dilation (h : C.NeckDiscs Z y τ r) {c : ℂ} (hc : c ≠ 0) {τ' : C.Flag → ℂ}
    {r' : C.Flag → ℝ} (hr' : ∀ f, 0 < r' f) (hle : ∀ f, r' f * ‖c‖ ≤ r f)
    (hτ' : ∀ f, ‖τ' f‖ < r' f ^ 2) :
    C.NeckDiscs (fun e ↦ Z e * !![c, 0; 0, 1]) y τ' r' := by
  have hmul : ∀ (f : C.Flag) (b : ℂ), r' f * ‖c * b‖ ≤ r f * ‖b‖ := fun f b ↦ by
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hle f) (norm_nonneg b)
  refine ⟨fun e ↦ ?_, hr', hτ', fun e q hq hne ↦ ?_, fun e e' hf he v hv hv' ↦ ?_⟩
  · rw [Matrix.det_mul_fin_two_of_zero_zero_one]
    exact mul_ne_zero hc (h.det_ne_zero e)
  · simp only [Matrix.adjugate_mul_dilation_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (hmul _ _).trans_lt (h.lt_norm e q hq hne)
  · simp only [Matrix.adjugate_mul_dilation_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one]
      at hv' ⊢
    exact (hmul _ _).trans_lt (h.lt_norm_of_norm_le e e' hf he v hv (hv'.trans (hmul _ _)))

/-- **Rescaled coordinates and gluing parameters.** If radii `r` fit the coordinates `Z e`, the
vectors `y` and the gluing parameters `τ`, then the radii `r / ‖c‖` fit the coordinates
`Z e * !![c, 0; 0, 1]`, the same vectors and the gluing parameters `c⁻² • τ`
(`mul_dilation`). -/
theorem mul_dilation_inv_sq_smul (h : C.NeckDiscs Z y τ r) {c : ℂ} (hc : c ≠ 0) :
    C.NeckDiscs (fun e ↦ Z e * !![c, 0; 0, 1]) y ((c ^ 2)⁻¹ • τ) fun f ↦ r f / ‖c‖ := by
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  refine h.mul_dilation hc (fun f ↦ div_pos (h.pos f) hc') (fun f ↦ (div_mul_cancel₀ _ hc'.ne').le)
    fun f ↦ ?_
  rw [Pi.smul_apply, norm_smul, norm_inv, norm_pow, div_pow, inv_mul_eq_div]
  exact div_lt_div_of_pos_right (h.norm_lt_sq f) (pow_pos hc' 2)

/-- **Small moves at smaller radii.** If radii `r` fit the coordinates `Z` and the vectors `y`
of the special points, and `0 < r' f < r f` for each `f`, then for all coordinates `Z'` near
`Z` and vectors `y'` near `y`, the radii `r'` fit `Z'`, `y'` and all gluing parameters `τ'`
with `‖τ' f‖ < r' f ^ 2`. In the coordinates `Z' e` near `Z e`, the closed disc of radius
`r' f` lies in the open disc of radius `r f` in the coordinates `Z e`
(`Matrix.eventually_norm_mulVec_lt_of_norm_le`). -/
theorem eventually_neckDiscs_lt [Finite L] (h : C.NeckDiscs Z y τ r) {r' : C.Flag → ℝ}
    (hr' : ∀ f, 0 < r' f) (hrr' : ∀ f, r' f < r f) :
    ∀ᶠ p in 𝓝 (Z, y), ∀ τ' : C.Flag → ℂ, (∀ f, ‖τ' f‖ < r' f ^ 2) →
      C.NeckDiscs p.1 p.2 τ' r' := by
  have hZ : ∀ e, Continuous fun p : ((serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) ×
      (C.Flag × Bool ⊕ L → Fin 2 → ℂ) ↦ p.1 e := fun e ↦ (continuous_apply e).comp continuous_fst
  have hdet : ∀ᶠ p in 𝓝 (Z, y), ∀ e, (p.1 e).det ≠ 0 :=
    eventually_all.2 fun e ↦ ((hZ e).matrix_det.tendsto (Z, y)).eventually_ne (h.det_ne_zero e)
  -- A closed disc of radius `r' f` in the new coordinates lies in the open disc of radius `r f`
  -- in the old ones.
  have hdisc : ∀ᶠ p in 𝓝 (Z, y), ∀ e (v : Fin 2 → ℂ), v ≠ 0 →
      ‖((p.1 e).adjugate *ᵥ v) 0‖ ≤ r' e.1 * ‖((p.1 e).adjugate *ᵥ v) 1‖ →
        ‖((Z e).adjugate *ᵥ v) 0‖ < r e.1 * ‖((Z e).adjugate *ᵥ v) 1‖ := by
    refine eventually_all.2 fun e ↦ ((hZ e).matrix_adjugate.tendsto (Z, y)).eventually
      (p := fun A ↦ ∀ v : Fin 2 → ℂ, v ≠ 0 → ‖(A *ᵥ v) 0‖ ≤ r' e.1 * ‖(A *ᵥ v) 1‖ →
        ‖((Z e).adjugate *ᵥ v) 0‖ < r e.1 * ‖((Z e).adjugate *ᵥ v) 1‖) ?_
    refine Matrix.eventually_norm_mulVec_lt_of_norm_le ?_ (hr' e.1).le (hrr' e.1)
    rw [Matrix.det_adjugate, Fintype.card_fin, pow_one]
    exact h.det_ne_zero e
  -- The other special points stay outside the closed discs of radius `r' f`.
  have hlt : ∀ᶠ p in 𝓝 (Z, y), ∀ (e : (serreGraph C.data).E) (q : C.Flag × Bool ⊕ L),
      (C.marking.specialPoint q).1 = (C.marking.specialPoint (.inl e)).1 → q ≠ .inl e →
        r' e.1 * ‖((p.1 e).adjugate *ᵥ p.2 q) 1‖ < ‖((p.1 e).adjugate *ᵥ p.2 q) 0‖ := by
    refine eventually_all.2 fun e ↦ eventually_all.2 fun q ↦ ?_
    by_cases hq : (C.marking.specialPoint q).1 = (C.marking.specialPoint (.inl e)).1 ∧
        q ≠ .inl e
    · have hc := (hZ e).matrix_adjugate.matrix_mulVec ((continuous_apply q).comp continuous_snd)
      have h₀ : r' e.1 * ‖((Z e).adjugate *ᵥ y q) 1‖ < ‖((Z e).adjugate *ᵥ y q) 0‖ :=
        (mul_le_mul_of_nonneg_right (hrr' e.1).le (norm_nonneg _)).trans_lt
          (h.lt_norm e q hq.1 hq.2)
      filter_upwards [(isOpen_lt (continuous_const.mul ((continuous_apply 1).comp hc).norm)
        ((continuous_apply 0).comp hc).norm).mem_nhds h₀] with p hp _ _ using hp
    · exact Eventually.of_forall fun _ h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hq
  filter_upwards [hdet, hdisc, hlt] with p hdet hdisc hlt τ' hτ'
  refine ⟨hdet, hr', hτ', hlt, fun e e' hf he v hv hle ↦ ?_⟩
  -- Pass to the open disc of radius `r` at `e` in the old coordinates, use the disjointness
  -- there, and come back at `e'` the same way.
  refine not_le.1 fun hle' ↦ lt_asymm (hdisc e' v hv hle') ?_
  exact h.lt_norm_of_norm_le e e' hf he v hv (hdisc e v hv hle).le

/-- **Small moves at half the radii.** If radii `r` fit the coordinates `Z` and the vectors `y`
of the special points, then for all coordinates `Z'` near `Z` and vectors `y'` near `y`, the
radii `r f / 2` fit `Z'`, `y'` and all gluing parameters `τ'` with `‖τ' f‖ < (r f / 2) ^ 2`.
This is `TreeCurve.NeckDiscs.eventually_neckDiscs_lt` for `r' = r / 2`. -/
theorem eventually_neckDiscs_half [Finite L] (h : C.NeckDiscs Z y τ r) :
    ∀ᶠ p in 𝓝 (Z, y), ∀ τ' : C.Flag → ℂ, (∀ f, ‖τ' f‖ < (r f / 2) ^ 2) →
      C.NeckDiscs p.1 p.2 τ' fun f ↦ r f / 2 :=
  h.eventually_neckDiscs_lt (fun f ↦ half_pos (h.pos f)) fun f ↦ half_lt_self (h.pos f)

end NeckDiscs

/-- **Discs for small gluing parameters.** For invertible coordinate matrices `Z e` and vectors
`y p` of the special points such that two special points of one component with dependent vectors
are equal, and such that the vector of each flag point `e` is `Z e *ᵥ ![0, 1]`, there are radii
that fit all gluing parameters near `0`. -/
theorem exists_eventually_neckDiscs [Finite L]
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
    (hZ : ∀ e, (Z e).det ≠ 0) (y : C.Flag × Bool ⊕ L → Fin 2 → ℂ)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hyZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1]) :
    ∃ r : C.Flag → ℝ, ∀ᶠ τ in 𝓝 (0 : C.Flag → ℂ), C.NeckDiscs Z y τ r := by
  -- The first coordinate at `e` of another special point of its component does not vanish.
  have hne0 : ∀ (e : (serreGraph C.data).E) q,
      (C.marking.specialPoint q).1 = (C.marking.specialPoint (.inl e)).1 → q ≠ .inl e →
        ((Z e).adjugate *ᵥ y q) 0 ≠ 0 := by
    intro e q hq hne h0
    refine hne (hy q (.inl e) hq ?_)
    have h1 : (Matrix.of ![(Z e).adjugate *ᵥ y q, (Z e).adjugate *ᵥ y (.inl e)]).det = 0 := by
      rw [hyZ, Matrix.adjugate_mulVec_mulVec]
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        h0]
      simp
    rw [Matrix.det_of_mulVec_mulVec, Matrix.det_adjugate, Fintype.card_fin, pow_one] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hZ e)
  -- The conditions on one radius `ρ`, each of which holds for all small `ρ`.
  have hlim : ∀ {a b c : ℝ}, 0 < c → ∀ᶠ ρ in 𝓝 (0 : ℝ), ρ * (a * ρ + b) < c := by
    intro a b c hc
    refine Tendsto.eventually_lt_const hc ?_
    have : Continuous fun ρ : ℝ ↦ ρ * (a * ρ + b) := by fun_prop
    simpa using this.tendsto 0
  have hρ₁ : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ (e : (serreGraph C.data).E) q,
      (C.marking.specialPoint q).1 = (C.marking.specialPoint (.inl e)).1 → q ≠ .inl e →
        ρ * ‖((Z e).adjugate *ᵥ y q) 1‖ < ‖((Z e).adjugate *ᵥ y q) 0‖ := by
    refine eventually_all.2 fun e ↦ eventually_all.2 fun q ↦ ?_
    by_cases hq : (C.marking.specialPoint q).1 = (C.marking.specialPoint (.inl e)).1 ∧ q ≠ .inl e
    · filter_upwards [hlim (a := 0) (b := ‖((Z e).adjugate *ᵥ y q) 1‖)
        (norm_pos_iff.2 (hne0 e q hq.1 hq.2))] with ρ hρ _ _
      simpa using hρ
    · exact Eventually.of_forall fun ρ h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hq
  -- For two branches `e` and `e'` over different nodes of one component, the matrix
  -- `N = adjugate (Z e') * Z e` carries the coordinates at `e` to those at `e'`, up to `det (Z e)`.
  have hρ₂ : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ e e' : (serreGraph C.data).E, e.1 ≠ e'.1 →
      (C.marking.specialPoint (.inl e)).1 = (C.marking.specialPoint (.inl e')).1 →
        ρ * (‖((Z e').adjugate * Z e) 1 0‖ * ρ + (‖((Z e').adjugate * Z e) 1 1‖ +
          ‖((Z e').adjugate * Z e) 0 0‖)) < ‖((Z e').adjugate * Z e) 0 1‖ := by
    refine eventually_all.2 fun e ↦ eventually_all.2 fun e' ↦ ?_
    by_cases hee : e.1 ≠ e'.1 ∧
        (C.marking.specialPoint (.inl e)).1 = (C.marking.specialPoint (.inl e')).1
    · have h01 : ((Z e').adjugate * Z e) 0 1 ≠ 0 := by
        have := hne0 e' (.inl e) hee.2 fun h ↦ hee.1 (by rw [Sum.inl_injective h])
        rw [hyZ, Matrix.mulVec_mulVec] at this
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
      filter_upwards [hlim (norm_pos_iff.2 h01)] with ρ hρ _ _ using hρ
    · exact Eventually.of_forall fun ρ h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hee
  obtain ⟨ρ, ⟨hρ₁, hρ₂⟩, hρ0⟩ :=
    (((hρ₁.and hρ₂).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  refine ⟨fun _ ↦ ρ, ?_⟩
  have ht : ∀ᶠ τ in 𝓝 (0 : C.Flag → ℂ), ∀ f, ‖τ f‖ < ρ ^ 2 :=
    Pi.eventually_forall_norm_lt (pow_pos hρ0 2)
  filter_upwards [ht] with τ ht
  refine ⟨hZ, fun _ ↦ hρ0, ht, hρ₁, fun e e' hee he v hv hle ↦ ?_⟩
  -- Write `X = adjugate (Z e) *ᵥ v`, so that `det (Z e) • adjugate (Z e') *ᵥ v = N *ᵥ X`.
  set N := (Z e').adjugate * Z e
  set X := (Z e).adjugate *ᵥ v
  have hX : X ≠ 0 := Matrix.adjugate_mulVec_ne_zero (hZ e) hv
  have hX1 : X 1 ≠ 0 := fun h1 ↦ hX <| by
    have h0 : X 0 = 0 := by
      rw [h1, norm_zero, mul_zero] at hle
      exact norm_le_zero_iff.1 hle
    ext k
    fin_cases k <;> simp [h0, h1]
  have hNX : (Z e).det • ((Z e').adjugate *ᵥ v) = N *ᵥ X :=
    Matrix.det_smul_adjugate_mulVec (Z e) (Z e') v
  have hd := norm_pos_iff.2 (hZ e)
  have := Matrix.lt_norm_mulVec_of_norm_le (hρ₂ e e' hee he) hle hX1
  rw [← hNX, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul] at this
  nlinarith

/-! ### The transition matrices within a class -/

section Class

variable {C} {K : Type*} [Field K] {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K}
  {τ : C.Flag → K} {S : Set C.Flag}

/-- **The transition matrices within a class are invertible.** If the coordinate matrices are
invertible and the gluing parameters of the nodes of `S` do not vanish, the transition matrix of
the branch matrices between two components in one class of the curve smoothed at `S` has nonzero
determinant. -/
theorem det_transitionMatrix_branchMatrix_ne_zero_of_contractClass_eq
    (hZ : ∀ e, (Z e).det ≠ 0) (hτ : ∀ f ∈ S, τ f ≠ 0) {u w : C.V}
    (h : C.data.contractClass S u = C.data.contractClass S w) :
    (C.transitionMatrix (C.branchMatrix Z τ) u w).det ≠ 0 :=
  C.det_transitionMatrix_ne_zero_of_crosses fun e he ↦ C.det_branchMatrix_ne_zero
    (hτ _ ((FlagPairData.contractClass_eq_iff C.isTree).1 h e he)) (hZ _) (hZ _)

/-- **Splitting at a component of the class.** Let the coordinate matrices be invertible and the
gluing parameters of the nodes of `S` not vanish, let `v` and `u` lie in one class of the curve
smoothed at `S`, and let `m` lie between `v` and both `u` and `w` in the tree. If the transition
matrices of the branch matrices from `v` carry vectors `P` on `u` and `Q` on `w` to dependent
vectors, then so do those from `m`: both transition matrices from `v` begin with the invertible
one from `v` to `m`. -/
theorem det_transitionMatrix_mulVec_eq_zero_of_isBetween (hZ : ∀ e, (Z e).det ≠ 0)
    (hτ : ∀ f ∈ S, τ f ≠ 0) {v m u w : C.V}
    (hu : C.data.contractClass S v = C.data.contractClass S u)
    (hvu : (serreGraph C.data).IsBetween v m u) (hvw : (serreGraph C.data).IsBetween v m w)
    {P Q : Fin 2 → K}
    (h : (Matrix.of ![C.transitionMatrix (C.branchMatrix Z τ) v u *ᵥ P,
      C.transitionMatrix (C.branchMatrix Z τ) v w *ᵥ Q]).det = 0) :
    (Matrix.of ![C.transitionMatrix (C.branchMatrix Z τ) m u *ᵥ P,
      C.transitionMatrix (C.branchMatrix Z τ) m w *ᵥ Q]).det = 0 := by
  have hvm : C.data.contractClass S v = C.data.contractClass S m :=
    (FlagPairData.contractClass_eq_iff C.isTree).2 fun e he ↦
      (FlagPairData.contractClass_eq_iff C.isTree).1 hu e (hvu.crosses_of_crosses_left he)
  rw [C.transitionMatrix_eq_mul_of_isBetween _ hvu, C.transitionMatrix_eq_mul_of_isBetween _ hvw,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.det_of_mulVec_mulVec] at h
  exact (mul_eq_zero.1 h).resolve_left
    (det_transitionMatrix_branchMatrix_ne_zero_of_contractClass_eq hZ hτ hvm)

end Class

/-! ### The separation of the special points of a class -/

namespace NeckDiscs

variable {C} {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  {y : C.Flag × Bool ⊕ L → Fin 2 → ℂ} {τ : C.Flag → ℂ} {r : C.Flag → ℝ} {S : Set C.Flag}

/-- The separation seen from a component `m` between `u` and `w`: the special points `p` of `u`
and `q` of `w`, carried to `m`, have independent vectors. -/
private theorem det_transitionMatrix_mulVec_ne_zero_of_isBetween (h : C.NeckDiscs Z y τ r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    {m u w : C.V} (hm : (serreGraph C.data).IsBetween u m w)
    (hSu : ∀ e, (serreGraph C.data).Crosses m u e → e.1 ∈ S)
    (hSw : ∀ e, (serreGraph C.data).Crosses m w e → e.1 ∈ S) {p q : C.Flag × Bool ⊕ L}
    (hp : (C.marking.specialPoint p).1 = u) (hq : (C.marking.specialPoint q).1 = w)
    (hpS : ∀ e, p = .inl e → e.1 ∉ S) (hqS : ∀ e, q = .inl e → e.1 ∉ S) (hpq : p ≠ q) :
    (Matrix.of ![C.transitionMatrix (C.branchMatrix Z τ) m u *ᵥ y p,
      C.transitionMatrix (C.branchMatrix Z τ) m w *ᵥ y q]).det ≠ 0 := by
  -- A special point `s` of `m` that is not a flag point of a node of `S` lies outside the closed
  -- disc at a branch `e` from `m` over a node of `S`.
  have hout : ∀ {s : C.Flag × Bool ⊕ L} {e : (serreGraph C.data).E},
      (C.marking.specialPoint s).1 = m → (serreGraph C.data).src e = m → e.1 ∈ S →
        (∀ e, s = .inl e → e.1 ∉ S) →
          r e.1 * ‖((Z e).adjugate *ᵥ y s) 1‖ < ‖((Z e).adjugate *ᵥ y s) 0‖ :=
    fun hs he hS hsS ↦
      h.lt_norm _ _ (by rw [hs, Marking.fst_specialPoint_inl, he]) fun h' ↦ hsS _ h' hS
  rcases h.eq_or_norm_le_transitionMatrix_mulVec_of_forall_crosses hSu hp hpS with
    hum | ⟨e, hse, he, hye, -⟩ <;>
    rcases h.eq_or_norm_le_transitionMatrix_mulVec_of_forall_crosses hSw hq hqS with
      hwm | ⟨e₂, hse₂, he₂, hze, -⟩
  · subst hum hwm
    rw [C.transitionMatrix_self, Matrix.one_mulVec, Matrix.one_mulVec]
    exact fun hd ↦ hpq (hy p q (by rw [hp, hq]) hd)
  · subst hum
    rw [C.transitionMatrix_self, Matrix.one_mulVec]
    exact (Matrix.det_ne_zero_of_norm_mulVec_lt
      (hout hp hse₂ (hSw e₂ he₂) hpS) hze).1
  · subst hwm
    rw [C.transitionMatrix_self, Matrix.one_mulVec]
    exact (Matrix.det_ne_zero_of_norm_mulVec_lt
      (hout hq hse (hSu e he) hqS) hye).2
  -- The first branches towards `u` and towards `w` lie over different nodes, since `m` lies
  -- between `u` and `w`; so their closed discs are disjoint.
  exact (Matrix.det_ne_zero_of_norm_mulVec_lt
    (h.lt_norm_of_norm_le e e₂ (fst_ne_fst_of_isBetween C.isTree.isAcyclic hm hse he hse₂ he₂)
      (by rw [Marking.fst_specialPoint_inl, Marking.fst_specialPoint_inl, hse, hse₂]) _
      (Matrix.ne_zero_of_norm_mulVec_lt hye) hye.le) hze).1

/-- **The special points of a class stay apart.** Let the gluing parameters of the nodes of `S`
not vanish, and let the radii `r` fit the coordinate matrices `Z`, the vectors `y` of the special
points and the gluing parameters `τ`, two special points of one component with dependent vectors
being equal. Take components `v`, `u` and `w` in one class of the curve smoothed at `S`, and
different special points `p` of `u` and `q` of `w`, each a mark or a flag point of a node outside
`S`. Then the transition matrices of the branch matrices carry `p` and `q` to different points of
the projective line of `v`, either of which may be `∞`. -/
theorem ofHomogeneous_transitionMatrix_mulVec_ne (h : C.NeckDiscs Z y τ r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hτ : ∀ f ∈ S, τ f ≠ 0) {v u w : C.V}
    (hu : C.data.contractClass S v = C.data.contractClass S u)
    (hw : C.data.contractClass S v = C.data.contractClass S w) {p q : C.Flag × Bool ⊕ L}
    (hp : (C.marking.specialPoint p).1 = u) (hq : (C.marking.specialPoint q).1 = w)
    (hpS : ∀ e, p = .inl e → e.1 ∉ S) (hqS : ∀ e, q = .inl e → e.1 ∉ S) (hpq : p ≠ q) :
    OnePoint.ofHomogeneous (C.transitionMatrix (C.branchMatrix Z τ) v u *ᵥ y p) ≠
      OnePoint.ofHomogeneous (C.transitionMatrix (C.branchMatrix Z τ) v w *ᵥ y q) := by
  -- Split both transition matrices at the median `m` of `v`, `u` and `w`.
  obtain ⟨m, ⟨hvu, hm, hvw⟩, -⟩ := C.isTree.existsUnique_isBetween v u w
  intro heq
  have hdet := det_transitionMatrix_mulVec_eq_zero_of_isBetween h.det_ne_zero hτ hu hvu hvw
    (OnePoint.det_eq_zero_of_ofHomogeneous_eq heq)
  rw [FlagPairData.contractClass_eq_iff C.isTree] at hu hw
  exact h.det_transitionMatrix_mulVec_ne_zero_of_isBetween hy hm
    (fun e he ↦ hu e (hvu.crosses_of_crosses_right he))
    (fun e he ↦ hw e (hvw.crosses_of_crosses_right he)) hp hq hpS hqS hpq hdet

end NeckDiscs

end TreeCurve

end SymplecticGeometry.StableCurve

end
