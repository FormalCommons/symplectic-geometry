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
`Smooth/Plumbing/Matrix.lean`, depends on matrices `Z e` of Möbius coordinates at the branches,
on homogeneous coordinates `y p` of the special points, each in the coordinate of its component,
and on one gluing parameter `τ f` for each node `f`; it is made of the branch matrices
`TreeCurve.branchMatrix C Z τ`. The nodes that it smooths are those with `τ f ≠ 0`. The flag
point of a branch `e` sits at `Z e • 0`, and the coordinate of a point `z` at `e` is
`u = (Z e)⁻¹ • z`. In homogeneous coordinates, a vector `v` has the coordinates
`adjugate (Z e) *ᵥ v = ![a, b]` at `e`, and `u = a / b`. Near a node `f` with branches `e` and
`e'`, the plumbing glues the annuli around the two flag points along `u * u' = τ f`, as in
McDuff–Salamon's Appendix D and Pardon's §C.1: in these coordinates the branch matrix of `e` is
`u' ↦ τ f / u'` (`TreeCurve.adjugate_mulVec_branchMatrix_mulVec`). The special points, and the
discs around the flag points, may contain the point `∞` of their component. This file states when
these necks stay away from one another and from the other special points, and what this gives
before any analysis.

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
(`TreeCurve.NeckDiscs.norm_lt_branchMatrix_mulVec`).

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

For invertible coordinate matrices and vectors of the special points such that two special points
of one component with dependent vectors are equal, and such that the flag point of each branch `e`
has the vector `Z e *ᵥ ![0, 1]`, one small radius fits all gluing parameters near `0`
(`TreeCurve.exists_eventually_neckDiscs`).

Two components in one class of the curve smoothed at the nodes where `τ f ≠ 0` are joined by a
path in the tree that crosses only such nodes (`FlagPairData.contractClass_eq_iff`), whose branch
matrices have determinant `-τ f * (det (Z e) * det (Z e')) ≠ 0` (`TreeCurve.det_branchMatrix`).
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

/-! ### The coordinates at the branches -/

section Coordinates

variable {R : Type*} [CommRing R]

/-- **The branch matrix in the coordinates at the two ends of its branch.** If a vector `v` has
the coordinates `adjugate (Z e') *ᵥ v = ![a, b]` at the reverse `e'` of the branch `e` over the
node `f`, its image under the branch matrix of `e` has the coordinates
`det (Z e) • ![τ f * b, a]` at `e`: in the affine coordinate `u' = a / b` at `e'` and `u` at `e`,
the branch matrix is `u' ↦ τ f / u'`. -/
theorem adjugate_mulVec_branchMatrix_mulVec (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (τ : C.Flag → R) (e : (serreGraph C.data).E) (v : Fin 2 → R) :
    (Z e).adjugate *ᵥ (C.branchMatrix Z τ e *ᵥ v) =
      (Z e).det • ![τ e.1 * ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ v) 1,
        ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ v) 0] := by
  rw [branchMatrix_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec]
  congr 1
  ext k
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Coordinates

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

/-- A vector whose coordinates `![a, b]` under a matrix `A` satisfy `‖a‖ < ρ * ‖b‖` is nonzero:
a point of an open disc. -/
theorem _root_.Matrix.ne_zero_of_norm_mulVec_lt {K : Type*} [NormedRing K]
    {A : Matrix (Fin 2) (Fin 2) K} {ρ : ℝ}
    {v : Fin 2 → K} (h : ‖(A *ᵥ v) 0‖ < ρ * ‖(A *ᵥ v) 1‖) : v ≠ 0 := by
  rintro rfl
  simp at h

/-- **A point outside a closed disc and a point inside the open disc are distinct.** For
`ρ * ‖b‖ < ‖a‖` and `‖c‖ < ρ * ‖d‖`, the homogeneous vectors `![a, b]` and `![c, d]` are
independent. -/
theorem _root_.mul_sub_mul_ne_zero_of_norm_lt_of_norm_lt {K : Type*} [NormedField K] {ρ : ℝ}
    {a b c d : K}
    (h₁ : ρ * ‖b‖ < ‖a‖) (h₂ : ‖c‖ < ρ * ‖d‖) : a * d - b * c ≠ 0 := by
  intro h
  have hn : ‖a‖ * ‖d‖ = ‖b‖ * ‖c‖ := by rw [← norm_mul, ← norm_mul, sub_eq_zero.1 h]
  have hd : 0 < ‖d‖ := by
    by_contra hd
    have hd0 : ‖d‖ = 0 := le_antisymm (not_lt.1 hd) (norm_nonneg _)
    rw [hd0, mul_zero] at h₂
    exact (norm_nonneg c).not_gt h₂
  nlinarith [mul_lt_mul_of_pos_right h₁ hd, mul_le_mul_of_nonneg_left h₂.le (norm_nonneg b)]

/-- A vector whose coordinates under a matrix `A` lie outside a closed disc and one whose
coordinates lie in the open disc of the same radius are independent. -/
theorem _root_.Matrix.det_ne_zero_of_norm_mulVec_lt {K : Type*} [NormedField K]
    {A : Matrix (Fin 2) (Fin 2) K} {ρ : ℝ}
    {v w : Fin 2 → K} (hv : ρ * ‖(A *ᵥ v) 1‖ < ‖(A *ᵥ v) 0‖)
    (hw : ‖(A *ᵥ w) 0‖ < ρ * ‖(A *ᵥ w) 1‖) :
    (Matrix.of ![v, w]).det ≠ 0 ∧ (Matrix.of ![w, v]).det ≠ 0 := by
  have h := mul_sub_mul_ne_zero_of_norm_lt_of_norm_lt hv hw
  have hvw : (Matrix.of ![A *ᵥ v, A *ᵥ w]).det ≠ 0 := by
    simpa [Matrix.det_fin_two] using h
  have hwv : (Matrix.of ![A *ᵥ w, A *ᵥ v]).det ≠ 0 := by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    intro h'
    exact h (by linear_combination -h')
  rw [Matrix.det_of_mulVec_mulVec] at hvw hwv
  exact ⟨right_ne_zero_of_mul hvw, right_ne_zero_of_mul hwv⟩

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
      rw [hyZ, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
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
  have ht : ∀ᶠ τ in 𝓝 (0 : C.Flag → ℂ), ∀ f, ‖τ f‖ < ρ ^ 2 := by
    refine eventually_all.2 fun f ↦ Tendsto.eventually_lt_const (pow_pos hρ0 2) ?_
    simpa using ((continuous_apply f).norm).tendsto (0 : C.Flag → ℂ)
  filter_upwards [ht] with τ ht
  refine ⟨hZ, fun _ ↦ hρ0, ht, hρ₁, fun e e' hee he v hv hle ↦ ?_⟩
  -- Write `X = adjugate (Z e) *ᵥ v`, so that `det (Z e) • adjugate (Z e') *ᵥ v = N *ᵥ X`.
  set N := (Z e').adjugate * Z e
  set X := (Z e).adjugate *ᵥ v
  have hX : X ≠ 0 := fun h0 ↦ hv (by
    have := congrArg (Z e *ᵥ ·) h0
    simp only [X, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact (smul_eq_zero.1 this).resolve_left (hZ e))
  have hX1 : 0 < ‖X 1‖ := by
    refine norm_pos_iff.2 fun h1 ↦ hX ?_
    have h0 : X 0 = 0 := by
      rw [h1, norm_zero, mul_zero] at hle
      exact norm_le_zero_iff.1 hle
    ext k
    fin_cases k <;> simp [h0, h1]
  have hNX : (Z e).det • ((Z e').adjugate *ᵥ v) = N *ᵥ X := by
    simp only [N, X, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_adjugate,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec]
  have hd := norm_pos_iff.2 (hZ e)
  have h0 : ‖(N *ᵥ X) 0‖ = ‖(Z e).det‖ * ‖((Z e').adjugate *ᵥ v) 0‖ := by
    rw [← hNX, Pi.smul_apply, smul_eq_mul, norm_mul]
  have h1 : ‖(N *ᵥ X) 1‖ = ‖(Z e).det‖ * ‖((Z e').adjugate *ᵥ v) 1‖ := by
    rw [← hNX, Pi.smul_apply, smul_eq_mul, norm_mul]
  have hN0 : ‖N 0 1‖ * ‖X 1‖ - ‖N 0 0‖ * ‖X 0‖ ≤ ‖(N *ᵥ X) 0‖ := by
    have : (N *ᵥ X) 0 = N 0 0 * X 0 + N 0 1 * X 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have e1 : N 0 1 * X 1 = (N *ᵥ X) 0 - N 0 0 * X 0 := by rw [this]; ring
    have := norm_sub_le ((N *ᵥ X) 0) (N 0 0 * X 0)
    rw [← e1, norm_mul, norm_mul] at this
    linarith
  have hN1 : ‖(N *ᵥ X) 1‖ ≤ ‖N 1 0‖ * ‖X 0‖ + ‖N 1 1‖ * ‖X 1‖ := by
    have : (N *ᵥ X) 1 = N 1 0 * X 0 + N 1 1 * X 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [this, ← norm_mul, ← norm_mul]
    exact norm_add_le _ _
  have hρN := hρ₂ e e' hee he
  have hle' : ‖X 0‖ ≤ ρ * ‖X 1‖ := hle
  suffices ρ * ‖(N *ᵥ X) 1‖ < ‖(N *ᵥ X) 0‖ by
    rw [h0, h1] at this
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hle' (norm_nonneg (N 1 0)),
    mul_le_mul_of_nonneg_left hle' (norm_nonneg (N 0 0)),
    mul_le_mul_of_nonneg_left hN1 hρ0.le, mul_lt_mul_of_pos_right hρN hX1,
    mul_nonneg (mul_nonneg hρ0.le (norm_nonneg (N 1 0))) (norm_nonneg (X 0))]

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
  C.det_transitionMatrix_ne_zero_of_crosses fun e he ↦ by
    rw [det_branchMatrix]
    exact mul_ne_zero (neg_ne_zero.2 (hτ _ ((FlagPairData.contractClass_eq_iff C.isTree).1 h e he)))
      (mul_ne_zero (hZ _) (hZ _))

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
