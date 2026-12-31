/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.TreePoint

/-!
# The points of a sequence of trajectories in the coordinates of a source of a tree

Let `h : B.ChainLimit e E₀ y hL c` exhibit the bubbling limit `B` as the limit of the trajectories
`y ν`, and let `z ∈ h.Z i` be a bubbling point of a level `i` of `B`, carrying the tree of spheres
`h.T i z`. The levels of a tree that rescales the sequence near `z` come from sources
`s : (h.T i z).ι ⊕ (h.T i z).ι` of this tree: a level `Sum.inl j` of `h.T i z`, or the neck
`Sum.inr k` above a level `k` (`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckPoint`,
`SymplecticGeometry.Floer.BubbleLevelTree.IsConstRescaledLevel`). A point of a neck above `k`
is read in the coordinates of the parent of `k`, or in those of the level `i` of `B` when `k` is
the root.

This file names the point of the punctured domain of `y ν` that a point `p` of the plane, in the
coordinates of a source `s`, stands for: `ChainLimit.sourcePoint h i z s p ν`. It is
`ChainLimit.treePoint h i z j p ν` when `s` is read at the level `j` of the tree, and
`ChainLimit.levelPoint h i p ν` when `s` is the neck above the root. In every case it is the
point of the level `i` of `B` at a rescaling of `p` (`ChainLimit.sourcePoint_eq_levelPoint`), so
its cylindrical coordinates and the maps of `y ν` at it are those of that point.

## Main definitions

* `SymplecticGeometry.Floer.BubblingLimit.ChainLimit.sourcePoint`: the point of `y ν` named by a
  point in the coordinates of a source of the tree at a bubbling point.

## Main results

* `ChainLimit.sourcePoint_inl`, `ChainLimit.sourcePoint_inr_of_parent_eq_some`,
  `ChainLimit.sourcePoint_inr_root`: the three cases.
* `ChainLimit.cylinderCoord_sourcePoint`, `ChainLimit.alongCylinders_sourcePoint`,
  `ChainLimit.u_sourcePoint`: its cylindrical coordinates, the curves read along the cylinders at
  it, and the map of `y ν` at it.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Chapter 5, the rescalings attached to the components of a limit stable map.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open TauCeti

namespace SymplecticGeometry.Floer.BubblingLimit.ChainLimit

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)} {F : Type*}
  [NormedAddCommGroup F] {e : M → F} {E₀ : ℝ} {y : ℕ → Trajectory σ γx γy β} {L : ℕ}
  {hL : ∀ ν, (y ν).domain.length = L} {K : Fin (L + 1) → ℕ} {c : ∀ r, Fin (K r + 1) → ℕ → ℝ}
  {B : BubblingLimit σ γx γy β}

/-- The point of the trajectory `y ν` named by the point `p` of the plane in the coordinates of
the source `s` of the tree `h.T i z` at the bubbling point `z` of the level `i` of `B`. For a
level `Sum.inl j` it is the point of `p` on the level `j` of the tree (`ChainLimit.treePoint`).
For the neck `Sum.inr k` above a level `k`, `p` is read at the parent of `k`: it is the point of
`p` on the level of the tree that is the parent of `k`, and the point of `p` on the level `i` of
`B` (`ChainLimit.levelPoint`) when `k` is the root. -/
noncomputable def sourcePoint (h : B.ChainLimit e E₀ y hL c) (i : Fin (B.k + 1)) (z : h.Z i)
    (s : (h.T i z).ι ⊕ (h.T i z).ι) (p : ℝ × ℝ) (ν : ℕ) : (y ν).domain.punctured :=
  s.elim (fun j ↦ h.treePoint i z j p ν)
    fun k ↦ ((h.T i z).parent k).elim (h.levelPoint i p ν) fun j ↦ h.treePoint i z j p ν

variable (h : B.ChainLimit e E₀ y hL c)

theorem sourcePoint_def (i : Fin (B.k + 1)) (z : h.Z i) (s : (h.T i z).ι ⊕ (h.T i z).ι)
    (p : ℝ × ℝ) (ν : ℕ) :
    h.sourcePoint i z s p ν =
      s.elim (fun j ↦ h.treePoint i z j p ν)
        fun k ↦ ((h.T i z).parent k).elim (h.levelPoint i p ν) fun j ↦ h.treePoint i z j p ν :=
  (rfl)

/-- At a level `j` of the tree, the point of `p` is its point on the level `j`. -/
@[simp]
theorem sourcePoint_inl (i : Fin (B.k + 1)) (z : h.Z i) (j : (h.T i z).ι) (p : ℝ × ℝ) (ν : ℕ) :
    h.sourcePoint i z (.inl j) p ν = h.treePoint i z j p ν := by
  rw [sourcePoint_def, Sum.elim_inl]

/-- In the neck above a level `k` whose parent is `j`, the point of `p` is its point on the
level `j`. -/
@[simp]
theorem sourcePoint_inr_of_parent_eq_some (i : Fin (B.k + 1)) (z : h.Z i) {k j : (h.T i z).ι}
    (hk : (h.T i z).parent k = some j) (p : ℝ × ℝ) (ν : ℕ) :
    h.sourcePoint i z (.inr k) p ν = h.treePoint i z j p ν := by
  rw [sourcePoint_def, Sum.elim_inr, hk, Option.elim_some]

/-- In the neck above the root of the tree, the point of `p` is its point on the level `i` of
`B`. -/
@[simp]
theorem sourcePoint_inr_root (i : Fin (B.k + 1)) (z : h.Z i) (p : ℝ × ℝ) (ν : ℕ) :
    h.sourcePoint i z (.inr (h.T i z).root) p ν = h.levelPoint i p ν := by
  rw [sourcePoint_def, Sum.elim_inr, BubbleLevelTree.parent_root, Option.elim_none]

/-- The point of `p` in the coordinates of a source `s` is the point of the level `i` of `B` at a
rescaling of `p`: at `(h.T i z).levelRescale j ν p` when `s` is read at the level `j` of the tree
(`s = Sum.inl j`, or `s = Sum.inr k` with `j` the parent of `k`), and at `p` itself when `s` is
the neck above the root. -/
theorem sourcePoint_eq_levelPoint (i : Fin (B.k + 1)) (z : h.Z i)
    (s : (h.T i z).ι ⊕ (h.T i z).ι) (p : ℝ × ℝ) (ν : ℕ) :
    h.sourcePoint i z s p ν = h.levelPoint i
      ((s.elim some (h.T i z).parent).elim p fun j ↦ (h.T i z).levelRescale j ν p) ν := by
  rcases s with j | k
  · rw [sourcePoint_inl, treePoint_def, Sum.elim_inl, Option.elim_some]
  · rw [sourcePoint_def, Sum.elim_inr, Sum.elim_inr]
    cases (h.T i z).parent k with
    | none => rw [Option.elim_none, Option.elim_none]
    | some j => rw [Option.elim_some, Option.elim_some, treePoint_def]

/-- The cylindrical coordinates of the point of `p` in the coordinates of a source `s` are those
of its rescaling (`ChainLimit.sourcePoint_eq_levelPoint`), shifted by `c (lev i) ν` in the first
coordinate. -/
theorem cylinderCoord_sourcePoint (i : Fin (B.k + 1)) (z : h.Z i)
    (s : (h.T i z).ι ⊕ (h.T i z).ι) (p : ℝ × ℝ) (ν : ℕ) :
    (y ν).domain.cylinderCoord (h.sourcePoint i z s p ν) =
      (c (h.lev i).1 (h.lev i).2 ν +
          ((s.elim some (h.T i z).parent).elim p fun j ↦ (h.T i z).levelRescale j ν p).1,
        (((s.elim some (h.T i z).parent).elim p fun j ↦ (h.T i z).levelRescale j ν p).2 :
          AddCircle (1 : ℝ))) := by
  rw [sourcePoint_eq_levelPoint, cylinderCoord_levelPoint]

/-- At the point of `p` in the coordinates of a source `s`, a family of curves read along the
cylinders of `y ν` takes the value of the curve of the cylinder that carries the level `lev i`,
at `c (lev i) ν` plus the first coordinate of the rescaling of `p`. -/
theorem alongCylinders_sourcePoint {X : Type*} {ν : ℕ}
    (f : Fin ((y ν).domain.length + 1) → ℝ → X) (i : Fin (B.k + 1)) (z : h.Z i)
    (s : (h.T i z).ι ⊕ (h.T i z).ι) (p : ℝ × ℝ) :
    (y ν).domain.alongCylinders f (h.sourcePoint i z s p ν) =
      f (Fin.cast (congrArg (· + 1) (hL ν).symm) (h.lev i).1)
        (c (h.lev i).1 (h.lev i).2 ν +
          ((s.elim some (h.T i z).parent).elim p fun j ↦ (h.T i z).levelRescale j ν p).1) := by
  rw [sourcePoint_eq_levelPoint, alongCylinders_levelPoint]

/-- The map of `y ν` at the point of `p` in the coordinates of a source `s` is the map of the
cylinder of the level `lev i` at the rescaling of `p`, shifted by `c (lev i) ν` in the first
coordinate. -/
theorem u_sourcePoint (i : Fin (B.k + 1)) (z : h.Z i) (s : (h.T i z).ι ⊕ (h.T i z).ι)
    (p : ℝ × ℝ) (ν : ℕ) :
    (y ν).u (h.sourcePoint i z s p ν) =
      (y ν).cylinderMap (Fin.cast (congrArg (· + 1) (hL ν).symm) (h.lev i).1)
        (c (h.lev i).1 (h.lev i).2 ν +
            ((s.elim some (h.T i z).parent).elim p fun j ↦ (h.T i z).levelRescale j ν p).1,
          ((s.elim some (h.T i z).parent).elim p fun j ↦ (h.T i z).levelRescale j ν p).2) := by
  rw [sourcePoint_eq_levelPoint, u_levelPoint]

end SymplecticGeometry.Floer.BubblingLimit.ChainLimit

end
