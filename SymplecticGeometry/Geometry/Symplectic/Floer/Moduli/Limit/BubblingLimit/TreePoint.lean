/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.LevelPoint
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.MovingPoint

/-!
# The points of a sequence of trajectories on the trees at the bubbling points of a limit

Let `h : B.ChainLimit e E₀ y hL c` exhibit the bubbling limit `B` as the limit of the trajectories
`y ν` along the levels given by the shifts `c r j ν`. At a bubbling point `z ∈ h.Z i` of a level
`i` of `B`, the shifted cylinders of the level carry the tree of spheres `h.T i z`. A level `j` of
this tree and a point `w` of the plane name, at step `ν`, the point
`(h.T i z).levelRescale j ν w` of the cylinder of the level `i`
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.levelRescale`), and through
`ChainLimit.levelPoint` a point of the punctured domain of `y ν`: this is
`ChainLimit.treePoint h i z j w ν`. Since it lies in the punctured domain, it is never a
puncture.

The maps of `y ν` at these points converge to the sphere of the level `j` of the tree, off the
bubbling points of that level, both along points `w ν` that move to a limit off those bubbling
points and locally uniformly in `w` after `e`.
The maps of the tree `h.T i z` are those of `y ν` at the points of the level `i`
(`ChainLimit.u_levelPoint`), so both statements are those of `MovingPoint.lean` for this tree:
`TauCeti.SmoothTwoForm.BubbleTreeSpheres.tendsto_apply_levelRescale` and
`TauCeti.SmoothTwoForm.BubbleTreeSpheres.tendstoLocallyUniformlyOn_levelRescale`.

The limits are the spheres of the trees `h.T i z`; the field `ChainLimit.hasSameSpheres_of_mem_Z`
matches the non-constant ones among them with spheres of the trees of `B`.

## Main definitions

* `SymplecticGeometry.Floer.BubblingLimit.ChainLimit.treePoint`: the point of `y ν` that
  corresponds to the point `w` on the sphere of the level `j` of the tree at the bubbling point
  `z` of the level `i` of `B`.

## Main results

* `ChainLimit.tendsto_u_treePoint`: for points `w ν → w'` with `w'` off the bubbling points of
  the level `j`, the maps of the `y ν` at the points of `w ν` tend to the sphere of the level `j`
  at `w'`.
* `ChainLimit.tendstoLocallyUniformlyOn_u_treePoint`: after `e`, they do so locally uniformly in
  `w` off those bubbling points.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Chapter 5, the rescalings attached to the components of a limit stable map.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Filter Topology TauCeti
open Complex (equivRealProdCLM)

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

/-- The point of the trajectory `y ν` that corresponds to the point `w` on the sphere of the level
`j` of the tree `h.T i z` at the bubbling point `z` of the level `i` of `B`: the point of the
level `i` (`ChainLimit.levelPoint`) at the rescaling `(h.T i z).levelRescale j ν w` of `w`. It is
a point of the punctured domain of `y ν`. -/
noncomputable def treePoint (h : B.ChainLimit e E₀ y hL c) (i : Fin (B.k + 1)) (z : h.Z i)
    (j : (h.T i z).ι) (w : ℝ × ℝ) (ν : ℕ) : (y ν).domain.punctured :=
  h.levelPoint i ((h.T i z).levelRescale j ν w) ν

variable (h : B.ChainLimit e E₀ y hL c)

theorem treePoint_def (i : Fin (B.k + 1)) (z : h.Z i) (j : (h.T i z).ι) (w : ℝ × ℝ) (ν : ℕ) :
    h.treePoint i z j w ν = h.levelPoint i ((h.T i z).levelRescale j ν w) ν :=
  (rfl)

/-- The cylindrical coordinates of the point of `w` on the level `j` of the tree at `z` are those
of the rescaled point `(h.T i z).levelRescale j ν w`, shifted by `c (lev i) ν` in `s`. -/
@[simp]
theorem cylinderCoord_treePoint (i : Fin (B.k + 1)) (z : h.Z i) (j : (h.T i z).ι) (w : ℝ × ℝ)
    (ν : ℕ) :
    (y ν).domain.cylinderCoord (h.treePoint i z j w ν) =
      (c (h.lev i).1 (h.lev i).2 ν + ((h.T i z).levelRescale j ν w).1,
        (((h.T i z).levelRescale j ν w).2 : AddCircle (1 : ℝ))) := by
  rw [treePoint_def, cylinderCoord_levelPoint]

/-- At the point of `w` on the level `j` of the tree at `z`, a family of curves read along the
cylinders of `y ν` takes the value of the curve of the cylinder that carries the level `lev i`,
at the shifted coordinate `c (lev i) ν + ((h.T i z).levelRescale j ν w).1`. -/
@[simp]
theorem alongCylinders_treePoint {X : Type*} {ν : ℕ}
    (f : Fin ((y ν).domain.length + 1) → ℝ → X) (i : Fin (B.k + 1)) (z : h.Z i)
    (j : (h.T i z).ι) (w : ℝ × ℝ) :
    (y ν).domain.alongCylinders f (h.treePoint i z j w ν) =
      f (Fin.cast (congrArg (· + 1) (hL ν).symm) (h.lev i).1)
        (c (h.lev i).1 (h.lev i).2 ν + ((h.T i z).levelRescale j ν w).1) := by
  rw [treePoint_def, alongCylinders_levelPoint]

/-- The map of `y ν` at the point of `w` on the level `j` of the tree at `z` is the map of the
cylinder of the level `lev i` at the shifted rescaled point. -/
@[simp]
theorem u_treePoint (i : Fin (B.k + 1)) (z : h.Z i) (j : (h.T i z).ι) (w : ℝ × ℝ) (ν : ℕ) :
    (y ν).u (h.treePoint i z j w ν) =
      (y ν).cylinderMap (Fin.cast (congrArg (· + 1) (hL ν).symm) (h.lev i).1)
        (c (h.lev i).1 (h.lev i).2 ν + ((h.T i z).levelRescale j ν w).1,
          ((h.T i z).levelRescale j ν w).2) := by
  rw [treePoint_def, u_levelPoint]

/-- **The maps converge at moving points of a level of a tree.** Let `e` be inducing, and let
`w ν → w'` be points of the plane with `w'` not a bubbling point of the level `j` of the tree
`h.T i z` at the bubbling point `z` of the level `i` of `B`. Then the maps of the `y ν` at the
points of `w ν` on the level `j` tend to the sphere of the level `j` at `w'`, read in `ℂ` through
`Complex.equivRealProdCLM`. -/
theorem tendsto_u_treePoint (he : IsInducing e) {i : Fin (B.k + 1)} {z : h.Z i}
    {j : (h.T i z).ι} {w : ℕ → ℝ × ℝ} {w' : ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w'))
    (hw' : w' ∉ (h.T i z).Z j) :
    Tendsto (fun ν ↦ (y ν).u (h.treePoint i z j (w ν) ν)) atTop
      (𝓝 ((h.T i z).sphere j (equivRealProdCLM.symm w'))) := by
  simp only [u_treePoint]
  exact (h.T i z).tendsto_apply_levelRescale he j hw hw'

/-- **The maps converge locally uniformly on a level of a tree.** After `e`, the maps
`w ↦ (y ν).u (h.treePoint i z j w ν)` converge to the sphere `w ↦ (h.T i z).sphere j w` of the
level `j` of the tree at `z`, `w` read in `ℂ` through `Complex.equivRealProdCLM`, locally
uniformly off the bubbling points of the level `j`. -/
theorem tendstoLocallyUniformlyOn_u_treePoint (i : Fin (B.k + 1)) (z : h.Z i)
    (j : (h.T i z).ι) :
    TendstoLocallyUniformlyOn (fun ν w ↦ e ((y ν).u (h.treePoint i z j w ν)))
      (fun w ↦ e ((h.T i z).sphere j (equivRealProdCLM.symm w))) atTop (↑((h.T i z).Z j))ᶜ := by
  simp only [u_treePoint]
  exact (h.T i z).tendstoLocallyUniformlyOn_levelRescale j

end SymplecticGeometry.Floer.BubblingLimit.ChainLimit

end
