/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.ChainLimit

/-!
# The points of a sequence of trajectories on the levels of a bubbling limit

Let `h : B.ChainLimit e E₀ y hL c` exhibit the bubbling limit `B` as the limit of the trajectories
`y ν` along the levels given by the shifts `c r j ν`. A point `p = (s, t)` of the cylinder of a
level `i` of `B` has, in each `y ν`, a counterpart: the point `ChainLimit.levelPoint h i p ν` of
coordinates `(c (lev i) ν + s, t)` on the cylinder of `y ν` that carries the level `lev i`. It
is a point of the punctured domain of `y ν`, so it is never a puncture. This file shows that
these points tell apart the points of the levels of `B`, and that the maps of the `y ν` at them
converge to the map of `B`.

## Main definitions

* `SymplecticGeometry.Floer.BubblingLimit.ChainLimit.levelPoint`: the point of `y ν` that
  corresponds to the point `p` of the level `i` of `B`.

## Main results

* `ChainLimit.levelPoint_eq_levelPoint_iff`, `ChainLimit.levelPoint_ne_levelPoint`: on one level,
  the points of `p` and `p'` agree exactly when `p` and `p'` agree in `ℝ × ℝ/ℤ`, for every `ν`.
* `ChainLimit.levelPoint_ne_of_fst_ne`: points of levels on different cylinders always differ.
* `ChainLimit.eventually_levelPoint_ne`: points of distinct levels are eventually distinct, when
  the shifts of the levels of each cylinder drift apart (as
  `SymplecticGeometry.Floer.IsLevelChain.tendsto_sub_of_lt` gives them).
* `ChainLimit.tendsto_u_levelPoint`: off the points of attachment of the level, the maps of the
  `y ν` at the points of `p` tend to the map of `B` at `p`.
* `ChainLimit.tendstoLocallyUniformlyOn_u_levelPoint`: and they do so locally uniformly in `p`,
  after `e`, off the points of attachment.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Chapter 5, the convergence of a sequence of curves to a stable map.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Filter Function Set Topology TauCeti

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

/-- The point of the trajectory `y ν` that corresponds to the point `p = (s, t)` of the level `i`
of `B`: the point of coordinates `(c (lev i) ν + s, t)` on the cylinder of `y ν` that carries
the level `lev i` of the chains, a point of the punctured domain of `y ν`. -/
noncomputable def levelPoint (h : B.ChainLimit e E₀ y hL c) (i : Fin (B.k + 1)) (p : ℝ × ℝ)
    (ν : ℕ) : (y ν).domain.punctured :=
  (y ν).domain.cylinderPoint (Fin.cast (congrArg (· + 1) (hL ν).symm) (h.lev i).1)
    (c (h.lev i).1 (h.lev i).2 ν + p.1, p.2)

variable (h : B.ChainLimit e E₀ y hL c)

theorem levelPoint_def (i : Fin (B.k + 1)) (p : ℝ × ℝ) (ν : ℕ) :
    h.levelPoint i p ν =
      (y ν).domain.cylinderPoint (Fin.cast (congrArg (· + 1) (hL ν).symm) (h.lev i).1)
        (c (h.lev i).1 (h.lev i).2 ν + p.1, p.2) :=
  (rfl)

/-- The cylindrical coordinates of the point of `p` on the level `i` are those of `p`, shifted
by `c (lev i) ν` in `s`. -/
@[simp]
theorem cylinderCoord_levelPoint (i : Fin (B.k + 1)) (p : ℝ × ℝ) (ν : ℕ) :
    (y ν).domain.cylinderCoord (h.levelPoint i p ν) =
      (c (h.lev i).1 (h.lev i).2 ν + p.1, (p.2 : AddCircle (1 : ℝ))) := by
  rw [levelPoint_def, TrajectoryDomain.cylinderCoord_cylinderPoint]

/-- At the point of `p` on the level `i`, a family of curves read along the cylinders of `y ν`
takes the value of the curve of the cylinder that carries the level `lev i`, at the shifted
coordinate `c (lev i) ν + s`. -/
@[simp]
theorem alongCylinders_levelPoint {X : Type*} {ν : ℕ} (f : Fin ((y ν).domain.length + 1) → ℝ → X)
    (i : Fin (B.k + 1)) (p : ℝ × ℝ) :
    (y ν).domain.alongCylinders f (h.levelPoint i p ν) =
      f (Fin.cast (congrArg (· + 1) (hL ν).symm) (h.lev i).1)
        (c (h.lev i).1 (h.lev i).2 ν + p.1) := by
  rw [levelPoint_def, TrajectoryDomain.alongCylinders_cylinderPoint]

/-- The map of `y ν` at the point of `p` on the level `i` is the map of the cylinder of the level
`lev i` at the shifted point. -/
@[simp]
theorem u_levelPoint (i : Fin (B.k + 1)) (p : ℝ × ℝ) (ν : ℕ) :
    (y ν).u (h.levelPoint i p ν) =
      (y ν).cylinderMap (Fin.cast (congrArg (· + 1) (hL ν).symm) (h.lev i).1)
        (c (h.lev i).1 (h.lev i).2 ν + p.1, p.2) := by
  rw [levelPoint_def, PreTrajectory.cylinderMap_apply]

/-- **Points of one level.** For every `ν`, the points of `p` and `p'` on the level `i` agree
exactly when `p` and `p'` agree in `ℝ × ℝ/ℤ`. -/
theorem levelPoint_eq_levelPoint_iff {i : Fin (B.k + 1)} {p p' : ℝ × ℝ} {ν : ℕ} :
    h.levelPoint i p ν = h.levelPoint i p' ν ↔
      p.1 = p'.1 ∧ (p.2 : AddCircle (1 : ℝ)) = p'.2 := by
  rw [levelPoint_def, levelPoint_def, TrajectoryDomain.cylinderPoint_eq_cylinderPoint_iff,
    add_right_inj]

/-- **Distinct points of one level.** If `(s, t)` and `(s', t')` differ in `ℝ × ℝ/ℤ`, then their
points on the level `i` differ for every `ν`. -/
theorem levelPoint_ne_levelPoint {i : Fin (B.k + 1)} {p p' : ℝ × ℝ}
    (hp : (p.1, (p.2 : AddCircle (1 : ℝ))) ≠ (p'.1, (p'.2 : AddCircle (1 : ℝ)))) (ν : ℕ) :
    h.levelPoint i p ν ≠ h.levelPoint i p' ν := fun hpp' ↦
  hp (Prod.ext_iff.2 (h.levelPoint_eq_levelPoint_iff.1 hpp'))

/-- **Points of levels on different cylinders.** If the levels `i` and `i'` of `B` are carried by
different cylinders, then for every `ν` the point of `p` on the level `i` differs from the point
of `p'` on the level `i'`. -/
theorem levelPoint_ne_of_fst_ne {i i' : Fin (B.k + 1)} (hii' : (h.lev i).1 ≠ (h.lev i').1)
    (p p' : ℝ × ℝ) (ν : ℕ) : h.levelPoint i p ν ≠ h.levelPoint i' p' ν := fun hpp' ↦ by
  have := congrArg
    (fun z : (y ν).domain.punctured ↦ (y ν).domain.alongCylinders (fun r _ ↦ r) z) hpp'
  simp only [alongCylinders_levelPoint, Fin.cast_inj] at this
  exact hii' this

/-- **Points of distinct levels are eventually distinct.** If on each cylinder the shifts of the
levels drift apart, then for distinct levels `i ≠ i'` of `B` and any points `p`, `p'`, the point
of `p` on the level `i` eventually differs from the point of `p'` on the level `i'`. On levels
carried by different cylinders they differ for every `ν` (`levelPoint_ne_of_fst_ne`). -/
theorem eventually_levelPoint_ne
    (hc : ∀ r (j j' : Fin (K r + 1)), j < j' → Tendsto (fun ν ↦ c r j' ν - c r j ν) atTop atTop)
    {i i' : Fin (B.k + 1)} (hii' : i ≠ i') (p p' : ℝ × ℝ) :
    ∀ᶠ ν in atTop, h.levelPoint i p ν ≠ h.levelPoint i' p' ν := by
  by_cases hr : (h.lev i).1 = (h.lev i').1
  · -- On one cylinder, the coordinates `s` of the two points eventually differ.
    suffices ∀ᶠ ν in atTop, c (h.lev i).1 (h.lev i).2 ν + p.1 ≠
        c (h.lev i').1 (h.lev i').2 ν + p'.1 by
      filter_upwards [this] with ν hν hpp'
      have := congrArg (fun z : (y ν).domain.punctured ↦ (y ν).domain.cylinderCoord z) hpp'
      simp only [cylinderCoord_levelPoint, Prod.mk.injEq] at this
      exact hν this.1
    have hne : h.lev i ≠ h.lev i' := h.lev.injective.ne hii'
    generalize h.lev i = a, h.lev i' = a' at hr hne
    obtain ⟨r, j⟩ := a
    obtain ⟨r', j'⟩ := a'
    obtain rfl : r = r' := hr
    have hj : j ≠ j' := fun hjj' ↦ hne (hjj' ▸ rfl)
    rcases hj.lt_or_gt with hlt | hlt
    · filter_upwards [(hc r j j' hlt).eventually_gt_atTop (p.1 - p'.1)] with ν hν
      linarith
    · filter_upwards [(hc r j' j hlt).eventually_gt_atTop (p'.1 - p.1)] with ν hν
      linarith
  · exact .of_forall (h.levelPoint_ne_of_fst_ne hr p p')

/-- The points `p` whose image in `ℝ × ℝ/ℤ` is not a point of attachment of the level `i` of `B`
lie off the translates of the bubbling points `h.Z i`, where the level converges. -/
theorem setOf_notMem_Z_subset (i : Fin (B.k + 1)) :
    {p : ℝ × ℝ | (p.1, (p.2 : AddCircle (1 : ℝ))) ∉ B.Z i} ⊆
      {p : ℝ × ℝ | (p.1, Int.fract p.2) ∉ h.Z i} := by
  intro p hp hZ
  refine hp ?_
  rw [h.Z_eq i, Finset.mem_image]
  exact ⟨_, Finset.mem_union_left _ hZ, by rw [AddCircle.coe_fract]⟩

/-- **The maps converge at the points of a level.** If the image of `p` in `ℝ × ℝ/ℤ` is not a
point of attachment of the level `i` of `B`, then the maps of the `y ν` at the points of `p` on
the level `i` tend to the map of `B` at the point `p` of its cylinder `i`, which is
`B.cylinderMap i p` (`BubblingLimit.map_cylinderPoint`). -/
theorem tendsto_u_levelPoint {i : Fin (B.k + 1)} {p : ℝ × ℝ}
    (hp : (p.1, (p.2 : AddCircle (1 : ℝ))) ∉ B.Z i) :
    Tendsto (fun ν ↦ (y ν).u (h.levelPoint i p ν)) atTop
      (𝓝 (B.map (B.domain.cylinderPoint (Fin.cast (by rw [length_domain]) i) p))) := by
  rw [map_cylinderPoint]
  simp only [u_levelPoint]
  exact (h.isCylinderLevelLimit i).tendstoLocallyC1On.tendsto_apply p (h.setOf_notMem_Z_subset i hp)

/-- **The maps converge locally uniformly on a level.** After `e`, the maps
`p ↦ (y ν).u (h.levelPoint i p ν)` converge to `B.cylinderMap i` locally uniformly on the set of
`p` whose image in `ℝ × ℝ/ℤ` is not a point of attachment of the level `i` of `B`. -/
theorem tendstoLocallyUniformlyOn_u_levelPoint (i : Fin (B.k + 1)) :
    TendstoLocallyUniformlyOn (fun ν p ↦ e ((y ν).u (h.levelPoint i p ν)))
      (fun p ↦ e (B.cylinderMap i p)) atTop
      {p : ℝ × ℝ | (p.1, (p.2 : AddCircle (1 : ℝ))) ∉ B.Z i} := by
  simp only [u_levelPoint]
  exact ((h.isCylinderLevelLimit i).tendstoLocallyC1On.tendstoLocallyUniformlyOn_comp.mono
    (h.setOf_notMem_Z_subset i))

end SymplecticGeometry.Floer.BubblingLimit.ChainLimit

end
