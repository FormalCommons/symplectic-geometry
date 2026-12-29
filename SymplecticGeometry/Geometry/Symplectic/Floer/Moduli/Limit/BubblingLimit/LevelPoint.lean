/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.ChainLimit
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.RootAttachment
import SymplecticGeometry.Order.Filter.AtTopBot.Sigma

/-!
# The points of a sequence of trajectories on the levels of a bubbling limit

Let `h : B.ChainLimit e E₀ y hL c` exhibit the bubbling limit `B` as the limit of the trajectories
`y ν` along the levels given by the shifts `c r j ν`. A point `p = (s, t)` of the cylinder of a
level `i` of `B` has, in each `y ν`, a counterpart: the point `ChainLimit.levelPoint h i p ν` of
coordinates `(c (lev i) ν + s, t)` on the cylinder of `y ν` that carries the level `lev i`. It
is a point of the punctured domain of `y ν`, so it is never a puncture. This file shows that
these points tell apart the points of the levels of `B`, and that the maps of the `y ν` at them
converge to the map of `B`. When the `y ν` are stable, `ω` is closed and `M` is compact, the
points of a level off its points of attachment are, from some `ν` on, not nodes of the domains
of the `y ν`: a node on a cylinder is where a root sphere component is attached, and the roots
on the cylinder of the level are attached near points of attachment of `B` or near other levels.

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
* `ChainLimit.eventually_levelPoint_notMem_nodeSet`: on stable trajectories, the points of `p` on a
  level are eventually not nodes, if `p` is not a point of attachment of the level.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Chapter 5, the convergence of a sequence of curves to a stable map.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Filter Function Set Topology TauCeti NodalGluing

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
    filter_upwards [(tendsto_abs_sub_atTop_of_ne_of_fst_eq hc (h.lev.injective.ne hii')
      hr).eventually_gt_atTop |p.1 - p'.1|] with ν hν hpp'
    rw [show c (h.lev i).1 (h.lev i).2 ν - c (h.lev i').1 (h.lev i').2 ν = p'.1 - p.1 by linarith,
      abs_sub_comm] at hν
    exact hν.false
  · exact .of_forall (h.levelPoint_ne_of_fst_ne hr p p')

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

/-- **The point of attachment of a root eventually differs from the point of `p`.** Let `M` be
compact, `ω` closed, every `y ν` stable, and let the shifts of the levels drift apart on each
cylinder. Let `a` be a root of the forest of the limits of the sphere components whose level is
carried by the same cylinder as the level `i` of `B`, and let the image of `p = (s, t)` in
`ℝ × ℝ/ℤ` not be a point of attachment of the level `i`. Then eventually the point of attachment
of the component `a` of `y ν` does not have the coordinates `(c (lev i) ν + s, t)` of the point
of `p` on the level `i`. -/
theorem eventually_cylinderCoord_attachmentPoint_ne [I.Boundaryless] [CompactSpace M]
    [T2Space M] (hω : ω.IsClosed) (hy : ∀ ν, (y ν).IsStable)
    (hc : ∀ r (j j' : Fin (K r + 1)), j < j' → Tendsto (fun ν ↦ c r j' ν - c r j ν) atTop atTop)
    {i : Fin (B.k + 1)} {p : ℝ × ℝ} (hp : (p.1, (p.2 : AddCircle (1 : ℝ))) ∉ B.Z i)
    {a : Fin h.spheres.k} (ha : h.spheres.p a = none)
    (hr : (h.lev (h.spheres.i a)).1 = (h.lev i).1) :
    ∀ᶠ ν in atTop, OnePoint.cylinderCoord ((y ν).domain.attachmentPoint (h.spheres.f ν a)) ≠
      (c (h.lev i).1 (h.lev i).2 ν + p.1, (p.2 : AddCircle (1 : ℝ))) := by
  have hs := h.spheres.tendsto_attachmentPoint_fst a
  by_cases hi : h.spheres.i a = i
  · -- On the level `i`, the limit point of `a` is a point of attachment, unlike `(s, t)`.
    have hZ := mem_Z_of_p_eq_none hω hy h ha
    subst hi
    have hne : (h.spheres.s₀ a, h.spheres.t₀ a) ≠ (p.1, (p.2 : AddCircle (1 : ℝ))) :=
      fun heq ↦ hp (heq ▸ hZ)
    rcases not_and_or.1 (mt Prod.ext_iff.2 hne) with hne | hne
    · filter_upwards [hs.eventually_ne hne] with ν hν heq
      exact hν (by rw [heq]; ring)
    · filter_upwards [(h.spheres.tendsto_attachmentPoint_snd a).eventually_ne hne] with ν hν heq
      exact hν (by rw [heq])
  · -- On another level of the same cylinder, the shifts of the two levels drift apart.
    filter_upwards [(tendsto_abs_sub_atTop_of_ne_of_fst_eq hc (h.lev.injective.ne hi)
      hr).eventually_gt_atTop (|p.1| + |h.spheres.s₀ a| + 1),
      Metric.tendsto_nhds.1 hs 1 one_pos] with ν hν hν' heq
    rw [heq, Real.dist_eq, abs_lt] at hν'
    rcases lt_abs.1 hν with hν | hν <;>
      linarith [le_abs_self p.1, neg_abs_le p.1, le_abs_self (h.spheres.s₀ a),
        neg_abs_le (h.spheres.s₀ a)]

/-- **The points of a level are eventually not nodes.** Let `M` be compact, `ω` closed, every
`y ν` stable, and let the shifts of the levels drift apart on each cylinder. If the image of
`p = (s, t)` in `ℝ × ℝ/ℤ` is not a point of attachment of the level `i` of `B`, then eventually
the point of `p` on the level `i` is not a node of the domain of `y ν`. -/
theorem eventually_levelPoint_notMem_nodeSet [I.Boundaryless] [CompactSpace M] [T2Space M]
    (hω : ω.IsClosed) (hy : ∀ ν, (y ν).IsStable)
    (hc : ∀ r (j j' : Fin (K r + 1)), j < j' → Tendsto (fun ν ↦ c r j' ν - c r j ν) atTop atTop)
    {i : Fin (B.k + 1)} {p : ℝ × ℝ} (hp : (p.1, (p.2 : AddCircle (1 : ℝ))) ∉ B.Z i) :
    ∀ᶠ ν in atTop, (h.levelPoint i p ν : GluedCurve (y ν).domain.data) ∉
      nodeSet (y ν).domain.data := by
  -- Each of the finitely many roots on the cylinder of `i` is eventually attached elsewhere.
  have hall : ∀ᶠ ν in atTop, ∀ a : Fin h.spheres.k, h.spheres.p a = none →
      (h.lev (h.spheres.i a)).1 = (h.lev i).1 →
      OnePoint.cylinderCoord ((y ν).domain.attachmentPoint (h.spheres.f ν a)) ≠
        (c (h.lev i).1 (h.lev i).2 ν + p.1, (p.2 : AddCircle (1 : ℝ))) := by
    refine eventually_all.2 fun a ↦ ?_
    by_cases ha : h.spheres.p a = none
    · by_cases hr : (h.lev (h.spheres.i a)).1 = (h.lev i).1
      · filter_upwards [h.eventually_cylinderCoord_attachmentPoint_ne hω hy hc hp ha hr]
          with ν hν _ _ using hν
      · exact .of_forall fun _ _ hr' ↦ (hr hr').elim
    · exact .of_forall fun _ ha' ↦ (ha ha').elim
  -- A node at the point of `p` would be the point of attachment of a root.
  filter_upwards [hall] with ν hν hnode
  rw [levelPoint_def] at hnode
  obtain ⟨v, hv, hidx, hcoord⟩ :=
    (y ν).domain.exists_parent_eq_none_of_cylinderPoint_mem_nodeSet hnode
  obtain ⟨a, rfl⟩ := (h.spheres.f ν).surjective v
  rw [h.spheres.parent_eq, Option.map_eq_none_iff] at hv
  rw [h.spheres.attachedIndex_eq] at hidx
  exact hν a hv (Fin.cast_injective _ hidx) hcoord

end SymplecticGeometry.Floer.BubblingLimit.ChainLimit

end
