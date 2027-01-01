/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.ChainLimit
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.RootAttachment
import SymplecticGeometry.Order.Filter.AtTopBot.Sigma
import SymplecticGeometry.Topology.Separation.Hausdorff

/-!
# The points of a sequence of trajectories on the levels of a bubbling limit

Let `h : B.ChainLimit e E₀ y hL c` exhibit the bubbling limit `B` as the limit of the trajectories
`y ν` along the levels given by the shifts `c r j ν`. A point `p = (s, t)` of the cylinder of a
level `i` of `B` has, in each `y ν`, a counterpart: the point `ChainLimit.levelPoint h i p ν` of
coordinates `(c (lev i) ν + s, t)` on the cylinder of `y ν` that carries the level `lev i`. It
is a point of the punctured domain of `y ν`, so it is never a puncture. This file shows that
these points tell apart the points of the levels of `B`, and that the maps of the `y ν` at them
converge to the map of `B`, and, in the necks of the trees at the bubbling points, to their
spheres. When the `y ν` are stable, `ω` is closed and `M` is compact, the
points of a level off its points of attachment are, from some `ν` on, not nodes of the domains
of the `y ν`: a node on a cylinder is where a root sphere component is attached, and the roots
on the cylinder of the level are attached near points of attachment of `B` or near other levels.

## Main definitions

* `SymplecticGeometry.Floer.BubblingLimit.ChainLimit.levelPoint`: the point of `y ν` that
  corresponds to the point `p` of the level `i` of `B`.

## Main results

* `ChainLimit.levelPoint_eq_levelPoint_iff`, `ChainLimit.levelPoint_ne_levelPoint`: on one level,
  the points of `p` and `p'` agree exactly when `p` and `p'` agree in `ℝ × ℝ/ℤ`, for every `ν`.
* `ChainLimit.eventually_levelPoint_ne_levelPoint_of_tendsto`,
  `ChainLimit.eventually_levelPoint_ne_levelPoint_of_eventually_ne`: on one level, the points of
  convergent points `q ν` and `q' ν` are eventually distinct, if their limits differ in
  `ℝ × ℝ/ℤ`, or if the limits agree and `q ν ≠ q' ν` from some `ν` on.
* `ChainLimit.eventually_levelPoint_ne_levelPoint_of_mem_of_ne`,
  `ChainLimit.eventually_levelPoint_ne_levelPoint_of_mem_of_notMem`: on one level, points that
  tend to distinct points of `h.Z i ∪ h.P i` are eventually distinct, and points that tend to one
  of them are eventually not the point of a fixed `p` off the points of attachment.
* `ChainLimit.eventually_levelPoint_ne_levelPoint_of_ne`,
  `ChainLimit.eventually_levelPoint_ne_levelPoint_of_notMem`: the same, for points that tend to
  bubbling points `z : h.Z i`.
* `ChainLimit.levelPoint_ne_of_fst_ne`: points of levels on different cylinders always differ.
* `ChainLimit.eventually_levelPoint_ne_of_tendsto`, `ChainLimit.eventually_levelPoint_ne`: the
  points of convergent points, or of fixed points, on distinct levels are eventually distinct,
  when the shifts of the levels of each cylinder drift apart (as
  `SymplecticGeometry.Floer.IsLevelChain.tendsto_sub_of_lt` gives them).
* `ChainLimit.tendsto_u_levelPoint`: off the bubbling points `h.Z i` of the level, the maps of the
  `y ν` at the points of `p` tend to the map of `B` at `p`.
* `ChainLimit.tendstoLocallyUniformlyOn_u_levelPoint`: and they do so locally uniformly in `p`,
  after `e`, off the bubbling points.
* `ChainLimit.tendsto_u_levelPoint_sphere_root`,
  `ChainLimit.tendsto_u_levelPoint_sphere_of_parent_eq_some`: after `e`, at moving points in the
  neck above the root of the tree `h.T i z` at a bubbling point, or in the neck between a level of
  that tree and a child level, the maps of the `y ν` tend to the root sphere at `∞`, or to the
  sphere of the parent level at the point where the child is found.
* `ChainLimit.eventually_cylinderCoord_attachmentPoint_ne_of_tendsto`: the point of attachment of
  a sphere component on the cylinder of a level eventually differs from the points of moving
  points `q ν → q₀` on that level, unless the component lies on the level with limit point `q₀`.
* `ChainLimit.eventually_levelPoint_notMem_nodeSet_of_eventually_ne`: moving points of a level
  whose coordinates the points of attachment of the roots eventually avoid are eventually not
  nodes.
* `ChainLimit.eventually_levelPoint_notMem_nodeSet_of_tendsto`: moving points `q ν → q₀` of a
  level are eventually not nodes, if every root attached at the image of `q₀` on the level has
  lifts of its points of attachment that eventually differ from `q ν`.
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
open scoped OnePoint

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

/-- **Points of one level with distinct limits.** Let `q ν → q₀` and `q' ν → q₀'` be points of
the plane whose limits have distinct images in `ℝ × ℝ/ℤ`. Then eventually the point of `q ν` on
the level `i` differs from the point of `q' ν` on the same level. -/
theorem eventually_levelPoint_ne_levelPoint_of_tendsto {i : Fin (B.k + 1)} {q q' : ℕ → ℝ × ℝ}
    {q₀ q₀' : ℝ × ℝ} (hq : Tendsto q atTop (𝓝 q₀)) (hq' : Tendsto q' atTop (𝓝 q₀'))
    (hne : (q₀.1, (q₀.2 : AddCircle (1 : ℝ))) ≠ (q₀'.1, (q₀'.2 : AddCircle (1 : ℝ)))) :
    ∀ᶠ ν in atTop, h.levelPoint i (q ν) ν ≠ h.levelPoint i (q' ν) ν := by
  have hφ : Continuous fun p : ℝ × ℝ ↦ (p.1, (p.2 : AddCircle (1 : ℝ))) :=
    continuous_fst.prodMk (AddCircle.continuous_mk' 1 |>.comp continuous_snd)
  filter_upwards [((hφ.tendsto _).comp hq).eventually_ne_of_ne ((hφ.tendsto _).comp hq') hne]
    with ν hν
  exact h.levelPoint_ne_levelPoint hν ν

/-- **Points of one level with one limit.** Let `q ν` and `q' ν` be points of the plane that
tend to the same point and are eventually distinct. Then eventually the point of `q ν` on the
level `i` differs from the point of `q' ν` on the same level: near the limit, the coordinates
`t` of the two points lie in one interval of length `1`, where distinct reals stay distinct in
`ℝ/ℤ`. -/
theorem eventually_levelPoint_ne_levelPoint_of_eventually_ne {i : Fin (B.k + 1)} {q q' : ℕ → ℝ × ℝ}
    {q₀ : ℝ × ℝ} (hq : Tendsto q atTop (𝓝 q₀)) (hq' : Tendsto q' atTop (𝓝 q₀))
    (hne : ∀ᶠ ν in atTop, q ν ≠ q' ν) :
    ∀ᶠ ν in atTop, h.levelPoint i (q ν) ν ≠ h.levelPoint i (q' ν) ν := by
  have hI : Set.Ioo (q₀.2 - 2⁻¹) (q₀.2 + 2⁻¹) ∈ 𝓝 q₀.2 :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hsub : Set.Ioo (q₀.2 - 2⁻¹) (q₀.2 + 2⁻¹) ⊆ Set.Ico (q₀.2 - 2⁻¹) (q₀.2 - 2⁻¹ + 1) :=
    fun x hx ↦ ⟨hx.1.le, by linarith [hx.2]⟩
  filter_upwards [hne, (continuous_snd.tendsto _ |>.comp hq).eventually hI,
    (continuous_snd.tendsto _ |>.comp hq').eventually hI] with ν hν ht ht' e
  obtain ⟨h₁, h₂⟩ := h.levelPoint_eq_levelPoint_iff.1 e
  exact hν (Prod.ext h₁ ((AddCircle.coe_eq_coe_iff_of_mem_Ico (hsub ht) (hsub ht')).1 h₂))

/-- **Points of one level tending to distinct points of `h.Z i ∪ h.P i`.** Let `q ν → z` and
`q' ν → z'`, where `z ≠ z'` are bubbling points or points of `h.P i` of the level `i`. Then
eventually the point of `q ν` on the level `i` differs from the point of `q' ν` on the same level:
the points of `h.Z i ∪ h.P i` lie in the strip `ℝ × [0, 1)`, so `z` and `z'` differ in
`ℝ × ℝ/ℤ`. -/
theorem eventually_levelPoint_ne_levelPoint_of_mem_of_ne {i : Fin (B.k + 1)} {z z' : ℝ × ℝ}
    (hz : z ∈ h.Z i ∪ h.P i) (hz' : z' ∈ h.Z i ∪ h.P i) (hzz' : z ≠ z') {q q' : ℕ → ℝ × ℝ}
    (hq : Tendsto q atTop (𝓝 z)) (hq' : Tendsto q' atTop (𝓝 z')) :
    ∀ᶠ ν in atTop, h.levelPoint i (q ν) ν ≠ h.levelPoint i (q' ν) ν :=
  h.eventually_levelPoint_ne_levelPoint_of_tendsto hq hq' ((h.injOn_Z_union_P i).ne hz hz' hzz')

/-- **Points of one level tending to a point of `h.Z i ∪ h.P i` are eventually not those of a
point off the points of attachment.** Let `q ν → z`, where `z` is a bubbling point or a point
of `h.P i` of the level `i`. If the image of `p` in `ℝ × ℝ/ℤ` is not a point of attachment of the
level `i`, then eventually the point of `q ν` on the level `i` differs from the point of `p` on
the same level: the image of `z` is a point of attachment. -/
theorem eventually_levelPoint_ne_levelPoint_of_mem_of_notMem {i : Fin (B.k + 1)} {z : ℝ × ℝ}
    (hz : z ∈ h.Z i ∪ h.P i) {q : ℕ → ℝ × ℝ} (hq : Tendsto q atTop (𝓝 z)) {p : ℝ × ℝ}
    (hp : (p.1, (p.2 : AddCircle (1 : ℝ))) ∉ B.Z i) :
    ∀ᶠ ν in atTop, h.levelPoint i (q ν) ν ≠ h.levelPoint i p ν := by
  refine h.eventually_levelPoint_ne_levelPoint_of_tendsto hq tendsto_const_nhds fun e ↦ hp ?_
  rw [← e, h.Z_eq i]
  exact Finset.mem_image_of_mem _ hz

/-- **Points of one level tending to distinct bubbling points are eventually distinct.** Let
`q ν → z` and `q' ν → z'`, where `z ≠ z'` are bubbling points of the level `i`. Then eventually
the point of `q ν` on the level `i` differs from the point of `q' ν` on the same level. -/
theorem eventually_levelPoint_ne_levelPoint_of_ne {i : Fin (B.k + 1)} {z z' : h.Z i}
    (hzz' : z ≠ z') {q q' : ℕ → ℝ × ℝ} (hq : Tendsto q atTop (𝓝 z.val))
    (hq' : Tendsto q' atTop (𝓝 z'.val)) :
    ∀ᶠ ν in atTop, h.levelPoint i (q ν) ν ≠ h.levelPoint i (q' ν) ν :=
  h.eventually_levelPoint_ne_levelPoint_of_mem_of_ne (Finset.mem_union_left _ z.property)
    (Finset.mem_union_left _ z'.property) (Subtype.val_injective.ne hzz') hq hq'

/-- **Points of one level tending to a bubbling point are eventually not those of a point off
the points of attachment.** Let `q ν → z`, where `z` is a bubbling point of the level `i`. If the
image of `p` in `ℝ × ℝ/ℤ` is not a point of attachment of the level `i`, then eventually the point
of `q ν` on the level `i` differs from the point of `p` on the same level. -/
theorem eventually_levelPoint_ne_levelPoint_of_notMem {i : Fin (B.k + 1)} {z : h.Z i}
    {q : ℕ → ℝ × ℝ} (hq : Tendsto q atTop (𝓝 z.val)) {p : ℝ × ℝ}
    (hp : (p.1, (p.2 : AddCircle (1 : ℝ))) ∉ B.Z i) :
    ∀ᶠ ν in atTop, h.levelPoint i (q ν) ν ≠ h.levelPoint i p ν :=
  h.eventually_levelPoint_ne_levelPoint_of_mem_of_notMem (Finset.mem_union_left _ z.property) hq hp

/-- **Moving points of distinct levels are eventually distinct.** If on each cylinder the shifts
of the levels drift apart, then for distinct levels `i ≠ i'` of `B` and convergent points
`q ν` and `q' ν` of the plane, eventually the point of `q ν` on the level `i` differs from the
point of `q' ν` on the level `i'`. -/
theorem eventually_levelPoint_ne_of_tendsto
    (hc : ∀ r (j j' : Fin (K r + 1)), j < j' → Tendsto (fun ν ↦ c r j' ν - c r j ν) atTop atTop)
    {i i' : Fin (B.k + 1)} (hii' : i ≠ i') {q q' : ℕ → ℝ × ℝ} {q₀ q₀' : ℝ × ℝ}
    (hq : Tendsto q atTop (𝓝 q₀)) (hq' : Tendsto q' atTop (𝓝 q₀')) :
    ∀ᶠ ν in atTop, h.levelPoint i (q ν) ν ≠ h.levelPoint i' (q' ν) ν := by
  by_cases hr : (h.lev i).1 = (h.lev i').1
  · -- On one cylinder, the shifts drift apart while the coordinates `s` stay bounded.
    have hd : Tendsto (fun ν ↦ (q ν).1 - (q' ν).1) atTop (𝓝 (q₀.1 - q₀'.1)) :=
      ((continuous_fst.tendsto _).comp hq).sub ((continuous_fst.tendsto _).comp hq')
    filter_upwards [(tendsto_abs_sub_atTop_of_ne_of_fst_eq hc (h.lev.injective.ne hii')
      hr).eventually_gt_atTop (|q₀.1 - q₀'.1| + 1), Metric.tendsto_nhds.1 hd 1 one_pos]
      with ν hν hν' hpp'
    have := congrArg (fun z : (y ν).domain.punctured ↦ (y ν).domain.cylinderCoord z) hpp'
    simp only [cylinderCoord_levelPoint, Prod.mk.injEq] at this
    rw [Real.dist_eq] at hν'
    rw [show c (h.lev i).1 (h.lev i).2 ν - c (h.lev i').1 (h.lev i').2 ν =
      -((q ν).1 - (q' ν).1) by linarith, abs_neg] at hν
    linarith [abs_sub_abs_le_abs_sub ((q ν).1 - (q' ν).1) (q₀.1 - q₀'.1)]
  · exact .of_forall fun ν ↦ h.levelPoint_ne_of_fst_ne hr (q ν) (q' ν) ν

/-- **Points of distinct levels are eventually distinct.** If on each cylinder the shifts of the
levels drift apart, then for distinct levels `i ≠ i'` of `B` and any points `p`, `p'`, the point
of `p` on the level `i` eventually differs from the point of `p'` on the level `i'`. On levels
carried by different cylinders they differ for every `ν` (`levelPoint_ne_of_fst_ne`). -/
theorem eventually_levelPoint_ne
    (hc : ∀ r (j j' : Fin (K r + 1)), j < j' → Tendsto (fun ν ↦ c r j' ν - c r j ν) atTop atTop)
    {i i' : Fin (B.k + 1)} (hii' : i ≠ i') (p p' : ℝ × ℝ) :
    ∀ᶠ ν in atTop, h.levelPoint i p ν ≠ h.levelPoint i' p' ν :=
  h.eventually_levelPoint_ne_of_tendsto hc hii' tendsto_const_nhds tendsto_const_nhds

/-- **The maps converge at the points of a level.** If `p` does not lie over a bubbling point of
the level `i` of `B`, that is `(p.1, Int.fract p.2) ∉ h.Z i`, then the maps of the `y ν` at the
points of `p` on the level `i` tend to the map of `B` at the point `p` of its cylinder `i`, which
is `B.cylinderMap i p` (`BubblingLimit.map_cylinderPoint`). The hypothesis holds when the image of
`p` in `ℝ × ℝ/ℤ` is not a point of attachment of the level (`ChainLimit.setOf_notMem_Z_subset`). -/
theorem tendsto_u_levelPoint {i : Fin (B.k + 1)} {p : ℝ × ℝ}
    (hp : (p.1, Int.fract p.2) ∉ h.Z i) :
    Tendsto (fun ν ↦ (y ν).u (h.levelPoint i p ν)) atTop
      (𝓝 (B.map (B.domain.cylinderPoint (Fin.cast (by rw [length_domain]) i) p))) := by
  rw [map_cylinderPoint]
  simp only [u_levelPoint]
  exact (h.isCylinderLevelLimit i).tendstoLocallyC1On.tendsto_apply p hp

/-- **The maps converge locally uniformly on a level.** After `e`, the maps
`p ↦ (y ν).u (h.levelPoint i p ν)` converge to `B.cylinderMap i` locally uniformly on the set of
`p` that do not lie over a bubbling point of the level `i` of `B`, that is
`(p.1, Int.fract p.2) ∉ h.Z i`. This set contains every `p` whose image in `ℝ × ℝ/ℤ` is not a
point of attachment of the level (`ChainLimit.setOf_notMem_Z_subset`). -/
theorem tendstoLocallyUniformlyOn_u_levelPoint (i : Fin (B.k + 1)) :
    TendstoLocallyUniformlyOn (fun ν p ↦ e ((y ν).u (h.levelPoint i p ν)))
      (fun p ↦ e (B.cylinderMap i p)) atTop {p : ℝ × ℝ | (p.1, Int.fract p.2) ∉ h.Z i} := by
  simp only [u_levelPoint]
  exact (h.isCylinderLevelLimit i).tendstoLocallyC1On.tendstoLocallyUniformlyOn_comp

/-- **The maps converge in the neck above the root of a tree at a bubbling point.** Let `z` be a
bubbling point of the level `i` of `B` and `p ν → z` points of the plane whose readings at the
root of the tree `h.T i z` tend to infinity in norm. Then, after `e`, the maps of the `y ν` at the
points of `p ν` on the level `i` tend to `e` of the root sphere of `h.T i z` at `∞`. -/
theorem tendsto_u_levelPoint_sphere_root (i : Fin (B.k + 1)) (z : h.Z i) {p : ℕ → ℝ × ℝ}
    (hp : Tendsto p atTop (𝓝 z.val))
    (hp' : Tendsto (fun ν ↦ ‖(h.T i z).levelCoord (h.T i z).root ν (p ν)‖) atTop atTop) :
    Tendsto (fun ν ↦ e ((y ν).u (h.levelPoint i (p ν) ν))) atTop
      (𝓝 (e ((h.T i z).sphere (h.T i z).root ∞))) := by
  simpa only [u_levelPoint] using h.tendsto_sphere_root_T i z hp hp'

/-- **The maps converge in the neck between two levels of a tree at a bubbling point.** Let `z` be
a bubbling point of the level `i` of `B`, let `b` be a child of the level `a` in the tree
`h.T i z`, and let `p ν` be points of the plane whose readings at `a` tend to the point
`(h.T i z).w b` at which `b` is found and whose readings at `b` tend to infinity in norm. Then,
after `e`, the maps of the `y ν` at the points of `p ν` on the level `i` tend to `e` of the sphere
of `a` at `(h.T i z).w b`, read in the complex coordinate. -/
theorem tendsto_u_levelPoint_sphere_of_parent_eq_some (i : Fin (B.k + 1)) (z : h.Z i)
    {a b : (h.T i z).ι} (hab : (h.T i z).parent b = some a) {p : ℕ → ℝ × ℝ}
    (hpa : Tendsto (fun ν ↦ (h.T i z).levelCoord a ν (p ν)) atTop (𝓝 ((h.T i z).w b)))
    (hpb : Tendsto (fun ν ↦ ‖(h.T i z).levelCoord b ν (p ν)‖) atTop atTop) :
    Tendsto (fun ν ↦ e ((y ν).u (h.levelPoint i (p ν) ν))) atTop
      (𝓝 (e ((h.T i z).sphere a (Complex.equivRealProdCLM.symm ((h.T i z).w b))))) := by
  simpa only [u_levelPoint] using h.tendsto_sphere_of_parent_eq_some_T i z hab hpa hpb

/-- **The point of attachment of a sphere component eventually differs from moving points.** Let
the shifts of the levels drift apart on each cylinder, and let `a` be a sphere component whose
level is carried by the same cylinder as the level `i` of `B`. Let `q ν → q₀` be points of the
plane such that, if `a` lies on the level `i`, its limit point `(s₀ a, t₀ a)` is not the image of
`q₀` in `ℝ × ℝ/ℤ`. Then eventually the point of attachment of the component `a` of `y ν` does not
have the coordinates `(c (lev i) ν + (q ν).1, (q ν).2)` of the point of `q ν` on the level `i`. -/
theorem eventually_cylinderCoord_attachmentPoint_ne_of_tendsto
    (hc : ∀ r (j j' : Fin (K r + 1)), j < j' → Tendsto (fun ν ↦ c r j' ν - c r j ν) atTop atTop)
    {i : Fin (B.k + 1)} {q : ℕ → ℝ × ℝ} {q₀ : ℝ × ℝ} (hq : Tendsto q atTop (𝓝 q₀))
    {a : Fin h.spheres.k} (hr : (h.lev (h.spheres.i a)).1 = (h.lev i).1)
    (hne : h.spheres.i a = i →
      (h.spheres.s₀ a, h.spheres.t₀ a) ≠ (q₀.1, (q₀.2 : AddCircle (1 : ℝ)))) :
    ∀ᶠ ν in atTop, OnePoint.cylinderCoord ((y ν).domain.attachmentPoint (h.spheres.f ν a)) ≠
      (c (h.lev i).1 (h.lev i).2 ν + (q ν).1, ((q ν).2 : AddCircle (1 : ℝ))) := by
  have hs := h.spheres.tendsto_attachmentPoint_fst a
  have hq₁ : Tendsto (fun ν ↦ (q ν).1) atTop (𝓝 q₀.1) := (continuous_fst.tendsto _).comp hq
  by_cases hi : h.spheres.i a = i
  · -- On the level `i`, the limit point of `a` is not that of the points `q ν`.
    replace hne := hne hi
    subst hi
    rcases not_and_or.1 (mt Prod.ext_iff.2 hne) with hne | hne
    · filter_upwards [hs.eventually_ne_of_ne hq₁ hne] with ν hν heq
      exact hν (by rw [heq]; ring)
    · have hq₂ : Tendsto (fun ν ↦ ((q ν).2 : AddCircle (1 : ℝ))) atTop
          (𝓝 (q₀.2 : AddCircle (1 : ℝ))) :=
        ((AddCircle.continuous_mk' 1).tendsto _).comp ((continuous_snd.tendsto _).comp hq)
      filter_upwards [(h.spheres.tendsto_attachmentPoint_snd a).eventually_ne_of_ne hq₂ hne]
        with ν hν heq
      exact hν (by rw [heq])
  · -- On another level of the same cylinder, the shifts of the two levels drift apart.
    filter_upwards [(tendsto_abs_sub_atTop_of_ne_of_fst_eq hc (h.lev.injective.ne hi)
      hr).eventually_gt_atTop (|q₀.1| + |h.spheres.s₀ a| + 2),
      Metric.tendsto_nhds.1 hs 1 one_pos, Metric.tendsto_nhds.1 hq₁ 1 one_pos]
      with ν hν hν' hν'' heq
    rw [heq, Real.dist_eq, abs_lt] at hν'
    rw [Real.dist_eq, abs_lt] at hν''
    rcases lt_abs.1 hν with hν | hν <;>
      linarith [le_abs_self q₀.1, neg_abs_le q₀.1, le_abs_self (h.spheres.s₀ a),
        neg_abs_le (h.spheres.s₀ a)]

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
      (c (h.lev i).1 (h.lev i).2 ν + p.1, (p.2 : AddCircle (1 : ℝ))) :=
  -- On the level `i`, the limit point of `a` is a point of attachment, unlike `(s, t)`.
  h.eventually_cylinderCoord_attachmentPoint_ne_of_tendsto hc (tendsto_const_nhds (x := p)) hr
    fun hi heq ↦ hp (heq ▸ hi ▸ mem_Z_of_p_eq_none hω hy h ha)

/-- **Moving points of a level that the roots avoid are eventually not nodes.** Let `q ν` be
points of the plane such that, for every root `a` of the forest of the limits of the sphere
components whose level is carried by the same cylinder as the level `i` of `B`, the point of
attachment of the component `a` of `y ν` eventually does not have the coordinates
`(c (lev i) ν + (q ν).1, (q ν).2)`. Then eventually the point of `q ν` on the level `i` is not a
node of the domain of `y ν`: a node on a cylinder is the point of attachment of a root. -/
theorem eventually_levelPoint_notMem_nodeSet_of_eventually_ne {i : Fin (B.k + 1)}
    {q : ℕ → ℝ × ℝ}
    (hq : ∀ a : Fin h.spheres.k, h.spheres.p a = none → (h.lev (h.spheres.i a)).1 = (h.lev i).1 →
      ∀ᶠ ν in atTop, OnePoint.cylinderCoord ((y ν).domain.attachmentPoint (h.spheres.f ν a)) ≠
        (c (h.lev i).1 (h.lev i).2 ν + (q ν).1, ((q ν).2 : AddCircle (1 : ℝ)))) :
    ∀ᶠ ν in atTop, (h.levelPoint i (q ν) ν : GluedCurve (y ν).domain.data) ∉
      nodeSet (y ν).domain.data := by
  -- The finitely many roots are eventually all attached elsewhere.
  have hall : ∀ᶠ ν in atTop, ∀ a : Fin h.spheres.k, h.spheres.p a = none →
      (h.lev (h.spheres.i a)).1 = (h.lev i).1 →
      OnePoint.cylinderCoord ((y ν).domain.attachmentPoint (h.spheres.f ν a)) ≠
        (c (h.lev i).1 (h.lev i).2 ν + (q ν).1, ((q ν).2 : AddCircle (1 : ℝ))) := by
    simpa only [eventually_all, eventually_imp_distrib_left] using hq
  -- A node at the point of `q ν` would be the point of attachment of a root.
  filter_upwards [hall] with ν hν hnode
  rw [levelPoint_def] at hnode
  obtain ⟨v, hv, hidx, hcoord⟩ :=
    (y ν).domain.exists_parent_eq_none_of_cylinderPoint_mem_nodeSet hnode
  obtain ⟨a, rfl⟩ := (h.spheres.f ν).surjective v
  rw [h.spheres.parent_eq, Option.map_eq_none_iff] at hv
  rw [h.spheres.attachedIndex_eq] at hidx
  exact hν a hv (Fin.cast_injective _ hidx) hcoord

/-- **Moving points of a level that avoid the lifts of the roots at their limit are eventually
not nodes.** Let the shifts of the levels drift apart on each cylinder, and let `q ν → q₀` be
points of the plane. Suppose that every root `a` on the level `i` whose limit point
`(s₀ a, t₀ a)` is the image of `q₀` in `ℝ × ℝ/ℤ` has points `Y ν → q₀` that give the shifted
coordinates of its point of attachment (`TrajectoryDomain.IsAttachmentLift`) and that eventually
differ from `q ν`. Then eventually the point of `q ν` on the level `i` is not a node of the
domain of `y ν`.

The roots attached at the image of `q₀` are told apart from the points `q ν` by their lifts
(`ChainLimit.eventually_levelPoint_ne_levelPoint_of_eventually_ne`); the other roots on the
cylinder are attached near other points or on other levels
(`ChainLimit.eventually_cylinderCoord_attachmentPoint_ne_of_tendsto`). -/
theorem eventually_levelPoint_notMem_nodeSet_of_tendsto
    (hc : ∀ r (j j' : Fin (K r + 1)), j < j' → Tendsto (fun ν ↦ c r j' ν - c r j ν) atTop atTop)
    {i : Fin (B.k + 1)} {q : ℕ → ℝ × ℝ} {q₀ : ℝ × ℝ} (hq : Tendsto q atTop (𝓝 q₀))
    (hroot : ∀ a : Fin h.spheres.k, h.spheres.p a = none → h.spheres.i a = i →
      (h.spheres.s₀ a, h.spheres.t₀ a) = (q₀.1, (q₀.2 : AddCircle (1 : ℝ))) →
      ∃ Y : ℕ → ℝ × ℝ, TrajectoryDomain.IsAttachmentLift (fun ν ↦ (y ν).domain)
        (fun ν ↦ h.spheres.f ν a) (fun ν ↦ c (h.lev i).1 (h.lev i).2 ν) q₀ Y ∧
        ∀ᶠ ν in atTop, Y ν ≠ q ν) :
    ∀ᶠ ν in atTop, (h.levelPoint i (q ν) ν : GluedCurve (y ν).domain.data) ∉
      nodeSet (y ν).domain.data := by
  refine h.eventually_levelPoint_notMem_nodeSet_of_eventually_ne fun a ha hr ↦ ?_
  by_cases hz : h.spheres.i a = i ∧
      (h.spheres.s₀ a, h.spheres.t₀ a) = (q₀.1, (q₀.2 : AddCircle (1 : ℝ)))
  · -- A root attached at the image of `q₀` is kept away from the points `q ν` by its lift.
    obtain ⟨Y, hY, hne⟩ := hroot a ha hz.1 hz.2
    filter_upwards [h.eventually_levelPoint_ne_levelPoint_of_eventually_ne (i := i) hY.tendsto hq
      hne] with ν hν heq
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 ((hY.cylinderCoord_eq ν).symm.trans heq)
    exact hν (h.levelPoint_eq_levelPoint_iff.2 ⟨add_left_cancel h₁, h₂⟩)
  · -- Any other root on the cylinder is attached away from the image of `q₀` or on another level.
    exact h.eventually_cylinderCoord_attachmentPoint_ne_of_tendsto hc hq hr
      fun hai hst ↦ hz ⟨hai, hst⟩

/-- **The points of a level are eventually not nodes.** Let `M` be compact, `ω` closed, every
`y ν` stable, and let the shifts of the levels drift apart on each cylinder. If the image of
`p = (s, t)` in `ℝ × ℝ/ℤ` is not a point of attachment of the level `i` of `B`, then eventually
the point of `p` on the level `i` is not a node of the domain of `y ν`. -/
theorem eventually_levelPoint_notMem_nodeSet [I.Boundaryless] [CompactSpace M] [T2Space M]
    (hω : ω.IsClosed) (hy : ∀ ν, (y ν).IsStable)
    (hc : ∀ r (j j' : Fin (K r + 1)), j < j' → Tendsto (fun ν ↦ c r j' ν - c r j ν) atTop atTop)
    {i : Fin (B.k + 1)} {p : ℝ × ℝ} (hp : (p.1, (p.2 : AddCircle (1 : ℝ))) ∉ B.Z i) :
    ∀ᶠ ν in atTop, (h.levelPoint i p ν : GluedCurve (y ν).domain.data) ∉
      nodeSet (y ν).domain.data :=
  h.eventually_levelPoint_notMem_nodeSet_of_eventually_ne (q := fun _ ↦ p) fun _ ha hr ↦
    h.eventually_cylinderCoord_attachmentPoint_ne hω hy hc hp ha hr

end SymplecticGeometry.Floer.BubblingLimit.ChainLimit

end
