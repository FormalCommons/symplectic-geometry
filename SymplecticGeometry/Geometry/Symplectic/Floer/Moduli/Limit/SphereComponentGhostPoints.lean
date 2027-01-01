/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Forest
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.ReadingsAndCentres
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostClusterTree
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereComponentTrees
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AffineChart
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereComponentPoints
import SymplecticGeometry.Topology.Separation.Hausdorff

/-!
# The points of the sphere components on the ghost levels

Let `S : SymplecticGeometry.Floer.Trajectory.SphereComponentLimits e δ y c τ` be the limits of the
sphere components of the trajectories `y ν`, with trees of levels `S.S d`. A ghost level of a
merged tree (`BubbleLevelTree.IsConstRescaledLevel`) is read through a source
`⟨d, s⟩ : Trajectory.MergedTreeSource S.S` and through centres `c ν` and scales `ε ν` of the
level, which that predicate gives only as existentials and which are therefore taken here as
arguments. A point `w` of the plane names, at step `ν`, the rescaled point `c ν + ε ν • w`, and
through it a point of the component `S.f ν d`, `S.ghostLevelPoint ⟨d, s⟩ c ε w ν`:

* for `s = none`, the rescaled point is read in the chart at `∞` and carried to the component by
  `S.g ν d`;
* for `s = some (c₀, Rd, q)`, the source carries only the readings `Rd c₀ ν` of the level `c₀`
  (`Trajectory.MergedTreeSource`), so the point of the Riemann sphere is a point of `ℂ` whose
  reading `Rd c₀ ν` is the rescaled point, chosen by `Function.invFunOn`, and carried to the
  component by `S.g ν d`.

For the readings of a `BubbleLevelTree.ReadingsAndCentres` of `S.S d`, such as those that
`SphereBubbleTreeLimit.IsLevelReadings` allows, the chosen point is explicit: at the root of
`S.S d` the reading is the affine chart, at the image `fA z i` of a level of a tree at a bubbling
point of the affine chart it is the level coordinate of the affine chart, and at an image
`fB z i` for the chart at `∞` the level coordinate of the chart at `∞`. So the point is the
rescaled point itself, its rescaling `levelRescale` at `i`, or the inverse of that rescaling,
which is the rescaling read in the chart at `∞`, as in `SphereComponentTreePoints.lean`, when it
is not `0`.

## Main results

* `SphereComponentLimits.ghostLevelPoint`: the point of a ghost level, with its unfolding lemmas
  `ghostLevelPoint_none` and `ghostLevelPoint_some`.
* `SphereComponentLimits.apply_symm_ghostLevelPoint_some`: for `s = some (c₀, Rd, q)`, the
  reading of the point is the rescaled point, whenever that is the reading of a point of `ℂ`.
* `SphereComponentLimits.ghostLevelPoint_some_eq`: the point for readings injective on `ℂ`.
* `SphereComponentLimits.ghostLevelPoint_some_root`, `ghostLevelPoint_some_fA`,
  `ghostLevelPoint_some_fB` and `ghostLevelPoint_some_fB_of_ne_zero`: the point for the readings
  of a `ReadingsAndCentres`.
* `SphereComponentLimits.tendsto_symm_ghostLevelPoint_none`,
  `tendsto_symm_ghostLevelPoint_some_root`, `tendsto_symm_ghostLevelPoint_some_fA` and
  `tendsto_symm_ghostLevelPoint_some_fB`: for centres and scales whose rescaled points
  `c ν + ε ν • w` tend to `p`, such as those of a constant level of a tree of rescaled differences
  (`BubbleLevelTree.IsRescalingTree`), the points of the ghost level, taken back to the Riemann
  sphere by `(S.g ν d).symm`, converge: to `p` read in the chart at `∞` for the source
  `⟨d, none⟩`, to `p` at the root of `S.S d`, and to the bubbling point, read in its chart, at a
  level of a tree at a bubbling point whose roots converge to it.
* `SphereComponentLimits.eventually_ghostLevelPoint_none_notMem_specialPoints`: for the source
  `⟨d, none⟩`, a ghost level of a tree of rescaled differences
  (`BubbleLevelTree.IsRescalingTree`), at a point that is not the place of a child of the level,
  eventually gives points that are not special points of `S.f ν d`, provided the nodes of
  `S.f ν d` that are not points of the tree, read in the chart at `∞`, do not tend to its limit.
* `SphereComponentLimits.eventually_ghostLevelPoint_some_notMem_specialPoints`: the same for a
  source `⟨d, some (c₀, Rd, q)⟩` with readings and centres `Rd`, `q` of `S.S d`, provided each
  node of `S.f ν d` toward a child, read by `Rd c₀ ν`, either approaches one of the points of
  the tree faster than the scales of the level, or has readings of which the limit of the tree is
  not a cluster point. The chosen point is then eventually a point of `ℂ`, and so not the node
  toward the parent, since the readings at every level of `S.S d` are eventually onto the plane
  (`SphereBubbleTreeLimit.IsLevelReadings.eventually_surjective`);
  `eventually_ghostLevelPoint_some_notMem_specialPoints_of_surjective` states it for any readings
  that are eventually onto the plane.
* `SphereComponentLimits.prodMk_val_f_ghostLevelPoint_ne_of_ne`: points of ghost levels on
  distinct components differ.
* `SphereComponentLimits.eventually_ghostLevelPoint_none_ne` and
  `eventually_ghostLevelPoint_some_ne`: on one component, for one tree of rescaled differences,
  the points of two constant levels at two points of the plane are eventually distinct, under the
  hypotheses of `BubbleLevelTree.IsRescalingTree.eventually_center_add_smul_ne`, since the
  rescaled points are (`BubbleLevelTree.IsRescalingTree.eventually_center_add_smul_ne_of_ne`)
  and the point
  determines its rescaled point (`ghostLevelPoint_none_eq_iff`, `ghostLevelPoint_some_eq_iff`,
  the latter where the readings are onto the plane);
  `eventually_ghostLevelPoint_some_ne_of_surjective` states it for any readings that are
  eventually onto the plane.
* `SphereComponentLimits.prodMk_val_f_ghostLevelPoint_ne_g_of_ne`: a point of a ghost level
  differs from every point of another component, in particular from the points of its root level.
* `SphereComponentLimits.eventually_prodMk_val_f_ghostLevelPoint_ne_g_of_tendsto`: points of a ghost
  level and points of a component are eventually distinct when their components differ or their
  limits on the Riemann sphere do.
* `SphereComponentLimits.eventually_prodMk_val_f_ghostLevelPoint_none_ne_coe`,
  `eventually_prodMk_val_f_ghostLevelPoint_some_root_ne_coe`,
  `eventually_prodMk_val_f_ghostLevelPoint_some_fA_ne_coe` and
  `eventually_prodMk_val_f_ghostLevelPoint_some_fB_ne_coe`: the points of a ghost level are
  eventually distinct from a point `S.g ν a' w'` of the root level of any component
  (`SphereComponentPoints.lean`); on the component of the ghost level, their limits on the
  Riemann sphere differ (`eventually_prodMk_val_f_ghostLevelPoint_ne_g_of_tendsto`). For
  a tree at a bubbling point, this follows from `w'` not being a bubbling point of the same chart
  of the limit of `a'`.
* `SphereComponentLimits.eventually_prodMk_val_f_ghostLevelPoint_ne_of_tendsto` and
  `eventually_ghostLevelPoint_ne_of_tendsto`: points of ghost levels whose points on the Riemann
  sphere tend to distinct limits are eventually distinct
  (`SphereComponentLimits.eventually_prodMk_val_f_g_ne_of_tendsto`).
* `SphereComponentLimits.eventually_ghostLevelPoint_none_ne_none`,
  `eventually_ghostLevelPoint_none_ne_some_root`, `eventually_ghostLevelPoint_none_ne_some_fA`,
  `eventually_ghostLevelPoint_none_ne_some_fB`,
  `eventually_ghostLevelPoint_some_root_ne_some_root`,
  `eventually_ghostLevelPoint_some_root_ne_some_fA`,
  `eventually_ghostLevelPoint_some_root_ne_some_fB`,
  `eventually_ghostLevelPoint_some_fA_ne_some_fA`, `eventually_ghostLevelPoint_some_fA_ne_some_fB`
  and `eventually_ghostLevelPoint_some_fB_ne_some_fB`: on one component, for each pair of the
  sources `⟨d, none⟩`, the root of `S.S d`, and the images of the levels of the trees at the
  bubbling points of the two charts, the points of two ghost levels whose rescaled points
  converge are eventually distinct where their limits on the Riemann sphere differ. The
  condition is stated through the limits `p`, `p'` of the rescaled points and the bubbling
  points, such as `p ≠ p'`, `p ≠ z` or `p * z ≠ 1` read in `ℂ`
  (`OnePoint.invChart_symm_eq_coe_iff`), and for two trees at bubbling points it follows from the
  bubbling points being distinct. `tendsto_symm_ghostLevelPoint_some_fB_of_mem` gives the limit at
  a level of a tree at a bubbling point of the chart at `∞` of `S.L d` without the hypothesis
  `z ≠ 0`, which holds there.
* `SphereComponentLimits.eventually_prodMk_val_f_ghostLevelPoint_none_ne_g_coe_levelRescale`,
  `eventually_prodMk_val_f_ghostLevelPoint_none_ne_g_invChart_symm_levelRescale` and their
  analogues for the sources `some_root`, `some_fA` and `some_fB`: the points of the ghost levels
  are eventually not the points of the trees at the bubbling points of either chart
  (`SphereComponentTreePoints.lean`), on another component or where the limits differ. Against a
  tree of the other chart, the limits of the ghost points from trees at bubbling points differ
  from those of the tree points by `SphereBubbleTreeLimit.coe_ne_invChart_symm_of_mem_bubblingZ`;
  otherwise the hypothesis is the inequality of the limits, read in the charts where they lie.
* `SphereComponentLimits.eventually_ghostLevelPoint_some_fA_ne_g_coe_levelRescale` and
  `eventually_ghostLevelPoint_some_fB_ne_g_invChart_symm_levelRescale`: on one component, the
  points of a ghost level from a level `i` of a tree at a bubbling point are eventually not the
  points of the same tree at a level `j`, in the same chart, where their limits on the Riemann
  sphere may agree. Both are points of that tree of levels: the readings at `i` of the first tend
  to the limit `p` of the rescaled points, those at `j` of the second are the point `w'` off the
  bubbling points of `j`, and the tree tells them apart
  (`SmoothTwoForm.BubbleTreeLevels.eventually_levelRescale_ne_of_tendsto`) when `p ≠ w'` for
  `i = j` and `p` is not the place of a child of `i` toward `j`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Chapter 5, the Möbius transformations attached to the components of a limit stable map.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Filter Topology TauCeti
open Complex (equivRealProdCLM)
open OnePoint (invChart affineChart)
open scoped Manifold OnePoint

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [NormedAddCommGroup F]

namespace SymplecticGeometry.Floer.Trajectory.SphereComponentLimits

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)} {e : M → F} {δ : ℝ}
  {y : ℕ → Trajectory σ γx γy β} {N : ℕ} {c : ∀ ν, Fin N → Fin ((y ν).domain.length + 1)}
  {τ : ℕ → Fin N → ℝ} (S : SphereComponentLimits e δ y c τ)

/-- **The point of a ghost level.** For a source `⟨d, s⟩` of the points of the merged trees of
the trees `S.S`, centres `c ν` and scales `ε ν` of a level, and a point `w` of the plane, the point
of the component `S.f ν d` at step `ν` named by the rescaled point `c ν + ε ν • w`: through
`S.g ν d`, the point of the Riemann sphere that the rescaled point is in the chart at `∞` if
`s = none`, and, if `s = some (c₀, Rd, q)`, a point of `ℂ` whose reading `Rd c₀ ν` is the
rescaled point when there is one, chosen by `Function.invFunOn` on the points of `ℂ`.

The choice for `s = some (c₀, Rd, q)` never takes `∞` when a point of `ℂ` has the same reading.
So for the readings of a `BubbleLevelTree.ReadingsAndCentres` at an image `fB z i` of a level of a
tree at a bubbling point of the chart at `∞`, where the reading sends `↑0` and `∞` to the same
point, at a step at which the rescaling at `i` of the rescaled point is `0` the point is `↑0`, not
the node `∞` (`ghostLevelPoint_some_fB`). -/
noncomputable def ghostLevelPoint (s : MergedTreeSource S.S) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ)
    (w : ℝ × ℝ) (ν : ℕ) : OnePoint ℂ :=
  S.g ν s.1 (s.2.elim (invChart.symm (equivRealProdCLM.symm (c ν + ε ν • w))) fun r ↦
    Function.invFunOn (r.2.1 r.1 ν) (Set.range ((↑) : ℂ → OnePoint ℂ)) (c ν + ε ν • w))

theorem ghostLevelPoint_def (s : MergedTreeSource S.S) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ)
    (w : ℝ × ℝ) (ν : ℕ) :
    S.ghostLevelPoint s c ε w ν =
      S.g ν s.1 (s.2.elim (invChart.symm (equivRealProdCLM.symm (c ν + ε ν • w))) fun r ↦
        Function.invFunOn (r.2.1 r.1 ν) (Set.range ((↑) : ℂ → OnePoint ℂ)) (c ν + ε ν • w)) :=
  (rfl)

/-- For the source `⟨d, none⟩`, the point of a ghost level is the rescaled point `c ν + ε ν • w`,
read in the chart at `∞` and carried to `S.f ν d` by `S.g ν d`. -/
@[simp]
theorem ghostLevelPoint_none (d : Fin S.k) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ) (ν : ℕ) :
    S.ghostLevelPoint ⟨d, none⟩ c ε w ν =
      S.g ν d (invChart.symm (equivRealProdCLM.symm (c ν + ε ν • w))) :=
  (rfl)

/-- For the source `⟨d, some (c₀, Rd, q)⟩`, the point of a ghost level is `S.g ν d` of the point
that `Function.invFunOn` picks on the points of `ℂ` for the reading `Rd c₀ ν` at the rescaled
point `c ν + ε ν • w`. -/
@[simp]
theorem ghostLevelPoint_some (d : Fin S.k) (c₀ : (S.S d).ι)
    (Rd : (S.S d).ι → ℕ → OnePoint ℂ → ℝ × ℝ) (q : (S.S d).ι → ℕ → ℝ × ℝ) (c : ℕ → ℝ × ℝ)
    (ε : ℕ → ℝ) (w : ℝ × ℝ) (ν : ℕ) :
    S.ghostLevelPoint ⟨d, some (c₀, Rd, q)⟩ c ε w ν =
      S.g ν d (Function.invFunOn (Rd c₀ ν) (Set.range ((↑) : ℂ → OnePoint ℂ)) (c ν + ε ν • w)) :=
  (rfl)

/-- **The reading of the point of a ghost level.** For the source `⟨d, some (c₀, Rd, q)⟩`, if the
rescaled point `c ν + ε ν • w` is the reading `Rd c₀ ν` of some point of `ℂ`, then it is the
reading of the point of the ghost level, taken back to the Riemann sphere by `(S.g ν d).symm`. -/
theorem apply_symm_ghostLevelPoint_some {d : Fin S.k} {c₀ : (S.S d).ι}
    {Rd : (S.S d).ι → ℕ → OnePoint ℂ → ℝ × ℝ} (q : (S.S d).ι → ℕ → ℝ × ℝ) {c : ℕ → ℝ × ℝ}
    {ε : ℕ → ℝ} {w : ℝ × ℝ} {ν : ℕ} (h : ∃ y : ℂ, Rd c₀ ν y = c ν + ε ν • w) :
    Rd c₀ ν ((S.g ν d).symm (S.ghostLevelPoint ⟨d, some (c₀, Rd, q)⟩ c ε w ν)) =
      c ν + ε ν • w := by
  obtain ⟨y, hy⟩ := h
  rw [ghostLevelPoint_some, Diffeomorph.symm_apply_apply]
  exact Function.invFunOn_eq ⟨y, Set.mem_range_self y, hy⟩

/-- **The point of a ghost level for readings injective on `ℂ`.** For the source
`⟨d, some (c₀, Rd, q)⟩`, if the reading `Rd c₀ ν` is injective on the points of `ℂ` and sends
`x : ℂ` to the rescaled point `c ν + ε ν • w`, then the point of the ghost level is `S.g ν d x`,
whatever the reading of `∞` is. -/
theorem ghostLevelPoint_some_eq {d : Fin S.k} {c₀ : (S.S d).ι}
    {Rd : (S.S d).ι → ℕ → OnePoint ℂ → ℝ × ℝ} (q : (S.S d).ι → ℕ → ℝ × ℝ) {c : ℕ → ℝ × ℝ}
    {ε : ℕ → ℝ} {w : ℝ × ℝ} {ν : ℕ} (hinj : Function.Injective fun x : ℂ ↦ Rd c₀ ν x) {x : ℂ}
    (h : Rd c₀ ν x = c ν + ε ν • w) :
    S.ghostLevelPoint ⟨d, some (c₀, Rd, q)⟩ c ε w ν = S.g ν d x := by
  rw [ghostLevelPoint_some, ← h, hinj.injOn_range.leftInvOn_invFunOn (Set.mem_range_self x)]

/-! ### The points of the ghost levels for readings and centres -/

variable {A B : Type*} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}
  {uA uB : ℕ → ℝ × ℝ → M} {zA : A → ℝ × ℝ} {zB : B → ℝ × ℝ}
  {PA : A → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {PB : B → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
  {s₀A : A → ℕ → ℝ × ℝ} {ε₀A : A → ℕ → ℝ} {s₀B : B → ℕ → ℝ × ℝ} {ε₀B : B → ℕ → ℝ}
  {mA : A → ℝ} {mB : B → ℝ} {d : Fin S.k}
  {SA : (z : A) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uA (PA z) (s₀A z) (ε₀A z) (zA z)
    (mA z)}
  {fA : ∀ z, (SA z).ι → (S.S d).ι}
  {SB : (z : B) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uB (PB z) (s₀B z) (ε₀B z) (zB z)
    (mB z)}
  {fB : ∀ z, (SB z).ι → (S.S d).ι}

/-- **The point of a ghost level at the root.** For readings `D.R` of a
`BubbleLevelTree.ReadingsAndCentres` of the tree `S.S d`, such as those that
`SphereBubbleTreeLimit.IsLevelReadings` allows, and the source at the root of `S.S d`, the point
of a ghost level is the rescaled point `c ν + ε ν • w` itself, as a point of `ℂ`, carried to
`S.f ν d` by `S.g ν d`: the reading at the root is the affine chart. -/
theorem ghostLevelPoint_some_root (D : (S.S d).ReadingsAndCentres SA fA SB fB)
    (q : (S.S d).ι → ℕ → ℝ × ℝ) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ) (ν : ℕ) :
    S.ghostLevelPoint ⟨d, some ((S.S d).root, D.R, q)⟩ c ε w ν =
      S.g ν d (equivRealProdCLM.symm (c ν + ε ν • w)) := by
  refine S.ghostLevelPoint_some_eq q (fun z z' h ↦ ?_) ?_
  · simp only [D.R_root, OnePoint.affineChart_coe] at h
    exact equivRealProdCLM.injective h
  · rw [D.R_root, OnePoint.affineChart_coe, ContinuousLinearEquiv.apply_symm_apply]

/-- **The point of a ghost level at a level of a tree at a bubbling point of the affine chart.**
For readings `D.R` of a `BubbleLevelTree.ReadingsAndCentres` of the tree `S.S d`, and the source
at the image `fA z i` of a level `i` of the tree `SA z`, at a step `ν` at which the composed scale
of `i` is not zero, the point of a ghost level is the rescaling at `i`
(`SmoothTwoForm.BubbleTreeLevels.levelRescale`) of the rescaled point `c ν + ε ν • w`, as a point
of `ℂ`, carried to `S.f ν d` by `S.g ν d`. -/
theorem ghostLevelPoint_some_fA (D : (S.S d).ReadingsAndCentres SA fA SB fB)
    (q : (S.S d).ι → ℕ → ℝ × ℝ) (z : A) (i : (SA z).ι) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ)
    {ν : ℕ} (hn : (SA z).ε i ν * (SA z).ε' i ν ≠ 0) :
    S.ghostLevelPoint ⟨d, some (fA z i, D.R, q)⟩ c ε w ν =
      S.g ν d (equivRealProdCLM.symm ((SA z).levelRescale i ν (c ν + ε ν • w))) := by
  refine S.ghostLevelPoint_some_eq q (fun x x' h ↦ ?_) ?_
  · simp only [D.R_fA, OnePoint.affineChart_coe] at h
    exact equivRealProdCLM.injective ((SA z).levelCoord_injective hn h)
  · rw [D.R_fA, OnePoint.affineChart_coe, ContinuousLinearEquiv.apply_symm_apply,
      (SA z).levelCoord_levelRescale hn]

/-- **The point of a ghost level at a level of a tree at a bubbling point of the chart at `∞`.**
For readings `D.R` of a `BubbleLevelTree.ReadingsAndCentres` of the tree `S.S d`, and the source
at the image `fB z i` of a level `i` of the tree `SB z`, at a step `ν` at which the composed scale
of `i` is not zero, the point of a ghost level is the inverse in `ℂ` of the rescaling at `i` of
the rescaled point `c ν + ε ν • w`, carried to `S.f ν d` by `S.g ν d`. Where that rescaling is
`0`, this is the point `↑0`, with the convention `0⁻¹ = 0`, and not the node `∞`. -/
theorem ghostLevelPoint_some_fB (D : (S.S d).ReadingsAndCentres SA fA SB fB)
    (q : (S.S d).ι → ℕ → ℝ × ℝ) (z : B) (i : (SB z).ι) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ)
    {ν : ℕ} (hn : (SB z).ε i ν * (SB z).ε' i ν ≠ 0) :
    S.ghostLevelPoint ⟨d, some (fB z i, D.R, q)⟩ c ε w ν =
      S.g ν d ↑(equivRealProdCLM.symm ((SB z).levelRescale i ν (c ν + ε ν • w)))⁻¹ := by
  refine S.ghostLevelPoint_some_eq q (fun x x' h ↦ ?_) ?_
  · simp only [D.R_fB, OnePoint.invChart_coe] at h
    exact inv_injective (equivRealProdCLM.injective ((SB z).levelCoord_injective hn h))
  · rw [D.R_fB, OnePoint.invChart_coe, inv_inv, ContinuousLinearEquiv.apply_symm_apply,
      (SB z).levelCoord_levelRescale hn]

/-- **The point of a ghost level at a level of a tree at a bubbling point of the chart at `∞`,
read in that chart.** For readings `D.R` of a `BubbleLevelTree.ReadingsAndCentres` of the tree
`S.S d`, and the source at the image `fB z i` of a level `i` of the tree `SB z`, at a step `ν` at
which the composed scale of `i` is not zero and the rescaling at `i` of the rescaled point
`c ν + ε ν • w` is not `0`, the point of a ghost level is that rescaling read in the chart at `∞`,
carried to `S.f ν d` by `S.g ν d`. -/
theorem ghostLevelPoint_some_fB_of_ne_zero (D : (S.S d).ReadingsAndCentres SA fA SB fB)
    (q : (S.S d).ι → ℕ → ℝ × ℝ) (z : B) (i : (SB z).ι) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ)
    {ν : ℕ} (hn : (SB z).ε i ν * (SB z).ε' i ν ≠ 0)
    (h0 : (SB z).levelRescale i ν (c ν + ε ν • w) ≠ 0) :
    S.ghostLevelPoint ⟨d, some (fB z i, D.R, q)⟩ c ε w ν =
      S.g ν d
        (invChart.symm (equivRealProdCLM.symm ((SB z).levelRescale i ν (c ν + ε ν • w)))) := by
  have h0' : equivRealProdCLM.symm ((SB z).levelRescale i ν (c ν + ε ν • w)) ≠ 0 :=
    (map_ne_zero_iff _ equivRealProdCLM.symm.injective).2 h0
  rw [OnePoint.invChart_symm_of_ne_zero h0', S.ghostLevelPoint_some_fB D q z i c ε w hn]

/-! ### The limits of the points of a ghost level on the Riemann sphere -/

/-- **The limit of the points of a ghost level from the children of a component.** For centres
`c ν`, scales `ε ν` and a point `w` of the plane such that the rescaled points `c ν + ε ν • w`
tend to `p`, the points of the ghost level at `w` for the source `⟨d, none⟩`, taken back to the
Riemann sphere by `(S.g ν d).symm`, tend to `p` read in the chart at `∞`. For a constant level of
a tree of rescaled differences, the hypothesis is
`BubbleLevelTree.IsRescalingTree.tendsto_center_add_smul`. -/
theorem tendsto_symm_ghostLevelPoint_none (d : Fin S.k) {c : ℕ → ℝ × ℝ} {ε : ℕ → ℝ}
    {w p : ℝ × ℝ} (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p)) :
    Tendsto (fun ν ↦ (S.g ν d).symm (S.ghostLevelPoint ⟨d, none⟩ c ε w ν)) atTop
      (𝓝 (invChart.symm (equivRealProdCLM.symm p))) := by
  simp only [ghostLevelPoint_none, Diffeomorph.symm_apply_apply]
  exact OnePoint.tendsto_invChart_symm_equivRealProdCLM_symm h

/-- **The limit of the points of a ghost level from the root of a component's tree.** For
readings `D.R` of a `BubbleLevelTree.ReadingsAndCentres` of the tree `S.S d`, and centres `c ν`,
scales `ε ν` and a point `w` of the plane such that the rescaled points `c ν + ε ν • w` tend to
`p`, the points of the ghost level at `w` for the source at the root of `S.S d`, taken back to the
Riemann sphere by `(S.g ν d).symm`, tend to `p` as a point of `ℂ` (`ghostLevelPoint_some_root`). -/
theorem tendsto_symm_ghostLevelPoint_some_root (D : (S.S d).ReadingsAndCentres SA fA SB fB)
    (q : (S.S d).ι → ℕ → ℝ × ℝ) {c : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w p : ℝ × ℝ}
    (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p)) :
    Tendsto (fun ν ↦ (S.g ν d).symm
        (S.ghostLevelPoint ⟨d, some ((S.S d).root, D.R, q)⟩ c ε w ν)) atTop
      (𝓝 ↑(equivRealProdCLM.symm p)) := by
  simp only [ghostLevelPoint_some_root, Diffeomorph.symm_apply_apply]
  exact OnePoint.tendsto_coe_equivRealProdCLM_symm h

/-- **The limit of the points of a ghost level from a tree at a bubbling point of the affine
chart.** Let `D` be readings and centres of the tree `S.S d` whose trees `TA z` at the bubbling
points of the affine chart have roots converging to `zA z` (`SymplecticGeometry.IsConvergentRoot`),
as for `SphereBubbleTreeLimit.IsLevelReadings`. For every level `i` of `TA z`, and centres `c ν`,
scales `ε ν` and a point `w` of the plane such that the rescaled points `c ν + ε ν • w` converge,
the points of the ghost level at `w` for the source at `gA z i`, taken back to the Riemann sphere
by `(S.g ν d).symm`, tend to `zA z` as a point of `ℂ`: they are eventually the rescalings at `i`
of the rescaled points (`ghostLevelPoint_some_fA`), which tend to `zA z`
(`SmoothTwoForm.BubbleTreeLevels.tendsto_levelRescale_of_isConvergentRoot_of_tendsto`). -/
theorem tendsto_symm_ghostLevelPoint_some_fA
    {TA : (z : A) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uA (IsConvergentRoot (zA z))
      (s₀A z) (ε₀A z) (zA z) (mA z)} {gA : ∀ z, (TA z).ι → (S.S d).ι}
    (D : (S.S d).ReadingsAndCentres TA gA SB fB) (q : (S.S d).ι → ℕ → ℝ × ℝ) (z : A)
    (i : (TA z).ι) {c : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w p : ℝ × ℝ}
    (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p)) :
    Tendsto (fun ν ↦ (S.g ν d).symm
        (S.ghostLevelPoint ⟨d, some (gA z i, D.R, q)⟩ c ε w ν)) atTop
      (𝓝 ↑(equivRealProdCLM.symm (zA z))) := by
  refine (OnePoint.tendsto_coe_equivRealProdCLM_symm
    ((TA z).tendsto_levelRescale_of_isConvergentRoot_of_tendsto i h)).congr' ?_
  filter_upwards [(TA z).eventually_ε_mul_ε'_ne_zero
    ((TA z).eventually_ε_ne_zero_of_isConvergentRoot i)] with ν hν
  simp only [S.ghostLevelPoint_some_fA D q z i c ε w hν, Diffeomorph.symm_apply_apply]

/-- **The limit of the points of a ghost level from a tree at a bubbling point of the chart at
`∞`.** Let `D` be readings and centres of the tree `S.S d` whose trees `TB z` at the bubbling
points of the chart at `∞` have roots converging to `zB z` (`SymplecticGeometry.IsConvergentRoot`),
and suppose `zB z ≠ 0`. Both hold for `SphereBubbleTreeLimit.IsLevelReadings`, where `zB z` is a
bubbling point of the chart at `∞` of `S.L d`, which is not `0`
(`SphereBubbleTreeLimit.equivRealProdCLM_symm_ne_zero_of_mem_atInfty_bubblingZ` and
`SphereComponentLimits.zero_notMem_atInfty_Z`). For every level `i` of `TB z`, and centres `c ν`,
scales `ε ν` and a point `w` of the plane such that the rescaled points `c ν + ε ν • w` converge,
the points of the ghost level at `w` for the source at `gB z i`, taken back to the Riemann sphere
by `(S.g ν d).symm`, tend to `zB z` read in the chart at `∞`: the rescalings at `i` of the
rescaled points tend to `zB z`
(`SmoothTwoForm.BubbleTreeLevels.tendsto_levelRescale_of_isConvergentRoot_of_tendsto`), so they
are eventually not `0`, and then the points are these rescalings read in that chart
(`ghostLevelPoint_some_fB_of_ne_zero`). -/
theorem tendsto_symm_ghostLevelPoint_some_fB
    {TB : (z : B) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uB (IsConvergentRoot (zB z))
      (s₀B z) (ε₀B z) (zB z) (mB z)} {gB : ∀ z, (TB z).ι → (S.S d).ι}
    (D : (S.S d).ReadingsAndCentres SA fA TB gB) (q : (S.S d).ι → ℕ → ℝ × ℝ) (z : B)
    (hz : zB z ≠ 0) (i : (TB z).ι) {c : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w p : ℝ × ℝ}
    (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p)) :
    Tendsto (fun ν ↦ (S.g ν d).symm
        (S.ghostLevelPoint ⟨d, some (gB z i, D.R, q)⟩ c ε w ν)) atTop
      (𝓝 (invChart.symm (equivRealProdCLM.symm (zB z)))) := by
  have hlim := (TB z).tendsto_levelRescale_of_isConvergentRoot_of_tendsto i h
  refine (OnePoint.tendsto_invChart_symm_equivRealProdCLM_symm hlim).congr' ?_
  filter_upwards [(TB z).eventually_ε_mul_ε'_ne_zero
    ((TB z).eventually_ε_ne_zero_of_isConvergentRoot i), hlim.eventually_ne hz] with ν hν h0
  simp only [S.ghostLevelPoint_some_fB_of_ne_zero D q z i c ε w hν h0,
    Diffeomorph.symm_apply_apply]

/-! ### The points of a ghost level from the children of a component avoid its special points -/

/-- **The points of a ghost level from the children of a component are eventually not special
points.** Let `Q` be a tree of rescaled differences (`BubbleLevelTree.IsRescalingTree`, along the
whole sequence) of points `zQ i` of the plane, tending to `wQ`, such as the points of the merged
tree of a component from the source `⟨d, none⟩` (`Trajectory.IsMergedTreePoint`), let `x` be a
constant level of `Q`, and `w` a point of the plane that is the place `Q.w b` of no child `b` of
`x`. Suppose that

* if the constant sequence `0` is none of the `zQ i`, then `wQ ≠ 0`;
* for every child `b` of `d` whose node on `S.f ν d`, read through `S.g ν d` in the chart at `∞`,
  is none of the `zQ i`, those nodes, read through `S.g ν d`, do not tend to the point
  `invChart.symm wQ`.

Together, these two hypotheses say that the cluster rescaled by `Q` contains every special point
of `S.f ν d` whose reading in the chart at `∞` tends to the limit `wQ` of the cluster, as in the
construction of a bubble tree in [McDuffSalamon2012], Chapter 5, where a ghost component is put in
at a point where special points come together, and rescales all of them.

Then eventually the point of the ghost level at `w`, for the centres and scales of `x`, is not a
special point of `S.f ν d`. -/
theorem eventually_ghostLevelPoint_none_notMem_specialPoints {d : Fin S.k} {s : Type*}
    {w₀ wQ : ℝ × ℝ} {Q : BubbleLevelTree w₀} {zQ : s → ℕ → ℝ × ℝ} {eQ : s ↪ Q.ι}
    {cQ : Q.ι → ℕ → ℝ × ℝ} {εQ : Q.ι → ℕ → ℝ} (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ)
    {x : Q.ι} (hx : x ∉ Set.range eQ) {w : ℝ × ℝ} (hw : ∀ b, Q.parent b = some x → Q.w b ≠ w)
    (h0 : (∀ i, zQ i ≠ fun _ ↦ 0) → wQ ≠ 0)
    (hch : ∀ b : {b // S.p b = some d},
      (∀ i, zQ i ≠ fun ν ↦ equivRealProdCLM (invChart ((S.g ν d).symm
        ((y ν).domain.flagPointToward (S.f ν d) (S.f ν b.val))))) →
      ¬ Tendsto (fun ν ↦ (S.g ν d).symm ((y ν).domain.flagPointToward (S.f ν d) (S.f ν b.val)))
        atTop (𝓝 (invChart.symm (equivRealProdCLM.symm wQ)))) :
    ∀ᶠ ν in atTop, S.ghostLevelPoint ⟨d, none⟩ (cQ x) (εQ x) w ν ∉
      (y ν).domain.marking.specialPoints (S.f ν d) := by
  -- The rescaled points tend to `wQ`, and eventually differ from each `zQ i`.
  have hX : Tendsto (fun ν ↦ cQ x ν + εQ x ν • w) atTop (𝓝 wQ) :=
    hQ.tendsto_center_add_smul hx tendsto_const_nhds
  have hsep (i : s) : ∀ᶠ ν in atTop, cQ x ν + εQ x ν • w ≠ zQ i ν :=
    hQ.eventually_center_add_smul_ne_apply hx tendsto_const_nhds hw i
  simp only [ghostLevelPoint_none]
  refine S.eventually_g_notMem_specialPoints ?_ fun b ↦ ?_
  · -- The node toward the parent reads `0` in the chart at `∞`. If `0` is one of the `zQ i`,
    -- `hsep` separates it from our points; otherwise `h0` gives `wQ ≠ 0`, the limit of our points.
    have hne : ∀ᶠ ν in atTop, cQ x ν + εQ x ν • w ≠ 0 := by
      by_cases hz : ∃ i, zQ i = fun _ ↦ 0
      · obtain ⟨i, hi⟩ := hz
        simpa only [hi] using hsep i
      · push Not at hz
        exact hX.eventually_ne (h0 hz)
    filter_upwards [hne] with ν hν
    exact (S.g_invChart_symm_ne_flagPoint_parentDart_iff ν d).2
      ((map_ne_zero_iff _ equivRealProdCLM.symm.injective).2 hν)
  · -- The nodes toward the child `b`, read through `S.g ν d`.
    let r ν := (S.g ν d).symm ((y ν).domain.flagPointToward (S.f ν d) (S.f ν b.val))
    by_cases hz : ∃ i, zQ i = fun ν ↦ equivRealProdCLM (invChart (r ν))
    · -- The node is one of the `zQ i`, so `hsep` (from
      -- `BubbleLevelTree.IsRescalingTree.eventually_center_add_smul_ne_apply`) separates it.
      obtain ⟨i, hi⟩ := hz
      filter_upwards [hsep i] with ν hν e
      refine hν ?_
      simp only [hi, r]
      rw [e, OnePoint.invChart_invChart_symm,
        ContinuousLinearEquiv.apply_symm_apply]
    · -- The node converges (`BubbleLevelTree.IsChildPlace.exists_tendsto`, through
      -- `SphereComponentLimits.isChildPlacement`), and by `hch` its limit is not the limit
      -- `invChart.symm wQ` of our points (`IsRescalingTree.tendsto_center_add_smul`).
      push Not at hz
      obtain ⟨_, _, _, _, -, -, hC⟩ :=
        SphereBubbleTreeLimit.isChildPlacement_iff.1 (S.isChildPlacement d)
      obtain ⟨l, hl⟩ := (hC b).exists_tendsto
      have hl' : Tendsto r atTop (𝓝 l) := hl
      have hp : Tendsto (fun ν ↦ invChart.symm (equivRealProdCLM.symm (cQ x ν + εQ x ν • w)))
          atTop (𝓝 (invChart.symm (equivRealProdCLM.symm wQ))) :=
        OnePoint.tendsto_invChart_symm_equivRealProdCLM_symm hX
      exact hl'.eventually_ne_of_ne hp fun e ↦ hch b hz (e ▸ hl')

/-! ### The points of a ghost level from a level of a component's tree avoid its special points -/

/-- **The points of a ghost level from a level of a component's tree are eventually not special
points, for readings onto the plane.** Let `Q` be a tree of rescaled differences
(`BubbleLevelTree.IsRescalingTree`, along the whole sequence) of points `zQ i` of the plane,
tending to `wQ`, such as the points of the merged tree of a component from the source
`⟨d, some (c₀, Rd, q)⟩` (`Trajectory.IsMergedTreePoint`), let `x` be a constant level of `Q`, and
`w` a point of the plane that is the place `Q.w b` of no child `b` of `x`. Suppose that

* eventually every point of the plane is the reading `Rd c₀ ν` of a point of `ℂ`;
* for every child `b` of `d` whose node on `S.f ν d`, read through `S.g ν d` and then by
  `Rd c₀ ν`, is close to none of the `zQ i` at the scale of `x`, that is, its difference with
  `zQ i ν` divided by `εQ x ν` tends to `0` for no `i`, the limit `wQ` of the cluster is not a
  cluster point of these readings.

In the construction of a bubble tree in [McDuffSalamon2012], Chapter 5, a ghost component
rescales the special points that come together at its point; a node that lies on a finer bubble
at one of the `zQ i` belongs to that bubble, and it is the first alternative of the second
hypothesis that covers it: its reading approaches `zQ i` faster than the scale of `x`. The
second hypothesis is not derived here from the trees that carry `Q`.

Then eventually the point of the ghost level at `w`, for the centres and scales of `x`, is not a
special point of `S.f ν d`. -/
theorem eventually_ghostLevelPoint_some_notMem_specialPoints_of_surjective {d : Fin S.k}
    {c₀ : (S.S d).ι} {Rd : (S.S d).ι → ℕ → OnePoint ℂ → ℝ × ℝ} (q : (S.S d).ι → ℕ → ℝ × ℝ)
    {s : Type*} {w₀ wQ : ℝ × ℝ} {Q : BubbleLevelTree w₀} {zQ : s → ℕ → ℝ × ℝ} {eQ : s ↪ Q.ι}
    {cQ : Q.ι → ℕ → ℝ × ℝ} {εQ : Q.ι → ℕ → ℝ} (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ)
    {x : Q.ι} (hx : x ∉ Set.range eQ) {w : ℝ × ℝ} (hw : ∀ b, Q.parent b = some x → Q.w b ≠ w)
    (hsurj : ∀ᶠ ν in atTop, Function.Surjective fun y : ℂ ↦ Rd c₀ ν y)
    (hch : ∀ b : {b // S.p b = some d},
      (∀ i, ¬Tendsto (fun ν ↦ (εQ x ν)⁻¹ • (Rd c₀ ν ((S.g ν d).symm
        ((y ν).domain.flagPointToward (S.f ν d) (S.f ν b.val))) - zQ i ν)) atTop (𝓝 0)) →
      ¬ MapClusterPt wQ atTop fun ν ↦
        Rd c₀ ν ((S.g ν d).symm ((y ν).domain.flagPointToward (S.f ν d) (S.f ν b.val)))) :
    ∀ᶠ ν in atTop, S.ghostLevelPoint ⟨d, some (c₀, Rd, q)⟩ (cQ x) (εQ x) w ν ∉
      (y ν).domain.marking.specialPoints (S.f ν d) := by
  -- The rescaled points tend to `wQ`.
  have hX : Tendsto (fun ν ↦ cQ x ν + εQ x ν • w) atTop (𝓝 wQ) :=
    hQ.tendsto_center_add_smul hx tendsto_const_nhds
  -- Eventually the chosen point is a point of `ℂ` whose reading is the rescaled point.
  have hp : ∀ᶠ ν in atTop,
      Function.invFunOn (Rd c₀ ν) (Set.range ((↑) : ℂ → OnePoint ℂ)) (cQ x ν + εQ x ν • w) ∈
          Set.range ((↑) : ℂ → OnePoint ℂ) ∧
        Rd c₀ ν (Function.invFunOn (Rd c₀ ν) (Set.range ((↑) : ℂ → OnePoint ℂ))
          (cQ x ν + εQ x ν • w)) = cQ x ν + εQ x ν • w :=
    hsurj.mono fun ν h ↦ by
      obtain ⟨t, ht⟩ := h (cQ x ν + εQ x ν • w)
      exact Function.invFunOn_pos ⟨_, Set.mem_range_self t, ht⟩
  simp only [ghostLevelPoint_some]
  refine S.eventually_g_notMem_specialPoints ?_ fun b ↦ ?_
  · -- A point of `ℂ` is never the node toward the parent, which is `∞`.
    filter_upwards [hp] with ν hν
    obtain ⟨t, ht⟩ := hν.1
    rw [← ht]
    exact S.g_coe_ne_flagPoint_parentDart ν d t
  · -- The reading of the node toward the child `b` eventually differs from the rescaled point.
    let r ν := Rd c₀ ν ((S.g ν d).symm ((y ν).domain.flagPointToward (S.f ν d) (S.f ν b.val)))
    have hne : ∀ᶠ ν in atTop, r ν ≠ cQ x ν + εQ x ν • w := by
      by_cases hz : ∃ i, Tendsto (fun ν ↦ (εQ x ν)⁻¹ • (r ν - zQ i ν)) atTop (𝓝 0)
      · -- The reading is absorbed by a point `zQ i` at the scale of `x`: were it the rescaled
        -- point, `zQ i` would be the rescaled point at `w` moved by a vanishing amount, which
        -- `BubbleLevelTree.IsRescalingTree.eventually_center_add_smul_ne_apply` excludes.
        obtain ⟨i, hi⟩ := hz
        have hw' : Tendsto (fun ν ↦ w - (εQ x ν)⁻¹ • (r ν - zQ i ν)) atTop (𝓝 w) := by
          simpa using tendsto_const_nhds.sub hi
        filter_upwards [hQ.eventually_center_add_smul_ne_apply hx hw' hw i] with ν hν e
        refine hν ?_
        have hε : εQ x ν ≠ 0 := (hQ.scale_pos hx ν).ne'
        simp only [id, smul_sub, smul_inv_smul₀ hε, e]
        abel
      · -- Otherwise `wQ`, the limit of the rescaled points, is not a cluster point of it.
        push Not at hz
        have h := hch b hz
        rw [mapClusterPt_iff_frequently] at h
        push Not at h
        obtain ⟨U, hU, hr⟩ : ∃ U ∈ 𝓝 wQ, ∀ᶠ ν in atTop, r ν ∉ U := h
        filter_upwards [hr, hX hU] with ν h₁ h₂ e
        exact h₁ (e ▸ h₂)
    filter_upwards [hne, hp] with ν h₁ h₂ e
    exact h₁ (by simp only [r, e, h₂.2])

/-- **The points of a ghost level from a level of a component's tree are eventually not special
points.** Let `Q` be a tree of rescaled differences (`BubbleLevelTree.IsRescalingTree`, along the
whole sequence) of points `zQ i` of the plane, tending to `wQ`, such as the points of the merged
tree of a component from the source `⟨d, some (c₀, Rd, q)⟩` (`Trajectory.IsMergedTreePoint`),
where `Rd` and `q` are readings and centres of the levels of `S.S d`
(`SphereBubbleTreeLimit.IsLevelReadings`). Let `x` be a constant level of `Q`, and `w` a point of
the plane that is the place `Q.w b` of no child `b` of `x`. Suppose that for every child `b` of
`d` whose node on `S.f ν d`, read through `S.g ν d` and then by `Rd c₀ ν`, is close to none of
the `zQ i` at the scale of `x` (its difference with `zQ i ν` divided by `εQ x ν` tends to `0`
for no `i`), the limit `wQ` of the cluster is not a cluster point of these readings, as in
`eventually_ghostLevelPoint_some_notMem_specialPoints_of_surjective`.

Then eventually the point of the ghost level at `w`, for the centres and scales of `x`, is not a
special point of `S.f ν d`. No hypothesis on the level `c₀` is needed: every level of `S.S d` is
its root or a level of a tree at a bubbling point, where the readings are eventually onto the
plane (`SphereBubbleTreeLimit.IsLevelReadings.eventually_surjective`). -/
theorem eventually_ghostLevelPoint_some_notMem_specialPoints {d : Fin S.k} {c₀ : (S.S d).ι}
    {Rd : (S.S d).ι → ℕ → OnePoint ℂ → ℝ × ℝ} {q : (S.S d).ι → ℕ → ℝ × ℝ}
    (hRd : (S.L d).IsLevelReadings (S.S d) (S.u d) Rd q) {s : Type*} {w₀ wQ : ℝ × ℝ}
    {Q : BubbleLevelTree w₀} {zQ : s → ℕ → ℝ × ℝ} {eQ : s ↪ Q.ι} {cQ : Q.ι → ℕ → ℝ × ℝ}
    {εQ : Q.ι → ℕ → ℝ} (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ) {x : Q.ι}
    (hx : x ∉ Set.range eQ) {w : ℝ × ℝ} (hw : ∀ b, Q.parent b = some x → Q.w b ≠ w)
    (hch : ∀ b : {b // S.p b = some d},
      (∀ i, ¬Tendsto (fun ν ↦ (εQ x ν)⁻¹ • (Rd c₀ ν ((S.g ν d).symm
        ((y ν).domain.flagPointToward (S.f ν d) (S.f ν b.val))) - zQ i ν)) atTop (𝓝 0)) →
      ¬ MapClusterPt wQ atTop fun ν ↦
        Rd c₀ ν ((S.g ν d).symm ((y ν).domain.flagPointToward (S.f ν d) (S.f ν b.val)))) :
    ∀ᶠ ν in atTop, S.ghostLevelPoint ⟨d, some (c₀, Rd, q)⟩ (cQ x) (εQ x) w ν ∉
      (y ν).domain.marking.specialPoints (S.f ν d) :=
  S.eventually_ghostLevelPoint_some_notMem_specialPoints_of_surjective q hQ hx hw
    (hRd.eventually_surjective (S.isBubbleLevelTreeOf d) c₀) hch

/-! ### The points of the ghost levels are eventually distinct -/

/-- **Points of ghost levels of distinct components differ.** For sources `s` and `s'` of the
merged trees on distinct components `s.1 ≠ s'.1`, the points of the ghost levels, together with
their components, differ at every step, whatever the centres, scales and points
(`SphereComponentLimits.prodMk_val_f_g_inj`). -/
theorem prodMk_val_f_ghostLevelPoint_ne_of_ne {s s' : MergedTreeSource S.S} (h : s.1 ≠ s'.1)
    (c c' : ℕ → ℝ × ℝ) (ε ε' : ℕ → ℝ) (w w' : ℝ × ℝ) (ν : ℕ) :
    ((S.f ν s.1 : (y ν).domain.V), S.ghostLevelPoint s c ε w ν) ≠
      ((S.f ν s'.1 : (y ν).domain.V), S.ghostLevelPoint s' c' ε' w' ν) := fun e ↦
  h ((S.prodMk_val_f_g_inj ν).1 e).1

/-- For the source `⟨d, none⟩`, two points of ghost levels at step `ν` agree exactly when their
rescaled points do. -/
theorem ghostLevelPoint_none_eq_iff {d : Fin S.k} {c c' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ}
    {w w' : ℝ × ℝ} {ν : ℕ} :
    S.ghostLevelPoint ⟨d, none⟩ c ε w ν = S.ghostLevelPoint ⟨d, none⟩ c' ε' w' ν ↔
      c ν + ε ν • w = c' ν + ε' ν • w' := by
  rw [ghostLevelPoint_none, ghostLevelPoint_none]
  exact (S.g ν d).injective.eq_iff.trans <|
    OnePoint.isOpenEmbedding_invChart_symm.injective.eq_iff.trans
      equivRealProdCLM.symm.injective.eq_iff

/-- For the source `⟨d, some (c₀, Rd, q)⟩`, at a step `ν` at which every point of the plane is
the reading `Rd c₀ ν` of a point of `ℂ`, two points of ghost levels agree exactly when their
rescaled points do. -/
theorem ghostLevelPoint_some_eq_iff {d : Fin S.k} {c₀ : (S.S d).ι}
    {Rd : (S.S d).ι → ℕ → OnePoint ℂ → ℝ × ℝ} (q : (S.S d).ι → ℕ → ℝ × ℝ) {c c' : ℕ → ℝ × ℝ}
    {ε ε' : ℕ → ℝ} {w w' : ℝ × ℝ} {ν : ℕ} (hsurj : Function.Surjective fun y : ℂ ↦ Rd c₀ ν y) :
    S.ghostLevelPoint ⟨d, some (c₀, Rd, q)⟩ c ε w ν =
        S.ghostLevelPoint ⟨d, some (c₀, Rd, q)⟩ c' ε' w' ν ↔
      c ν + ε ν • w = c' ν + ε' ν • w' := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [ghostLevelPoint_some, ghostLevelPoint_some, h]⟩
  have h₁ := S.apply_symm_ghostLevelPoint_some q (hsurj (c ν + ε ν • w))
  have h₂ := S.apply_symm_ghostLevelPoint_some q (hsurj (c' ν + ε' ν • w'))
  rw [h] at h₁
  exact h₁.symm.trans h₂

/-- **The points of the ghost levels of one tree are eventually distinct, for the source
`⟨d, none⟩`.** Let `Q` be a tree of rescaled differences (`BubbleLevelTree.IsRescalingTree`,
along the whole sequence), such as that of the merged tree of the component `d` from the source
`⟨d, none⟩`, and `x`, `x'` constant levels of `Q` and `w`, `w'` points of the plane, where `w`
differs from the place of each child of `x` that is an ancestor of `x'`, and `w'` from the place
of each child of `x'` that is an ancestor of `x`. Unless `x = x'` and `w = w'`, eventually the
points of the ghost levels at `w` for the centres and scales of `x` and at `w'` for those of `x'`
differ: their rescaled points eventually differ
(`BubbleLevelTree.IsRescalingTree.eventually_center_add_smul_ne_of_ne`), and `S.g ν d` and the
chart at `∞` are injective. -/
theorem eventually_ghostLevelPoint_none_ne {d : Fin S.k} {s : Type*} {w₀ wQ : ℝ × ℝ}
    {Q : BubbleLevelTree w₀} {zQ : s → ℕ → ℝ × ℝ} {eQ : s ↪ Q.ι} {cQ : Q.ι → ℕ → ℝ × ℝ}
    {εQ : Q.ι → ℕ → ℝ} (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ) {x x' : Q.ι}
    (hx : x ∉ Set.range eQ) (hx' : x' ∉ Set.range eQ) {w w' : ℝ × ℝ}
    (hw : ∀ b, Q.parent b = some x → IsAncestor Q.parent b x' → w ≠ Q.w b)
    (hw' : ∀ b, Q.parent b = some x' → IsAncestor Q.parent b x → w' ≠ Q.w b)
    (hne : x ≠ x' ∨ w ≠ w') :
    ∀ᶠ ν in atTop, S.ghostLevelPoint ⟨d, none⟩ (cQ x) (εQ x) w ν ≠
      S.ghostLevelPoint ⟨d, none⟩ (cQ x') (εQ x') w' ν :=
  (hQ.eventually_center_add_smul_ne_of_ne hx hx' hw hw' hne).mono fun _ hν e ↦
    hν (S.ghostLevelPoint_none_eq_iff.1 e)

/-- **The points of the ghost levels of one tree are eventually distinct, for readings onto the
plane.** Let `Q` be a tree of rescaled differences (`BubbleLevelTree.IsRescalingTree`, along the
whole sequence), such as that of the merged tree of the component `d` from the source
`⟨d, some (c₀, Rd, q)⟩`, where eventually every point of the plane is the reading `Rd c₀ ν` of a
point of `ℂ`. For constant levels `x`, `x'` of `Q` and points `w`, `w'` of the plane, where `w`
differs from the place of each child of `x` that is an ancestor of `x'`, and `w'` from the place
of each child of `x'` that is an ancestor of `x`, unless `x = x'` and `w = w'`, eventually the
points of the ghost levels at `w` for the centres and scales of `x` and at `w'` for those of `x'`
differ. -/
theorem eventually_ghostLevelPoint_some_ne_of_surjective {d : Fin S.k} {c₀ : (S.S d).ι}
    {Rd : (S.S d).ι → ℕ → OnePoint ℂ → ℝ × ℝ} (q : (S.S d).ι → ℕ → ℝ × ℝ)
    (hsurj : ∀ᶠ ν in atTop, Function.Surjective fun y : ℂ ↦ Rd c₀ ν y) {s : Type*}
    {w₀ wQ : ℝ × ℝ} {Q : BubbleLevelTree w₀} {zQ : s → ℕ → ℝ × ℝ} {eQ : s ↪ Q.ι}
    {cQ : Q.ι → ℕ → ℝ × ℝ} {εQ : Q.ι → ℕ → ℝ} (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ)
    {x x' : Q.ι} (hx : x ∉ Set.range eQ) (hx' : x' ∉ Set.range eQ) {w w' : ℝ × ℝ}
    (hw : ∀ b, Q.parent b = some x → IsAncestor Q.parent b x' → w ≠ Q.w b)
    (hw' : ∀ b, Q.parent b = some x' → IsAncestor Q.parent b x → w' ≠ Q.w b)
    (hne : x ≠ x' ∨ w ≠ w') :
    ∀ᶠ ν in atTop, S.ghostLevelPoint ⟨d, some (c₀, Rd, q)⟩ (cQ x) (εQ x) w ν ≠
      S.ghostLevelPoint ⟨d, some (c₀, Rd, q)⟩ (cQ x') (εQ x') w' ν := by
  filter_upwards [hsurj, hQ.eventually_center_add_smul_ne_of_ne hx hx' hw hw' hne] with ν hs hν e
  exact hν ((S.ghostLevelPoint_some_eq_iff q hs).1 e)

/-- **The points of the ghost levels of one tree are eventually distinct.** Let `Q` be a tree of
rescaled differences (`BubbleLevelTree.IsRescalingTree`, along the whole sequence), such as that
of the merged tree of the component `d` from the source `⟨d, some (c₀, Rd, q)⟩`, where `Rd` and
`q` are readings and centres of the levels of `S.S d`
(`SphereBubbleTreeLimit.IsLevelReadings`). For constant levels `x`, `x'` of `Q` and points `w`,
`w'` of the plane, where `w` differs from the place of each child of `x` that is an ancestor of
`x'`, and `w'` from the place of each child of `x'` that is an ancestor of `x`, unless `x = x'`
and `w = w'`, eventually the points of the ghost levels at `w` for the centres and scales of `x`
and at `w'` for those of `x'` differ: the readings are eventually onto the plane
(`SphereBubbleTreeLimit.IsLevelReadings.eventually_surjective`). -/
theorem eventually_ghostLevelPoint_some_ne {d : Fin S.k} {c₀ : (S.S d).ι}
    {Rd : (S.S d).ι → ℕ → OnePoint ℂ → ℝ × ℝ} {q : (S.S d).ι → ℕ → ℝ × ℝ}
    (hRd : (S.L d).IsLevelReadings (S.S d) (S.u d) Rd q) {s : Type*} {w₀ wQ : ℝ × ℝ}
    {Q : BubbleLevelTree w₀} {zQ : s → ℕ → ℝ × ℝ} {eQ : s ↪ Q.ι} {cQ : Q.ι → ℕ → ℝ × ℝ}
    {εQ : Q.ι → ℕ → ℝ} (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ) {x x' : Q.ι}
    (hx : x ∉ Set.range eQ) (hx' : x' ∉ Set.range eQ) {w w' : ℝ × ℝ}
    (hw : ∀ b, Q.parent b = some x → IsAncestor Q.parent b x' → w ≠ Q.w b)
    (hw' : ∀ b, Q.parent b = some x' → IsAncestor Q.parent b x → w' ≠ Q.w b)
    (hne : x ≠ x' ∨ w ≠ w') :
    ∀ᶠ ν in atTop, S.ghostLevelPoint ⟨d, some (c₀, Rd, q)⟩ (cQ x) (εQ x) w ν ≠
      S.ghostLevelPoint ⟨d, some (c₀, Rd, q)⟩ (cQ x') (εQ x') w' ν :=
  S.eventually_ghostLevelPoint_some_ne_of_surjective q
    (hRd.eventually_surjective (S.isBubbleLevelTreeOf d) c₀) hQ hx hx' hw hw' hne

/-! ### The points of the ghost levels are eventually not the points of the root level -/

/-- **Points of a ghost level and of another component differ.** For a source `s` of the merged
trees whose component `s.1` is not `a'`, the point of a ghost level, together with its component,
differs at every step from every point `S.g ν a' q` of the component `S.f ν a'`, whatever the
centres, scales and point (`SphereComponentLimits.prodMk_val_f_g_inj`). This covers the points
`S.g ν a' w'` of the root level of `a'`, for `w' : ℂ`. -/
theorem prodMk_val_f_ghostLevelPoint_ne_g_of_ne {s : MergedTreeSource S.S} {a' : Fin S.k}
    (h : s.1 ≠ a') (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ) (q : OnePoint ℂ) (ν : ℕ) :
    ((S.f ν s.1 : (y ν).domain.V), S.ghostLevelPoint s c ε w ν) ≠
      ((S.f ν a' : (y ν).domain.V), S.g ν a' q) := fun e ↦ by
  rw [ghostLevelPoint_def] at e
  exact h ((S.prodMk_val_f_g_inj ν).1 e).1

/-- **Points of ghost levels and points of components with distinct limits are eventually
distinct.** If the points of a ghost level for a source `s`, taken back to the Riemann sphere by
`(S.g ν s.1).symm`, tend to `P`, and points `q ν` of the Riemann sphere tend to `Q`, then, if
`s.1 ≠ a'` or `P ≠ Q`, eventually the point of the ghost level, with its component, differs from
the point `S.g ν a' (q ν)` of the component `S.f ν a'`
(`SphereComponentLimits.eventually_prodMk_val_f_g_ne_of_tendsto`). -/
theorem eventually_prodMk_val_f_ghostLevelPoint_ne_g_of_tendsto {s : MergedTreeSource S.S}
    {c : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w : ℝ × ℝ} {P : OnePoint ℂ}
    (hs : Tendsto (fun ν ↦ (S.g ν s.1).symm (S.ghostLevelPoint s c ε w ν)) atTop (𝓝 P))
    {a' : Fin S.k} {q : ℕ → OnePoint ℂ} {Q : OnePoint ℂ} (hq : Tendsto q atTop (𝓝 Q))
    (h : s.1 ≠ a' ∨ P ≠ Q) :
    ∀ᶠ ν in atTop, ((S.f ν s.1 : (y ν).domain.V), S.ghostLevelPoint s c ε w ν) ≠
      ((S.f ν a' : (y ν).domain.V), S.g ν a' (q ν)) := by
  simpa only [Diffeomorph.apply_symm_apply] using S.eventually_prodMk_val_f_g_ne_of_tendsto hs hq h

/-- **The points of a ghost level from the children of a component are eventually not those of
a root level.** For centres `c ν`, scales `ε ν` and a point `w` of the plane such that the
rescaled points `c ν + ε ν • w` tend to `p`, such as those of a constant level of a tree of
rescaled differences (`BubbleLevelTree.IsRescalingTree.tendsto_center_add_smul`), and a point
`w' : ℂ` such that, if `w' ≠ 0`, `p` is not `w'⁻¹`, eventually the point of the ghost level at
`w` for the source `⟨d, none⟩` differs from the point `S.g ν a' w'` of any component `S.f ν a'`:
for `a' = d`, the first, taken back to the Riemann sphere, tends to `p` read in the chart at `∞`
(`tendsto_symm_ghostLevelPoint_none`), which is not `w'`
(`OnePoint.invChart_symm_equivRealProdCLM_symm_ne_coe`). -/
theorem eventually_prodMk_val_f_ghostLevelPoint_none_ne_coe {d a' : Fin S.k} {c : ℕ → ℝ × ℝ}
    {ε : ℕ → ℝ} {w p : ℝ × ℝ} (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p)) {w' : ℂ}
    (hw' : w' ≠ 0 → p ≠ equivRealProdCLM w'⁻¹) :
    ∀ᶠ ν in atTop, ((S.f ν d : (y ν).domain.V), S.ghostLevelPoint ⟨d, none⟩ c ε w ν) ≠
      ((S.f ν a' : (y ν).domain.V), S.g ν a' w') :=
  S.eventually_prodMk_val_f_ghostLevelPoint_ne_g_of_tendsto (s := ⟨d, none⟩)
    (S.tendsto_symm_ghostLevelPoint_none d h) (tendsto_const_nhds (x := (w' : OnePoint ℂ)))
    (.inr (OnePoint.invChart_symm_equivRealProdCLM_symm_ne_coe fun h0 e ↦ hw' h0 e.symm))

/-- **The points of a ghost level from the root of a component's tree are eventually not those of
a root level.** For readings `D.R` of a `BubbleLevelTree.ReadingsAndCentres` of the tree
`S.S d`, centres `c ν`, scales `ε ν` and a point `w` of the plane such that the rescaled points
`c ν + ε ν • w` tend to `p`, and a point `w' : ℂ` other than `p`, eventually the point of the
ghost level at `w` for the source at the root of `S.S d` differs from the point `S.g ν a' w'` of
any component `S.f ν a'`: for `a' = d`, the first, taken back to the Riemann sphere, tends to `p`
(`tendsto_symm_ghostLevelPoint_some_root`). -/
theorem eventually_prodMk_val_f_ghostLevelPoint_some_root_ne_coe
    (D : (S.S d).ReadingsAndCentres SA fA SB fB) (q : (S.S d).ι → ℕ → ℝ × ℝ) {a' : Fin S.k}
    {c : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w p : ℝ × ℝ} (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p))
    {w' : ℂ} (hw' : p ≠ equivRealProdCLM w') :
    ∀ᶠ ν in atTop, ((S.f ν d : (y ν).domain.V),
        S.ghostLevelPoint ⟨d, some ((S.S d).root, D.R, q)⟩ c ε w ν) ≠
      ((S.f ν a' : (y ν).domain.V), S.g ν a' w') :=
  S.eventually_prodMk_val_f_ghostLevelPoint_ne_g_of_tendsto (s := ⟨d, some ((S.S d).root, D.R, q)⟩)
    (S.tendsto_symm_ghostLevelPoint_some_root D q h) (tendsto_const_nhds (x := (w' : OnePoint ℂ)))
    (.inr fun e ↦ hw' (by rw [← OnePoint.coe_eq_coe.1 e, ContinuousLinearEquiv.apply_symm_apply]))

/-- **The points of a ghost level from a tree at a bubbling point of the affine chart are
eventually not those of a root level.** Let `D` be readings and centres of the tree `S.S d` whose
trees `TA z` have roots converging to `zA z`, and suppose that `zA z` is a bubbling point of the
affine chart of the limit `S.L d`, as for `SphereBubbleTreeLimit.IsLevelReadings`. Let `w' : ℂ`
be a point that is not a bubbling point of the affine chart of the limit `S.L a'`. For every
level `i` of `TA z`, and centres `c ν`, scales `ε ν` and a point `w` of the plane such that the
rescaled points `c ν + ε ν • w` converge, eventually the point of the ghost level at `w` for the
source at `gA z i` differs from the point `S.g ν a' w'` of the component `S.f ν a'`: for
`a' = d`, the first, taken back to the Riemann sphere, tends to `zA z`
(`tendsto_symm_ghostLevelPoint_some_fA`), which is not `w'`. -/
theorem eventually_prodMk_val_f_ghostLevelPoint_some_fA_ne_coe
    {TA : (z : A) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uA (IsConvergentRoot (zA z))
      (s₀A z) (ε₀A z) (zA z) (mA z)} {gA : ∀ z, (TA z).ι → (S.S d).ι}
    (D : (S.S d).ReadingsAndCentres TA gA SB fB) (q : (S.S d).ι → ℕ → ℝ × ℝ) {z : A}
    (hz : zA z ∈ (S.L d).affine.bubblingZ) {a' : Fin S.k} {w' : ℂ}
    (hw' : equivRealProdCLM w' ∉ (S.L a').affine.bubblingZ) (i : (TA z).ι) {c : ℕ → ℝ × ℝ}
    {ε : ℕ → ℝ} {w p : ℝ × ℝ} (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p)) :
    ∀ᶠ ν in atTop, ((S.f ν d : (y ν).domain.V),
        S.ghostLevelPoint ⟨d, some (gA z i, D.R, q)⟩ c ε w ν) ≠
      ((S.f ν a' : (y ν).domain.V), S.g ν a' w') := by
  refine S.eventually_prodMk_val_f_ghostLevelPoint_ne_g_of_tendsto
    (s := ⟨d, some (gA z i, D.R, q)⟩) (S.tendsto_symm_ghostLevelPoint_some_fA D q z i h)
    (tendsto_const_nhds (x := (w' : OnePoint ℂ))) ?_
  rcases eq_or_ne d a' with rfl | hd
  · refine .inr fun e ↦ hw' ?_
    rwa [← OnePoint.coe_eq_coe.1 e, ContinuousLinearEquiv.apply_symm_apply]
  · exact .inl hd

/-- **The points of a ghost level from a tree at a bubbling point of the chart at `∞` are
eventually not those of a root level.** Let `D` be readings and centres of the tree `S.S d` whose
trees `TB z` have roots converging to `zB z`, and suppose that `zB z` is a bubbling point of the
chart at `∞` of the limit `S.L d`, as for `SphereBubbleTreeLimit.IsLevelReadings`. Let `w' : ℂ`
be a point such that, if `w' ≠ 0`, `w'⁻¹` is not a bubbling point of the chart at `∞` of the
limit `S.L a'`. For every level `i` of `TB z`, and centres `c ν`, scales `ε ν` and a point `w` of
the plane such that the rescaled points `c ν + ε ν • w` converge, eventually the point of the
ghost level at `w` for the source at `gB z i` differs from the point `S.g ν a' w'` of the
component `S.f ν a'`: the first, taken back to the Riemann sphere, tends to `zB z` read in the
chart at `∞` (`tendsto_symm_ghostLevelPoint_some_fB`; `zB z ≠ 0`, since the limits of a
`SphereComponentLimits` do not bubble at `0` of that chart), which for `a' = d` is not `w'`
(`OnePoint.invChart_symm_equivRealProdCLM_symm_ne_coe`). -/
theorem eventually_prodMk_val_f_ghostLevelPoint_some_fB_ne_coe
    {TB : (z : B) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uB (IsConvergentRoot (zB z))
      (s₀B z) (ε₀B z) (zB z) (mB z)} {gB : ∀ z, (TB z).ι → (S.S d).ι}
    (D : (S.S d).ReadingsAndCentres SA fA TB gB) (q : (S.S d).ι → ℕ → ℝ × ℝ) {z : B}
    (hz : zB z ∈ (S.L d).atInfty.bubblingZ) {a' : Fin S.k} {w' : ℂ}
    (hw' : w' ≠ 0 → equivRealProdCLM w'⁻¹ ∉ (S.L a').atInfty.bubblingZ) (i : (TB z).ι)
    {c : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w p : ℝ × ℝ}
    (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p)) :
    ∀ᶠ ν in atTop, ((S.f ν d : (y ν).domain.V),
        S.ghostLevelPoint ⟨d, some (gB z i, D.R, q)⟩ c ε w ν) ≠
      ((S.f ν a' : (y ν).domain.V), S.g ν a' w') := by
  have hz0 := SphereBubbleTreeLimit.equivRealProdCLM_symm_ne_zero_of_mem_atInfty_bubblingZ
    (S.zero_notMem_atInfty_Z d) hz
  refine S.eventually_prodMk_val_f_ghostLevelPoint_ne_g_of_tendsto
    (s := ⟨d, some (gB z i, D.R, q)⟩)
    (S.tendsto_symm_ghostLevelPoint_some_fB D q z (fun e ↦ hz0 (by rw [e, map_zero])) i h)
    (tendsto_const_nhds (x := (w' : OnePoint ℂ))) ?_
  rcases eq_or_ne d a' with rfl | hd
  · exact .inr (OnePoint.invChart_symm_equivRealProdCLM_symm_ne_coe fun h0 e ↦ hw' h0 (e ▸ hz))
  · exact .inl hd

/-! ### The points of ghost levels with distinct limits are eventually distinct -/

/-- **Points of ghost levels with distinct limits are eventually distinct.** For sources `s` and
`s'` of the merged trees, if the points of the ghost levels, taken back to the Riemann sphere by
`(S.g ν s.1).symm` and `(S.g ν s'.1).symm`, tend to `P` and `P'`, and the components differ or
`P ≠ P'`, then eventually the points, together with their components, differ
(`SphereComponentLimits.eventually_prodMk_val_f_g_ne_of_tendsto`). -/
theorem eventually_prodMk_val_f_ghostLevelPoint_ne_of_tendsto {s s' : MergedTreeSource S.S}
    {c c' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ} {w w' : ℝ × ℝ} {P P' : OnePoint ℂ}
    (hP : Tendsto (fun ν ↦ (S.g ν s.1).symm (S.ghostLevelPoint s c ε w ν)) atTop (𝓝 P))
    (hP' : Tendsto (fun ν ↦ (S.g ν s'.1).symm (S.ghostLevelPoint s' c' ε' w' ν)) atTop (𝓝 P'))
    (h : s.1 ≠ s'.1 ∨ P ≠ P') :
    ∀ᶠ ν in atTop, ((S.f ν s.1 : (y ν).domain.V), S.ghostLevelPoint s c ε w ν) ≠
      ((S.f ν s'.1 : (y ν).domain.V), S.ghostLevelPoint s' c' ε' w' ν) := by
  simpa only [Diffeomorph.apply_symm_apply] using
    S.eventually_prodMk_val_f_g_ne_of_tendsto hP hP' h

/-- **Points of ghost levels on one component with distinct limits are eventually distinct.** For
sources `s` and `s'` of the merged trees on one component `s.1 = s'.1`, if the points of the
ghost levels, taken back to the Riemann sphere by `(S.g ν s.1).symm` and `(S.g ν s'.1).symm`,
tend to distinct points, then eventually the points differ. -/
theorem eventually_ghostLevelPoint_ne_of_tendsto {s s' : MergedTreeSource S.S}
    {c c' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ} {w w' : ℝ × ℝ} {P P' : OnePoint ℂ}
    (hP : Tendsto (fun ν ↦ (S.g ν s.1).symm (S.ghostLevelPoint s c ε w ν)) atTop (𝓝 P))
    (hP' : Tendsto (fun ν ↦ (S.g ν s'.1).symm (S.ghostLevelPoint s' c' ε' w' ν)) atTop (𝓝 P'))
    (hs : s.1 = s'.1) (h : P ≠ P') :
    ∀ᶠ ν in atTop, S.ghostLevelPoint s c ε w ν ≠ S.ghostLevelPoint s' c' ε' w' ν :=
  (S.eventually_prodMk_val_f_ghostLevelPoint_ne_of_tendsto hP hP' (.inr h)).mono
    fun _ hν e ↦ hν (by rw [hs, e])

/-! In the lemmas below, the rescaled points `c ν + ε ν • w` and `c' ν + ε' ν • w'` of
the two ghost levels tend to `p` and `p'`; for constant levels `x` and `x'` of trees of rescaled
differences `Q` and `Q'` (`BubbleLevelTree.IsRescalingTree`) converging to `wQ` and `wQ'`, this is
`BubbleLevelTree.IsRescalingTree.tendsto_center_add_smul`, with `p = wQ` and `p' = wQ'`. Each
lemma states the condition that the two limits of `tendsto_symm_ghostLevelPoint_none`,
`tendsto_symm_ghostLevelPoint_some_root`, `tendsto_symm_ghostLevelPoint_some_fA` and
`tendsto_symm_ghostLevelPoint_some_fB` differ, in terms of `p`, `p'` and the bubbling points; for
two levels of trees at bubbling points it follows from the bubbling points being distinct. Where
both levels come from sources `⟨d, some _⟩`, each has its own readings and centres `D` and `D'`
(`BubbleLevelTree.ReadingsAndCentres`) and its own centres `q` and `q'`, since the merged trees
choose them separately for each level; only the bubbling points of `S.L d` are shared. -/

variable {c c' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ} {w w' p p' : ℝ × ℝ}
  {A' B' : Type*} {Ks' Kt' : ℕ → ℝ × ℝ → M → ℝ} {J₀' : SmoothAlmostComplexStructure I M}
  {uA' uB' : ℕ → ℝ × ℝ → M} {zA' : A' → ℝ × ℝ} {zB' : B' → ℝ × ℝ}
  {PA' : A' → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
  {PB' : B' → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
  {s₀A' : A' → ℕ → ℝ × ℝ} {ε₀A' : A' → ℕ → ℝ} {s₀B' : B' → ℕ → ℝ × ℝ} {ε₀B' : B' → ℕ → ℝ}
  {mA' : A' → ℝ} {mB' : B' → ℝ}
  {SA' : (z : A') → SmoothTwoForm.BubbleTreeLevels ω Ks' Kt' J₀' e uA' (PA' z) (s₀A' z)
    (ε₀A' z) (zA' z) (mA' z)}
  {fA' : ∀ z, (SA' z).ι → (S.S d).ι}
  {SB' : (z : B') → SmoothTwoForm.BubbleTreeLevels ω Ks' Kt' J₀' e uB' (PB' z) (s₀B' z)
    (ε₀B' z) (zB' z) (mB' z)}
  {fB' : ∀ z, (SB' z).ι → (S.S d).ι}

/-- **Points of ghost levels from the children of a component, with distinct limits.** If the
rescaled points of two ghost levels tend to `p ≠ p'`, then eventually their points for the source
`⟨d, none⟩` differ: they tend to `p` and `p'` read in the chart at `∞`. -/
theorem eventually_ghostLevelPoint_none_ne_none
    (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p))
    (h' : Tendsto (fun ν ↦ c' ν + ε' ν • w') atTop (𝓝 p')) (hp : p ≠ p') :
    ∀ᶠ ν in atTop, S.ghostLevelPoint ⟨d, none⟩ c ε w ν ≠
      S.ghostLevelPoint ⟨d, none⟩ c' ε' w' ν :=
  S.eventually_ghostLevelPoint_ne_of_tendsto (S.tendsto_symm_ghostLevelPoint_none d h)
    (S.tendsto_symm_ghostLevelPoint_none d h') rfl
    (OnePoint.isOpenEmbedding_invChart_symm.injective.ne (equivRealProdCLM.symm.injective.ne hp))

/-- **Points of ghost levels from the children of a component and from the root of its tree.**
For readings and centres `D` of the tree `S.S d` (`BubbleLevelTree.ReadingsAndCentres`), if the
rescaled points of two ghost levels tend to `p` and `p'`, and the product of `p` and `p'`, as
points of `ℂ`, is not `1`, then eventually the point for the source `⟨d, none⟩` at the first
differs from the point for the source at the root of `S.S d`, read by `D.R`, at the second: they
tend to `p` read in the chart at `∞` and to `p'` in the affine chart
(`OnePoint.invChart_symm_eq_coe_iff`). -/
theorem eventually_ghostLevelPoint_none_ne_some_root (D : (S.S d).ReadingsAndCentres SA fA SB fB)
    (q : (S.S d).ι → ℕ → ℝ × ℝ) (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p))
    (h' : Tendsto (fun ν ↦ c' ν + ε' ν • w') atTop (𝓝 p'))
    (hp : equivRealProdCLM.symm p * equivRealProdCLM.symm p' ≠ 1) :
    ∀ᶠ ν in atTop, S.ghostLevelPoint ⟨d, none⟩ c ε w ν ≠
      S.ghostLevelPoint ⟨d, some ((S.S d).root, D.R, q)⟩ c' ε' w' ν :=
  S.eventually_ghostLevelPoint_ne_of_tendsto (S.tendsto_symm_ghostLevelPoint_none d h)
    (S.tendsto_symm_ghostLevelPoint_some_root D q h') rfl
    fun e ↦ hp (OnePoint.invChart_symm_eq_coe_iff.1 e)

/-- **Points of ghost levels from the root of a component's tree, with distinct limits.** For
readings and centres `D` and `D'` of the tree `S.S d` (`BubbleLevelTree.ReadingsAndCentres`), if
the rescaled points of two ghost levels tend to `p ≠ p'`, then eventually the point for the
source at the root of `S.S d` read by `D.R` at the first differs from the point for the source at
the root read by `D'.R` at the second: they tend to `p` and `p'` as points of `ℂ`. -/
theorem eventually_ghostLevelPoint_some_root_ne_some_root
    (D : (S.S d).ReadingsAndCentres SA fA SB fB) (q : (S.S d).ι → ℕ → ℝ × ℝ)
    (D' : (S.S d).ReadingsAndCentres SA' fA' SB' fB') (q' : (S.S d).ι → ℕ → ℝ × ℝ)
    (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p))
    (h' : Tendsto (fun ν ↦ c' ν + ε' ν • w') atTop (𝓝 p')) (hp : p ≠ p') :
    ∀ᶠ ν in atTop, S.ghostLevelPoint ⟨d, some ((S.S d).root, D.R, q)⟩ c ε w ν ≠
      S.ghostLevelPoint ⟨d, some ((S.S d).root, D'.R, q')⟩ c' ε' w' ν :=
  S.eventually_ghostLevelPoint_ne_of_tendsto (S.tendsto_symm_ghostLevelPoint_some_root D q h)
    (S.tendsto_symm_ghostLevelPoint_some_root D' q' h') rfl
    (OnePoint.coe_injective.ne (equivRealProdCLM.symm.injective.ne hp))

/-! #### Ghost levels from the trees at the bubbling points -/

variable {s₀TA : (S.L d).affine.bubblingZ → ℕ → ℝ × ℝ} {ε₀TA : (S.L d).affine.bubblingZ → ℕ → ℝ}
  {mTA : (S.L d).affine.bubblingZ → ℝ}
  {s₀TB : (S.L d).atInfty.bubblingZ → ℕ → ℝ × ℝ} {ε₀TB : (S.L d).atInfty.bubblingZ → ℕ → ℝ}
  {mTB : (S.L d).atInfty.bubblingZ → ℝ}
  {TA : (z : (S.L d).affine.bubblingZ) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uA
    (IsConvergentRoot z.val) (s₀TA z) (ε₀TA z) z.val (mTA z)}
  {gA : ∀ z, (TA z).ι → (S.S d).ι}
  {TB : (z : (S.L d).atInfty.bubblingZ) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uB
    (IsConvergentRoot z.val) (s₀TB z) (ε₀TB z) z.val (mTB z)}
  {gB : ∀ z, (TB z).ι → (S.S d).ι}
  {s₀TA' : (S.L d).affine.bubblingZ → ℕ → ℝ × ℝ} {ε₀TA' : (S.L d).affine.bubblingZ → ℕ → ℝ}
  {mTA' : (S.L d).affine.bubblingZ → ℝ}
  {s₀TB' : (S.L d).atInfty.bubblingZ → ℕ → ℝ × ℝ} {ε₀TB' : (S.L d).atInfty.bubblingZ → ℕ → ℝ}
  {mTB' : (S.L d).atInfty.bubblingZ → ℝ}
  {TA' : (z : (S.L d).affine.bubblingZ) → SmoothTwoForm.BubbleTreeLevels ω Ks' Kt' J₀' e uA'
    (IsConvergentRoot z.val) (s₀TA' z) (ε₀TA' z) z.val (mTA' z)}
  {gA' : ∀ z, (TA' z).ι → (S.S d).ι}
  {TB' : (z : (S.L d).atInfty.bubblingZ) → SmoothTwoForm.BubbleTreeLevels ω Ks' Kt' J₀' e uB'
    (IsConvergentRoot z.val) (s₀TB' z) (ε₀TB' z) z.val (mTB' z)}
  {gB' : ∀ z, (TB' z).ι → (S.S d).ι}

/-- The points of a ghost level from a level of the tree at a bubbling point `z` of the chart at
`∞` of `S.L d`, taken back to the Riemann sphere, tend to `z` read in that chart:
`tendsto_symm_ghostLevelPoint_some_fB`, where `z ≠ 0` since the limits of a
`SphereComponentLimits` do not bubble at `0` of the chart at `∞`. -/
theorem tendsto_symm_ghostLevelPoint_some_fB_of_mem (D : (S.S d).ReadingsAndCentres SA fA TB gB)
    (q : (S.S d).ι → ℕ → ℝ × ℝ) (z : (S.L d).atInfty.bubblingZ) (i : (TB z).ι)
    (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p)) :
    Tendsto (fun ν ↦ (S.g ν d).symm
        (S.ghostLevelPoint ⟨d, some (gB z i, D.R, q)⟩ c ε w ν)) atTop
      (𝓝 (invChart.symm (equivRealProdCLM.symm z.val))) :=
  S.tendsto_symm_ghostLevelPoint_some_fB D q z
    (ne_of_mem_of_not_mem (ChartBubbleTreeLimit.mem_Z_of_mem_bubblingZ z.property)
      (S.zero_notMem_atInfty_Z d)) i h

/-- **Points of ghost levels from the children of a component and from a tree at a bubbling point
of the affine chart.** For readings and centres `D` of the tree `S.S d`
(`BubbleLevelTree.ReadingsAndCentres`) with trees `TA z` at the bubbling points `z` of the affine
chart of `S.L d`, if the rescaled points of two ghost levels tend to `p` and `p'`, and the
product of `p` and `z`, as points of `ℂ`, is not `1`, then eventually the point for the source
`⟨d, none⟩` at the first differs from the point for the source at the image `gA z i` of a level
`i` of `TA z` at the second: they tend to `p` read in the chart at `∞` and to `z` in the affine
chart. -/
theorem eventually_ghostLevelPoint_none_ne_some_fA (D : (S.S d).ReadingsAndCentres TA gA SB fB)
    (q : (S.S d).ι → ℕ → ℝ × ℝ) (z : (S.L d).affine.bubblingZ) (i : (TA z).ι)
    (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p))
    (h' : Tendsto (fun ν ↦ c' ν + ε' ν • w') atTop (𝓝 p'))
    (hp : equivRealProdCLM.symm p * equivRealProdCLM.symm z.val ≠ 1) :
    ∀ᶠ ν in atTop, S.ghostLevelPoint ⟨d, none⟩ c ε w ν ≠
      S.ghostLevelPoint ⟨d, some (gA z i, D.R, q)⟩ c' ε' w' ν :=
  S.eventually_ghostLevelPoint_ne_of_tendsto (S.tendsto_symm_ghostLevelPoint_none d h)
    (S.tendsto_symm_ghostLevelPoint_some_fA D q z i h') rfl
    fun e ↦ hp (OnePoint.invChart_symm_eq_coe_iff.1 e)

/-- **Points of ghost levels from the children of a component and from a tree at a bubbling point
of the chart at `∞`.** For readings and centres `D` of the tree `S.S d`
(`BubbleLevelTree.ReadingsAndCentres`) with trees `TB z` at the bubbling points `z` of the chart
at `∞` of `S.L d`, if the rescaled points of two ghost levels tend to `p` and `p'`, and `p ≠ z`,
then eventually the point for the source `⟨d, none⟩` at the first differs from the point for the
source at the image `gB z i` of a level `i` of `TB z` at the second: they tend to `p` and `z`,
both read in the chart at `∞`. -/
theorem eventually_ghostLevelPoint_none_ne_some_fB (D : (S.S d).ReadingsAndCentres SA fA TB gB)
    (q : (S.S d).ι → ℕ → ℝ × ℝ) (z : (S.L d).atInfty.bubblingZ) (i : (TB z).ι)
    (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p))
    (h' : Tendsto (fun ν ↦ c' ν + ε' ν • w') atTop (𝓝 p')) (hp : p ≠ z.val) :
    ∀ᶠ ν in atTop, S.ghostLevelPoint ⟨d, none⟩ c ε w ν ≠
      S.ghostLevelPoint ⟨d, some (gB z i, D.R, q)⟩ c' ε' w' ν :=
  S.eventually_ghostLevelPoint_ne_of_tendsto (S.tendsto_symm_ghostLevelPoint_none d h)
    (S.tendsto_symm_ghostLevelPoint_some_fB_of_mem D q z i h') rfl
    (OnePoint.isOpenEmbedding_invChart_symm.injective.ne (equivRealProdCLM.symm.injective.ne hp))

/-- **Points of ghost levels from the root of a component's tree and from a tree at a bubbling
point of the affine chart.** For readings and centres `D` and `D'` of the tree `S.S d`
(`BubbleLevelTree.ReadingsAndCentres`), the latter with trees `TA' z` at the bubbling points `z`
of the affine chart of `S.L d`, if the rescaled points of two ghost levels tend to `p` and `p'`,
and `p ≠ z`, then eventually the point for the source at the root of `S.S d` read by `D.R` at the
first differs from the point for the source at the image `gA' z i` of a level `i` of `TA' z`,
read by `D'.R`, at the second: they tend to `p` and `z` as points of `ℂ`. -/
theorem eventually_ghostLevelPoint_some_root_ne_some_fA
    (D : (S.S d).ReadingsAndCentres SA fA SB fB) (q : (S.S d).ι → ℕ → ℝ × ℝ)
    (D' : (S.S d).ReadingsAndCentres TA' gA' SB' fB') (q' : (S.S d).ι → ℕ → ℝ × ℝ)
    (z : (S.L d).affine.bubblingZ) (i : (TA' z).ι)
    (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p))
    (h' : Tendsto (fun ν ↦ c' ν + ε' ν • w') atTop (𝓝 p')) (hp : p ≠ z.val) :
    ∀ᶠ ν in atTop, S.ghostLevelPoint ⟨d, some ((S.S d).root, D.R, q)⟩ c ε w ν ≠
      S.ghostLevelPoint ⟨d, some (gA' z i, D'.R, q')⟩ c' ε' w' ν :=
  S.eventually_ghostLevelPoint_ne_of_tendsto (S.tendsto_symm_ghostLevelPoint_some_root D q h)
    (S.tendsto_symm_ghostLevelPoint_some_fA D' q' z i h') rfl
    (OnePoint.coe_injective.ne (equivRealProdCLM.symm.injective.ne hp))

/-- **Points of ghost levels from the root of a component's tree and from a tree at a bubbling
point of the chart at `∞`.** For readings and centres `D` and `D'` of the tree `S.S d`
(`BubbleLevelTree.ReadingsAndCentres`), the latter with trees `TB' z` at the bubbling points `z`
of the chart at `∞` of `S.L d`, if the rescaled points of two ghost levels tend to `p` and `p'`,
and the product of `z` and `p`, as points of `ℂ`, is not `1`, then eventually the point for the
source at the root of `S.S d` read by `D.R` at the first differs from the point for the source at
the image `gB' z i` of a level `i` of `TB' z`, read by `D'.R`, at the second: they tend to `p` in
the affine chart and to `z` read in the chart at `∞`. -/
theorem eventually_ghostLevelPoint_some_root_ne_some_fB
    (D : (S.S d).ReadingsAndCentres SA fA SB fB) (q : (S.S d).ι → ℕ → ℝ × ℝ)
    (D' : (S.S d).ReadingsAndCentres SA' fA' TB' gB') (q' : (S.S d).ι → ℕ → ℝ × ℝ)
    (z : (S.L d).atInfty.bubblingZ) (i : (TB' z).ι)
    (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p))
    (h' : Tendsto (fun ν ↦ c' ν + ε' ν • w') atTop (𝓝 p'))
    (hp : equivRealProdCLM.symm z.val * equivRealProdCLM.symm p ≠ 1) :
    ∀ᶠ ν in atTop, S.ghostLevelPoint ⟨d, some ((S.S d).root, D.R, q)⟩ c ε w ν ≠
      S.ghostLevelPoint ⟨d, some (gB' z i, D'.R, q')⟩ c' ε' w' ν :=
  S.eventually_ghostLevelPoint_ne_of_tendsto (S.tendsto_symm_ghostLevelPoint_some_root D q h)
    (S.tendsto_symm_ghostLevelPoint_some_fB_of_mem D' q' z i h') rfl
    fun e ↦ hp (OnePoint.invChart_symm_eq_coe_iff.1 e.symm)

/-- **Points of ghost levels from trees at distinct bubbling points of the affine chart.** For
readings and centres `D` and `D'` of the tree `S.S d` (`BubbleLevelTree.ReadingsAndCentres`),
with trees `TA z` and `TA' z` at the bubbling points `z` of the affine chart of `S.L d`, and
distinct bubbling points `z ≠ z'`, if the rescaled points of two ghost levels converge, then
eventually the point for the source at the image `gA z i` of a level `i` of `TA z`, read by
`D.R`, at the first differs from the point for the source at the image `gA' z' i'` of a level
`i'` of `TA' z'`, read by `D'.R`, at the second: they tend to `z` and `z'` as points of `ℂ`. -/
theorem eventually_ghostLevelPoint_some_fA_ne_some_fA
    (D : (S.S d).ReadingsAndCentres TA gA SB fB) (q : (S.S d).ι → ℕ → ℝ × ℝ)
    (D' : (S.S d).ReadingsAndCentres TA' gA' SB' fB') (q' : (S.S d).ι → ℕ → ℝ × ℝ)
    {z z' : (S.L d).affine.bubblingZ} (hz : z ≠ z') (i : (TA z).ι) (i' : (TA' z').ι)
    (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p))
    (h' : Tendsto (fun ν ↦ c' ν + ε' ν • w') atTop (𝓝 p')) :
    ∀ᶠ ν in atTop, S.ghostLevelPoint ⟨d, some (gA z i, D.R, q)⟩ c ε w ν ≠
      S.ghostLevelPoint ⟨d, some (gA' z' i', D'.R, q')⟩ c' ε' w' ν :=
  S.eventually_ghostLevelPoint_ne_of_tendsto (S.tendsto_symm_ghostLevelPoint_some_fA D q z i h)
    (S.tendsto_symm_ghostLevelPoint_some_fA D' q' z' i' h') rfl
    (OnePoint.coe_injective.ne (equivRealProdCLM.symm.injective.ne (Subtype.val_injective.ne hz)))

/-- **Points of ghost levels from trees at bubbling points of the two charts.** For readings and
centres `D` and `D'` of the tree `S.S d` (`BubbleLevelTree.ReadingsAndCentres`), with trees
`TA z` at the bubbling points of the affine chart and `TB' z'` at those of the chart at `∞` of
`S.L d`, if the rescaled points of two ghost levels converge, then eventually the point for the
source at the image `gA z i` of a level `i` of `TA z`, read by `D.R`, at the first differs from
the point for the source at the image `gB' z' i'` of a level `i'` of `TB' z'`, read by `D'.R`, at
the second: they tend to `z` in the affine chart and to `z'` read in the chart at `∞`, which
differ (`SphereBubbleTreeLimit.coe_ne_invChart_symm_of_mem_bubblingZ`). -/
theorem eventually_ghostLevelPoint_some_fA_ne_some_fB
    (D : (S.S d).ReadingsAndCentres TA gA SB fB) (q : (S.S d).ι → ℕ → ℝ × ℝ)
    (D' : (S.S d).ReadingsAndCentres SA' fA' TB' gB') (q' : (S.S d).ι → ℕ → ℝ × ℝ)
    (z : (S.L d).affine.bubblingZ) (z' : (S.L d).atInfty.bubblingZ) (i : (TA z).ι)
    (i' : (TB' z').ι) (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p))
    (h' : Tendsto (fun ν ↦ c' ν + ε' ν • w') atTop (𝓝 p')) :
    ∀ᶠ ν in atTop, S.ghostLevelPoint ⟨d, some (gA z i, D.R, q)⟩ c ε w ν ≠
      S.ghostLevelPoint ⟨d, some (gB' z' i', D'.R, q')⟩ c' ε' w' ν :=
  S.eventually_ghostLevelPoint_ne_of_tendsto (S.tendsto_symm_ghostLevelPoint_some_fA D q z i h)
    (S.tendsto_symm_ghostLevelPoint_some_fB_of_mem D' q' z' i' h') rfl
    (SphereBubbleTreeLimit.coe_ne_invChart_symm_of_mem_bubblingZ z.property z'.property)

/-- **Points of ghost levels from trees at distinct bubbling points of the chart at `∞`.** For
readings and centres `D` and `D'` of the tree `S.S d` (`BubbleLevelTree.ReadingsAndCentres`),
with trees `TB z` and `TB' z` at the bubbling points `z` of the chart at `∞` of `S.L d`, and
distinct bubbling points `z ≠ z'`, if the rescaled points of two ghost levels converge, then
eventually the point for the source at the image `gB z i` of a level `i` of `TB z`, read by
`D.R`, at the first differs from the point for the source at the image `gB' z' i'` of a level
`i'` of `TB' z'`, read by `D'.R`, at the second: they tend to `z` and `z'`, both read in the
chart at `∞`. -/
theorem eventually_ghostLevelPoint_some_fB_ne_some_fB
    (D : (S.S d).ReadingsAndCentres SA fA TB gB) (q : (S.S d).ι → ℕ → ℝ × ℝ)
    (D' : (S.S d).ReadingsAndCentres SA' fA' TB' gB') (q' : (S.S d).ι → ℕ → ℝ × ℝ)
    {z z' : (S.L d).atInfty.bubblingZ} (hz : z ≠ z') (i : (TB z).ι) (i' : (TB' z').ι)
    (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p))
    (h' : Tendsto (fun ν ↦ c' ν + ε' ν • w') atTop (𝓝 p')) :
    ∀ᶠ ν in atTop, S.ghostLevelPoint ⟨d, some (gB z i, D.R, q)⟩ c ε w ν ≠
      S.ghostLevelPoint ⟨d, some (gB' z' i', D'.R, q')⟩ c' ε' w' ν :=
  S.eventually_ghostLevelPoint_ne_of_tendsto
    (S.tendsto_symm_ghostLevelPoint_some_fB_of_mem D q z i h)
    (S.tendsto_symm_ghostLevelPoint_some_fB_of_mem D' q' z' i' h') rfl
    (OnePoint.isOpenEmbedding_invChart_symm.injective.ne
      (equivRealProdCLM.symm.injective.ne (Subtype.val_injective.ne hz)))

section

/-! ### The points of the ghost levels are eventually not those of the trees -/

variable {Ks' Kt' : ℕ → ℝ × ℝ → M → ℝ} {J₀' : SmoothAlmostComplexStructure I M}
  {u' : ℕ → ℝ × ℝ → M} {s₀' : ℕ → ℝ × ℝ} {ε₀' : ℕ → ℝ} {w₀' : ℝ × ℝ} {m' : ℝ} {z' : ℝ × ℝ}

/-- **The points of a ghost level from the children of a component are eventually not those of a
tree at a bubbling point of the affine chart.** Let `T'` be a tree of levels whose roots converge
to `z'`, such as a tree at a bubbling point of the affine chart of the limit of the component
`a'`, and let the rescaled points `c ν + ε ν • w` tend to `p`. If `d ≠ a'`, or if `p`, read in the
chart at `∞`, is not the point `z'` of `ℂ`, that is, if `z' = p⁻¹` in `ℂ` fails whenever `p ≠ 0`,
then for every level `j'` of `T'` and every point `w'`, eventually the point of the ghost level at
`w` for the source `⟨d, none⟩` differs from the point of `S.f ν a'` at the rescaling of `w'` at
`j'`. -/
theorem eventually_prodMk_val_f_ghostLevelPoint_none_ne_g_coe_levelRescale {a' : Fin S.k}
    {c : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w p : ℝ × ℝ} (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p))
    (hne : d ≠ a' ∨
      (equivRealProdCLM.symm p ≠ 0 → equivRealProdCLM.symm z' ≠ (equivRealProdCLM.symm p)⁻¹))
    (T' : SmoothTwoForm.BubbleTreeLevels ω Ks' Kt' J₀' e u' (IsConvergentRoot z') s₀' ε₀' w₀' m')
    (j' : T'.ι) (w' : ℝ × ℝ) :
    ∀ᶠ ν in atTop, ((S.f ν d : (y ν).domain.V), S.ghostLevelPoint ⟨d, none⟩ c ε w ν) ≠
      ((S.f ν a' : (y ν).domain.V),
        S.g ν a' (equivRealProdCLM.symm (T'.levelRescale j' ν w'))) :=
  S.eventually_prodMk_val_f_ghostLevelPoint_ne_g_of_tendsto (s := ⟨d, none⟩)
    (S.tendsto_symm_ghostLevelPoint_none d h)
    ((OnePoint.continuous_coe.comp equivRealProdCLM.symm.continuous).continuousAt.tendsto.comp
      (T'.tendsto_levelRescale_of_isConvergentRoot j' w'))
    (hne.imp_right fun h ↦ (OnePoint.coe_ne_invChart_symm_of_ne_inv h).symm)

/-- **The points of a ghost level from the children of a component are eventually not those of a
tree at a bubbling point of the chart at `∞`.** Let `T'` be a tree of levels whose roots converge
to `z'`, such as a tree at a bubbling point of the chart at `∞` of the limit of the component
`a'`, and let the rescaled points `c ν + ε ν • w` tend to `p`. If `d ≠ a'` or `p ≠ z'`, then for
every level `j'` of `T'` and every point `w'`, eventually the point of the ghost level at `w` for
the source `⟨d, none⟩` differs from the point of `S.f ν a'` at the rescaling of `w'` at `j'`, in
the chart at `∞`: both are read in that chart, and tend to `p` and `z'`. -/
theorem eventually_prodMk_val_f_ghostLevelPoint_none_ne_g_invChart_symm_levelRescale
    {a' : Fin S.k} {c : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w p : ℝ × ℝ}
    (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p)) (hne : d ≠ a' ∨ p ≠ z')
    (T' : SmoothTwoForm.BubbleTreeLevels ω Ks' Kt' J₀' e u' (IsConvergentRoot z') s₀' ε₀' w₀' m')
    (j' : T'.ι) (w' : ℝ × ℝ) :
    ∀ᶠ ν in atTop, ((S.f ν d : (y ν).domain.V), S.ghostLevelPoint ⟨d, none⟩ c ε w ν) ≠
      ((S.f ν a' : (y ν).domain.V),
        S.g ν a' (invChart.symm (equivRealProdCLM.symm (T'.levelRescale j' ν w')))) :=
  S.eventually_prodMk_val_f_ghostLevelPoint_ne_g_of_tendsto (s := ⟨d, none⟩)
    (S.tendsto_symm_ghostLevelPoint_none d h)
    ((OnePoint.continuous_invChart_symm.comp
      equivRealProdCLM.symm.continuous).continuousAt.tendsto.comp
      (T'.tendsto_levelRescale_of_isConvergentRoot j' w'))
    (hne.imp_right fun h e ↦ h (equivRealProdCLM.symm.injective
      (OnePoint.isOpenEmbedding_invChart_symm.injective e)))

/-- **The points of a ghost level from the root of a component's tree are eventually not those of
a tree at a bubbling point of the affine chart.** Let `D` be readings and centres of the tree
`S.S d`, `T'` a tree of levels whose roots converge to `z'`, such as a tree at a bubbling point of
the affine chart of the limit of the component `a'`, and let the rescaled points `c ν + ε ν • w`
tend to `p`. If `d ≠ a'` or `p ≠ z'`, then for every level `j'` of `T'` and every point `w'`,
eventually the point of the ghost level at `w` for the source at the root of `S.S d` differs from
the point of `S.f ν a'` at the rescaling of `w'` at `j'`: both tend to points of `ℂ`, `p` and
`z'`. -/
theorem eventually_prodMk_val_f_ghostLevelPoint_some_root_ne_g_coe_levelRescale
    (D : (S.S d).ReadingsAndCentres SA fA SB fB) (q : (S.S d).ι → ℕ → ℝ × ℝ) {a' : Fin S.k}
    {c : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w p : ℝ × ℝ} (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p))
    (hne : d ≠ a' ∨ p ≠ z')
    (T' : SmoothTwoForm.BubbleTreeLevels ω Ks' Kt' J₀' e u' (IsConvergentRoot z') s₀' ε₀' w₀' m')
    (j' : T'.ι) (w' : ℝ × ℝ) :
    ∀ᶠ ν in atTop, ((S.f ν d : (y ν).domain.V),
        S.ghostLevelPoint ⟨d, some ((S.S d).root, D.R, q)⟩ c ε w ν) ≠
      ((S.f ν a' : (y ν).domain.V),
        S.g ν a' (equivRealProdCLM.symm (T'.levelRescale j' ν w'))) :=
  S.eventually_prodMk_val_f_ghostLevelPoint_ne_g_of_tendsto (s := ⟨d, some ((S.S d).root, D.R, q)⟩)
    (S.tendsto_symm_ghostLevelPoint_some_root D q h)
    ((OnePoint.continuous_coe.comp equivRealProdCLM.symm.continuous).continuousAt.tendsto.comp
      (T'.tendsto_levelRescale_of_isConvergentRoot j' w'))
    (hne.imp_right fun h e ↦ h (equivRealProdCLM.symm.injective (OnePoint.coe_injective e)))

/-- **The points of a ghost level from the root of a component's tree are eventually not those of
a tree at a bubbling point of the chart at `∞`.** Let `D` be readings and centres of the tree
`S.S d`, `T'` a tree of levels whose roots converge to `z'`, such as a tree at a bubbling point of
the chart at `∞` of the limit of the component `a'`, and let the rescaled points `c ν + ε ν • w`
tend to `p`. If `d ≠ a'`, or if the point `p` of `ℂ` is not `z'` read in the chart at `∞`, that is,
if `p = z'⁻¹` in `ℂ` fails whenever `z' ≠ 0`, then for every level `j'` of `T'` and every point
`w'`, eventually the point of the ghost level at `w` for the source at the root of `S.S d` differs
from the point of `S.f ν a'` at the rescaling of `w'` at `j'`, in the chart at `∞`. -/
theorem eventually_prodMk_val_f_ghostLevelPoint_some_root_ne_g_invChart_symm_levelRescale
    (D : (S.S d).ReadingsAndCentres SA fA SB fB) (q : (S.S d).ι → ℕ → ℝ × ℝ) {a' : Fin S.k}
    {c : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w p : ℝ × ℝ} (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p))
    (hne : d ≠ a' ∨
      (equivRealProdCLM.symm z' ≠ 0 → equivRealProdCLM.symm p ≠ (equivRealProdCLM.symm z')⁻¹))
    (T' : SmoothTwoForm.BubbleTreeLevels ω Ks' Kt' J₀' e u' (IsConvergentRoot z') s₀' ε₀' w₀' m')
    (j' : T'.ι) (w' : ℝ × ℝ) :
    ∀ᶠ ν in atTop, ((S.f ν d : (y ν).domain.V),
        S.ghostLevelPoint ⟨d, some ((S.S d).root, D.R, q)⟩ c ε w ν) ≠
      ((S.f ν a' : (y ν).domain.V),
        S.g ν a' (invChart.symm (equivRealProdCLM.symm (T'.levelRescale j' ν w')))) :=
  S.eventually_prodMk_val_f_ghostLevelPoint_ne_g_of_tendsto (s := ⟨d, some ((S.S d).root, D.R, q)⟩)
    (S.tendsto_symm_ghostLevelPoint_some_root D q h)
    ((OnePoint.continuous_invChart_symm.comp
      equivRealProdCLM.symm.continuous).continuousAt.tendsto.comp
      (T'.tendsto_levelRescale_of_isConvergentRoot j' w'))
    (hne.imp_right OnePoint.coe_ne_invChart_symm_of_ne_inv)

/-- **The points of a ghost level from a tree at a bubbling point of the affine chart are
eventually not those of a tree at a bubbling point of the affine chart.** Let `D` be readings and
centres of the tree `S.S d` whose trees `TA z` have roots converging to `zA z`, and `T'` a tree of
levels whose roots converge to `z'`, such as trees at bubbling points of the affine charts of the
limits of the components `d` and `a'`. If `d ≠ a'` or `zA z ≠ z'`, then for every level `i` of
`TA z`, centres `c ν`, scales `ε ν` and a point `w` whose rescaled points converge, every level
`j'` of `T'` and every point `w'`, eventually the point of the ghost level at `w` for the source
at `gA z i` differs from the point of `S.f ν a'` at the rescaling of `w'` at `j'`: both tend to
points of `ℂ`, `zA z` and `z'` (`tendsto_symm_ghostLevelPoint_some_fA`). -/
theorem eventually_prodMk_val_f_ghostLevelPoint_some_fA_ne_g_coe_levelRescale
    {TA : (z : A) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uA (IsConvergentRoot (zA z))
      (s₀A z) (ε₀A z) (zA z) (mA z)} {gA : ∀ z, (TA z).ι → (S.S d).ι}
    (D : (S.S d).ReadingsAndCentres TA gA SB fB) (q : (S.S d).ι → ℕ → ℝ × ℝ) (z : A)
    (i : (TA z).ι) {a' : Fin S.k} {c : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w p : ℝ × ℝ}
    (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p)) (hne : d ≠ a' ∨ zA z ≠ z')
    (T' : SmoothTwoForm.BubbleTreeLevels ω Ks' Kt' J₀' e u' (IsConvergentRoot z') s₀' ε₀' w₀' m')
    (j' : T'.ι) (w' : ℝ × ℝ) :
    ∀ᶠ ν in atTop, ((S.f ν d : (y ν).domain.V),
        S.ghostLevelPoint ⟨d, some (gA z i, D.R, q)⟩ c ε w ν) ≠
      ((S.f ν a' : (y ν).domain.V),
        S.g ν a' (equivRealProdCLM.symm (T'.levelRescale j' ν w'))) :=
  S.eventually_prodMk_val_f_ghostLevelPoint_ne_g_of_tendsto (s := ⟨d, some (gA z i, D.R, q)⟩)
    (S.tendsto_symm_ghostLevelPoint_some_fA D q z i h)
    ((OnePoint.continuous_coe.comp equivRealProdCLM.symm.continuous).continuousAt.tendsto.comp
      (T'.tendsto_levelRescale_of_isConvergentRoot j' w'))
    (hne.imp_right fun h e ↦ h (equivRealProdCLM.symm.injective (OnePoint.coe_injective e)))

/-- **The points of a ghost level from a tree at a bubbling point of the affine chart are
eventually not those of a tree at a bubbling point of the chart at `∞`.** Let `D` be readings and
centres of the tree `S.S d` whose trees `TA z` have roots converging to `zA z`, a bubbling point
of the affine chart of the limit `S.L d`, and `T'` a tree of levels whose roots converge to a
bubbling point `z'` of the chart at `∞` of the limit of the component `a'`. For every level `i`
of `TA z`, centres `c ν`, scales `ε ν` and a point `w` whose rescaled points converge, every level
`j'` of `T'` and every point `w'`, eventually the point of the ghost level at `w` for the source
at `gA z i` differs from the point of `S.f ν a'` at the rescaling of `w'` at `j'`, in the chart at
`∞`: for `d = a'`, the two tend to distinct points of the Riemann sphere
(`SphereBubbleTreeLimit.coe_ne_invChart_symm_of_mem_bubblingZ`). -/
theorem eventually_prodMk_val_f_ghostLevelPoint_some_fA_ne_g_invChart_symm_levelRescale
    {TA : (z : A) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uA (IsConvergentRoot (zA z))
      (s₀A z) (ε₀A z) (zA z) (mA z)} {gA : ∀ z, (TA z).ι → (S.S d).ι}
    (D : (S.S d).ReadingsAndCentres TA gA SB fB) (q : (S.S d).ι → ℕ → ℝ × ℝ) (z : A)
    (hz : zA z ∈ (S.L d).affine.bubblingZ) (i : (TA z).ι) {a' : Fin S.k}
    (hz' : z' ∈ (S.L a').atInfty.bubblingZ) {c : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w p : ℝ × ℝ}
    (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p))
    (T' : SmoothTwoForm.BubbleTreeLevels ω Ks' Kt' J₀' e u' (IsConvergentRoot z') s₀' ε₀' w₀' m')
    (j' : T'.ι) (w' : ℝ × ℝ) :
    ∀ᶠ ν in atTop, ((S.f ν d : (y ν).domain.V),
        S.ghostLevelPoint ⟨d, some (gA z i, D.R, q)⟩ c ε w ν) ≠
      ((S.f ν a' : (y ν).domain.V),
        S.g ν a' (invChart.symm (equivRealProdCLM.symm (T'.levelRescale j' ν w')))) := by
  refine S.eventually_prodMk_val_f_ghostLevelPoint_ne_g_of_tendsto (s := ⟨d, some (gA z i, D.R, q)⟩)
    (S.tendsto_symm_ghostLevelPoint_some_fA D q z i h)
    ((OnePoint.continuous_invChart_symm.comp
      equivRealProdCLM.symm.continuous).continuousAt.tendsto.comp
      (T'.tendsto_levelRescale_of_isConvergentRoot j' w')) ?_
  rcases eq_or_ne d a' with rfl | h
  · exact .inr (SphereBubbleTreeLimit.coe_ne_invChart_symm_of_mem_bubblingZ hz hz')
  · exact .inl h

/-- **The points of a ghost level from a tree at a bubbling point of the chart at `∞` are
eventually not those of a tree at a bubbling point of the affine chart.** Let `D` be readings and
centres of the tree `S.S d` whose trees `TB z` have roots converging to `zB z`, a bubbling point
of the chart at `∞` of the limit `S.L d`, and `T'` a tree of levels whose roots converge to a
bubbling point `z'` of the affine chart of the limit of the component `a'`. For every level `i`
of `TB z`, centres `c ν`, scales `ε ν` and a point `w` whose rescaled points converge, every level
`j'` of `T'` and every point `w'`, eventually the point of the ghost level at `w` for the source
at `gB z i` differs from the point of `S.f ν a'` at the rescaling of `w'` at `j'`: for `d = a'`,
the two tend to distinct points of the Riemann sphere
(`SphereBubbleTreeLimit.coe_ne_invChart_symm_of_mem_bubblingZ`). The limit of the first
(`tendsto_symm_ghostLevelPoint_some_fB`) needs `zB z ≠ 0`, which holds since the limits of a
`SphereComponentLimits` do not bubble at `∞` (`SphereComponentLimits.zero_notMem_atInfty_Z`). -/
theorem eventually_prodMk_val_f_ghostLevelPoint_some_fB_ne_g_coe_levelRescale
    {TB : (z : B) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uB (IsConvergentRoot (zB z))
      (s₀B z) (ε₀B z) (zB z) (mB z)} {gB : ∀ z, (TB z).ι → (S.S d).ι}
    (D : (S.S d).ReadingsAndCentres SA fA TB gB) (q : (S.S d).ι → ℕ → ℝ × ℝ) (z : B)
    (hz : zB z ∈ (S.L d).atInfty.bubblingZ) (i : (TB z).ι) {a' : Fin S.k}
    (hz' : z' ∈ (S.L a').affine.bubblingZ) {c : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w p : ℝ × ℝ}
    (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p))
    (T' : SmoothTwoForm.BubbleTreeLevels ω Ks' Kt' J₀' e u' (IsConvergentRoot z') s₀' ε₀' w₀' m')
    (j' : T'.ι) (w' : ℝ × ℝ) :
    ∀ᶠ ν in atTop, ((S.f ν d : (y ν).domain.V),
        S.ghostLevelPoint ⟨d, some (gB z i, D.R, q)⟩ c ε w ν) ≠
      ((S.f ν a' : (y ν).domain.V),
        S.g ν a' (equivRealProdCLM.symm (T'.levelRescale j' ν w'))) := by
  have hz0 : zB z ≠ 0 := fun e ↦
    SphereBubbleTreeLimit.equivRealProdCLM_symm_ne_zero_of_mem_atInfty_bubblingZ
      (S.zero_notMem_atInfty_Z d) hz (by rw [e, map_zero])
  refine S.eventually_prodMk_val_f_ghostLevelPoint_ne_g_of_tendsto (s := ⟨d, some (gB z i, D.R, q)⟩)
    (S.tendsto_symm_ghostLevelPoint_some_fB D q z hz0 i h)
    ((OnePoint.continuous_coe.comp equivRealProdCLM.symm.continuous).continuousAt.tendsto.comp
      (T'.tendsto_levelRescale_of_isConvergentRoot j' w')) ?_
  rcases eq_or_ne d a' with rfl | h
  · exact .inr (SphereBubbleTreeLimit.coe_ne_invChart_symm_of_mem_bubblingZ hz' hz).symm
  · exact .inl h

/-- **The points of a ghost level from a tree at a bubbling point of the chart at `∞` are
eventually not those of a tree at a bubbling point of the chart at `∞`.** Let `D` be readings and
centres of the tree `S.S d` whose trees `TB z` have roots converging to `zB z ≠ 0`, and `T'` a
tree of levels whose roots converge to `z'`, such as trees at bubbling points of the charts at
`∞` of the limits of the components `d` and `a'`. If `d ≠ a'` or `zB z ≠ z'`, then for every
level `i` of `TB z`, centres `c ν`, scales `ε ν` and a point `w` whose rescaled points converge,
every level `j'` of `T'` and every point `w'`, eventually the point of the ghost level at `w` for
the source at `gB z i` differs from the point of `S.f ν a'` at the rescaling of `w'` at `j'`, in
the chart at `∞`: both are read in that chart, and tend to `zB z` and `z'`
(`tendsto_symm_ghostLevelPoint_some_fB`). -/
theorem eventually_prodMk_val_f_ghostLevelPoint_some_fB_ne_g_invChart_symm_levelRescale
    {TB : (z : B) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uB (IsConvergentRoot (zB z))
      (s₀B z) (ε₀B z) (zB z) (mB z)} {gB : ∀ z, (TB z).ι → (S.S d).ι}
    (D : (S.S d).ReadingsAndCentres SA fA TB gB) (q : (S.S d).ι → ℕ → ℝ × ℝ) (z : B)
    (hz : zB z ≠ 0) (i : (TB z).ι) {a' : Fin S.k} {c : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w p : ℝ × ℝ}
    (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p)) (hne : d ≠ a' ∨ zB z ≠ z')
    (T' : SmoothTwoForm.BubbleTreeLevels ω Ks' Kt' J₀' e u' (IsConvergentRoot z') s₀' ε₀' w₀' m')
    (j' : T'.ι) (w' : ℝ × ℝ) :
    ∀ᶠ ν in atTop, ((S.f ν d : (y ν).domain.V),
        S.ghostLevelPoint ⟨d, some (gB z i, D.R, q)⟩ c ε w ν) ≠
      ((S.f ν a' : (y ν).domain.V),
        S.g ν a' (invChart.symm (equivRealProdCLM.symm (T'.levelRescale j' ν w')))) :=
  S.eventually_prodMk_val_f_ghostLevelPoint_ne_g_of_tendsto (s := ⟨d, some (gB z i, D.R, q)⟩)
    (S.tendsto_symm_ghostLevelPoint_some_fB D q z hz i h)
    ((OnePoint.continuous_invChart_symm.comp
      equivRealProdCLM.symm.continuous).continuousAt.tendsto.comp
      (T'.tendsto_levelRescale_of_isConvergentRoot j' w'))
    (hne.imp_right fun h e ↦ h (equivRealProdCLM.symm.injective
      (OnePoint.isOpenEmbedding_invChart_symm.injective e)))

end

/-! ### The points of a ghost level and of a tree at a bubbling point, on that tree -/

/-- **The points of a ghost level from a tree at a bubbling point of the affine chart are
eventually not the points of the same tree.** Let `D` be readings and centres of the tree `S.S d`
whose trees `TA z` have roots converging to `zA z`, let `i` and `j` be levels of `TA z`, and let
the rescaled points `c ν + ε ν • w` tend to `p`, so that the readings at `i` of the points of the
ghost level at `w` for the source at `gA z i` tend to `p`. Let `w'` be a point that is not a
bubbling point of `j`. Suppose that `p ≠ w'` if `i = j`, and that `p` is not the place of a child
of `i` that is an ancestor of `j`, or `j` itself. Then eventually the point of the ghost level
differs from the point of `S.f ν d` at the rescaling of `w'` at `j`, in the affine chart: the two
are points of one tree of levels that it tells apart
(`SmoothTwoForm.BubbleTreeLevels.eventually_levelRescale_ne_of_tendsto`). -/
theorem eventually_ghostLevelPoint_some_fA_ne_g_coe_levelRescale
    {TA : (z : A) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uA (IsConvergentRoot (zA z))
      (s₀A z) (ε₀A z) (zA z) (mA z)} {gA : ∀ z, (TA z).ι → (S.S d).ι}
    (D : (S.S d).ReadingsAndCentres TA gA SB fB) (q : (S.S d).ι → ℕ → ℝ × ℝ) (z : A)
    {i j : (TA z).ι} {c : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w p w' : ℝ × ℝ}
    (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p)) (hw' : w' ∉ (TA z).Z j)
    (hij : i = j → p ≠ w')
    (hp : ∀ b, (TA z).parent b = Option.some i → IsAncestor (TA z).parent b j → (TA z).w b ≠ p) :
    ∀ᶠ ν in atTop, S.ghostLevelPoint ⟨d, some (gA z i, D.R, q)⟩ c ε w ν ≠
      S.g ν d (equivRealProdCLM.symm ((TA z).levelRescale j ν w')) := by
  have hε := (TA z).eventually_ε_ne_zero_of_isConvergentRoot
  filter_upwards [(TA z).eventually_levelRescale_ne_of_tendsto hε (y' := fun _ ↦ w') h
      tendsto_const_nhds hij hp (fun _ hc _ e ↦ hw' (e ▸ (TA z).mapsTo_w j hc)),
    (TA z).eventually_ε_mul_ε'_ne_zero (hε i)] with ν hν hn e
  rw [S.ghostLevelPoint_some_fA D q z i c ε w hn] at e
  exact hν (equivRealProdCLM.symm.injective (OnePoint.coe_injective ((S.g ν d).injective e)))

/-- **The points of a ghost level from a tree at a bubbling point of the chart at `∞` are
eventually not the points of the same tree.** Let `D` be readings and centres of the tree `S.S d`
whose trees `TB z` have roots converging to `zB z`, let `i` and `j` be levels of `TB z`, and let
the rescaled points `c ν + ε ν • w` tend to `p`. Let `w'` be a point that is not a bubbling point
of `j`. Suppose that `p ≠ w'` if `i = j`, and that `p` is not the place of a child of `i` that is
an ancestor of `j`, or `j` itself. Then eventually the point of the ghost level at `w` for the
source at `gB z i` differs from the point of `S.f ν d` at the rescaling of `w'` at `j`, in the
chart at `∞`: read in that chart, the first is the rescaling of `c ν + ε ν • w` at `i`
(`ghostLevelPoint_some_fB`), and the tree tells the two rescalings apart
(`SmoothTwoForm.BubbleTreeLevels.eventually_levelRescale_ne_of_tendsto`). -/
theorem eventually_ghostLevelPoint_some_fB_ne_g_invChart_symm_levelRescale
    {TB : (z : B) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uB (IsConvergentRoot (zB z))
      (s₀B z) (ε₀B z) (zB z) (mB z)} {gB : ∀ z, (TB z).ι → (S.S d).ι}
    (D : (S.S d).ReadingsAndCentres SA fA TB gB) (q : (S.S d).ι → ℕ → ℝ × ℝ) (z : B)
    {i j : (TB z).ι} {c : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w p w' : ℝ × ℝ}
    (h : Tendsto (fun ν ↦ c ν + ε ν • w) atTop (𝓝 p)) (hw' : w' ∉ (TB z).Z j)
    (hij : i = j → p ≠ w')
    (hp : ∀ b, (TB z).parent b = Option.some i → IsAncestor (TB z).parent b j → (TB z).w b ≠ p) :
    ∀ᶠ ν in atTop, S.ghostLevelPoint ⟨d, some (gB z i, D.R, q)⟩ c ε w ν ≠
      S.g ν d (invChart.symm (equivRealProdCLM.symm ((TB z).levelRescale j ν w'))) := by
  have hε := (TB z).eventually_ε_ne_zero_of_isConvergentRoot
  filter_upwards [(TB z).eventually_levelRescale_ne_of_tendsto hε (y' := fun _ ↦ w') h
      tendsto_const_nhds hij hp (fun _ hc _ e ↦ hw' (e ▸ (TB z).mapsTo_w j hc)),
    (TB z).eventually_ε_mul_ε'_ne_zero (hε i)] with ν hν hn e
  rw [S.ghostLevelPoint_some_fB D q z i c ε w hn] at e
  have e' := congrArg invChart ((S.g ν d).injective e)
  rw [OnePoint.invChart_coe, inv_inv, OnePoint.invChart_invChart_symm] at e'
  exact hν (equivRealProdCLM.symm.injective e')


end SymplecticGeometry.Floer.Trajectory.SphereComponentLimits

end
