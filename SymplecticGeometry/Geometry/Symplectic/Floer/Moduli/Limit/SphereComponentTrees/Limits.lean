/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.RootComponentsAt
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.ChildPlacement
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Forest
import SymplecticGeometry.Combinatorics.ParentForest

/-!
# The limits of the sphere components of a sequence of trajectories

This file defines `SymplecticGeometry.Floer.Trajectory.SphereComponentLimits`, the data of the
limits of the sphere components of a sequence `y ν` of Floer trajectories with a chain of levels:
one forest `Fin k` of components with parent map `p`, numbered in each `y ν` by `f ν`, on fixed
levels with converging attachment coordinates; for each component `a` its reparametrizations
`g ν a`, its limit `L a` (`Trajectory.SphereBubbleTreeLimit`) and a tree `S a` of spheres `u a`
of that limit in which the children of `a` have their places; gaps of the levels; and the
convergence of the energies of the root components at every point of a level, with their
descendants, to the total energies of their limits. It is the part of
`Trajectory.SphereComponentTrees` (`Limit/SphereComponentTrees/Basic.lean`) that does not depend
on the subsequence, the limits of the levels or the bounds; a
`SymplecticGeometry.Floer.BubblingLimit.ChainLimit` holds one too.

## Main definitions

* `Trajectory.SphereComponentLimits`: the structure above.
* `Trajectory.SphereComponentLimits.HasNonconstSphereBelow`: a component below which, in its own
  tree or in the tree of a descendant, some sphere is not constant.
* `Trajectory.SphereComponentLimits.compStrictMono`: the same data along a subsequence.
* `Trajectory.SphereComponentLimits.ghostLevelPoint`: the point of a component named by a point of
  the plane of a ghost level read from a source of the points of a merged tree, with its unfolding
  lemmas and its reading along a subsequence (`ghostLevelPoint_compStrictMono`); the other
  results on it are in `SphereComponentGhostPoints.lean`.

## Main results

* `Trajectory.SphereComponentLimits.le_sum_isAncestor_totalEnergy`: on stable trajectories, the
  total energies of the limits of a component and of its descendants add up to at least the
  energy quantum of spheres.
* `Trajectory.SphereComponentLimits.hasNonconstSphereBelow_of_isStable`: on stable trajectories,
  every component has a sphere below it that is not constant.
* `Trajectory.SphereComponentLimits.HasNonconstSphereBelow.of_not_imp`: a statement that can fail
  at a component only when all the spheres below it are constant holds at a component with a
  non-constant sphere below it.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Filter Function OnePoint Set Topology
open SymplecticGeometry (complexCurveOrientation IsConvergentRoot)
open TauCeti (SmoothTwoForm SmoothAlmostComplexStructure IsAncestor)

namespace SymplecticGeometry.Floer.Trajectory

open MeasureTheory Metric TauCeti NodalGluing
open scoped Manifold TauCeti.ComplexManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
/-- **The limits of the sphere components of a sequence of trajectories.** Given trajectories
`y ν` with levels `j : Fin N`, the level `j` on the cylinder `c ν j` with the shift `τ ν j`, and a
lower bound `δ` for the masses of the limits of the components, this structure holds a forest
`Fin k` with parent map `p`, equivalences `f ν` between `Fin k` and the sphere components of
`y ν` carrying `p` to their parent map, levels `i a` and attachment limits `(s₀ a, t₀ a)` of the
components, pseudoholomorphic Möbius maps `g ν a` sending `∞` to the node of `f ν a` toward its
parent, gaps `0 < η a`, limits `L a` of the components `f ν a` read through `g ν a`, with masses
at least `δ`, that do not bubble at `∞` and whose values there are the limits of those of the
components, trees `S a` of the `L a` with spheres `u a`, in which the children of each `a` have
their places (`isChildPlacement`), and positive gaps `η' j` of the levels,
such that, for every level `j` and every `z`, the sum over the root components `a` with `i a = j`,
`s₀ a = z.1` and `t₀ a = z.2` (`rootComponentsAt p i s₀ t₀ j z`) of the energies of `f ν a` and
its descendants tends to the sum of the total energies of the limits of the same components
(`tendsto_sum`).

It is the part of `SphereComponentTrees` that does not involve the subsequence, the limits of the
levels or the bounds `θ`, `θ'`; `SymplecticGeometry.Floer.BubblingLimit.ChainLimit` holds one
too. -/
structure SphereComponentLimits {σ : JHSimplex ω n}
    {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
    {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
    {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
    (e : M → F) (δ : ℝ) (y : ℕ → Trajectory σ γx γy β) {N : ℕ}
    (c : ∀ ν, Fin N → Fin ((y ν).domain.length + 1)) (τ : ℕ → Fin N → ℝ) where
  /-- The number of sphere components. -/
  k : ℕ
  /-- The parent map of the forest of the sphere components. -/
  p : Fin k → Option (Fin k)
  /-- The numbering of the sphere components of `y ν` by `Fin k`. -/
  f : ∀ ν, Fin k ≃ {v // v ∉ range (y ν).domain.cylinders}
  /-- The level of each component. -/
  i : Fin k → Fin N
  /-- The limit of the `s`-coordinate of the attachment point of each component, relative to the
  shift of its level. -/
  s₀ : Fin k → ℝ
  /-- The limit of the `t`-coordinate of the attachment point of each component. -/
  t₀ : Fin k → AddCircle (1 : ℝ)
  /-- The reparametrizations of the components. -/
  g : ℕ → Fin k → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ
  /-- The gaps of the limits of the components. -/
  η : Fin k → ℝ
  /-- The limits of the components. -/
  L : ∀ a, SphereBubbleTreeLimit e δ (η a) y (fun ν ↦ f ν a) (fun ν ↦ g ν a)
  /-- The trees of spheres of the limits of the components. -/
  S : Fin k → BubbleLevelTree 0
  /-- The spheres of the trees `S`. -/
  u : ∀ d, (S d).ι → OnePoint ℂ → M
  /-- The gaps of the levels. -/
  η' : Fin N → ℝ
  /-- `f ν` carries `p` to the parent map of the components of `y ν`. -/
  parent_eq (ν : ℕ) (a : Fin k) : (y ν).domain.parent (f ν a) = (p a).map (f ν)
  /-- Each component is attached to the cylinder of its level. -/
  attachedIndex_eq (ν : ℕ) (a : Fin k) : (y ν).domain.attachedIndex (f ν a) = c ν (i a)
  /-- The shifted `s`-coordinates of the attachment points tend to `s₀`. -/
  tendsto_attachmentPoint_fst (a : Fin k) :
    Tendsto (fun ν ↦ (OnePoint.cylinderCoord
      ((y ν).domain.attachmentPoint (f ν a))).1 - τ ν (i a)) atTop (𝓝 (s₀ a))
  /-- The `t`-coordinates of the attachment points tend to `t₀`. -/
  tendsto_attachmentPoint_snd (a : Fin k) :
    Tendsto (fun ν ↦ (OnePoint.cylinderCoord
      ((y ν).domain.attachmentPoint (f ν a))).2) atTop (𝓝 (t₀ a))
  /-- `g ν a` sends `∞` to the node of `f ν a` toward its parent. -/
  g_apply_infty (ν : ℕ) (a : Fin k) :
    g ν a ∞ = (flagPoint (y ν).domain.data ((y ν).domain.parentDart (f ν a))).2
  /-- The reparametrizations are pseudoholomorphic. -/
  isPseudoholomorphic_g (ν : ℕ) (a : Fin k) :
    IsPseudoholomorphic OnePoint.almostComplexStructure OnePoint.almostComplexStructure (g ν a)
  /-- The gaps of the limits of the components are positive. -/
  η_pos (a : Fin k) : 0 < η a
  /-- The limits of the components do not bubble at `∞`. -/
  zero_notMem_atInfty_Z (a : Fin k) : (0 : ℝ × ℝ) ∉ (L a).atInfty.Z
  /-- The values of the components at `∞` tend to those of their limits. -/
  tendsto_sphereMap (a : Fin k) :
    Tendsto (fun ν ↦ (y ν).sphereMap (f ν a).property (g ν a ∞)) atTop (𝓝 ((L a).w₀ ∞))
  /-- `S d`, with the spheres `u d`, is a tree of spheres of `L d`. -/
  isBubbleLevelTreeOf (d : Fin k) : (L d).IsBubbleLevelTreeOf (S d) (u d)
  /-- The children of each component have their places in its tree `S a`
  (`SphereBubbleTreeLimit.IsChildPlacement`, along the whole sequence): a child `b`, with
  `p b = some a`, is given by its node on `f ν a`, read through `g ν a`, and by the value at `∞`
  of its own limit, the limit of its values at its node toward `a`. -/
  isChildPlacement (a : Fin k) : (L a).IsChildPlacement (S a) (u a)
    (fun (b : {b // p b = Option.some a}) ν ↦
      (g ν a).symm ((y ν).domain.flagPointToward (f ν a) (f ν b.val)))
    (fun b ↦ (L b.val).w₀ ∞) id
  /-- The gaps of the levels are positive. -/
  η'_pos (j : Fin N) : 0 < η' j
  /-- The energies of the root components at a point of a level, with their descendants,
  tend to the total energies of their limits. -/
  tendsto_sum (j : Fin N) (z : ℝ × ℝ) :
    Tendsto (fun ν ↦ ∑ a ∈ rootComponentsAt p i s₀ t₀ j z,
        ∑ d with IsAncestor p a d, (y ν).sphereEnergy (f ν d).property) atTop
      (𝓝 (∑ a ∈ rootComponentsAt p i s₀ t₀ j z, ∑ d with IsAncestor p a d, (L d).totalEnergy))

namespace SphereComponentLimits

omit [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F]

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)} {e : M → F} {δ : ℝ}
  {y : ℕ → Trajectory σ γx γy β} {N : ℕ} {c : ∀ ν, Fin N → Fin ((y ν).domain.length + 1)}
  {τ : ℕ → Fin N → ℝ}

/-- The forest of the limits of the sphere components has no cycles: the numbering `f 0` carries
it to the parent map of the sphere components of `y 0`, which has none. -/
theorem wellFounded_p (h : SphereComponentLimits e δ y c τ) :
    WellFounded fun a b ↦ h.p a = Option.some b :=
  wellFounded_parent_of_parent_eq_map (h.f 0) (h.parent_eq 0) (y 0).domain.wellFounded_parent

/-- A component that is no component's parent in the forest `p` numbers, in each `y ν`, a sphere
component that is no sphere component's parent. -/
theorem parent_ne_of_forall_p_ne (h : SphereComponentLimits e δ y c τ) {w : Fin h.k}
    (hw : ∀ b, h.p b ≠ Option.some w) (ν : ℕ) (u : {v // v ∉ range (y ν).domain.cylinders}) :
    (y ν).domain.parent u ≠ Option.some (h.f ν w) :=
  parent_ne_of_parent_eq_map_of_forall_parent_ne (h.f ν).bijective (h.parent_eq ν) hw u

/-- **The attachment points of a component, lifted to the plane.** For a component `a` whose
attachment limits `(s₀ a, t₀ a)` are the point `z` of the plane, read on the cylinder, there are
points `Y ν` of the plane that tend to `z` and give the attachment point of `f ν a` in cylinder
coordinates, shifted by `τ ν (i a)` (`TrajectoryDomain.IsAttachmentLift`). -/
theorem exists_lift_attachmentPoint (h : SphereComponentLimits e δ y c τ) (a : Fin h.k)
    {z : ℝ × ℝ} (hs : h.s₀ a = z.1) (ht : h.t₀ a = z.2) :
    ∃ Y : ℕ → ℝ × ℝ, TrajectoryDomain.IsAttachmentLift (fun ν ↦ (y ν).domain)
      (fun ν ↦ h.f ν a) (fun ν ↦ τ ν (h.i a)) z Y :=
  TrajectoryDomain.exists_isAttachmentLift_of_tendsto
    (hs ▸ h.tendsto_attachmentPoint_fst a) (ht ▸ h.tendsto_attachmentPoint_snd a)

open Classical in
/-- **The limit energy below a component is at least the quantum.** Let every `y ν` be stable,
and let every nonconstant pseudoholomorphic sphere for the almost complex structures of `σ` have
energy at least `ħ`. For every component `a` of the forest `p`, the total energies of the limits
of `a` and of its descendants add up to at least `ħ`. The argument is that of
`Trajectory.IsStable.le_energyOn`, carried to the limit: a leaf below `a` numbers a leaf of each
`y ν`, which carries the quantum. -/
theorem le_sum_isAncestor_totalEnergy (h : SphereComponentLimits e δ y c τ)
    (hy : ∀ ν, (y ν).IsStable) {ħ : ℝ} (hħ : σ.IsSphereEnergyQuantum ħ) (a : Fin h.k) :
    ħ ≤ ∑ d with IsAncestor h.p a d, (h.L d).totalEnergy := by
  obtain ⟨w, haw, hw⟩ := exists_isAncestor_forall_parent_ne h.wellFounded_p a
  refine ge_of_tendsto' (tendsto_finsetSum _ fun d _ ↦ (h.L d).tendsto_sphereEnergy_totalEnergy)
    fun ν ↦ ?_
  calc ħ ≤ (y ν).sphereEnergy (h.f ν w).property :=
        (hy ν).le_sphereEnergy_of_forall_parent_ne hħ (h.parent_ne_of_forall_p_ne hw ν)
    _ ≤ _ :=
        Finset.single_le_sum (f := fun d ↦ (y ν).sphereEnergy (h.f ν d).property)
          (fun d _ ↦ (y ν).sphereEnergy_nonneg _)
          (by simpa using haw)

/-- **A component with a non-constant sphere below it.** Some sphere `h.u d c` of the tree of `a`
or of one of its descendants `d` is not constant. On stable trajectories every component has one
(`hasNonconstSphereBelow_of_isStable`). -/
def HasNonconstSphereBelow (h : SphereComponentLimits e δ y c τ) (a : Fin h.k) : Prop :=
  ∃ d, IsAncestor h.p a d ∧ ∃ c, ∀ m, h.u d c ≠ fun _ ↦ m

theorem hasNonconstSphereBelow_def (h : SphereComponentLimits e δ y c τ) (a : Fin h.k) :
    h.HasNonconstSphereBelow a ↔ ∃ d, IsAncestor h.p a d ∧ ∃ c, ∀ m, h.u d c ≠ fun _ ↦ m :=
  Iff.rfl

/-- A component has no non-constant sphere below it exactly when every sphere of the trees of it
and of its descendants is constant. -/
theorem not_hasNonconstSphereBelow_iff (h : SphereComponentLimits e δ y c τ) (a : Fin h.k) :
    ¬h.HasNonconstSphereBelow a ↔ ∀ d, IsAncestor h.p a d → ∀ c, ∃ m, h.u d c = fun _ ↦ m := by
  simp [hasNonconstSphereBelow_def]

/-- **A proposition that fails only where the spheres below are constant.** If `P` fails only
when every sphere of the trees of `a` and of its descendants is constant, then `P` holds at a
component `a` with a non-constant sphere below it. -/
theorem HasNonconstSphereBelow.of_not_imp {h : SphereComponentLimits e δ y c τ} {a : Fin h.k}
    (ha : h.HasNonconstSphereBelow a) {P : Prop}
    (hP : ¬P → ∀ d, IsAncestor h.p a d → ∀ c, ∃ m, h.u d c = fun _ ↦ m) : P :=
  by_contra fun hnP ↦ (h.not_hasNonconstSphereBelow_iff a).2 (hP hnP) ha

open Classical in
/-- **Below every component some limit sphere is not constant.** Let `ω` be closed, `M` be
compact and Hausdorff, and every `y ν` be stable. Every component `a` of the forest `p` has a
non-constant sphere below it: the energies of the spheres of the trees of `a` and of its
descendants add up to the total energies of the limits
(`sum_isAncestor_sum_energy_eq_sum_totalEnergy`), hence to at least a positive energy quantum
(`le_sum_isAncestor_totalEnergy`, `JHSimplex.exists_pos_isSphereEnergyQuantum`), while a
constant sphere has energy `0`. -/
theorem hasNonconstSphereBelow_of_isStable [I.Boundaryless] [CompactSpace M] [T2Space M]
    (h : SphereComponentLimits e δ y c τ) (hω : ω.IsClosed) (hy : ∀ ν, (y ν).IsStable)
    (a : Fin h.k) : h.HasNonconstSphereBelow a := by
  obtain ⟨ħ, hħ0, hħ⟩ := σ.exists_pos_isSphereEnergyQuantum hω
  by_contra hc
  have hle := h.le_sum_isAncestor_totalEnergy hy hħ a
  rw [← sum_isAncestor_sum_energy_eq_sum_totalEnergy σ h.parent_eq h.L h.isBubbleLevelTreeOf a,
    Finset.sum_eq_zero fun d hd ↦ Finset.sum_eq_zero fun c _ ↦ ?_] at hle
  · exact hle.not_gt hħ0
  obtain ⟨m, hm⟩ := (h.not_hasNonconstSphereBelow_iff a).1 hc d (Finset.mem_filter.1 hd).2 c
  rw [hm, SmoothTwoForm.energy_const]

/-- **The limits of the sphere components along a subsequence.** The same forest, levels,
attachment limits, gaps and trees of spheres, with the numberings `f`, the reparametrizations `g`
and the limits `L` read along a strictly monotone `χ` (`SphereBubbleTreeLimit.compStrictMono`). -/
@[expose] noncomputable def compStrictMono (h : SphereComponentLimits e δ y c τ) {χ : ℕ → ℕ}
    (hχ : StrictMono χ) :
    SphereComponentLimits e δ (fun ν ↦ y (χ ν)) (fun ν ↦ c (χ ν)) (fun ν ↦ τ (χ ν)) where
  k := h.k
  p := h.p
  f ν := h.f (χ ν)
  i := h.i
  s₀ := h.s₀
  t₀ := h.t₀
  g ν := h.g (χ ν)
  η := h.η
  L a := (h.L a).compStrictMono hχ
  S := h.S
  u := h.u
  η' := h.η'
  parent_eq ν := h.parent_eq (χ ν)
  attachedIndex_eq ν := h.attachedIndex_eq (χ ν)
  tendsto_attachmentPoint_fst a := (h.tendsto_attachmentPoint_fst a).comp hχ.tendsto_atTop
  tendsto_attachmentPoint_snd a := (h.tendsto_attachmentPoint_snd a).comp hχ.tendsto_atTop
  g_apply_infty ν := h.g_apply_infty (χ ν)
  isPseudoholomorphic_g ν := h.isPseudoholomorphic_g (χ ν)
  η_pos := h.η_pos
  zero_notMem_atInfty_Z a := by simpa using h.zero_notMem_atInfty_Z a
  tendsto_sphereMap a := by
    rw [SphereBubbleTreeLimit.compStrictMono_w₀]
    exact (h.tendsto_sphereMap a).comp hχ.tendsto_atTop
  isBubbleLevelTreeOf d := (h.isBubbleLevelTreeOf d).compStrictMono hχ
  isChildPlacement a := by
    simpa only [SphereBubbleTreeLimit.compStrictMono_w₀] using
      ((h.isChildPlacement a).comp hχ.tendsto_atTop).compStrictMono hχ
  η'_pos := h.η'_pos
  tendsto_sum j z := by
    simpa only [SphereBubbleTreeLimit.compStrictMono_totalEnergy, Function.comp_def] using
      (h.tendsto_sum j z).comp hχ.tendsto_atTop

variable (h : SphereComponentLimits e δ y c τ) {χ : ℕ → ℕ} (hχ : StrictMono χ)

@[simp]
theorem compStrictMono_p : (h.compStrictMono hχ).p = h.p :=
  rfl

@[simp]
theorem compStrictMono_f : (h.compStrictMono hχ).f = fun ν ↦ h.f (χ ν) :=
  rfl

@[simp]
theorem compStrictMono_i : (h.compStrictMono hχ).i = h.i :=
  rfl

@[simp]
theorem compStrictMono_s₀ : (h.compStrictMono hχ).s₀ = h.s₀ :=
  rfl

@[simp]
theorem compStrictMono_t₀ : (h.compStrictMono hχ).t₀ = h.t₀ :=
  rfl

@[simp]
theorem compStrictMono_g : (h.compStrictMono hχ).g = fun ν ↦ h.g (χ ν) :=
  rfl

@[simp]
theorem compStrictMono_η : (h.compStrictMono hχ).η = h.η :=
  rfl

@[simp]
theorem compStrictMono_L (a : Fin (h.compStrictMono hχ).k) :
    (h.compStrictMono hχ).L a = (h.L a).compStrictMono hχ :=
  rfl

@[simp]
theorem compStrictMono_S : (h.compStrictMono hχ).S = h.S :=
  rfl

@[simp]
theorem compStrictMono_u : (h.compStrictMono hχ).u = h.u :=
  rfl

@[simp]
theorem compStrictMono_η' : (h.compStrictMono hχ).η' = h.η' :=
  rfl

@[simp]
theorem hasNonconstSphereBelow_compStrictMono {a : Fin (h.compStrictMono hχ).k} :
    (h.compStrictMono hχ).HasNonconstSphereBelow a ↔ h.HasNonconstSphereBelow a :=
  Iff.rfl

/-! ### The points of the ghost levels -/

/-- **The point of a ghost level.** For a source `⟨d, s⟩` of the points of the merged trees of
the trees `h.S`, centres `c ν` and scales `ε ν` of a level, and a point `w` of the plane, the point
of the component `h.f ν d` at step `ν` named by the rescaled point `c ν + ε ν • w`: through
`h.g ν d`, the point of the Riemann sphere that the rescaled point is in the chart at `∞` if
`s = none`, and, if `s = some (c₀, Rd, q)`, a point of `ℂ` whose reading `Rd c₀ ν` is the
rescaled point when there is one, chosen by `Function.invFunOn` on the points of `ℂ`.

The choice for `s = some (c₀, Rd, q)` never takes `∞` when a point of `ℂ` has the same reading.
So for the readings of a `BubbleLevelTree.ReadingsAndCentres` at an image `fB z i` of a level of a
tree at a bubbling point of the chart at `∞`, where the reading sends `↑0` and `∞` to the same
point, at a step at which the rescaling at `i` of the rescaled point is `0` the point is `↑0`, not
the node `∞` (`ghostLevelPoint_some_fB`). -/
noncomputable def ghostLevelPoint (s : MergedTreeSource h.S) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ)
    (w : ℝ × ℝ) (ν : ℕ) : OnePoint ℂ :=
  h.g ν s.1 (s.2.elim (invChart.symm (Complex.equivRealProdCLM.symm (c ν + ε ν • w))) fun r ↦
    Function.invFunOn (r.2.1 r.1 ν) (Set.range ((↑) : ℂ → OnePoint ℂ)) (c ν + ε ν • w))

theorem ghostLevelPoint_def (s : MergedTreeSource h.S) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ)
    (w : ℝ × ℝ) (ν : ℕ) :
    h.ghostLevelPoint s c ε w ν =
      h.g ν s.1 (s.2.elim (invChart.symm (Complex.equivRealProdCLM.symm (c ν + ε ν • w))) fun r ↦
        Function.invFunOn (r.2.1 r.1 ν) (Set.range ((↑) : ℂ → OnePoint ℂ)) (c ν + ε ν • w)) :=
  (rfl)

/-- For the source `⟨d, none⟩`, the point of a ghost level is the rescaled point `c ν + ε ν • w`,
read in the chart at `∞` and carried to `h.f ν d` by `h.g ν d`. -/
@[simp]
theorem ghostLevelPoint_none (d : Fin h.k) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ) (ν : ℕ) :
    h.ghostLevelPoint ⟨d, none⟩ c ε w ν =
      h.g ν d (invChart.symm (Complex.equivRealProdCLM.symm (c ν + ε ν • w))) :=
  (rfl)

/-- For the source `⟨d, some (c₀, Rd, q)⟩`, the point of a ghost level is `h.g ν d` of the point
that `Function.invFunOn` picks on the points of `ℂ` for the reading `Rd c₀ ν` at the rescaled
point `c ν + ε ν • w`. -/
@[simp]
theorem ghostLevelPoint_some (d : Fin h.k) (c₀ : (h.S d).ι)
    (Rd : (h.S d).ι → ℕ → OnePoint ℂ → ℝ × ℝ) (q : (h.S d).ι → ℕ → ℝ × ℝ) (c : ℕ → ℝ × ℝ)
    (ε : ℕ → ℝ) (w : ℝ × ℝ) (ν : ℕ) :
    h.ghostLevelPoint ⟨d, Option.some (c₀, Rd, q)⟩ c ε w ν =
      h.g ν d (Function.invFunOn (Rd c₀ ν) (Set.range ((↑) : ℂ → OnePoint ℂ)) (c ν + ε ν • w)) :=
  (rfl)

/-- **The point of a ghost level along a subsequence.** For the data read along `χ`, the point
of a ghost level from the source `s` read along `χ`, with centres and scales read along `χ`, is at
step `ν` the point of the ghost level of the data from `s` at step `χ ν`. -/
theorem ghostLevelPoint_compStrictMono (s : MergedTreeSource h.S) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ)
    (w : ℝ × ℝ) (ν : ℕ) :
    (h.compStrictMono hχ).ghostLevelPoint (s.comp χ) (c ∘ χ) (ε ∘ χ) w ν =
      h.ghostLevelPoint s c ε w (χ ν) := by
  -- `erw`: `s.comp χ` is taken as a source of `(h.compStrictMono hχ).S`, which is `h.S` only
  -- after unfolding `compStrictMono`.
  erw [ghostLevelPoint_def, ghostLevelPoint_def, MergedTreeSource.comp_def]
  obtain ⟨d, _ | _⟩ := s <;> rfl
end SphereComponentLimits

end SymplecticGeometry.Floer.Trajectory

end
