/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.MovingPoint
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeSubsequence
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Parent
import TauCeti.Topology.Compactification.OnePoint.Nhds
import TauCeti.Topology.Sequences.Basic

/-!
# The level of a tree of spheres on which a child component is seen at a finite point

Let `a` be a sphere component of Floer trajectories, read in a chart, and `T` a tree of spheres
of these readings at a bubbling point `z` of their limit, as a
`SymplecticGeometry.Floer.ChartBubbleTreeLimit` gives. Let `b` be a child of `a` whose point on
`a`, read in the chart, is `y ν`. Each level `i` of `T` has composed centres
`cₙ = T.s i n + T.ε i n • T.s' i n` and scales `κₙ = T.ε i n * T.ε' i n`, and reads the point
`y ν` as `κ_ν⁻¹ • (y ν - c_ν)` (`TauCeti.SmoothTwoForm.BubbleTreeLevels.levelCoord`). This file
finds, along a subsequence, the level of `T` that sees `y` at a finite point off its bubbling
points, or the neck of `T` in which `y` falls.

## The descent through the levels

Along one subsequence, the reading of `y` at every level converges in the one-point
compactification of the plane (`OnePoint.instFirstCountableTopology`,
`Set.Countable.exists_strictMono_forall_tendsto`). Go down from the root of `T`. If the reading
at a level tends to a point off the bubbling points of the level, stop: the level sees `y` at that
point. If it tends to `∞`, stop: at the root, `y` falls in the neck between the bubbling point `z`
of the limit of `a` and the root of `T`; at another level, in the neck between that level and its
parent. If it tends to a bubbling point `q` of the level, go on to the child level at `q`
(`BubbleTreeLevels.surjOn_w`). As the parent map of `T` is well founded, the descent stops
(`WellFounded.not_rel_apply_succ`). This is the comparison of a point with the centres and scales
of the levels in the proof of Theorem 5.3.1 of McDuff and Salamon, where the scales of the bubbles
are compared with the distances between their centres.

At a level that sees `y` at `q`, the readings of `a` at `y ν` tend to the sphere of the level at
`q` (`TauCeti.SmoothTwoForm.BubbleTreeSpheres.tendsto_apply_sphere`). As the value of `b` at its
node toward `a` is the value of `a` at its node toward `b`, both points being one point of the
domain
(`SymplecticGeometry.Floer.PreTrajectory.sphereMap_flagPoint_parentDart_of_parent_eq_some`),
the limit of `b` at that node, `∞` in the reparametrizations of
`Floer.Trajectory.exists_pos_forall_exists_strictMono_parent_eq_nonempty_sphereBubbleTreeLimit`,
is that value of the sphere of the level.

The energy of `b` is not a part of the mass of `a` at `z`: that mass is the limit of the energy
of `a` alone near `z`, and it is the sum of the energies of the spheres of `T`
(`TauCeti.SmoothTwoForm.BubbleTreeSpheres.eq_sum_energy`). So attaching the limit of `b` to the
level found here leaves that identity unchanged.

The statements take a countable family of points, one for each child, and give one subsequence
for all of them, so that the children that are placed on the same level at the same point can be
grouped.

## Main results

* `TauCeti.SmoothTwoForm.BubbleTreeLevels.exists_strictMono_level`: along one subsequence, every
  point of the family is seen at a finite point off the bubbling points of some level, or falls in
  the neck above the root, or in the neck between a level and its child at a bubbling point.
* `TauCeti.SmoothTwoForm.BubbleTreeSpheres.exists_strictMono_level`: the same, with the limit of
  the maps at the points in the first case.
* `TauCeti.SmoothTwoForm.BubbleTreeSpheres.exists_strictMono_level_and_eq_sphere`: the same for an
  attached balanced tree, with the limit of the maps at the points in the neck cases too, given
  the limits in the necks along every subsequence. The neck limits of trees of the readings of a
  sphere component and of trees of shifted cylinders supply these.
* `SymplecticGeometry.Floer.Trajectory.exists_strictMono_level_of_parent_eq_some`: for children of
  a sphere component, the limit of each child at its node toward the parent, in the first case, is
  the value of the sphere of the level at the point.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function Metric OnePoint Set Topology TauCeti NodalGluing
open Complex (equivRealProdCLM)
open SymplecticGeometry (IsConvergentRoot)
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F] {ω : SmoothTwoForm I M}
  {J₀ : SmoothAlmostComplexStructure I M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ} {e : M → F}
  {u : ℕ → ℝ × ℝ → M} {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {s₀ : ℕ → ℝ × ℝ}
  {ε₀ : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ}

namespace BubbleTreeLevels

variable (T : BubbleTreeLevels ω Ks Kt J₀ e u P s₀ ε₀ w₀ m)

/-- **The level that sees a point at a finite point, or the neck in which it falls.** For a
countable family of sequences `y k` of points of the plane, there is one subsequence `φ` along
which, for every `k`, one of the following holds, where `T.levelCoord i n` reads a point at the
level `i` of `T`:

* there is a level `i` at which the readings of `y k` tend to a point `q` that is not a bubbling
  point of `i`;
* the readings of `y k` at the root of `T` tend to `∞`;
* there is a level `i` at which the readings of `y k` tend to a bubbling point `T.w j` of `i`,
  `j` being the child of `i` at that point, while the readings at `j` tend to `∞`.

The level is found by going down from the root, from a level to its child at the bubbling point
to which the readings tend; the parent map of `T` is well founded, so this stops. -/
theorem exists_strictMono_level {κ : Type*} [Countable κ] (y : κ → ℕ → ℝ × ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
      (∃ i, ∃ q ∉ T.Z i, Tendsto (fun n ↦ T.levelCoord i (φ n) (y k (φ n))) atTop (𝓝 q)) ∨
      Tendsto (fun n ↦ ‖T.levelCoord T.root (φ n) (y k (φ n))‖) atTop atTop ∨
      ∃ i j, T.parent j = Option.some i ∧ T.w j ∈ T.Z i ∧
        Tendsto (fun n ↦ T.levelCoord i (φ n) (y k (φ n))) atTop (𝓝 (T.w j)) ∧
        Tendsto (fun n ↦ ‖T.levelCoord j (φ n) (y k (φ n))‖) atTop atTop := by
  classical
  -- Along one subsequence, every reading converges in the one-point compactification.
  obtain ⟨φ, hφ, hlim⟩ := Set.countable_univ.exists_strictMono_forall_tendsto isCompact_univ
    (g := fun n (ki : κ × T.ι) ↦ ((T.levelCoord ki.2 n (y ki.1 n) : ℝ × ℝ) : OnePoint (ℝ × ℝ)))
    fun _ _ _ ↦ mem_univ _
  choose ζ _ hζ using fun ki ↦ hlim ki (mem_univ ki)
  refine ⟨φ, hφ, fun k ↦ ?_⟩
  -- A reading that tends to `∞` has norms that tend to `∞`; one that does not converges.
  have hinf (i : T.ι) (h : ζ (k, i) = ∞) :
      Tendsto (fun n ↦ ‖T.levelCoord i (φ n) (y k (φ n))‖) atTop atTop := by
    have h' := hζ (k, i)
    rw [h] at h'
    exact tendsto_norm_cobounded_atTop.comp (tendsto_coe_infty_iff_tendsto_cobounded.1 h')
  have hfin (i : T.ι) {q : ℝ × ℝ} (h : ζ (k, i) = q) :
      Tendsto (fun n ↦ T.levelCoord i (φ n) (y k (φ n))) atTop (𝓝 q) := by
    have h' := hζ (k, i)
    rw [h] at h'
    exact isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 h'
  by_cases hroot : ζ (k, T.root) = ∞
  · exact .inr (.inl (hinf _ hroot))
  by_contra hcon
  simp only [not_or, not_exists, not_and] at hcon
  obtain ⟨hA, -, hC⟩ := hcon
  -- Every level whose reading stays finite has a child whose reading stays finite.
  have hnext (i : {i // ζ (k, i) ≠ ∞}) :
      ∃ j : {i // ζ (k, i) ≠ ∞}, T.parent j = Option.some i := by
    obtain ⟨q, hq⟩ := OnePoint.ne_infty_iff_exists.1 i.property
    have hqZ : q ∈ T.Z i := by_contra fun h ↦ hA i q h (hfin i hq.symm)
    obtain ⟨j, hj, rfl⟩ := T.surjOn_w i hqZ
    exact ⟨⟨j, fun h ↦ hC i j hj hqZ (hfin i hq.symm) (hinf j h)⟩, hj⟩
  choose nx hnx using hnext
  obtain ⟨n, hn⟩ := WellFounded.not_rel_apply_succ
    (h := InvImage.wf Subtype.val T.wellFounded_parent) fun n ↦ nx^[n] ⟨T.root, hroot⟩
  exact hn (by rw [iterate_succ_apply']; exact hnx _)

end BubbleTreeLevels

namespace BubbleTreeSpheres

/-- **The level that sees a point, with the limit of the maps there.** Let `T` be a tree of
spheres of the maps `uₙ` whose roots converge to `c` (`SymplecticGeometry.IsConvergentRoot`),
with an inducing `e`, and `y k` a countable family of sequences of points of the plane at which
the values `uₙ (y k n)` tend to `v k`. Then there is one subsequence `φ` along which, for every
`k`, one of the alternatives of `TauCeti.SmoothTwoForm.BubbleTreeLevels.exists_strictMono_level`
holds; in the first, the readings of `y k` at a level `i` tend to a point `q` off its bubbling
points, and `v k` is the value of the sphere of `i` at `q`, read in the complex coordinate
`Complex.equivRealProdCLM`. -/
theorem exists_strictMono_level [T2Space M] {c : ℝ × ℝ}
    (T : BubbleTreeSpheres ω Ks Kt J₀ e u (IsConvergentRoot c) s₀ ε₀ w₀ m) (he : IsInducing e)
    {κ : Type*} [Countable κ] (y : κ → ℕ → ℝ × ℝ) {v : κ → M}
    (hv : ∀ k, Tendsto (fun n ↦ u n (y k n)) atTop (𝓝 (v k))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
      (∃ i, ∃ q ∉ T.Z i, Tendsto (fun n ↦ T.levelCoord i (φ n) (y k (φ n))) atTop (𝓝 q) ∧
        v k = T.sphere i (equivRealProdCLM.symm q)) ∨
      Tendsto (fun n ↦ ‖T.levelCoord T.root (φ n) (y k (φ n))‖) atTop atTop ∨
      ∃ i j, T.parent j = Option.some i ∧ T.w j ∈ T.Z i ∧
        Tendsto (fun n ↦ T.levelCoord i (φ n) (y k (φ n))) atTop (𝓝 (T.w j)) ∧
        Tendsto (fun n ↦ ‖T.levelCoord j (φ n) (y k (φ n))‖) atTop atTop := by
  obtain ⟨φ, hφ, h⟩ := T.toBubbleTreeLevels.exists_strictMono_level y
  refine ⟨φ, hφ, fun k ↦ (h k).imp_left fun ⟨i, q, hq, hy⟩ ↦ ⟨i, q, hq, hy, ?_⟩⟩
  -- Along `φ`, the tree `T` is a tree of the maps `u ∘ φ`, at whose level `i` the moving-point
  -- lemma gives the limit of `u (φ n) (y k (φ n))`.
  have hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄,
      IsConvergentRoot c s ε w → IsConvergentRoot c (s ∘ φ) (ε ∘ φ) w :=
    fun _ _ _ h ↦ h.comp_tendsto hφ.tendsto_atTop
  have hlim := (T.compStrictMono hφ hP).tendsto_apply_sphere he i
    (((T.compStrictMono hφ hP).prop i).eventually_pos.mono fun _ h ↦ h.ne')
    (y := fun n ↦ y k (φ n)) (q := q) (by simpa using hy) hq
  refine tendsto_nhds_unique (f := fun n ↦ u (φ n) (y k (φ n)))
    ((hv k).comp hφ.tendsto_atTop) ?_
  simpa using hlim

/-- **The level or the neck that sees a point, with the limit of the maps there.** Let `T` be a
tree of spheres of the maps `uₙ` whose roots converge to `c`, balanced for `η`, whose spheres are
attached to each other, with an inducing `e`, and `y k` a countable family of sequences of points
tending to `c` at which the values `uₙ (y k n)` tend to `v k`. Suppose that, along every
subsequence `φ` and for every tree `T'` of the maps `u ∘ φ` balanced for `η`, the values after `e`
at points in the neck above the root of `T'` tend to the root sphere at `∞`, and those at points
in the neck between a level `i` and its child level `j` tend to the sphere of `i` at `T'.w j`.

Then there is one subsequence `φ` along which, for every `k`, one of the alternatives of
`TauCeti.SmoothTwoForm.BubbleTreeSpheres.exists_strictMono_level` holds, with, in the root neck,
`v k` the value of the root sphere at `∞`, and in the neck below `j`, `v k` the value of the
sphere of `i` at `T.w j` and of the sphere of `j` at `∞`. -/
theorem exists_strictMono_level_and_eq_sphere [T2Space M] {c : ℝ × ℝ} {η : ℝ}
    (T : BubbleTreeSpheres ω Ks Kt J₀ e u (IsConvergentRoot c) s₀ ε₀ w₀ m) (he : IsInducing e)
    (hTb : T.IsBalanced η) (hTa : T.IsAttached T.sphere)
    {κ : Type*} [Countable κ] {y : κ → ℕ → ℝ × ℝ} (hyc : ∀ k, Tendsto (y k) atTop (𝓝 c))
    {v : κ → M} (hv : ∀ k, Tendsto (fun n ↦ u n (y k n)) atTop (𝓝 (v k)))
    (hroot : ∀ ⦃φ : ℕ → ℕ⦄, StrictMono φ →
      ∀ T' : BubbleTreeSpheres ω (Ks ∘ φ) (Kt ∘ φ) J₀ e (u ∘ φ) (IsConvergentRoot c) (s₀ ∘ φ)
        (ε₀ ∘ φ) w₀ m, T'.IsBalanced η → ∀ ⦃y' : ℕ → ℝ × ℝ⦄, Tendsto y' atTop (𝓝 c) →
      Tendsto (fun n ↦ ‖T'.levelCoord T'.root n (y' n)‖) atTop atTop →
      Tendsto (fun n ↦ e (u (φ n) (y' n))) atTop (𝓝 (e (T'.sphere T'.root ∞))))
    (hchild : ∀ ⦃φ : ℕ → ℕ⦄, StrictMono φ →
      ∀ T' : BubbleTreeSpheres ω (Ks ∘ φ) (Kt ∘ φ) J₀ e (u ∘ φ) (IsConvergentRoot c) (s₀ ∘ φ)
        (ε₀ ∘ φ) w₀ m, T'.IsBalanced η → ∀ ⦃i j : T'.ι⦄, T'.parent j = Option.some i →
      ∀ ⦃y' : ℕ → ℝ × ℝ⦄, Tendsto (fun n ↦ T'.levelCoord i n (y' n)) atTop (𝓝 (T'.w j)) →
      Tendsto (fun n ↦ ‖T'.levelCoord j n (y' n)‖) atTop atTop →
      Tendsto (fun n ↦ e (u (φ n) (y' n))) atTop
        (𝓝 (e (T'.sphere i (equivRealProdCLM.symm (T'.w j)))))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
      (∃ i, ∃ q ∉ T.Z i, Tendsto (fun n ↦ T.levelCoord i (φ n) (y k (φ n))) atTop (𝓝 q) ∧
        v k = T.sphere i (equivRealProdCLM.symm q)) ∨
      (Tendsto (fun n ↦ ‖T.levelCoord T.root (φ n) (y k (φ n))‖) atTop atTop ∧
        v k = T.sphere T.root ∞) ∨
      ∃ i j, T.parent j = Option.some i ∧ T.w j ∈ T.Z i ∧
        Tendsto (fun n ↦ T.levelCoord i (φ n) (y k (φ n))) atTop (𝓝 (T.w j)) ∧
        Tendsto (fun n ↦ ‖T.levelCoord j (φ n) (y k (φ n))‖) atTop atTop ∧
        v k = T.sphere i (equivRealProdCLM.symm (T.w j)) ∧ v k = T.sphere j ∞ := by
  obtain ⟨φ, hφ, h⟩ := T.exists_strictMono_level he y hv
  -- Along `φ`, the values converge to `e (v k)`, and `T` is a tree of the maps `u ∘ φ`, balanced
  -- for `η`.
  have hve (k : κ) : Tendsto (fun n ↦ e (u (φ n) (y k (φ n)))) atTop (𝓝 (e (v k))) :=
    (he.continuous.tendsto _).comp ((hv k).comp hφ.tendsto_atTop)
  have hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄,
      IsConvergentRoot c s ε w → IsConvergentRoot c (s ∘ φ) (ε ∘ φ) w :=
    fun _ _ _ h ↦ h.comp_tendsto hφ.tendsto_atTop
  have hTb' := (T.isBalanced_compStrictMono_iff hφ hP).2 hTb
  refine ⟨φ, hφ, fun k ↦ (h k).imp id (Or.imp (fun hr ↦ ⟨hr, ?_⟩)
    fun ⟨i, j, hij, hwj, hi, hj⟩ ↦ ⟨i, j, hij, hwj, hi, hj, ?_⟩)⟩
  · -- In the root neck, the values tend to the root sphere at `∞`.
    have hlim := hroot hφ (T.compStrictMono hφ hP) hTb' ((hyc k).comp hφ.tendsto_atTop)
      (hr.congr fun n ↦ congrArg norm
        (T.levelCoord_compStrictMono hφ hP T.root n (y k (φ n))).symm)
    rw [compStrictMono_sphere] at hlim
    exact he.injective (tendsto_nhds_unique (hve k) hlim)
  · -- In the neck below `j`, the values tend to the sphere of `i` at `T.w j`.
    have hlim := hchild hφ (T.compStrictMono hφ hP) hTb' hij
      (by simpa only [compStrictMono_toBubbleTreeLevels,
        BubbleTreeLevels.levelCoord_compStrictMono, BubbleTreeLevels.compStrictMono_w,
        comp_def] using hi)
      (by simpa only [compStrictMono_toBubbleTreeLevels,
        BubbleTreeLevels.levelCoord_compStrictMono, comp_def] using hj)
    simp only [compStrictMono_sphere, compStrictMono_toBubbleTreeLevels,
      BubbleTreeLevels.compStrictMono_w] at hlim
    have hv' := he.injective (tendsto_nhds_unique (hve k) hlim)
    exact ⟨hv', hv'.trans (hTa.apply_infty hij).symm⟩

end BubbleTreeSpheres

end TauCeti.SmoothTwoForm

namespace SymplecticGeometry.Floer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

namespace Trajectory

/-- **The level of a tree of spheres at which children of a component are placed.** Let `x ν` be
trajectories, `a ν` a sphere component of each, read through diffeomorphisms `g ν` of the
Riemann sphere and a chart `c`, and `T` a tree of spheres of these readings whose roots converge
to a point (`SymplecticGeometry.IsConvergentRoot`), as
`SymplecticGeometry.Floer.ChartBubbleTreeLimit` gives at a bubbling point, with an inducing `e`.
Let `b k ν`, for `k` in a countable type, be children of `a ν`, read through `g' k ν` with
their node toward `a ν` at `∞`, whose values there tend to `v k`, and let
`y k ν` be the point of `b k ν` on `a ν` in the chart, eventually.

Then there is one subsequence `φ` along which, for every `k`, one of the following holds, where
`T.levelCoord i n` reads a point at the level `i`:

* the readings of `y k` at a level `i` tend to a point `q` that is not a bubbling point of `i`,
  and `v k`, the value of the limit of the child at `∞`, is the value of the sphere of `i` at `q`;
* the readings at the root of `T` tend to `∞`;
* the readings at a level `i` tend to a bubbling point `T.w j` of `i`, with child level `j`, while
  the readings at `j` tend to `∞`.

In the last two cases the point falls in a neck of `T`. -/
theorem exists_strictMono_level_of_parent_eq_some [T2Space M] {x : ℕ → Trajectory σ γx γy β}
    {a : ∀ ν, {v // v ∉ range (x ν).domain.cylinders}} {κ : Type*} [Countable κ]
    {b : κ → ∀ ν, {v // v ∉ range (x ν).domain.cylinders}}
    (hab : ∀ k ν, (x ν).domain.parent (b k ν) = Option.some (a ν))
    {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
    {g' : κ → ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
    (hg' : ∀ k ν, g' k ν ∞ = (flagPoint (x ν).domain.data ((x ν).domain.parentDart (b k ν))).2)
    {v : κ → M} (hv : ∀ k, Tendsto (fun ν ↦ (x ν).sphereMap (b k ν).property (g' k ν ∞)) atTop
      (𝓝 (v k)))
    {c : ℝ × ℝ → OnePoint ℂ} {y : κ → ℕ → ℝ × ℝ}
    (hy : ∀ k, ∀ᶠ ν in atTop, g ν (c (y k ν)) = (x ν).domain.flagPointToward (a ν) (b k ν))
    {J₀ : SmoothAlmostComplexStructure I M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ} {e : M → F}
    {z : ℝ × ℝ} {s₀ : ℕ → ℝ × ℝ} {ε₀ : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ}
    (T : SmoothTwoForm.BubbleTreeSpheres ω Ks Kt J₀ e
      (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (c y))) (IsConvergentRoot z) s₀ ε₀ w₀ m)
    (he : IsInducing e) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
      (∃ i, ∃ q ∉ T.Z i, Tendsto (fun n ↦ T.levelCoord i (φ n) (y k (φ n))) atTop (𝓝 q) ∧
        v k = T.sphere i (equivRealProdCLM.symm q)) ∨
      Tendsto (fun n ↦ ‖T.levelCoord T.root (φ n) (y k (φ n))‖) atTop atTop ∨
      ∃ i j, T.parent j = Option.some i ∧ T.w j ∈ T.Z i ∧
        Tendsto (fun n ↦ T.levelCoord i (φ n) (y k (φ n))) atTop (𝓝 (T.w j)) ∧
        Tendsto (fun n ↦ ‖T.levelCoord j (φ n) (y k (φ n))‖) atTop atTop :=
  T.exists_strictMono_level he y fun k ↦ (hv k).congr' <| (hy k).mono fun ν h ↦ by
    dsimp only
    -- Both values are those of `x ν` at the node joining `a ν` and `b k ν`.
    rw [hg', h, PreTrajectory.sphereMap_flagPoint_parentDart_of_parent_eq_some _ (hab k ν)]

end Trajectory

end SymplecticGeometry.Floer

end
