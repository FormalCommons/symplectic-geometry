/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEmbedding
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.MovingPoint
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeSubsequence
import TauCeti.Topology.Compactification.OnePoint.Nhds
import TauCeti.Topology.Sequences.Basic

/-!
# The level of a tree of spheres at which a moving point is seen

Let `T` be a tree of levels, or of spheres, of maps `uₙ` of the plane, and `y ν` a sequence of
points of the plane. Each level `i` of `T` has composed centres
`cₙ = T.s i n + T.ε i n • T.s' i n` and scales `κₙ = T.ε i n * T.ε' i n`, and reads the point
`y ν` as `κ_ν⁻¹ • (y ν - c_ν)` (`TauCeti.SmoothTwoForm.BubbleTreeLevels.levelCoord`). This file
finds, along a subsequence, the level of `T` that sees `y` at a finite point off its bubbling
points, or the neck of `T` in which `y` falls, and, for a tree of spheres, the limit of the values
`u ν (y ν)` there. Its results hold for any such tree; `ChildNeck.lean` applies them to the points
at which the children of a sphere component are attached, and `RootComponentLevel.lean` to those
of the root components at a bubbling point of a limit cylinder.

## The descent through the levels

Along one subsequence, the reading of `y` at every level converges in the one-point
compactification of the plane (`OnePoint.instFirstCountableTopology`,
`Set.Countable.exists_strictMono_forall_tendsto`). Go down from the root of `T`. If the reading
at a level tends to a point off the bubbling points of the level, stop: the level sees `y` at that
point. If it tends to `∞`, stop: at the root, `y` falls in the neck above the root of `T`; at
another level, in the neck between that level and its parent. If it tends to a bubbling point `q`
of the level, go on to the child level at `q`
(`BubbleTreeLevels.surjOn_w`). As the parent map of `T` is well founded, the descent stops
(`WellFounded.not_rel_apply_succ`). This is the comparison of a point with the centres and scales
of the levels in the proof of Theorem 5.3.1 of McDuff and Salamon, where the scales of the bubbles
are compared with the distances between their centres.

The statements take a countable family of points and give one subsequence for all of them, so
that the points that are placed on the same level at the same point can be grouped.

## Child components of a sphere component

In `ChildNeck.lean`, `T` is a tree of spheres of the readings of a sphere component `a` of Floer
trajectories in a chart, at a bubbling point `z` of their limit, as a
`SymplecticGeometry.Floer.ChartBubbleTreeLimit` gives, and `y ν` is the point on `a`, read in the
chart, of a child `b` of `a`; the neck above the root of `T` is the neck between `z` and the root.
At a level that sees `y` at `q`, the readings of `a` at `y ν` tend to the sphere of the level at
`q` (`TauCeti.SmoothTwoForm.BubbleTreeSpheres.tendsto_apply_sphere`). As the value of `b` at its
node toward `a` is the value of `a` at its node toward `b`, both points being one point of the
domain
(`SymplecticGeometry.Floer.PreTrajectory.sphereMap_flagPoint_parentDart_of_parent_eq_some`),
the limit of `b` at that node, `∞` in the reparametrizations of
`Floer.Trajectory.exists_pos_forall_exists_strictMono_parent_eq_nonempty_sphereBubbleTreeLimit`,
is that value of the sphere of the level. `ChildNeck.lean` makes this step for a family of
children.

The energy of `b` is not a part of the mass of `a` at `z`: that mass is the limit of the energy
of `a` alone near `z`, and it is the sum of the energies of the spheres of `T`
(`TauCeti.SmoothTwoForm.BubbleTreeSpheres.eq_sum_energy`). So attaching the limit of `b` to the
level found here leaves that identity unchanged.

## Main definitions

* `TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit`: moving points of the plane, with
  a limit of values, are seen at a finite point off the bubbling points of a level of a family of
  levels `S`, or fall in the neck above its root or in the neck between a level and a child, the
  limit being the value there of the spheres of a tree `T` to which a map `f` sends the levels;
  with `T` the tree of levels of `S` and `f = id`, these are maps given for the levels of `S`.

## Main results

* `TauCeti.SmoothTwoForm.BubbleTreeLevels.isLevelOrNeckLimit_compStrictMono_iff`: the placements
  for the levels of `S` read along a subsequence are those of `S` at the steps of the subsequence.
* `TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit.map`: a placement through one map
  of levels is a placement through another that keeps the points, the parent relation and the
  spheres.
* `TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit.exists_level_or_neck`: a placement
  gives the data of a level of `T`, with a limit point at which no child of the level is found,
  or of a neck of `T`, with centres that the points eventually avoid and readings at the level
  above the neck that tend to `∞`.
* `TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit.eventually_ne_levelRescale`: points
  placed along the whole sequence are eventually not the rescalings of a point `w` off the bubbling
  points of a level `i'`, unless they are placed at `i'` with limit `w`.
* `TauCeti.SmoothTwoForm.BubbleTreeLevels.eq_and_eq_of_tendsto_levelCoord`,
  `TauCeti.SmoothTwoForm.BubbleTreeLevels.not_tendsto_levelCoord_of_tendsto_norm_levelCoord` and
  `TauCeti.SmoothTwoForm.BubbleTreeLevels.eq_of_tendsto_norm_levelCoord`: a moving point is seen
  at one point off the bubbling points of one level at most, falls in no neck if it is seen so,
  and falls in one neck at most.
* `TauCeti.SmoothTwoForm.BubbleTreeLevels.exists_strictMono_level`: along one subsequence, every
  point of the family is seen at a finite point off the bubbling points of some level, or falls in
  the neck above the root, or in the neck between a level and its child at a bubbling point.
* `TauCeti.SmoothTwoForm.BubbleTreeSpheres.exists_strictMono_level`: the same, with the limit of
  the maps at the points in the first case.
* `TauCeti.SmoothTwoForm.BubbleTreeSpheres.exists_strictMono_level_and_eq_sphere`: the same for an
  attached balanced tree, with the limit of the maps at the points in the neck cases too, given
  the limits in the necks along every subsequence, as
  `TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit` states with `f = id`. The neck
  limits of trees of the readings of a sphere component and of trees of shifted cylinders supply
  these.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function Metric OnePoint Set Topology TauCeti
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

section Level

variable (T : BubbleTreeLevels ω Ks Kt J₀ e u P s₀ ε₀ w₀ m)

/-- **The level that sees a point at a finite point, or the neck in which it falls.** For a
countable family of sequences `y k` of points of the plane, there is one subsequence `φ` along
which, for every `k`, one of the following holds, where `T.levelCoord i n` reads a point at the
level `i` of `T`:

* there is a level `i` at which the readings of `y k` tend to a point `q` that is not a bubbling
  point of `i`;
* the readings of `y k` at the root of `T` tend to `∞`;
* there is a level `j` with parent `i` such that the readings of `y k` at `i` tend to the point
  `T.w j` of `j`, while the readings at `j` tend to `∞`.

The point `T.w j` of the last case is a bubbling point of `i` (`BubbleTreeLevels.mapsTo_w`).

The level is found by going down from the root, from a level to its child at the bubbling point
to which the readings tend; the parent map of `T` is well founded, so this stops. -/
theorem exists_strictMono_level {κ : Type*} [Countable κ] (y : κ → ℕ → ℝ × ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
      (∃ i, ∃ q ∉ T.Z i, Tendsto (fun n ↦ T.levelCoord i (φ n) (y k (φ n))) atTop (𝓝 q)) ∨
      Tendsto (fun n ↦ ‖T.levelCoord T.root (φ n) (y k (φ n))‖) atTop atTop ∨
      ∃ i j, T.parent j = Option.some i ∧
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
    exact ⟨⟨j, fun h ↦ hC i j hj (hfin i hq.symm) (hinf j h)⟩, hj⟩
  choose nx hnx using hnext
  obtain ⟨n, hn⟩ := WellFounded.not_rel_apply_succ
    (h := InvImage.wf Subtype.val T.wellFounded_parent) fun n ↦ nx^[n] ⟨T.root, hroot⟩
  exact hn (by rw [iterate_succ_apply']; exact hnx _)

end Level

variable (S : BubbleTreeLevels ω Ks Kt J₀ e u P s₀ ε₀ w₀ m) {p : ℝ × ℝ}
  (T : SymplecticGeometry.Floer.BubbleLevelTree p) (U : T.ι → OnePoint ℂ → M) (f : S.ι → T.ι)

/-- **A moving point placed at a level or in a neck of a tree that carries the levels `S`.** Let
`f` send the levels of `S` to those of a tree `T` with spheres `U`. Points `Y n` of the plane, read
along the subsequence `φ`, with a limit `v` of values, are placed in `T` when one of the following
holds:

* their readings at a level `i` of `S` tend to a point `q` that is not a bubbling point of `i`,
  and `v` is the value of the sphere of `f i` at `q`;
* their readings at the root of `S` tend to `∞`, and `v` is the value at `∞` of the sphere of
  `f S.root`: the points fall in the neck above the root of `S`;
* for a level `j` of `S` with parent `i`, the level `f j` of `T` is a child of `f i` found at
  `S.w j`; the readings of the points at `i` tend to `S.w j`, the readings at `j` tend to `∞`,
  and `v` is the value at `S.w j` of the sphere of `f i`, which is also the value at `∞` of the
  sphere of `f j`: the points fall in the neck above `f j`.

The point `S.w j` of the last case is a bubbling point of `i` (`BubbleTreeLevels.mapsTo_w`), and
the centres `S.s' j` of `j` tend to it along every subsequence
(`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_center`), so that case does not record them. With
`T = S.toBubbleLevelTree` and `f = id`, the points are placed in the levels of `S` themselves,
with the maps `U` given for them; the conditions on `f` in the last case then hold by definition.
-/
def IsLevelOrNeckLimit (φ : ℕ → ℕ) (Y : ℕ → ℝ × ℝ) (v : M) : Prop :=
  (∃ i, ∃ q ∉ S.Z i, Tendsto (fun n ↦ S.levelCoord i (φ n) (Y (φ n))) atTop (𝓝 q) ∧
      v = U (f i) (equivRealProdCLM.symm q)) ∨
    (Tendsto (fun n ↦ ‖S.levelCoord S.root (φ n) (Y (φ n))‖) atTop atTop ∧
      v = U (f S.root) ∞) ∨
    ∃ i j, S.parent j = Option.some i ∧ T.parent (f j) = Option.some (f i) ∧
      T.w (f j) = S.w j ∧
      Tendsto (fun n ↦ S.levelCoord i (φ n) (Y (φ n))) atTop (𝓝 (S.w j)) ∧
      Tendsto (fun n ↦ ‖S.levelCoord j (φ n) (Y (φ n))‖) atTop atTop ∧
      v = U (f i) (equivRealProdCLM.symm (S.w j)) ∧ v = U (f j) ∞

variable {S T U f} {φ : ℕ → ℕ} {Y : ℕ → ℝ × ℝ} {v : M}

/-- The three cases of `IsLevelOrNeckLimit`. -/
theorem isLevelOrNeckLimit_iff :
    S.IsLevelOrNeckLimit T U f φ Y v ↔
      (∃ i, ∃ q ∉ S.Z i, Tendsto (fun n ↦ S.levelCoord i (φ n) (Y (φ n))) atTop (𝓝 q) ∧
          v = U (f i) (equivRealProdCLM.symm q)) ∨
        (Tendsto (fun n ↦ ‖S.levelCoord S.root (φ n) (Y (φ n))‖) atTop atTop ∧
          v = U (f S.root) ∞) ∨
        ∃ i j, S.parent j = Option.some i ∧ T.parent (f j) = Option.some (f i) ∧
          T.w (f j) = S.w j ∧
          Tendsto (fun n ↦ S.levelCoord i (φ n) (Y (φ n))) atTop (𝓝 (S.w j)) ∧
          Tendsto (fun n ↦ ‖S.levelCoord j (φ n) (Y (φ n))‖) atTop atTop ∧
          v = U (f i) (equivRealProdCLM.symm (S.w j)) ∧ v = U (f j) ∞ :=
  Iff.rfl

/-- **A placement persists along further subsequences.** -/
theorem IsLevelOrNeckLimit.comp (h : S.IsLevelOrNeckLimit T U f φ Y v) {χ : ℕ → ℕ}
    (hχ : Tendsto χ atTop atTop) : S.IsLevelOrNeckLimit T U f (φ ∘ χ) Y v := by
  rw [isLevelOrNeckLimit_iff] at h ⊢
  rcases h with ⟨i, q, hq, hi, hv⟩ | ⟨hn, hv⟩ | ⟨i, j, hij, hp, hw, hi, hj, hv₁, hv₂⟩
  · exact .inl ⟨i, q, hq, hi.comp hχ, hv⟩
  · exact .inr (.inl ⟨hn.comp hχ, hv⟩)
  · exact .inr (.inr ⟨i, j, hij, hp, hw, hi.comp hχ, hj.comp hχ, hv₁, hv₂⟩)

/-- **A placement depends only on the points from some step on.** Along a subsequence `φ` that
tends to `∞`, points `Y'` that eventually agree with placed points `Y` are placed, with the same
limit `v`. -/
theorem IsLevelOrNeckLimit.congr (h : S.IsLevelOrNeckLimit T U f φ Y v)
    (hφ : Tendsto φ atTop atTop) {Y' : ℕ → ℝ × ℝ} (hY : Y =ᶠ[atTop] Y') :
    S.IsLevelOrNeckLimit T U f φ Y' v := by
  have hc (i : S.ι) : (fun n ↦ S.levelCoord i (φ n) (Y (φ n))) =ᶠ[atTop]
      fun n ↦ S.levelCoord i (φ n) (Y' (φ n)) :=
    (hφ.eventually hY).mono fun n hn ↦ congrArg (S.levelCoord i (φ n)) hn
  have hc' (i : S.ι) : (fun n ↦ ‖S.levelCoord i (φ n) (Y (φ n))‖) =ᶠ[atTop]
      fun n ↦ ‖S.levelCoord i (φ n) (Y' (φ n))‖ :=
    (hc i).mono fun _ hn ↦ congrArg norm hn
  rw [isLevelOrNeckLimit_iff] at h ⊢
  rcases h with ⟨i, q, hq, hi, hv⟩ | ⟨hn, hv⟩ | ⟨i, j, hij, hp, hw, hi, hj, hv₁, hv₂⟩
  · exact .inl ⟨i, q, hq, hi.congr' (hc i), hv⟩
  · exact .inr (.inl ⟨hn.congr' (hc' _), hv⟩)
  · exact .inr (.inr ⟨i, j, hij, hp, hw, hi.congr' (hc i), hj.congr' (hc' j), hv₁, hv₂⟩)

/-- **Placements for the levels read along a subsequence.** Points placed by the levels
`S.compStrictMono hχ hP` read along `χ`, at the steps `φ n`, are the points placed by `S` at the
steps `χ (φ n)`. -/
theorem isLevelOrNeckLimit_compStrictMono_iff {χ : ℕ → ℕ} (hχ : StrictMono χ)
    (hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, P s ε w → P (s ∘ χ) (ε ∘ χ) w) :
    (S.compStrictMono hχ hP).IsLevelOrNeckLimit T U f φ (Y ∘ χ) v ↔
      S.IsLevelOrNeckLimit T U f (χ ∘ φ) Y v := by
  refine (isLevelOrNeckLimit_iff (S := S.compStrictMono hχ hP) (f := f)).trans
    (Iff.trans ?_ isLevelOrNeckLimit_iff.symm)
  simp only [levelCoord_compStrictMono, compStrictMono_Z,
    compStrictMono_toBubbleLevelTree, Function.comp_apply]

/-- **A placement through one map of levels is a placement through another.** Let `f'` send the
levels of `S` to those of a tree `T'` with spheres `U'`, keeping the points of the levels other
than the root and the parent relation, the sphere of each `f' j` being that of `f j`
(`Floer.BubbleLevelTree.IsLevelMap`, for the spheres `U ∘ f` of the levels of `S`). Points
placed in `T` through `f` are placed in `T'` through `f'`. With `T = S.toBubbleLevelTree` and
`f = id`, a placement in the levels of `S` is a placement in a tree that carries them. -/
theorem IsLevelOrNeckLimit.map (h : S.IsLevelOrNeckLimit T U f φ Y v) {p' : ℝ × ℝ}
    {T' : SymplecticGeometry.Floer.BubbleLevelTree p'} {U' : T'.ι → OnePoint ℂ → M}
    {f' : S.ι → T'.ι} (hf : T'.IsLevelMap U' S.toBubbleLevelTree (U ∘ f) f') :
    S.IsLevelOrNeckLimit T' U' f' φ Y v := by
  have hfU (j : S.ι) : U' (f' j) = U (f j) := by rw [hf.sphere_eq, Function.comp_apply]
  rw [isLevelOrNeckLimit_iff] at h ⊢
  rcases h with ⟨i, q, hq, hi, hv⟩ | ⟨hr, hv⟩ | ⟨i, j, hij, -, -, hi, hj, hvi, hvj⟩
  · exact .inl ⟨i, q, hq, hi, (hfU i).symm ▸ hv⟩
  · exact .inr (.inl ⟨hr, (hfU _).symm ▸ hv⟩)
  · have hj₀ : j ≠ S.root := fun h ↦ by simp [h] at hij
    exact .inr (.inr ⟨i, j, hij, hf.parent_eq j i hij, hf.w_eq j hj₀, hi, hj,
      (hfU i).symm ▸ hvi, (hfU j).symm ▸ hvj⟩)

/-- **The level or neck data of a placement.** Let `f` send the levels of `S` to those of `T`,
keeping the points of the levels other than the root, and let every child of a level `f i` in
`T` be the image of a child of `i` in `S` (`Floer.BubbleLevelTree.IsChildCovering`).
A placement of points `Y` along a subsequence `φ` that tends to `∞`, with a limit `v`, gives one
of the following:

* a level `i` of `S` at which the readings of the points tend to a point `q` at which no child of
  `f i` in `T` is found, and `v` is the value of the sphere of `f i` at `q`;
* the readings at the root of `S` tend to `∞`, `v` is the value at `∞` of the sphere of
  `f S.root`, and eventually the points differ from the composed centres of the root;
* for a level `j` of `S` with parent `i`, the level `f j` of `T` is a child of `f i` found at
  `S.w j`; the readings of the points at `i` and the centres `S.s' j` of `j` both tend to
  `S.w j`, eventually they differ, the readings of the points at `j` tend to `∞`, and `v` is the
  value at `∞` of the sphere of `f j`.

These are the data of a tree hung on a level of `T`, or put into a neck of `T`, in
`Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees`
(`BubbleTreeHang/Necks.lean`). -/
theorem IsLevelOrNeckLimit.exists_level_or_neck (h : S.IsLevelOrNeckLimit T U f φ Y v)
    (hφ : Tendsto φ atTop atTop) (hf : T.IsChildCovering S.toBubbleLevelTree f) :
    (∃ i q, Tendsto (fun n ↦ S.levelCoord i (φ n) (Y (φ n))) atTop (𝓝 q) ∧
        (∀ c, T.parent c = Option.some (f i) → T.w c ≠ q) ∧
        v = U (f i) (equivRealProdCLM.symm q)) ∨
      (Tendsto (fun n ↦ ‖S.levelCoord S.root (φ n) (Y (φ n))‖) atTop atTop ∧
        v = U (f S.root) ∞ ∧
        ∀ᶠ n in atTop, Y (φ n) ≠ S.s S.root (φ n) + S.ε S.root (φ n) • S.s' S.root (φ n)) ∨
      ∃ i j, S.parent j = Option.some i ∧ T.parent (f j) = Option.some (f i) ∧
        T.w (f j) = S.w j ∧
        Tendsto (fun n ↦ S.levelCoord i (φ n) (Y (φ n))) atTop (𝓝 (S.w j)) ∧
        Tendsto (fun n ↦ S.s' j (φ n)) atTop (𝓝 (S.w j)) ∧
        (∀ᶠ n in atTop, S.levelCoord i (φ n) (Y (φ n)) ≠ S.s' j (φ n)) ∧
        Tendsto (fun n ↦ ‖S.levelCoord j (φ n) (Y (φ n))‖) atTop atTop ∧ v = U (f j) ∞ := by
  rw [isLevelOrNeckLimit_iff] at h
  rcases h with ⟨i, q, hq, hi, hv⟩ | ⟨hr, hv⟩ | ⟨i, j, hij, hp, hw, hi, hj, -, hv⟩
  · -- A child of `f i` is the image of a child `j` of `i`, found at the bubbling point `S.w j`.
    refine .inl ⟨i, q, hi, fun c hc hcq ↦ ?_, hv⟩
    obtain ⟨j, hij, rfl⟩ := hf.exists_eq_of_parent_eq_some i c hc
    have hj₀ : j ≠ S.root := fun h ↦ by simp [h] at hij
    exact hq (by rw [← hcq, hf.w_eq j hj₀]; exact S.mapsTo_w i hij)
  · -- At the composed centre of the root, the reading at the root is `0`.
    refine .inr (.inl ⟨hr, hv, (hr.eventually_gt_atTop 0).mono fun n hn hY ↦ ?_⟩)
    rw [levelCoord_def, hY, sub_self, smul_zero, norm_zero] at hn
    exact lt_irrefl _ hn
  · exact .inr (.inr ⟨i, j, hij, hp, hw, hi, (S.isBubbleLevel j).tendsto_center.comp hφ,
      S.eventually_levelCoord_ne_s'_of_parent_eq_some hij hj, hj, hv⟩)

/-- **Points placed at a level or in a neck are eventually not the rescalings of other points.**
Let the scales `S.ε i n` of every level of `S` be eventually nonzero, and points `Y n` of the plane
be placed in `T` along the whole sequence, with the limit `v`. Let `w` be a point of a level `i'`
of `S` that is not a bubbling point of `i'`. Unless the placement is the first case of
`BubbleTreeLevels.IsLevelOrNeckLimit` at `i'`, with the readings of the points at `i'` tending
to `w` and `v` the value at `w` of the sphere of `f i'`, eventually `Y n` differs from the
rescaling `S.levelRescale i' n w` of `w` at `i'`. -/
theorem IsLevelOrNeckLimit.eventually_ne_levelRescale (h : S.IsLevelOrNeckLimit T U f id Y v)
    (hε : ∀ i, ∀ᶠ n in atTop, S.ε i n ≠ 0) {i' : S.ι} {w : ℝ × ℝ} (hw : w ∉ S.Z i')
    (hne : ¬ (Tendsto (fun n ↦ S.levelCoord i' n (Y n)) atTop (𝓝 w) ∧
      v = U (f i') (equivRealProdCLM.symm w))) :
    ∀ᶠ n in atTop, Y n ≠ S.levelRescale i' n w := by
  have hw' := S.tendsto_levelCoord_levelRescale (hε i') w
  have hZ (c : S.ι) (hc : S.parent c = Option.some i') : S.w c ≠ w := fun e ↦
    hw (e ▸ S.mapsTo_w i' hc)
  rw [isLevelOrNeckLimit_iff] at h
  rcases h with ⟨i, q, hq, hi, hv⟩ | ⟨hr, -⟩ | ⟨i, j, hij, -, -, hi, hj, -, -⟩
  · -- At a level, the readings tend to `q` at `i`, and those of the rescalings to `w` at `i'`.
    exact S.eventually_ne_of_tendsto_levelCoord hε hi hw' (by rintro rfl rfl; exact hne ⟨hi, hv⟩)
      (fun c hc _ e ↦ hq (e ▸ S.mapsTo_w i hc)) fun c hc _ ↦ hZ c hc
  · -- In the neck above the root, the readings at the root tend to `∞`.
    exact S.eventually_ne_levelRescale_of_tendsto_norm_levelCoord hε hr
      (fun _ hj' ↦ by simp at hj') hw
  · -- In the neck above `j`, the readings tend to `∞` at `j` and to `S.w j` at `i`.
    exact S.eventually_ne_levelRescale_of_tendsto_norm_levelCoord hε hj
      (fun _ hj' ↦ Option.some_injective _ (hij.symm.trans hj') ▸ hi) hw

/-- **A moving point is seen at one place of a level at most.** Let the scales `S.ε i n` of
every level of `S` be eventually nonzero. If the readings of points `Y n` at a level `j` tend to
`q`, and those at a level `j'` tend to `q'`, where neither `q` nor `q'` is the point at which a
child of its level is found, then `j = j'` and `q = q'`. -/
theorem eq_and_eq_of_tendsto_levelCoord (hε : ∀ i, ∀ᶠ n in atTop, S.ε i n ≠ 0) {j j' : S.ι}
    {q q' : ℝ × ℝ} (hj : Tendsto (fun n ↦ S.levelCoord j n (Y n)) atTop (𝓝 q))
    (hj' : Tendsto (fun n ↦ S.levelCoord j' n (Y n)) atTop (𝓝 q'))
    (hq : ∀ c, S.parent c = Option.some j → S.w c ≠ q)
    (hq' : ∀ c, S.parent c = Option.some j' → S.w c ≠ q') : j = j' ∧ q = q' := by
  by_contra hne
  obtain ⟨n, hn⟩ := (S.eventually_ne_of_tendsto_levelCoord hε hj hj' (fun h h' ↦ hne ⟨h, h'⟩)
    (fun c hc _ ↦ hq c hc) fun c hc _ ↦ hq' c hc).exists
  exact hn rfl

/-- **A moving point in a neck is seen at no level.** Let the scales `S.ε i n` of every level of
`S` be eventually nonzero, and let points `Y n` fall in the neck above a level `k`: their
readings at `k` tend to `∞` in norm, and, if `k` has a parent, their readings there tend to the
point `S.w k` at which `k` is found. Then their readings at no level `j` tend to a point `q` at
which no child of `j` is found. -/
theorem not_tendsto_levelCoord_of_tendsto_norm_levelCoord
    (hε : ∀ i, ∀ᶠ n in atTop, S.ε i n ≠ 0) {k : S.ι}
    (hk : Tendsto (fun n ↦ ‖S.levelCoord k n (Y n)‖) atTop atTop)
    (hp : ∀ i, S.parent k = Option.some i →
      Tendsto (fun n ↦ S.levelCoord i n (Y n)) atTop (𝓝 (S.w k)))
    {j : S.ι} {q : ℝ × ℝ} (hq : ∀ c, S.parent c = Option.some j → S.w c ≠ q) :
    ¬ Tendsto (fun n ↦ S.levelCoord j n (Y n)) atTop (𝓝 q) := by
  intro hj
  suffices h : ∀ᶠ n in atTop, Y n ≠ Y n from h.exists.elim fun _ hn ↦ hn rfl
  by_cases hkj : IsAncestor S.parent k j
  · exact S.eventually_ne_of_tendsto_norm_levelCoord hkj (hε k) hk hj
  obtain ⟨i, hi⟩ : ∃ i, S.parent k = Option.some i := by
    refine Option.ne_none_iff_exists'.1 fun hr ↦ hkj ?_
    rw [(S.parent_eq_none_iff k).1 hr]
    exact S.isAncestor_root j
  refine S.eventually_ne_of_tendsto_levelCoord hε (hp i hi) hj ?_
    (fun c hc hcj e ↦ hkj (S.injOn_w i hc hi e ▸ hcj)) fun c hc _ ↦ hq c hc
  rintro rfl
  exact hq k hi

/-- **A moving point falls in one neck at most.** Let the scales `S.ε i n` of every level of `S`
be eventually nonzero, and let points `Y n` fall in the neck above a level `k` and in the neck
above a level `k'`, as in `not_tendsto_levelCoord_of_tendsto_norm_levelCoord`. Then `k = k'`. -/
theorem eq_of_tendsto_norm_levelCoord (hε : ∀ i, ∀ᶠ n in atTop, S.ε i n ≠ 0) {k k' : S.ι}
    (hk : Tendsto (fun n ↦ ‖S.levelCoord k n (Y n)‖) atTop atTop)
    (hp : ∀ i, S.parent k = Option.some i →
      Tendsto (fun n ↦ S.levelCoord i n (Y n)) atTop (𝓝 (S.w k)))
    (hk' : Tendsto (fun n ↦ ‖S.levelCoord k' n (Y n)‖) atTop atTop)
    (hp' : ∀ i, S.parent k' = Option.some i →
      Tendsto (fun n ↦ S.levelCoord i n (Y n)) atTop (𝓝 (S.w k'))) : k = k' := by
  -- Readings that tend to `∞` in norm at an ancestor of a level where they converge: absurd.
  have key {a b i : S.ι} (ha : Tendsto (fun n ↦ ‖S.levelCoord a n (Y n)‖) atTop atTop)
      (hb : Tendsto (fun n ↦ S.levelCoord i n (Y n)) atTop (𝓝 (S.w b)))
      (hai : IsAncestor S.parent a i) : False :=
    (S.eventually_ne_of_tendsto_norm_levelCoord hai (hε a) ha hb).exists.elim fun _ hn ↦ hn rfl
  by_contra hne
  rcases hi : S.parent k with _ | i
  · rcases hi' : S.parent k' with _ | i'
    · exact hne (((S.parent_eq_none_iff k).1 hi).trans ((S.parent_eq_none_iff k').1 hi').symm)
    · exact key hk (hp' i' hi') (((S.parent_eq_none_iff k).1 hi) ▸ S.isAncestor_root i')
  rcases hi' : S.parent k' with _ | i'
  · exact key hk' (hp i hi) (((S.parent_eq_none_iff k').1 hi') ▸ S.isAncestor_root i)
  obtain ⟨n, hn⟩ := (S.eventually_ne_of_tendsto_levelCoord hε (hp i hi) (hp' i' hi')
    (fun h e ↦ hne (S.injOn_w i hi (h ▸ hi') e))
    (fun c hc hci e ↦ key hk (hp' i' hi') (S.injOn_w i hc hi e ▸ hci))
    fun c hc hci e ↦ key hk' (hp i hi) (S.injOn_w i' hc hi' e ▸ hci)).exists
  exact hn rfl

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
      ∃ i j, T.parent j = Option.some i ∧
        Tendsto (fun n ↦ T.levelCoord i (φ n) (y k (φ n))) atTop (𝓝 (T.w j)) ∧
        Tendsto (fun n ↦ ‖T.levelCoord j (φ n) (y k (φ n))‖) atTop atTop := by
  obtain ⟨φ, hφ, h⟩ := T.toBubbleTreeLevels.exists_strictMono_level y
  refine ⟨φ, hφ, fun k ↦ (h k).imp_left fun ⟨i, q, hq, hy⟩ ↦ ⟨i, q, hq, hy, ?_⟩⟩
  -- Along `φ`, the tree `T` is a tree of the maps `u ∘ φ`, at whose level `i` the moving-point
  -- lemma gives the limit of `u (φ n) (y k (φ n))`.
  have hP := IsConvergentRoot.comp_strictMono (c₀ := c) hφ
  have hlim := (T.compStrictMono hφ hP).tendsto_apply_sphere he i
    ((T.compStrictMono hφ hP).eventually_ε_ne_zero_of_isConvergentRoot i)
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

Then there is one subsequence `φ` along which, for every `k`, the points `y k` with the limit
`v k` are placed in `T` with its spheres, as
`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit` says for `f = id`: at a finite
point off the bubbling points of a level, with `v k` the value of its sphere there; in the root
neck, with `v k` the value of the root sphere at `∞`; or in the neck below a level `j` with
parent `i`, with `v k` the value of the sphere of `i` at `T.w j` and of the sphere of `j` at
`∞`. -/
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
      T.IsLevelOrNeckLimit T.toBubbleLevelTree T.sphere id φ (y k) (v k) := by
  obtain ⟨φ, hφ, h⟩ := T.exists_strictMono_level he y hv
  -- Along `φ`, the values converge to `e (v k)`, and `T` is a tree of the maps `u ∘ φ`, balanced
  -- for `η`.
  have hve (k : κ) : Tendsto (fun n ↦ e (u (φ n) (y k (φ n)))) atTop (𝓝 (e (v k))) :=
    (he.continuous.tendsto _).comp ((hv k).comp hφ.tendsto_atTop)
  have hP := IsConvergentRoot.comp_strictMono (c₀ := c) hφ
  have hTb' := (T.isBalanced_compStrictMono_iff hφ hP).2 hTb
  refine ⟨φ, hφ, fun k ↦ (h k).imp id (Or.imp (fun hr ↦ ⟨hr, ?_⟩)
    fun ⟨i, j, hij, hi, hj⟩ ↦ ⟨i, j, hij, hij, rfl, hi, hj, ?_⟩)⟩
  · -- In the root neck, the values tend to the root sphere at `∞`.
    have hlim := hroot hφ (T.compStrictMono hφ hP) hTb' ((hyc k).comp hφ.tendsto_atTop)
      ((T.tendsto_norm_levelCoord_compStrictMono_iff hφ hP).2 hr)
    rw [compStrictMono_sphere] at hlim
    exact he.injective (tendsto_nhds_unique (hve k) hlim)
  · -- In the neck below `j`, the values tend to the sphere of `i` at `T.w j`.
    have hlim := hchild hφ (T.compStrictMono hφ hP) hTb' hij (y' := fun n ↦ y k (φ n))
      (by rw [compStrictMono_w, tendsto_levelCoord_compStrictMono_iff]; exact hi)
      ((T.tendsto_norm_levelCoord_compStrictMono_iff hφ hP).2 hj)
    rw [compStrictMono_sphere, compStrictMono_w] at hlim
    have hv' := he.injective (tendsto_nhds_unique (hve k) hlim)
    exact ⟨hv', hv'.trans (hTa.apply_infty hij).symm⟩

end BubbleTreeSpheres

end TauCeti.SmoothTwoForm

end
