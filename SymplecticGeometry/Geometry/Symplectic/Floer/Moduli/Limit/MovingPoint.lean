/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereComponentLimits.Exists
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AffineChart
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.InvChart
import SymplecticGeometry.Combinatorics.ParentForest
import SymplecticGeometry.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The limit along moving points, off the bubbling points

Sequences of maps that converge locally uniformly off finitely many bubbling points also converge
along points that move: if `yₙ → y` and `y` is not a bubbling point, then `uₙ (yₙ)` tends to the
value of the limit at `y`. This file reads this off for the two kinds of limits of the bubble tree,
in the form in which later steps locate a component attached at a moving point.

The convergence is locally uniform after an embedding `e : M → F`, so the maps are compared
through `e`, which is assumed to be inducing, so that convergence after `e` is convergence in `M`.
On a compact `M`, a continuous injective `e` is one (`Continuous.isClosedEmbedding`).

## Main definitions

* `TauCeti.SmoothTwoForm.BubbleTreeLevels.levelCoord`: the reading `κₙ⁻¹ • (y - cₙ)` of a point
  `y` of the plane at a level of a tree of levels with composed centres `cₙ` and scales `κₙ`.
* `TauCeti.SmoothTwoForm.BubbleTreeLevels.levelRescale`: the rescaling `y ↦ cₙ + κₙ • y` of a
  level, and `TauCeti.SmoothTwoForm.BubbleTreeLevels.levelAffineEquiv`: the same as an affine
  automorphism of the plane, at a step with `κₙ ≠ 0`.
* `TauCeti.SmoothTwoForm.BubbleTreeLevels.sourceRescale`: the rescaling of a source of the tree,
  a level or the neck above a level, at the level where the source is read, and
  `TauCeti.SmoothTwoForm.BubbleTreeLevels.sourceCoord`: the reading of a point at that level,
  which goes the other way.

## Main results

* `TauCeti.SmoothTwoForm.BubbleTreeLevels.levelCoord_levelRescale` and
  `TauCeti.SmoothTwoForm.BubbleTreeLevels.levelRescale_levelCoord`: at a step with nonzero
  composed scale, the reading at a level and its rescaling are inverse to each other
  (`TauCeti.SmoothTwoForm.BubbleTreeLevels.coe_levelAffineEquiv_symm`).
* `TauCeti.SmoothTwoForm.BubbleTreeLevels.levelCoord_injective`: at a step with nonzero
  composed scale the reading at a level is injective, and so it is eventually when the scales
  of the level are eventually nonzero (`eventually_injective_levelCoord`).
* `TauCeti.SmoothTwoForm.BubbleTreeLevels.eventually_injective_sourceRescale`: if the scales of
  every level are eventually nonzero, the rescaling of every source is eventually injective, since
  the reading at the source eventually inverts it (`eventually_sourceCoord_sourceRescale`).
* `TauCeti.SmoothTwoForm.BubbleTreeLevels.sourceRescale_sourceCoord` and
  `TauCeti.SmoothTwoForm.BubbleTreeLevels.sourceCoord_sourceRescale`: at a step where the level at
  which a source is read has nonzero composed scale, the rescaling of the source and the reading
  at it are inverse to each other; if the scales of every level are eventually nonzero, this
  holds eventually at every source (`eventually_sourceRescale_sourceCoord`,
  `eventually_sourceCoord_sourceRescale`).
* `TauCeti.SmoothTwoForm.BubbleTreeLevels.levelRescale_of_parent_eq_some`: the rescaling at a
  child level is the rescaling at its parent of a point recentred and rescaled by the child.
* `TauCeti.SmoothTwoForm.BubbleTreeLevels.levelCoord_levelRescale_of_parent_eq_some`: read at a
  child level, a point rescaled at its parent is recentred and rescaled by the child.
* `TauCeti.SmoothTwoForm.BubbleTreeLevels.tendsto_levelCoord_levelRescale_of_isAncestor`: read at
  a level `i` with eventually nonzero scales, the rescalings of a fixed point at a level below a
  child `c` of `i`, or at `c`, tend to the point `T.w c` at which `c` is found.
* `TauCeti.SmoothTwoForm.BubbleTreeLevels.tendsto_levelCoord_of_isAncestor`: read at a level
  `i`, points whose readings converge at a level below a child `c` of `i`, or at `c`, tend to the
  point `T.w c` at which `c` is found. It is
  `SymplecticGeometry.Floer.BubbleLevelTree.tendsto_of_isAncestor`, with the step
  `tendsto_levelCoord_of_parent_eq_some` from a child to its parent.
  `TauCeti.SmoothTwoForm.BubbleTreeLevels.tendsto_levelCoord_of_parent_eq_some_of_isBoundedUnder`
  gives that step for readings at the child that are only bounded, along any filter finer than
  `atTop`.
* `TauCeti.SmoothTwoForm.BubbleTreeLevels.eventually_ne_of_tendsto_levelCoord`: if the scales of
  every level are eventually nonzero, moving points whose readings converge at two levels, to
  limits that the tree tells apart, are eventually distinct: read at the last common ancestor of
  the two levels, they tend to distinct points, since the points at which two children of a level
  are found differ. This is
  `SymplecticGeometry.Floer.BubbleLevelTree.exists_eventually_ne_of_tendsto` for the readings of
  the two points, with the descents `tendsto_levelCoord_of_isAncestor`.
  `TauCeti.SmoothTwoForm.BubbleTreeLevels.eventually_ne_of_tendsto_norm_levelCoord` does the same
  for points that fall in the neck above a level and points seen at or below it, and
  `TauCeti.SmoothTwoForm.BubbleTreeLevels.eventually_ne_of_tendsto_norm_levelCoord_of_tendsto`
  compares points in such a neck with points seen at any level, at a point where no child of
  that level is found.
* `TauCeti.SmoothTwoForm.BubbleTreeLevels.eventually_levelRescale_ne`: if the scales of every
  level are eventually nonzero, the rescalings of points off the bubbling points of their levels
  are eventually distinct for distinct pairs of a level and a point. For a level and one below it,
  `eventually_levelRescale_ne_of_isAncestor` needs nonzero scales at the upper level only, and
  `eventually_levelRescale_ne_of_tendsto` treats converging moving points whose limits the tree
  tells apart.
* `TauCeti.SmoothTwoForm.BubbleTreeLevels.tendsto_levelRescale_of_isConvergentRoot`: if the
  roots of the levels converge to `z`, the rescalings of every point at every level tend to `z`;
  the scales of such a tree are eventually nonzero at every level
  (`eventually_ε_ne_zero_of_isConvergentRoot`).
  `tendsto_levelRescale_of_isConvergentRoot_of_isBoundedUnder` and
  `tendsto_levelRescale_of_isConvergentRoot_of_tendsto` do the same for points that move, bounded
  or converging, and `tendsto_of_isBoundedUnder_levelCoord` for points whose readings at a level
  are bounded.
  `tendsto_sourceRescale_of_isConvergentRoot_of_tendsto` does it for the rescaling of a source
  other than the neck above the root.
* `TauCeti.SmoothTwoForm.BubbleTreeLevels.eventually_injOn_levelCoord_affineChart`: if the scales
  of a level are eventually nonzero, its reading of the finite points of the Riemann sphere is
  eventually injective.
* `TauCeti.SmoothTwoForm.BubbleTreeLevels.levelCoord_eq_zero_of_parent_eq_some` and
  `TauCeti.SmoothTwoForm.BubbleTreeLevels.eventually_levelCoord_ne_s'_of_parent_eq_some`: a point
  read at the centre of a child at the parent level is read as `0` at the child, so points whose
  readings at a child level tend to `∞` eventually differ, read at the parent level, from the
  centre of the child.
* `TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_apply_add_smul`: at a level of a bubble tree, the
  composed rescalings, read at points `wₙ → w` off the bubbling points of the level, tend to the
  map of the level at `w`.
* `SymplecticGeometry.Floer.ChartBubbleTreeLimit.tendsto_apply`: the readings of sphere
  components in one chart, at points `yₙ → y` of the disc of radius `2` off the bubbling points,
  tend to the value of the limit `w` at `y`.
* `TauCeti.SmoothTwoForm.BubbleTreeSpheres.tendsto_levelCoord_compStrictMono_iff` and
  `TauCeti.SmoothTwoForm.BubbleTreeSpheres.tendsto_norm_levelCoord_compStrictMono_iff`: the
  readings at a level of a tree of spheres along a subsequence tend to a limit, or to `∞`, exactly
  when those of the tree at the steps of the subsequence do.
* `TauCeti.SmoothTwoForm.BubbleTreeSpheres.tendsto_apply_sphere`: for a level `i` of a tree of
  spheres, with composed centres `cₙ` and scales `κₙ`, if `κₙ⁻¹ (yₙ - cₙ) → q` and `q` is not a
  bubbling point of the level, then `uₙ (yₙ)` tends to the sphere of the level at `q`.
* `TauCeti.SmoothTwoForm.BubbleTreeSpheres.tendsto_apply_levelRescale` and
  `TauCeti.SmoothTwoForm.BubbleTreeSpheres.tendstoLocallyUniformlyOn_levelRescale`: for a level
  of a tree of spheres, the maps at the rescalings `T.levelRescale i n wₙ` of points `wₙ → w`
  off the bubbling points of the level tend to the sphere of the level at `w`, and the maps
  `y ↦ uₙ (T.levelRescale i n y)` converge to it locally uniformly through `e`.
* `SymplecticGeometry.Floer.ChartBubbleTreeLimit.tendsto_apply_of_tendsto_symm`: the same for
  maps on the domain of a chart, at points that tend to a point of the domain read off the
  bubbling points in the chart.
* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.tendsto_sphereMap_of_tendsto_coe` and
  `Floer.Trajectory.SphereBubbleTreeLimit.tendsto_sphereMap_of_tendsto_invChart_symm`:
  the reparametrized sphere components, at points of the Riemann sphere that tend to a point off
  the bubbling points of one of its two charts, tend to the limit sphere at that point.
* `Floer.Trajectory.SphereBubbleTreeLimit.eq_infty_or_exists_mem_Z_or_tendsto_sphereMap`:
  every point of the Riemann sphere is `∞`, a bubbling point of one of the two charts in its disc,
  or a point at which the reparametrized components converge to the limit sphere along moving
  points.

The results along moving points come from `TendstoLocallyUniformlyOn.tendsto_comp_of_mem_nhds`,
the ones in a chart through `SymplecticGeometry.TendstoLocallyC1On.tendsto_comp`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Metric Set Topology TauCeti
open Complex (equivRealProdCLM)
open OnePoint (affineChart affineChart_symm_apply invChart)
open scoped Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [NormedAddCommGroup F]

namespace TauCeti.SmoothTwoForm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {e : M → F} {u : ℕ → ℝ × ℝ → M}

/-- **A level of a bubble tree along moving points.** For a level of the maps `uₙ`, with an
inducing `e`, and points `wₙ → w` of the rescaled plane with `w` not a bubbling point of the
level, the composed rescalings `uₙ (sₙ + εₙ s'ₙ + εₙ ε'ₙ wₙ)` tend to the map `v` of the level at
`w`. -/
theorem IsBubbleLevel.tendsto_apply_add_smul {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
    {J₀ : SmoothAlmostComplexStructure I M} {s s' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ} {w₀ : ℝ × ℝ}
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {q : M} {m' : ℝ × ℝ → ℝ} {a : ℝ}
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) (he : IsInducing e)
    {w : ℕ → ℝ × ℝ} {w' : ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w')) (hw' : w' ∉ Z) :
    Tendsto (fun n ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w n)) atTop (𝓝 (v w')) := by
  rw [he.tendsto_nhds_iff]
  exact h.tendstoLocallyUniformlyOn.tendsto_comp_of_mem_nhds
    (Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hw')
    (he.continuous.comp h.contMDiff.continuous).continuousWithinAt hw

section BubbleTree

variable {Ks Kt : ℕ → ℝ × ℝ → M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}
  {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {s₀ : ℕ → ℝ × ℝ} {ε₀ : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ}

namespace BubbleTreeLevels

variable (T : BubbleTreeLevels ω Ks Kt J₀ e u P s₀ ε₀ w₀ m)

/-- **The reading of a point of the plane at a level.** For a level `i` of `T`, with composed
centres `cₙ = T.s i n + T.ε i n • T.s' i n` and composed scales `κₙ = T.ε i n * T.ε' i n`, the
point `y` read in the rescaled plane of the level at step `n`, `κₙ⁻¹ • (y - cₙ)`. -/
noncomputable def levelCoord (i : T.ι) (n : ℕ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (T.ε i n * T.ε' i n)⁻¹ • (y - (T.s i n + T.ε i n • T.s' i n))

theorem levelCoord_def (i : T.ι) (n : ℕ) (y : ℝ × ℝ) :
    T.levelCoord i n y = (T.ε i n * T.ε' i n)⁻¹ • (y - (T.s i n + T.ε i n • T.s' i n)) :=
  (rfl)

/-- Along a subsequence `χ`, the reading at a level at step `n` is the reading of `T` at step
`χ n`. -/
@[simp]
theorem levelCoord_compStrictMono {χ : ℕ → ℕ} (hχ : StrictMono χ)
    (hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, P s ε w → P (s ∘ χ) (ε ∘ χ) w)
    (i : T.ι) (n : ℕ) (y : ℝ × ℝ) :
    (T.compStrictMono hχ hP).levelCoord i n y = T.levelCoord i (χ n) y :=
  (rfl)

/-- **The reading at the root.** At the root of `T`, whose centres and scales are those `s₀ n`
and `ε₀ n` of the rescaling, the reading of `y` at step `n` is `y` recentred at
`s₀ n + ε₀ n • T.s' T.root n` and rescaled by `(ε₀ n * T.ε' T.root n)⁻¹`. -/
theorem levelCoord_root (n : ℕ) (y : ℝ × ℝ) :
    T.levelCoord T.root n y = (ε₀ n * T.ε' T.root n)⁻¹ • (y - (s₀ n + ε₀ n • T.s' T.root n)) := by
  rw [levelCoord_def, T.s_root, T.ε_root]

/-- **The reading at a child level.** If `j` is the child of `i`, and the composed scale of `i`
at step `n` is not zero, the reading of `y` at `j` is the reading at `i`, recentred at `T.s' j n`
and rescaled by `(T.ε' j n)⁻¹`. -/
theorem levelCoord_of_parent_eq_some {i j : T.ι} (h : T.parent j = Option.some i) {n : ℕ}
    (hn : T.ε i n * T.ε' i n ≠ 0) (y : ℝ × ℝ) :
    T.levelCoord j n y = (T.ε' j n)⁻¹ • (T.levelCoord i n y - T.s' j n) := by
  rw [levelCoord_def, levelCoord_def, T.s_eq_of_parent_eq_some h, T.ε_eq_of_parent_eq_some h]
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hn
  match_scalars <;> field_simp

/-- **A point at the centre of a child level.** If `j` is the child of `i`, and the reading of `y`
at `i` at step `n` is the centre `T.s' j n` of `j`, then the reading of `y` at `j` is `0`. -/
theorem levelCoord_eq_zero_of_parent_eq_some {i j : T.ι} (h : T.parent j = Option.some i)
    {n : ℕ} {y : ℝ × ℝ} (hy : T.levelCoord i n y = T.s' j n) : T.levelCoord j n y = 0 := by
  by_cases hn : T.ε i n * T.ε' i n = 0
  · simp [levelCoord_def, T.ε_eq_of_parent_eq_some h, hn]
  · rw [levelCoord_of_parent_eq_some T h hn, hy, sub_self, smul_zero]

/-- **The rescaling of a level.** For a level `i` of `T`, with composed centres
`cₙ = T.s i n + T.ε i n • T.s' i n` and composed scales `κₙ = T.ε i n * T.ε' i n`, the point
`cₙ + κₙ • y` of the plane at step `n`. At a step with `κₙ ≠ 0` it is the inverse of the reading
`BubbleTreeLevels.levelCoord` at the level (`BubbleTreeLevels.levelAffineEquiv`). -/
noncomputable def levelRescale (i : T.ι) (n : ℕ) (y : ℝ × ℝ) : ℝ × ℝ :=
  T.s i n + T.ε i n • T.s' i n + (T.ε i n * T.ε' i n) • y

theorem levelRescale_def (i : T.ι) (n : ℕ) (y : ℝ × ℝ) :
    T.levelRescale i n y = T.s i n + T.ε i n • T.s' i n + (T.ε i n * T.ε' i n) • y :=
  (rfl)

/-- The rescaling of a level read in `ℂ`: with composed centre
`cₙ = T.s i n + T.ε i n • T.s' i n` and composed scale `κₙ = T.ε i n * T.ε' i n`, the point
`cₙ + κₙ • y` of the plane is `cₙ + κₙ * y` in `ℂ`. -/
theorem equivRealProdCLM_symm_levelRescale (i : T.ι) (n : ℕ) (y : ℝ × ℝ) :
    equivRealProdCLM.symm (T.levelRescale i n y) =
      equivRealProdCLM.symm (T.s i n + T.ε i n • T.s' i n) +
        ((T.ε i n * T.ε' i n : ℝ) : ℂ) * equivRealProdCLM.symm y := by
  rw [levelRescale_def, map_add, _root_.map_smul, Complex.real_smul]

/-- Along a subsequence `χ`, the rescaling of a level at step `n` is the rescaling of `T` at step
`χ n`. -/
@[simp]
theorem levelRescale_compStrictMono {χ : ℕ → ℕ} (hχ : StrictMono χ)
    (hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, P s ε w → P (s ∘ χ) (ε ∘ χ) w)
    (i : T.ι) (n : ℕ) (y : ℝ × ℝ) :
    (T.compStrictMono hχ hP).levelRescale i n y = T.levelRescale i (χ n) y :=
  (rfl)

/-- **The rescaling of a source.** A source `s : T.ι ⊕ T.ι` of `T` is a level `Sum.inl j` or the
neck `Sum.inr k` above a level `k`, and a point of a neck is read at the parent of `k`. The point
`y` in the coordinates of `s` is taken at step `n` to the rescaling `T.levelRescale j n y` of the
level `j` at which `s` is read, and to `y` itself when `s` is the neck above the root. -/
noncomputable def sourceRescale (s : T.ι ⊕ T.ι) (n : ℕ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (s.elim Option.some T.parent).elim y fun j ↦ T.levelRescale j n y

theorem sourceRescale_def (s : T.ι ⊕ T.ι) (n : ℕ) (y : ℝ × ℝ) :
    T.sourceRescale s n y = (s.elim Option.some T.parent).elim y fun j ↦ T.levelRescale j n y :=
  (rfl)

/-- At a level `j`, the rescaling of the source is the rescaling of the level. -/
@[simp]
theorem sourceRescale_inl (j : T.ι) (n : ℕ) (y : ℝ × ℝ) :
    T.sourceRescale (.inl j) n y = T.levelRescale j n y := by
  rw [sourceRescale_def, Sum.elim_inl, Option.elim_some]

/-- In the neck above a level `k` whose parent is `j`, the rescaling of the source is the
rescaling of the level `j`. -/
@[simp]
theorem sourceRescale_inr_of_parent_eq_some {k j : T.ι} (hk : T.parent k = Option.some j)
    (n : ℕ) (y : ℝ × ℝ) : T.sourceRescale (.inr k) n y = T.levelRescale j n y := by
  rw [sourceRescale_def, Sum.elim_inr, hk, Option.elim_some]

/-- In the neck above the root, the rescaling of the source leaves the point unchanged. -/
@[simp]
theorem sourceRescale_inr_root (n : ℕ) (y : ℝ × ℝ) : T.sourceRescale (.inr T.root) n y = y := by
  rw [sourceRescale_def, Sum.elim_inr, SymplecticGeometry.Floer.BubbleLevelTree.parent_root,
    Option.elim_none]

/-- **The reading at a source.** A source `s : T.ι ⊕ T.ι` of `T` is a level `Sum.inl j` or the
neck `Sum.inr k` above a level `k`, and a point of a neck is read at the parent of `k`. At step
`n`, the point `y` of the plane is read as `T.levelCoord j n y` at the level `j` at which `s` is
read, and stays `y` when `s` is the neck above the root. It goes the other way from
`BubbleTreeLevels.sourceRescale`. -/
noncomputable def sourceCoord (s : T.ι ⊕ T.ι) (n : ℕ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (s.elim Option.some T.parent).elim y fun j ↦ T.levelCoord j n y

theorem sourceCoord_def (s : T.ι ⊕ T.ι) (n : ℕ) (y : ℝ × ℝ) :
    T.sourceCoord s n y = (s.elim Option.some T.parent).elim y fun j ↦ T.levelCoord j n y :=
  (rfl)

/-- At a level `j`, the reading at the source is the reading at the level. -/
@[simp]
theorem sourceCoord_inl (j : T.ι) (n : ℕ) (y : ℝ × ℝ) :
    T.sourceCoord (.inl j) n y = T.levelCoord j n y := by
  rw [sourceCoord_def, Sum.elim_inl, Option.elim_some]

/-- In the neck above a level `k` whose parent is `j`, the reading at the source is the reading
at the level `j`. -/
@[simp]
theorem sourceCoord_inr_of_parent_eq_some {k j : T.ι} (hk : T.parent k = Option.some j)
    (n : ℕ) (y : ℝ × ℝ) : T.sourceCoord (.inr k) n y = T.levelCoord j n y := by
  rw [sourceCoord_def, Sum.elim_inr, hk, Option.elim_some]

/-- In the neck above the root, the reading at the source leaves the point unchanged. -/
@[simp]
theorem sourceCoord_inr_root (n : ℕ) (y : ℝ × ℝ) : T.sourceCoord (.inr T.root) n y = y := by
  rw [sourceCoord_def, Sum.elim_inr, SymplecticGeometry.Floer.BubbleLevelTree.parent_root,
    Option.elim_none]

/-- Along a subsequence `χ`, the reading at a source at step `n` is the reading of `T` at step
`χ n`. -/
@[simp]
theorem sourceCoord_compStrictMono {χ : ℕ → ℕ} (hχ : StrictMono χ)
    (hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, P s ε w → P (s ∘ χ) (ε ∘ χ) w)
    (s : T.ι ⊕ T.ι) (n : ℕ) (y : ℝ × ℝ) :
    (T.compStrictMono hχ hP).sourceCoord s n y = T.sourceCoord s (χ n) y :=
  (rfl)

/-- **The rescaling of a level as an affine equivalence.** At a step where the composed scale
`κₙ = T.ε i n * T.ε' i n` of a level is not zero, the rescaling `y ↦ cₙ + κₙ • y` of the level
(`BubbleTreeLevels.levelRescale`) as an affine automorphism of the plane. Its inverse is the
reading at the level (`BubbleTreeLevels.coe_levelAffineEquiv_symm`). -/
noncomputable def levelAffineEquiv {i : T.ι} {n : ℕ} (hn : T.ε i n * T.ε' i n ≠ 0) :
    (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) :=
  (LinearEquiv.smulOfNeZero ℝ (ℝ × ℝ) _ hn).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ (ℝ × ℝ) (T.s i n + T.ε i n • T.s' i n))

@[simp]
theorem coe_levelAffineEquiv {i : T.ι} {n : ℕ} (hn : T.ε i n * T.ε' i n ≠ 0) :
    ⇑(T.levelAffineEquiv hn) = T.levelRescale i n := by
  ext1 y
  simp only [levelAffineEquiv, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
    LinearEquiv.smulOfNeZero_apply, AffineEquiv.constVAdd_apply, vadd_eq_add, levelRescale_def]

@[simp]
theorem coe_levelAffineEquiv_symm {i : T.ι} {n : ℕ} (hn : T.ε i n * T.ε' i n ≠ 0) :
    ⇑(T.levelAffineEquiv hn).symm = T.levelCoord i n := by
  ext1 y
  rw [AffineEquiv.symm_apply_eq, coe_levelAffineEquiv, levelRescale_def, levelCoord_def,
    smul_inv_smul₀ hn, add_sub_cancel]

/-- **The reading at a level inverts its rescaling.** At a step where the composed scale
`T.ε i n * T.ε' i n` of a level is not zero, the reading at the level of the point
`T.levelRescale i n y` is `y`. -/
@[simp]
theorem levelCoord_levelRescale {i : T.ι} {n : ℕ} (hn : T.ε i n * T.ε' i n ≠ 0) (y : ℝ × ℝ) :
    T.levelCoord i n (T.levelRescale i n y) = y := by
  rw [← coe_levelAffineEquiv T hn, ← coe_levelAffineEquiv_symm T hn, AffineEquiv.symm_apply_apply]

/-- **The rescaling of a level inverts the reading at the level.** At a step where the composed
scale `T.ε i n * T.ε' i n` of a level is not zero, the rescaling of the level sends the reading
`T.levelCoord i n x` of every point `x` of the plane back to `x`. -/
@[simp]
theorem levelRescale_levelCoord {i : T.ι} {n : ℕ} (hn : T.ε i n * T.ε' i n ≠ 0) (x : ℝ × ℝ) :
    T.levelRescale i n (T.levelCoord i n x) = x := by
  rw [← coe_levelAffineEquiv T hn, ← coe_levelAffineEquiv_symm T hn, AffineEquiv.apply_symm_apply]

/-- At a step where the composed scale of a level is not zero, distinct points have distinct
readings at the level. -/
theorem levelCoord_injective {i : T.ι} {n : ℕ} (hn : T.ε i n * T.ε' i n ≠ 0) :
    Function.Injective (T.levelCoord i n) := by
  rw [← coe_levelAffineEquiv_symm T hn]
  exact (T.levelAffineEquiv hn).symm.injective

/-- If the scales `T.ε i n` of a level are eventually nonzero, so are its composed scales
`T.ε i n * T.ε' i n`, since the scales `T.ε' i n` of the level tend to `0⁺`. -/
theorem eventually_ε_mul_ε'_ne_zero {i : T.ι} (hε : ∀ᶠ n in atTop, T.ε i n ≠ 0) :
    ∀ᶠ n in atTop, T.ε i n * T.ε' i n ≠ 0 :=
  (hε.and ((T.isBubbleLevel i).tendsto_scale.eventually self_mem_nhdsWithin)).mono
    fun _ h ↦ mul_ne_zero h.1 (ne_of_gt h.2)

/-- If the scales `T.ε i n` of a level are eventually nonzero, then eventually distinct points
have distinct readings at the level. -/
theorem eventually_injective_levelCoord {i : T.ι} (hε : ∀ᶠ n in atTop, T.ε i n ≠ 0) :
    ∀ᶠ n in atTop, Function.Injective (T.levelCoord i n) :=
  (T.eventually_ε_mul_ε'_ne_zero hε).mono fun _ ↦ T.levelCoord_injective

/-- At a step where the composed scale of a level is not zero, the rescaling of the level is
injective. -/
theorem levelRescale_injective {i : T.ι} {n : ℕ} (hn : T.ε i n * T.ε' i n ≠ 0) :
    Function.Injective (T.levelRescale i n) := by
  rw [← coe_levelAffineEquiv T hn]
  exact (T.levelAffineEquiv hn).injective

/-- If the scales `T.ε i n` of a level are eventually nonzero, then the rescaling of the level is
eventually injective. -/
theorem eventually_injective_levelRescale {i : T.ι} (hε : ∀ᶠ n in atTop, T.ε i n ≠ 0) :
    ∀ᶠ n in atTop, Function.Injective (T.levelRescale i n) :=
  (T.eventually_ε_mul_ε'_ne_zero hε).mono fun _ ↦ T.levelRescale_injective

/-- **A source other than the neck above the root is read at a level.** If `s` is a level, or the
neck above a level other than the root, the rescaling of `s` is the rescaling of a level `j`: `s`
itself, or the parent of the level below the neck. -/
theorem exists_sourceRescale_eq_levelRescale {s : T.ι ⊕ T.ι} (hs : s ≠ .inr T.root) :
    ∃ j, T.sourceRescale s = T.levelRescale j := by
  rcases s with j | k
  · exact ⟨j, funext₂ fun n y ↦ T.sourceRescale_inl j n y⟩
  · obtain ⟨j, hj⟩ := T.exists_parent_eq_some fun e ↦ hs (e ▸ rfl)
    exact ⟨j, funext₂ fun n y ↦ T.sourceRescale_inr_of_parent_eq_some hj n y⟩

/-- **The rescaling of a source inverts the reading at it.** At a step where the composed scale
`T.ε j n * T.ε' j n` of the level `j` at which the source `s` is read is not zero, the rescaling
of `s` sends the reading `T.sourceCoord s n y` of every point `y` of the plane back to `y`. The
hypothesis is empty when `s` is the neck above the root. -/
theorem sourceRescale_sourceCoord {s : T.ι ⊕ T.ι} {n : ℕ}
    (hn : ∀ j ∈ s.elim Option.some T.parent, T.ε j n * T.ε' j n ≠ 0) (y : ℝ × ℝ) :
    T.sourceRescale s n (T.sourceCoord s n y) = y := by
  rw [sourceRescale_def, sourceCoord_def]
  rcases h : s.elim Option.some T.parent with _ | j
  · simp only [Option.elim_none]
  · rw [Option.elim_some, Option.elim_some, T.levelRescale_levelCoord (hn j h)]

/-- **The reading at a source inverts its rescaling.** At a step where the composed scale
`T.ε j n * T.ε' j n` of the level `j` at which the source `s` is read is not zero, the reading at
`s` of the point `T.sourceRescale s n y` is `y`. The hypothesis is empty when `s` is the neck
above the root. -/
theorem sourceCoord_sourceRescale {s : T.ι ⊕ T.ι} {n : ℕ}
    (hn : ∀ j ∈ s.elim Option.some T.parent, T.ε j n * T.ε' j n ≠ 0) (y : ℝ × ℝ) :
    T.sourceCoord s n (T.sourceRescale s n y) = y := by
  rw [sourceRescale_def, sourceCoord_def]
  rcases h : s.elim Option.some T.parent with _ | j
  · simp only [Option.elim_none]
  · rw [Option.elim_some, Option.elim_some, T.levelCoord_levelRescale (hn j h)]

/-- If the scales `T.ε i n` of every level are eventually nonzero, then for every source `s` the
composed scale of the level at which `s` is read is eventually nonzero, which is the hypothesis
of `sourceRescale_sourceCoord` and `sourceCoord_sourceRescale`. -/
theorem eventually_forall_mem_ε_mul_ε'_ne_zero (hε : ∀ i, ∀ᶠ n in atTop, T.ε i n ≠ 0)
    (s : T.ι ⊕ T.ι) :
    ∀ᶠ n in atTop, ∀ j ∈ s.elim Option.some T.parent, T.ε j n * T.ε' j n ≠ 0 := by
  rcases s.elim Option.some T.parent with _ | j
  · exact .of_forall fun _ j hj ↦ absurd hj (Option.not_mem_none j)
  · filter_upwards [T.eventually_ε_mul_ε'_ne_zero (hε j)] with n hn j' hj'
    obtain rfl := Option.mem_some_iff.1 hj'
    exact hn

/-- **The rescaling of a source eventually inverts the reading at it.** If the scales `T.ε i n`
of every level are eventually nonzero, then for every source `s`, eventually the rescaling of `s`
sends the reading at `s` of every point back to it. -/
theorem eventually_sourceRescale_sourceCoord (hε : ∀ i, ∀ᶠ n in atTop, T.ε i n ≠ 0)
    (s : T.ι ⊕ T.ι) : ∀ᶠ n in atTop, ∀ y, T.sourceRescale s n (T.sourceCoord s n y) = y :=
  (T.eventually_forall_mem_ε_mul_ε'_ne_zero hε s).mono fun _ hn ↦ T.sourceRescale_sourceCoord hn

/-- **The reading at a source eventually inverts its rescaling.** If the scales `T.ε i n` of
every level are eventually nonzero, then for every source `s`, eventually the reading at `s` of
the rescaling of every point is that point. -/
theorem eventually_sourceCoord_sourceRescale (hε : ∀ i, ∀ᶠ n in atTop, T.ε i n ≠ 0)
    (s : T.ι ⊕ T.ι) : ∀ᶠ n in atTop, ∀ y, T.sourceCoord s n (T.sourceRescale s n y) = y :=
  (T.eventually_forall_mem_ε_mul_ε'_ne_zero hε s).mono fun _ hn ↦ T.sourceCoord_sourceRescale hn

/-- **The rescaling of a source is eventually injective.** If the scales `T.ε i n` of every level
are eventually nonzero, then for every source `s` the rescaling `T.sourceRescale s n` is
eventually injective, since the reading at `s` eventually inverts it. -/
theorem eventually_injective_sourceRescale (hε : ∀ i, ∀ᶠ n in atTop, T.ε i n ≠ 0)
    (s : T.ι ⊕ T.ι) : ∀ᶠ n in atTop, Function.Injective (T.sourceRescale s n) :=
  (T.eventually_sourceCoord_sourceRescale hε s).mono fun _ h ↦ Function.LeftInverse.injective h

/-- **The rescaling of a child level.** If `c` is a child of `i`, the rescaling of `w` at `c` is
the rescaling at `i` of the point `T.s' c n + T.ε' c n • w`, since `c` is found in the composed
rescaling of `i`. -/
theorem levelRescale_of_parent_eq_some {i c : T.ι} (h : T.parent c = Option.some i) (n : ℕ)
    (w : ℝ × ℝ) : T.levelRescale c n w = T.levelRescale i n (T.s' c n + T.ε' c n • w) := by
  rw [levelRescale_def, levelRescale_def, T.s_eq_of_parent_eq_some h,
    T.ε_eq_of_parent_eq_some h]
  module

/-- **The reading at a parent level.** If `c` is a child of `i`, and the composed scale of `c` at
step `n` is not zero, the reading of `y` at `i` is the centre `T.s' c n` of `c` plus `T.ε' c n`
times the reading of `y` at `c`. -/
theorem levelCoord_eq_add_smul_of_parent_eq_some {i c : T.ι} (h : T.parent c = Option.some i)
    {n : ℕ} (hn : T.ε c n * T.ε' c n ≠ 0) (y : ℝ × ℝ) :
    T.levelCoord i n y = T.s' c n + T.ε' c n • T.levelCoord c n y := by
  rw [T.ε_eq_of_parent_eq_some h] at hn
  obtain ⟨hi, hc⟩ := mul_ne_zero_iff.1 hn
  rw [levelCoord_of_parent_eq_some T h hi, smul_inv_smul₀ hc, add_sub_cancel]

/-- **The reading at a child of a point rescaled at the parent.** If `c` is a child of `i`, and
the composed scale of `i` at step `n` is not zero, the reading at `c` of the rescaling
`T.levelRescale i n y` at `i` is `y`, recentred at `T.s' c n` and rescaled by `(T.ε' c n)⁻¹`. -/
theorem levelCoord_levelRescale_of_parent_eq_some {i c : T.ι} (h : T.parent c = Option.some i)
    {n : ℕ} (hn : T.ε i n * T.ε' i n ≠ 0) (y : ℝ × ℝ) :
    T.levelCoord c n (T.levelRescale i n y) = (T.ε' c n)⁻¹ • (y - T.s' c n) := by
  rw [levelCoord_of_parent_eq_some T h hn, levelCoord_levelRescale T hn]

/-- If the scales `T.ε i n` of a level are eventually nonzero, so are those of each of its
children. -/
theorem eventually_ε_ne_zero_of_parent_eq_some {i c : T.ι} (h : T.parent c = Option.some i)
    (hε : ∀ᶠ n in atTop, T.ε i n ≠ 0) : ∀ᶠ n in atTop, T.ε c n ≠ 0 := by
  rw [T.ε_eq_of_parent_eq_some h]
  exact T.eventually_ε_mul_ε'_ne_zero hε

/-- If the scales `T.ε i n` of a level are eventually nonzero, so are those of each of its
descendants. -/
theorem eventually_ε_ne_zero_of_isAncestor {i j : T.ι} (hij : IsAncestor T.parent i j)
    (hε : ∀ᶠ n in atTop, T.ε i n ≠ 0) : ∀ᶠ n in atTop, T.ε j n ≠ 0 := by
  induction hij using IsAncestor.head_induction_on with
  | refl => exact hε
  | head hc _ ih => exact ih (T.eventually_ε_ne_zero_of_parent_eq_some hc hε)

/-- **Bounded readings at a child, read at the parent.** Let `c` be a child of `i`, whose scales
`T.ε i n` are eventually nonzero, and `l` a filter finer than `atTop`. If the readings of points
`yₙ` at `c` stay bounded along `l`, then their readings at `i` tend along `l` to the point `T.w c`
at which `c` is found, since the centres of `c` tend to `T.w c` and its scales to `0`. -/
theorem tendsto_levelCoord_of_parent_eq_some_of_isBoundedUnder {i c : T.ι}
    (h : T.parent c = Option.some i) (hε : ∀ᶠ n in atTop, T.ε i n ≠ 0) {l : Filter ℕ}
    (hl : l ≤ atTop) {y : ℕ → ℝ × ℝ}
    (hy : IsBoundedUnder (· ≤ ·) l fun n ↦ ‖T.levelCoord c n (y n)‖) :
    Tendsto (fun n ↦ T.levelCoord i n (y n)) l (𝓝 (T.w c)) := by
  have hlim : Tendsto (fun n ↦ T.s' c n + T.ε' c n • T.levelCoord c n (y n)) l
      (𝓝 (T.w c + 0)) :=
    ((T.isBubbleLevel c).tendsto_center.mono_left hl).add
      (((tendsto_nhds_of_tendsto_nhdsWithin (T.isBubbleLevel c).tendsto_scale).mono_left
        hl).zero_smul_isBoundedUnder_le hy)
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hl (T.eventually_ε_mul_ε'_ne_zero
    (T.eventually_ε_ne_zero_of_parent_eq_some h hε))] with n hn
  rw [levelCoord_eq_add_smul_of_parent_eq_some T h hn]

/-- **Converging readings at a child, read at the parent.** Let `c` be a child of `i`, whose
scales `T.ε i n` are eventually nonzero. If the readings of points `yₙ` at `c` converge, then
their readings at `i` tend to the point `T.w c` at which `c` is found: converging readings are
bounded (`tendsto_levelCoord_of_parent_eq_some_of_isBoundedUnder`). -/
theorem tendsto_levelCoord_of_parent_eq_some {i c : T.ι} (h : T.parent c = Option.some i)
    (hε : ∀ᶠ n in atTop, T.ε i n ≠ 0) {y : ℕ → ℝ × ℝ} {q : ℝ × ℝ}
    (hy : Tendsto (fun n ↦ T.levelCoord c n (y n)) atTop (𝓝 q)) :
    Tendsto (fun n ↦ T.levelCoord i n (y n)) atTop (𝓝 (T.w c)) :=
  T.tendsto_levelCoord_of_parent_eq_some_of_isBoundedUnder h hε le_rfl hy.norm.isBoundedUnder_le

/-- **Converging readings at a level below a child, read at the parent.** Let `c` be a child of
`i`, whose scales `T.ε i n` are eventually nonzero, and `j` a descendant of `c`, or `c` itself. If
the readings of points `yₙ` at `j` converge, then their readings at `i` tend to the point `T.w c`
at which `c` is found. -/
theorem tendsto_levelCoord_of_isAncestor {i c j : T.ι} (h : T.parent c = Option.some i)
    (hcj : IsAncestor T.parent c j) (hε : ∀ᶠ n in atTop, T.ε i n ≠ 0) {y : ℕ → ℝ × ℝ}
    {q : ℝ × ℝ} (hy : Tendsto (fun n ↦ T.levelCoord j n (y n)) atTop (𝓝 q)) :
    Tendsto (fun n ↦ T.levelCoord i n (y n)) atTop (𝓝 (T.w c)) :=
  T.tendsto_of_isAncestor (R := fun a n ↦ T.levelCoord a n (y n)) h hcj (fun _ _ hb hia _ _ ↦
    T.tendsto_levelCoord_of_parent_eq_some hb (T.eventually_ε_ne_zero_of_isAncestor hia hε)) hy

/-- If the scales `T.ε i n` of a level are eventually nonzero and the points `yₙ` tend to `q`,
then the readings at the level of their rescalings `T.levelRescale i n (y n)` tend to `q`:
eventually they are `yₙ`. -/
theorem tendsto_levelCoord_levelRescale_of_tendsto {i : T.ι}
    (hε : ∀ᶠ n in atTop, T.ε i n ≠ 0) {y : ℕ → ℝ × ℝ} {q : ℝ × ℝ} (hy : Tendsto y atTop (𝓝 q)) :
    Tendsto (fun n ↦ T.levelCoord i n (T.levelRescale i n (y n))) atTop (𝓝 q) :=
  hy.congr' <| (T.eventually_ε_mul_ε'_ne_zero hε).mono fun n hn ↦
    (T.levelCoord_levelRescale hn (y n)).symm

/-- If the scales `T.ε i n` of a level are eventually nonzero, the readings at the level of the
rescalings `T.levelRescale i n w` of a point `w` tend to `w`: eventually they are `w`. -/
theorem tendsto_levelCoord_levelRescale {i : T.ι} (hε : ∀ᶠ n in atTop, T.ε i n ≠ 0)
    (w : ℝ × ℝ) : Tendsto (fun n ↦ T.levelCoord i n (T.levelRescale i n w)) atTop (𝓝 w) :=
  T.tendsto_levelCoord_levelRescale_of_tendsto hε tendsto_const_nhds

/-- **A rescaled point of a level below a child, read at the parent.** Let `c` be a child of `i`,
whose scales `T.ε i n` are eventually nonzero, and `j` a descendant of `c`, or `c` itself. For
every `w`, the readings at `i` of the rescalings `T.levelRescale j n w` of `w` at `j` tend to the
point `T.w c` at which `c` is found. -/
theorem tendsto_levelCoord_levelRescale_of_isAncestor {i c j : T.ι}
    (h : T.parent c = Option.some i) (hcj : IsAncestor T.parent c j)
    (hε : ∀ᶠ n in atTop, T.ε i n ≠ 0) (w : ℝ × ℝ) :
    Tendsto (fun n ↦ T.levelCoord i n (T.levelRescale j n w)) atTop (𝓝 (T.w c)) :=
  T.tendsto_levelCoord_of_isAncestor h hcj hε (T.tendsto_levelCoord_levelRescale
    (T.eventually_ε_ne_zero_of_isAncestor hcj (T.eventually_ε_ne_zero_of_parent_eq_some h hε)) w)

/-- **A point off the bubbling points of a level, and a point below it.** Let `j` be a strict
ancestor of `j'`, whose scales `T.ε j n` are eventually nonzero. For a point `w` that is not a
bubbling point of `j` and every `w'`, eventually the rescaling of `w` at `j` differs from that of
`w'` at `j'`: read at `j`, the first is `w`, while the second tends to the bubbling point of `j`
at which the child of `j` toward `j'` is found. -/
theorem eventually_levelRescale_ne_of_isAncestor {j j' : T.ι} (hjj' : IsAncestor T.parent j j')
    (hne : j ≠ j') (hε : ∀ᶠ n in atTop, T.ε j n ≠ 0) {w : ℝ × ℝ} (hw : w ∉ T.Z j)
    (w' : ℝ × ℝ) : ∀ᶠ n in atTop, T.levelRescale j n w ≠ T.levelRescale j' n w' := by
  obtain ⟨c, hc, hcj'⟩ := (isAncestor_iff_eq_or_exists_parent_eq_some.1 hjj').resolve_left hne
  have hwc : T.w c ≠ w := fun e ↦ hw (e ▸ T.mapsTo_w j hc)
  filter_upwards [(T.tendsto_levelCoord_levelRescale_of_isAncestor hc hcj' hε w').eventually_ne
    hwc, T.eventually_ε_mul_ε'_ne_zero hε] with n hn hκ e
  rw [← e, levelCoord_levelRescale T hκ] at hn
  exact hn rfl

/-- **Moving points seen at distinct places of the tree are eventually distinct.** Let `T` be a
tree of levels whose scales `T.ε i n` are eventually nonzero at every level, and `yₙ`, `y'ₙ`
points of the plane whose readings at the levels `j` and `j'` tend to `q` and `q'`. Suppose that
`q ≠ q'` if `j = j'`, that `q` is not the point at which a child of `j` that is an ancestor of
`j'` is found, and that `q'` is not the point at which a child of `j'` that is an ancestor of `j`
is found. Then eventually `yₙ ≠ y'ₙ`.

The hypotheses on `q` and `q'` hold when `q` and `q'` are not bubbling points of their levels
(`BubbleTreeLevels.mapsTo_w`). Read at the last common ancestor of `j` and `j'`, the points tend
to distinct limits: `q` and `q'` at one level, `q` and the point at which the child toward `j'`
is found for a strict ancestor `j` of `j'`, and otherwise the distinct points at which its two
children toward `j` and `j'` are found
(`SymplecticGeometry.Floer.BubbleLevelTree.exists_eventually_ne_of_tendsto`). -/
theorem eventually_ne_of_tendsto_levelCoord (hε : ∀ i, ∀ᶠ n in atTop, T.ε i n ≠ 0) {j j' : T.ι}
    {y y' : ℕ → ℝ × ℝ} {q q' : ℝ × ℝ}
    (hy : Tendsto (fun n ↦ T.levelCoord j n (y n)) atTop (𝓝 q))
    (hy' : Tendsto (fun n ↦ T.levelCoord j' n (y' n)) atTop (𝓝 q')) (hjj : j = j' → q ≠ q')
    (hq : ∀ c, T.parent c = Option.some j → IsAncestor T.parent c j' → T.w c ≠ q)
    (hq' : ∀ c, T.parent c = Option.some j' → IsAncestor T.parent c j → T.w c ≠ q') :
    ∀ᶠ n in atTop, y n ≠ y' n := by
  obtain ⟨a, ha⟩ := T.exists_eventually_ne_of_tendsto (R := fun a n ↦ T.levelCoord a n (y n))
    (R' := fun a n ↦ T.levelCoord a n (y' n))
    (fun _ _ hc hcj ↦ T.tendsto_levelCoord_of_isAncestor hc hcj (hε _) hy)
    (fun _ _ hc hcj' ↦ T.tendsto_levelCoord_of_isAncestor hc hcj' (hε _) hy') hy hy' hjj hq hq'
  exact ha.mono fun n hn e ↦ hn (congrArg (T.levelCoord a n) e)

/-- **A moving point that falls in a neck, and one seen below it.** Let `j` be a descendant of a
level `a`, or `a` itself, whose scales `T.ε a n` are eventually nonzero. If the readings of
points `yₙ` at `a` tend to `∞` and the readings of points `y'ₙ` at `j` converge, then eventually
`yₙ ≠ y'ₙ`: the readings of `y'ₙ` at `a` converge too. -/
theorem eventually_ne_of_tendsto_norm_levelCoord {a j : T.ι} (haj : IsAncestor T.parent a j)
    (hε : ∀ᶠ n in atTop, T.ε a n ≠ 0) {y y' : ℕ → ℝ × ℝ} {q : ℝ × ℝ}
    (hy : Tendsto (fun n ↦ ‖T.levelCoord a n (y n)‖) atTop atTop)
    (hy' : Tendsto (fun n ↦ T.levelCoord j n (y' n)) atTop (𝓝 q)) :
    ∀ᶠ n in atTop, y n ≠ y' n := by
  obtain ⟨x, hx⟩ : ∃ x, Tendsto (fun n ↦ T.levelCoord a n (y' n)) atTop (𝓝 x) := by
    rcases isAncestor_iff_eq_or_exists_parent_eq_some.1 haj with rfl | ⟨c, hc, hcj⟩
    exacts [⟨q, hy'⟩, ⟨T.w c, T.tendsto_levelCoord_of_isAncestor hc hcj hε hy'⟩]
  filter_upwards [hy.eventually_gt_atTop (‖x‖ + 1),
    hx.norm.eventually (gt_mem_nhds (lt_add_one ‖x‖))] with n h₁ h₂ e
  rw [e] at h₁
  exact lt_asymm h₁ h₂

/-- **A moving point in the neck above a level, and one seen at a level.** Let `T` be a tree of
levels whose scales `T.ε i n` are eventually nonzero at every level, and `k` a level. Let the
readings of points `yₙ` at `k` tend to `∞`, and, if `k` has a parent `j'`, let their readings at
`j'` tend to the point `T.w k` at which `k` is found. If the readings of points `y'ₙ` at a level
`j` tend to a point `q` at which no child of `j` is found, then eventually `yₙ ≠ y'ₙ`.

If `k` is `j` or an ancestor of it, this is
`BubbleTreeLevels.eventually_ne_of_tendsto_norm_levelCoord`. Otherwise `k` is not the root, and
read at its parent `j'` the points `yₙ` tend to `T.w k`, which is neither `q`, when `j' = j`, nor
the point at which the child of `j'` toward `j` is found
(`BubbleTreeLevels.eventually_ne_of_tendsto_levelCoord`). -/
theorem eventually_ne_of_tendsto_norm_levelCoord_of_tendsto
    (hε : ∀ i, ∀ᶠ n in atTop, T.ε i n ≠ 0) {k j : T.ι} {y y' : ℕ → ℝ × ℝ}
    (hk : Tendsto (fun n ↦ ‖T.levelCoord k n (y n)‖) atTop atTop)
    (hp : ∀ j', T.parent k = Option.some j' →
      Tendsto (fun n ↦ T.levelCoord j' n (y n)) atTop (𝓝 (T.w k)))
    {q : ℝ × ℝ} (hq : ∀ c, T.parent c = Option.some j → T.w c ≠ q)
    (hy' : Tendsto (fun n ↦ T.levelCoord j n (y' n)) atTop (𝓝 q)) :
    ∀ᶠ n in atTop, y n ≠ y' n := by
  by_cases hkj : IsAncestor T.parent k j
  · exact T.eventually_ne_of_tendsto_norm_levelCoord hkj (hε k) hk hy'
  obtain ⟨j', hj'⟩ : ∃ j', T.parent k = Option.some j' := by
    refine Option.ne_none_iff_exists'.1 fun hr ↦ hkj ?_
    rw [(T.parent_eq_none_iff k).1 hr]
    exact T.isAncestor_root j
  refine T.eventually_ne_of_tendsto_levelCoord hε (hp j' hj') hy' ?_
    (fun c hc hcj e ↦ hkj (T.injOn_w j' hc hj' e ▸ hcj)) fun c hc _ ↦ hq c hc
  rintro rfl
  exact hq k hj'

/-- **Rescaled moving points of levels are eventually distinct.** Let `T` be a tree of levels
whose scales `T.ε i n` are eventually nonzero at every level, and let `yₙ → q` and `y'ₙ → q'` be
points of the plane. Suppose that `q ≠ q'` if `j = j'`, that `q` is not the point at which a child
of `j` that is an ancestor of `j'` is found, and that `q'` is not the point at which a child of
`j'` that is an ancestor of `j` is found. Then eventually the rescaling of `yₙ` at `j` differs
from that of `y'ₙ` at `j'`: their readings at `j` and `j'` are eventually `yₙ` and `y'ₙ`
(`BubbleTreeLevels.eventually_ne_of_tendsto_levelCoord`). -/
theorem eventually_levelRescale_ne_of_tendsto (hε : ∀ i, ∀ᶠ n in atTop, T.ε i n ≠ 0)
    {j j' : T.ι} {y y' : ℕ → ℝ × ℝ} {q q' : ℝ × ℝ} (hy : Tendsto y atTop (𝓝 q))
    (hy' : Tendsto y' atTop (𝓝 q')) (hjj : j = j' → q ≠ q')
    (hq : ∀ c, T.parent c = Option.some j → IsAncestor T.parent c j' → T.w c ≠ q)
    (hq' : ∀ c, T.parent c = Option.some j' → IsAncestor T.parent c j → T.w c ≠ q') :
    ∀ᶠ n in atTop, T.levelRescale j n (y n) ≠ T.levelRescale j' n (y' n) :=
  T.eventually_ne_of_tendsto_levelCoord hε
    (T.tendsto_levelCoord_levelRescale_of_tendsto (hε j) hy)
    (T.tendsto_levelCoord_levelRescale_of_tendsto (hε j') hy') hjj hq hq'

/-- **Rescaled points of distinct levels are eventually distinct.** Let `T` be a tree of levels
whose scales `T.ε i n` are eventually nonzero at every level. For two distinct pairs `(j, w)`
and `(j', w')` of a level and a point that is not a bubbling point of that level, eventually the
rescaling of `w` at `j` differs from that of `w'` at `j'`. This is the case of constant points of
`BubbleTreeLevels.eventually_levelRescale_ne_of_tendsto`. -/
theorem eventually_levelRescale_ne (hε : ∀ i, ∀ᶠ n in atTop, T.ε i n ≠ 0) {j j' : T.ι}
    {w w' : ℝ × ℝ} (hne : (j, w) ≠ (j', w')) (hw : w ∉ T.Z j) (hw' : w' ∉ T.Z j') :
    ∀ᶠ n in atTop, T.levelRescale j n w ≠ T.levelRescale j' n w' :=
  T.eventually_levelRescale_ne_of_tendsto hε (y := fun _ ↦ w) (y' := fun _ ↦ w')
    tendsto_const_nhds tendsto_const_nhds (by rintro rfl rfl; exact hne rfl)
    (fun c hc _ e ↦ hw (e ▸ T.mapsTo_w j hc)) (fun c hc _ e ↦ hw' (e ▸ T.mapsTo_w j' hc))

/-- **Bounded moving points of a tree whose roots converge to `z`.** If the root of every level
of `T` converges to `z` (`SymplecticGeometry.IsConvergentRoot`), then for every level `j`, every
filter `l` finer than `atTop` and every sequence `y` of points of the plane whose norms are
bounded along `l`, the rescalings `T.levelRescale j n (y n)` tend to `z` along `l`: the composed
centres of the level tend to `z`, and its composed scales tend to `0`. -/
theorem tendsto_levelRescale_of_isConvergentRoot_of_isBoundedUnder {z : ℝ × ℝ}
    (T : BubbleTreeLevels ω Ks Kt J₀ e u (SymplecticGeometry.IsConvergentRoot z) s₀ ε₀ w₀ m)
    (j : T.ι) {l : Filter ℕ} (hl : l ≤ atTop) {y : ℕ → ℝ × ℝ}
    (hy : IsBoundedUnder (· ≤ ·) l fun n ↦ ‖y n‖) :
    Tendsto (fun n ↦ T.levelRescale j n (y n)) l (𝓝 z) := by
  obtain ⟨hκ, hc⟩ := (T.isBubbleLevel j).tendsto_mul_scale_and_tendsto_add_smul (T.prop j)
  simpa only [levelRescale_def, add_zero] using (hc.mono_left hl).add
    (((tendsto_nhds_of_tendsto_nhdsWithin hκ).mono_left hl).zero_smul_isBoundedUnder_le hy)

/-- **Converging moving points of a tree whose roots converge to `z`.** If the root of every level
of `T` converges to `z` (`SymplecticGeometry.IsConvergentRoot`), then for every level `j` and
every sequence `y` of points of the plane that converges, the rescalings
`T.levelRescale j n (y n)` tend to `z`. Its case of a constant sequence is
`BubbleTreeLevels.tendsto_levelRescale_of_isConvergentRoot`. -/
theorem tendsto_levelRescale_of_isConvergentRoot_of_tendsto {z : ℝ × ℝ}
    (T : BubbleTreeLevels ω Ks Kt J₀ e u (SymplecticGeometry.IsConvergentRoot z) s₀ ε₀ w₀ m)
    (j : T.ι) {y : ℕ → ℝ × ℝ} {w : ℝ × ℝ} (hy : Tendsto y atTop (𝓝 w)) :
    Tendsto (fun n ↦ T.levelRescale j n (y n)) atTop (𝓝 z) :=
  T.tendsto_levelRescale_of_isConvergentRoot_of_isBoundedUnder j le_rfl hy.norm.isBoundedUnder_le

/-- **The rescaled points of a tree whose roots converge to `z` tend to `z`.** If the root of
every level of `T` converges to `z` (`SymplecticGeometry.IsConvergentRoot`), as for the trees of
spheres at a bubbling point `z`, then for every level `j` and every point `w`, the rescalings
`T.levelRescale j n w` tend to `z`. This is the case of a constant sequence of
`BubbleTreeLevels.tendsto_levelRescale_of_isConvergentRoot_of_tendsto`. -/
theorem tendsto_levelRescale_of_isConvergentRoot {z : ℝ × ℝ}
    (T : BubbleTreeLevels ω Ks Kt J₀ e u (SymplecticGeometry.IsConvergentRoot z) s₀ ε₀ w₀ m)
    (j : T.ι) (w : ℝ × ℝ) : Tendsto (fun n ↦ T.levelRescale j n w) atTop (𝓝 z) :=
  T.tendsto_levelRescale_of_isConvergentRoot_of_tendsto j tendsto_const_nhds

/-- **The scales of a tree whose roots converge are eventually nonzero.** If the root of every
level of `T` converges (`SymplecticGeometry.IsConvergentRoot`), then at every level `i` the scales
`T.ε i n` are eventually nonzero, since they are eventually positive. This is the hypothesis on
the scales of `BubbleTreeLevels.eventually_levelRescale_ne`. -/
theorem eventually_ε_ne_zero_of_isConvergentRoot {z : ℝ × ℝ}
    (T : BubbleTreeLevels ω Ks Kt J₀ e u (SymplecticGeometry.IsConvergentRoot z) s₀ ε₀ w₀ m)
    (i : T.ι) : ∀ᶠ n in atTop, T.ε i n ≠ 0 :=
  (T.prop i).eventually_pos.mono fun _ h ↦ h.ne'

/-- **Points with bounded readings at a level of a tree whose roots converge to `z`.** If the
root of every level of `T` converges to `z` (`SymplecticGeometry.IsConvergentRoot`), `l` is a
filter finer than `atTop`, and the readings at a level `i` of points `yₙ` of the plane stay
bounded along `l`, then the points `yₙ` tend to `z` along `l`: eventually they are the
rescalings of their readings (`levelRescale_levelCoord`), which tend to `z`
(`tendsto_levelRescale_of_isConvergentRoot_of_isBoundedUnder`). -/
theorem tendsto_of_isBoundedUnder_levelCoord {z : ℝ × ℝ}
    (T : BubbleTreeLevels ω Ks Kt J₀ e u (SymplecticGeometry.IsConvergentRoot z) s₀ ε₀ w₀ m)
    (i : T.ι) {l : Filter ℕ} (hl : l ≤ atTop) {y : ℕ → ℝ × ℝ}
    (hy : IsBoundedUnder (· ≤ ·) l fun n ↦ ‖T.levelCoord i n (y n)‖) :
    Tendsto y l (𝓝 z) :=
  (T.tendsto_levelRescale_of_isConvergentRoot_of_isBoundedUnder i hl hy).congr' <|
    Eventually.mono (hl (T.eventually_ε_mul_ε'_ne_zero
      (T.eventually_ε_ne_zero_of_isConvergentRoot i))) fun _ hn ↦ T.levelRescale_levelCoord hn _

/-- **Converging moving points of a source of a tree whose roots converge to `z`.** If the root of
every level of `T` converges to `z` (`SymplecticGeometry.IsConvergentRoot`), then for every source
`s` other than the neck above the root and every sequence `y` of points of the plane that
converges, the rescalings `T.sourceRescale s n (y n)` tend to `z`. In the neck above the root the
rescaling is the identity (`BubbleTreeLevels.sourceRescale_inr_root`). -/
theorem tendsto_sourceRescale_of_isConvergentRoot_of_tendsto {z : ℝ × ℝ}
    (T : BubbleTreeLevels ω Ks Kt J₀ e u (SymplecticGeometry.IsConvergentRoot z) s₀ ε₀ w₀ m)
    {s : T.ι ⊕ T.ι} (hs : s ≠ .inr T.root) {y : ℕ → ℝ × ℝ} {w : ℝ × ℝ}
    (hy : Tendsto y atTop (𝓝 w)) : Tendsto (fun n ↦ T.sourceRescale s n (y n)) atTop (𝓝 z) := by
  obtain ⟨j, hj⟩ := T.exists_sourceRescale_eq_levelRescale hs
  simpa only [hj] using T.tendsto_levelRescale_of_isConvergentRoot_of_tendsto j hy

/-- **Small discs about the rescaled points of a level.** If the scales `T.ε i n` of a level `i`
are eventually positive, then for every `ρ > 0` and every index `j`, eventually the closed disc of
`ℂ` of radius `κₙ ρ`, `κₙ = T.ε i n * T.ε' i n`, about the rescaling of `T.w j` at the level lies
in the closed disc of radius `T.ε i n * ρ / 2` about `T.s i n + T.ε i n • T.w i`, both centres
read in `ℂ`. This holds since the centres `T.s' i n` of the level tend to `T.w i` and its scales
`T.ε' i n` tend to `0`. -/
theorem eventually_closedBall_levelRescale_subset (i j : T.ι) (hε : ∀ᶠ n in atTop, 0 < T.ε i n)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, closedBall (equivRealProdCLM.symm (T.levelRescale i n (T.w j)))
        (T.ε i n * T.ε' i n * ρ) ⊆
      closedBall (equivRealProdCLM.symm (T.s i n + T.ε i n • T.w i)) (T.ε i n * ρ / 2) := by
  have h₁ := (T.isBubbleLevel i).tendsto_center
  have h₂ := tendsto_nhds_of_tendsto_nhdsWithin (T.isBubbleLevel i).tendsto_scale
  have h₃ : Tendsto (fun n ↦ T.ε' i n * ρ +
      ‖equivRealProdCLM.symm (T.s' i n - T.w i + T.ε' i n • T.w j)‖) atTop
      (𝓝 (0 * ρ + ‖equivRealProdCLM.symm (T.w i - T.w i + (0 : ℝ) • T.w j)‖)) :=
    (h₂.mul_const ρ).add (((equivRealProdCLM.symm.continuous.tendsto _).comp
      ((h₁.sub_const _).add (h₂.smul_const _))).norm)
  simp only [zero_mul, sub_self, zero_smul, add_zero, map_zero, norm_zero] at h₃
  filter_upwards [hε, h₃.eventually (gt_mem_nhds (half_pos hρ))] with n hεn hn
  refine closedBall_subset_closedBall' ?_
  rw [dist_eq_norm, ← map_sub,
    show T.levelRescale i n (T.w j) - (T.s i n + T.ε i n • T.w i) =
      T.ε i n • (T.s' i n - T.w i + T.ε' i n • T.w j) by rw [levelRescale_def]; module,
    _root_.map_smul, norm_smul, Real.norm_of_nonneg hεn.le]
  nlinarith

/-- If the scales `T.ε i n` of a level are eventually nonzero, then eventually the reading at the
level of the finite points of the Riemann sphere, through the affine chart, is injective. -/
theorem eventually_injOn_levelCoord_affineChart {i : T.ι} (hε : ∀ᶠ n in atTop, T.ε i n ≠ 0) :
    ∀ᶠ n in atTop, InjOn (fun y ↦ T.levelCoord i n (equivRealProdCLM (affineChart y)))
      {y : OnePoint ℂ | y ≠ OnePoint.infty} :=
  (T.eventually_injective_levelCoord hε).mono fun _ hn ↦
    hn.comp_injOn OnePoint.injOn_equivRealProdCLM_affineChart

/-- **The centre of a neck is not a point that falls in it.** Let `j` be a child of `i`, and
`Y a` points, read at the steps `N a`, whose readings at `j` tend to `∞` along a filter `l`. Then
eventually the reading of `Y a` at `i` is not the centre `T.s' j (N a)` of `j`. -/
theorem eventually_levelCoord_ne_s'_of_parent_eq_some {α : Type*} {l : Filter α} {N : α → ℕ}
    {Y : α → ℝ × ℝ} {i j : T.ι} (h : T.parent j = Option.some i)
    (hY : Tendsto (fun a ↦ ‖T.levelCoord j (N a) (Y a)‖) l atTop) :
    ∀ᶠ a in l, T.levelCoord i (N a) (Y a) ≠ T.s' j (N a) := by
  filter_upwards [hY.eventually_gt_atTop 0] with a hpos heq
  rw [levelCoord_eq_zero_of_parent_eq_some T h heq, norm_zero] at hpos
  exact lt_irrefl _ hpos

end BubbleTreeLevels

namespace BubbleTreeSpheres

variable (T : BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m) {χ : ℕ → ℕ} (hχ : StrictMono χ)
  (hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, P s ε w → P (s ∘ χ) (ε ∘ χ) w)

/-- **Limits of readings along a subsequence.** The readings of points `yₙ` at a level `i` of the
tree of spheres `T.compStrictMono hχ hP` along a subsequence `χ` tend to a filter `l` exactly
when the readings of `yₙ` at the level `i` of `T` at the steps `χ n` do. -/
theorem tendsto_levelCoord_compStrictMono_iff {i : T.ι} {y : ℕ → ℝ × ℝ} {l : Filter (ℝ × ℝ)} :
    Tendsto (fun n ↦ (T.compStrictMono hχ hP).levelCoord i n (y n)) atTop l ↔
      Tendsto (fun n ↦ T.levelCoord i (χ n) (y n)) atTop l := by
  simp only [compStrictMono_toBubbleTreeLevels, BubbleTreeLevels.levelCoord_compStrictMono]

/-- **Readings that tend to `∞` along a subsequence.** The norms of the readings of points `yₙ`
at a level `i` of the tree of spheres `T.compStrictMono hχ hP` along a subsequence `χ` tend to
`∞` exactly when those of the readings at the level `i` of `T` at the steps `χ n` do. -/
theorem tendsto_norm_levelCoord_compStrictMono_iff {i : T.ι} {y : ℕ → ℝ × ℝ} :
    Tendsto (fun n ↦ ‖(T.compStrictMono hχ hP).levelCoord i n (y n)‖) atTop atTop ↔
      Tendsto (fun n ↦ ‖T.levelCoord i (χ n) (y n)‖) atTop atTop := by
  simp only [compStrictMono_toBubbleTreeLevels, BubbleTreeLevels.levelCoord_compStrictMono]

end BubbleTreeSpheres

/-- **A level of a tree of spheres along moving points.** Let `T` be a tree of spheres of the
maps `uₙ`, with an inducing `e`, and `i` a level of `T` whose scales `T.ε i n` are eventually
nonzero, as they are for a converging root (`SymplecticGeometry.IsConvergentRoot.eventually_pos`).
If points `yₙ`, read at the level (`BubbleTreeLevels.levelCoord`), tend to `q`, and `q` is not a
bubbling point of the level, then `uₙ (yₙ)` tends to the sphere of the level at `q`, read in the
complex coordinate `Complex.equivRealProdCLM`. -/
theorem BubbleTreeSpheres.tendsto_apply_sphere
    (T : BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m) (he : IsInducing e) (i : T.ι)
    (hε : ∀ᶠ n in atTop, T.ε i n ≠ 0) {y : ℕ → ℝ × ℝ} {q : ℝ × ℝ}
    (hy : Tendsto (fun n ↦ T.levelCoord i n (y n)) atTop (𝓝 q)) (hq : q ∉ T.Z i) :
    Tendsto (fun n ↦ u n (y n)) atTop (𝓝 (T.sphere i (equivRealProdCLM.symm q))) := by
  have hκ := T.eventually_ε_mul_ε'_ne_zero hε
  simpa using ((T.isBubbleLevel i).tendsto_apply_add_smul he hy hq).congr' <| hκ.mono fun n h ↦ by
    rw [← BubbleTreeLevels.levelRescale_def, BubbleTreeLevels.levelRescale_levelCoord _ h]

/-- **The maps at the rescaled points of a level converge locally uniformly to its sphere.** For a
level `i` of a tree of spheres of the maps `uₙ`, the maps `y ↦ e (uₙ (T.levelRescale i n y))`
converge to `y ↦ e (T.sphere i y)`, `y` read in `ℂ` through `Complex.equivRealProdCLM`, locally
uniformly off the bubbling points of the level. -/
theorem BubbleTreeSpheres.tendstoLocallyUniformlyOn_levelRescale
    (T : BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m) (i : T.ι) :
    TendstoLocallyUniformlyOn (fun n y ↦ e (u n (T.levelRescale i n y)))
      (fun y ↦ e (T.sphere i (equivRealProdCLM.symm y))) atTop (↑(T.Z i))ᶜ := by
  simpa only [Function.comp_def, ← BubbleTreeLevels.levelRescale_def, sphere_coe,
    ContinuousLinearEquiv.apply_symm_apply] using (T.isBubbleLevel i).tendstoLocallyUniformlyOn

/-- **The maps at moving rescaled points of a level converge to its sphere.** For a level `i` of a
tree of spheres of the maps `uₙ`, with an inducing `e`, and points `wₙ → w` of the plane with `w`
not a bubbling point of the level, `uₙ (T.levelRescale i n wₙ)` tends to the sphere of the level
at `w`, read in `ℂ` through `Complex.equivRealProdCLM`. No condition on the scales is needed. -/
theorem BubbleTreeSpheres.tendsto_apply_levelRescale
    (T : BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m) (he : IsInducing e) (i : T.ι)
    {w : ℕ → ℝ × ℝ} {w' : ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w')) (hw' : w' ∉ T.Z i) :
    Tendsto (fun n ↦ u n (T.levelRescale i n (w n))) atTop
      (𝓝 (T.sphere i (equivRealProdCLM.symm w'))) := by
  simpa only [← BubbleTreeLevels.levelRescale_def, sphere_coe,
    ContinuousLinearEquiv.apply_symm_apply] using
    (T.isBubbleLevel i).tendsto_apply_add_smul he hw hw'

end BubbleTree

end TauCeti.SmoothTwoForm

namespace SymplecticGeometry.Floer

/-- **The limit in one chart along moving points.** For a `ChartBubbleTreeLimit` `L` of maps
`u k`, with an inducing `e`, and points `y k → y` with `y` in the disc of radius `2` and not a
bubbling point, the values `u k (y k)` tend to the value of `w` at `y`. -/
theorem ChartBubbleTreeLimit.tendsto_apply {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {e : M → F} {u : ℕ → ℝ × ℝ → M}
    {J : SmoothAlmostComplexStructure I M} {δ η : ℝ} {w : ℂ → M} {ρ : ℝ}
    (L : ChartBubbleTreeLimit ω J e δ η u w ρ) (he : IsInducing e)
    {y : ℕ → ℝ × ℝ} {y' : ℝ × ℝ} (hy : Tendsto y atTop (𝓝 y'))
    (hy' : equivRealProdCLM.symm y' ∈ ball (0 : ℂ) 2) (hZ : y' ∉ L.Z) :
    Tendsto (fun k ↦ u k (y k)) atTop (𝓝 (w (equivRealProdCLM.symm y'))) :=
  L.tendstoLocallyC1On.tendsto_comp he
    (((isOpen_ball.preimage equivRealProdCLM.symm.continuous).sdiff
      L.Z.finite_toSet.isClosed).mem_nhds ⟨hy', hZ⟩) (L.contMDiffOn.continuousOn _ ⟨hy', hZ⟩) hy

/-- **The limit in one chart along moving points of the chart's domain.** Let `φ` be a chart from
a space `X` to `ℂ`, with inverse `c`, and `L` a `ChartBubbleTreeLimit` of the readings
`y ↦ f k (c y)` of maps `f k : X → M` in `φ`, with limit the reading `z ↦ w₀ (c z)` of `w₀`, and
with an inducing `e`. If points `y k` of `X` tend to `c z`, for a point `z` of the target of `φ`
in the disc of radius `2` that is not a bubbling point, then `f k (y k)` tends to `w₀ (c z)`. -/
theorem ChartBubbleTreeLimit.tendsto_apply_of_tendsto_symm {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {e : M → F}
    {J : SmoothAlmostComplexStructure I M} {δ η ρ : ℝ} {X : Type*} [TopologicalSpace X]
    {φ : OpenPartialHomeomorph X ℂ} {c : ℂ → X} (hc : ⇑φ.symm = c) {f : ℕ → X → M}
    {w₀ : X → M}
    (L : ChartBubbleTreeLimit ω J e δ η (fun k y ↦ f k (c (equivRealProdCLM.symm y)))
      (fun z ↦ w₀ (c z)) ρ) (he : IsInducing e)
    {y : ℕ → X} {z : ℂ} (hy : Tendsto y atTop (𝓝 (c z))) (hzφ : z ∈ φ.target)
    (hz : ‖z‖ < 2) (hZ : equivRealProdCLM z ∉ L.Z) :
    Tendsto (fun k ↦ f k (y k)) atTop (𝓝 (w₀ (c z))) := by
  subst hc
  have hφy : Tendsto (fun k ↦ equivRealProdCLM (φ (y k))) atTop (𝓝 (equivRealProdCLM z)) := by
    have h := (φ.continuousAt (φ.map_target hzφ)).tendsto.comp hy
    rw [Function.comp_def, φ.right_inv hzφ] at h
    exact (equivRealProdCLM.continuous.tendsto z).comp h
  have h := L.tendsto_apply he hφy
    (by rwa [ContinuousLinearEquiv.symm_apply_apply, mem_ball_zero_iff]) hZ
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h
  refine h.congr' ?_
  filter_upwards [hy (φ.open_source.mem_nhds (φ.map_target hzφ))] with k hk
  rw [φ.left_inv hk]

namespace Trajectory.SphereBubbleTreeLimit

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))}
  {e : M → F} {δ η : ℝ} {x : ∀ k, Trajectory σ (γx k) (γy k) (β k)}
  {v : ∀ k, {v // v ∉ range (x k).domain.cylinders}}
  {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
  (L : SphereBubbleTreeLimit e δ η x v g)

/-- **The limit sphere along moving points of the affine chart.** For a `SphereBubbleTreeLimit`
`L` with an inducing `e`, if points `y k` of the Riemann sphere tend to a point `z : ℂ` with
`‖z‖ < 2` that is not a bubbling point of the affine chart, then the values at `g k (y k)` of the
maps of the components `v k` tend to the value of the limit sphere at `z`. -/
theorem tendsto_sphereMap_of_tendsto_coe (he : IsInducing e) {y : ℕ → OnePoint ℂ} {z : ℂ}
    (hy : Tendsto y atTop (𝓝 (z : OnePoint ℂ))) (hz : ‖z‖ < 2)
    (hZ : equivRealProdCLM z ∉ L.affine.Z) :
    Tendsto (fun k ↦ (x k).sphereMap (v k).property (g k (y k))) atTop
      (𝓝 (L.w₀ (z : OnePoint ℂ))) :=
  -- `L.affine` is a limit of the readings in the chart `OnePoint.affineChart`, whose inverse is
  -- the inclusion `ℂ → OnePoint ℂ` (`OnePoint.affineChart_symm_apply`).
  ChartBubbleTreeLimit.tendsto_apply_of_tendsto_symm (φ := affineChart)
    (funext affineChart_symm_apply) (f := fun k q ↦ (x k).sphereMap (v k).property (g k q))
    (w₀ := L.w₀) L.affine he hy (by simp) hz hZ

/-- **The limit sphere along moving points of the chart at `∞`.** For a `SphereBubbleTreeLimit`
`L` with an inducing `e`, if points `y k` of the Riemann sphere tend to `invChart.symm z`, for a
point `z : ℂ` with `‖z‖ < 2` that is not a bubbling point of the chart at `∞`, then the values at
`g k (y k)` of the maps of the components `v k` tend to the value of the limit sphere at
`invChart.symm z`. -/
theorem tendsto_sphereMap_of_tendsto_invChart_symm (he : IsInducing e) {y : ℕ → OnePoint ℂ}
    {z : ℂ} (hy : Tendsto y atTop (𝓝 (invChart.symm z))) (hz : ‖z‖ < 2)
    (hZ : equivRealProdCLM z ∉ L.atInfty.Z) :
    Tendsto (fun k ↦ (x k).sphereMap (v k).property (g k (y k))) atTop
      (𝓝 (L.w₀ (invChart.symm z))) :=
  ChartBubbleTreeLimit.tendsto_apply_of_tendsto_symm (φ := invChart) rfl
    (f := fun k q ↦ (x k).sphereMap (v k).property (g k q)) (w₀ := L.w₀) L.atInfty he hy
    (by simp) hz hZ

open OnePoint in
/-- **The points of the Riemann sphere, sorted by the bubbling points of a sphere component's
limit.** Let `L` be a `SphereBubbleTreeLimit` of the components `v ν` read through `g ν`, with
an inducing `e`, such that `0` is not a bubbling point of the chart at `∞`. Every point `q` of the
Riemann sphere is `∞`, or a bubbling point `z` of the affine chart with `|z| < L.r`, or the point
of a bubbling point `z` of the chart at `∞` with `|z| < L.r⁻¹`, or a point `w` of `ℂ` that is
neither of these, at which the values of the components, at points `g ν (y ν)` with `y ν → w`,
tend to the value of the limit sphere `L.w₀` at `w`. -/
theorem eq_infty_or_exists_mem_Z_or_tendsto_sphereMap (he : IsInducing e)
    (hL : (0 : ℝ × ℝ) ∉ L.atInfty.Z) (q : OnePoint ℂ) :
    q = ∞ ∨
      (∃ z ∈ L.affine.bubblingZ, q = (equivRealProdCLM.symm z : OnePoint ℂ)) ∨
      (∃ z ∈ L.atInfty.bubblingZ, q = invChart.symm (equivRealProdCLM.symm z)) ∨
      ∃ w : ℂ, q = w ∧
        (∀ z ∈ L.affine.bubblingZ, z ≠ equivRealProdCLM w) ∧
        (∀ z ∈ L.atInfty.bubblingZ,
          equivRealProdCLM (equivRealProdCLM.symm z)⁻¹ ≠ equivRealProdCLM w) ∧
        ∀ ⦃y : ℕ → OnePoint ℂ⦄, Tendsto y atTop (𝓝 (w : OnePoint ℂ)) →
          Tendsto (fun k ↦ (x k).sphereMap (v k).property (g k (y k))) atTop (𝓝 (L.w₀ w)) := by
  -- Every point lies in the closed disc of radius `L.r` of the affine chart or in that of radius
  -- `L.r⁻¹` of the chart at `∞`; in either disc a bubbling point of the chart is a point of its
  -- `bubblingZ`.
  have hq := mem_univ q
  rw [← image_coe_closedBall_union_image_invChart_symm_closedBall L.r_pos] at hq
  rcases hq with ⟨w, hw, rfl⟩ | ⟨u, hu, rfl⟩
  · rw [mem_closedBall_zero_iff] at hw
    by_cases hwZ : equivRealProdCLM w ∈ L.affine.Z
    · exact .inr (.inl ⟨_,
        (ChartBubbleTreeLimit.equivRealProdCLM_mem_bubblingZ_iff_of_norm_le hw).2 hwZ,
        by rw [ContinuousLinearEquiv.symm_apply_apply]⟩)
    refine .inr (.inr (.inr ⟨w, rfl,
      fun z hz h ↦ hwZ (h ▸ ChartBubbleTreeLimit.mem_Z_of_mem_bubblingZ hz), fun z hz h ↦ ?_,
      fun y hy ↦ L.tendsto_sphereMap_of_tendsto_coe he hy (hw.trans_lt L.r_lt_two) hwZ⟩))
    refine coe_ne_invChart_symm_of_norm_le_of_norm_lt hw
      (ChartBubbleTreeLimit.norm_lt_of_mem_bubblingZ hz) ?_
    rw [invChart_symm_of_ne_zero (equivRealProdCLM_symm_ne_zero_of_mem_atInfty_bubblingZ hL hz),
      equivRealProdCLM.injective h]
  rcases eq_or_ne u 0 with rfl | hu0
  · exact .inl invChart_symm_zero
  rw [mem_closedBall_zero_iff] at hu
  by_cases huZ : equivRealProdCLM u ∈ L.atInfty.Z
  · exact .inr (.inr (.inl ⟨_,
      (ChartBubbleTreeLimit.equivRealProdCLM_mem_bubblingZ_iff_of_norm_le hu).2 huZ,
      by rw [ContinuousLinearEquiv.symm_apply_apply]⟩))
  -- Off `∞`, the point `invChart.symm u` is the point `u⁻¹` of the affine chart.
  have hui : invChart.symm u = ((u⁻¹ : ℂ) : OnePoint ℂ) := invChart_symm_of_ne_zero hu0
  rw [hui]
  refine .inr (.inr (.inr ⟨u⁻¹, rfl, fun z hz h ↦ ?_, fun z hz h ↦ huZ ?_, fun y hy ↦ ?_⟩))
  · -- The bubbling points of the affine chart lie in the open disc of radius `L.r`, while
    -- `‖u⁻¹‖ ≥ L.r`.
    have hzr := ChartBubbleTreeLimit.norm_lt_of_mem_bubblingZ hz
    rw [h, ContinuousLinearEquiv.symm_apply_apply, norm_inv] at hzr
    have := inv_anti₀ (norm_pos_iff.2 hu0) hu
    rw [inv_inv] at this
    linarith
  · rw [← inv_inj.1 (equivRealProdCLM.injective h), ContinuousLinearEquiv.apply_symm_apply]
    exact ChartBubbleTreeLimit.mem_Z_of_mem_bubblingZ hz
  · rw [← hui]
    exact L.tendsto_sphereMap_of_tendsto_invChart_symm he (by rwa [hui])
      (hu.trans_lt L.inv_r_lt_two) huZ

end Trajectory.SphereBubbleTreeLimit

end SymplecticGeometry.Floer

end
