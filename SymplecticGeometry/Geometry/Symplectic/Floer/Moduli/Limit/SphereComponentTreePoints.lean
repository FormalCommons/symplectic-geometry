/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.MovingPoint
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereComponentTrees
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.InvChart
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereComponentPoints

/-!
# The points of the sphere components on the levels of the trees at the bubbling points

Let `L : SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit e δ η x v g` be the limit of
the sphere components `v k`, read through the diffeomorphisms `g k` of the Riemann sphere, and
`S` one of the trees of spheres that
`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.IsBubbleLevelTreeOf.exists_affine` or
`exists_atInfty` gives at a bubbling point `z` of one of the two charts of `L`. Its maps are
`y ↦ (x k).sphereMap _ (g k (c y))`, with `c` the inclusion of `ℂ` for the affine chart and
`OnePoint.invChart.symm` for the chart at `∞`, both read through `Complex.equivRealProdCLM`. A
level `j` of `S` and a point `w` of the plane name, at step `k`, the point
`g k (c (S.levelRescale j k w))` of the component `v k`
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.levelRescale`). The root level of `L` itself is treated
in `SphereComponentPoints.lean`; this file treats the levels of the trees `S`:

* the maps of the components at these points converge to the sphere of the level at `w`, for `w`
  off the bubbling points of the level, along points that move
  (`TauCeti.SmoothTwoForm.BubbleTreeSpheres.tendsto_apply_levelRescale`) and locally uniformly in
  `w` through `e`
  (`TauCeti.SmoothTwoForm.BubbleTreeSpheres.tendstoLocallyUniformlyOn_levelRescale`). Both hold
  for every tree of spheres, and are proved in `MovingPoint.lean`;
* these points are eventually not the node of the component toward its parent. In the affine
  chart this holds at every step, since the point is `g k` of a point of `ℂ`
  (`SymplecticGeometry.Floer.Trajectory.SphereComponentLimits.g_coe_ne_flagPoint_parentDart`
  applies as it is). In the chart at `∞` it holds eventually
  (`SphereComponentLimits.eventually_g_invChart_symm_levelRescale_ne_flagPoint_parentDart`),
  since the rescaled points tend to the bubbling point `z`
  (`TauCeti.SmoothTwoForm.BubbleTreeLevels.tendsto_levelRescale_of_isConvergentRoot`), which is
  not `0` as the limits of a `SphereComponentLimits` do not bubble at `∞`, and a point
  `invChart.symm w` is the node exactly when `w = 0`
  (`SphereComponentLimits.g_invChart_symm_ne_flagPoint_parentDart_iff`);
* these points, as points `(S.f ν a, S.g ν a q)` of the domain of `y ν`, are eventually distinct
  from each other and from the points `S.g ν a w'` of the root level at points `w'` that are
  bubbling points of neither chart. The points of two distinct components differ at every step
  (`SphereComponentLimits.prodMk_val_f_g_inj`). On one tree, distinct levels and points give
  rescalings that are eventually distinct
  (`TauCeti.SmoothTwoForm.BubbleTreeLevels.eventually_levelRescale_ne`). Otherwise the points
  tend to distinct points of the Riemann sphere: the points of a tree at a bubbling point `z`
  tend to `z`, read in its chart, and distinct bubbling points of one chart, bubbling points of
  the two charts (`SphereBubbleTreeLimit.coe_ne_invChart_symm_of_mem_bubblingZ`), and a bubbling
  point and a point of the root level are distinct points of the Riemann sphere. The map
  `S.g ν a` is injective, so distinct points of the Riemann sphere give distinct points of the
  component;
* these points are eventually not special points of the component, provided no child of the
  component is placed at the same level and point. A special point is the node toward the parent
  or a node toward a child (`TrajectoryDomain.mem_marking_specialPoints_iff`;
  `SphereComponentLimits.eventually_g_notMem_specialPoints` turns this into two conditions). The
  node toward the parent is treated by the second point above. The node toward a child, read
  through `S.g ν a`, has a place in the tree of the component
  (`BubbleLevelTree.IsChildPlace`): it tends to `∞`, to a point of `ℂ` at which no tree is
  hung, or to a bubbling point of either chart, all other points than the limit of our points; or
  it is placed in the same tree, and then it is eventually not our point
  (`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit.eventually_ne_levelRescale`).

## Main results

* `SphereComponentLimits.eventually_g_invChart_symm_levelRescale_ne_flagPoint_parentDart`:
  on a tree at a bubbling point of the chart at `∞`, the points of each level are eventually not
  the node toward the parent.
* `SphereComponentLimits.eventually_prodMk_val_f_g_levelRescale_ne`: the points of distinct
  levels and points of one tree are eventually distinct.
* `SphereComponentLimits.eventually_prodMk_val_f_g_levelRescale_ne_of_ne` and
  `SphereComponentLimits.eventually_prodMk_val_f_g_coe_levelRescale_ne_invChart_symm`: the
  points of trees at distinct bubbling points, of one chart or of the two, or of distinct
  components, are eventually distinct.
* `SphereComponentLimits.eventually_prodMk_val_f_g_coe_levelRescale_ne_coe` and
  `SphereComponentLimits.eventually_prodMk_val_f_g_invChart_symm_levelRescale_ne_coe`: the points
  of the trees are eventually distinct from those of the root level.
* `SphereComponentLimits.eventually_g_coe_levelRescale_notMem_specialPoints` and
  `SphereComponentLimits.eventually_g_invChart_symm_levelRescale_notMem_specialPoints`: the points
  of the trees, at a point of a level where no child is placed, are eventually not special points
  of the component.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Chapter 5, the Möbius transformations attached to the components of a limit stable map.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Filter Topology TauCeti
open Complex (equivRealProdCLM)
open OnePoint (invChart)
open scoped Manifold OnePoint

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [NormedAddCommGroup F]

namespace SymplecticGeometry.Floer.Trajectory.SphereComponentLimits

open NodalGluing

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)} {e : M → F} {δ : ℝ}
  {y : ℕ → Trajectory σ γx γy β} {N : ℕ} {c : ∀ ν, Fin N → Fin ((y ν).domain.length + 1)}
  {τ : ℕ → Fin N → ℝ} (S : SphereComponentLimits e δ y c τ)

/-- **The points of a tree at a bubbling point of the chart at `∞` are eventually not the node
toward the parent.** Let `z` be a bubbling point of the chart at `∞` of the limit `S.L a` of the
component `a`, and `T` a tree of levels whose roots converge to `z`, such as the tree that
`SphereBubbleTreeLimit.IsBubbleLevelTreeOf.exists_atInfty` gives at `z`. For a level `j` of `T`
and a point `w` of the plane, eventually the point
`S.g ν a (invChart.symm (T.levelRescale j ν w))`, read in `ℂ` through `Complex.equivRealProdCLM`,
of the component `S.f ν a` differs from its node toward its parent. -/
theorem eventually_g_invChart_symm_levelRescale_ne_flagPoint_parentDart (a : Fin S.k)
    {z : ℝ × ℝ} (hz : z ∈ (S.L a).atInfty.bubblingZ) {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
    {J₀ : SmoothAlmostComplexStructure I M} {u : ℕ → ℝ × ℝ → M} {s₀ : ℕ → ℝ × ℝ} {ε₀ : ℕ → ℝ}
    {w₀ : ℝ × ℝ} {m : ℝ}
    (T : SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e u (IsConvergentRoot z) s₀ ε₀ w₀ m)
    (j : T.ι) (w : ℝ × ℝ) :
    ∀ᶠ ν in atTop, S.g ν a (invChart.symm (equivRealProdCLM.symm (T.levelRescale j ν w))) ≠
      (flagPoint (y ν).domain.data ((y ν).domain.parentDart (S.f ν a))).2 := by
  have hz0 := SphereBubbleTreeLimit.equivRealProdCLM_symm_ne_zero_of_mem_atInfty_bubblingZ
    (S.zero_notMem_atInfty_Z a) hz
  filter_upwards [((equivRealProdCLM.symm.continuous.tendsto z).comp
    (T.tendsto_levelRescale_of_isConvergentRoot j w)).eventually_ne hz0] with ν hν
  exact (S.g_invChart_symm_ne_flagPoint_parentDart_iff ν a).2 hν

/-! ### The points of the trees are eventually distinct -/

variable {Ks Kt : ℕ → ℝ × ℝ → M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}
  {u : ℕ → ℝ × ℝ → M} {s₀ : ℕ → ℝ × ℝ} {ε₀ : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ}
  {Ks' Kt' : ℕ → ℝ × ℝ → M → ℝ} {J₀' : SmoothAlmostComplexStructure I M}
  {u' : ℕ → ℝ × ℝ → M} {s₀' : ℕ → ℝ × ℝ} {ε₀' : ℕ → ℝ} {w₀' : ℝ × ℝ} {m' : ℝ} {z z' : ℝ × ℝ}

/-- **The points of one tree are eventually distinct.** Let `T` be a tree of levels whose roots
converge to a point `z`, such as a tree at a bubbling point of one of the charts of the limit of
the component `a`, and `φ` an injective map of `ℂ` to the Riemann sphere, such as the inclusion
for the affine chart or `OnePoint.invChart.symm` for the chart at `∞`. For distinct pairs
`(j, w)` and `(j', w')` of a level of `T` and a point that is not a bubbling point of that level,
eventually the points of the component `S.f ν a` at `φ` of the rescalings of `w` at `j` and of
`w'` at `j'` differ. -/
theorem eventually_prodMk_val_f_g_levelRescale_ne {φ : ℂ → OnePoint ℂ} (hφ : Function.Injective φ)
    (a : Fin S.k)
    (T : SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e u (IsConvergentRoot z) s₀ ε₀ w₀ m)
    {j j' : T.ι} {w w' : ℝ × ℝ} (hne : (j, w) ≠ (j', w')) (hw : w ∉ T.Z j)
    (hw' : w' ∉ T.Z j') :
    ∀ᶠ ν in atTop, ((S.f ν a : (y ν).domain.V),
        S.g ν a (φ (equivRealProdCLM.symm (T.levelRescale j ν w)))) ≠
      ((S.f ν a : (y ν).domain.V), S.g ν a (φ (equivRealProdCLM.symm (T.levelRescale j' ν w')))) :=
  (T.eventually_levelRescale_ne (fun i ↦ (T.prop i).eventually_pos.mono fun _ h ↦ h.ne') hne hw
    hw').mono fun ν h e ↦
      h (equivRealProdCLM.symm.injective (hφ ((S.prodMk_val_f_g_inj ν).1 e).2))

/-- **The points of trees at distinct bubbling points of one chart are eventually distinct.** Let
`T` and `T'` be trees of levels whose roots converge to `z` and to `z'`, such as trees at
bubbling points of one of the charts of the limits of the components `a` and `a'`, and `φ` a
continuous injective map of `ℂ` to the Riemann sphere, such as the inclusion for the affine chart
or `OnePoint.invChart.symm` for the chart at `∞`. If `a ≠ a'` or `z ≠ z'`, then for all levels
`j` of `T` and `j'` of `T'` and all points `w` and `w'`, eventually the point of `S.f ν a` at `φ`
of the rescaling of `w` at `j` differs from the point of `S.f ν a'` at `φ` of the rescaling of
`w'` at `j'`: the two tend to `φ z` and `φ z'`. -/
theorem eventually_prodMk_val_f_g_levelRescale_ne_of_ne {φ : ℂ → OnePoint ℂ}
    (hφc : Continuous φ) (hφ : Function.Injective φ) {a a' : Fin S.k} (h : a ≠ a' ∨ z ≠ z')
    (T : SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e u (IsConvergentRoot z) s₀ ε₀ w₀ m)
    (T' : SmoothTwoForm.BubbleTreeLevels ω Ks' Kt' J₀' e u' (IsConvergentRoot z') s₀' ε₀' w₀' m')
    (j : T.ι) (j' : T'.ι) (w w' : ℝ × ℝ) :
    ∀ᶠ ν in atTop, ((S.f ν a : (y ν).domain.V),
        S.g ν a (φ (equivRealProdCLM.symm (T.levelRescale j ν w)))) ≠
      ((S.f ν a' : (y ν).domain.V),
        S.g ν a' (φ (equivRealProdCLM.symm (T'.levelRescale j' ν w')))) :=
  S.eventually_prodMk_val_f_g_ne_of_tendsto
    ((hφc.comp equivRealProdCLM.symm.continuous).continuousAt.tendsto.comp
      (T.tendsto_levelRescale_of_isConvergentRoot j w))
    ((hφc.comp equivRealProdCLM.symm.continuous).continuousAt.tendsto.comp
      (T'.tendsto_levelRescale_of_isConvergentRoot j' w'))
    (h.imp_right fun h e ↦ h (equivRealProdCLM.symm.injective (hφ e)))

/-- **The points of trees at bubbling points of the two charts are eventually distinct.** Let `T`
be a tree of levels whose roots converge to a bubbling point `z` of the affine chart of the limit
of the component `a`, and `T'` one whose roots converge to a bubbling point `z'` of the chart at
`∞` of the limit of the component `a'`. For all levels `j` of `T` and `j'` of `T'` and all points
`w` and `w'`, eventually the point of `S.f ν a` at the rescaling of `w` at `j`, in the affine
chart, differs from the point of `S.f ν a'` at the rescaling of `w'` at `j'`, in the chart at
`∞`: for `a = a'`, the two tend to distinct points of the Riemann sphere, since `z` lies in the
disc of radius `(S.L a).r` and `z'` in that of radius `(S.L a).r⁻¹`
(`SphereBubbleTreeLimit.coe_ne_invChart_symm_of_mem_bubblingZ`). -/
theorem eventually_prodMk_val_f_g_coe_levelRescale_ne_invChart_symm {a a' : Fin S.k}
    (hz : z ∈ (S.L a).affine.bubblingZ) (hz' : z' ∈ (S.L a').atInfty.bubblingZ)
    (T : SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e u (IsConvergentRoot z) s₀ ε₀ w₀ m)
    (T' : SmoothTwoForm.BubbleTreeLevels ω Ks' Kt' J₀' e u' (IsConvergentRoot z') s₀' ε₀' w₀' m')
    (j : T.ι) (j' : T'.ι) (w w' : ℝ × ℝ) :
    ∀ᶠ ν in atTop, ((S.f ν a : (y ν).domain.V),
        S.g ν a (equivRealProdCLM.symm (T.levelRescale j ν w))) ≠
      ((S.f ν a' : (y ν).domain.V),
        S.g ν a' (invChart.symm (equivRealProdCLM.symm (T'.levelRescale j' ν w')))) := by
  refine S.eventually_prodMk_val_f_g_ne_of_tendsto
    ((OnePoint.continuous_coe.comp equivRealProdCLM.symm.continuous).continuousAt.tendsto.comp
      (T.tendsto_levelRescale_of_isConvergentRoot j w))
    ((OnePoint.isOpenEmbedding_invChart_symm.continuous.comp
      equivRealProdCLM.symm.continuous).continuousAt.tendsto.comp
      (T'.tendsto_levelRescale_of_isConvergentRoot j' w')) ?_
  rcases eq_or_ne a a' with rfl | h
  · exact .inr (SphereBubbleTreeLimit.coe_ne_invChart_symm_of_mem_bubblingZ hz hz')
  · exact .inl h

/-- **The points of a tree at a bubbling point of the affine chart are eventually not those of the
root level.** Let `T` be a tree of levels whose roots converge to a bubbling point `z` of the
affine chart of the limit of the component `a`, and `w'` a point of `ℂ` that is not a bubbling
point of the affine chart of the limit of the component `a'`. For every level `j` of `T` and every
point `w`, eventually the point of `S.f ν a` at the rescaling of `w` at `j` differs from the point
`S.g ν a' w'` of `S.f ν a'`: for `a = a'`, the first tends to the point `z`, which is not `w'`. -/
theorem eventually_prodMk_val_f_g_coe_levelRescale_ne_coe {a a' : Fin S.k}
    (hz : z ∈ (S.L a).affine.bubblingZ) {w' : ℂ}
    (hw' : equivRealProdCLM w' ∉ (S.L a').affine.bubblingZ)
    (T : SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e u (IsConvergentRoot z) s₀ ε₀ w₀ m)
    (j : T.ι) (w : ℝ × ℝ) :
    ∀ᶠ ν in atTop, ((S.f ν a : (y ν).domain.V),
        S.g ν a (equivRealProdCLM.symm (T.levelRescale j ν w))) ≠
      ((S.f ν a' : (y ν).domain.V), S.g ν a' w') := by
  refine S.eventually_prodMk_val_f_g_ne_of_tendsto (q := fun _ ↦ (w' : OnePoint ℂ))
    ((OnePoint.continuous_coe.comp equivRealProdCLM.symm.continuous).continuousAt.tendsto.comp
      (T.tendsto_levelRescale_of_isConvergentRoot j w)) tendsto_const_nhds ?_
  rcases eq_or_ne a a' with rfl | h
  · refine .inr fun e ↦ hw' ?_
    rwa [← OnePoint.coe_eq_coe.1 e, ContinuousLinearEquiv.apply_symm_apply]
  · exact .inl h

/-- **The points of a tree at a bubbling point of the chart at `∞` are eventually not those of the
root level.** Let `T` be a tree of levels whose roots converge to a bubbling point `z` of the
chart at `∞` of the limit of the component `a`, and `w'` a point of `ℂ` such that, if `w' ≠ 0`,
`w'⁻¹` is not a bubbling point of the chart at `∞` of the limit of the component `a'`. For every
level `j` of `T` and every point `w`, eventually the point of `S.f ν a` at the rescaling of `w` at
`j`, in the chart at `∞`, differs from the point `S.g ν a' w'` of `S.f ν a'`: for `a = a'`, the
first tends to the point `invChart.symm z`, which is not `w'`. -/
theorem eventually_prodMk_val_f_g_invChart_symm_levelRescale_ne_coe {a a' : Fin S.k}
    (hz : z ∈ (S.L a).atInfty.bubblingZ) {w' : ℂ}
    (hw' : w' ≠ 0 → equivRealProdCLM w'⁻¹ ∉ (S.L a').atInfty.bubblingZ)
    (T : SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e u (IsConvergentRoot z) s₀ ε₀ w₀ m)
    (j : T.ι) (w : ℝ × ℝ) :
    ∀ᶠ ν in atTop, ((S.f ν a : (y ν).domain.V),
        S.g ν a (invChart.symm (equivRealProdCLM.symm (T.levelRescale j ν w)))) ≠
      ((S.f ν a' : (y ν).domain.V), S.g ν a' w') := by
  refine S.eventually_prodMk_val_f_g_ne_of_tendsto (q := fun _ ↦ (w' : OnePoint ℂ))
    ((OnePoint.isOpenEmbedding_invChart_symm.continuous.comp
      equivRealProdCLM.symm.continuous).continuousAt.tendsto.comp
      (T.tendsto_levelRescale_of_isConvergentRoot j w)) tendsto_const_nhds ?_
  rcases eq_or_ne a a' with rfl | h
  · refine .inr fun e ↦ ?_
    have hz0 := SphereBubbleTreeLimit.equivRealProdCLM_symm_ne_zero_of_mem_atInfty_bubblingZ
      (S.zero_notMem_atInfty_Z a) hz
    rw [Function.comp_apply, OnePoint.invChart_symm_of_ne_zero hz0, OnePoint.coe_eq_coe] at e
    subst e
    exact hw' (inv_ne_zero hz0) (by rwa [inv_inv, ContinuousLinearEquiv.apply_symm_apply])
  · exact .inl h

/-! ### The points of the trees are eventually not special points -/

/-- **A criterion for points of a component not to be special points.** Let `p ν` be points of the
Riemann sphere. Suppose that eventually `S.g ν a (p ν)` is not the node of the component `S.f ν a`
toward its parent, and that for every child `b` of `a`, eventually the node of `S.f ν a` toward
`S.f ν b`, read through `S.g ν a`, is not `p ν`. Then eventually `S.g ν a (p ν)` is not a special
point of `S.f ν a`. -/
theorem eventually_g_notMem_specialPoints {a : Fin S.k} {p : ℕ → OnePoint ℂ}
    (hpar : ∀ᶠ ν in atTop,
      S.g ν a (p ν) ≠ (flagPoint (y ν).domain.data ((y ν).domain.parentDart (S.f ν a))).2)
    (hch : ∀ b : {b // S.p b = Option.some a}, ∀ᶠ ν in atTop,
      (S.g ν a).symm ((y ν).domain.flagPointToward (S.f ν a) (S.f ν b.val)) ≠ p ν) :
    ∀ᶠ ν in atTop, S.g ν a (p ν) ∉ (y ν).domain.marking.specialPoints (S.f ν a) := by
  filter_upwards [hpar, eventually_all.2 hch] with ν hp hν hmem
  rcases (y ν).domain.mem_marking_specialPoints_iff.1 hmem with h | ⟨v, hv, h⟩
  · exact hp h
  · obtain ⟨b, rfl⟩ := (S.f ν).surjective v
    rw [S.parent_eq] at hv
    refine hν ⟨b, Option.map_injective (S.f ν).injective hv⟩ ?_
    rw [← h, Diffeomorph.symm_apply_apply]

variable {a : Fin S.k} {uA uB : ℕ → ℝ × ℝ → M}
  {s₀A : (S.L a).affine.bubblingZ → ℕ → ℝ × ℝ} {ε₀A : (S.L a).affine.bubblingZ → ℕ → ℝ}
  {mA : (S.L a).affine.bubblingZ → ℝ}
  {s₀B : (S.L a).atInfty.bubblingZ → ℕ → ℝ × ℝ} {ε₀B : (S.L a).atInfty.bubblingZ → ℕ → ℝ}
  {mB : (S.L a).atInfty.bubblingZ → ℝ}
  {SA : (z : (S.L a).affine.bubblingZ) →
    SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uA (IsConvergentRoot z.val) (s₀A z) (ε₀A z) z.val
      (mA z)}
  {fA : ∀ z, (SA z).ι → (S.S a).ι}
  {SB : (z : (S.L a).atInfty.bubblingZ) →
    SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uB (IsConvergentRoot z.val) (s₀B z) (ε₀B z) z.val
      (mB z)}
  {fB : ∀ z, (SB z).ι → (S.S a).ι}

/-- **The points of a tree at a bubbling point of the affine chart are eventually not special
points.** Let trees of levels `SA z` and `SB z` at the bubbling points of the two charts of the
limit `S.L a` be mapped into the tree `S.S a` by `fA z` and `fB z`, the root of each `SA z` going
to a child of the root of `S.S a` found at `z`, and let every child `b` of `a` have its place in
`S.S a` for these trees (`BubbleLevelTree.IsChildPlace`, along the whole sequence), as in
`SphereBubbleTreeLimit.IsChildPlacement` and `SphereComponentLimits.isChildPlacement`.

For a bubbling point `z` of the affine chart, a level `j` of `SA z` and a point `w` that is not a
bubbling point of `j`, suppose that no child `b` of `a` is placed in `SA z` by the first case of
`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit` at `j` with limit `w`: it is never the
case that the nodes of `b` on `S.f ν a`, read through `S.g ν a`, tend to `z`, their readings at `j`
tend to `w`, and the value at `∞` of the limit of `b` is that of the sphere of `fA z j` at `w`.
Then eventually the point of `S.f ν a` at the rescaling of `w` at `j` is not a special point of
`S.f ν a`. -/
theorem eventually_g_coe_levelRescale_notMem_specialPoints
    (hrA : ∀ z, (S.S a).parent (fA z (SA z).root) = Option.some (S.S a).root)
    (hwA : ∀ z, (S.S a).w (fA z (SA z).root) = z.val)
    (hC : ∀ b : {b // S.p b = Option.some a}, (S.S a).IsChildPlace (S.u a) SA fA SB fB id
      (fun ν ↦ (S.g ν a).symm ((y ν).domain.flagPointToward (S.f ν a) (S.f ν b.val)))
      ((S.L b.val).w₀ ∞))
    (z : (S.L a).affine.bubblingZ) (j : (SA z).ι) {w : ℝ × ℝ} (hw : w ∉ (SA z).Z j)
    (hne : ∀ b : {b // S.p b = Option.some a},
      ¬ (Tendsto (fun ν ↦ (S.g ν a).symm ((y ν).domain.flagPointToward (S.f ν a) (S.f ν b.val)))
          atTop (𝓝 (equivRealProdCLM.symm z.val : OnePoint ℂ)) ∧
        Tendsto (fun ν ↦ (SA z).levelCoord j ν (equivRealProdCLM (OnePoint.affineChart
          ((S.g ν a).symm ((y ν).domain.flagPointToward (S.f ν a) (S.f ν b.val))))))
          atTop (𝓝 w) ∧
        (S.L b.val).w₀ ∞ = S.u a (fA z j) (equivRealProdCLM.symm w))) :
    ∀ᶠ ν in atTop, S.g ν a (equivRealProdCLM.symm ((SA z).levelRescale j ν w)) ∉
      (y ν).domain.marking.specialPoints (S.f ν a) := by
  -- The points tend to `z`, read in the affine chart.
  have hx : Tendsto (fun ν ↦ (equivRealProdCLM.symm ((SA z).levelRescale j ν w) : OnePoint ℂ))
      atTop (𝓝 (equivRealProdCLM.symm z.val : OnePoint ℂ)) :=
    (OnePoint.continuous_coe.comp equivRealProdCLM.symm.continuous).continuousAt.tendsto.comp
      ((SA z).tendsto_levelRescale_of_isConvergentRoot j w)
  have hsep {q : ℕ → OnePoint ℂ} {l : OnePoint ℂ} (hq : Tendsto q atTop (𝓝 l))
      (hl : l ≠ (equivRealProdCLM.symm z.val : OnePoint ℂ)) :
      ∀ᶠ ν in atTop, q ν ≠ (equivRealProdCLM.symm ((SA z).levelRescale j ν w) : OnePoint ℂ) :=
    (hq.prodMk_nhds hx).eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hl)
  refine S.eventually_g_notMem_specialPoints
    (.of_forall fun ν ↦ S.g_coe_ne_flagPoint_parentDart ν a _) fun b ↦ ?_
  rcases BubbleLevelTree.isChildPlace_iff.1 (hC b) with
    h | ⟨q, hqT, hq, -⟩ | ⟨z', hz', hL⟩ | ⟨z', hz', -, -⟩
  · -- The nodes tend to `∞`.
    exact hsep h (OnePoint.infty_ne_coe _)
  · -- The nodes tend to a point `q` at which no child of the root is found, so not to `z`.
    refine hsep hq fun e ↦ hqT _ (hrA z) ?_
    rw [hwA z, OnePoint.coe_injective e, ContinuousLinearEquiv.apply_symm_apply]
  · by_cases hzz : z' = z
    · -- The nodes are placed in the tree at `z` itself.
      subst hzz
      exact (hL.eventually_ne_levelRescale
        (fun i ↦ ((SA z').prop i).eventually_pos.mono fun _ h ↦ h.ne') hw
        fun h ↦ hne b ⟨hz', h⟩).mono fun ν h e ↦ h (by
          rw [e, OnePoint.affineChart_coe, ContinuousLinearEquiv.apply_symm_apply])
    · -- The nodes tend to another bubbling point of the affine chart.
      exact hsep hz' fun e ↦
        hzz (Subtype.ext (equivRealProdCLM.symm.injective (OnePoint.coe_injective e)))
  · -- The nodes tend to a bubbling point of the chart at `∞`.
    exact hsep hz' fun e ↦
      SphereBubbleTreeLimit.coe_ne_invChart_symm_of_mem_bubblingZ z.property z'.property e.symm

/-- **The points of a tree at a bubbling point of the chart at `∞` are eventually not special
points.** Let trees of levels `SA z` and `SB z` at the bubbling points of the two charts of the
limit `S.L a` be mapped into the tree `S.S a` by `fA z` and `fB z`, the root of each `SB z` going
to a child of the root of `S.S a` found at the point `1 / z` of the affine chart, and let every
child `b` of `a` have its place in `S.S a` for these trees (`BubbleLevelTree.IsChildPlace`, along
the whole sequence), as in `SphereBubbleTreeLimit.IsChildPlacement` and
`SphereComponentLimits.isChildPlacement`.

For a bubbling point `z` of the chart at `∞`, a level `j` of `SB z` and a point `w` that is not a
bubbling point of `j`, suppose that no child `b` of `a` is placed in `SB z` by the first case of
`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit` at `j` with limit `w`: it is never the
case that the nodes of `b` on `S.f ν a`, read through `S.g ν a`, tend to `invChart.symm z`, their
readings in the chart at `∞` at `j` tend to `w`, and the value at `∞` of the limit of `b` is that
of the sphere of `fB z j` at `w`. Then eventually the point of `S.f ν a` at the rescaling of `w`
at `j`, in the chart at `∞`, is not a special point of `S.f ν a`. -/
theorem eventually_g_invChart_symm_levelRescale_notMem_specialPoints
    (hrB : ∀ z, (S.S a).parent (fB z (SB z).root) = Option.some (S.S a).root)
    (hwB : ∀ z, (S.S a).w (fB z (SB z).root) = equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹)
    (hC : ∀ b : {b // S.p b = Option.some a}, (S.S a).IsChildPlace (S.u a) SA fA SB fB id
      (fun ν ↦ (S.g ν a).symm ((y ν).domain.flagPointToward (S.f ν a) (S.f ν b.val)))
      ((S.L b.val).w₀ ∞))
    (z : (S.L a).atInfty.bubblingZ) (j : (SB z).ι) {w : ℝ × ℝ} (hw : w ∉ (SB z).Z j)
    (hne : ∀ b : {b // S.p b = Option.some a},
      ¬ (Tendsto (fun ν ↦ (S.g ν a).symm ((y ν).domain.flagPointToward (S.f ν a) (S.f ν b.val)))
          atTop (𝓝 (invChart.symm (equivRealProdCLM.symm z.val))) ∧
        Tendsto (fun ν ↦ (SB z).levelCoord j ν (equivRealProdCLM (invChart
          ((S.g ν a).symm ((y ν).domain.flagPointToward (S.f ν a) (S.f ν b.val))))))
          atTop (𝓝 w) ∧
        (S.L b.val).w₀ ∞ = S.u a (fB z j) (equivRealProdCLM.symm w))) :
    ∀ᶠ ν in atTop, S.g ν a (invChart.symm (equivRealProdCLM.symm ((SB z).levelRescale j ν w))) ∉
      (y ν).domain.marking.specialPoints (S.f ν a) := by
  have hz0 := SphereBubbleTreeLimit.equivRealProdCLM_symm_ne_zero_of_mem_atInfty_bubblingZ
    (S.zero_notMem_atInfty_Z a) z.property
  -- The points tend to `z`, read in the chart at `∞`, that is to the point `1 / z` of `ℂ`.
  have hx : Tendsto (fun ν ↦ invChart.symm (equivRealProdCLM.symm ((SB z).levelRescale j ν w)))
      atTop (𝓝 (invChart.symm (equivRealProdCLM.symm z.val))) :=
    (OnePoint.isOpenEmbedding_invChart_symm.continuous.comp
      equivRealProdCLM.symm.continuous).continuousAt.tendsto.comp
      ((SB z).tendsto_levelRescale_of_isConvergentRoot j w)
  have hsep {q : ℕ → OnePoint ℂ} {l : OnePoint ℂ} (hq : Tendsto q atTop (𝓝 l))
      (hl : l ≠ invChart.symm (equivRealProdCLM.symm z.val)) :
      ∀ᶠ ν in atTop, q ν ≠ invChart.symm (equivRealProdCLM.symm ((SB z).levelRescale j ν w)) :=
    (hq.prodMk_nhds hx).eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hl)
  refine S.eventually_g_notMem_specialPoints
    (S.eventually_g_invChart_symm_levelRescale_ne_flagPoint_parentDart a z.property (SB z) j w)
    fun b ↦ ?_
  rcases BubbleLevelTree.isChildPlace_iff.1 (hC b) with
    h | ⟨q, hqT, hq, -⟩ | ⟨z', hz', -⟩ | ⟨z', hz', hL, -⟩
  · -- The nodes tend to `∞`, which is not `1 / z`.
    refine hsep h fun e ↦ ?_
    rw [OnePoint.invChart_symm_of_ne_zero hz0] at e
    exact OnePoint.infty_ne_coe _ e
  · -- The nodes tend to a point `q` at which no child of the root is found, so not to `1 / z`.
    refine hsep hq fun e ↦ hqT _ (hrB z) ?_
    rw [OnePoint.invChart_symm_of_ne_zero hz0] at e
    rw [hwB z, OnePoint.coe_injective e]
  · -- The nodes tend to a bubbling point of the affine chart.
    exact hsep hz'
      (SphereBubbleTreeLimit.coe_ne_invChart_symm_of_mem_bubblingZ z'.property z.property)
  · by_cases hzz : z' = z
    · -- The nodes are placed in the tree at `z` itself.
      subst hzz
      exact (hL.eventually_ne_levelRescale
        (fun i ↦ ((SB z').prop i).eventually_pos.mono fun _ h ↦ h.ne') hw
        fun h ↦ hne b ⟨hz', h⟩).mono fun ν h e ↦ h (by
          rw [e, invChart.right_inv (by rw [OnePoint.invChart_target]; trivial),
            ContinuousLinearEquiv.apply_symm_apply])
    · -- The nodes tend to another bubbling point of the chart at `∞`.
      exact hsep hz' fun e ↦ hzz (Subtype.ext (equivRealProdCLM.symm.injective
        (OnePoint.isOpenEmbedding_invChart_symm.injective e)))

end SymplecticGeometry.Floer.Trajectory.SphereComponentLimits

end
