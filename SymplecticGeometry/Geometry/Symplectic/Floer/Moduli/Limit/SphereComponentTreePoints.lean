/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.MovingPoint
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereComponentTrees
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
  off the bubbling points of the level, along the sequence
  (`TauCeti.SmoothTwoForm.BubbleTreeSpheres.tendsto_apply_levelRescale`) and locally uniformly in
  `w` through `e`
  (`TauCeti.SmoothTwoForm.BubbleTreeSpheres.tendstoLocallyUniformlyOn_levelRescale`);
  both hold for every tree of spheres, not only for those of a sphere limit;
* these points are eventually not the node of the component toward its parent. In the affine
  chart this holds at every step, since the point is `g k` of a point of `ℂ`
  (`SymplecticGeometry.Floer.Trajectory.SphereComponentLimits.g_coe_ne_flagPoint_parentDart`
  applies as it is). In the chart at `∞` it holds eventually
  (`SphereComponentLimits.eventually_g_invChart_symm_levelRescale_ne_flagPoint_parentDart`),
  since the rescaled points tend to the bubbling point `z`
  (`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_add_smul`), which is not `0` as the limits of a
  `SphereComponentLimits` do not bubble at `∞`.

## Main results

* `TauCeti.SmoothTwoForm.BubbleTreeSpheres.tendsto_apply_levelRescale` and
  `TauCeti.SmoothTwoForm.BubbleTreeSpheres.tendstoLocallyUniformlyOn_levelRescale`: the
  convergence of the maps at the rescaled points of a level to the sphere of the level.
* `Floer.Trajectory.SphereComponentLimits.eventually_g_invChart_symm_ne_flagPoint_parentDart`
  and its form on a tree at a bubbling point of the chart at `∞`,
  `SphereComponentLimits.eventually_g_invChart_symm_levelRescale_ne_flagPoint_parentDart`.

The convergence comes from the field `tendstoLocallyUniformlyOn` of
`TauCeti.SmoothTwoForm.IsBubbleLevel` and from
`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_apply_add_smul`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Chapter 5, the Möbius transformations attached to the components of a limit stable map.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Filter Set Topology TauCeti
open Complex (equivRealProdCLM)
open OnePoint (invChart)
open scoped Manifold OnePoint

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [NormedAddCommGroup F]

namespace TauCeti.SmoothTwoForm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {e : M → F} {u : ℕ → ℝ × ℝ → M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
  {J₀ : SmoothAlmostComplexStructure I M} {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
  {s₀ : ℕ → ℝ × ℝ} {ε₀ : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ}

namespace BubbleTreeSpheres

variable (T : BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m)

/-- **The maps at the rescaled points of a level converge locally uniformly to its sphere.** For a
level `i` of a tree of spheres of the maps `uₙ`, the maps `y ↦ e (uₙ (T.levelRescale i n y))`
converge to `y ↦ e (T.sphere i y)`, `y` read in `ℂ` through `Complex.equivRealProdCLM`, locally
uniformly off the bubbling points of the level. -/
theorem tendstoLocallyUniformlyOn_levelRescale (i : T.ι) :
    TendstoLocallyUniformlyOn (fun n y ↦ e (u n (T.levelRescale i n y)))
      (fun y ↦ e (T.sphere i (equivRealProdCLM.symm y))) atTop (↑(T.Z i))ᶜ := by
  simpa only [Function.comp_def, ← BubbleTreeLevels.levelRescale_def, sphere_coe,
    ContinuousLinearEquiv.apply_symm_apply] using (T.isBubbleLevel i).tendstoLocallyUniformlyOn

/-- **The maps at a rescaled point of a level converge to its sphere.** For a level `i` of a tree
of spheres of the maps `uₙ`, with an inducing `e`, and a point `y` of the plane that is not a
bubbling point of the level, `uₙ (T.levelRescale i n y)` tends to the sphere of the level at `y`,
read in `ℂ` through `Complex.equivRealProdCLM`. -/
theorem tendsto_apply_levelRescale (he : IsInducing e) (i : T.ι) {y : ℝ × ℝ} (hy : y ∉ T.Z i) :
    Tendsto (fun n ↦ u n (T.levelRescale i n y)) atTop
      (𝓝 (T.sphere i (equivRealProdCLM.symm y))) := by
  simpa only [← BubbleTreeLevels.levelRescale_def, sphere_coe,
    ContinuousLinearEquiv.apply_symm_apply] using
    (T.isBubbleLevel i).tendsto_apply_add_smul he tendsto_const_nhds hy

end BubbleTreeSpheres

end TauCeti.SmoothTwoForm

namespace SymplecticGeometry.Floer.Trajectory.SphereComponentLimits

open NodalGluing

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)} {e : M → F} {δ : ℝ}
  {y : ℕ → Trajectory σ γx γy β} {N : ℕ} {c : ∀ ν, Fin N → Fin ((y ν).domain.length + 1)}
  {τ : ℕ → Fin N → ℝ} (S : SphereComponentLimits e δ y c τ)

/-- **Points of the chart at `∞` near a nonzero point are not the node toward the parent.** If
points `w ν` of `ℂ` tend to `z ≠ 0`, then eventually the point `S.g ν a (invChart.symm (w ν))` of
the component `S.f ν a` differs from its node toward its parent, `S.g ν a ∞`: eventually
`w ν ≠ 0`, and then `invChart.symm (w ν)` is the point `(w ν)⁻¹` of `ℂ`. -/
theorem eventually_g_invChart_symm_ne_flagPoint_parentDart (a : Fin S.k) {w : ℕ → ℂ} {z : ℂ}
    (hw : Tendsto w atTop (𝓝 z)) (hz : z ≠ 0) :
    ∀ᶠ ν in atTop, S.g ν a (invChart.symm (w ν)) ≠
      (flagPoint (y ν).domain.data ((y ν).domain.parentDart (S.f ν a))).2 := by
  filter_upwards [hw.eventually_ne hz] with ν hν
  rw [OnePoint.invChart_symm_of_ne_zero hν]
  exact S.g_coe_ne_flagPoint_parentDart ν a _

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
      (flagPoint (y ν).domain.data ((y ν).domain.parentDart (S.f ν a))).2 :=
by
  obtain ⟨-, ⟨_, hε⟩, hsw⟩ := T.prop j
  -- The rescaled points tend to `z`, which is not `0`.
  have hlim : Tendsto (fun ν ↦ T.levelRescale j ν w) atTop (𝓝 z) := by
    simpa only [← SmoothTwoForm.BubbleTreeLevels.levelRescale_def] using
      (T.isBubbleLevel j).tendsto_add_smul hε hsw w
  exact S.eventually_g_invChart_symm_ne_flagPoint_parentDart a
    ((equivRealProdCLM.symm.continuous.tendsto z).comp hlim)
    (SphereBubbleTreeLimit.equivRealProdCLM_symm_ne_zero_of_mem_atInfty_bubblingZ
      (S.zero_notMem_atInfty_Z a) hz)

end SymplecticGeometry.Floer.Trajectory.SphereComponentLimits

end
