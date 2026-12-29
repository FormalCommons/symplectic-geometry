/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereComponentTrees
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.InvChart
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.MovingPoint
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Uniform

/-!
# The points of the sphere components that correspond to points of their limit spheres

Let `L : SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit e δ η x v g` be the limit of
the sphere components `v k` of Floer trajectories `x k`, read through diffeomorphisms `g k` of the
Riemann sphere. Call a point `w : ℂ` *regular* for `L` if it is a bubbling point of neither chart:
`equivRealProdCLM w ∉ L.affine.bubblingZ`, and, if `w ≠ 0`,
`equivRealProdCLM w⁻¹ ∉ L.atInfty.bubblingZ`. These are the bubbling points that carry mass and
trees of spheres; a point of `L.affine.Z` or `L.atInfty.Z` outside them may still be regular,
since the other chart covers it. A regular `w` names the point `g k w` of the component `v k`.
This file shows that the maps of the components at these points converge to the limit sphere
`L.w₀`:

* locally uniformly on the set of regular points, through `e`
  (`SphereBubbleTreeLimit.tendstoLocallyUniformlyOn_sphereMap_coe`), and so uniformly on each of
  its compact subsets (`TendstoLocallyUniformlyOn.tendstoUniformlyOn`);
* along points `y k → w` of the Riemann sphere, for a regular `w` and an inducing `e`
  (`SphereBubbleTreeLimit.tendsto_sphereMap_of_tendsto_coe_of_notMem`).

For the limits of all the sphere components of a sequence of trajectories at once
(`SymplecticGeometry.Floer.Trajectory.SphereComponentLimits`, such as the field `spheres` of a
`SymplecticGeometry.Floer.BubblingLimit.ChainLimit`), the points `g ν a q` of the components
`f ν a` are moreover pairwise distinct (`SphereComponentLimits.prodMk_val_f_g_inj`), and the
point `g ν a w` of a `w : ℂ` is never the node of `f ν a` toward its parent
(`SphereComponentLimits.g_coe_ne_flagPoint_parentDart`), which is `g ν a ∞`. Both hold for every
`ν`, not only eventually. With the results above, applied to the limit `L a` of each component,
they give the root level of the points of the sequence that correspond to points of the limits
of its sphere components; the limit sphere `(L a).w₀` is the root sphere of the tree of `L a`
(`SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sphere_root`).

## Main results

* `Floer.Trajectory.SphereBubbleTreeLimit.tendstoLocallyUniformlyOn_sphereMap_coe`:
  the locally uniform convergence on the regular points.
* `Floer.Trajectory.SphereBubbleTreeLimit.tendsto_sphereMap_of_tendsto_coe_of_notMem`:
  the convergence along moving points.
* `SymplecticGeometry.Floer.Trajectory.SphereComponentLimits.prodMk_val_f_g_inj` and
  `SymplecticGeometry.Floer.Trajectory.SphereComponentLimits.g_coe_ne_flagPoint_parentDart`: the
  points are distinct, and are not the nodes toward the parents.

## Proof

In the closed disc of radius `ρ` of a chart, its points of `Z` are those of `bubblingZ`
(`ChartBubbleTreeLimit.equivRealProdCLM_mem_bubblingZ_iff_of_norm_le`). So a regular `w` with
`‖w‖ ≤ L.r` is a point of the disc of radius `2` of the affine chart that is not in
`L.affine.Z`. Otherwise `w ≠ 0` and `‖w⁻¹‖ < L.r⁻¹ < 2`, and `w = invChart.symm w⁻¹` is the
image of a point of the disc of radius `2` of the chart at `∞` that is not in `L.atInfty.Z`
(`SphereBubbleTreeLimit.notMem_affine_Z_or_notMem_atInfty_Z`). So the results come from the
convergence in the two charts:
`SphereBubbleTreeLimit.tendstoLocallyUniformlyOn_image_union` and the moving-point lemmas
`SphereBubbleTreeLimit.tendsto_sphereMap_of_tendsto_coe` and
`SphereBubbleTreeLimit.tendsto_sphereMap_of_tendsto_invChart_symm`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Chapter 5, the Möbius transformations attached to the components of a limit stable map.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Complex Filter Function Metric OnePoint Set Topology TauCeti NodalGluing
open scoped Manifold

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] {σ : JHSimplex ω n}

namespace SphereBubbleTreeLimit

variable {γx : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))}
  {e : M → F} {δ η : ℝ} {x : ∀ k, Trajectory σ (γx k) (γy k) (β k)}
  {v : ∀ k, {v // v ∉ range (x k).domain.cylinders}}
  {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
  (L : SphereBubbleTreeLimit e δ η x v g)

/-- **A regular point is read in one of the two charts.** If `w : ℂ` is a bubbling point of
neither chart of a sphere limit `L` (`equivRealProdCLM w ∉ L.affine.bubblingZ`, and
`equivRealProdCLM w⁻¹ ∉ L.atInfty.bubblingZ` if `w ≠ 0`), then `w` lies in the disc of radius `2`
of the affine chart and off `L.affine.Z`, or `w ≠ 0` and `w⁻¹` lies in the disc of radius `2` of
the chart at `∞` and off `L.atInfty.Z`. -/
theorem notMem_affine_Z_or_notMem_atInfty_Z {w : ℂ}
    (hw : equivRealProdCLM w ∉ L.affine.bubblingZ)
    (hw' : w ≠ 0 → equivRealProdCLM w⁻¹ ∉ L.atInfty.bubblingZ) :
    (‖w‖ < 2 ∧ equivRealProdCLM w ∉ L.affine.Z) ∨
      (w ≠ 0 ∧ ‖w⁻¹‖ < 2 ∧ equivRealProdCLM w⁻¹ ∉ L.atInfty.Z) := by
  rcases le_or_gt ‖w‖ L.r with hr | hr
  · -- In the closed disc of radius `L.r`, `w` is read in the affine chart.
    exact .inl ⟨hr.trans_lt L.r_lt_two, fun hZ ↦
      hw ((ChartBubbleTreeLimit.equivRealProdCLM_mem_bubblingZ_iff_of_norm_le hr).2 hZ)⟩
  · -- Outside it, `w⁻¹` is read in the chart at `∞`, at `‖w⁻¹‖ < L.r⁻¹`.
    have hw0 : w ≠ 0 := norm_pos_iff.1 (L.r_pos.trans hr)
    have hinv : ‖w⁻¹‖ < L.r⁻¹ := by
      rw [norm_inv]
      exact inv_strictAnti₀ L.r_pos hr
    exact .inr ⟨hw0, hinv.trans L.inv_r_lt_two, fun hZ ↦ hw' hw0
      ((ChartBubbleTreeLimit.equivRealProdCLM_mem_bubblingZ_iff_of_norm_le hinv.le).2 hZ)⟩

/-- **The maps of the components converge locally uniformly at the regular points.** For a
sphere limit `L`, the maps `w ↦ e ((x k).sphereMap (v k).property (g k w))` on `ℂ` converge to
`w ↦ e (L.w₀ w)` locally uniformly on the set of the points `w` that are bubbling points of
neither chart: `equivRealProdCLM w ∉ L.affine.bubblingZ`, and
`equivRealProdCLM w⁻¹ ∉ L.atInfty.bubblingZ` if `w ≠ 0`. -/
theorem tendstoLocallyUniformlyOn_sphereMap_coe :
    TendstoLocallyUniformlyOn (fun k (w : ℂ) ↦ e ((x k).sphereMap (v k).property (g k w)))
      (fun w ↦ e (L.w₀ w)) atTop
      {w | equivRealProdCLM w ∉ L.affine.bubblingZ ∧
        (w ≠ 0 → equivRealProdCLM w⁻¹ ∉ L.atInfty.bubblingZ)} := by
  refine L.tendstoLocallyUniformlyOn_image_union.comp _ (fun w ⟨hw, hw'⟩ ↦ ?_)
    continuous_coe.continuousOn
  rcases L.notMem_affine_Z_or_notMem_atInfty_Z hw hw' with ⟨hr, hZ⟩ | ⟨hw0, hr, hZ⟩
  · refine Or.inl ⟨equivRealProdCLM w, ⟨?_, hZ⟩, ?_⟩
    · rwa [mem_preimage, ContinuousLinearEquiv.symm_apply_apply, mem_ball_zero_iff]
    · simp only [ContinuousLinearEquiv.symm_apply_apply]
  · refine Or.inr ⟨equivRealProdCLM w⁻¹, ⟨?_, hZ⟩, ?_⟩
    · rwa [mem_preimage, ContinuousLinearEquiv.symm_apply_apply, mem_ball_zero_iff]
    · simp only [ContinuousLinearEquiv.symm_apply_apply]
      exact invChart_symm_inv hw0

/-- **The maps of the components along moving points tending to a regular point.** For a sphere
limit `L` with an inducing `e`, and a point `w : ℂ` that is a bubbling point of neither chart
(`equivRealProdCLM w ∉ L.affine.bubblingZ`, and `equivRealProdCLM w⁻¹ ∉ L.atInfty.bubblingZ` if
`w ≠ 0`), if points `y k` of the Riemann sphere tend to `w`, then the values of the maps of the
components `v k` at `g k (y k)` tend to `L.w₀ w`. -/
theorem tendsto_sphereMap_of_tendsto_coe_of_notMem (he : IsInducing e) {y : ℕ → OnePoint ℂ}
    {w : ℂ} (hy : Tendsto y atTop (𝓝 (w : OnePoint ℂ)))
    (hw : equivRealProdCLM w ∉ L.affine.bubblingZ)
    (hw' : w ≠ 0 → equivRealProdCLM w⁻¹ ∉ L.atInfty.bubblingZ) :
    Tendsto (fun k ↦ (x k).sphereMap (v k).property (g k (y k))) atTop
      (𝓝 (L.w₀ (w : OnePoint ℂ))) := by
  rcases L.notMem_affine_Z_or_notMem_atInfty_Z hw hw' with ⟨hr, hZ⟩ | ⟨hw0, hr, hZ⟩
  · exact L.tendsto_sphereMap_of_tendsto_coe he hy hr hZ
  · rw [← invChart_symm_inv hw0] at hy ⊢
    exact L.tendsto_sphereMap_of_tendsto_invChart_symm he hy hr hZ

end SphereBubbleTreeLimit

namespace SphereComponentLimits

variable {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)} {e : M → F} {δ : ℝ}
  {y : ℕ → Trajectory σ γx γy β} {N : ℕ} {c : ∀ ν, Fin N → Fin ((y ν).domain.length + 1)}
  {τ : ℕ → Fin N → ℝ} (S : SphereComponentLimits e δ y c τ)

/-- **The points of the components named by the reparametrizations are distinct.** The point
`S.g ν a q` of the component `S.f ν a` of the domain of `y ν` is the point `S.g ν a' q'` of the
component `S.f ν a'` exactly when `a = a'` and `q = q'`. -/
theorem prodMk_val_f_g_inj (ν : ℕ) {a a' : Fin S.k} {q q' : OnePoint ℂ} :
    ((S.f ν a : (y ν).domain.V), S.g ν a q) = ((S.f ν a' : (y ν).domain.V), S.g ν a' q') ↔
      a = a' ∧ q = q' := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hq⟩ ↦ ha ▸ hq ▸ rfl⟩
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  obtain rfl := (S.f ν).injective (Subtype.ext h₁)
  exact ⟨rfl, (S.g ν a).injective h₂⟩

/-- **The points of the components named by points of `ℂ` are not the nodes toward the
parents.** For `w : ℂ`, the point `S.g ν a w` of the component `S.f ν a` differs from the point
of that component at its node toward its parent, which is `S.g ν a ∞` (`g_apply_infty`). -/
theorem g_coe_ne_flagPoint_parentDart (ν : ℕ) (a : Fin S.k) (w : ℂ) :
    S.g ν a w ≠ (flagPoint (y ν).domain.data ((y ν).domain.parentDart (S.f ν a))).2 := by
  rw [← S.g_apply_infty]
  exact (S.g ν a).injective.ne (coe_ne_infty w)

end SphereComponentLimits

end SymplecticGeometry.Floer.Trajectory

end
