/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Limit
import SymplecticGeometry.Topology.UniformSpace.LocallyUniformConvergence
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.InvChart

/-!
# Uniform convergence of the sphere maps of a sphere component off its bubbling points

Let `L : SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit e δ η x v g` be the limit of
the sphere components `v k` of Floer trajectories `x k`, read through diffeomorphisms `g k` of the
Riemann sphere, and write `W k = (x k).sphereMap (v k).property ∘ g k`. The structure gives, in
each of the two charts of the Riemann sphere (the affine chart and the chart
`OnePoint.invChart.symm` at `∞`, both in the real coordinates `Complex.equivRealProdCLM`),
locally uniform convergence of the readings of the `W k`, through `e`, to those of `L.w₀`, off
the bubbling points of that chart in the disc of radius `2`. This file combines the two charts:
for every `ρ > 0`, the maps `e ∘ W k` converge to `e ∘ L.w₀` uniformly on the complement of the
images of the balls `ball z ρ` about the points `z` of `L.affine.bubblingZ` in the affine chart
and of `L.atInfty.bubblingZ` in the chart at `∞`.

## Main results

* `Floer.Trajectory.SphereBubbleTreeLimit.tendstoLocallyUniformlyOn_image_union`:
  the maps `e ∘ W k` converge to `e ∘ L.w₀` locally uniformly on the union of the images of the
  points of the two charts, in the disc of radius `2`, that are not bubbling points of the chart.
* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.tendstoUniformlyOn_compl_bubblingZ`:
  the uniform convergence above.

## Proof

The closed disc of radius `L.r` in the affine chart and the closed disc of radius `L.r⁻¹` in the
chart at `∞` cover the Riemann sphere
(`OnePoint.image_coe_closedBall_union_image_invChart_symm_closedBall`), and both lie in the disc
of radius `2` of their chart, since `1 < L.r < 2`. A bubbling point of a chart in its closed disc
is a point of its `bubblingZ` (`ChartBubbleTreeLimit.mem_bubblingZ_iff_of_norm_le`). So every point
off the small balls is the image, in one of the charts, of a point of the disc of radius `2` that
is not a bubbling point of that chart, where the convergence is locally uniform. Locally uniform
convergence in a chart passes to the image of the chart's open set
(`TendstoLocallyUniformlyOn.image_of_isInducing`), the two images are open, so the convergence is
locally uniform on their union (`TendstoLocallyUniformlyOn.union`), and the complement of the
small balls is compact, so it is uniform there
(`TendstoLocallyUniformlyOn.tendstoUniformlyOn`).

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Complex Filter Function Metric OnePoint Set Topology TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] {σ : JHSimplex ω n}
  {γx : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))}
  {e : M → F} {δ η : ℝ} {x : ∀ k, Trajectory σ (γx k) (γy k) (β k)}
  {v : ∀ k, {v // v ∉ range (x k).domain.cylinders}}
  {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}

namespace SphereBubbleTreeLimit

/-- **Locally uniform convergence off the bubbling points of both charts.** For a sphere limit
`L` of the maps `W k = (x k).sphereMap (v k).property ∘ g k`, the maps `e ∘ W k` converge to
`e ∘ L.w₀` locally uniformly on the union of two open sets of the Riemann sphere: the image,
under the inclusion of `ℂ`, of the points of the disc of radius `2` of the affine chart that are
not bubbling points of `L.affine`, and the image, under the chart `OnePoint.invChart.symm` at
`∞`, of the points of the disc of radius `2` of that chart that are not bubbling points of
`L.atInfty`, both read in the real coordinates `Complex.equivRealProdCLM`. -/
theorem tendstoLocallyUniformlyOn_image_union (L : SphereBubbleTreeLimit e δ η x v g) :
    TendstoLocallyUniformlyOn (fun k ↦ e ∘ (x k).sphereMap (v k).property ∘ g k) (e ∘ L.w₀)
      atTop ((fun y ↦ ((equivRealProdCLM.symm y : ℂ) : OnePoint ℂ)) ''
          (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑L.affine.Z) ∪
        (fun y ↦ invChart.symm (equivRealProdCLM.symm y)) ''
          (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑L.atInfty.Z)) := by
  have hψa : IsOpenEmbedding fun y : ℝ × ℝ ↦ ((equivRealProdCLM.symm y : ℂ) : OnePoint ℂ) :=
    isOpenEmbedding_coe.comp equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding
  have hψi : IsOpenEmbedding fun y : ℝ × ℝ ↦ invChart.symm (equivRealProdCLM.symm y) :=
    isOpenEmbedding_invChart_symm.comp equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding
  have hS : ∀ Z : Finset (ℝ × ℝ),
      IsOpen (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z) := fun Z ↦
    (isOpen_ball.preimage equivRealProdCLM.symm.continuous).sdiff Z.finite_toSet.isClosed
  -- The convergence in each chart, read on the Riemann sphere.
  exact (L.affine.tendstoLocallyC1On.tendstoLocallyUniformlyOn_comp.image_of_isInducing
      hψa.isInducing).union (hψa.isOpenMap _ (hS _)) (hψi.isOpenMap _ (hS _))
    (L.atInfty.tendstoLocallyC1On.tendstoLocallyUniformlyOn_comp.image_of_isInducing
      hψi.isInducing)

/-- **Uniform convergence off the bubbling points of both charts.** For a sphere limit `L` of the
maps `W k = (x k).sphereMap (v k).property ∘ g k` and every `ρ > 0`, the maps `e ∘ W k` converge
to `e ∘ L.w₀` uniformly on the complement in the Riemann sphere of the images of the balls
`ball z ρ` of `ℝ × ℝ`, read in the real coordinates `Complex.equivRealProdCLM`, about the points
`z` of `L.affine.bubblingZ` under the inclusion of `ℂ`, and about the points `z` of
`L.atInfty.bubblingZ` under the chart `OnePoint.invChart.symm` at `∞`. -/
theorem tendstoUniformlyOn_compl_bubblingZ (L : SphereBubbleTreeLimit e δ η x v g) {ρ : ℝ}
    (hρ : 0 < ρ) :
    TendstoUniformlyOn (fun k ↦ e ∘ (x k).sphereMap (v k).property ∘ g k) (e ∘ L.w₀) atTop
      ((⋃ z ∈ L.affine.bubblingZ,
          (fun y ↦ ((equivRealProdCLM.symm y : ℂ) : OnePoint ℂ)) '' ball z ρ) ∪
        ⋃ z ∈ L.atInfty.bubblingZ,
          (fun y ↦ invChart.symm (equivRealProdCLM.symm y)) '' ball z ρ)ᶜ := by
  set ψa : ℝ × ℝ → OnePoint ℂ := fun y ↦ ((equivRealProdCLM.symm y : ℂ) : OnePoint ℂ)
  set ψi : ℝ × ℝ → OnePoint ℂ := fun y ↦ invChart.symm (equivRealProdCLM.symm y)
  have hψa : IsOpenEmbedding ψa :=
    isOpenEmbedding_coe.comp equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding
  have hψi : IsOpenEmbedding ψi :=
    isOpenEmbedding_invChart_symm.comp equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding
  have hU := L.tendstoLocallyUniformlyOn_image_union
  have hr : 0 < L.r := one_pos.trans L.one_lt_r
  have hr' : L.r⁻¹ < 2 := (inv_lt_one_of_one_lt₀ L.one_lt_r).trans one_lt_two
  refine (hU.mono fun p hp ↦ ?_).tendstoUniformlyOn ?_
  · -- A point off the small balls lies, in one of the charts, in the closed disc of the chart's
    -- radius, where a bubbling point of the chart is a point of its `bubblingZ`.
    have hp' := mem_univ p
    rw [← image_coe_closedBall_union_image_invChart_symm_closedBall hr] at hp'
    rcases hp' with ⟨c, hc, rfl⟩ | ⟨w, hw, rfl⟩
    · have hψc : ψa (equivRealProdCLM c) = c := by
        simp only [ψa, ContinuousLinearEquiv.symm_apply_apply]
      rw [mem_closedBall_zero_iff] at hc
      refine Or.inl ⟨equivRealProdCLM c, ⟨mem_ball_zero_iff.2 <| by
          simpa only [ContinuousLinearEquiv.symm_apply_apply] using hc.trans_lt L.r_lt_two,
        fun hZ ↦ hp (Or.inl (mem_biUnion
          ((ChartBubbleTreeLimit.equivRealProdCLM_mem_bubblingZ_iff_of_norm_le hc).2 hZ)
          ⟨_, mem_ball_self hρ, hψc⟩))⟩, hψc⟩
    · have hψw : ψi (equivRealProdCLM w) = invChart.symm w := by
        simp only [ψi, ContinuousLinearEquiv.symm_apply_apply]
      rw [mem_closedBall_zero_iff] at hw
      refine Or.inr ⟨equivRealProdCLM w, ⟨mem_ball_zero_iff.2 <| by
          simpa only [ContinuousLinearEquiv.symm_apply_apply] using hw.trans_lt hr',
        fun hZ ↦ hp (Or.inr (mem_biUnion
          ((ChartBubbleTreeLimit.equivRealProdCLM_mem_bubblingZ_iff_of_norm_le hw).2 hZ)
          ⟨_, mem_ball_self hρ, hψw⟩))⟩, hψw⟩
  · refine IsOpen.isClosed_compl ?_ |>.isCompact
    exact (isOpen_biUnion fun z _ ↦ hψa.isOpenMap _ isOpen_ball).union
      (isOpen_biUnion fun z _ ↦ hψi.isOpenMap _ isOpen_ball)

end SphereBubbleTreeLimit

end SymplecticGeometry.Floer.Trajectory

end
