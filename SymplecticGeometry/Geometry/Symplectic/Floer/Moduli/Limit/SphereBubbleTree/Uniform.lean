/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Limit
import SymplecticGeometry.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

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

* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.tendstoUniformlyOn_compl_bubblingZ`:
  the uniform convergence above.

## Proof

The closed disc of radius `L.r` in the affine chart and the open disc of radius `L.r⁻¹` in the
chart at `∞` cover the Riemann sphere, and both lie in the disc of radius `2` of their chart, since
`1 < L.r < 2`. A bubbling point of a chart in its disc is a point of its `bubblingZ`, since no
bubbling point lies on the circle of its radius (`ChartBubbleTreeLimit.norm_ne`). So every point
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
  set W : ℕ → OnePoint ℂ → M := fun k ↦ (x k).sphereMap (v k).property ∘ g k
  set ψa : ℝ × ℝ → OnePoint ℂ := fun y ↦ ((equivRealProdCLM.symm y : ℂ) : OnePoint ℂ)
  set ψi : ℝ × ℝ → OnePoint ℂ := fun y ↦ invChart.symm (equivRealProdCLM.symm y)
  have hψa : IsOpenEmbedding ψa :=
    isOpenEmbedding_coe.comp equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding
  have hinv : IsOpenEmbedding (invChart.symm : ℂ → OnePoint ℂ) :=
    invChart.symm.isOpenEmbedding (by rw [OpenPartialHomeomorph.symm_source, invChart_target])
  have hψi : IsOpenEmbedding ψi :=
    hinv.comp equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding
  have hS : ∀ Z : Finset (ℝ × ℝ),
      IsOpen (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z) := fun Z ↦
    (isOpen_ball.preimage equivRealProdCLM.symm.continuous).sdiff Z.finite_toSet.isClosed
  -- The convergence in each chart, read on the Riemann sphere.
  have ha : TendstoLocallyUniformlyOn (fun k ↦ e ∘ W k) (e ∘ L.w₀) atTop
      (ψa '' (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑L.affine.Z)) :=
    L.affine.tendstoLocallyC1On.tendstoLocallyUniformlyOn_comp.image_of_isInducing
      hψa.isInducing
  have hi : TendstoLocallyUniformlyOn (fun k ↦ e ∘ W k) (e ∘ L.w₀) atTop
      (ψi '' (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑L.atInfty.Z)) :=
    L.atInfty.tendstoLocallyC1On.tendstoLocallyUniformlyOn_comp.image_of_isInducing
      hψi.isInducing
  have hU := ha.union (hψa.isOpenMap _ (hS _)) (hψi.isOpenMap _ (hS _)) hi
  set K := ((⋃ z ∈ L.affine.bubblingZ, ψa '' ball z ρ) ∪
    ⋃ z ∈ L.atInfty.bubblingZ, ψi '' ball z ρ)ᶜ
  -- A point of a chart within its radius, off the small balls, is no bubbling point of it.
  have hmem : ∀ {ψ : ℝ × ℝ → OnePoint ℂ} {r : ℝ} {Z B : Finset (ℝ × ℝ)}, r < 2 →
      (∀ z ∈ Z, ‖equivRealProdCLM.symm z‖ ≠ r) →
      (∀ z, z ∈ B ↔ z ∈ Z ∧ ‖equivRealProdCLM.symm z‖ < r) →
      (∀ z ∈ B, ψ z ∉ K) → ∀ y, ‖equivRealProdCLM.symm y‖ ≤ r → ψ y ∈ K →
      ψ y ∈ ψ '' (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z) := by
    intro ψ r Z B hr hne hB hK y hy hyK
    refine ⟨y, ⟨mem_ball_zero_iff.2 (hy.trans_lt hr), fun hyZ ↦ ?_⟩, rfl⟩
    exact hK y ((hB y).2 ⟨hyZ, hy.lt_of_ne (hne y hyZ)⟩) hyK
  have hKa : ∀ z ∈ L.affine.bubblingZ, ψa z ∉ K := fun z hz hzK ↦
    hzK (Or.inl (mem_biUnion hz ⟨z, mem_ball_self hρ, rfl⟩))
  have hKi : ∀ z ∈ L.atInfty.bubblingZ, ψi z ∉ K := fun z hz hzK ↦
    hzK (Or.inr (mem_biUnion hz ⟨z, mem_ball_self hρ, rfl⟩))
  have hr : 0 < L.r := one_pos.trans L.one_lt_r
  have hr' : L.r⁻¹ < 2 := (inv_lt_one_of_one_lt₀ L.one_lt_r).trans one_lt_two
  have hmemA := hmem L.r_lt_two L.affine.norm_ne
    (fun _ ↦ ChartBubbleTreeLimit.mem_bubblingZ_iff) hKa
  have hmemI := hmem hr' L.atInfty.norm_ne
    (fun _ ↦ ChartBubbleTreeLimit.mem_bubblingZ_iff) hKi
  refine (hU.mono fun p hp ↦ ?_).tendstoUniformlyOn ?_
  · induction p using OnePoint.rec with
    | infty =>
      have h0 : ψi 0 = ∞ := by simp [ψi, invChart_symm_zero]
      rw [← h0] at hp ⊢
      exact Or.inr (hmemI 0 (by simpa using (inv_pos.2 hr).le) hp)
    | coe c =>
      by_cases hc : ‖c‖ ≤ L.r
      · have hc' : ψa (equivRealProdCLM c) = c := by
          simp only [ψa, ContinuousLinearEquiv.symm_apply_apply]
        rw [← hc'] at hp ⊢
        exact Or.inl (hmemA _ (by rwa [ContinuousLinearEquiv.symm_apply_apply]) hp)
      · have hc0 : c ≠ 0 := by
          rintro rfl
          exact hc (by simpa using hr.le)
        have hc' : ψi (equivRealProdCLM c⁻¹) = c := by
          simp only [ψi, ContinuousLinearEquiv.symm_apply_apply,
            invChart_symm_of_ne_zero (inv_ne_zero hc0), inv_inv]
        rw [← hc'] at hp ⊢
        refine Or.inr (hmemI _ ?_ hp)
        rw [ContinuousLinearEquiv.symm_apply_apply, norm_inv]
        exact inv_anti₀ hr (not_le.1 hc).le
  · refine IsOpen.isClosed_compl ?_ |>.isCompact
    exact (isOpen_biUnion fun z _ ↦ hψa.isOpenMap _ isOpen_ball).union
      (isOpen_biUnion fun z _ ↦ hψi.isOpenMap _ isOpen_ball)

end SphereBubbleTreeLimit

end SymplecticGeometry.Floer.Trajectory

end
