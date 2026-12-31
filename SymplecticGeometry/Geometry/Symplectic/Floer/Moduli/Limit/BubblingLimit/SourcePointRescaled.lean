/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.SourcePoint
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostClusterTree
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The maps at the rescaled points of a constant level, off the bubbling points of a level

Let `h : B.ChainLimit e E₀ y hL c` exhibit the bubbling limit `B` as the limit of the trajectories
`y ν`, let `z ∈ h.Z i` be a bubbling point of a level `i` of `B`, and let `j` be a level of the
tree of spheres `h.T i z`. Let `Q` be a tree of rescaled differences along `id`
(`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree`) of points that tend to `wQ` in the
coordinates of `j`, with centres `cQ` and scales `εQ`, and let `x` be a constant level of `Q`.
The points of `x` at `w` are the points `ChainLimit.sourcePoint h i z (.inl j) p ν` of `y ν` at
`p = cQ x ν + εQ x ν • w`.

This file treats the case where `wQ` is not a bubbling point of `j`. The centres of every
constant level of `Q` tend to `wQ`
(`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.tendsto_center_of_notMem_range`) and
its scales tend to `0`, so the rescaled points tend to `wQ`, locally uniformly in `w`. Near `wQ`
the maps of `y ν` at the points of `j` converge to the sphere of `j`, locally uniformly
(`ChainLimit.tendstoLocallyUniformlyOn_u_treePoint`), so the maps at the points of `x` converge to
the constant value of that sphere at `wQ`: along moving points by
`ChainLimit.tendsto_u_treePoint`, and locally uniformly on the whole plane by Tau Ceti's
`TendstoLocallyUniformlyOn.tendstoLocallyUniformly_comp_add_smul`.

## Main results

* `ChainLimit.tendsto_u_sourcePoint_inl_center_add_smul`: for `w ν → w'`, the maps of `y ν` at the
  points of `x` at `w ν` tend to the sphere of `j` at `wQ`.
* `ChainLimit.tendstoLocallyUniformlyOn_u_sourcePoint_inl_center_add_smul`: after `e`, they
  converge to that constant locally uniformly in `w` on the whole plane.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Chapter 5, the ghost components in the proof of Theorem 5.3.1.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Filter Set Topology TauCeti
open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer.BubblingLimit.ChainLimit

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)} {F : Type*}
  [NormedAddCommGroup F] {e : M → F} {E₀ : ℝ} {y : ℕ → Trajectory σ γx γy β} {L : ℕ}
  {hL : ∀ ν, (y ν).domain.length = L} {K : Fin (L + 1) → ℕ} {c : ∀ r, Fin (K r + 1) → ℕ → ℝ}
  {B : BubblingLimit σ γx γy β}
  {w₁ : ℝ × ℝ} {s : Type*} {Q : BubbleLevelTree w₁} {zQ : s → ℕ → ℝ × ℝ} {wQ : ℝ × ℝ}
  {eQ : s ↪ Q.ι} {cQ : Q.ι → ℕ → ℝ × ℝ} {εQ : Q.ι → ℕ → ℝ}

variable (h : B.ChainLimit e E₀ y hL c)

/-- **The maps at moving rescaled points of a constant level.** Let `e` be inducing, let `Q` be a
tree of rescaled differences along `id` of points that tend to `wQ`, with centres `cQ` and scales
`εQ`, and let `x` be a constant level of `Q`. If `wQ` is not a bubbling point of the level `j` of
the tree `h.T i z`, then for points `w ν → w'` the maps of `y ν` at the points named by
`cQ x ν + εQ x ν • w ν` in the coordinates of `j` tend to the sphere of `j` at `wQ`, read in `ℂ`
through `Complex.equivRealProdCLM`. -/
theorem tendsto_u_sourcePoint_inl_center_add_smul (he : Topology.IsInducing e)
    {i : Fin (B.k + 1)} {z : h.Z i} {j : (h.T i z).ι}
    (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ) {x : Q.ι} (hx : x ∉ range eQ)
    (hwQ : wQ ∉ (h.T i z).Z j) {w : ℕ → ℝ × ℝ} {w' : ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w')) :
    Tendsto (fun ν ↦ (y ν).u (h.sourcePoint i z (.inl j) (cQ x ν + εQ x ν • w ν) ν)) atTop
      (𝓝 ((h.T i z).sphere j (equivRealProdCLM.symm wQ))) := by
  simp only [sourcePoint_inl]
  exact h.tendsto_u_treePoint he (hQ.tendsto_center_add_smul hx hw) hwQ

/-- **The maps at the rescaled points of a constant level converge locally uniformly.** Let `e` be
continuous, let `Q` be a tree of rescaled differences along `id` of points that tend to `wQ`, with
centres `cQ` and scales `εQ`, and let `x` be a constant level of `Q`. If `wQ` is not a bubbling
point of the level `j` of the tree `h.T i z`, then after `e` the maps
`w ↦ (y ν).u (h.sourcePoint i z (.inl j) (cQ x ν + εQ x ν • w) ν)` converge to the constant value
of the sphere of `j` at `wQ`, locally uniformly on the whole plane. -/
theorem tendstoLocallyUniformlyOn_u_sourcePoint_inl_center_add_smul (he : Continuous e)
    {i : Fin (B.k + 1)} {z : h.Z i} {j : (h.T i z).ι}
    (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ) {x : Q.ι} (hx : x ∉ range eQ)
    (hwQ : wQ ∉ (h.T i z).Z j) :
    TendstoLocallyUniformlyOn
      (fun ν w ↦ e ((y ν).u (h.sourcePoint i z (.inl j) (cQ x ν + εQ x ν • w) ν)))
      (fun _ ↦ e ((h.T i z).sphere j (equivRealProdCLM.symm wQ))) atTop univ := by
  have hU : (↑((h.T i z).Z j) : Set (ℝ × ℝ))ᶜ ∈ 𝓝 wQ :=
    ((h.T i z).Z j).finite_toSet.isClosed.isOpen_compl.mem_nhds hwQ
  have hv : ContinuousAt (fun p : ℝ × ℝ ↦ e ((h.T i z).sphere j (equivRealProdCLM.symm p))) wQ :=
    (he.comp (((h.T i z).contMDiff_sphere j).continuous.comp
      (OnePoint.continuous_coe.comp equivRealProdCLM.symm.continuous))).continuousAt
  simp only [sourcePoint_inl, tendstoLocallyUniformlyOn_univ]
  exact (h.tendstoLocallyUniformlyOn_u_treePoint i z j).tendstoLocallyUniformly_comp_add_smul hU hv
    (hQ.tendsto_center_of_notMem_range hx) (hQ.tendsto_scale hx)

end SymplecticGeometry.Floer.BubblingLimit.ChainLimit

end
