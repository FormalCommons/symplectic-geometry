/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import SymplecticGeometry.Analysis.Calculus.FDeriv.CompNear

/-!
# Closeness read in a chart, after a `C¹` map

Let `e` be a chart of a `C¹` manifold `N` over a nontrivially normed field `𝕜`, `a` a map from a
normed space into `N`, `C¹` near a compact set `C` that it sends into the source of `e`, and `g`
a map from `N` to a normed space, `C¹` on an open set `W` that contains `a '' C`. If a map `ψ`
is close enough to `a` on `C` in value and derivative, read in `e`, then `ψ` maps `C` into `W`,
and `g ∘ ψ` is as close as we like to `g ∘ a` on `C` in value and derivative
(`IsCompact.exists_pos_forall_mem_and_norm_comp_sub_lt_of_mem_atlas`).

The proof applies `IsCompact.exists_pos_forall_mem_and_norm_comp_sub_lt` to `e ∘ a` and to the
expression `g ∘ e.symm` of `g` in the chart.
-/

public section

open Set Filter Topology
open scoped Manifold

variable {𝕜 F E G N : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(𝕜, E) 1 N]

/-- **Closeness in a chart gives closeness after a `C¹` map.** Let `e` be a chart of a `C¹`
manifold `N`, `g : N → G` a map `C¹` on an open `W`, and `a : F → N` a map `C¹` on an open
`Ua` that sends a compact `C ⊆ Ua` into `e.source ∩ W`. For every `ε > 0` there is `η > 0` such
that every `ψ : F → N` continuous at the points of `C`, with `e ∘ ψ` differentiable there, and
which at every `x ∈ C` lies in `e.source` with `e ∘ ψ` and its derivative within `η` of
`e ∘ a` and its derivative, satisfies at every `x ∈ C`: `ψ x ∈ W`, and `g ∘ ψ` and its
derivative are within `ε` of `g ∘ a` and its derivative. -/
theorem IsCompact.exists_pos_forall_mem_and_norm_comp_sub_lt_of_mem_atlas {C : Set F}
    (hC : IsCompact C) {e : OpenPartialHomeomorph N E} (he : e ∈ atlas E N)
    {g : N → G} {W : Set N} (hWo : IsOpen W) (hg : ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, G) 1 g W)
    {a : F → N} {Ua : Set F} (hUa : IsOpen Ua) (hCUa : C ⊆ Ua)
    (ha : ContMDiffOn 𝓘(𝕜, F) 𝓘(𝕜, E) 1 a Ua) (haC : MapsTo a C (e.source ∩ W))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ ψ : F → N, (∀ x ∈ C, ContinuousAt ψ x) →
      (∀ x ∈ C, DifferentiableAt 𝕜 (e ∘ ψ) x) →
      (∀ x ∈ C, ψ x ∈ e.source ∧ ‖e (ψ x) - e (a x)‖ < η ∧
        ‖fderiv 𝕜 (e ∘ ψ) x - fderiv 𝕜 (e ∘ a) x‖ < η) → ∀ x ∈ C,
      ψ x ∈ W ∧ ‖g (ψ x) - g (a x)‖ < ε ∧
        ‖fderiv 𝕜 (g ∘ ψ) x - fderiv 𝕜 (g ∘ a) x‖ < ε := by
  -- `f₁ = e ∘ a` is `C¹` on the open set `Ua ∩ a ⁻¹' e.source`
  set Ue := Ua ∩ a ⁻¹' e.source
  have hUe : IsOpen Ue := ha.continuousOn.isOpen_inter_preimage hUa e.open_source
  have hCUe : C ⊆ Ue := fun x hx ↦ ⟨hCUa hx, (haC hx).1⟩
  have hf₁ : ContDiffOn 𝕜 1 (e ∘ a) Ue := contMDiffOn_iff_contDiffOn.1 <|
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓘(𝕜, E)) (n := 1)
      he)).comp (ha.mono inter_subset_left) fun _ hx ↦ hx.2
  -- `f₂ = g ∘ e.symm` is `C¹` on the open set `Wj = e.target ∩ e.symm ⁻¹' W`
  set Wj := e.target ∩ e.symm ⁻¹' W
  have hWj : IsOpen Wj := e.continuousOn_symm.isOpen_inter_preimage e.open_target hWo
  have hf₂ : ContDiffOn 𝕜 1 (g ∘ e.symm) Wj := contMDiffOn_iff_contDiffOn.1 <|
    hg.comp ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (I := 𝓘(𝕜, E)) (n := 1) he)).mono inter_subset_left) fun _ hy ↦ hy.2
  have hf₁W : MapsTo (e ∘ a) C Wj := fun x hx ↦
    ⟨e.map_source (haC hx).1, by simpa [e.left_inv (haC hx).1] using (haC hx).2⟩
  obtain ⟨η, hη, H⟩ := hC.exists_pos_forall_mem_and_norm_comp_sub_lt
    (fun x hx ↦ (hf₁.differentiableOn one_ne_zero x (hCUe hx)).differentiableAt
      (hUe.mem_nhds (hCUe hx)))
    ((hf₁.continuousOn_fderiv_of_isOpen hUe le_rfl).mono hCUe) hWj hf₁W hf₂ hε
  refine ⟨η, hη, fun ψ hψc hψd hψ x hx ↦ ?_⟩
  obtain ⟨hψe, -⟩ := hψ x hx
  obtain ⟨hWψ, H0, H1⟩ := H (e ∘ ψ) hψd (fun x hx ↦ (hψ x hx).2.1)
    (fun x hx ↦ (hψ x hx).2.2) x hx
  -- near `x`, `g ∘ ψ` and `g ∘ a` factor through `e` as `(g ∘ e.symm) ∘ (e ∘ _)`
  have hψeq : g ∘ ψ =ᶠ[𝓝 x] (g ∘ e.symm) ∘ (e ∘ ψ) := by
    filter_upwards [(hψc x hx).preimage_mem_nhds (e.open_source.mem_nhds hψe)] with y hy
    simp [e.left_inv hy]
  have haeq : g ∘ a =ᶠ[𝓝 x] (g ∘ e.symm) ∘ (e ∘ a) := by
    filter_upwards [((ha x (hCUa hx)).continuousWithinAt.continuousAt
      (hUa.mem_nhds (hCUa hx))).preimage_mem_nhds (e.open_source.mem_nhds (haC hx).1)]
      with y hy
    simp [e.left_inv hy]
  refine ⟨by simpa [e.left_inv hψe] using hWψ.2, ?_, ?_⟩
  · simpa [e.left_inv hψe, e.left_inv (haC hx).1] using H0
  · rwa [hψeq.fderiv_eq, haeq.fderiv_eq]

end
