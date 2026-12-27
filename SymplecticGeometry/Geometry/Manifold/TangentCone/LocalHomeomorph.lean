/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.TangentCone.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import TauCeti.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Maps injective on the tangent space of a slice-chart set

Let `A` be a set in a boundaryless manifold `M` whose model is a finite-dimensional space `E`,
and let a chart `q` of the maximal atlas flatten `A` onto a subspace `L` near a point `z ∈ A`. A
map `φ : E → F`, read in the extended chart at `z`, that is `C¹` at the point of `z` and whose
derivative there is injective on the tangent space of `A` at `z` (the span of
`TauCeti.mtangentConeAt`), with `F` of the dimension of that tangent space, restricts to a local
homeomorphism of `A`, as a subspace, at `z`
(`TauCeti.IsSliceChart.exists_openPartialHomeomorph_comp_extChartAt`).

The proof parametrizes `A` near `z` by `L` through the inverse of `q`: in the chart at `z` this
parametrization has the inverse of the derivative of the transition map as its derivative, which
carries `L` onto the tangent space of `A` (`TauCeti.IsSliceChart.span_mtangentConeAt_eq_comap`).
So `φ` along it has an invertible strict derivative, and the inverse function theorem
(`HasStrictFDerivAt.toOpenPartialHomeomorph`) gives a local homeomorphism of `L`. It is composed
with the chart of `A` that `q` induces (`OpenPartialHomeomorph.subtypeCoord`, through a continuous
projection onto `L`).

## Main results

* `TauCeti.IsSliceChart.exists_openPartialHomeomorph_comp_extChartAt`: the local homeomorphism.
-/

public section

open Set
open scoped Manifold Topology

namespace TauCeti

variable {𝕜 E F M : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [TopologicalSpace M] [ChartedSpace E M] {n : WithTop ℕ∞} [IsManifold 𝓘(𝕜, E) n M]
  {q : OpenPartialHomeomorph M E} {L : Submodule 𝕜 E} {A : Set M} {z : M}

/-- **A map injective on the tangent space is a local homeomorphism of a slice-chart set.** Let a
chart `q` of the `C^n` maximal atlas, `n ≠ 0`, flatten `A` onto a subspace `L` near `z ∈ A`, and let
`φ : E → F` be `C¹` at the point of `z` in the extended chart at `z`, with derivative there
injective on the tangent space `T` of `A` at `z`, and `dim F = dim T`. Then `φ` read in the
extended chart at `z` is, near `z`, a local homeomorphism of the subspace `A`: there is an
`OpenPartialHomeomorph` of `A` into `F`, defined at `z`, whose source lies in the source of the
extended chart and which agrees there with `φ ∘ extChartAt 𝓘(𝕜, E) z`. -/
theorem IsSliceChart.exists_openPartialHomeomorph_comp_extChartAt (hn : n ≠ 0)
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hs : IsSliceChart q (L : Set E) A)
    (hzq : z ∈ q.source) (hzA : z ∈ A) {φ : E → F}
    (hφ : ContDiffAt 𝕜 1 φ (extChartAt 𝓘(𝕜, E) z z))
    (hinj : InjOn (fderiv 𝕜 φ (extChartAt 𝓘(𝕜, E) z z))
      (Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) A z) : Set E))
    (hdim : Module.finrank 𝕜 (Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) A z)) =
      Module.finrank 𝕜 F) :
    ∃ e : OpenPartialHomeomorph A F, ⟨z, hzA⟩ ∈ e.source ∧
      ∀ x ∈ e.source, (x : M) ∈ (extChartAt 𝓘(𝕜, E) z).source ∧
        e x = φ (extChartAt 𝓘(𝕜, E) z x) := by
  have hL : IsClosed (L : Set E) := L.isClosed_of_finiteDimensional
  set p := chartAt E z
  have hext : ⇑(extChartAt 𝓘(𝕜, E) z) = p := by
    rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
  have hsrc : (extChartAt 𝓘(𝕜, E) z).source = p.source := extChartAt_source _ _
  rw [hext] at hφ hinj ⊢
  rw [hsrc]
  -- the transition map from the chart at `z` to `q` and its derivative `A'`
  set ψ := p.symm.trans q with hψ_def
  have hzp : z ∈ p.source := mem_chart_source E z
  have hy : p z ∈ ψ.source := by simp [ψ, hzq, hzp]
  obtain ⟨A', hA'⟩ := exists_hasFDerivAt_symm_trans hn (IsManifold.chart_mem_maximalAtlas z) hq hy
  have hψz : ψ (p z) = q z := by simp [ψ, p.left_inv hzp]
  have hqzt : q z ∈ ψ.target := hψz ▸ ψ.map_source hy
  have hψsymm : ψ.symm (q z) = p z := by rw [← hψz, ψ.left_inv hy]
  -- the tangent space of `A` at `z` is the preimage of `L` under `A'`
  have hmf : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q z = (A' : E →L[𝕜] E) := by
    have h := hA'
    rw [OpenPartialHomeomorph.coe_trans] at h
    exact (hasMFDerivAt_iff_hasFDerivAt_comp_chartAt_symm.2 h).mfderiv
  have hspan := hs.span_mtangentConeAt_eq_comap hn hq hL hzq hzA
  rw [hmf] at hspan
  -- the strict derivative of `ψ.symm` at `q z` is the inverse of `A'`
  have hψsymmA : HasFDerivAt ψ.symm (A'.symm : E →L[𝕜] E) (q z) :=
    ψ.hasFDerivAt_symm hqzt (hψsymm ▸ hA')
  have hψsymmS : HasStrictFDerivAt ψ.symm (A'.symm : E →L[𝕜] E) (q z) :=
    (contDiffAt_symm_trans_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas z) hq
      hqzt).hasStrictFDerivAt hψsymmA hn
  have hφS : HasStrictFDerivAt φ (fderiv 𝕜 φ (p z)) (ψ.symm (q z)) := by
    rw [hψsymm]
    exact hφ.hasStrictFDerivAt (hφ.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  -- the map `φ` along the parametrization of `A` by `L`
  have hqzL : q z ∈ L := (hs.mem_iff hzq).1 hzA
  set l₀ : L := ⟨q z, hqzL⟩
  set D : L →L[𝕜] F := (fderiv 𝕜 φ (p z)).comp ((A'.symm : E →L[𝕜] E).comp L.subtypeL)
  have hg : HasStrictFDerivAt (fun l : L ↦ φ (ψ.symm l)) D l₀ :=
    hφS.comp (l₀ : E) hψsymmS |>.comp l₀ L.subtypeL.hasStrictFDerivAt
  have hmemT (l : L) : A'.symm (l : E) ∈ Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) A z) := by
    rw [hspan]
    -- `hspan` takes the preimage under `A'` as a map of tangent spaces, which are `E`
    change A' (A'.symm (l : E)) ∈ L
    rw [A'.apply_symm_apply]
    exact l.property
  have hDinj : Function.Injective D := fun l₁ l₂ h ↦
    Subtype.ext (A'.symm.injective (hinj (hmemT l₁) (hmemT l₂) h))
  have hLdim : Module.finrank 𝕜 L = Module.finrank 𝕜 F := by
    rw [← hdim, hs.finrank_span_mtangentConeAt hn hq hL hzq hzA]
  set D' : L ≃L[𝕜] F :=
    ((D : L →ₗ[𝕜] F).linearEquivOfInjective hDinj hLdim).toContinuousLinearEquiv
  have hD' : (D' : L →L[𝕜] F) = D :=
    ContinuousLinearMap.ext fun l ↦ LinearMap.linearEquivOfInjective_apply hDinj hLdim l
  rw [← hD'] at hg
  -- the chart of `A` induced by `q`
  obtain ⟨π, hπ⟩ := (Submodule.ClosedComplemented.of_finiteDimensional L)
  let C : OpenPartialHomeomorph A L := q.subtypeCoord A ⟨⟨z, hzA⟩⟩ Subtype.val π
    (fun h ↦ (hs.mem_iff (q.map_target h)).2 (by rw [q.right_inv h]; exact Subtype.prop _))
    (fun hx hxA ↦ by rw [hπ ⟨_, (hs.mem_iff hx).1 hxA⟩])
    (fun l _ ↦ hπ l) continuous_subtypeVal π.continuous.continuousOn
  have hCsrc : C.source = Subtype.val ⁻¹' q.source := by
    exact q.subtypeCoord_source A _ _ _ _ _ _ _ _
  have hC (x : A) (hx : (x : M) ∈ q.source) : C x = ⟨q x, (hs.mem_iff hx).1 x.property⟩ := by
    have hx' : x ∈ C.source := by rw [hCsrc]; exact hx
    exact Subtype.ext (q.subtypeCoord_parametrization_apply A _ _ _ _ _ _ _ _ hx')
  -- restrict to where the parametrization lands in the chart at `z`
  set H := hg.toOpenPartialHomeomorph
  set e := (C.trans H).restrOpen (Subtype.val ⁻¹' p.source)
    (p.open_source.preimage continuous_subtypeVal)
  have he : e.source = (C.source ∩ C ⁻¹' H.source) ∩ Subtype.val ⁻¹' p.source := by
    rw [OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.trans_source]
  refine ⟨e, ?_, fun x hx ↦ ?_⟩
  · rw [he]
    refine ⟨⟨hCsrc ▸ hzq, ?_⟩, hzp⟩
    rw [mem_preimage, hC _ hzq]
    exact hg.mem_toOpenPartialHomeomorph_source
  · rw [he, hCsrc] at hx
    obtain ⟨⟨hxq, -⟩, hxp⟩ := hx
    refine ⟨hxp, ?_⟩
    rw [OpenPartialHomeomorph.coe_restrOpen, OpenPartialHomeomorph.trans_apply, hC _ hxq,
      hg.toOpenPartialHomeomorph_coe]
    have hx' : p x ∈ ψ.source := by
      rw [hψ_def, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
      exact ⟨p.map_source hxp, by rw [mem_preimage, p.left_inv hxp]; exact hxq⟩
    have : ψ (p x) = q x := by simp [ψ, p.left_inv hxp]
    simp only [← this, ψ.left_inv hx']

end TauCeti

end
