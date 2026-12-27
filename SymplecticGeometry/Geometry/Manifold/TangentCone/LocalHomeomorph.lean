/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.TangentCone.Basic
public import Mathlib.Topology.Algebra.Module.Complement
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import TauCeti.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Maps injective on the tangent space of a slice-chart set

A chart `q` that flattens a set `A` onto a submodule `L` with a closed complement induces a chart
of the subspace `A` with values in `L` (`TauCeti.IsSliceChart.submoduleChart`): it reads `q`
through a continuous projection onto `L`, which changes nothing on `A`. The chart and its API are
adapted from Tau Ceti's `TauCeti.IsSliceChart.subtypeChart` and its lemmas in
`TauCeti/Geometry/Manifold/LocallyFlat/Basic.lean`, generalized from the zero slice of a product
to a submodule with a closed complement: `TauCeti.IsSliceChart.symm_coe_mem` adapts
`TauCeti.IsSliceChart.symm_mk_zero_mem`, the private step `coe_choose_apply` adapts
`TauCeti.IsSliceChart.mk_fst_zero_eq`, and the source, target and evaluation lemmas of
`submoduleChart` adapt `subtypeChart_source`, `subtypeChart_target`, `subtypeChart_mk_zero_eq` and
`coe_subtypeChart_symm_apply`.

Let `A` be a set in a boundaryless manifold `M` whose model is a finite-dimensional space `E`,
and let a chart `q` of the maximal atlas flatten `A` onto a subspace `L` near a point `z ∈ A`. A
map `φ : E → F`, read in the extended chart at `z`, that has a strict derivative at the point of
`z` which is injective on the tangent space of `A` at `z` (the span of `TauCeti.mtangentConeAt`),
with `F` of the dimension of that tangent space, restricts to a local homeomorphism of `A`, as a
subspace, at `z` (`TauCeti.IsSliceChart.exists_openPartialHomeomorph_comp_extChartAt`), so it
sends neighbourhoods of `z` within `A` onto neighbourhoods
(`TauCeti.IsSliceChart.image_mem_nhds_of_mem_nhdsWithin`).

The proof parametrizes `A` near `z` by `L` through the inverse of `q`: in the chart at `z` this
parametrization has the inverse of the derivative of the transition map as its strict derivative
(`TauCeti.exists_hasStrictFDerivAt_symm_trans`, `OpenPartialHomeomorph.hasStrictFDerivAt_symm`),
and that inverse carries `L` onto the tangent space of `A`
(`TauCeti.IsSliceChart.span_mtangentConeAt_eq_comap`). So `φ` along the parametrization has an
injective, hence invertible, strict derivative, and the inverse function theorem
(`HasStrictFDerivAt.toOpenPartialHomeomorph`) gives a local homeomorphism of `L`. It is composed
with `TauCeti.IsSliceChart.submoduleChart`.

## Main definitions

* `TauCeti.IsSliceChart.submoduleChart`: the chart of `A` induced by a slice chart onto `L`.

## Main results

* `TauCeti.IsSliceChart.exists_openPartialHomeomorph_comp_extChartAt`: the local homeomorphism.
* `TauCeti.IsSliceChart.image_mem_nhds_of_mem_nhdsWithin`: such a map sends neighbourhoods of `z`
  within `A` onto neighbourhoods.
-/

public section

open Set
open scoped Manifold Topology

namespace TauCeti

namespace IsSliceChart

section SubmoduleChart

variable {R X E : Type*} [Ring R] [TopologicalSpace X] [TopologicalSpace E] [AddCommGroup E]
  [Module R E] {q : OpenPartialHomeomorph X E} {L : Submodule R E} {A : Set X}

/-- The inverse of a slice chart onto a submodule `L` sends the points of `L` in its target into
the flattened set. -/
theorem symm_coe_mem (hs : IsSliceChart q (L : Set E) A) {l : L} (hl : (l : E) ∈ q.target) :
    q.symm l ∈ A :=
  (hs.mem_iff (q.map_target hl)).2 (by rw [q.right_inv hl]; exact l.property)

/-- On the flattened set, the chosen projection onto `L` fixes the coordinates of a slice chart
onto `L`. -/
private theorem coe_choose_apply (hs : IsSliceChart q (L : Set E) A) (hL : L.ClosedComplemented)
    {x : X} (hx : x ∈ q.source) (hxA : x ∈ A) : (hL.choose (q x) : E) = q x := by
  rw [hL.choose_spec ⟨_, (hs.mem_iff hx).1 hxA⟩]

/-- The chart of a set `A` induced by a slice chart `q` that flattens `A` onto a submodule `L`
with a closed complement. Its source is the part of `A` in the source of `q`, where it reads `q`
with values in `L`; its coordinates are those of `q` followed by a continuous projection onto `L`,
chosen once. -/
noncomputable def submoduleChart (hs : IsSliceChart q (L : Set E) A) (hL : L.ClosedComplemented)
    [Nonempty A] : OpenPartialHomeomorph A L :=
  q.subtypeCoord A inferInstance Subtype.val hL.choose hs.symm_coe_mem (coe_choose_apply hs hL)
    (fun l _ ↦ hL.choose_spec l) continuous_subtypeVal hL.choose.continuous.continuousOn

variable (hs : IsSliceChart q (L : Set E) A) (hL : L.ClosedComplemented) [Nonempty A]

/-- The source of `submoduleChart` is the part of `A` in the source of the slice chart. -/
@[simp]
theorem submoduleChart_source : (hs.submoduleChart hL).source = Subtype.val ⁻¹' q.source := by
  unfold submoduleChart
  apply OpenPartialHomeomorph.subtypeCoord_source

/-- The target of `submoduleChart` is the part of `L` in the target of the slice chart. -/
@[simp]
theorem submoduleChart_target : (hs.submoduleChart hL).target = Subtype.val ⁻¹' q.target := by
  unfold submoduleChart
  apply OpenPartialHomeomorph.subtypeCoord_target

/-- On the source of the slice chart, `submoduleChart` reads the slice chart. -/
@[simp]
theorem coe_submoduleChart_apply {x : A} (hx : (x : X) ∈ q.source) :
    (hs.submoduleChart hL x : E) = q x := by
  replace hx : x ∈ (hs.submoduleChart hL).source := by rw [submoduleChart_source]; exact hx
  unfold submoduleChart at hx ⊢
  exact OpenPartialHomeomorph.subtypeCoord_parametrization_apply _ _ _ _ _ _ _ _ _ _ hx

/-- On the target of the slice chart, the inverse of `submoduleChart` is that of the slice
chart. -/
@[simp]
theorem coe_submoduleChart_symm_apply {l : L} (hl : (l : E) ∈ q.target) :
    ((hs.submoduleChart hL).symm l : X) = q.symm l := by
  unfold submoduleChart
  apply OpenPartialHomeomorph.coe_subtypeCoord_symm_apply
  exact hl

end SubmoduleChart

variable {𝕜 E F M : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [TopologicalSpace M] [ChartedSpace E M] {n : WithTop ℕ∞} [IsManifold 𝓘(𝕜, E) n M]
  {q : OpenPartialHomeomorph M E} {L : Submodule 𝕜 E} {A : Set M} {z : M}

/-- **A map injective on the tangent space is a local homeomorphism of a slice-chart set.** Let a
chart `q` of the `C^n` maximal atlas, `n ≠ 0`, flatten `A` onto a subspace `L` near `z ∈ A`, and let
`φ : E → F` have a strict derivative `φ'` at the point of `z` in the extended chart at `z`, with
`φ'` injective on the tangent space `T` of `A` at `z`, and `dim F = dim T`. Then `φ` read in the
extended chart at `z` is, near `z`, a local homeomorphism of the subspace `A`: there is an
`OpenPartialHomeomorph` of `A` into `F`, defined at `z`, whose source lies in the source of the
extended chart and which agrees there with `φ ∘ extChartAt 𝓘(𝕜, E) z`. -/
theorem exists_openPartialHomeomorph_comp_extChartAt (hn : n ≠ 0)
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hs : IsSliceChart q (L : Set E) A)
    (hzq : z ∈ q.source) (hzA : z ∈ A) {φ : E → F} {φ' : E →L[𝕜] F}
    (hφ : HasStrictFDerivAt φ φ' (extChartAt 𝓘(𝕜, E) z z))
    (hinj : InjOn φ' (Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) A z) : Set E))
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
  rw [hext] at hφ ⊢
  rw [hsrc]
  -- the transition map from the chart at `z` to `q` and its strict derivative `A'`
  set ψ := p.symm.trans q with hψ_def
  have hzp : z ∈ p.source := mem_chart_source E z
  have hy : p z ∈ ψ.source := by simp [ψ, hzq, hzp]
  obtain ⟨A', hA'⟩ :=
    exists_hasStrictFDerivAt_symm_trans hn (IsManifold.chart_mem_maximalAtlas z) hq hy
  have hψz : ψ (p z) = q z := by simp [ψ, p.left_inv hzp]
  have hqzt : q z ∈ ψ.target := hψz ▸ ψ.map_source hy
  have hψsymm : ψ.symm (q z) = p z := by rw [← hψz, ψ.left_inv hy]
  -- the tangent space of `A` at `z` is the preimage of `L` under `A'`
  have hmf : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q z = (A' : E →L[𝕜] E) := by
    have h := hA'.hasFDerivAt
    rw [OpenPartialHomeomorph.coe_trans] at h
    exact (hasMFDerivAt_iff_hasFDerivAt_comp_chartAt_symm.2 h).mfderiv
  have hspan := hs.span_mtangentConeAt_eq_comap hn hq hL hzq hzA
  rw [hmf] at hspan
  -- the strict derivative of `ψ.symm` at `q z` is the inverse of `A'`
  have hψsymmS : HasStrictFDerivAt ψ.symm (A'.symm : E →L[𝕜] E) (q z) :=
    ψ.hasStrictFDerivAt_symm hqzt (hψsymm ▸ hA')
  rw [← hψsymm] at hφ
  -- the map `φ` along the parametrization of `A` by `L`
  have hqzL : q z ∈ L := (hs.mem_iff hzq).1 hzA
  set l₀ : L := ⟨q z, hqzL⟩
  set D : L →L[𝕜] F := φ'.comp ((A'.symm : E →L[𝕜] E).comp L.subtypeL)
  have hg : HasStrictFDerivAt (fun l : L ↦ φ (ψ.symm l)) D l₀ :=
    hφ.comp (l₀ : E) hψsymmS |>.comp l₀ L.subtypeL.hasStrictFDerivAt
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
  obtain ⟨D', hD'⟩ := (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq hLdim).2 hDinj
  rw [← hD'] at hg
  -- the chart of `A` induced by `q`
  have : Nonempty A := ⟨⟨z, hzA⟩⟩
  set C := hs.submoduleChart (Submodule.ClosedComplemented.of_finiteDimensional L)
  have hCsrc : C.source = Subtype.val ⁻¹' q.source := hs.submoduleChart_source _
  have hC (x : A) (hx : (x : M) ∈ q.source) : C x = ⟨q x, (hs.mem_iff hx).1 x.property⟩ :=
    Subtype.ext (hs.coe_submoduleChart_apply _ hx)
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

/-- **A map injective on the tangent space is open within a slice-chart set.** Under the
hypotheses of `TauCeti.IsSliceChart.exists_openPartialHomeomorph_comp_extChartAt`, the map
`φ ∘ extChartAt 𝓘(𝕜, E) z` sends every neighbourhood of `z` within `A` onto a neighbourhood of
`φ (extChartAt 𝓘(𝕜, E) z z)` in `F`. -/
theorem image_mem_nhds_of_mem_nhdsWithin (hn : n ≠ 0)
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hs : IsSliceChart q (L : Set E) A)
    (hzq : z ∈ q.source) (hzA : z ∈ A) {φ : E → F} {φ' : E →L[𝕜] F}
    (hφ : HasStrictFDerivAt φ φ' (extChartAt 𝓘(𝕜, E) z z))
    (hinj : InjOn φ' (Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) A z) : Set E))
    (hdim : Module.finrank 𝕜 (Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) A z)) =
      Module.finrank 𝕜 F) {V : Set M} (hV : V ∈ 𝓝[A] z) :
    (fun x ↦ φ (extChartAt 𝓘(𝕜, E) z x)) '' V ∈ 𝓝 (φ (extChartAt 𝓘(𝕜, E) z z)) := by
  obtain ⟨e, hze, he⟩ := hs.exists_openPartialHomeomorph_comp_extChartAt hn hq hzq hzA hφ hinj hdim
  have hV' : Subtype.val ⁻¹' V ∩ e.source ∈ 𝓝 (⟨z, hzA⟩ : A) :=
    Filter.inter_mem (preimage_coe_mem_nhds_subtype.2 hV) (e.open_source.mem_nhds hze)
  have himg := e.image_mem_nhds hze hV'
  rw [(he _ hze).2] at himg
  refine Filter.mem_of_superset himg ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hx.1, ((he x hx.2).2).symm⟩

end IsSliceChart

end TauCeti

end
