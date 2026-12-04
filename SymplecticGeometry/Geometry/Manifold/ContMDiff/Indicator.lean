/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Topology.OpenPartialHomeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Topology.Algebra.Support

/-!
# Extending a function by zero along a chart

Let `e` be an open partial homeomorphism from a Hausdorff space `M`, and `K` a compact subset of
its target. The source of `e` and the complement of `e.symm '' K` are open and cover `M`, so a
map on `M` that is `C^n` on both is `C^n`
(`OpenPartialHomeomorph.contMDiff_of_contMDiffOn_source_of_contMDiffOn_compl`). This is the step
shared by the extensions by zero of the library. It applies to sections of a vector bundle too,
such as differential forms, through their maps to the total space.

The same cover, without a chart: a function that is `C^n` on an open set `U` and vanishes on `U`
outside a closed subset `K` of `U` is `C^n` once extended by `0` off `U`
(`ContMDiffOn.contMDiff_indicator_of_isClosed`), since `U` and the complement of `K` are open and
cover `M`. This is the manifold form of Tau Ceti's `ContDiffOn.contDiff_indicator_of_isClosed`,
with the same hypotheses.

The extension by zero to `M` of a function on the model vector space read through an extended
chart is Tau Ceti's `OpenPartialHomeomorph.contMDiff_indicator_comp_extend`. This file goes the
other way:

* `PartialDiffeomorph.support_indicator_comp_symm_subset`,
  `PartialDiffeomorph.tsupport_indicator_comp_symm_subset`,
  `PartialDiffeomorph.hasCompactSupport_indicator_comp_symm`,
  `PartialDiffeomorph.continuous_indicator_comp_symm` and
  `PartialDiffeomorph.contMDiff_indicator_comp_symm`: a function `χ` on `M` whose support is
  compact and lies in the source of a partial diffeomorphism `ψ` onto an open subset of a
  Hausdorff manifold `N`, transported to `χ ∘ ψ.symm` and extended by zero off `ψ.target`, is
  supported in `ψ '' tsupport χ`, so has compact support, and is continuous, or `C^n`, when `χ`
  is. When `N` is a normed space, the last gives `PartialDiffeomorph.contDiff_indicator_comp_symm`.
* `PartialDiffeomorph.contMDiff_indicator_image_comp_symm`: the same for a function that is only
  `C^n` on an open `W ⊆ ψ.source` and vanishes on `W` outside a subset `C` whose image `ψ '' C`
  is closed, transported to `ψ '' W` and extended by zero off it. Here `N` need not be
  Hausdorff.
* `PartialDiffeomorph.eventually_indicator_comp_eq`: in the direction of `ψ`, a function `β` on
  `N` that equals `c` near a set `S`, pulled back to `β ∘ ψ` and extended by zero off
  `ψ.source`, equals `c` near the points of `ψ.source` that `ψ` sends into `S`.

* `PartialDiffeomorph.contMDiff_indicator_smul_comp_symm`: for a `C^n` cutoff `β` on `M` whose
  support is compact and lies in `ψ.source`, and a function `h` that is `C^n` on `ψ.target`, the
  product `(β ∘ ψ.symm) • h` on `ψ.target`, extended by zero off it, is `C^n`, by
  `PartialDiffeomorph.contMDiff_indicator_image_comp_symm`. This is the counterpart, for a
  partial diffeomorphism, of
  `OpenPartialHomeomorph.exists_contMDiff_tsupport_subset_apply_symm_eq_smul` below.
* `PartialDiffeomorph.contMDiff_add_indicator_smul_sub`: hence the join
  `f + 1_{ψ.target} · (β ∘ ψ.symm) • (g - f)` of a `C^n` function `f` on `N` and a function `g`
  that is `C^n` on `ψ.target` is `C^n`. It is `f`
  near every point off `ψ '' tsupport β`
  (`PartialDiffeomorph.add_indicator_smul_sub_eventuallyEq_of_notMem`), and `g` near `ψ p`
  wherever `β` is `1` near `p`
  (`PartialDiffeomorph.add_indicator_smul_sub_eventuallyEq_of_eventually_eq_one`).

Combined with Tau Ceti's extension, a function `g` on `M` whose reading in a chart `e` is `C^n`
on an open `s`, times `β ∘ e` for a `C^n` function `β` supported in a compact `K ⊆ s`, extends
by zero to a `C^n` function supported in `e.symm '' K`
(`OpenPartialHomeomorph.exists_contMDiff_tsupport_subset_apply_symm_eq_smul`).
-/

public section

open Set Topology
open scoped Manifold

section Indicator

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A function that is `C^n` on an open set `U` and vanishes on `U` outside a closed set `K ⊆ U`,
extended by `0` off `U`, is `C^n`. -/
theorem ContMDiffOn.contMDiff_indicator_of_isClosed {f : M → F} {U K : Set M}
    (hf : ContMDiffOn I 𝓘(𝕜, F) n f U) (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hfK : U ∩ Function.support f ⊆ K) : ContMDiff I 𝓘(𝕜, F) n (U.indicator f) :=
  contMDiff_of_contMDiffOn_union_of_isOpen (hf.congr fun _ hx ↦ indicator_of_mem hx f)
    (contMDiffOn_const.congr fun _ hx ↦ indicator_apply_eq_zero.2 fun hxU ↦
      Function.notMem_support.1 fun h ↦ absurd (hfK ⟨hxU, h⟩) hx)
    (eq_univ_of_forall fun _ ↦ or_iff_not_imp_right.2 fun hx ↦ hKU (not_not.1 hx))
    hU hK.isOpen_compl

end Indicator

namespace OpenPartialHomeomorph

section Glue

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : WithTop ℕ∞} {Y : Type*} [TopologicalSpace Y]

/-- On a Hausdorff space, a map that is `C^n` on the source of an open partial homeomorphism `e`
and on the complement of the image under `e.symm` of a compact subset `K` of the target of `e` is
`C^n`. -/
theorem contMDiff_of_contMDiffOn_source_of_contMDiffOn_compl (e : OpenPartialHomeomorph M Y)
    {K : Set Y} (hK : IsCompact K) (hKe : K ⊆ e.target) {f : M → N}
    (hs : ContMDiffOn I I' n f e.source) (hc : ContMDiffOn I I' n f (e.symm '' K)ᶜ) :
    ContMDiff I I' n f :=
  contMDiff_of_contMDiffOn_union_of_isOpen hs hc
    (eq_univ_of_forall fun _ ↦ or_iff_not_imp_left.2 fun hx ⟨_, hy, hyx⟩ ↦
      hx (hyx ▸ e.map_target (hKe hy)))
    e.open_source (e.isClosed_image_symm_of_isCompact hK hKe).isOpen_compl

end Glue

section CutoffInChart

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [T2Space M] {n : WithTop ℕ∞}

/-- **Cutting a function off in a chart.** Let `e` be a chart of the maximal `C^n` atlas, `g` a
function on `M` whose reading `g ∘ e.symm` is `C^n` on an open set `s` of the target, and `β` a
`C^n` function on the model space supported in a compact set `K ⊆ s`. Then there is a `C^n`
function `G` on `M`, supported in `e.symm '' K`, with `G (e.symm z) = β z • g (e.symm z)` on the
target: the product `(β ∘ e) • g`, extended by `0` off the chart. -/
theorem exists_contMDiff_tsupport_subset_apply_symm_eq_smul {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) {s K : Set E} (hs : IsOpen s)
    (hse : s ⊆ e.target) (hK : IsCompact K) (hKs : K ⊆ s) {g : M → F}
    (hg : ContDiffOn 𝕜 n (g ∘ e.symm) s) {β : E → 𝕜} (hβ : ContDiff 𝕜 n β)
    (hβK : tsupport β ⊆ K) :
    ∃ G : M → F, ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, F) n G ∧ tsupport G ⊆ e.symm '' K ∧
      ∀ z ∈ e.target, G (e.symm z) = β z • g (e.symm z) := by
  set w : E → F := fun z ↦ β z • (g ∘ e.symm) z with hw
  have hwK : tsupport w ⊆ K := (tsupport_smul_subset_left _ _).trans hβK
  have hwc : HasCompactSupport w := hK.of_isClosed_subset (isClosed_tsupport w) hwK
  have hwt : tsupport w ⊆ (e.extend 𝓘(𝕜, E)).target := by simpa using hwK.trans (hKs.trans hse)
  refine ⟨e.source.indicator (w ∘ e.extend 𝓘(𝕜, E)), e.contMDiff_indicator_comp_extend he
    (hg.contDiff_smul_of_tsupport_subset hs hβ.contDiffOn (hβK.trans hKs)) hwc hwt,
    fun x hx ↦ image_mono hwK (by simpa using e.tsupport_indicator_comp_extend_subset hwc hwt hx),
    fun z hz ↦ ?_⟩
  simp [hw, indicator_of_mem (e.map_target hz), e.right_inv hz]

end CutoffInChart

end OpenPartialHomeomorph

namespace PartialDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {n : WithTop ℕ∞}
  (ψ : PartialDiffeomorph I I' M N n)

/-- The function `χ ∘ ψ.symm`, extended by `0` off `ψ.target`, vanishes off the image under `ψ`
of the support of `χ`. -/
theorem support_indicator_comp_symm_subset {F : Type*} [Zero F] (χ : M → F) :
    Function.support (ψ.target.indicator fun y ↦ χ (ψ.symm y)) ⊆ ψ '' tsupport χ := fun y hy ↦ by
  by_cases hyt : y ∈ ψ.target
  · refine ⟨ψ.symm y, subset_tsupport _ fun h0 ↦ hy ?_, ψ.right_inv hyt⟩
    exact (indicator_of_mem hyt _).trans h0
  · exact absurd (indicator_of_notMem hyt _) hy

/-- If `β` equals `c` on a neighbourhood of a set `S ⊆ N`, then `β ∘ ψ`, extended by `0` off the
source of `ψ`, equals `c` on a neighbourhood of the set of points of the source that `ψ` sends
into `S`. -/
theorem eventually_indicator_comp_eq {F : Type*} [Zero F] {β : N → F} {S : Set N} {c : F}
    (hβ : ∀ᶠ y in 𝓝ˢ S, β y = c) :
    ∀ᶠ x in 𝓝ˢ (ψ.source ∩ ψ ⁻¹' S), ψ.source.indicator (β ∘ ψ) x = c := by
  rw [eventually_nhdsSet_iff_forall] at hβ ⊢
  rintro x ⟨hxs, hxS⟩
  have hψx : ContinuousAt ψ x :=
    ψ.toOpenPartialHomeomorph.continuousOn.continuousAt (ψ.open_source.mem_nhds hxs)
  filter_upwards [ψ.open_source.mem_nhds hxs, hψx.eventually (hβ _ hxS)] with x' hx' h
  rw [indicator_of_mem hx', Function.comp_apply, h]

variable {ψ}

section Zero

variable [T2Space N] {F : Type*} [Zero F] {χ : M → F}

/-- If the support of `χ` is compact and lies in the source of `ψ`, the function `χ ∘ ψ.symm`,
extended by `0` off `ψ.target`, is supported in the image under `ψ` of the support of `χ`. -/
theorem tsupport_indicator_comp_symm_subset
    (hK : IsCompact (tsupport χ)) (hχ : tsupport χ ⊆ ψ.source) :
    tsupport (ψ.target.indicator fun y ↦ χ (ψ.symm y)) ⊆ ψ '' tsupport χ :=
  SymplecticGeometry.tsupport_indicator_subset_of_eqOn
    (ψ.isCompact_image_of_subset_source hK hχ).isClosed
    fun _ hy ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hy.2 ⟨_, h, ψ.right_inv hy.1⟩

/-- If the support of `χ` is compact and lies in the source of `ψ`, the function `χ ∘ ψ.symm`,
extended by `0` off `ψ.target`, has compact support. -/
theorem hasCompactSupport_indicator_comp_symm
    (hK : IsCompact (tsupport χ)) (hχ : tsupport χ ⊆ ψ.source) :
    HasCompactSupport (ψ.target.indicator fun y ↦ χ (ψ.symm y)) :=
  (ψ.isCompact_image_of_subset_source hK hχ).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_indicator_comp_symm_subset hK hχ)

/-- If `χ` is continuous and its support is compact and lies in the source of `ψ`, the function
`χ ∘ ψ.symm`, extended by `0` off `ψ.target`, is continuous. -/
theorem continuous_indicator_comp_symm [TopologicalSpace F] (hχc : Continuous χ)
    (hK : IsCompact (tsupport χ)) (hχ : tsupport χ ⊆ ψ.source) :
    Continuous (ψ.target.indicator fun y ↦ χ (ψ.symm y)) :=
  ContinuousOn.continuous_of_tsupport_subset
    ((hχc.comp_continuousOn ψ.symm.contMDiffOn.continuousOn).congr
      fun _ hy ↦ indicator_of_mem hy _) ψ.open_target
    ((tsupport_indicator_comp_symm_subset hK hχ).trans (ψ.mapsTo.mono_left hχ).image_subset)

end Zero

/-- Let `W ⊆ ψ.source` be open and `C ⊆ W` a set whose image `ψ '' C` is closed. If `χ` is `C^n`
on `W` and vanishes on `W` outside `C`, the function `χ ∘ ψ.symm` on `ψ '' W`, extended by `0`
off `ψ '' W`, is `C^n`. -/
theorem contMDiff_indicator_image_comp_symm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {χ : M → F} {C W : Set M} (hχ : ContMDiffOn I 𝓘(𝕜, F) n χ W)
    (hC : IsClosed (ψ '' C)) (hW : IsOpen W) (hCW : C ⊆ W) (hWs : W ⊆ ψ.source)
    (hχ0 : W ∩ Function.support χ ⊆ C) :
    ContMDiff I' 𝓘(𝕜, F) n ((ψ '' W).indicator fun y ↦ χ (ψ.symm y)) := by
  have hWo : IsOpen (ψ '' W) := by
    simpa using ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hW (by simpa using hWs)
  refine ContMDiffOn.contMDiff_indicator_of_isClosed ?_ hWo hC (image_mono hCW) ?_
  · refine hχ.comp (ψ.symm.contMDiffOn.mono ?_) ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ψ.map_source (hWs hz)
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_preimage, ← PartialDiffeomorph.coe_toPartialEquiv_symm, ψ.left_inv (hWs hz)]
      exact hz
  · rintro _ ⟨⟨z, hz, rfl⟩, hx⟩
    rw [Function.mem_support, ← PartialDiffeomorph.coe_toPartialEquiv_symm,
      ψ.left_inv (hWs hz)] at hx
    exact mem_image_of_mem _ (hχ0 ⟨hz, hx⟩)

/-- If `χ` is `C^n` and its support is compact and lies in the source of `ψ`, the function
`χ ∘ ψ.symm`, extended by `0` off `ψ.target`, is `C^n`. -/
theorem contMDiff_indicator_comp_symm [T2Space N] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {χ : M → F} (hχc : ContMDiff I 𝓘(𝕜, F) n χ)
    (hK : IsCompact (tsupport χ)) (hχ : tsupport χ ⊆ ψ.source) :
    ContMDiff I' 𝓘(𝕜, F) n (ψ.target.indicator fun y ↦ χ (ψ.symm y)) := by
  have h := contMDiff_indicator_image_comp_symm hχc.contMDiffOn
    (ψ.isCompact_image_of_subset_source hK hχ).isClosed ψ.open_source hχ subset_rfl
    (inter_subset_right.trans (subset_tsupport χ))
  rwa [ψ.toPartialEquiv.image_source_eq_target] at h

/-- If `χ` is `C^n` and its support is compact and lies in the source of a partial
diffeomorphism `ψ` onto an open subset of a normed space, the function `χ ∘ ψ.symm`, extended
by `0` off `ψ.target`, is `C^n`. -/
theorem contDiff_indicator_comp_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {ψ : PartialDiffeomorph I 𝓘(𝕜, E') M E' n} {χ : M → F} (hχc : ContMDiff I 𝓘(𝕜, F) n χ)
    (hK : IsCompact (tsupport χ)) (hχ : tsupport χ ⊆ ψ.source) :
    ContDiff 𝕜 n (ψ.target.indicator fun y ↦ χ (ψ.symm y)) :=
  contMDiff_iff_contDiff.1 (contMDiff_indicator_comp_symm hχc hK hχ)

section Join

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {β : M → 𝕜} {f g : N → F}

/-- On the target of `ψ`, the join `f + 1_{ψ.target} · (β ∘ ψ.symm) • (g - f)` of `f` and `g`
along the cutoff `β` is `f y + β (ψ.symm y) • (g y - f y)`. -/
theorem add_indicator_smul_sub_apply_of_mem {y : N} (hy : y ∈ ψ.target) :
    (f + ψ.target.indicator fun y ↦ β (ψ.symm y) • (g y - f y)) y =
      f y + β (ψ.symm y) • (g y - f y) := by
  rw [Pi.add_apply, indicator_of_mem hy]

/-- Where the cutoff `β` is `1` near a point `p` of the source of `ψ`, the join
`f + 1_{ψ.target} · (β ∘ ψ.symm) • (g - f)` is `g` near `ψ p`. -/
theorem add_indicator_smul_sub_eventuallyEq_of_eventually_eq_one {p : M} (hp : p ∈ ψ.source)
    (hβ : ∀ᶠ q in 𝓝 p, β q = 1) :
    (f + ψ.target.indicator fun y ↦ β (ψ.symm y) • (g y - f y)) =ᶠ[𝓝 (ψ p)] g := by
  filter_upwards [ψ.open_target.mem_nhds (ψ.map_source hp),
    ψ.toOpenPartialHomeomorph.tendsto_symm hp hβ] with y hyt (hy : β (ψ.symm y) = 1)
  rw [add_indicator_smul_sub_apply_of_mem hyt, hy, one_smul, add_sub_cancel]

variable [T2Space N]

/-- If the support of the cutoff `β` is compact and lies in the source of `ψ`, the join
`f + 1_{ψ.target} · (β ∘ ψ.symm) • (g - f)` is `f` near every point off `ψ '' tsupport β`. -/
theorem add_indicator_smul_sub_eventuallyEq_of_notMem (hK : IsCompact (tsupport β))
    (hβs : tsupport β ⊆ ψ.source) {y : N} (hy : y ∉ ψ '' tsupport β) :
    (f + ψ.target.indicator fun y ↦ β (ψ.symm y) • (g y - f y)) =ᶠ[𝓝 y] f := by
  filter_upwards [(ψ.isCompact_image_of_subset_source hK hβs).isClosed.isOpen_compl.mem_nhds hy]
    with z hz
  rw [Pi.add_apply, indicator_smul_apply_left,
    Function.notMem_support.1 (mt (ψ.support_indicator_comp_symm_subset β ·) hz), zero_smul,
    add_zero]

/-- If `β` is `C^n` and its support is compact and lies in the source of `ψ`, and `h` is `C^n`
on the target of `ψ`, then `(β ∘ ψ.symm) • h` on `ψ.target`, extended by `0` off it, is
`C^n`. -/
theorem contMDiff_indicator_smul_comp_symm {h : N → F} (hβ : ContMDiff I 𝓘(𝕜) n β)
    (hK : IsCompact (tsupport β)) (hβs : tsupport β ⊆ ψ.source)
    (hh : ContMDiffOn I' 𝓘(𝕜, F) n h ψ.target) :
    ContMDiff I' 𝓘(𝕜, F) n (ψ.target.indicator fun y ↦ β (ψ.symm y) • h y) := by
  have hχ := contMDiff_indicator_image_comp_symm (χ := fun p ↦ β p • h (ψ p))
    (hβ.contMDiffOn.smul (hh.comp ψ.contMDiffOn ψ.mapsTo))
    (ψ.isCompact_image_of_subset_source hK hβs).isClosed ψ.open_source hβs subset_rfl
    (inter_subset_right.trans ((Function.support_smul_subset_left β _).trans
      (subset_tsupport β)))
  rw [ψ.toPartialEquiv.image_source_eq_target] at hχ
  refine hχ.congr fun y ↦ ?_
  by_cases hy : y ∈ ψ.target
  · simp only [indicator_of_mem hy, ← PartialDiffeomorph.coe_toPartialEquiv_symm, ψ.right_inv hy]
  · simp only [indicator_of_notMem hy]

/-- **Joining two functions along a cutoff in a partial diffeomorphism.** Let `f` be `C^n` on
`N`, `g` be `C^n` on the target of `ψ`, and `β` a `C^n` function on `M` whose support is compact
and lies in the source of `ψ`. Then the join `f + 1_{ψ.target} · (β ∘ ψ.symm) • (g - f)`, which
is `f + (β ∘ ψ.symm) • (g - f)` on `ψ.target` and `f` off it, is `C^n`. -/
theorem contMDiff_add_indicator_smul_sub (hβ : ContMDiff I 𝓘(𝕜) n β)
    (hK : IsCompact (tsupport β)) (hβs : tsupport β ⊆ ψ.source)
    (hf : ContMDiff I' 𝓘(𝕜, F) n f) (hg : ContMDiffOn I' 𝓘(𝕜, F) n g ψ.target) :
    ContMDiff I' 𝓘(𝕜, F) n (f + ψ.target.indicator fun y ↦ β (ψ.symm y) • (g y - f y)) :=
  hf.add (contMDiff_indicator_smul_comp_symm (h := g - f) hβ hK hβs (hg.sub hf.contMDiffOn))

end Join

end PartialDiffeomorph

end
