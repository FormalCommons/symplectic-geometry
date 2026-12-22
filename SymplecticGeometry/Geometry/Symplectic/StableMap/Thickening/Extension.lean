/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.DeligneMumford
public import SymplecticGeometry.Geometry.Symplectic.StableMap.FibreChart
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Datum
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import SymplecticGeometry.Geometry.Symplectic.StableMap.NormalizationLift
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.SectionIndicator
import SymplecticGeometry.Geometry.Manifold.Submersion.FiberChart
import SymplecticGeometry.Geometry.Symplectic.StableMap.Transition

/-!
# Extending forms on a fibre of a chart of stable curves

This file is about extending forms on the normalization of a fibre of a chart of stable curves
`c : CurveChart g n r` to forms on the smooth locus of the chart. Such an extension is built
locally in a fibre chart `σ : B × ℂ → Y` of the family (`NodalCurveFamily.exists_fibreChart`),
in which the lift `CurveChart.normalizationLift c b` of the normalization of the curve over `b`
has a fibre coordinate `ζ z = (σ⁻¹ (normalizationLift c b z)).2` in `ℂ`.

## Main results

* `CurveChart.Unfolding.isLocalDiffeomorphAt_snd_symm_normalizationLift`: when the chart has an
  unfolding at `b`, the fibre coordinate `ζ` is a smooth local diffeomorphism off the flag points,
  so it has a smooth local inverse (`IsLocalDiffeomorphAt.localInverse`).
* `CurveChart.Unfolding.isLocalDiffeomorphAt_snd_symm_normalizationLift_comp`: the same holds for
  the fibre coordinate `z ↦ ζ (φ z)` along an isomorphism `φ` of marked curves onto the fibre.
* `CurveChart.pullback_relativeFormOfChart_apply`: the pullback along an isomorphism `φ` of a
  relative form given by a formula `S` in the fibre chart `σ`
  (`NodalCurveFamily.relativeFormOfChart`) is `S`, read through the trivialization of `TM`,
  applied to the differential of the fibre coordinate `z ↦ ζ (φ z)`.
* `CurveChart.eventually_exists_mem_perturbationForms_pullback_eq`: if the chart has unfoldings,
  then near a point `z₀` of the curve that is neither a flag point nor a mark, every smooth form
  supported in a small enough neighbourhood of `z₀` is the pullback along `φ` of a perturbation
  form of the chart.
* `CurveChart.exists_mem_perturbationForms_pullback_eq`: if the chart has unfoldings, then every
  smooth form on the curve that vanishes near the flag points and the marks is the pullback along
  `φ` of a perturbation form. The curve is compact and Hausdorff, as `φ` maps it onto the fibre.

Off the flag points the real differential of `ζ` is injective
(`CurveChart.injective_mfderiv_snd_symm_normalizationLift`). With an unfolding the lift is smooth
(`CurveChart.Unfolding.contMDiffAt_normalizationLift`), and Tau Ceti's inverse function theorem
`TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv` applies.

For the local result, the fibre chart `σ` at the lift of `φ z₀` is taken with its image off the
marks (`NodalCurveFamily.exists_fibreChart_subset`, `CurveChart.isClosed_markSet`); it lies in
the smooth locus, so it misses the nodes. The form `s` is read through the local inverse `h` of
`z ↦ ζ (φ z)` and the trivialization of `TM` at `u z₀`, and extended by zero
(`IsLocalDiffeomorphAt.contDiff_indicator_section_comp_localInverse`). Multiplied by a smooth
bump function `χ` of the base at `b` supported in the base factor of the source of `σ`, and by a
smooth bump function `ψ` of `M` at `u z₀`, this gives a formula `S` in `σ` whose relative form
(`NodalCurveFamily.relativeFormOfChart`) is smooth
(`NodalCurveFamily.relativeFormOfChart_mem_smoothRelativeForms`) and vanishes near the nodes and
the marks (`NodalCurveFamily.relativeFormOfChart_mem_relativeFormsVanishingNear`). Its pullback
along `φ` is `s`, by `CurveChart.pullback_relativeFormOfChart_apply` near `z₀` and by the
injectivity of the fibre coordinate (`CurveChart.injOn_snd_symm_normalizationLift`) elsewhere.

These are the steps of the extension of forms on the domain of a stable map to elements of an
obstruction space in the proof of Lemma 9.2.9 of Pardon [Pardon2016]. The global extension covers
the compact closure of the support of the form by finitely many neighbourhoods of the local
result, splits the form by a smooth partition of unity on each component
(`SmoothPartitionOfUnity.exists_isSubordinate`), whose pieces stay smooth by Tau Ceti's
`ContMDiff.smul_totalSpace`, and adds the local extensions (`CurveChart.pullback_sum`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma 9.2.9.
-/

public section

open Set Topology TauCeti.NodalGluing
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace CurveChart

variable {g n r : ℕ} (c : CurveChart g n r) {b : c.B}
  {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
    (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (c.B × ℂ) c.Y ∞}

namespace Unfolding

variable {c}

/-- **The fibre coordinate of the lift of the normalization is a local diffeomorphism.** If the
chart has an unfolding `w` at `b`, and `σ` is a partial diffeomorphism from `B × ℂ` to the smooth
locus of the chart over the base, such as a fibre chart (`NodalCurveFamily.exists_fibreChart`),
then at a point `z₀` of the normalization of the curve over `b` that is not a flag point, and
whose lift lies in the target of `σ`, the map `z ↦ (σ⁻¹ (normalizationLift c b z)).2` is a
smooth local diffeomorphism. -/
theorem isLocalDiffeomorphAt_snd_symm_normalizationLift (w : c.Unfolding b)
    (hσ : ∀ q ∈ σ.source, c.family.proj (c.family.incl (σ q)) = q.1)
    {z₀ : Σ i, (c.fibre b).X i} (hz₀ : z₀ ∉ flagPointSet (c.fibre b).data)
    (hσz₀ : c.normalizationLift b z₀ ∈ σ.target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun z ↦ (σ.symm (c.normalizationLift b z)).2) z₀ := by
  set L := c.normalizationLift b
  -- The points off the flag points whose lift lies in the target of `σ` form an open set.
  set s := (flagPointSet (c.fibre b).data)ᶜ ∩ L ⁻¹' σ.target
  have hs : IsOpen s := isOpen_iff_mem_nhds.2 fun z hz ↦ Filter.inter_mem
    ((flagPointSet_finite (d := (c.fibre b).data)).isClosed.isOpen_compl.mem_nhds hz.1)
    ((c.normalizationLift_spec b hz.1).2.1.continuousAt.preimage_mem_nhds
      (σ.open_target.mem_nhds hz.2))
  have hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z ↦ (σ.symm (L z)).2) s := fun z hz ↦
    (contMDiffAt_snd.comp z ((σ.symm.contMDiffOn.contMDiffAt (σ.open_target.mem_nhds hz.2)).comp z
      (w.contMDiffAt_normalizationLift hz.1))).contMDiffWithinAt
  exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hf hs ⟨hz₀, hσz₀⟩
    BoundarylessManifold.isInteriorPoint (by simp)
    (injective_mfderiv_snd_symm_normalizationLift hσ hz₀ hσz₀) rfl

end Unfolding

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)]
  {d : FlagPairData ι Flag X}

namespace Unfolding

variable {c}

/-- **The fibre coordinate along an isomorphism is a local diffeomorphism.** If the chart has an
unfolding `w` at `b`, `σ` is a partial diffeomorphism from `B × ℂ` to the smooth locus of the
chart over the base, and `φ` is an isomorphism of marked curves onto the fibre over `b`, then at
a point `z₀` such that `φ z₀` is not a flag point and its lift lies in the target of `σ`, the map
`z ↦ (σ⁻¹ (normalizationLift c b (φ z))).2` is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorphAt_snd_symm_normalizationLift_comp (w : c.Unfolding b)
    (hσ : ∀ q ∈ σ.source, c.family.proj (c.family.incl (σ q)) = q.1)
    {m : Marking d (Fin n ⊕ Fin r)} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking)
    {z₀ : Σ i, X i} (hz₀ : φ z₀ ∉ flagPointSet (c.fibre b).data)
    (hσz₀ : c.normalizationLift b (φ z₀) ∈ σ.target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun z ↦ (σ.symm (c.normalizationLift b (φ z))).2) z₀ := by
  have hg := w.isLocalDiffeomorphAt_snd_symm_normalizationLift hσ hz₀ hσz₀
  rw [← AuxiliaryIso.coe_toIso] at hg ⊢
  exact (φ.toIso.isLocalDiffeomorph_real z₀).comp (hg := hg)

end Unfolding

/-- **The pullback of a relative form given in a fibre chart.** Let `S` be a formula in the
partial diffeomorphism `σ` from `B × ℂ` to the smooth locus, and `m₀` a point of `M`. At a point
`z` such that `φ z` is not a flag point, the lift of `φ z` lies in the target of `σ` and `u z`
lies in the base set of the trivialization of `TM` at `m₀`, the pullback along `φ` of the
relative form given by `S` (`NodalCurveFamily.relativeFormOfChart`) sends `v` to the inverse of
that trivialization at `u z` applied to `S (σ⁻¹ y) (u z)`, `y` the lift of `φ z`, of the
differential at `z` of the fibre coordinate `z ↦ (σ⁻¹ (normalizationLift c b (φ z))).2`
applied to `v`. -/
theorem pullback_relativeFormOfChart_apply {m₀ : M}
    {S : c.B × ℂ → M → ℂ →L[ℝ] F} {m : Marking d (Fin n ⊕ Fin r)}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (u : (Σ i, X i) → M) {z : Σ i, X i}
    (hz : φ z ∉ flagPointSet (c.fibre b).data)
    (hzσ : c.normalizationLift b (φ z) ∈ σ.target)
    (hu : u z ∈ (trivializationAt F (TangentSpace I) m₀).baseSet)
    (v : TangentSpace 𝓘(ℝ, ℂ) z.2) :
    c.pullback (c.family.relativeFormOfChart I M σ m₀ S) φ u z v =
      (trivializationAt F (TangentSpace I) m₀).symmL ℝ (u z)
        (S (σ.symm (c.normalizationLift b (φ z))) (u z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z ↦ (σ.symm (c.normalizationLift b (φ z))).2) z v)) := by
  -- By the chain rule, the differential of the fibre coordinate of `φ` is that of
  -- `Prod.snd ∘ σ⁻¹` on the vertical differential of the lift.
  have key : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z ↦ (σ.symm (c.normalizationLift b (φ z))).2) z v =
      (mfderiv (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
        (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) σ.symm (c.normalizationLift b (φ z))
          (c.verticalDeriv b (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z v))).2 :=
    (DFunLike.congr_fun (mfderiv_snd_symm_normalizationLift_comp hz hzσ) v).trans
      (LinearMap.congr_fun (mfderiv_snd_symm_normalizationLift hz hzσ) _)
  rw [pullback_apply, NodalCurveFamily.relativeFormOfChart_apply ⟨hzσ, hu⟩, key]

/-- **Forms near a point extend to perturbation forms of the chart.** Let the chart have
unfoldings, `φ` be an isomorphism of marked curves onto the fibre over `b`, and `u` a smooth map
from the curve to `M`. For a point `z₀` that is neither a flag point nor a mark, there is a
neighbourhood of `z₀` such that for every set `W` inside it, every smooth section `s` along `u`
of real linear maps from the tangent spaces of the curve to `TM` that vanishes off `W` is the
pullback along `φ` of some perturbation form `η` of the chart. -/
theorem eventually_exists_mem_perturbationForms_pullback_eq [FiniteDimensional ℝ F] [T2Space M]
    [∀ i, IsManifold 𝓘(ℝ, ℂ) 1 (X i)]
    (hc : c.HasUnfoldings) {m : Marking d (Fin n ⊕ Fin r)}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) {u : (Σ i, X i) → M}
    (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : X i ↦ u ⟨i, y⟩) {z₀ : Σ i, X i}
    (hz₀ : z₀ ∉ flagPointSet d ∪ range m.point) :
    ∀ᶠ W in (𝓝 z₀).smallSets,
      ∀ s : ∀ z : Σ i, X i, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u z),
      (∀ i, ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞ fun v : TangentBundle 𝓘(ℝ, ℂ) (X i) ↦
        (⟨u ⟨i, v.proj⟩, s ⟨i, v.proj⟩ v.snd⟩ : TangentBundle I M)) →
      (∀ z ∉ W, s z = 0) →
      ∃ η ∈ c.perturbationForms I M, ∀ z, c.pullback η φ u z = (s z : _ →ₗ[ℝ] _) := by
  classical
  rw [mem_union, not_or] at hz₀
  obtain ⟨hz₀d, hz₀m⟩ := hz₀
  have hz₀' : φ z₀ ∉ flagPointSet (c.fibre b).data := by
    rwa [AuxiliaryIso.apply_mem_flagPointSet_iff]
  set L : (Σ i, X i) → c.Y := fun z ↦ c.normalizationLift b (φ z)
  -- A fibre chart at the lift of `φ z₀` whose image misses the marks; it misses the nodes too,
  -- since it lies in the smooth locus.
  have hO : (c.family.incl ⁻¹' c.markSet)ᶜ ∈ 𝓝 (L z₀) := by
    refine (c.isClosed_markSet.preimage c.family.isOpenEmbedding_incl.continuous).isOpen_compl
      |>.mem_nhds ?_
    rw [mem_compl_iff, mem_preimage, c.incl_normalizationLift_mem_markSet_iff b hz₀']
    rintro ⟨k, hk⟩
    exact hz₀m ((φ.apply_mem_range_point_iff z₀).1 ⟨k, hk⟩)
  obtain ⟨V, D, σ, hV, hbV, -, hσs, hy₀, hσO, hσ⟩ := c.family.exists_fibreChart_subset (L z₀) hO
  rw [c.proj_incl_normalizationLift b hz₀'] at hbV
  have hf := (hc.unfolding b).isLocalDiffeomorphAt_snd_symm_normalizationLift_comp hσ φ hz₀' hy₀
  set ζ : (Σ i, X i) → ℂ := fun z ↦ (σ.symm (L z)).2
  set h := hf.localInverse
  set Φ₀ := trivializationAt F (TangentSpace I) (u z₀)
  -- A cutoff `χ` on the base supported in `V`, and a bump function `ψ` at `u z₀`.
  obtain ⟨χ, -, hχV⟩ := (SmoothBumpFunction.nhds_basis_tsupport
    (I := 𝓘(ℝ, CurveChartModel g n r)) b).mem_iff.1 (hV.mem_nhds hbV)
  have hχb : χ b = 1 := χ.eventuallyEq_one.eq_of_nhds
  obtain ψ : SmoothBumpFunction I (u z₀) := Classical.arbitrary _
  have huc : Continuous u := continuous_sigma fun i ↦ (hu i).continuous
  have hφc : Continuous φ := by
    rw [← AuxiliaryIso.coe_toIso]
    exact φ.toIso.continuous
  -- A compact neighbourhood `K₀` of `z₀` on which everything is defined.
  set U : Set (Σ i, X i) := {z | z ∈ h.target ∧ φ z ∉ flagPointSet (c.fibre b).data ∧
    L z ∈ σ.target ∧ u z ∈ Φ₀.baseSet ∧ ψ (u z) = 1}
  have hU : U ∈ 𝓝 z₀ :=
    (h.open_target.eventually_mem hf.localInverse_mem_target).and <|
      ((flagPointSet_finite (d := (c.fibre b).data)).isClosed.isOpen_compl.preimage hφc
        |>.eventually_mem hz₀').and <|
      (((c.normalizationLift_spec b hz₀').2.1.continuousAt.comp hφc.continuousAt)
        |>.eventually_mem (σ.open_target.mem_nhds hy₀)).and <|
      (huc.continuousAt.eventually_mem
        (Φ₀.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (u z₀)))).and <|
      huc.continuousAt.eventually ψ.eventuallyEq_one
  -- The normalization is charted over `ℂ`, hence locally compact.
  have := ChartedSpace.locallyCompactSpace ℂ (Σ i, X i)
  obtain ⟨K₀, hK₀, hK₀U, hK₀c⟩ := local_compact_nhds hU
  refine Filter.eventually_smallSets.2 ⟨K₀, hK₀, fun W hW s hs hsW ↦ ?_⟩
  have hsK : ∀ z ∉ K₀, s z = 0 := fun z hz ↦ hsW z fun hzW ↦ hz (hW hzW)
  -- The first coordinate of `σ⁻¹ (L z)` is `b`.
  have hfst : ∀ z, φ z ∉ flagPointSet (c.fibre b).data → L z ∈ σ.target →
      (σ.symm (L z)).1 = b := fun z hz hzσ ↦
    (σ.fst_symm_apply (f := c.family.proj ∘ c.family.incl) hσ hzσ).trans
      (c.proj_incl_normalizationLift b hz)
  -- The section read through `h` and `Φ₀`, extended by zero.
  set G : ℂ → ℂ →L[ℝ] F := h.source.indicator fun w ↦
    (Φ₀.continuousLinearMapAt ℝ (u (h w)) ∘L s (h w) ∘L
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h w : ℂ →L[ℝ] F) with hGdef
  have hG : ContDiff ℝ ∞ G := hf.contDiff_indicator_section_comp_localInverse (by simp) s hs Φ₀
    hK₀c (fun z hz ↦ (hK₀U hz).1) (fun z hz ↦ (hK₀U hz).2.2.2.1) hsK
  have hGK₀ : ∀ w, G w ≠ 0 → w ∈ ζ '' K₀ := fun w hw ↦
    hf.support_indicator_section_comp_localInverse_subset s Φ₀ hsK hw
  have hGW : ∀ w, G w ≠ 0 → w ∈ ζ '' W := fun w hw ↦
    hf.support_indicator_section_comp_localInverse_subset s Φ₀ hsW hw
  -- The formula in the chart and the closed set off which it vanishes.
  set S : c.B × ℂ → M → ℂ →L[ℝ] F := fun q x ↦ χ q.1 • ψ x • G q.2 with hSdef
  set C : Set (c.B × ℂ) := tsupport χ ×ˢ (ζ '' K₀)
  have hCs : C ⊆ σ.source := by
    rw [hσs]
    refine prod_mono hχV ?_
    rintro _ ⟨z, hz, rfl⟩
    have h1 := σ.map_target (hK₀U hz).2.2.1
    rw [hσs] at h1
    exact h1.2
  have hCc : IsCompact C := by
    refine χ.hasCompactSupport.isCompact.prod ?_
    rw [((hf.eqOn_localInverse_symm.mono fun z hz ↦ (hK₀U hz).1)).image_eq]
    exact hK₀c.image_of_continuousOn (h.symm.contMDiffOn.continuousOn.mono fun z hz ↦
      (hK₀U hz).1)
  have hK₁ : IsCompact (σ '' C) := hCc.image_of_continuousOn (σ.contMDiffOn.continuousOn.mono hCs)
  have : T2Space c.Y := c.family.isOpenEmbedding_incl.isEmbedding.t2Space
  have hS0 : ∀ y ∈ σ.target, ∀ x, (y, x) ∉ (σ '' C) ×ˢ tsupport ψ → S (σ.symm y) x = 0 := by
    intro y hy x hyx
    by_contra hne
    rw [hSdef] at hne
    dsimp only at hne
    have h1 : χ (σ.symm y).1 ≠ 0 := fun h0 ↦ hne (by rw [h0, zero_smul])
    have h2 : ψ x ≠ 0 := fun h0 ↦ hne (by rw [h0, zero_smul, smul_zero])
    have h3 : G (σ.symm y).2 ≠ 0 := fun h0 ↦ hne (by rw [h0, smul_zero, smul_zero])
    exact hyx ⟨⟨σ.symm y, ⟨subset_tsupport _ h1, hGK₀ _ h3⟩, σ.right_inv hy⟩,
      subset_tsupport _ h2⟩
  set η := c.family.relativeFormOfChart I M σ (u z₀) S
  have hηs : η ∈ c.family.smoothRelativeForms I M := by
    refine NodalCurveFamily.relativeFormOfChart_mem_smoothRelativeForms ?_
      (hK₁.isClosed.prod (isClosed_tsupport _))
      (prod_mono (image_subset_iff.2 fun q hq ↦ σ.map_source (hCs hq))
        ψ.tsupport_subset_chartAt_source) fun y hy x _ ↦ hS0 y hy x
    exact ((χ.contMDiff.comp (contMDiff_fst.comp contMDiff_fst)).smul
      ((ψ.contMDiff.comp contMDiff_snd).smul
        (hG.contMDiff.comp (contMDiff_snd.comp contMDiff_fst)))).contMDiffOn
  -- The image of `σ '' C` in the total space misses the nodes, since it lies in the smooth
  -- locus, and the marks, since `σ.target` does.
  have hηv : η ∈ c.family.relativeFormsVanishingNear I M (c.family.nodes ∪ c.markSet) := by
    refine NodalCurveFamily.relativeFormOfChart_mem_relativeFormsVanishingNear hK₁
      (fun y hy x _ hyK ↦ hS0 y hy x fun hyx ↦ hyK hyx.1) (disjoint_left.2 ?_)
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ (hx | hx)
    · exact c.family.mem_nodes_iff.1 hx _ rfl
    · exact hσO (σ.map_source (hCs hq)) hx
  refine ⟨η, mem_perturbationForms_iff.2 ⟨hηs, hηv⟩, fun z ↦ LinearMap.ext fun v ↦ ?_⟩
  by_cases hzW : z ∈ W
  · obtain ⟨hzh, hzd, hzσ, hzu, hψz⟩ := hK₀U (hW hzW)
    rw [c.pullback_relativeFormOfChart_apply φ u hzd hzσ hzu, hSdef]
    dsimp only
    rw [hfst z hzd hzσ, hχb, hψz, one_smul, one_smul]
    have hζz : ζ z ∈ h.source := by
      rw [hf.eqOn_localInverse_symm hzh]
      exact h.map_target hzh
    -- At `ζ z`, `G` undoes `dζ`, since `h (ζ z) = z`. The tangent spaces of the curve depend on
    -- the point, so the identities are substituted into a statement about free variables.
    have hG : ∀ (w : ℂ) (z' : Σ i, X i) (v' : ℂ) (v'' : TangentSpace 𝓘(ℝ, ℂ) z'.2),
        w ∈ h.source → h w = z' → mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h w v' = v'' →
        G w v' = Φ₀.continuousLinearMapAt ℝ (u z') (s z' v'') := by
      rintro w _ v' _ hw rfl rfl
      rw [hGdef, indicator_of_mem hw]
      rfl
    exact (congrArg _ (hG _ z _ v hζz (hf.localInverse_left_inv hzh)
      (hf.mfderiv_localInverse_apply_mfderiv_apply (by simp) hzh v))).trans
      (Φ₀.symmL_continuousLinearMapAt hzu _)
  rw [hsW z hzW]
  by_cases hzd : φ z ∈ flagPointSet (c.fibre b).data
  · rw [pullback_apply, c.verticalDeriv_of_mem b hzd]
    simp
  by_cases hzσ : L z ∈ σ.target ∧ u z ∈ Φ₀.baseSet
  swap
  · have h0 : η (L z, u z) = 0 := NodalCurveFamily.relativeFormOfChart_of_notMem hzσ
    rw [pullback_apply, h0]
    simp
  rw [c.pullback_relativeFormOfChart_apply φ u hzd hzσ.1 hzσ.2]
  -- `G` vanishes at `ζ z`: otherwise `ζ z = ζ z'` for some `z' ∈ W`, and `z = z'`.
  have hG0 : G (ζ z) = 0 := by
    by_contra hne
    obtain ⟨z', hz'W, hz'⟩ := hGW _ hne
    obtain ⟨-, hz'd, hz'σ, -⟩ := hK₀U (hW hz'W)
    have hzz : z' = z := EquivLike.injective φ.toIso <| by
      simpa using injOn_snd_symm_normalizationLift hσ ⟨hz'd, hz'σ⟩ ⟨hzd, hzσ.1⟩ hz'
    exact hzW (hzz ▸ hz'W)
  rw [hSdef]
  dsimp only
  rw [hG0, smul_zero, smul_zero]
  exact map_zero _

/-- **Forms on the curve extend to perturbation forms of the chart.** Let the chart have
unfoldings, `φ` be an isomorphism onto the fibre over `b` from a nodal curve, and `u` a smooth
map from the curve to `M`. Every smooth section `s` along `u` of real linear maps from the
tangent spaces of the curve to `TM` that vanishes near the flag points and the marks is the
pullback along `φ` of some perturbation form `η` of the chart. -/
theorem exists_mem_perturbationForms_pullback_eq [FiniteDimensional ℝ F] [T2Space M]
    [∀ i, IsManifold 𝓘(ℝ, ℂ) ∞ (X i)] (hc : c.HasUnfoldings) {m : Marking d (Fin n ⊕ Fin r)}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) {u : (Σ i, X i) → M}
    (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : X i ↦ u ⟨i, y⟩)
    (s : ∀ z : Σ i, X i, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u z))
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞ fun v : TangentBundle 𝓘(ℝ, ℂ) (X i) ↦
      (⟨u ⟨i, v.proj⟩, s ⟨i, v.proj⟩ v.snd⟩ : TangentBundle I M))
    (hZ : ∀ᶠ z in 𝓝ˢ (flagPointSet d ∪ range m.point), s z = 0) :
    ∃ η ∈ c.perturbationForms I M, ∀ z, c.pullback η φ u z = (s z : _ →ₗ[ℝ] _) := by
  classical
  -- The curve is compact and Hausdorff, since `φ` maps it onto the fibre, which is.
  let e : (Σ i, X i) ≃ₜ (Σ i, (c.fibre b).X i) := φ.toIso.toDiffeomorph.toHomeomorph
  have : CompactSpace (Σ i, X i) := e.symm.compactSpace
  have : T2Space (Σ i, X i) := e.symm.t2Space
  have : ∀ i, T2Space (X i) := fun i ↦ (Topology.IsEmbedding.sigmaMk (σ := X) (i := i)).t2Space
  have : ∀ i, CompactSpace (X i) := fun i ↦
    (Topology.IsClosedEmbedding.sigmaMk (σ := X) (i := i)).compactSpace
  -- The closure `K` of the support of `s` is compact and misses the flag points and the marks.
  set K : Set (Σ i, X i) := closure {z | s z ≠ 0}
  have hKc : IsCompact K := isClosed_closure.isCompact
  obtain ⟨O, hO, hZO, hsO⟩ := eventually_nhdsSet_iff_exists.1 hZ
  have hKO : K ⊆ Oᶜ := closure_minimal (fun z hz hzO ↦ hz (hsO z hzO)) hO.isClosed_compl
  -- Each point of `K` has a neighbourhood `N z` of the local step.
  have hloc : ∀ z ∈ K, ∃ N ∈ 𝓝 z, ∀ s' : ∀ z : Σ i, X i,
      TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u z),
      (∀ i, ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞ fun v : TangentBundle 𝓘(ℝ, ℂ) (X i) ↦
        (⟨u ⟨i, v.proj⟩, s' ⟨i, v.proj⟩ v.snd⟩ : TangentBundle I M)) →
      (∀ z ∉ N, s' z = 0) →
      ∃ η ∈ c.perturbationForms I M, ∀ z, c.pullback η φ u z = (s' z : _ →ₗ[ℝ] _) := by
    intro z hz
    obtain ⟨N, hN, hNW⟩ := Filter.eventually_smallSets.1
      (c.eventually_exists_mem_perturbationForms_pullback_eq hc φ hu fun hzZ ↦ hKO hz (hZO hzZ))
    exact ⟨N, hN, hNW N subset_rfl⟩
  choose N hN hNext using hloc
  obtain ⟨t, htK⟩ := hKc.elim_nhds_subcover' (fun z hz ↦ interior (N z hz))
    fun z hz ↦ interior_mem_nhds.2 (hN z hz)
  -- On each component, a smooth partition of unity on `K` subordinate to these neighbourhoods.
  have hρ : ∀ i, ∃ ρ : SmoothPartitionOfUnity t 𝓘(ℝ, ℂ) (X i) (Sigma.mk i ⁻¹' K),
      ρ.IsSubordinate fun j ↦ Sigma.mk i ⁻¹' interior (N j.val.val j.val.property) := fun i ↦
    SmoothPartitionOfUnity.exists_isSubordinate _ (isClosed_closure.preimage continuous_sigmaMk)
      _ (fun _ ↦ isOpen_interior.preimage continuous_sigmaMk) fun y hy ↦ by
        obtain ⟨_, ⟨j, rfl⟩, hj⟩ := htK hy
        obtain ⟨_, ⟨hjt, rfl⟩, hyj⟩ := hj
        exact mem_iUnion.2 ⟨⟨j, hjt⟩, hyj⟩
  choose ρ hρN using hρ
  -- The pieces `ρ j • s` of `s` and their local extensions.
  have hpiece : ∀ j : t, ∃ η ∈ c.perturbationForms I M,
      ∀ z, c.pullback η φ u z = ((ρ z.1 j z.2 • s z : _ →L[ℝ] _) : _ →ₗ[ℝ] _) := fun j ↦
    hNext j.val.val j.val.property (fun z ↦ ρ z.1 j z.2 • s z)
      (fun i ↦ ((ρ i j).contMDiff.comp (Bundle.contMDiff_proj _)).smul_totalSpace (hs i))
      fun z hz ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz
          (interior_subset (hρN z.1 j h)), zero_smul]
  choose η hη hηs using hpiece
  refine ⟨∑ j, η j, Submodule.sum_mem _ fun j _ ↦ hη j, fun z ↦ ?_⟩
  simp_rw [pullback_sum, hηs, ContinuousLinearMap.toLinearMap_smul, ← Finset.sum_smul]
  by_cases hz : z ∈ K
  · rw [← finsum_eq_sum_of_fintype, (ρ z.1).sum_eq_one hz, one_smul]
  · have hs0 : s z = 0 := not_not.1 fun h ↦ hz (subset_closure h)
    rw [hs0, ContinuousLinearMap.toLinearMap_zero, smul_zero]

end CurveChart

end SymplecticGeometry

end
