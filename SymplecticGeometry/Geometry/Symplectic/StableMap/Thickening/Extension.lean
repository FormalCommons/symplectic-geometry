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
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates
import SymplecticGeometry.Geometry.Symplectic.StableMap.NormalizationLift
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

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
* `IsLocalDiffeomorphAt.contDiff_indicator_section_comp_localInverse`: a section `s` along a map
  `u` out of a disjoint union of manifolds, read through the local inverse `h` of a local
  diffeomorphism `f` into a finite-dimensional normed space and through a trivialization of the
  target's tangent bundle, `w ↦ Φ₀ (u (h w)) ∘ s (h w) ∘ dh_w`, extended by zero off the source of
  `h`, is smooth when `s` is smooth and vanishes off a compact subset of the target of `h` that
  `u` sends into the base set of `Φ₀`; it vanishes off the image of that set under `f`
  (`IsLocalDiffeomorphAt.support_indicator_section_comp_localInverse_subset`).
* `CurveChart.pullback_relativeFormOfChart_apply`: the pullback along an isomorphism `φ` of a
  relative form given by a formula `S` in the fibre chart `σ`
  (`NodalCurveFamily.relativeFormOfChart`) is `S`, read through the trivialization of `TM`,
  applied to the differential of the fibre coordinate `z ↦ ζ (φ z)`.

Off the flag points the real differential of `ζ` is injective
(`CurveChart.injective_mfderiv_snd_symm_normalizationLift`). With an unfolding the lift is smooth
(`CurveChart.Unfolding.contMDiffAt_normalizationLift`), and Tau Ceti's inverse function theorem
`TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv` applies. Smoothness of a section read through
the local inverse comes from
`ContMDiffOn.contDiffOn_continuousLinearMapAt_comp_section_comp_mfderiv` on the source of the
inverse, and Tau Ceti's extension by zero `ContDiffOn.contDiff_indicator_of_isClosed` across the
edge of that source. These are the first steps of the extension of forms on the domain of a
stable map to elements of an obstruction space in the proof of Lemma 9.2.9 of Pardon
[Pardon2016].

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma 9.2.9.
-/

public section

open Set Topology TauCeti.NodalGluing
open scoped Manifold ContDiff

namespace SymplecticGeometry

section LocalInverse

open _root_.Bundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] {EC HC : Type*} [NormedAddCommGroup EC] [NormedSpace 𝕜 EC]
  [TopologicalSpace HC] {J : ModelWithCorners 𝕜 EC HC} {κ : Type*} {D : κ → Type*}
  [∀ i, TopologicalSpace (D i)] [∀ i, ChartedSpace HC (D i)]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {m n : WithTop ℕ∞} {f : (Σ i, D i) → E'} {x : Σ i, D i} {u : (Σ i, D i) → M} {K : Set (Σ i, D i)}

/-- Let `h` be the local inverse of a local diffeomorphism `f` from `Σ i, D i` to a normed space
`E'`, and `s` a section along `u : (Σ i, D i) → M` that vanishes off `K`. The map
`w ↦ Φ₀ (u (h w)) ∘ s (h w) ∘ dh_w`, extended by zero off the source of `h`, vanishes off
`f '' K`. -/
theorem _root_.IsLocalDiffeomorphAt.support_indicator_section_comp_localInverse_subset
    (hf : IsLocalDiffeomorphAt J 𝓘(𝕜, E') n f x)
    (s : ∀ z : Σ i, D i, TangentSpace J z →L[𝕜] TangentSpace I (u z))
    (Φ₀ : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas Φ₀]
    (hsK : ∀ z ∉ K, s z = 0) :
    Function.support (hf.localInverse.source.indicator fun w ↦
      (Φ₀.continuousLinearMapAt 𝕜 (u (hf.localInverse w)) ∘L s (hf.localInverse w) ∘L
        mfderiv 𝓘(𝕜, E') J hf.localInverse w : E' →L[𝕜] E)) ⊆ f '' K := by
  intro w hw
  rw [Function.mem_support, indicator_apply_ne_zero] at hw
  obtain ⟨hws, hw⟩ := hw
  refine ⟨hf.localInverse w, by_contra fun hK ↦ hw ?_, hf.localInverse_right_inv hws⟩
  dsimp only
  rw [hsK _ hK]
  -- The composite is typed through `TangentSpace`, which `rw` with `zero_comp` does not see
  -- through, so the two lemmas are applied by `exact`.
  exact (congrArg (_ ∘L ·) (ContinuousLinearMap.zero_comp _)).trans
    (ContinuousLinearMap.comp_zero _)

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E'] [∀ i, IsManifold J 1 (D i)]
  [IsManifold I (m + 1) M]

/-- **A section read through a local inverse, extended by zero, is smooth.** Let `h` be the local
inverse of a `Cⁿ` local diffeomorphism `f` from `Σ i, D i` to a finite-dimensional normed space
`E'`, and `s z : T_z D →L T_{u z} M` a section along `u : (Σ i, D i) → M` whose map of total
spaces on each component is `C^m`, with `m + 1 ≤ n`. Let `Φ₀` be a trivialization in the atlas
of `TM`, and suppose that `s` vanishes off a compact set `K` contained in the target of `h` and
sent by `u` into the base set of `Φ₀`. Then the map `w ↦ Φ₀ (u (h w)) ∘ s (h w) ∘ dh_w`, extended
by zero off the source of `h`, is `C^m` on all of `E'`. It vanishes off `f '' K`
(`IsLocalDiffeomorphAt.support_indicator_section_comp_localInverse_subset`). -/
theorem _root_.IsLocalDiffeomorphAt.contDiff_indicator_section_comp_localInverse
    (hf : IsLocalDiffeomorphAt J 𝓘(𝕜, E') n f x) (hmn : m + 1 ≤ n)
    (s : ∀ z : Σ i, D i, TangentSpace J z →L[𝕜] TangentSpace I (u z))
    (hs : ∀ i, ContMDiff J.tangent I.tangent m fun p : TangentBundle J (D i) ↦
      (⟨u ⟨i, p.proj⟩, s ⟨i, p.proj⟩ p.snd⟩ : TangentBundle I M))
    (Φ₀ : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas Φ₀]
    (hK : IsCompact K) (hKh : K ⊆ hf.localInverse.target) (hKu : K ⊆ u ⁻¹' Φ₀.baseSet)
    (hsK : ∀ z ∉ K, s z = 0) :
    ContDiff 𝕜 m (hf.localInverse.source.indicator fun w ↦
      (Φ₀.continuousLinearMapAt 𝕜 (u (hf.localInverse w)) ∘L s (hf.localInverse w) ∘L
        mfderiv 𝓘(𝕜, E') J hf.localInverse w : E' →L[𝕜] E)) := by
  set h := hf.localInverse
  set F := fun w ↦ (Φ₀.continuousLinearMapAt 𝕜 (u (h w)) ∘L s (h w) ∘L
    mfderiv 𝓘(𝕜, E') J h w : E' →L[𝕜] E)
  -- `u` is continuous: on each component it is the projection of the image of the zero section.
  have hu : Continuous u := continuous_sigma fun i ↦
    (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).comp
      ((hs i).continuous.comp
        (Trivialization.continuous_zeroSection 𝕜 (F := EC) (E := TangentSpace J)))
  set U := h.source ∩ {w | u (h w) ∈ Φ₀.baseSet}
  have hU : IsOpen U :=
    (hu.comp_continuousOn h.contMDiffOn.continuousOn).isOpen_inter_preimage h.open_source
      Φ₀.open_baseSet
  -- `f '' K` is compact, as the image of `K` under the inverse of `h`, which agrees with `f`.
  have hfK : f '' K = h.symm '' K := (hf.eqOn_localInverse_symm.mono hKh).image_eq
  have hC : IsClosed (f '' K) := by
    rw [hfK]
    exact (hK.image_of_continuousOn (h.symm.contMDiffOn.continuousOn.mono hKh)).isClosed
  have hCU : f '' K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    have hzs : f z ∈ h.source := by
      rw [hf.eqOn_localInverse_symm (hKh hz)]
      exact h.map_target (hKh hz)
    refine ⟨hzs, ?_⟩
    rw [mem_ofPred_eq, hf.localInverse_left_inv (hKh hz)]
    exact hKu hz
  have hFU : U ∩ Function.support F ⊆ f '' K := fun w hw ↦
    hf.support_indicator_section_comp_localInverse_subset s Φ₀ hsK
      (by rw [Function.mem_support, indicator_of_mem hw.1.1]; exact hw.2)
  have heq : h.source.indicator F = U.indicator F := by
    funext w
    by_cases hw : w ∈ U
    · rw [indicator_of_mem hw, indicator_of_mem hw.1]
    · rw [indicator_of_notMem hw, indicator_apply_eq_zero]
      intro hws
      have hK' : h w ∉ K := fun hk ↦ hw ⟨hws, hKu hk⟩
      simp only [F]
      rw [hsK _ hK']
      -- As in the support lemma above, `exact` sees through `TangentSpace`.
      exact (congrArg (_ ∘L ·) (ContinuousLinearMap.zero_comp _)).trans
        (ContinuousLinearMap.comp_zero _)
  rw [heq]
  exact (h.contMDiffOn.contDiffOn_continuousLinearMapAt_comp_section_comp_mfderiv hmn
    h.open_source s hs Φ₀).contDiff_indicator_of_isClosed hU hC hCU hFU

end LocalInverse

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

end CurveChart

end SymplecticGeometry

end
