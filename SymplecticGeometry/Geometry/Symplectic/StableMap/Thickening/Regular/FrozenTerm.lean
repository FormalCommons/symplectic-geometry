/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff

/-!
# Smoothness of the pullback of a datum in the point of the curve

For a thickening datum `α` and a fixed isomorphism `φ` from a marked curve to the fibre of its
chart over `b`, the pullback of the perturbation of `e` along `φ` (`Datum.pullback`) is, at a
point `z` of the curve and for the constant map with value `q`, a real linear map from `T_z C` to
`T_q M`. The library knows it to be smooth in `q` at a fixed `z`
(`SymplecticGeometry.StableMap.Datum.contMDiffOn_continuousLinearMapAt_comp_pullback`). This file
shows that it is smooth jointly in the point of each component of the curve and in `q`, when the
chart has an unfolding at `b`:

* `SymplecticGeometry.CurveChart.Unfolding.normalizationLift_iso_center`: at the present position
  of the auxiliary marks, the lift along an unfolding is the lift of the curve over `b`.
* `SymplecticGeometry.CurveChart.Unfolding.contMDiffAt_normalizationLift`: if the chart has an
  unfolding at `b`, the lift `CurveChart.normalizationLift b` of the normalization of the curve
  over `b` to the smooth locus is smooth at every point off the flag points. The chart alone only
  makes it differentiable there (`CurveChart.normalizationLift_spec`).
* `SymplecticGeometry.StableMap.Datum.eventually_pullback_eq_zero`: where the perturbation
  vanishes near the image of `φ z₀`, the pullback vanishes near `z₀`, for every map.
* `SymplecticGeometry.StableMap.Datum.contMDiff_pullback_tangentBundle`: if the chart has an
  unfolding at `b`, then on each component `X i` the map `(v, q) ↦ (q, α.pullback e φ q z v)`
  from `TX_i × M` to `TM` (with `z` the base point of `v`) is smooth.

Near a point off the flag points the perturbation is the restriction of a smooth section `A` of
`Hom(TY, TM)` over `Y × M`, and the pullback is `A` at `(L z, q)` composed with the differential
of the lift `L` of the normalization after `φ`, which is smooth in tangent coordinates by
`ContMDiffAt.mfderiv`; the composite is smooth by
`TauCeti.DomainDependentHomSection.contMDiffAt_continuousLinearMapAt_comp_tangentHom_comp`. The
proof follows the one in the target point and the marks,
`SymplecticGeometry.StableMap.Datum.contMDiffOn_continuousLinearMapAt_comp_pullback_iso`. Near a
flag point the perturbation vanishes, since it vanishes near the nodes, and so does the pullback.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.1 and 9.2.3.
-/

public noncomputable section

open scoped Manifold ContDiff Topology TauCeti.ComplexManifold
open Bundle

namespace SymplecticGeometry

open CategoryTheory TauCeti TauCeti.NodalGluing

namespace CurveChart

namespace Unfolding

variable {g n r : ℕ} {c : CurveChart g n r} {b : c.B} (w : c.Unfolding b)

/-- **The lift along an unfolding at the present position of the marks.** Off the flag points,
the lift to the smooth locus of the image of `z` under the arrow of `w` at the present position
of the auxiliary marks is the lift of `z` itself: both lie over the same point of the total
space (`Unfolding.fibreHomeomorph_iso_center`), and the inclusion of the smooth locus is
injective. -/
theorem normalizationLift_iso_center {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) :
    c.normalizationLift (w.base ⟨_, w.center_mem⟩) ((w.iso ⟨_, w.center_mem⟩).toIso z) =
      c.normalizationLift b z :=
  c.family.isOpenEmbedding_incl.injective <|
    (c.normalizationLift_spec _ ((Iso.apply_mem_flagPointSet_iff _ z).not.mpr hz)).1.trans
      ((w.fibreHomeomorph_iso_center z).trans (c.normalizationLift_spec b hz).1.symm)

include w in
/-- **The lift of the normalization is smooth off the flag points when the chart has an
unfolding.** If `w` is an unfolding of the chart at `b`, the lift `c.normalizationLift b` of the
normalization of the curve over `b` to the smooth locus is smooth at every point `z` that is not
a flag point: near `z` it is the lift along `w` at the present position of the marks
(`Unfolding.normalizationLift_iso_center`), which is smooth
(`Unfolding.contMDiffAt_normalizationLift_iso`). -/
theorem contMDiffAt_normalizationLift {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞
      (c.normalizationLift b) z := by
  refine ((w.contMDiffAt_normalizationLift_iso hz ⟨_, w.center_mem⟩).comp z
    (contMDiffAt_const.prodMk contMDiffAt_id)).congr_of_eventuallyEq ?_
  filter_upwards [(flagPointSet_finite (d := (c.fibre b).data)).isClosed.isOpen_compl.mem_nhds hz]
    with z' hz'
  exact (w.normalizationLift_iso_center hz').symm

end Unfolding

end CurveChart

section SectionAlong

variable {𝕜 B N F EB HB EN HN : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup EN] [NormedSpace 𝕜 EN] [TopologicalSpace HN] {IN : ModelWithCorners 𝕜 EN HN}
  [TopologicalSpace N] [ChartedSpace HN N]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  {n : WithTop ℕ∞} {b : N → B} {s : ∀ x, V (b x)}

/-- A constant multiple of a `C^n` section along a map is `C^n` at a point. -/
theorem ContMDiffAt.const_smul_sectionAlong {x₀ : N}
    (hs : ContMDiffAt IN (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F (b x) (s x)) x₀) (c : 𝕜) :
    ContMDiffAt IN (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F (b x) (c • s x)) x₀ := by
  rw [contMDiffAt_totalSpace_iff] at hs ⊢
  refine ⟨hs.1, ((contMDiffAt_const (I' := 𝓘(𝕜)) (c := c)).smul hs.2).congr_of_eventuallyEq ?_⟩
  filter_upwards [hs.1.continuousAt.preimage_mem_nhds
    ((trivializationAt F V (b x₀)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' (b x₀)))] with x hx
  exact ((trivializationAt F V (b x₀)).linear 𝕜 hx).map_smul c (s x)

/-- A constant multiple of a `C^n` section along a map is `C^n`. -/
theorem ContMDiff.const_smul_sectionAlong
    (hs : ContMDiff IN (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F (b x) (s x))) (c : 𝕜) :
    ContMDiff IN (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F (b x) (c • s x)) :=
  fun x ↦ ContMDiffAt.const_smul_sectionAlong (hs x) c

end SectionAlong

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ}

namespace Datum

variable {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, ChartedSpace ℂ (X i)] {d : FlagPairData ι Flag X}
  (α : Datum I M g n) (e : α.E) {m : Marking d (Fin n ⊕ Fin α.r)}
  {b : α.chart.B} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking)

variable {α e φ} in
/-- **The pullback vanishes where the perturbation does.** If the perturbation of `e` vanishes at
every point of the smooth locus whose image in the total space is near the image of `φ z₀`, then
the pullback along `φ` vanishes at every point near `z₀`, for every map `u`. -/
theorem eventually_pullback_eq_zero {z₀ : Σ i, X i}
    (h : ∀ᶠ x in 𝓝 (α.chart.fibreHomeomorph b (Quotient.mk _ (φ z₀)) : α.chart.X),
      ∀ p : α.chart.Y × M, α.chart.family.incl p.1 = x →
        (α.perturbation e : α.chart.family.RelativeForms I M) p = 0) :
    ∀ᶠ z in 𝓝 z₀, ∀ u : (Σ i, X i) → M, α.pullback e φ u z = 0 := by
  have hc : Continuous fun z : Σ i, X i ↦
      (α.chart.fibreHomeomorph b (Quotient.mk _ (φ z)) : α.chart.X) :=
    continuous_subtypeVal.comp ((α.chart.fibreHomeomorph b).continuous.comp
      (continuous_quotient_mk'.comp φ.contMDiff_real.continuous))
  filter_upwards [hc.continuousAt.preimage_mem_nhds h] with z hz u
  by_cases hφz : φ z ∈ flagPointSet (α.chart.fibre b).data
  · exact α.pullback_eq_zero_of_mem e φ u hφz
  ext v
  exact (pullback_apply ..).trans (LinearMap.congr_fun
    (hz (α.chart.normalizationLift b (φ z), u z) (α.chart.normalizationLift_spec b hφz).1) _)

variable [∀ i, IsManifold 𝓘(ℂ) ∞ (X i)]

/-- **The pullback is smooth jointly in the point of the curve and the target point.** If the
chart of `α` has an unfolding `w` at `b`, then on each component `X i` of the curve the map that
sends a tangent vector `v` at `z` and a point `q` of `M` to the value on `v` of the pullback of
the perturbation of `e` along `φ` at `⟨i, z⟩`, for the constant map with value `q`, as a tangent
vector at `q`, is smooth from `TX_i × M` to `TM`. -/
theorem contMDiff_pullback_tangentBundle (w : α.chart.Unfolding b) (i : ι) :
    ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent ∞
      fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦
        (⟨p.2, α.pullback e φ (fun _ ↦ p.2) ⟨i, p.1.proj⟩ p.1.snd⟩ : TangentBundle I M) := by
  rintro ⟨v₀, q₀⟩
  have hproj : Continuous fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ p.1.proj :=
    (FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℝ, ℂ))).comp continuous_fst
  by_cases hz : φ ⟨i, v₀.proj⟩ ∈ flagPointSet (α.chart.fibre b).data
  · -- Near a flag point the pullback vanishes, since the perturbation vanishes near the nodes.
    have hN : (α.chart.fibreHomeomorph b (Quotient.mk _ (φ ⟨i, v₀.proj⟩)) : α.chart.X) ∈
        α.chart.family.nodes ∪ α.chart.markSet :=
      Or.inl ((α.chart.fibreHomeomorph_mem_nodes_iff b _).2 (by
        rwa [← preimage_nodeSet] at hz))
    have h0 := eventually_pullback_eq_zero (α := α) (e := e) (φ := φ)
      ((NodalCurveFamily.mem_relativeFormsVanishingNear_iff.mp
        (α.perturbation_mem_relativeFormsVanishingNear e)).filter_mono (nhds_le_nhdsSet hN))
    have hc : Continuous fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ (⟨i, p.1.proj⟩ : Σ i, X i) :=
      continuous_sigmaMk.comp hproj
    refine ((contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_snd).contMDiffAt
      |>.congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.preimage_mem_nhds h0] with p hp
    simp only [Function.comp_apply, zeroSection]
    rw [hp]
    rfl
  -- Off the flag points, the lift `L` of the normalization after `φ` is smooth, and so is its
  -- differential in tangent coordinates.
  set z₀ := v₀.proj
  set L : X i → α.chart.Y := fun z ↦ α.chart.normalizationLift b (φ ⟨i, z⟩) with hL_def
  have hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : X i ↦ φ ⟨i, z⟩ :=
    φ.contMDiff_real.comp (contMDiff_sigmaMk i)
  have hL : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ)) ∞ L z₀ :=
    (w.contMDiffAt_normalizationLift hz).comp z₀ (hφ z₀)
  have hDL := ContMDiffAt.mfderiv (m := ∞) (n := ∞) (fun _ : X i ↦ L) id
    (hL.comp (z₀, z₀) contMDiffAt_snd) contMDiffAt_id (by simp)
  set T := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z₀
  -- The differential of `L` at `z`, after the inverse of the trivialization at `z₀`.
  set D : ∀ z : X i, ℂ →L[ℝ] TangentSpace (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ)) (L z) :=
    fun z ↦ mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ)) L z ∘L T.symmL ℝ z
  have hD : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] CurveChartModel g n α.r × ℂ) ∞
      (inTangentCoordinates 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ))
        (fun _ ↦ z₀) L D z₀) z₀ :=
    hDL.clm_comp (contMDiffAt_const (M' := ℂ →L[ℝ] ℂ) (c := T.symmL ℝ z₀))
  -- Near `(L z₀, q₀)` the perturbation is the restriction of a smooth section `A`.
  obtain ⟨A, hA⟩ :=
    NodalCurveFamily.mem_smoothRelativeForms_iff.mp (α.perturbation_mem_smoothRelativeForms e)
      (L z₀, q₀)
  have hpr : ContMDiffAt (𝓘(ℝ, ℂ).tangent.prod I) 𝓘(ℝ, ℂ) ∞
      (fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ p.1.proj) (v₀, q₀) :=
    (contMDiff_proj (TangentSpace 𝓘(ℝ, ℂ))).contMDiffAt.comp _ contMDiffAt_fst
  have hR := DomainDependentHomSection.contMDiffAt_continuousLinearMapAt_comp_tangentHom_comp A
    (IQ := 𝓘(ℝ, ℂ)) (z := z₀) (q₀ := q₀)
    (b := fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ (L p.1.proj, p.2))
    (D := fun p ↦ D p.1.proj) ((hL.comp _ hpr).prodMk contMDiffAt_snd) (hD.comp _ hpr)
    (mem_chart_source H q₀)
  -- The coordinate of the tangent vector in the trivialization at `z₀`.
  have hv : ContMDiffAt (𝓘(ℝ, ℂ).tangent.prod I) 𝓘(ℝ, ℂ) ∞
      (fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ (T p.1).2) (v₀, q₀) :=
    contMDiffAt_snd.comp _
      ((T.contMDiffAt FiberBundle.mem_trivializationAt_proj_source).comp _ contMDiffAt_fst)
  refine contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_snd, (hR.clm_apply hv).congr_of_eventuallyEq ?_⟩
  have hLc : ContinuousAt (fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ (L p.1.proj, p.2))
      (v₀, q₀) :=
    (ContMDiffAt.comp (g := L) _ hL hpr).continuousAt.prodMk continuousAt_snd
  have hflag : IsOpen ((fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ φ ⟨i, p.1.proj⟩) ⁻¹'
      (flagPointSet (α.chart.fibre b).data)ᶜ) :=
    (flagPointSet_finite (d := (α.chart.fibre b).data)).isClosed.isOpen_compl.preimage
      (hφ.continuous.comp hproj)
  have hT : IsOpen ((fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ p.1.proj) ⁻¹' T.baseSet) :=
    T.open_baseSet.preimage hproj
  filter_upwards [hLc.preimage_mem_nhds hA, hflag.mem_nhds hz,
    hT.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' z₀),
    continuousAt_snd.preimage_mem_nhds ((chartAt H q₀).open_source.mem_nhds
      (mem_chart_source H q₀))] with ⟨v, q⟩ hy hzv hTv hq
  -- The differential of `L` at `z`, on the vector read back from the trivialization at `z₀`.
  have hvec : D v.proj ((T v).2) =
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ)) L v.proj v.snd := by
    simp only [D, ContinuousLinearMap.comp_apply]
    rw [← T.continuousLinearMapAt_apply_of_mem (R := ℝ) hTv, T.symmL_continuousLinearMapAt hTv]
  -- The vertical differential of the lift after `φ` is the differential of `L`.
  have hV : (α.chart.verticalDeriv b (φ ⟨i, v.proj⟩)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ ⟨i, v.proj⟩ v.snd) :
        TangentSpace (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ)) (L v.proj)) =
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ)) L v.proj v.snd := by
    rw [α.chart.coe_verticalDeriv_mfderiv_apply b (φ.mdifferentiableAt_real _) hzv v.snd,
      mfderiv_sigma]
    rfl
  have hq' : q ∈ (trivializationAt F (TangentSpace I) q₀).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hq']
  exact congrArg _ ((pullback_apply ..).trans ((hy _).trans (congrArg _ (hV.trans hvec.symm))))


/-- **The antilinear part of the pullback is smooth jointly in the point of the curve and the
target point.** If the chart of `α` has an unfolding `w` at `b`, then on each component `X i` the
map that sends a tangent vector `v` at `z` and a point `q` of `M` to the value on `v` of the
complex-antilinear part, for the complex structure of `X i` and for `J` at `q`, of the pullback
of the perturbation of `e` along `φ` at `⟨i, z⟩` for the constant map with value `q`, is smooth
from `TX_i × M` to `TM`. -/
theorem contMDiff_complexAntilinearPart_pullback_tangentBundle
    (J : SmoothAlmostComplexStructure I M) (w : α.chart.Unfolding b) (i : ι) :
    ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent ∞
      fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦
        (⟨p.2, complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (X i)).almostComplexStructureAt
            p.1.proj).toLinearMap
          (J.almostComplexStructureAt p.2).toLinearMap
          (α.pullback e φ (fun _ ↦ p.2) ⟨i, p.1.proj⟩) p.1.snd⟩ : TangentBundle I M) := by
  have h := α.contMDiff_pullback_tangentBundle e φ w i
  -- The complex structure of `X i`, applied to the tangent vectors, is smooth on `TX_i`.
  have hj : ContMDiff 𝓘(ℝ, ℂ).tangent 𝓘(ℝ, ℂ).tangent ∞
      fun v : TangentBundle 𝓘(ℝ, ℂ) (X i) ↦ (⟨v.proj,
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (X i)) v.proj v.snd⟩ :
          TangentBundle 𝓘(ℝ, ℂ) (X i)) :=
    ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (X i)).toEndomorphism.contMDiff.comp
      (contMDiff_proj (TangentSpace 𝓘(ℝ, ℂ)))).clm_bundle_apply contMDiff_id
  -- The pullback on the rotated vector, and `J` at `q` applied to it.
  have h2 : ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent ∞
      fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ (⟨p.2, α.pullback e φ (fun _ ↦ p.2)
        ⟨i, p.1.proj⟩ ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (X i)) p.1.proj
          p.1.snd)⟩ : TangentBundle I M) :=
    h.comp ((hj.comp contMDiff_fst).prodMk contMDiff_snd)
  have hJ := (J.toEndomorphism.contMDiff.comp contMDiff_snd).clm_bundle_apply h2
  refine (ContMDiff.const_smul_sectionAlong (h.add_sectionAlong hJ) (2⁻¹ : ℝ)).congr fun p ↦ ?_
  rw [complexAntilinearPart_apply, SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
  rfl

end Datum

namespace ThickenedMap

variable {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)} (x : ThickenedMap Jfam β A)

/-- The frozen perturbation term at `z` depends on the map `u` only through its value `u z`: it is
the term at the constant map with that value. -/
theorem frozenPerturbation_toFun_eq_const (u : (Σ i, x.curve.X i) → M) (z : Σ i, x.curve.X i) :
    x.frozenPerturbation.toFun u z = x.frozenPerturbation.toFun (fun _ ↦ u z) z := by
  ext e : 1
  rw [frozenPerturbation_toFun_apply, frozenPerturbation_toFun_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [α.val.pullback_eq_pullback_const (e α) (x.φ α) u z]

/-- **The frozen term is smooth jointly in the point of the curve and the target point.** Let
`x` be a thickened map whose data have unfoldings `w α` at the points `x.b α`. On each component
`X i` of the curve of `x`, and for every parameter `e`, the map that sends a tangent vector `v` at
`z` and a point `q` of `M` to the value on `v` of the frozen perturbation term at the constant map
with value `q`, at `⟨i, z⟩` and `e`, is smooth from `TX_i × M` to `TM`. -/
theorem contMDiff_frozenPerturbation_toFun (w : ∀ α : A, α.val.chart.Unfolding (x.b α))
    (i : x.curve.ι) (e : (α : A) → α.val.E) :
    ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent ∞
      fun p : TangentBundle 𝓘(ℝ, ℂ) (x.curve.X i) × M ↦
        (⟨p.2, x.frozenPerturbation.toFun (fun _ ↦ p.2) ⟨i, p.1.proj⟩ e p.1.snd⟩ :
          TangentBundle I M) := by
  refine (ContMDiff.sum_sectionAlong Finset.univ _ contMDiff_snd fun (α : A) _ ↦
    α.val.contMDiff_complexAntilinearPart_pullback_tangentBundle (e α) (x.φ α) (Jfam x.p)
      (w α) i).congr fun p ↦ ?_
  rw [frozenPerturbation_toFun_apply, sum_apply]
  rfl

/-- **The frozen term along a map smooth on a component is smooth.** Let `x` be a thickened map
whose data have unfoldings `w α` at the points `x.b α`, and `u` a map from the curve of `x` to
`M` that is smooth on the component `X i`. Then for every parameter `e` the frozen perturbation
term at `u` and `e`, on `X i`, is a smooth map `TX_i → TM` over `u`: this is the hypothesis of
`SymplecticGeometry.StableMap.LinearizationSplitting.ofDelbarEqZero` for this term. -/
theorem contMDiff_frozenPerturbation_toFun_comp (w : ∀ α : A, α.val.chart.Unfolding (x.b α))
    {u : (Σ i, x.curve.X i) → M} {i : x.curve.ι}
    (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : x.curve.X i ↦ u ⟨i, y⟩) (e : (α : A) → α.val.E) :
    ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞
      fun v : TangentBundle 𝓘(ℝ, ℂ) (x.curve.X i) ↦
        (⟨u ⟨i, v.proj⟩, x.frozenPerturbation.toFun u ⟨i, v.proj⟩ e v.snd⟩ :
          TangentBundle I M) := by
  refine ((x.contMDiff_frozenPerturbation_toFun w i e).comp
    (contMDiff_id.prodMk (hu.comp (contMDiff_proj (TangentSpace 𝓘(ℝ, ℂ)))))).congr fun v ↦ ?_
  simp only [Function.comp_apply]
  rw [x.frozenPerturbation_toFun_eq_const u, id]

end ThickenedMap

end StableMap

end SymplecticGeometry

end
