/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Datum
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DeligneMumford
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.ComplexLinearPart
import SymplecticGeometry.Geometry.Manifold.Complex.TangentCoordinates
import SymplecticGeometry.LinearAlgebra.Complex.LinearPart
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic

/-!
# The pullback of a relative form along an unfolding of a chart

Let `c` be a chart of stable curves, `η` a relative form of its family, and `w` an unfolding of
`c` at `b`, which moves the auxiliary marks of the curve over `b` to positions `y ∈ w.U` and
identifies the result with the fibre over `w.base y` by `w.iso y`. This file studies the
pullback `c.pullback η (w.iso y) (fun _ ↦ q) z` (`SymplecticGeometry.CurveChart.pullback`) as a
function of the position `y` of the marks, the point `z` of the normalization of the curve over
`b` and the value `q` of the constant map.

* Vanishing. `SymplecticGeometry.CurveChart.eventually_pullback_iso_eq_zero_of_eventually`: if
  `η` vanishes over a neighbourhood of the image of `z₀` under `w.iso y₀` in the total space,
  the pullback vanishes for all `q` and all `(y, z)` near `(y₀, z₀)`. The proof uses the joint
  continuity of that image in `(y, z)`, flag points included
  (`SymplecticGeometry.CurveChart.Unfolding.continuous_fibreHomeomorph_iso`). Hence
  `CurveChart.eventually_pullback_iso_eq_zero_of_mem`, when `η` vanishes near a set containing
  that image, and `CurveChart.eventually_pullback_iso_eq_zero`, at a flag point `z₀` when `η`
  vanishes near the nodes.
* Smoothness, for a smooth relative form `η`.
  `SymplecticGeometry.CurveChart.contMDiffAt_continuousLinearMapAt_comp_pullback_iso_comp`: off
  the flag points, the pullback, read on the source in the trivialization of the tangent bundle
  of the normalization at `z₀` and on the target in a trivialization of `TM`, is smooth jointly
  in `(y, z, q)`. Near each point `η` is the restriction of a smooth section of `Hom(TY, TM)`
  over `Y × M`, and the pullback is that section, along a moving point of `Y × M`, composed with
  the differential of the lift along `w.iso y`, which is smooth in tangent coordinates
  (`CurveChart.Unfolding.contMDiffAt_prod_inTangentCoordinates_mfderiv_normalizationLift_iso`);
  such a composite is smooth by
  `TauCeti.DomainDependentHomSection.contMDiffAt_continuousLinearMapAt_comp_tangentHom_comp`.
  The proof follows the one in the target point alone,
  `SymplecticGeometry.CurveChart.contMDiffOn_continuousLinearMapAt_comp_pullback`. At a fixed
  point it gives smoothness in `(y, q)`
  (`CurveChart.contMDiffOn_continuousLinearMapAt_comp_pullback_iso`), and smoothness in `y`
  alone at every point, flag points included (`CurveChart.contMDiff_pullback_iso`). The same
  holds for the complex-antilinear part for an almost complex structure of `M`
  (`CurveChart.contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_pullback_iso`,
  `CurveChart.contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_pullback_iso_comp`),
  because the change of source coordinates near `z₀` is complex linear
  (`SymplecticGeometry.symmL_trivializationAt_complex_smul`) and so commutes with taking that
  part (`StableMap.contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_comp_symmL`).

For the perturbation of a thickening datum `α` these are applied with `η` the form
`(α.perturbation e).val`; the perturbations are those of [Pardon2016], Definitions 9.2.1 and
9.2.3: smooth sections over the universal curve times `M` that vanish near the nodes and the
marks.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.1 and 9.2.3.
-/

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold Topology

namespace SymplecticGeometry

open TauCeti TauCeti.NodalGluing

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n r : ℕ}

namespace StableMap

/-- **The antilinear part commutes with a holomorphic change of source coordinates.** Let `zf`
be a family of points of a disjoint union of complex curves, continuous at `x` with `zf x = z₀`,
`qf` a family of points of `M`, smooth at `x` with `qf x` in the chart source at `q₀`, and
`L p : ℂ → T_{qf p} M` a family of real-linear maps. Suppose that `L p`, read on the source in the
trivialization of the tangent bundle of the curves at `z₀` and on the target in the trivialization
of the tangent bundle of `M` at `q₀`, is smooth at `x`. Then so is, read in the same way, the
complex-antilinear part of `L p` for the complex structure of the component of `zf p` and for
`J` at `qf p`.

Near `z₀` the source change is complex linear
(`SymplecticGeometry.symmL_trivializationAt_complex_smul`), so it commutes with taking the
antilinear part, and the claim follows from
`SmoothAlmostComplexStructure.contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_comp`. -/
theorem contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_comp_symmL
    {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)]
    [∀ i, IsManifold 𝓘(ℂ) ∞ (X i)] (J : SmoothAlmostComplexStructure I M)
    {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] {x : N}
    {zf : N → Σ i, X i} {z₀ : Σ i, X i} (hzf : ContinuousAt zf x) (hzx : zf x = z₀)
    {qf : N → M} (hqf : ContMDiffAt IN I ∞ qf x) {q₀ : M} (hq : qf x ∈ (chartAt H q₀).source)
    {L : ∀ p : N, ℂ →ₗ[ℝ] TangentSpace I (qf p)}
    (hL : ContMDiffAt IN 𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun p ↦ (trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ (qf p) ∘L
        LinearMap.toContinuousLinearMap (L p) ∘L
        (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z₀).symmL ℝ (zf p)) x) :
    ContMDiffAt IN 𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun p ↦ (trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ (qf p) ∘L
        LinearMap.toContinuousLinearMap (complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
            (X (zf p).1)).almostComplexStructureAt (zf p).2).toLinearMap
          (J.almostComplexStructureAt (qf p)).toLinearMap (L p)) ∘L
        (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z₀).symmL ℝ (zf p)) x := by
  subst hzx
  set Tz := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) (zf x)
  -- Multiplication by `i` on `ℂ`, and the source change as a real-linear map.
  set j : ℂ →ₗ[ℝ] ℂ := Complex.I • LinearMap.id
  set S : ∀ z : Σ i, X i, ℂ →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2 := fun z ↦ (Tz.symmL ℝ z).toLinearMap
  have h := J.contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_comp j hqf
    (L := fun p ↦ L p ∘ₗ S (zf p)) (trivializationAt F (TangentSpace I) q₀) (by simpa using hq)
    (hL.congr_of_eventuallyEq
      -- `LinearMap.comp_apply` does not fire on the composite: its middle space is the tangent
      -- space at `zf p`, which is `ℂ` only by definition. The two sides agree by unfolding.
      (.of_forall fun p ↦ by ext v; rfl))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hzf.preimage_mem_nhds
    ((chartAt ℂ (zf x)).open_source.mem_nhds (mem_chart_source ℂ (zf x)))] with p hp
  have hS : IsComplexLinear j
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
        (X (zf p).1)).almostComplexStructureAt (zf p).2).toLinearMap (S (zf p)) :=
    isComplexLinear_of_apply fun v ↦ by
      simp only [j, S, LinearMap.smul_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe,
        SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
      exact (symmL_trivializationAt_complex_smul hp Complex.I v).trans
        (SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold_apply _ _).symm
  have key := hS.complexAntilinearPart_comp_right
    (J' := (J.almostComplexStructureAt (qf p)).toLinearMap) (L p)
  ext v
  -- Both sides are the trivialization at `q₀` applied to the two sides of `key` at `v`, through
  -- compositions whose middle spaces are `ℂ` only by definition, which `rw` does not see through.
  exact congrArg ((trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ (qf p))
    (LinearMap.congr_fun key v).symm

end StableMap

namespace CurveChart

/-! ### Vanishing of the pullback along an unfolding -/

section Vanishing

omit [IsManifold I ∞ M]

variable {c : CurveChart g n r} {η : c.family.RelativeForms I M} {b : c.B} {w : c.Unfolding b}

/-- **The pullback along an unfolding vanishes where the form vanishes nearby, jointly in the
marks and the point.** If `η` vanishes at every point of the smooth locus whose image in the total
space is near the image of `z₀` under `w.iso y₀`, then the pullback of `η` at `z` along
`w.iso y`, for the constant map with value `q`, vanishes for every `q` and every `(y, z)` near
`(y₀, z₀)`. -/
theorem eventually_pullback_iso_eq_zero_of_eventually {y₀ : w.U} {z₀ : Σ i, (c.fibre b).X i}
    (h : ∀ᶠ x in 𝓝 (c.fibreHomeomorph (w.base y₀) (Quotient.mk _ ((w.iso y₀).toIso z₀)) : c.X),
      ∀ p : c.Y × M, c.family.incl p.1 = x → η p = 0) :
    ∀ᶠ p in 𝓝 (y₀, z₀), ∀ q : M, c.pullback η (w.iso p.1) (fun _ ↦ q) p.2 = 0 := by
  filter_upwards [w.continuous_fibreHomeomorph_iso.continuousAt.eventually h] with p hp q
  by_cases hz : (w.iso p.1).toIso p.2 ∈ flagPointSet (c.fibre (w.base p.1)).data
  · exact c.pullback_eq_zero_of_mem _ (w.iso p.1) _ hz
  ext v
  exact (pullback_apply ..).trans (LinearMap.congr_fun
    (hp (c.normalizationLift (w.base p.1) ((w.iso p.1).toIso p.2), q)
      (c.incl_normalizationLift _ hz)) _)

/-- **The pullback along an unfolding vanishes near a set where the form vanishes nearby, jointly
in the marks and the point.** If `η` vanishes near a set `S` of the total space of the chart, and
the image of `z₀` under `w.iso y₀` in the total space lies in `S`, then the pullback of `η` at `z`
along `w.iso y`, for the constant map with value `q`, vanishes for every `q` and every `(y, z)`
near `(y₀, z₀)`. For a perturbation form, `S` is the set of nodes and marks
(`CurveChart.perturbationForms_le_relativeFormsVanishingNear`). -/
theorem eventually_pullback_iso_eq_zero_of_mem {S : Set c.X}
    (hη : η ∈ c.family.relativeFormsVanishingNear I M S) {y₀ : w.U}
    {z₀ : Σ i, (c.fibre b).X i}
    (h : (c.fibreHomeomorph (w.base y₀) (Quotient.mk _ ((w.iso y₀).toIso z₀)) : c.X) ∈ S) :
    ∀ᶠ p in 𝓝 (y₀, z₀), ∀ q : M, c.pullback η (w.iso p.1) (fun _ ↦ q) p.2 = 0 :=
  eventually_pullback_iso_eq_zero_of_eventually <|
    NodalCurveFamily.eventually_nhds_of_mem_relativeFormsVanishingNear hη h

/-- **The pullback along an unfolding vanishes near the flag points, jointly in the marks and the
point.** If `η` vanishes near the nodes of the family, then for a flag point `z₀` of the curve
over `b` and a position `y₀ ∈ w.U` of the auxiliary marks, the pullback of `η` at `z` along
`w.iso y`, for the constant map with value `q`, vanishes for every `q` and every `(y, z)` near
`(y₀, z₀)`. -/
theorem eventually_pullback_iso_eq_zero
    (hη : η ∈ c.family.relativeFormsVanishingNear I M c.family.nodes) (y₀ : w.U)
    {z₀ : Σ i, (c.fibre b).X i} (hz₀ : z₀ ∈ flagPointSet (c.fibre b).data) :
    ∀ᶠ p in 𝓝 (y₀, z₀), ∀ q : M, c.pullback η (w.iso p.1) (fun _ ↦ q) p.2 = 0 := by
  refine eventually_pullback_iso_eq_zero_of_mem hη ?_
  rw [c.fibreHomeomorph_mk_mem_nodes_iff]
  exact (Iso.apply_mem_flagPointSet_iff _ z₀).mpr hz₀

end Vanishing

/-! ### Smoothness of the pullback along an unfolding -/

section Smooth

variable (c : CurveChart g n r) {η : c.family.RelativeForms I M} {b : c.B}
  {z : Σ i, (c.fibre b).X i}

/-- **The pullback along an unfolding is smooth in the marks, the point and the target point.**
For a point `z₀` of the normalization of the curve over `b`, not a flag point, the pullback of
`η` at `z` along the arrow `w.iso y` of an unfolding, for the constant map
with value `q`, read on the source in the trivialization of the tangent bundle of the
normalization at `z₀` and on the target in the trivialization of the tangent bundle of `M` at
`q₀`, is smooth in `(y, z, q)` at `(y₀, z₀, q₁)` for every `q₁` in the chart source at `q₀`. -/
theorem contMDiffAt_continuousLinearMapAt_comp_pullback_iso_comp
    (hη : η ∈ c.family.smoothRelativeForms I M) (w : c.Unfolding b)
    {z₀ : Σ i, (c.fibre b).X i} (hz : z₀ ∉ flagPointSet (c.fibre b).data) (y₀ : w.U)
    {q₀ q₁ : M} (hq₁ : q₁ ∈ (chartAt H q₀).source) :
    ContMDiffAt (M' := ℂ →L[ℝ] F)
      ((ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)).prod (𝓘(ℝ, ℂ).prod I))
      𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun p : w.U × (Σ i, (c.fibre b).X i) × M ↦
        (trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ p.2.2 ∘L
          LinearMap.toContinuousLinearMap
            (c.pullback η (w.iso p.1) (fun _ ↦ p.2.2) p.2.1 :
              ℂ →ₗ[ℝ] TangentSpace I p.2.2) ∘L
          (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z₀).symmL ℝ p.2.1)
      (y₀, z₀, q₁) := by
  set IU := ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)
  set p₀ : w.U × (Σ i, (c.fibre b).X i) × M := (y₀, z₀, q₁)
  -- The lift of the image of `z` to the smooth locus, as a function of the marks and the point.
  set L : w.U × (Σ i, (c.fibre b).X i) × M → c.Y :=
    fun p ↦ c.normalizationLift (w.base p.1) ((w.iso p.1).toIso p.2.1)
  have hπ : ContMDiffAt (IU.prod (𝓘(ℝ, ℂ).prod I)) (IU.prod 𝓘(ℝ, ℂ)) ∞
      (fun p : w.U × (Σ i, (c.fibre b).X i) × M ↦ (p.1, p.2.1)) p₀ :=
    contMDiffAt_fst.prodMk contMDiffAt_snd.fst
  have hL : ContMDiffAt (IU.prod (𝓘(ℝ, ℂ).prod I))
      (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞ L p₀ :=
    (w.contMDiffAt_normalizationLift_iso hz y₀).comp p₀ hπ
  -- Near `(L p₀, q₁)` the perturbation is the restriction of a smooth section `A`.
  obtain ⟨A, hA⟩ :=
    NodalCurveFamily.mem_smoothRelativeForms_iff.mp
      hη
      (L p₀, q₁)
  set Tz := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z₀
  -- The differential at `z` of the lift along `w.iso y`, read on the source at `z₀`.
  set D₀ := fun p : w.U × (Σ i, (c.fibre b).X i) × M ↦
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
      (fun z' ↦ c.normalizationLift (w.base p.1) ((w.iso p.1).toIso z')) p.2.1
  -- The differential of the lift, in tangent coordinates at `z₀` and at `L p₀`.
  have hD : ContMDiffAt (IU.prod (𝓘(ℝ, ℂ).prod I))
      𝓘(ℝ, ℂ →L[ℝ] CurveChartModel g n r × ℂ) ∞
      (inTangentCoordinates 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
        (fun p ↦ p.2.1) L D₀ p₀) p₀ :=
    (w.contMDiffAt_prod_inTangentCoordinates_mfderiv_normalizationLift_iso hz y₀).comp p₀ hπ
  have hR := DomainDependentHomSection.contMDiffAt_continuousLinearMapAt_comp_tangentHom_comp A
    (IQ := 𝓘(ℝ, ℂ)) (zf := fun p ↦ p.2.1) (b := fun p ↦ (L p, p.2.2)) (D := D₀)
    (hL.prodMk contMDiffAt_snd.snd) hD hq₁
  have hflag : ∀ᶠ p : w.U × (Σ i, (c.fibre b).X i) × M in 𝓝 p₀,
      p.2.1 ∉ flagPointSet (c.fibre b).data :=
    (continuousAt_snd.fst (x := p₀)).preimage_mem_nhds
      ((complFlagPointSet (c.fibre b).data).isOpen.mem_nhds hz)
  refine hR.congr_of_eventuallyEq ?_
  filter_upwards [(hL.continuousAt.prodMk continuousAt_snd.snd).preimage_mem_nhds hA, hflag]
    with ⟨y, z, q⟩ hy hz'
  ext v
  have hzy : (w.iso y).toIso z ∉ flagPointSet (c.fibre (w.base y)).data :=
    (Iso.apply_mem_flagPointSet_iff _ z).not.mpr hz'
  set v' : ℂ := Tz.symmL ℝ z v
  have hV : (c.verticalDeriv (w.base y) ((w.iso y).toIso z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (w.iso y).toIso z v') :
        TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (L (y, z, q))) =
      D₀ (y, z, q) v' :=
    c.coe_verticalDeriv_mfderiv_apply _ ((w.iso y).toIso.mdifferentiableAt_real z) hzy v'
  have hP : LinearMap.toContinuousLinearMap
        (c.pullback η (w.iso y) (fun _ ↦ q) z) v' =
      A.tangentHom (L (y, z, q), q) (D₀ (y, z, q) v') := by
    rw [LinearMap.coe_toContinuousLinearMap']
    refine (CurveChart.pullback_apply ..).trans ?_
    rw [← AuxiliaryIso.coe_toIso (w.iso y)]
    exact (hy _).trans (congrArg (A.tangentHom (L (y, z, q), q)) hV)
  -- Both sides are the trivialization at `q₀` applied to `hP`'s two sides, through the
  -- compositions of continuous linear maps.
  exact congrArg _ hP

/-- **The pullback along an unfolding is smooth in the marks and the target point.** For a point
`z` of the normalization of the curve over `b`, not a flag point, the pullback of `η` at
`z` along the arrow `w.iso y` of an unfolding, for the constant map with value `q`, read
in the trivialization of the tangent bundle of `M` at `q₀`, is smooth in `(y, q)` on
`w.U × (chartAt H q₀).source`.

This is `CurveChart.contMDiffAt_continuousLinearMapAt_comp_pullback_iso_comp` at the point `z`,
where the source change, the inverse of the trivialization at `z` over `z` itself, is the
identity. -/
theorem contMDiffOn_continuousLinearMapAt_comp_pullback_iso
    (hη : η ∈ c.family.smoothRelativeForms I M) (w : c.Unfolding b)
    (hz : z ∉ flagPointSet (c.fibre b).data) (q₀ : M) :
    ContMDiffOn (M' := ℂ →L[ℝ] F) ((ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)).prod I)
      𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun p : w.U × M ↦ (trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ p.2 ∘L
        LinearMap.toContinuousLinearMap
          (c.pullback η (w.iso p.1) (fun _ ↦ p.2) z :
            ℂ →ₗ[ℝ] TangentSpace I p.2))
      (Set.univ ×ˢ (chartAt H q₀).source) := by
  rintro ⟨y₀, q₁⟩ ⟨-, hq₁⟩
  -- The joint statement at the point `z`, along `(y, q) ↦ (y, z, q)`, where the source change is
  -- the identity.
  have h := (c.contMDiffAt_continuousLinearMapAt_comp_pullback_iso_comp hη w hz y₀ hq₁).comp
    (y₀, q₁) (contMDiffAt_fst.prodMk (contMDiffAt_const.prodMk contMDiffAt_snd))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)).contMDiffWithinAt
  ext v
  exact congrArg _ (Manifold.symmL_trivializationAt_self (I := 𝓘(ℝ, ℂ)) z v).symm

/-- **The antilinear part of the pullback along an unfolding is smooth in the marks and the
target point.** For a point `z` of the normalization of the curve over `b`, not a flag point, the
complex-antilinear part, for the complex structure of the component of `z` and for `J` at `q`, of
the pullback of `η` at `z` along the arrow `w.iso y` of an unfolding, for the
constant map with value `q`, read in the trivialization of the tangent bundle of `M` at `q₀`, is
smooth in `(y, q)` on `w.U × (chartAt H q₀).source`. -/
theorem contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_pullback_iso
    (hη : η ∈ c.family.smoothRelativeForms I M) (w : c.Unfolding b)
    (J : SmoothAlmostComplexStructure I M) (hz : z ∉ flagPointSet (c.fibre b).data)
    (q₀ : M) :
    ContMDiffOn (M' := ℂ →L[ℝ] F) ((ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)).prod I)
      𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun p : w.U × M ↦ (trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ p.2 ∘L
        LinearMap.toContinuousLinearMap (complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
            ((c.fibre b).X z.1)).almostComplexStructureAt z.2).toLinearMap
          (J.almostComplexStructureAt p.2).toLinearMap
          (c.pullback η (w.iso p.1) (fun _ ↦ p.2) z) :
            ℂ →ₗ[ℝ] TangentSpace I p.2))
      (Set.univ ×ˢ (chartAt H q₀).source) :=
  J.contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_comp _ contMDiffOn_snd _
    (fun _ hp ↦ by simpa using hp.2)
    (c.contMDiffOn_continuousLinearMapAt_comp_pullback_iso hη w hz q₀)

/-- **The antilinear part of the pullback along an unfolding is smooth in the marks, the point and
the target point.** For a point `z₀` of the normalization of the curve over `b`, not a flag point,
the complex-antilinear part, for the complex structure of the component of `z` and for `J` at `q`,
of the pullback of `η` at `z` along the arrow `w.iso y` of an unfolding, for
the constant map with value `q`, read on the source in the trivialization of the tangent bundle of
the normalization at `z₀` and on the target in the trivialization of the tangent bundle of `M` at
`q₀`, is smooth in `(y, z, q)` at `(y₀, z₀, q₁)` for every `q₁` in the chart source at `q₀`.

This follows from `CurveChart.contMDiffAt_continuousLinearMapAt_comp_pullback_iso_comp` by
`StableMap.contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_comp_symmL`: the change
of source coordinates near `z₀` is complex linear, so it commutes with taking the antilinear
part. -/
theorem contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_pullback_iso_comp
    (hη : η ∈ c.family.smoothRelativeForms I M) (w : c.Unfolding b)
    (J : SmoothAlmostComplexStructure I M) {z₀ : Σ i, (c.fibre b).X i}
    (hz : z₀ ∉ flagPointSet (c.fibre b).data) (y₀ : w.U) {q₀ q₁ : M}
    (hq₁ : q₁ ∈ (chartAt H q₀).source) :
    ContMDiffAt (M' := ℂ →L[ℝ] F)
      ((ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)).prod (𝓘(ℝ, ℂ).prod I))
      𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun p : w.U × (Σ i, (c.fibre b).X i) × M ↦
        (trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ p.2.2 ∘L
          LinearMap.toContinuousLinearMap (complexAntilinearPart
            ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
              ((c.fibre b).X p.2.1.1)).almostComplexStructureAt p.2.1.2).toLinearMap
            (J.almostComplexStructureAt p.2.2).toLinearMap
            (c.pullback η (w.iso p.1) (fun _ ↦ p.2.2) p.2.1) :
              ℂ →ₗ[ℝ] TangentSpace I p.2.2) ∘L
          (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z₀).symmL ℝ p.2.1)
      (y₀, z₀, q₁) :=
  StableMap.contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_comp_symmL J
    (continuousAt_snd.fst (x := (y₀, z₀, q₁))) rfl contMDiffAt_snd.snd hq₁
    (c.contMDiffAt_continuousLinearMapAt_comp_pullback_iso_comp hη w hz y₀ hq₁)

/-- **The pullback along an unfolding is smooth in the marks.** For every point `z` of the
normalization of the curve over `b` and every `q : M`, the pullback of `η` at
`z` along the arrow `w.iso y` of an unfolding, for the constant map with value `q`, is smooth in
`y ∈ w.U`. At a flag point `z` it vanishes for every `y`; elsewhere this is
`CurveChart.contMDiffOn_continuousLinearMapAt_comp_pullback_iso` at `q₀ = q`, where the
trivialization at `q` is the identity over `q`. -/
theorem contMDiff_pullback_iso (hη : η ∈ c.family.smoothRelativeForms I M)
    (w : c.Unfolding b) (z : Σ i, (c.fibre b).X i) (q : M) :
    ContMDiff (M' := ℂ →L[ℝ] F) (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ))
      𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun y : w.U ↦ LinearMap.toContinuousLinearMap
        (c.pullback η (w.iso y) (fun _ ↦ q) z :
          ℂ →ₗ[ℝ] TangentSpace I q)) := by
  by_cases hz : z ∈ flagPointSet (c.fibre b).data
  · refine (contMDiff_const (c := (0 : ℂ →L[ℝ] F))).congr fun y ↦ ?_
    have h0 := c.pullback_eq_zero_of_mem η (w.iso y) (fun _ ↦ q) (z := z)
      ((AuxiliaryIso.apply_mem_flagPointSet_iff _ z).mpr hz)
    ext v
    exact LinearMap.congr_fun h0 v
  refine ((c.contMDiffOn_continuousLinearMapAt_comp_pullback_iso hη w hz q).comp_contMDiff
    (contMDiff_id.prodMk contMDiff_const) fun _ ↦ ⟨trivial, mem_chart_source H q⟩).congr
      fun y ↦ ?_
  ext v
  exact (TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self q _).symm


end Smooth

end CurveChart

end SymplecticGeometry

end
