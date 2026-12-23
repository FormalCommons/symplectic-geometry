/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Datum
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DeligneMumford
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.ComplexLinearPart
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
  (`SymplecticGeometry.CurveChart.Unfolding.continuous_fibreMap`), and the vanishing
  for a fixed unfolding isomorphism (`CurveChart.eventually_pullback_eq_zero`). Hence
  `CurveChart.eventually_pullback_iso_eq_zero_of_mem_relativeFormsVanishingNear`, when `η`
  vanishes near a set containing that image, and
  `CurveChart.eventually_pullback_iso_eq_zero_of_mem_flagPointSet`, at a flag point `z₀` when
  `η` vanishes near the nodes.
* An arrow followed by the arrow of the unfolding at the present position of the marks.
  `SymplecticGeometry.CurveChart.Unfolding.pullback_withAuxiliary_trans_iso_of_mapPosition_eq`:
  if an arrow `φ` to the curve over `b` sends a position `t` of the auxiliary marks of its
  source to the present position, then `φ`, read with those marks moved to `t`, followed by
  the arrow of `w` there, has the same pullback as `φ`, since that arrow of `w` is an
  identity of the total space (`CurveChart.pullback_trans_eq_of_fibreHomeomorph`,
  `CurveChart.Unfolding.fibreMap_of_coe_eq`). With the pullback along a composite
  (`CurveChart.pullback_trans_apply`), this gives
  `SymplecticGeometry.CurveChart.Unfolding.pullback_eq_comp_iso_center`: the pullback along
  any arrow `φ` at `z` is the pullback along the arrow of `w` at the present position, at
  `φ z` and for a constant map, composed with the differential of `φ` at `z`.
* Two unfoldings. `SymplecticGeometry.CurveChart.eventually_pullback_unfolding_eq`: for two
  unfoldings `w` and `w'` at `b` and positions `y` near the present position of the marks, the
  pullbacks along the arrows of `w` and of `w'` at `y` agree, since there the two arrows differ
  only by the `eqToHom` of an equality of base points (`CurveChart.unfolding_eventuallyEq`,
  `CurveChart.pullback_comp_eqToHom`).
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
  point it gives smoothness in `(y, q)` at every point, flag points included, where the
  pullback is zero (`CurveChart.contMDiffOn_continuousLinearMapAt_comp_pullback_iso`), and
  smoothness in `y` alone (`CurveChart.contMDiff_pullback_iso`). The same
  holds for the complex-antilinear part for an almost complex structure of `M`
  (`CurveChart.contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_pullback_iso`,
  `CurveChart.contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_pullback_iso_comp`),
  because the change of source coordinates near `z₀` is complex linear
  (`SymplecticGeometry.symmL_trivializationAt_complex_smul`) and so commutes with taking that
  part (`contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_comp_symmL`, in the namespace
  `TauCeti.SmoothAlmostComplexStructure`).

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
    (h : ∀ᶠ x in 𝓝 (w.fibreMap (y₀, z₀)),
      ∀ p : c.Y × M, c.family.incl p.1 = x → η p = 0) :
    ∀ᶠ p in 𝓝 (y₀, z₀), ∀ q : M, c.pullback η (w.iso p.1) (fun _ ↦ q) p.2 = 0 := by
  filter_upwards [w.continuous_fibreMap.continuousAt.eventually h.eventually_nhds]
    with p hp q
  rw [Unfolding.fibreMap_def] at hp
  exact (eventually_pullback_eq_zero hp).self_of_nhds _

/-- **The pullback along an unfolding vanishes near a set where the form vanishes nearby, jointly
in the marks and the point.** If `η` vanishes near a set `S` of the total space of the chart, and
the image of `z₀` under `w.iso y₀` in the total space lies in `S`, then the pullback of `η` at `z`
along `w.iso y`, for the constant map with value `q`, vanishes for every `q` and every `(y, z)`
near `(y₀, z₀)`. For a perturbation form, `S` is the set of nodes and marks
(`CurveChart.perturbationForms_le_relativeFormsVanishingNear`). -/
theorem eventually_pullback_iso_eq_zero_of_mem_relativeFormsVanishingNear {S : Set c.X}
    (hη : η ∈ c.family.relativeFormsVanishingNear I M S) {y₀ : w.U}
    {z₀ : Σ i, (c.fibre b).X i}
    (h : w.fibreMap (y₀, z₀) ∈ S) :
    ∀ᶠ p in 𝓝 (y₀, z₀), ∀ q : M, c.pullback η (w.iso p.1) (fun _ ↦ q) p.2 = 0 :=
  eventually_pullback_iso_eq_zero_of_eventually <|
    NodalCurveFamily.eventually_nhds_of_mem_relativeFormsVanishingNear hη h

/-- **The pullback along an unfolding vanishes near the flag points, jointly in the marks and the
point.** If `η` vanishes near the nodes of the family, then for a flag point `z₀` of the curve
over `b` and a position `y₀ ∈ w.U` of the auxiliary marks, the pullback of `η` at `z` along
`w.iso y`, for the constant map with value `q`, vanishes for every `q` and every `(y, z)` near
`(y₀, z₀)`. -/
theorem eventually_pullback_iso_eq_zero_of_mem_flagPointSet
    (hη : η ∈ c.family.relativeFormsVanishingNear I M c.family.nodes) (y₀ : w.U)
    {z₀ : Σ i, (c.fibre b).X i} (hz₀ : z₀ ∈ flagPointSet (c.fibre b).data) :
    ∀ᶠ p in 𝓝 (y₀, z₀), ∀ q : M, c.pullback η (w.iso p.1) (fun _ ↦ q) p.2 = 0 := by
  refine eventually_pullback_iso_eq_zero_of_mem_relativeFormsVanishingNear hη ?_
  rw [Unfolding.fibreMap_def, c.fibreHomeomorph_mk_mem_nodes_iff]
  exact (Iso.apply_mem_flagPointSet_iff _ z₀).mpr hz₀

end Vanishing

/-! ### An arrow followed by the arrow of an unfolding -/

section Trans

omit [IsManifold I ∞ M]

variable {c : CurveChart g n r} (η : c.family.RelativeForms I M) {b : c.B} (w : c.Unfolding b)
  {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)]
  {d : FlagPairData ι Flag X} {m : Marking d (Fin n ⊕ Fin r)}
  (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking)

namespace Unfolding

/-- **The pullback along an arrow followed by the arrow of an unfolding at the present
position.** For an arrow `φ` to the curve over `b`, read with the auxiliary marks of its source
moved to `t`, and a position `t` that `φ` sends to the present position of the auxiliary marks
of the curve over `b`, the pullback of `η` along `φ` followed by the arrow of `w` there is the
pullback along `φ`: that arrow of `w` is an identity of the total space of the chart. -/
theorem pullback_withAuxiliary_trans_iso_of_mapPosition_eq {t : Fin r → Σ i, X i}
    (ht : t ∈ m.auxiliaryPositions) (hU : φ.mapPosition t ∈ w.U)
    (hc : φ.mapPosition t = (c.fibre b).marking.point ∘ Sum.inr) (u : (Σ i, X i) → M) :
    c.pullback η ((φ.withAuxiliary t ht).trans (w.iso ⟨_, hU⟩)) u = c.pullback η φ u := by
  refine c.pullback_trans_eq_of_fibreHomeomorph η (φ.withAuxiliary t ht) _ φ
    (fun z ↦ by rw [AuxiliaryIso.coe_withAuxiliaryOfApplyEq]) ?_ u
  exact fun z ↦ (w.fibreMap_def _).symm.trans (w.fibreMap_of_coe_eq _ hc z)

/-- **The pullback through an unfolding at its centre**: for every arrow `φ` to the curve over
`b` and every map `u`, the pullback of `η` along `φ` at `z` is the pullback along the arrow of
the unfolding `w` at the present position of the auxiliary marks, at `φ z` and for the constant
map with value `u z`, composed with the differential of `φ` at `z`. -/
theorem pullback_eq_comp_iso_center (u : (Σ i, X i) → M) (z : Σ i, X i) :
    c.pullback η φ u z =
      c.pullback η (w.iso ⟨_, w.center_mem⟩) (fun _ ↦ u z) (φ z) ∘ₗ
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z :
          TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) (φ z)) := by
  have hc := φ.mapPosition_point_comp_inr
  have hU : φ.mapPosition (m.point ∘ Sum.inr) ∈ w.U := hc ▸ w.center_mem
  ext v
  rw [← w.pullback_withAuxiliary_trans_iso_of_mapPosition_eq η φ
    m.point_comp_inr_mem_auxiliaryPositions hU hc u]
  refine (c.pullback_trans_apply η _ _ u z v).trans ?_
  rw [AuxiliaryIso.coe_withAuxiliaryOfApplyEq]
  -- The right side is the composite applied to `v` (`LinearMap.comp_apply`); `rw` cannot move
  -- the position `hc` inside the arrow, whose type depends on it, so `congrArg` does.
  exact congrArg (fun y : w.U ↦ c.pullback η (w.iso y) (fun _ ↦ u z) (φ z)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z v)) (Subtype.ext hc)

end Unfolding

end Trans

/-! ### Two unfoldings near the present position of the marks -/

section TwoUnfoldings

omit [IsManifold I ∞ M]

/-- **Two unfoldings give the same pullback near the present position of the auxiliary marks.**
For two unfoldings `w` and `w'` of a chart at `b`, every position `y` of the auxiliary marks near
their present position lies in both open sets, and for every relative form `η`, every map `u` and
every point `z`, the pullbacks of `η` along the arrows of `w` and of `w'` at `y` agree. There the
two arrows differ only by the `eqToHom` of an equality of base points
(`CurveChart.unfolding_eventuallyEq`), which does not change the pullback
(`CurveChart.pullback_comp_eqToHom`). -/
theorem eventually_pullback_unfolding_eq (c : CurveChart g n r) {b : c.B}
    (w w' : c.Unfolding b) :
    ∀ᶠ y in 𝓝 ((c.fibre b).marking.point ∘ Sum.inr), ∃ (hy : y ∈ w.U) (hy' : y ∈ w'.U),
      ∀ (η : c.family.RelativeForms I M) u z,
        c.pullback η (w.iso ⟨y, hy⟩) u z = c.pullback η (w'.iso ⟨y, hy'⟩) u z := by
  filter_upwards [c.unfolding_eventuallyEq w w'] with y ⟨hy, hy', hb, hiso⟩
  exact ⟨hy, hy', fun η u z ↦ by rw [← hiso]; exact (c.pullback_comp_eqToHom _ hb _ _ _).symm⟩

end TwoUnfoldings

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
  -- Near `(L p₀, q₁)` the form `η` is the restriction of a smooth section `A`.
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

/-- **The pullback along an unfolding is smooth in the marks and the target point.** For every
point `z` of the normalization of the curve over `b`, the pullback of `η` at `z` along the arrow
`w.iso y` of an unfolding, for the constant map with value `q`, read in the trivialization of the
tangent bundle of `M` at `q₀`, is smooth in `(y, q)` on `w.U × (chartAt H q₀).source`.

At a flag point the pullback is zero for every `y` (`CurveChart.pullback_eq_zero_of_mem`).
Elsewhere this is `CurveChart.contMDiffAt_continuousLinearMapAt_comp_pullback_iso_comp` at the
point `z`, where the source change, the inverse of the trivialization at `z` over `z` itself, is
the identity. -/
theorem contMDiffOn_continuousLinearMapAt_comp_pullback_iso
    (hη : η ∈ c.family.smoothRelativeForms I M) (w : c.Unfolding b) (q₀ : M) :
    ContMDiffOn (M' := ℂ →L[ℝ] F) ((ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)).prod I)
      𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun p : w.U × M ↦ (trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ p.2 ∘L
        LinearMap.toContinuousLinearMap
          (c.pullback η (w.iso p.1) (fun _ ↦ p.2) z :
            ℂ →ₗ[ℝ] TangentSpace I p.2))
      (Set.univ ×ˢ (chartAt H q₀).source) := by
  by_cases hz : z ∈ flagPointSet (c.fibre b).data
  · refine (contMDiffOn_const (c := (0 : ℂ →L[ℝ] F))).congr fun p _ ↦ ?_
    have h0 := c.pullback_eq_zero_of_mem η (w.iso p.1) (fun _ ↦ p.2) (z := z)
      ((AuxiliaryIso.apply_mem_flagPointSet_iff _ z).mpr hz)
    ext v
    -- `rw` does not see through the tangent spaces here: the trivialization of the pullback, which
    -- is zero, applied to `v`.
    exact (congrArg ((trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ p.2)
      (LinearMap.congr_fun h0 v)).trans (map_zero _)
  rintro ⟨y₀, q₁⟩ ⟨-, hq₁⟩
  -- The joint statement at the point `z`, along `(y, q) ↦ (y, z, q)`, where the source change is
  -- the identity.
  have h := (c.contMDiffAt_continuousLinearMapAt_comp_pullback_iso_comp hη w hz y₀ hq₁).comp
    (y₀, q₁) (contMDiffAt_fst.prodMk (contMDiffAt_const.prodMk contMDiffAt_snd))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)).contMDiffWithinAt
  ext v
  exact congrArg _ (Manifold.symmL_trivializationAt_self (I := 𝓘(ℝ, ℂ)) z v).symm

/-- **The antilinear part of the pullback along an unfolding is smooth in the marks and the
target point.** For every point `z` of the normalization of the curve over `b`, the
complex-antilinear part, for the complex structure of the component of `z` and for `J` at `q`, of
the pullback of `η` at `z` along the arrow `w.iso y` of an unfolding, for the
constant map with value `q`, read in the trivialization of the tangent bundle of `M` at `q₀`, is
smooth in `(y, q)` on `w.U × (chartAt H q₀).source`. -/
theorem contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_pullback_iso
    (hη : η ∈ c.family.smoothRelativeForms I M) (w : c.Unfolding b)
    (J : SmoothAlmostComplexStructure I M) (q₀ : M) :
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
    (c.contMDiffOn_continuousLinearMapAt_comp_pullback_iso hη w q₀)

/-- **The antilinear part of the pullback along an unfolding is smooth in the marks, the point and
the target point.** For a point `z₀` of the normalization of the curve over `b`, not a flag point,
the complex-antilinear part, for the complex structure of the component of `z` and for `J` at `q`,
of the pullback of `η` at `z` along the arrow `w.iso y` of an unfolding, for
the constant map with value `q`, read on the source in the trivialization of the tangent bundle of
the normalization at `z₀` and on the target in the trivialization of the tangent bundle of `M` at
`q₀`, is smooth in `(y, z, q)` at `(y₀, z₀, q₁)` for every `q₁` in the chart source at `q₀`.

This follows from `CurveChart.contMDiffAt_continuousLinearMapAt_comp_pullback_iso_comp` by
`contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_comp_symmL`, in the namespace
`TauCeti.SmoothAlmostComplexStructure`: the change of source coordinates near `z₀` is complex
linear, so it commutes with taking the antilinear part. -/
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
      (y₀, z₀, q₁) := by
  simp_rw [← SmoothAlmostComplexStructure.almostComplexStructureAt_ofComplexManifold_sigma]
  exact J.contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_comp_symmL
    (continuousAt_snd.fst (x := (y₀, z₀, q₁))) contMDiffAt_snd.snd hq₁
    (c.contMDiffAt_continuousLinearMapAt_comp_pullback_iso_comp hη w hz y₀ hq₁)

/-- **The pullback along an unfolding is smooth in the marks.** For every point `z` of the
normalization of the curve over `b` and every `q : M`, the pullback of `η` at
`z` along the arrow `w.iso y` of an unfolding, for the constant map with value `q`, is smooth in
`y ∈ w.U`. This is `CurveChart.contMDiffOn_continuousLinearMapAt_comp_pullback_iso` at
`q₀ = q`, where the trivialization at `q` is the identity over `q`. -/
theorem contMDiff_pullback_iso (hη : η ∈ c.family.smoothRelativeForms I M)
    (w : c.Unfolding b) (z : Σ i, (c.fibre b).X i) (q : M) :
    ContMDiff (M' := ℂ →L[ℝ] F) (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ))
      𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun y : w.U ↦ LinearMap.toContinuousLinearMap
        (c.pullback η (w.iso y) (fun _ ↦ q) z :
          ℂ →ₗ[ℝ] TangentSpace I q)) := by
  refine ((c.contMDiffOn_continuousLinearMapAt_comp_pullback_iso hη w (z := z) q).comp_contMDiff
    (contMDiff_id.prodMk contMDiff_const) fun _ ↦ ⟨trivial, mem_chart_source H q⟩).congr
      fun y ↦ ?_
  ext v
  exact (TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self q _).symm

end Smooth

end CurveChart

end SymplecticGeometry

end
