/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.KempfNess.NormSquare
public import SymplecticGeometry.Geometry.Lie.Exponential.Periods
public import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.KempfNess.HolomorphicSlice
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.KempfNess.HolomorphicChart
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.KempfNess.SliceCoordinate
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.KempfNess.SliceCriterion
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.KempfNess.SliceRepresentation
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.KempfNess.Stabilizer
import SymplecticGeometry.Geometry.Lie.Complexification.Polar
import SymplecticGeometry.Geometry.Lie.Subgroup.IdentityComponent
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# The local criterion at a zero of the moment map

Let a compact connected Lie group `G` with complexification `Gc` act on a compact manifold `M`,
the action of `Gc` being a complexified action for an integrable `G`-invariant almost complex
structure `J`, and let `-μ` be an equivariant moment map. Suppose that the negative gradient flow
of `‖μ‖²` from `p` tends to a zero `x` of `μ` that is not in the `Gc`-orbit of `p`. This file
proves that `x` is then the limit of `C.expI (t • λ) • y` as `t → ∞`, for some point `y` of the
orbit of `p` and some nonzero period `λ` of `G`
(`SymplecticGeometry.exists_mem_nonzeroPeriods_tendsto_expI_smul`). This is Step 5 of the proof
of Theorem 12.5 of [GeorgoulasRobbinSalamon2021], the one place in the Hilbert–Mumford criteria
that needs holomorphic coordinates.

The proof assembles the earlier steps. Take a holomorphic linearizing chart `e` at `x`
(`SymplecticGeometry.exists_equivariant_holomorphic_chart`) and write the flow `(g t)⁻¹ • p`
(`SymplecticGeometry.exists_mem_orbit_maximalIntegralCurve`), for large `t`, as
`h t • e.symm (v t)` with `v t` in the complex orbit normal space `S` at `x` and tending to `0`
(`SymplecticGeometry.exists_tendsto_eventually_inv_smul_eq_smul_chart_symm`, from
`SymplecticGeometry.exists_eventually_eq_expI_mul_smul_chart_symm`). For `t₀` large, `v t` is
the image of `v t₀` under the representation `ρ` of the identity component `Gc₀` of the
stabilizer of `x` on `S`
(`SymplecticGeometry.eventually_eq_mfderiv_inv_smul_apply_of_inv_smul_eq_smul_chart_symm`), so
`0` lies in the closure of the `Gc₀`-orbit of `v t₀`, and `v t₀ ≠ 0` since `x` is not in the orbit
of `p`. The linear criterion on `S`
(`IsComplexifiedAction.exists_mem_nonzeroPeriods_tendsto_sliceRepresentation_zero`)
gives a nonzero period `λ` of the identity component `H₀` of the stabilizer of `x` in `G` along
which `ρ (expI (t • λ)) (v t₀)` decreases in norm to `0`. In the chart, `C.expI (t • λ)` acts on
`e.symm w` as the linear map `exp (t • J x ∘ A_λ)` acts on `w`
(`SymplecticGeometry.expI_smul_chart_symm`), and that linear map is `ρ (expI (t • λ))`
(`SymplecticGeometry.IsComplexifiedAction.coe_sliceRepresentation_expI_apply`); since the norm
decreases, the curve stays in the chart, so `C.expI (t • λ) • e.symm (v t₀)` tends to
`e.symm 0 = x` (`SymplecticGeometry.tendsto_expI_smul_chart_symm`). A nonzero period of `H₀` is
one of `G`
(`TauCeti.Lie.EmbeddedLieSubgroupData.groupLieAlgebraMap_subtype_mem_nonzeroPeriods`).

## Main results

* `SymplecticGeometry.exists_mem_nonzeroPeriods_tendsto_expI_smul`: the local criterion.
* `SymplecticGeometry.exists_tendsto_eventually_inv_smul_eq_smul_chart_symm`: a curve
  `(g t)⁻¹ • p` tending to `x`, written for large `t` as `k t • e.symm (v t)` with `v t` in the
  complex orbit normal space, in the form that Step 4 takes.

## References

* [V. Georgoulas, J. W. Robbin and D. A. Salamon, *The moment-weight inequality and the
  Hilbert–Mumford criterion*][GeorgoulasRobbinSalamon2021], arXiv v2, proof of Theorem 12.5,
  Step 5.
-/

public section

open Filter Set Topology Manifold MulAction TauCeti TauCeti.Lie TauCeti.Manifold _root_.Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [T2Space G] [ConnectedSpace G]
  {EC : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
  {HC : Type*} [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC} [IC.Boundaryless]
  {Gc : Type*} [TopologicalSpace Gc] [ChartedSpace HC Gc] [Group Gc] [LieGroup IC ∞ Gc]
  [T2Space Gc]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [CompactSpace M]
  [T2Space M] [BoundarylessManifold I' M]
  [MulAction G M] [MulAction Gc M] [ContMDiffSMul I I' ∞ G M] [ContMDiffSMul IC I' ∞ Gc M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
  [IsContMDiffRiemannianBundle I' 1 E' (fun x : M ↦ TangentSpace I' x)]
  {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M}
  {C : LieComplexification I G IC Gc} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} {hB : B.Nondegenerate}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

omit [I.Boundaryless] [CompactSpace G] [ConnectedSpace G] [IC.Boundaryless] [I'.Boundaryless]
  [CompactSpace M] [T2Space M] [BoundarylessManifold I' M]
  [IsContMDiffRiemannianBundle I' 1 E' (fun x : M ↦ TangentSpace I' x)] in
/-- **The flow towards a zero of the moment map in slice coordinates.** Let the action of `Gc` be
a complexified action, let `-μ` be an equivariant moment map for `σ`, let the metric be
`g(u, w) = σ(u, J w)`, let `μ x = 0`, and let `e` be a linearizing chart at `x`. Let `g : ℝ → Gc`
be differentiable, with `(g t)⁻¹ • p` tending to `x`. Then there are curves `k : ℝ → Gc` and `v`
in the complex orbit normal space `S` at `x`, with `v` tending to `0`, such that for every large
enough `t` the curves `g`, `k` and `v` are differentiable at `t` and
`(g t)⁻¹ • p = k t • e.symm (v t)`. These are the hypotheses of
`SymplecticGeometry.eventually_eq_mfderiv_inv_smul_apply_of_inv_smul_eq_smul_chart_symm`. -/
theorem exists_tendsto_eventually_inv_smul_eq_smul_chart_symm (h : IsComplexifiedAction C J)
    (hμ : σ.IsEquivariantMomentMap fun x ↦ -μ x)
    (hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w)) {x : M} (hx : μ x = 0)
    (e : LinearizingChart G I' x) {g : ℝ → Gc} {p : M}
    (hgd : ∀ t, MDifferentiableAt 𝓘(ℝ) IC g t)
    (hgx : Tendsto (fun t ↦ (g t)⁻¹ • p) atTop (𝓝 x)) :
    ∃ (k : ℝ → Gc) (v : ℝ → complexOrbitNormal I G J x), Tendsto v atTop (𝓝 0) ∧
      ∀ᶠ t in atTop, MDifferentiableAt 𝓘(ℝ) IC g t ∧ MDifferentiableAt 𝓘(ℝ) IC k t ∧
        DifferentiableAt ℝ (fun t ↦ ((v t : TangentSpace I' x) : E')) t ∧
        ((v t : TangentSpace I' x) : E') ∈ complexOrbitNormal I G J x ∧
        (g t)⁻¹ • p = k t • e.chart.symm ((v t : TangentSpace I' x) : E') := by
  have : IsTopologicalGroup Gc := topologicalGroup_of_lieGroup IC ∞
  have : CompleteSpace EC := FiniteDimensional.completeSpace ℝ EC
  have hγd : ∀ᶠ t in atTop, MDifferentiableAt 𝓘(ℝ) I' (fun t ↦ (g t)⁻¹ • p) t :=
    Eventually.of_forall fun t ↦
      ((ContMDiffSMul.contMDiff_smul_const (I := IC) (I' := I') (n := ∞) p).mdifferentiableAt
        (by simp)).comp t ((contMDiff_inv IC ∞).mdifferentiableAt (by simp) |>.comp t (hgd t))
  obtain ⟨K, hKc⟩ : ∃ K : Submodule ℝ E,
      IsCompl ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule K :=
    Submodule.exists_isCompl _
  obtain ⟨α, β, v, -, -, hv, hd⟩ :=
    exists_eventually_eq_expI_mul_smul_chart_symm h hμ hg hx e hKc hgx hγd
  refine ⟨fun t ↦ C.expI ((α t : E) : GroupLieAlgebra I G) *
    C.toHom (mulInvariantExp (I := I) ((β t : E) : GroupLieAlgebra I G)), v, hv, ?_⟩
  filter_upwards [hd] with t ⟨hα, hβ, hvd, hγt⟩
  refine ⟨hgd t, ?_, (complexOrbitNormal I G J x).subtypeL.differentiableAt.comp t hvd,
    (v t).property, hγt⟩
  have hα' : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) (fun t ↦ (α t : E)) t :=
    mdifferentiableAt_iff_differentiableAt.2 (K.subtypeL.differentiableAt.comp t hα)
  have hβ' : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) (fun t ↦ (β t : E)) t :=
    mdifferentiableAt_iff_differentiableAt.2 (K.subtypeL.differentiableAt.comp t hβ)
  exact ((contMDiff_mul IC ∞).mdifferentiableAt (by simp)).comp t
    (((C.contMDiff_expI.mdifferentiableAt (by simp)).comp t hα').prodMk
      ((C.toHom.contMDiff_toFun.mdifferentiableAt (by simp)).comp t
        ((contMDiff_mulInvariantExp.mdifferentiableAt (by simp)).comp t hβ')))

/-- **The local criterion at a zero of the moment map.** Let a compact connected Lie group `G`
with complexification `C : LieComplexification I G IC Gc` act on a compact manifold `M` without
boundary, let the action of `Gc` be a complexified action for an integrable almost complex
structure `J` preserved by every `g • ·`, let `-μ` be an equivariant moment map for `σ`, let the
metric be `g(u, w) = σ(u, J w)`, let `B` be a symmetric nondegenerate form on the Lie algebra of
`G`, and let `x` be a zero of `μ` whose stabilizer preserves `σ`. If the negative gradient flow of
`‖μ‖² = momentNormSq μ (B.toDual hB).symm` from `p` tends to `x`, and `x` is not in the
`Gc`-orbit of `p`, then there are a point `y` of that orbit and a nonzero period `λ` of `G` with
`C.expI (t • λ) • y → x` as `t → ∞`.

This is Step 5 of the proof of Theorem 12.5 of [GeorgoulasRobbinSalamon2021]. -/
theorem exists_mem_nonzeroPeriods_tendsto_expI_smul (h : IsComplexifiedAction C J)
    (hμ : σ.IsEquivariantMomentMap fun x ↦ -μ x)
    (hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w)) (hBs : B.IsSymm)
    (hJi : J.IsIntegrable)
    (hJG : ∀ (g : G) (y : M) (v : TangentSpace I' y),
      mfderiv I' I' (fun z : M ↦ g • z) y (J y v) =
        J (g • y) (mfderiv I' I' (fun z : M ↦ g • z) y v))
    {p x : M}
    (hσG : ∀ g ∈ stabilizer G x, SmoothForm.mpullback (fun y : M ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hpx : Tendsto (maximalIntegralCurve (-mgradient I' (momentNormSq μ (B.toDual hB).symm)) p)
      atTop (𝓝 x))
    (hx : μ x = 0) (hxp : x ∉ orbit Gc p) :
    ∃ y ∈ orbit Gc p, ∃ l ∈ nonzeroPeriods I G,
      Tendsto (fun t : ℝ ↦ C.expI (t • l) • y) atTop (𝓝 x) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : IsTopologicalGroup Gc := topologicalGroup_of_lieGroup IC ∞
  have : CompleteSpace EC := FiniteDimensional.completeSpace ℝ EC
  set S := complexOrbitNormal I G J x
  set 𝔥 := (InfinitesimalAction.fundamental I G I' M).isotropy x
  -- The stabilizer of `x` is compact, so there is a holomorphic linearizing chart `e` at `x`.
  have hK : IsCompact (stabilizer G x : Set G) :=
    (isClosed_stabilizer (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := I') (n := ∞)
      (G := G) x).continuous).isCompact
  obtain ⟨e, hJ⟩ := exists_equivariant_holomorphic_chart I hJi hJG hK
  -- The flow is `(g t)⁻¹ • p`, and for large `t` it is `k t • e.symm (v t)`.
  obtain ⟨g, -, hgd, hγ, -⟩ := exists_mem_orbit_maximalIntegralCurve (hB := hB) h hμ hg hBs p
  rw [funext hγ] at hpx
  obtain ⟨k, v, hv, hd⟩ := exists_tendsto_eventually_inv_smul_eq_smul_chart_symm h hμ hg hx e
    (fun t ↦ hgd.mdifferentiableAt univ_mem) hpx
  have h4 := eventually_eq_mfderiv_inv_smul_apply_of_inv_smul_eq_smul_chart_symm h hμ hg hσG
    (fun g _ v ↦ hJG g x v) hx e hJ ((continuous_subtypeVal.tendsto 0).comp hv) hd
  -- A ball of `S` around `0` lies in the target of `e`.
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ w : S, ‖w‖ < r →
      ((w : TangentSpace I' x) : E') ∈ e.chart.target := by
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 ((continuous_subtypeVal.tendsto (0 : S))
      (e.chart.open_target.mem_nhds
      (by rw [ZeroMemClass.coe_zero]; exact e.zero_mem_target)))
    exact ⟨r, hr, fun w hw ↦ hsub (mem_ball_zero_iff.2 hw)⟩
  obtain ⟨t₀, ⟨-, -, -, -, ht₀⟩, h4t₀, hvt₀⟩ :=
    (hd.and (h4.and (hv.eventually (Metric.ball_mem_nhds 0 hr)))).exists
  set ρ := h.sliceRepresentation hμ hg hJi hJG hx hK hσG
  set y := e.chart.symm ((v t₀ : TangentSpace I' x) : E')
  have hy : y ∈ orbit Gc p :=
    mem_orbit_iff.2 ⟨(k t₀)⁻¹ * (g t₀)⁻¹, by rw [mul_smul, ht₀, inv_smul_smul]⟩
  have hv0 : v t₀ ≠ 0 := by
    rintro hv0
    have hyx : y = x :=
      (congrArg (fun w : S ↦ e.chart.symm ((w : TangentSpace I' x) : E')) hv0).trans
        (by rw [ZeroMemClass.coe_zero]; exact e.symm_zero)
    exact hxp (hyx ▸ hy)
  -- `v t` lies in the `Gc₀`-orbit of `v t₀`, and tends to `0`.
  have h0 : (0 : S) ∈ closure (range fun a ↦ ρ a (v t₀)) := by
    refine mem_closure_of_tendsto hv ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    obtain ⟨hk, -, hvt⟩ := h4t₀ t ht
    refine ⟨⟨_, inv_mem hk⟩, Subtype.ext ?_⟩
    rw [h.coe_sliceRepresentation_apply]
    exact hvt.symm
  obtain ⟨l, hl, hanti, htend⟩ :=
    h.exists_mem_nonzeroPeriods_tendsto_sliceRepresentation_zero hv0 h0
  let dH := EmbeddedLieSubgroupData.ambientConnectedComponentOfOneStabilizer I G I' x
  let _ := dH.chartedSpace
  let _ := dH.lieGroup
  let dK := EmbeddedLieSubgroupData.ambientConnectedComponentOfOneStabilizer IC Gc I' x
  let _ := dK.chartedSpace
  let _ := dK.lieGroup
  let H₀ := (stabilizer G x).ambientConnectedComponentOfOne
  let C₀ := h.stabilizerComplexification hμ hg hx
  let ι := H₀.subtype.groupLieAlgebraMap 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) H₀).toSubmodule) I
  let ξ : 𝔥 := ⟨ι l, dH.groupLieAlgebraMap_subtype_mem_isotropy_of_le (I' := I')
    (Subgroup.ambientConnectedComponentOfOne_le _) l⟩
  set T : E' →L[ℝ] E' := J.toEndomorphism x ∘L isotropyLinearization I' x ξ
  -- `ρ (expI (s • l))` is the linear map `exp (s • T)`.
  have hρ (s : ℝ) : ((ρ (C₀.expI (s • l)) (v t₀) : TangentSpace I' x) : E') =
      NormedSpace.exp (s • T) (v t₀ : TangentSpace I' x) := by
    have hT : (J.toEndomorphism x ∘L isotropyLinearization I' x (s • ξ) : E' →L[ℝ] E') = s • T := by
      ext w
      rw [map_smul]
      exact map_smul (J.toEndomorphism x) s (isotropyLinearization I' x ξ w)
    rw [← hT]
    exact h.coe_sliceRepresentation_expI_apply (s • l) (s • ξ) (by rw [map_smul]; rfl) (v t₀)
  -- Restate the conclusions of the linear criterion in terms of `ρ` and `C₀`.
  have hanti' : Antitone fun t : ℝ ↦ ‖ρ (C₀.expI (t • l)) (v t₀)‖ := hanti
  have htend' : Tendsto (fun t : ℝ ↦ ρ (C₀.expI (t • l)) (v t₀)) atTop (𝓝 0) := htend
  refine ⟨y, hy, ι l, dH.groupLieAlgebraMap_subtype_mem_nonzeroPeriods hl,
    tendsto_expI_smul_chart_symm h e hJ ξ (fun s hs ↦ ?_) ?_⟩
  · -- The norm decreases from `‖v t₀‖ < r`, so the curve stays in the ball.
    rw [← hρ]
    refine hball _ ((hanti' hs).trans_lt ?_)
    have hρ0 : ρ (C₀.expI ((0 : ℝ) • l)) (v t₀) = v t₀ :=
      Subtype.ext (by rw [hρ, zero_smul, NormedSpace.exp_zero]; exact one_apply_eq_self _)
    beta_reduce
    rw [hρ0]
    exact mem_ball_zero_iff.1 hvt₀
  · exact ((continuous_subtypeVal.tendsto 0).comp htend').congr hρ

end SymplecticGeometry

end
