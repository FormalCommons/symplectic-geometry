/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MarkTerm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Basic
import SymplecticGeometry.Analysis.Calculus.FDeriv.ContinuousLinearMap
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.FirstOrder
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Following
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The derivative of the moving term at a point of the segment along a variation

Let `v` be a variation of a thickened Floer trajectory `x`, `w` unfoldings of the charts at the
points `x.b α`, and `α` a datum. At a point `z` of the normalization of the segment of `α`, and for
a path `γ` in `M` differentiable at `0`, compare two families of maps `T_z → T_{γ τ} M`:

* the moving term `x.movingPullback w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ))
  z (γ τ)` ([Pardon2016], §10 and Appendix C), in which the extra marks follow the map;
* the regular term: the frozen pullback of the perturbation of `v.e τ α` along the fixed
  isomorphism `x.φ α`, for the constant map with value `γ τ`, plus the mark term
  `x.markTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z (γ τ)`, which moves
  the marks to first order only.

Both are read as maps `ℂ →L[ℝ] E` through the trivialization of the tangent bundle of `M` at
`γ 0`. The results:

* `Floer.ThickenedTrajectory.Variation.movingPullback_zero_eq`: at `τ = 0` the two families agree,
  since the moving term is the frozen one at `x` (`ThickenedTrajectory.movingPullback_self`) and
  the mark term vanishes there (`ThickenedTrajectory.markTerm_self`);
* `Floer.ThickenedTrajectory.Variation.hasDerivAt_markTerm`: the reading of the mark term has at
  `0` the derivative `CurveChart.pullbackIsoDeriv` at `γ 0` on the velocity of the motion of the
  marks, after the differential of `x.φ α`;
* `Floer.ThickenedTrajectory.Variation.hasDerivAt_movingPullback_sub_of_const`, for a fixed vector
  `f` of the obstruction space, and
  `Floer.ThickenedTrajectory.Variation.hasDerivAt_movingPullback_sub`, along `v.e τ α`: the reading
  of the difference of the two families has derivative zero at `0`. With the first point, the
  difference is `o(τ)`, so after any family of linear maps continuous at `0`, such as an
  antilinear part or the reading on a cylinder, the two families still have the same derivative
  at `0` whenever one of them has one.

For a fixed vector, near `τ = 0` the pair of `v.u τ` and of the simplex coordinate of
`v.flowLine τ` follows the marks (`Variation.eventually_followsMarks`), and the moving term is
`G (y τ) (γ τ)` (`ThickenedTrajectory.movingPullback_eq_comp_of_followsMarks`), where `y τ` is the
image in the fibre of the followed marks and `G p q` the pullback along the arrow of the
unfolding at `p`, for the constant map with value `q`, after the differential of `x.φ α`. The
frozen term is `G` at the centre (`ThickenedTrajectory.pullback_eq_comp_iso_center`). The map `G`
is smooth jointly, read in the trivialization
(`CurveChart.contMDiffOn_continuousLinearMapAt_comp_pullback_iso`), and `y` has velocity the
derivative of `τ ↦ x.markDirection α (v.u τ) (x.domain.simplexCoord (v.flowLine τ))` at `0`
(`Variation.exists_hasMFDerivAt_mapPosition_followedMarks`, `Variation.hasMFDerivAt_markDirection`).
So the moving and the frozen terms differ, to first order, by the partial derivative of `G` in
the position (`MDifferentiableAt.hasMFDerivAt_comp_prodMk`), which is
`CurveChart.pullbackIsoDeriv` on that velocity. The mark term is the derivative
`CurveChart.pullbackIsoDeriv` at `γ τ`, which is continuous in `γ τ`
(`CurveChart.contMDiffOn_continuousLinearMapAt_comp_pullbackIsoDeriv`), applied to a direction
that vanishes at `0`; so its derivative at `0` is the same
(`HasFDerivWithinAt.clm_apply_of_eq_zero`). Along `v.e τ α`, the three terms are linear in the
vector, and their difference vanishes at `0`
(`ContinuousAt.hasDerivAt_linearMap_apply_of_eq_zero`).

The proof adapts
`SymplecticGeometry.StableMap.ThickenedMap.hasDerivAt_sectionInChart_movingPullback`
and its private step `sectionDeriv_movingPullback_const`, in
`SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.MovingPullback.Deriv`, from a
smooth family of maps on the normalization of a stable map, with the antilinear part taken and
the target point `u t z`, to a variation of a thickened trajectory, with no antilinear part, any
path `γ` of target points, and the mark term at `γ τ` in place of a fixed one.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open AlgebraicTopology HomotopyGroup Set TauCeti TauCeti.NodalGluing Filter
open scoped Manifold Topology TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

variable [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {harea : ∀ y a, area (hurewiczIntHom M y 1 a) =
    sphereIntegralHom y (SmoothForm.isSmoothForm_of_leInfty ω 1)
      ((SmoothForm.isClosed_def ω).1 hω.isClosed) a}
  {chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q h 𝔰 A}

namespace Variation

variable (v : x.Variation) (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)) (α : A)

/-- **At `τ = 0` the moving term is the regular one.** Along a variation, at `τ = 0`, the moving
term of a vector `f` at `z` for a target point `y` is the frozen pullback along `x.φ α`, for the
constant map with value `y`, plus the mark term, which vanishes there. -/
theorem movingPullback_zero_eq (f : α.val.2.E)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) :
    LinearMap.toContinuousLinearMap
        (x.movingPullback w α f (v.u 0) (x.domain.simplexCoord (v.flowLine 0)) z y) =
      LinearMap.toContinuousLinearMap
          (α.val.2.chart.pullback (α.val.2.perturbation f).val (x.φ α) (fun _ ↦ y) z) +
        x.markTerm w α f (v.u 0) (x.domain.simplexCoord (v.flowLine 0)) z y := by
  rw [v.u_zero, v.flowLine_zero, movingPullback_self, markTerm_self, add_zero]

/-- **The derivative of the mark term along a variation.** Let `γ` be a path in `M`
differentiable at `0`. At a point `z` of the normalization of the segment of `α`, read through
the trivialization of the tangent bundle of `M` at `γ 0`, the mark term of `f` along `v` at `z`
for the target point `γ τ` has, at `τ = 0`, the derivative obtained by applying
`CurveChart.pullbackIsoDeriv` at `x.φ α z` and `γ 0` to the derivative at `0` of the motion of
the marks `τ ↦ x.markDirection α (v.u τ) (x.domain.simplexCoord (v.flowLine τ))`, composed with
the differential of `x.φ α` at `z`. The motion of the marks vanishes at `0`, so the motion of
`γ τ` does not enter. -/
theorem hasDerivAt_markTerm (f : α.val.2.E) {γ : ℝ → M} (hγ : MDifferentiableAt 𝓘(ℝ) I γ 0)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    HasDerivAt (fun τ ↦
      ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ τ) ∘L
          x.markTerm w α f (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z (γ τ) :
        ℂ →L[ℝ] E))
      ((α.val.2.chart.pullbackIsoDeriv (α.val.2.perturbation f).val (w α) (x.φ α z) (γ 0)
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.2.r → ℂ)
            (fun τ ↦ x.markDirection α (v.u τ) (x.domain.simplexCoord (v.flowLine τ))) 0 1)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z) : ℂ →L[ℝ] E) 0 := by
  set T : ∀ q : M, TangentSpace I q →L[ℝ] E :=
    fun q ↦ (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ q
  set η := (α.val.2.perturbation f).val
  have hη :=
    α.val.2.chart.perturbationForms_le_smoothRelativeForms (α.val.2.perturbation f).property
  set dφ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z
  set m : ℝ → Fin α.val.2.r → ℂ :=
    fun τ ↦ x.markDirection α (v.u τ) (x.domain.simplexCoord (v.flowLine τ))
  -- The mark term is a family `K τ` of linear maps, continuous at `0`, applied to `m τ`.
  let K : ℝ → (Fin α.val.2.r → ℂ) →L[ℝ] ℂ →L[ℝ] E := fun τ ↦
    (ContinuousLinearMap.compL ℝ ℂ ℂ E).flip (dφ : ℂ →L[ℝ] ℂ) ∘L
      ContinuousLinearMap.compL ℝ ℂ E E (T (γ τ)) ∘L
        α.val.2.chart.pullbackIsoDeriv η (w α) (x.φ α z) (γ τ)
  have hk : (fun τ ↦ (T (γ τ) ∘L
      x.markTerm w α f (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z (γ τ) : ℂ →L[ℝ] E)) =
        fun τ ↦ K τ (m τ) := funext fun τ ↦ by
    rw [markTerm_def]
    -- Both sides are `T (γ τ)` after the derivative in the marks on `m τ`, after `dφ`.
    rfl
  have hK : ContinuousAt K 0 := by
    have hQ := ((α.val.2.chart.contMDiffOn_continuousLinearMapAt_comp_pullbackIsoDeriv (w α) hη
      (x.φ α z) (γ 0)).contMDiffAt ((chartAt E (γ 0)).open_source.mem_nhds
        (mem_chart_source E (γ 0)))).continuousAt.comp hγ.continuousAt
    exact continuousAt_const.clm_comp hQ
  have hm0 : m 0 = 0 := by
    simp only [m, v.u_zero, v.flowLine_zero, markDirection_self]
  have hmd := v.hasMFDerivAt_markDirection α
  have h3 : HasFDerivAt (fun τ ↦ K τ (m τ)) ((K 0).comp (mfderiv 𝓘(ℝ)
      𝓘(ℝ, Fin α.val.2.r → ℂ) m 0)) 0 := by
    rw [hmd.mfderiv]
    exact hasFDerivWithinAt_univ.1 ((hasMFDerivAt_iff_hasFDerivAt.1
      hmd).hasFDerivWithinAt.clm_apply_of_eq_zero hK.continuousWithinAt hm0)
  rw [hk]
  refine h3.hasDerivAt.congr_deriv ?_
  -- At `γ 0`, the trivialization at `γ 0` is the identity.
  ext u
  exact Manifold.continuousLinearMapAt_trivializationAt_self (γ 0) _

/-- The followed marks of a variation, carried to the fibre, as a path in the open set of the
unfolding that starts at its centre, differentiable at `0` with the velocity of the motion of the
marks. -/
private theorem exists_followedMarks_mem_unfolding :
    ∃ y : ℝ → (w α).U, y 0 = ⟨_, (w α).center_mem⟩ ∧
      MDifferentiableAt 𝓘(ℝ) (ModelWithCorners.pi fun _ : Fin α.val.2.r ↦ 𝓘(ℝ, ℂ)) y 0 ∧
      mfderiv 𝓘(ℝ) (ModelWithCorners.pi fun _ : Fin α.val.2.r ↦ 𝓘(ℝ, ℂ)) y 0 1 =
        mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.2.r → ℂ)
          (fun τ ↦ x.markDirection α (v.u τ) (x.domain.simplexCoord (v.flowLine τ))) 0 1 ∧
      ∀ᶠ τ in 𝓝 0, ∀ hf : x.FollowsMarks w α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)),
        y τ = ⟨_, mapPosition_followedMarks_mem hf⟩ := by
  classical
  obtain ⟨ζ, hζ0, hζf, hζs, hζd⟩ := v.exists_hasMFDerivAt_mapPosition_followedMarks w α
  set Y : ℝ → Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i :=
    fun τ ↦ (x.φ α).mapPosition (ζ τ)
  have hY0 : Y 0 = (α.val.2.chart.fibre (x.b α)).marking.point ∘ Sum.inr := by
    simp only [Y, hζ0]
    exact AuxiliaryIso.mapPosition_point_comp_inr _
  have hYU : ∀ᶠ τ in 𝓝 0, Y τ ∈ (w α).U :=
    hζs.self_of_nhds.continuousAt.preimage_mem_nhds
      ((w α).U.isOpen.mem_nhds (hY0 ▸ (w α).center_mem))
  let y : ℝ → (w α).U := fun τ ↦ if h : Y τ ∈ (w α).U then ⟨_, h⟩ else ⟨_, (w α).center_mem⟩
  have hyY : (Subtype.val ∘ y) =ᶠ[𝓝 0] Y := by
    filter_upwards [hYU] with τ hτ
    simp only [Function.comp_apply, y, hτ, dite_true]
  have hYd := hζd.congr_of_eventuallyEq hyY
  refine ⟨y, Subtype.ext (by simp only [y, hYU.self_of_nhds, dite_true]; exact hY0),
    TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff.1 hYd.mdifferentiableAt, ?_, ?_⟩
  · rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply, hYd.mfderiv]
    -- The tangent spaces at `(Subtype.val ∘ y) 0` and at `Y 0` are the same space.
    rfl
  · filter_upwards [hζf, hyY] with τ hft hyt hf
    exact Subtype.ext (hyt.trans (congrArg (x.φ α).mapPosition (hft hf).symm))

/-- **The moving term and the regular term have the same derivative, for a fixed vector.** Let
`γ` be a path in `M` differentiable at `0`, and `f` a vector of the obstruction space of `α`. At a
point `z` of the normalization of the segment of `α`, read through the trivialization of the
tangent bundle of `M` at `γ 0`, the moving term of `f` along `v`, at `z` for the target point
`γ τ`, minus the frozen pullback of `f` along `x.φ α` for the constant map with value `γ τ` and
the mark term of `f` along `v` at `z` for `γ τ`, has derivative zero at `τ = 0`. -/
theorem hasDerivAt_movingPullback_sub_of_const (f : α.val.2.E) {γ : ℝ → M}
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ 0)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    HasDerivAt (fun τ ↦
      ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ τ) ∘L
          LinearMap.toContinuousLinearMap
            (x.movingPullback w α f (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z (γ τ)) :
        ℂ →L[ℝ] E) -
      (((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ τ) ∘L
          LinearMap.toContinuousLinearMap
            (α.val.2.chart.pullback (α.val.2.perturbation f).val (x.φ α) (fun _ ↦ γ τ) z) :
          ℂ →L[ℝ] E) +
        ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ τ) ∘L
          x.markTerm w α f (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z (γ τ) :
          ℂ →L[ℝ] E))) 0 0 := by
  set T : ∀ q : M, TangentSpace I q →L[ℝ] E :=
    fun q ↦ (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ q
  set η := (α.val.2.perturbation f).val
  have hη :=
    α.val.2.chart.perturbationForms_le_smoothRelativeForms (α.val.2.perturbation f).property
  set dφ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z
  -- The image in the fibre of the followed marks, as a point of the open set of the unfolding.
  obtain ⟨y, hy0, hy, hyv, hyf⟩ := exists_followedMarks_mem_unfolding v w α
  -- The pullback through the unfolding at a position `p` and a target point `q`, read in the
  -- trivialization at `γ 0`.
  let G : (w α).U → ∀ q : M, ℂ →L[ℝ] TangentSpace I q := fun p q ↦
    LinearMap.toContinuousLinearMap
      (α.val.2.chart.pullback η ((w α).iso p) (fun _ ↦ q) (x.φ α z) ∘ₗ
        (dφ : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) (x.φ α z)))
  let Φ : (w α).U × M → ℂ →L[ℝ] E := fun p ↦ T p.2 ∘L G p.1 p.2
  have hΦ : MDifferentiableAt ((ModelWithCorners.pi fun _ : Fin α.val.2.r ↦ 𝓘(ℝ, ℂ)).prod I)
      𝓘(ℝ, ℂ →L[ℝ] E) Φ (y 0, γ 0) := by
    by_cases hz : x.φ α z ∈ flagPointSet (α.val.2.chart.fibre (x.b α)).data
    · refine (mdifferentiableAt_const (c := (0 : ℂ →L[ℝ] E))).congr_of_eventuallyEq
        (.of_forall fun p ↦ ?_)
      have h := α.val.2.chart.pullback_eq_zero_of_mem η ((w α).iso p.1) (fun _ ↦ p.2)
        (z := x.φ α z) ((AuxiliaryIso.apply_mem_flagPointSet_iff _ _).mpr hz)
      have hG0 : G p.1 p.2 = 0 := by
        refine ContinuousLinearMap.ext fun u ↦ ?_
        simp only [G, LinearMap.coe_toContinuousLinearMap', h]
        -- The zero map into `T_q M` is the zero map into `E`.
        rfl
      simp only [Φ, hG0, ContinuousLinearMap.comp_zero]
    have h := ((α.val.2.chart.contMDiffOn_continuousLinearMapAt_comp_pullback_iso hη (w α) hz
      (γ 0)).clm_comp (contMDiffOn_const (M' := ℂ →L[ℝ] ℂ) (c := dφ))).congr fun p _ ↦ by
        ext u
        -- Both sides are the trivialization of the pullback of `dφ u`.
        rfl
    exact (h.contMDiffAt (prod_mem_nhds Filter.univ_mem ((chartAt E (γ 0)).open_source.mem_nhds
      (mem_chart_source E (γ 0))))).mdifferentiableAt (by simp)
  -- The moving term and the frozen term, read in the trivialization.
  have hm : ∀ᶠ τ in 𝓝 0, T (γ τ) ∘L LinearMap.toContinuousLinearMap
      (x.movingPullback w α f (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z (γ τ)) =
        Φ (y τ, γ τ) := by
    filter_upwards [v.eventually_followsMarks w α, hyf] with τ ht hyt
    rw [hyt ht, movingPullback_eq_comp_of_followsMarks f ht]
    -- The two sides are the body of `Φ` at `y τ`.
    rfl
  have hfr : ∀ τ, T (γ τ) ∘L LinearMap.toContinuousLinearMap
      (α.val.2.chart.pullback η (x.φ α) (fun _ ↦ γ τ) z) = Φ (y 0, γ τ) := fun τ ↦ by
    rw [hy0, x.pullback_eq_comp_iso_center w α f]
    -- The two sides are the body of `Φ` at the centre.
    rfl
  -- The moving and the frozen terms, through `Φ`.
  have h1 := hasMFDerivAt_iff_hasFDerivAt.1 (hΦ.hasMFDerivAt_comp_prodMk hy.hasMFDerivAt
    hγ.hasMFDerivAt)
  have h2 := hasMFDerivAt_iff_hasFDerivAt.1 (hΦ.hasMFDerivAt_comp_prodMk (f := fun _ ↦ y 0)
    (hasMFDerivAt_const (y 0) 0) hγ.hasMFDerivAt)
  -- The partial derivative of `Φ` in the position at the centre is the derivative in the marks,
  -- after `dφ`; stated for every point that is the centre, since `y 0` enters the types of the
  -- differentials.
  let Λ : (ℂ →L[ℝ] E) →L[ℝ] ℂ →L[ℝ] E := (ContinuousLinearMap.compL ℝ ℂ ℂ E).flip (dφ : ℂ →L[ℝ] ℂ)
  have key : ∀ c' : (w α).U, c' = ⟨_, (w α).center_mem⟩ → ∀ u,
      mfderiv (M' := ℂ →L[ℝ] E) (ModelWithCorners.pi fun _ : Fin α.val.2.r ↦ 𝓘(ℝ, ℂ))
        𝓘(ℝ, ℂ →L[ℝ] E) (fun p ↦ Φ (p, γ 0)) c' u =
          Λ (α.val.2.chart.pullbackIsoDeriv η (w α) (x.φ α z) (γ 0) u) := by
    rintro _ rfl u
    have hP := ((α.val.2.chart.contMDiff_pullback_iso hη (w α) (x.φ α z) (γ 0)).mdifferentiableAt
      (x := ⟨_, (w α).center_mem⟩) (by simp)).hasMFDerivAt
    have hΦΛ : (fun p ↦ Φ (p, γ 0)) = fun p : (w α).U ↦ Λ (LinearMap.toContinuousLinearMap
        (α.val.2.chart.pullback η ((w α).iso p) (fun _ ↦ γ 0) (x.φ α z) :
          ℂ →ₗ[ℝ] TangentSpace I (γ 0))) := by
      funext p
      ext u
      exact Manifold.continuousLinearMapAt_trivializationAt_self (γ 0) _
    rw [hΦΛ]
    exact (congrArg (fun L ↦ L u) (Λ.hasMFDerivAt.comp _ hP).mfderiv).trans
      (congrArg Λ (congrArg (fun L ↦ L u) (CurveChart.pullbackIsoDeriv_def ..).symm))
  have ha : mfderiv (M' := ℂ →L[ℝ] E) (ModelWithCorners.pi fun _ : Fin α.val.2.r ↦ 𝓘(ℝ, ℂ))
      𝓘(ℝ, ℂ →L[ℝ] E) (fun p ↦ Φ (p, γ 0)) (y 0)
        (mfderiv 𝓘(ℝ) (ModelWithCorners.pi fun _ : Fin α.val.2.r ↦ 𝓘(ℝ, ℂ)) y 0 1) =
      Λ (α.val.2.chart.pullbackIsoDeriv η (w α) (x.φ α z) (γ 0)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.2.r → ℂ)
          (fun τ ↦ x.markDirection α (v.u τ) (x.domain.simplexCoord (v.flowLine τ))) 0 1)) :=
    (key _ hy0 _).trans
      (congrArg (fun u ↦ Λ (α.val.2.chart.pullbackIsoDeriv η (w α) (x.φ α z) (γ 0) u)) hyv)
  -- The three derivatives, as vectors of `ℂ →L[ℝ] E`; the derivatives of `h1` and `h2` are
  -- typed by tangent spaces, whose instances differ from those of `ℂ →L[ℝ] E`.
  have h1' : HasFDerivAt (𝕜 := ℝ) (F := ℂ →L[ℝ] E) (fun τ ↦ Φ (y τ, γ τ)) _ 0 := h1
  have h2' : HasFDerivAt (𝕜 := ℝ) (F := ℂ →L[ℝ] E) (fun τ ↦ Φ (y 0, γ τ)) _ 0 := h2
  have d1 : HasDerivAt (fun τ ↦ Φ (y τ, γ τ))
      (mfderiv (M' := ℂ →L[ℝ] E) (ModelWithCorners.pi fun _ : Fin α.val.2.r ↦ 𝓘(ℝ, ℂ))
          𝓘(ℝ, ℂ →L[ℝ] E) (fun p ↦ Φ (p, γ 0)) (y 0)
          (mfderiv 𝓘(ℝ) (ModelWithCorners.pi fun _ : Fin α.val.2.r ↦ 𝓘(ℝ, ℂ)) y 0 1) +
        mfderiv (M' := ℂ →L[ℝ] E) I 𝓘(ℝ, ℂ →L[ℝ] E) (fun q ↦ Φ (y 0, q)) (γ 0)
          (mfderiv 𝓘(ℝ) I γ 0 1)) 0 :=
    h1'.hasDerivAt
  have d2 : HasDerivAt (fun τ ↦ Φ (y 0, γ τ))
      (mfderiv (M' := ℂ →L[ℝ] E) I 𝓘(ℝ, ℂ →L[ℝ] E) (fun q ↦ Φ (y 0, q)) (γ 0)
        (mfderiv 𝓘(ℝ) I γ 0 1)) 0 :=
    h2'.hasDerivAt.congr_deriv (by
      -- The derivative of the constant position is zero.
      change mfderiv (M' := ℂ →L[ℝ] E) (ModelWithCorners.pi fun _ : Fin α.val.2.r ↦ 𝓘(ℝ, ℂ))
          𝓘(ℝ, ℂ →L[ℝ] E) (fun p ↦ Φ (p, γ 0)) (y 0) 0 + _ = _
      rw [map_zero, zero_add]
      exact ContinuousLinearMap.comp_apply _ _ _)
  refine ((d1.sub (d2.add (v.hasDerivAt_markTerm w α f hγ z))).congr_deriv
    ?_).congr_of_eventuallyEq ?_
  · rw [ha]
    exact sub_eq_zero.2 (add_comm _ _)
  · filter_upwards [hm] with τ hτ
    exact congrArg₂ (fun a b ↦ a - b) hτ (congrArg₂ (fun a b ↦ a + b) (hfr τ) rfl)

/-- **The moving term and the regular term have the same derivative** along a variation. Let `γ`
be a path in `M` differentiable at `0`. At a point `z` of the normalization of the segment of a
datum `α`, read through the trivialization of the tangent bundle of `M` at `γ 0`, the moving term
of `v.e τ α` along `v`, at `z` for the target point `γ τ`, minus the frozen pullback of `v.e τ α`
along `x.φ α` for the constant map with value `γ τ` and the mark term of `v.e τ α` along `v` at
`z` for `γ τ`, has derivative zero at `τ = 0`. The difference vanishes at `τ = 0`
(`Variation.movingPullback_zero_eq`). -/
theorem hasDerivAt_movingPullback_sub {γ : ℝ → M} (hγ : MDifferentiableAt 𝓘(ℝ) I γ 0)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    HasDerivAt (fun τ ↦
      ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ τ) ∘L
          LinearMap.toContinuousLinearMap (x.movingPullback w α (v.e τ α) (v.u τ)
            (x.domain.simplexCoord (v.flowLine τ)) z (γ τ)) :
        ℂ →L[ℝ] E) -
      (((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ τ) ∘L
          LinearMap.toContinuousLinearMap (α.val.2.chart.pullback
            (α.val.2.perturbation (v.e τ α)).val (x.φ α) (fun _ ↦ γ τ) z) :
          ℂ →L[ℝ] E) +
        ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ τ) ∘L
          x.markTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z (γ τ) :
          ℂ →L[ℝ] E))) 0 0 := by
  set T : ∀ q : M, TangentSpace I q →L[ℝ] E :=
    fun q ↦ (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ q
  -- The readings of the three terms at time `τ`, as linear maps of the vector; their linearity
  -- is checked on each tangent vector, through the linearity of `T (γ τ)`.
  let Lm : ℝ → α.val.2.E →ₗ[ℝ] ℂ →L[ℝ] E := fun τ ↦
    { toFun := fun f ↦ T (γ τ) ∘L LinearMap.toContinuousLinearMap
        (x.movingPullback w α f (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z (γ τ))
      map_add' := fun f f' ↦ ContinuousLinearMap.ext fun u ↦ by
        rw [movingPullback_add]
        exact map_add (T (γ τ)) _ _
      map_smul' := fun a f ↦ ContinuousLinearMap.ext fun u ↦ by
        rw [movingPullback_smul]
        exact map_smul (T (γ τ)) a _ }
  let Lf : ℝ → α.val.2.E →ₗ[ℝ] ℂ →L[ℝ] E := fun τ ↦
    { toFun := fun f ↦ T (γ τ) ∘L LinearMap.toContinuousLinearMap
        (α.val.2.chart.pullback (α.val.2.perturbation f).val (x.φ α) (fun _ ↦ γ τ) z)
      map_add' := fun f f' ↦ ContinuousLinearMap.ext fun u ↦ by
        rw [map_add, Submodule.coe_add, CurveChart.pullback_add]
        exact map_add (T (γ τ)) _ _
      map_smul' := fun a f ↦ ContinuousLinearMap.ext fun u ↦ by
        rw [map_smul, Submodule.coe_smul, CurveChart.pullback_smul]
        exact map_smul (T (γ τ)) a _ }
  let Lk : ℝ → α.val.2.E →ₗ[ℝ] ℂ →L[ℝ] E := fun τ ↦
    { toFun := fun f ↦ T (γ τ) ∘L
        x.markTerm w α f (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z (γ τ)
      map_add' := fun f f' ↦ ContinuousLinearMap.ext fun u ↦ by
        rw [markTerm_add]
        exact map_add (T (γ τ)) _ _
      map_smul' := fun a f ↦ ContinuousLinearMap.ext fun u ↦ by
        rw [markTerm_smul]
        exact map_smul (T (γ τ)) a _ }
  have hL0 : Lm 0 - (Lf 0 + Lk 0) = 0 := by
    ext f u
    have h := congrArg (fun L ↦ T (γ 0) (L u)) (v.movingPullback_zero_eq w α f z (γ 0))
    exact sub_eq_zero.2 (h.trans (map_add _ _ _))
  exact ContinuousAt.hasDerivAt_linearMap_apply_of_eq_zero (L := fun τ ↦ Lm τ - (Lf τ + Lk τ))
    (fun f ↦ v.hasDerivAt_movingPullback_sub_of_const w α f hγ z) hL0
    ((continuous_apply α).comp v.contDiff_e.continuous).continuousAt

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
