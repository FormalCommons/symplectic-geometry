/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MarkTerm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.FirstOrder
import SymplecticGeometry.Analysis.Calculus.FDeriv.ContinuousLinearMap
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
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
  `0` the derivative given by the mark term in a direction (`ThickenedTrajectory.markTermIn`) at
  `γ 0`, in the direction of the velocity of the motion of the marks;
* `Floer.ThickenedTrajectory.Variation.hasDerivAt_markTerm_e`, along `v.e τ α`: the reading of
  the mark term vanishes at `0`, and its derivative there is the mark term of `x.e α` in the
  direction of the velocity of the marks (`ThickenedTrajectory.markTermIn`);
* `Floer.ThickenedTrajectory.Variation.hasDerivAt_movingPullback_sub_of_const`, for a fixed vector
  `f` of the obstruction space: the reading of the difference of the two families has derivative
  zero at `0`;
* `Floer.ThickenedTrajectory.Variation.hasDerivAt_movingPullback_sub`, along `v.e τ α`: the moving
  term minus the sum of the frozen and the mark terms, composed with a fixed linear map
  `C : F →L[ℝ] ℂ` (the identity on a sphere, the differential of the coordinates on a cylinder)
  and read in the trivialization, vanishes at `0` and has derivative zero there. So the
  difference is `o(τ)`, and after any family of linear maps continuous at `0`, such as an
  antilinear part, the two families still have the same derivative at `0` whenever one of them
  has one.

For a fixed vector, near `τ = 0` the pair of `v.u τ` and of the simplex coordinate of
`v.flowLine τ` follows the marks (`Variation.eventually_followsMarks`), and the moving term is
`G (y τ) (γ τ)`, where `y τ` is the image in the fibre of the followed marks, as a path in the
open set of the unfolding (`CurveChart.Unfolding.exists_hasMFDerivAt_movingPullback_eq_comp`),
and `G p q` the pullback along the arrow of the unfolding at `p`, for the constant map with
value `q`, after the differential of `x.φ α`. The frozen term is `G` at the centre
(`CurveChart.Unfolding.pullback_eq_comp_iso_center`). The map `G` is smooth jointly, read in the
trivialization (`CurveChart.contMDiffOn_continuousLinearMapAt_comp_pullback_iso`), and `y` has
velocity the derivative of `τ ↦ x.markDirection α (v.u τ) (x.domain.simplexCoord (v.flowLine τ))`
at `0`
(`Variation.exists_hasMFDerivAt_mapPosition_followedMarks`, `Variation.hasMFDerivAt_markDirection`).
So the moving and the frozen terms differ, to first order, by the partial derivative of `G` in
the position (`MDifferentiableAt.hasMFDerivAt_comp_prodMk`), which is
`CurveChart.pullbackIsoDeriv` on that velocity (`CurveChart.hasMFDerivAt_pullback_iso`). The
mark term is the derivative `CurveChart.pullbackIsoDeriv` at `γ τ`, which is continuous in `γ τ`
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
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}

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
for the target point `γ τ` has, at `τ = 0`, the derivative given by the mark term of `f` in a
direction (`ThickenedTrajectory.markTermIn`) at `z` and `γ 0`, in the direction of the derivative
at `0` of the motion of the marks
`τ ↦ x.markDirection α (v.u τ) (x.domain.simplexCoord (v.flowLine τ))`. The motion of the marks
vanishes at `0`, so the motion of `γ τ` does not enter. -/
theorem hasDerivAt_markTerm (f : α.val.2.E) {γ : ℝ → M} (hγ : MDifferentiableAt 𝓘(ℝ) I γ 0)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    HasDerivAt (fun τ ↦
      ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ τ) ∘L
          x.markTerm w α f (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z (γ τ) :
        ℂ →L[ℝ] E))
      (x.markTermIn w α f z (γ 0) (mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.2.r → ℂ)
        (fun τ ↦ x.markDirection α (v.u τ) (x.domain.simplexCoord (v.flowLine τ))) 0 1) :
          ℂ →L[ℝ] E) 0 := by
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
  refine h3.hasDerivAt.congr_deriv (Eq.trans ?_ (x.markTermIn_apply w α f z (γ 0) _).symm)
  -- At `γ 0`, the trivialization at `γ 0` is the identity.
  ext u
  exact Manifold.continuousLinearMapAt_trivializationAt_self (γ 0) _

/-- **The derivative of the mark term along the vectors of a variation.** Let `γ` be a path in
`M` differentiable at `0`. At a point `z` of the normalization of the segment of `α`, read through
the trivialization of the tangent bundle of `M` at `γ 0`, the mark term of `v.e τ α` along `v` at
`z` for the target point `γ τ` vanishes at `τ = 0`, and has there the derivative given by the mark
term of `x.e α` in a direction (`ThickenedTrajectory.markTermIn`) at `γ 0`, in the direction of
the velocity at `0` of the motion of the extra marks of `α`
(`Variation.hasMFDerivAt_markDirection`). The mark term is linear in the vector and vanishes at
`τ = 0`, so the motion of `v.e τ α` does not enter. -/
theorem hasDerivAt_markTerm_e {γ : ℝ → M} (hγ : MDifferentiableAt 𝓘(ℝ) I γ 0)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    HasDerivAt (fun τ ↦
      ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ τ) ∘L
          x.markTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z (γ τ) :
        ℂ →L[ℝ] E))
      (x.markTermIn w α (x.e α) z (γ 0) (ContinuousLinearMap.pi (fun j ↦
        x.markDirectionL α j ∘L fderiv ℝ (v.displacement (x.extraMarkPoint α j)) 0) 1) :
          ℂ →L[ℝ] E) 0 ∧
    ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0) ∘L
        x.markTerm w α (v.e 0 α) (v.u 0) (x.domain.simplexCoord (v.flowLine 0)) z (γ 0) :
      ℂ →L[ℝ] E) = 0 := by
  set T : ∀ q : M, TangentSpace I q →L[ℝ] E :=
    fun q ↦ (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ q
  have hm0 (f : α.val.2.E) :
      x.markTerm w α f (v.u 0) (x.domain.simplexCoord (v.flowLine 0)) z (γ 0) = 0 := by
    rw [v.u_zero, v.flowLine_zero, markTerm_self]
  -- The reading of the mark term at a time `τ`, as a linear map of the vector.
  let L : ℝ → α.val.2.E →ₗ[ℝ] ℂ →L[ℝ] E := fun τ ↦
    (ContinuousLinearMap.compL ℝ ℂ E E (T (γ τ))).toLinearMap ∘ₗ
      x.markTermLinearMap w α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z (γ τ)
  -- `L τ f` is `T (γ τ)` after `markTermLinearMap` at `f`, which `simp` does not see through
  -- the tangent spaces.
  have hL (τ : ℝ) (f : α.val.2.E) : L τ f =
      T (γ τ) ∘L x.markTerm w α f (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z (γ τ) :=
    congrArg (fun g ↦ T (γ τ) ∘L g) (x.markTermLinearMap_apply w α _ _ z _ f)
  have hL0 : L 0 = 0 := by
    ext f : 1
    rw [hL, hm0]
    exact ContinuousLinearMap.comp_zero _
  have hd := ContinuousAt.hasDerivAt_linearMap_apply_of_eq_zero (L := L)
    (fun f ↦ (v.hasDerivAt_markTerm w α f hγ z).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ hL τ f)) hL0
    ((continuous_apply α).comp v.contDiff_e.continuous).continuousAt
  rw [Function.comp_apply, v.e_zero, (v.hasMFDerivAt_markDirection α).mfderiv] at hd
  refine ⟨hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ (hL τ _).symm), ?_⟩
  rw [hm0]
  exact ContinuousLinearMap.comp_zero _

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
  obtain ⟨ζ, hζ0, hζf, hζd⟩ := v.exists_hasMFDerivAt_mapPosition_followedMarks w α
  obtain ⟨y, hy0, hy, hyG⟩ :=
    CurveChart.Unfolding.exists_hasMFDerivAt_movingPullback_eq_comp (I := I) (M := M) hζ0 hζf hζd
  -- The pullback through the unfolding at a position `p` and a target point `q`, read in the
  -- trivialization at `γ 0`.
  let G : (w α).U → ∀ q : M, ℂ →L[ℝ] TangentSpace I q := fun p q ↦
    LinearMap.toContinuousLinearMap
      (α.val.2.chart.pullback η ((w α).iso p) (fun _ ↦ q) (x.φ α z) ∘ₗ
        (dφ : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) (x.φ α z)))
  let Φ : (w α).U × M → ℂ →L[ℝ] E := fun p ↦ T p.2 ∘L G p.1 p.2
  have hΦ : MDifferentiableAt ((ModelWithCorners.pi fun _ : Fin α.val.2.r ↦ 𝓘(ℝ, ℂ)).prod I)
      𝓘(ℝ, ℂ →L[ℝ] E) Φ (y 0, γ 0) := by
    have h := ((α.val.2.chart.contMDiffOn_continuousLinearMapAt_comp_pullback_iso hη (w α)
      (z := x.φ α z) (γ 0)).clm_comp
        (contMDiffOn_const (M' := ℂ →L[ℝ] ℂ) (c := dφ))).congr fun p _ ↦ by
        ext u
        -- Both sides are the trivialization of the pullback of `dφ u`.
        rfl
    exact (h.contMDiffAt (prod_mem_nhds Filter.univ_mem ((chartAt E (γ 0)).open_source.mem_nhds
      (mem_chart_source E (γ 0))))).mdifferentiableAt (by simp)
  -- The moving term and the frozen term, read in the trivialization.
  have hm : ∀ᶠ τ in 𝓝 0, T (γ τ) ∘L LinearMap.toContinuousLinearMap
      (x.movingPullback w α f (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z (γ τ)) =
        Φ (y τ, γ τ) := by
    filter_upwards [v.eventually_followsMarks w α, hyG] with τ ht hyt
    simp only [(hyt ht).2]
    -- The two sides are the body of `Φ` at `y τ`.
    rfl
  have hfr : ∀ τ, T (γ τ) ∘L LinearMap.toContinuousLinearMap
      (α.val.2.chart.pullback η (x.φ α) (fun _ ↦ γ τ) z) = Φ (y 0, γ τ) := fun τ ↦ by
    rw [hy0, (w α).pullback_eq_comp_iso_center η (x.φ α)]
    -- The two sides are the body of `Φ` at the centre.
    rfl
  -- The moving and the frozen terms, through `Φ`.
  have h1 := hasMFDerivAt_iff_hasFDerivAt.1
    (hΦ.hasMFDerivAt_comp_prodMk hy.mdifferentiableAt.hasMFDerivAt hγ.hasMFDerivAt)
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
    have hΦΛ : (fun p ↦ Φ (p, γ 0)) = fun p : (w α).U ↦ Λ (LinearMap.toContinuousLinearMap
        (α.val.2.chart.pullback η ((w α).iso p) (fun _ ↦ γ 0) (x.φ α z) :
          ℂ →ₗ[ℝ] TangentSpace I (γ 0))) := by
      funext p
      ext u
      exact Manifold.continuousLinearMapAt_trivializationAt_self (γ 0) _
    rw [hΦΛ]
    exact congrArg (fun L ↦ L u) (Λ.hasMFDerivAt.comp _
      (CurveChart.hasMFDerivAt_pullback_iso (w := w α) hη (x.φ α z) (γ 0))).mfderiv
  have ha : mfderiv (M' := ℂ →L[ℝ] E) (ModelWithCorners.pi fun _ : Fin α.val.2.r ↦ 𝓘(ℝ, ℂ))
      𝓘(ℝ, ℂ →L[ℝ] E) (fun p ↦ Φ (p, γ 0)) (y 0)
        (mfderiv 𝓘(ℝ) (ModelWithCorners.pi fun _ : Fin α.val.2.r ↦ 𝓘(ℝ, ℂ)) y 0 1) =
      x.markTermIn w α f z (γ 0) (mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.2.r → ℂ)
        (fun τ ↦ x.markDirection α (v.u τ) (x.domain.simplexCoord (v.flowLine τ))) 0 1) :=
    (key _ hy0 _).trans
      (congrArg (fun u ↦ Λ (α.val.2.chart.pullbackIsoDeriv η (w α) (x.φ α z) (γ 0) u))
        (congrArg (fun L ↦ L 1) hy.mfderiv)) |>.trans
      -- `Λ` composes with the differential of `x.φ α`, as `markTermIn` does.
      (x.markTermIn_apply w α f z (γ 0) _).symm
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

/-- **The moving term minus the regular term, after a fixed linear map.** Let `γ` be a path in
`M` differentiable at `0`, and `C : F →L[ℝ] ℂ` a fixed linear map. At a point `z` of the
normalization of the segment of a datum `α`, take the moving term of `v.e τ α` along `v` at `z`
for the target point `γ τ`, minus the sum of the frozen pullback of `v.e τ α` along `x.φ α` for
the constant map with value `γ τ` and the mark term. Composed with `C` and read through the
trivialization of the tangent bundle of `M` at `γ 0`, it has derivative zero at `τ = 0`, and it
vanishes at `τ = 0`.

On a sphere `C` is the identity; on a cylinder it is the differential of the coordinates,
`OnePoint.cylinderExpDeriv`. -/
theorem hasDerivAt_movingPullback_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : ℝ → M} (hγ : MDifferentiableAt 𝓘(ℝ) I γ 0)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (C : F →L[ℝ] ℂ) :
    HasDerivAt (fun τ ↦
      ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ τ) ∘L
          LinearMap.toContinuousLinearMap
            (x.movingPullback w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z
                (γ τ) -
              (α.val.2.chart.pullback (α.val.2.perturbation (v.e τ α)).val (x.φ α)
                  (fun _ ↦ γ τ) z +
                (x.markTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z
                  (γ τ)).toLinearMap)) ∘L C :
        F →L[ℝ] E)) 0 0 ∧
    ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0) ∘L
        LinearMap.toContinuousLinearMap
          (x.movingPullback w α (v.e 0 α) (v.u 0) (x.domain.simplexCoord (v.flowLine 0)) z
              (γ 0) -
            (α.val.2.chart.pullback (α.val.2.perturbation (v.e 0 α)).val (x.φ α)
                (fun _ ↦ γ 0) z +
              (x.markTerm w α (v.e 0 α) (v.u 0) (x.domain.simplexCoord (v.flowLine 0)) z
                (γ 0)).toLinearMap)) ∘L C :
      F →L[ℝ] E) = 0 := by
  -- First with each of the three terms read through the trivialization separately.
  have hd0 :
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
    -- The readings of the three terms at time `τ`, as linear maps of the vector. For `Lm` and
    -- `Lf` the linearity is checked on each tangent vector, through the linearity of `T (γ τ)`;
    -- `Lk` composes `markTermLinearMap` with `T (γ τ)`.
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
      (ContinuousLinearMap.compL ℝ ℂ E E (T (γ τ))).toLinearMap ∘ₗ
        x.markTermLinearMap w α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z (γ τ)
    have hL (τ : ℝ) (f : α.val.2.E) : (Lm τ - (Lf τ + Lk τ)) f =
        Lm τ f - (Lf τ f + (T (γ τ) ∘L
          x.markTerm w α f (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z (γ τ) : ℂ →L[ℝ] E)) :=
      -- As above, `Lk τ f` is `T (γ τ)` after the mark term of `f`.
      congrArg (fun g ↦ Lm τ f - (Lf τ f + (T (γ τ) ∘L g : ℂ →L[ℝ] E)))
        (x.markTermLinearMap_apply w α _ _ z _ f)
    have hL0 : Lm 0 - (Lf 0 + Lk 0) = 0 := by
      ext f : 1
      rw [hL]
      ext u
      have h := congrArg (fun L ↦ T (γ 0) (L u)) (v.movingPullback_zero_eq w α f z (γ 0))
      exact sub_eq_zero.2 (h.trans (map_add _ _ _))
    exact (ContinuousAt.hasDerivAt_linearMap_apply_of_eq_zero
      (L := fun τ ↦ Lm τ - (Lf τ + Lk τ))
      (fun f ↦ (v.hasDerivAt_movingPullback_sub_of_const w α f hγ z).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ hL τ f)) hL0
      ((continuous_apply α).comp v.contDiff_e.continuous).continuousAt).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ (hL τ _).symm)
  refine ⟨?_, ?_⟩
  · have hd := hd0.clm_comp (hasDerivAt_const (0 : ℝ) C)
    rw [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero] at hd
    refine hd.congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ ContinuousLinearMap.ext fun u ↦ ?_)
    -- `LinearMap.toContinuousLinearMap L u` is `L u`, which `simp` does not see through the
    -- tangent spaces.
    exact (ContinuousLinearMap.comp_apply _ _ _).trans <|
      (congrArg _ (ContinuousLinearMap.comp_apply _ _ _)).trans
        ((map_sub _ _ _).trans (congrArg₂ (· - ·) rfl (map_add _ _ _)))
  · have h0 := v.movingPullback_zero_eq w α (v.e 0 α) z (γ 0)
    refine ContinuousLinearMap.ext fun u ↦ ?_
    -- As above, `LinearMap.toContinuousLinearMap L u` is `L u`.
    exact (ContinuousLinearMap.comp_apply _ _ _).trans <|
      (congrArg _ (ContinuousLinearMap.comp_apply _ _ _)).trans
        ((congrArg _ (sub_eq_zero.2 (congrArg (fun L ↦ L (C u)) h0))).trans (map_zero _))

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
