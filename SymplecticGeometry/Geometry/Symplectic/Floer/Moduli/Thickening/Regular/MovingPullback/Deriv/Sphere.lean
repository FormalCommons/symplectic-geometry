/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Linearization
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Basic
import SymplecticGeometry.Analysis.Calculus.Deriv.Add
import SymplecticGeometry.Analysis.Normed.Operator.ComplexLinearPart
import SymplecticGeometry.Geometry.Symplectic.Floer.Chart
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.UniformBounds
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Deriv.Basic
import SymplecticGeometry.LinearAlgebra.Complex.LinearPart
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# The derivative of the moving terms on a sphere along a variation

Let `x` be a thickened Floer trajectory, `w` unfoldings of the charts at the points `x.b α`, and
`v` a variation of `x`. On a component `a` of the domain that is not a cylinder, Pardon's
thickened operator ([Pardon2016], §10 and Appendix C) is the Cauchy–Riemann section of the map
for the structure of the flow line of the cylinder to which `a` is attached, at the point of
attachment, plus the antilinear parts of the moving terms
`Floer.ThickenedTrajectory.movingPullback`, in which the extra marks follow the map. The
linearization `Floer.ThickenedTrajectory.sphereLinearization` uses the regular terms
`Floer.ThickenedTrajectory.regSphereTerm` in their place. This file shows that both give the
same derivative along every variation.

## Main definitions

* `Floer.ThickenedTrajectory.movingSphereOperator x w u e ℓ ha z`: the thickened operator on the
  sphere `a` at `z` with the moving terms, read on the sphere as
  `ThickeningDatum.spherePerturbation` reads the pullback (zero off the segment of each datum).

## Main results

* `Floer.ThickenedTrajectory.Variation.sectionDeriv_movingSphereOperator`: along a variation
  `v`, the derivative at `τ = 0` (`StableMap.sectionDeriv`) of
  `τ ↦ x.movingSphereOperator w (v.u τ) (v.e τ) (v.flowLine τ) ha z` is
  `x.sphereLinearization w v ha z`.

## Proof

Both families are read in the chart of `M` at the point `γ 0`, where `γ τ` is the value of
`v.u τ` at `z`, and their derivatives are those of the readings
(`StableMap.sectionDeriv_eq_deriv_self`). The Cauchy–Riemann sections cancel in the difference
of the two readings. Off the segment of a datum both of its terms vanish; on a sphere of the
segment the regular term is the frozen term plus the mark term (`regSphereTerm_of_mem`), and the
moving term minus these, read in the trivialization at `γ 0`, vanishes at `τ = 0` and has
derivative zero there (`Variation.movingPullback_zero_eq`,
`Variation.hasDerivAt_movingPullback_sub`).
The trivialization carries the structure at `γ τ` of the flow line at `τ` to that structure read
in the chart (`TauCeti.Floer.isComplexLinear_continuousLinearMapAt_almostComplexInChartAt`), which
is continuous in `τ` (`Floer.JHSimplex.contDiffOn_almostComplexInChartAt_J_comp`). So the
difference of the two readings is a family of linear maps, continuous at `0`, applied to a family
that vanishes at `0` with derivative zero, and has derivative zero
(`HasFDerivWithinAt.clm_apply_of_eq_zero`), so the two readings have the same derivative
(`HasDerivAt.deriv_eq_deriv_of_sub`).

The proof adapts `SymplecticGeometry.StableMap.ThickenedMap.sectionDeriv_movingPullback_eq`, in
`SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.RegPerturbationDeriv`, from
a thickened stable map, whose structure is fixed, to the spheres of a thickened trajectory, whose
structure moves with the flow lines. It compares the two operators directly, through their
difference, rather than adding up the derivatives of their summands.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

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
  (x : ThickenedTrajectory σ p q h 𝔰 A) (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

/-- **The thickened pseudoholomorphic operator on a sphere with the moving terms**, for a map `u`
on the punctured domain, vectors `e` of the obstruction spaces and flow lines `ℓ` of the
cylinders: at the point `z` of a component `a` that is not a cylinder, the Cauchy–Riemann section
of `u` for the structure of the flow line of the cylinder to which `a` is attached, at the point
of attachment, plus the antilinear parts of the moving terms
(`ThickenedTrajectory.movingPullback`) for the target point `u (spherePoint ha z)`, each read on
`a` (`TrajectoryDomain.segmentSphereTerm`): the moving term at the point `z` of `a` when `a` lies
in the segment of the datum, and zero otherwise. It is `ThickenedTrajectory.sphereOperator` with
the moving terms in place of the regular ones. -/
def movingSphereOperator (u : x.domain.punctured → M) (e : ∀ α : A, α.val.2.E)
    (ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n) {a : x.domain.V}
    (ha : a ∉ range x.domain.cylinders) (z : OnePoint ℂ) :
    TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace I (u (x.domain.spherePoint ha z)) :=
  LinearMap.toContinuousLinearMap
    ((cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (σ.J ((ℓ (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1))
        (fun z ↦ u (x.domain.spherePoint ha z)) z :
        TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (u (x.domain.spherePoint ha z))) +
      ∑ α : A, complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
          z).toLinearMap
        ((σ.J ((ℓ (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
            (u (x.domain.spherePoint ha z))).toLinearMap
        (x.domain.segmentSphereTerm (x.start_lt_stop α)
          (fun z' ↦ x.movingPullback w α (e α) u (x.domain.simplexCoord ℓ) z'
            (u (x.domain.spherePoint ha z))) a z))

theorem movingSphereOperator_def (u : x.domain.punctured → M) (e : ∀ α : A, α.val.2.E)
    (ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n) {a : x.domain.V}
    (ha : a ∉ range x.domain.cylinders) (z : OnePoint ℂ) :
    x.movingSphereOperator w u e ℓ ha z = LinearMap.toContinuousLinearMap
      ((cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          (σ.J ((ℓ (x.domain.attachedIndex a)).curve
            (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1))
          (fun z ↦ u (x.domain.spherePoint ha z)) z :
          TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (u (x.domain.spherePoint ha z))) +
        ∑ α : A, complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
            (OnePoint ℂ)).almostComplexStructureAt z).toLinearMap
          ((σ.J ((ℓ (x.domain.attachedIndex a)).curve
            (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
              (u (x.domain.spherePoint ha z))).toLinearMap
          (x.domain.segmentSphereTerm (x.start_lt_stop α)
            (fun z' ↦ x.movingPullback w α (e α) u (x.domain.simplexCoord ℓ) z'
              (u (x.domain.spherePoint ha z))) a z)) :=
  (rfl)

namespace Variation

variable {x} (v : x.Variation)

/-- On a sphere `a`, the moving term of a datum `α` minus its regular term, along a variation, at
the point `z` and for the target point `γ τ = v.u τ (spherePoint ha z)`, read in the
trivialization of the tangent bundle of `M` at `γ 0`, vanishes at `τ = 0` and has derivative zero
there. -/
private theorem hasDerivAt_segmentSphereTerm_sub {a : x.domain.V}
    (ha : a ∉ range x.domain.cylinders) (z : OnePoint ℂ) (α : A) :
    HasDerivAt (fun τ ↦
      ((trivializationAt E (TangentSpace I)
          (v.u 0 (x.domain.spherePoint ha z))).continuousLinearMapAt
          ℝ (v.u τ (x.domain.spherePoint ha z)) ∘L
        LinearMap.toContinuousLinearMap
          (x.domain.segmentSphereTerm (x.start_lt_stop α)
              (fun z' ↦ x.movingPullback w α (v.e τ α) (v.u τ)
                (x.domain.simplexCoord (v.flowLine τ)) z' (v.u τ (x.domain.spherePoint ha z))) a z -
            x.regSphereTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) ha z) :
        ℂ →L[ℝ] E)) 0 0 ∧
    ((trivializationAt E (TangentSpace I)
          (v.u 0 (x.domain.spherePoint ha z))).continuousLinearMapAt
          ℝ (v.u 0 (x.domain.spherePoint ha z)) ∘L
        LinearMap.toContinuousLinearMap
          (x.domain.segmentSphereTerm (x.start_lt_stop α)
              (fun z' ↦ x.movingPullback w α (v.e 0 α) (v.u 0)
                (x.domain.simplexCoord (v.flowLine 0)) z' (v.u 0 (x.domain.spherePoint ha z))) a z -
            x.regSphereTerm w α (v.e 0 α) (v.u 0) (x.domain.simplexCoord (v.flowLine 0)) ha z) :
        ℂ →L[ℝ] E) = 0 := by
  by_cases hvs : a ∈ x.domain.segmentSet (x.start α) (x.stop α)
  · have hd := v.hasDerivAt_movingPullback_sub w α
      ((v.contMDiff_u_apply (x.domain.spherePoint ha z)).mdifferentiableAt (by simp))
      ⟨(⟨a, hvs⟩ : x.domain.segmentSet (x.start α) (x.stop α)), z⟩
    simp only [TrajectoryDomain.segmentSphereTerm_of_mem _ hvs, regSphereTerm_of_mem (hvs := hvs),
      ThickeningDatum.spherePerturbation_def]
    refine ⟨hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_), ?_⟩
    · ext u
      -- `LinearMap.toContinuousLinearMap L u` is `L u`, which `simp` does not see through the
      -- tangent spaces.
      exact (ContinuousLinearMap.comp_apply _ _ _).trans
        ((map_sub _ _ _).trans (congrArg₂ (· - ·) rfl (map_add _ _ _)))
    · have h0 := v.movingPullback_zero_eq w α (v.e 0 α)
        ⟨(⟨a, hvs⟩ : x.domain.segmentSet (x.start α) (x.stop α)), z⟩
        (v.u 0 (x.domain.spherePoint ha z))
      ext u
      -- As above, `LinearMap.toContinuousLinearMap L u` is `L u`.
      exact (ContinuousLinearMap.comp_apply _ _ _).trans
        ((congrArg _ (sub_eq_zero.2 (congrArg (fun L ↦ L u) h0))).trans (map_zero _))
  · simp only [TrajectoryDomain.segmentSphereTerm_of_notMem _ hvs,
      regSphereTerm_of_notMem (hvs := hvs), sub_zero]
    -- As above, `LinearMap.toContinuousLinearMap 0` is `0`.
    refine ⟨(hasDerivAt_const (0 : ℝ) (0 : ℂ →L[ℝ] E)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ ?_), ?_⟩ <;>
    exact ContinuousLinearMap.ext fun _ ↦ (ContinuousLinearMap.comp_apply _ _ _).trans (map_zero _)


/-- **The moving terms give the linearization on a sphere.** Along a variation `v` of `x`, at the
point `z` of a component `a` that is not a cylinder, the derivative at `τ = 0`
(`StableMap.sectionDeriv`, on the sphere components) of the thickened operator with the moving
terms, `τ ↦ x.movingSphereOperator w (v.u τ) (v.e τ) (v.flowLine τ) ha z`, is the linearization
`x.sphereLinearization w v ha z`, built with the regular terms. -/
theorem sectionDeriv_movingSphereOperator {a : x.domain.V} (ha : a ∉ range x.domain.cylinders)
    (z : OnePoint ℂ) :
    StableMap.sectionDeriv (I := I)
        (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
        (fun τ z ↦ v.u τ (x.domain.spherePoint z.1.prop z.2))
        (fun τ z ↦ x.movingSphereOperator w (v.u τ) (v.e τ) (v.flowLine τ) z.1.prop z.2)
        ⟨⟨a, ha⟩, z⟩ =
      x.sphereLinearization w v ha z := by
  set γ : ℝ → M := fun τ ↦ v.u τ (x.domain.spherePoint ha z)
  have hγ : ContinuousAt γ 0 :=
    (v.contMDiff_u_apply (x.domain.spherePoint ha z)).continuous.continuousAt
  set T : ∀ q : M, TangentSpace I q →L[ℝ] E :=
    fun q ↦ (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ q
  set j : ℂ →ₗ[ℝ] ℂ :=
    ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
      z).toLinearMap
  -- The point of the simplex whose structure the sphere carries, and that structure at `γ τ`
  -- read in the chart at `γ 0`.
  set g : ℝ → orderPolytope (Fin n) := fun τ ↦ (v.flowLine τ (x.domain.attachedIndex a)).curve
    (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1
  set Jc : ℝ → E →L[ℝ] E := fun τ ↦ TauCeti.Floer.almostComplexInChartAt I (γ 0)
    (fun q y ↦ (σ.J (g q)).almostComplexStructureAt y) (τ, extChartAt I (γ 0) (γ τ))
  have hJc : ContinuousAt Jc 0 := by
    have hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun q ↦ (g q : Fin n → ℝ)) univ := by
      simp only [g, SimplexFlowLine.coe_curve_apply]
      exact ((v.contDiff_flowLine_apply _).comp (contDiff_id.prodMk contDiff_const)).contDiffOn
    have h := (σ.contDiffOn_almostComplexInChartAt_J_comp hg (γ 0)).continuousOn.continuousAt
      (prod_mem_nhds (univ_mem (f := 𝓝 (0 : ℝ))) ((isOpen_extChartAt_target (γ 0)).mem_nhds
        (mem_extChartAt_target (γ 0))))
    exact h.comp (x := (0 : ℝ)) (continuousAt_id.prodMk ((continuousAt_extChartAt (γ 0)).comp hγ))
  -- The antilinear part for `j` and `Jc τ`, as a family of operators continuous at `0`.
  set K : ℝ → (ℂ →L[ℝ] E) →L[ℝ] ℂ →L[ℝ] E := fun τ ↦
    complexAntilinearPartContinuousLinearMap (LinearMap.toContinuousLinearMap j) (Jc τ)
  have hK : ContinuousAt K 0 := by
    simp only [K, complexAntilinearPartContinuousLinearMap_def]
    exact (continuousAt_const.add
      (((ContinuousLinearMap.compL ℝ ℂ E E).continuous.continuousAt.comp hJc).clm_comp
        continuousAt_const)).const_smul (2⁻¹ : ℝ)
  -- The sum over the data of the moving terms minus the regular terms, read in the
  -- trivialization at `γ 0`: it vanishes at `0` with derivative zero.
  set D : ℝ → ℂ →L[ℝ] E := fun τ ↦ ∑ α : A, T (γ τ) ∘L LinearMap.toContinuousLinearMap
    (x.domain.segmentSphereTerm (x.start_lt_stop α) (fun z' ↦ x.movingPullback w α (v.e τ α)
        (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z' (γ τ)) a z -
      x.regSphereTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) ha z)
  have hD : HasDerivAt D 0 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ)
      fun α _ ↦ (v.hasDerivAt_segmentSphereTerm_sub w ha z α).1
    rwa [Finset.sum_const_zero] at h
  have hD0 : D 0 = 0 :=
    Finset.sum_eq_zero fun α _ ↦ (v.hasDerivAt_segmentSphereTerm_sub w ha z α).2
  have hKD : HasDerivAt (fun τ ↦ K τ (D τ)) 0 0 := by
    have h := hasFDerivWithinAt_univ.1
      (hD.hasFDerivAt.hasFDerivWithinAt.clm_apply_of_eq_zero hK.continuousWithinAt hD0)
    simpa using h.hasDerivAt
  rw [sphereLinearization_def, StableMap.sectionDeriv_eq_deriv_self hγ,
    StableMap.sectionDeriv_eq_deriv_self hγ]
  refine HasDerivAt.deriv_eq_deriv_of_sub (hKD.congr_of_eventuallyEq ?_)
  filter_upwards [hγ.preimage_mem_nhds ((chartAt E (γ 0)).open_source.mem_nhds
    (mem_chart_source E (γ 0)))] with τ hτ
  rw [StableMap.sectionInChart_def, StableMap.sectionInChart_def,
    ← TangentBundle.continuousLinearMapAt_trivializationAt hτ, movingSphereOperator_def,
    sphereOperator_def]
  have hτ' : γ τ ∈ (extChartAt I (γ 0)).source := by rwa [extChartAt_source]
  -- The trivialization carries the structure at `γ τ` to `Jc τ`, so it carries antilinear parts
  -- to antilinear parts.
  have hG := TauCeti.Floer.isComplexLinear_continuousLinearMapAt_almostComplexInChartAt
    (J := fun q y ↦ (σ.J (g q)).almostComplexStructureAt y) hτ' τ
  have hα (L : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (γ τ)) (u : TangentSpace 𝓘(ℝ, ℂ) z) :
      T (γ τ) (complexAntilinearPart j ((σ.J (g τ)).almostComplexStructureAt (γ τ)).toLinearMap
        L u) = K τ (T (γ τ) ∘L LinearMap.toContinuousLinearMap L) u :=
    -- The coercions of `LinearMap.toContinuousLinearMap j` and of `T (γ τ) ∘L _` to linear maps
    -- are `j` and the composite of linear maps.
    ((LinearMap.congr_fun (hG.complexAntilinearPart_comp (J := j) L) u).symm).trans
      (complexAntilinearPartContinuousLinearMap_apply_apply (LinearMap.toContinuousLinearMap j)
        (Jc τ) (T (γ τ) ∘L LinearMap.toContinuousLinearMap L) u).symm
  -- The Cauchy–Riemann sections cancel.
  have hlin (C₀ : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (γ τ))
      (S S' : A → TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (γ τ))
      (u : TangentSpace 𝓘(ℝ, ℂ) z) :
      (T (γ τ) ∘L LinearMap.toContinuousLinearMap (C₀ + ∑ α, S α) -
        T (γ τ) ∘L LinearMap.toContinuousLinearMap (C₀ + ∑ α, S' α)) u =
          ∑ α, T (γ τ) ((S α - S' α) u) := by
    -- `LinearMap.toContinuousLinearMap L u` is `L u`.
    change T (γ τ) ((C₀ + ∑ α, S α) u) - T (γ τ) ((C₀ + ∑ α, S' α) u) = _
    simp only [LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum, add_sub_add_left_eq_sub,
      Finset.sum_sub_distrib, LinearMap.sub_apply, map_sub]
  refine ContinuousLinearMap.ext fun (u : TangentSpace 𝓘(ℝ, ℂ) z) ↦ ?_
  refine (hlin _ _ _ u).trans ?_
  simp only [D, map_sum]
  refine Eq.trans ?_ (map_sum (ContinuousLinearMap.apply ℝ E (E' := ℂ) u) _ Finset.univ).symm
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  exact (congrArg (T (γ τ)) (LinearMap.congr_fun
    (map_sub (complexAntilinearPart j ((σ.J (g τ)).almostComplexStructureAt (γ τ)).toLinearMap)
      _ _).symm u)).trans (hα _ u)

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
