/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MarkTerm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.FirstOrder
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation
import SymplecticGeometry.Analysis.Normed.Operator.ComplexLinearPart
import SymplecticGeometry.Geometry.Symplectic.Floer.Chart
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.ChartRegularity
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Deriv.Basic
import SymplecticGeometry.LinearAlgebra.Complex.LinearPart
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# The derivative of the mark terms on a sphere at a frozen structure

On a sphere `a` of a thickened Floer trajectory `x`, freeze the structure at
`J_a = σ.J ((x.flowLine (x.domain.attachedIndex a)).curve s₀)`, the structure of the flow line of
the cylinder to which `a` is attached at the point of attachment, as in
`Sobolev/SphereFrozenTerm.lean`. Along a variation `v` of `x`, this file computes the derivative
at `τ = 0` of the sum over the data `α` of the antilinear parts, for `J_a`, of the mark terms
`Floer.ThickenedTrajectory.markTerm` of the vectors `v.e τ α`, read on the sphere
(`Floer.TrajectoryDomain.segmentSphereTerm`), for the target point `v.u τ` at the point of the
sphere. It is the sum of the antilinear parts, at `x.u`, of the mark terms of the vectors `x.e α`
in the direction of the velocity of the motion of the extra marks
(`Floer.ThickenedTrajectory.Variation.hasMFDerivAt_markDirection`): the mark term in a direction
`Floer.ThickenedTrajectory.markTermIn`. This is the piece of the comparison of the sphere
linearization with a real Cauchy–Riemann operator that the motion of the marks gives
([Pardon2016], §10 and Appendix C).

## Main results

* `Floer.JHSimplex.hasDerivAt_sectionInChart_sum_complexAntilinearPart`: on a disjoint union of
  spheres, the chart reading of a finite sum of antilinear parts, for a continuous family
  `σ.J (g τ)` of structures of the simplex, of terms whose readings in the trivialization vanish
  at `0` has at `0` the derivative given by the antilinear parts of their derivatives.
* `Floer.ThickenedTrajectory.Variation.hasDerivAt_sectionInChart_sphereMarkTerms`: the chart
  reading of the family of mark terms has at `0` the derivative described above, read at the
  value `v.u 0` of the map at the point; in particular it is differentiable at `0`, which
  `StableMap.sectionDeriv_add` asks for to split the derivative of a sum.
* `Floer.ThickenedTrajectory.Variation.sectionDeriv_sphereMarkTerms`: the derivative
  `StableMap.sectionDeriv` of the family is the sum of the antilinear parts, at `x.u`, of the mark
  terms of `x.e α` in the direction of the velocity of the marks.

## Proof

Let `γ τ` be the value of `u τ` at the point. For the first result, read in the trivialization of
the tangent bundle of `M` at `γ 0`, the antilinear part for `σ.J (g τ)` at `γ τ` becomes the
antilinear part for that structure read in the chart, which is continuous in `τ`
(`TauCeti.Floer.isComplexLinear_continuousLinearMapAt_almostComplexInChartAt`,
`Floer.JHSimplex.contDiffOn_almostComplexInChartAt_J_comp`), applied to the sum `D τ` of the
readings of the terms. Since `D 0 = 0`, the motion of the structure does not enter
(`HasFDerivWithinAt.clm_apply_of_eq_zero`). The same lemma gives
`Floer.ThickenedTrajectory.Variation.sectionDeriv_movingSphereOperator`, where the terms are the
differences of the moving and the regular terms, with derivative zero.

The mark terms are the case of the constant family `g` at the point of attachment. Off the
segment of a datum its term vanishes; on it, the reading of the mark term vanishes at `τ = 0`,
since the marks do not move at `x`, and has the derivative of
`Floer.ThickenedTrajectory.Variation.hasDerivAt_markTerm_e`.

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

namespace JHSimplex

omit [CompactSpace M] [T2Space M] in
/-- **The derivative of a sum of antilinear parts on a sphere.** Let `u τ` be a family of maps
from a disjoint union of spheres to `M`, continuous in `τ` at `0` at the point `p`, `g τ` a
continuous family of points of the simplex, and `t i τ` finitely many families of maps from the
tangent space of the sphere to that of `M`, at the point `u τ w`. Suppose that at `p`, read in the
trivialization of the tangent bundle of `M` at `u 0 p`, each `t i τ p` vanishes at `τ = 0` and has
there the derivative `S i`. Then the chart reading at `u 0 p` of the family of sums over `i` of the
antilinear parts of `t i τ`, for the structure `σ.J (g τ)` of the simplex, has at `0` the
derivative: the sum of the antilinear parts of the `S i` for `σ.J (g 0)` at `u 0 p`. -/
theorem hasDerivAt_sectionInChart_sum_complexAntilinearPart (σ : JHSimplex ω n) {V ι : Type*}
    [Fintype ι] {u : ℝ → (Σ _ : V, OnePoint ℂ) → M} {p : Σ _ : V, OnePoint ℂ}
    (hu : ContinuousAt (fun τ ↦ u τ p) 0) {g : ℝ → orderPolytope (Fin n)}
    (hg : Continuous fun τ ↦ (g τ : Fin n → ℝ))
    (t : ι → ∀ τ (w : Σ _ : V, OnePoint ℂ),
      TangentSpace 𝓘(ℝ, ℂ) w.2 →ₗ[ℝ] TangentSpace I (u τ w))
    (S : ι → TangentSpace 𝓘(ℝ, ℂ) p.2 →ₗ[ℝ] TangentSpace I (u 0 p))
    (ht : ∀ i, HasDerivAt (fun τ ↦
      ((trivializationAt E (TangentSpace I) (u 0 p)).continuousLinearMapAt ℝ (u τ p) ∘L
        LinearMap.toContinuousLinearMap (t i τ p) : ℂ →L[ℝ] E))
      (LinearMap.toContinuousLinearMap (S i) : ℂ →L[ℝ] E) 0)
    (ht0 : ∀ i, ((trivializationAt E (TangentSpace I) (u 0 p)).continuousLinearMapAt ℝ (u 0 p) ∘L
        LinearMap.toContinuousLinearMap (t i 0 p) : ℂ →L[ℝ] E) = 0) :
    HasDerivAt (StableMap.sectionInChart (I := I) (C := fun _ : V ↦ OnePoint ℂ) (u 0 p) u
      (fun τ w ↦ LinearMap.toContinuousLinearMap (∑ i, complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
          (OnePoint ℂ)).almostComplexStructureAt w.2).toLinearMap
        ((σ.J (g τ)).almostComplexStructureAt (u τ w)).toLinearMap (t i τ w))) p)
      (LinearMap.toContinuousLinearMap (∑ i, complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
          (OnePoint ℂ)).almostComplexStructureAt p.2).toLinearMap
        ((σ.J (g 0)).almostComplexStructureAt (u 0 p)).toLinearMap (S i)) : ℂ →L[ℝ] E) 0 := by
  set γ : ℝ → M := fun τ ↦ u τ p
  set T : ∀ q : M, TangentSpace I q →L[ℝ] E :=
    fun q ↦ (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ q
  set j : ℂ →ₗ[ℝ] ℂ :=
    ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
      p.2).toLinearMap
  -- The structure `σ.J (g τ)` at `γ τ`, read in the chart at `γ 0`.
  set Jc : ℝ → E →L[ℝ] E := fun τ ↦ TauCeti.Floer.almostComplexInChartAt I (γ 0)
    (fun q y ↦ (σ.J (g q)).almostComplexStructureAt y) (τ, extChartAt I (γ 0) (γ τ))
  have hJc : ContinuousAt Jc 0 := by
    have h := (σ.contDiffOn_almostComplexInChartAt_J_comp (k := 0)
      (contDiffOn_zero.2 hg.continuousOn) (γ 0)).continuousOn.continuousAt
      (prod_mem_nhds (univ_mem (f := 𝓝 (0 : ℝ))) ((isOpen_extChartAt_target (γ 0)).mem_nhds
        (mem_extChartAt_target (γ 0))))
    exact h.comp (x := (0 : ℝ)) (continuousAt_id.prodMk ((continuousAt_extChartAt (γ 0)).comp hu))
  -- The antilinear part for `j` and `Jc τ`, as a family of operators continuous at `0`.
  set K : ℝ → (ℂ →L[ℝ] E) →L[ℝ] ℂ →L[ℝ] E := fun τ ↦
    complexAntilinearPartContinuousLinearMap (LinearMap.toContinuousLinearMap j) (Jc τ)
  have hK : ContinuousAt K 0 := continuousAt_const.complexAntilinearPartContinuousLinearMap hJc
  -- The sum of the terms read in the trivialization at `γ 0`.
  set D : ℝ → ℂ →L[ℝ] E := fun τ ↦ ∑ i, T (γ τ) ∘L LinearMap.toContinuousLinearMap (t i τ p)
  have hD : HasDerivAt D (∑ i, (LinearMap.toContinuousLinearMap (S i) : ℂ →L[ℝ] E)) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ht i
  have hD0 : D 0 = 0 := Finset.sum_eq_zero fun i _ ↦ ht0 i
  have hKD : HasDerivAt (fun τ ↦ K τ (D τ))
      (K 0 (∑ i, (LinearMap.toContinuousLinearMap (S i) : ℂ →L[ℝ] E))) 0 := by
    have h := hasFDerivWithinAt_univ.1
      (hD.hasFDerivAt.hasFDerivWithinAt.clm_apply_of_eq_zero hK.continuousWithinAt hD0)
    simpa using h.hasDerivAt
  -- The trivialization carries the structure at `γ τ` to `Jc τ`, so it carries antilinear parts
  -- to antilinear parts.
  have hα (τ : ℝ) (hτ' : γ τ ∈ (extChartAt I (γ 0)).source)
      (L : TangentSpace 𝓘(ℝ, ℂ) p.2 →ₗ[ℝ] TangentSpace I (γ τ)) (y : TangentSpace 𝓘(ℝ, ℂ) p.2) :
      T (γ τ) (complexAntilinearPart j ((σ.J (g τ)).almostComplexStructureAt (γ τ)).toLinearMap
        L y) = K τ (T (γ τ) ∘L LinearMap.toContinuousLinearMap L) y := by
    have hG := TauCeti.Floer.isComplexLinear_continuousLinearMapAt_almostComplexInChartAt
      (J := fun q y ↦ (σ.J (g q)).almostComplexStructureAt y) hτ' τ
    -- The coercions of `LinearMap.toContinuousLinearMap j` and of `T (γ τ) ∘L _` to linear maps
    -- are `j` and the composite of linear maps.
    exact ((LinearMap.congr_fun (hG.complexAntilinearPart_comp (J := j) L) y).symm).trans
      (complexAntilinearPartContinuousLinearMap_apply_apply (LinearMap.toContinuousLinearMap j)
        (Jc τ) (T (γ τ) ∘L LinearMap.toContinuousLinearMap L) y).symm
  refine (hKD.congr_deriv ?_).congr_of_eventuallyEq ?_
  · -- At `γ 0`, the trivialization at `γ 0` is the identity.
    refine ContinuousLinearMap.ext fun (y : TangentSpace 𝓘(ℝ, ℂ) p.2) ↦ ?_
    have hT (y' : TangentSpace I (γ 0)) : T (γ 0) y' = y' :=
      Manifold.continuousLinearMapAt_trivializationAt_self (γ 0) y'
    have key (i : ι) : K 0 (LinearMap.toContinuousLinearMap (S i)) y =
        complexAntilinearPart j ((σ.J (g 0)).almostComplexStructureAt (γ 0)).toLinearMap
          (S i) y := by
      have e1 : (LinearMap.toContinuousLinearMap (S i) : ℂ →L[ℝ] E) =
          T (γ 0) ∘L LinearMap.toContinuousLinearMap (S i) :=
        ContinuousLinearMap.ext fun y ↦ (hT _).symm
      rw [e1]
      exact (hα 0 (mem_extChartAt_source (γ 0)) (S i) y).symm.trans (hT _)
    rw [map_sum]
    refine (map_sum (ContinuousLinearMap.apply ℝ E (E' := ℂ) y) _ Finset.univ).trans ?_
    refine (Finset.sum_congr rfl fun i _ ↦ key i).trans ?_
    -- `LinearMap.toContinuousLinearMap L y` is `L y`, and the sum is read on tangent spaces.
    exact (LinearMap.sum_apply _ _ _).symm
  · filter_upwards [hu.preimage_mem_nhds ((chartAt E (γ 0)).open_source.mem_nhds
      (mem_chart_source E (γ 0)))] with τ hτ
    have hτ' : γ τ ∈ (extChartAt I (γ 0)).source := by rwa [extChartAt_source]
    rw [StableMap.sectionInChart_def, ← TangentBundle.continuousLinearMapAt_trivializationAt hτ]
    refine ContinuousLinearMap.ext fun (y : TangentSpace 𝓘(ℝ, ℂ) p.2) ↦ ?_
    refine (ContinuousLinearMap.comp_apply _ _ _).trans ?_
    simp only [D, map_sum]
    refine Eq.trans ?_ (map_sum (ContinuousLinearMap.apply ℝ E (E' := ℂ) y) _ Finset.univ).symm
    refine (congrArg (T (γ τ))
      (map_sum (ContinuousLinearMap.apply ℝ E (E' := ℂ) y) _ Finset.univ)).trans ?_
    refine (map_sum (T (γ τ)) _ _).trans ?_
    exact Finset.sum_congr rfl fun i _ ↦ hα τ hτ' _ y

end JHSimplex

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}

namespace Variation

variable (v : x.Variation) (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)) {a : x.domain.V}
  (ha : a ∉ range x.domain.cylinders)

/-- **The derivative of the chart reading of the mark terms on a sphere.** Let `v` be a variation
of `x`, `a` a sphere of its domain and `J_a` the structure of the flow line at the point of
attachment of `a`. At the point `z` of `a`, the reading in the chart of `M` at `v.u 0` of the
family that sends `τ` to the sum over the data `α` of the antilinear parts, for `J_a` at the value
of `v.u τ`, of the mark terms of `v.e τ α` read on `a`, has at `0` the derivative: the sum of the
antilinear parts, for `J_a` at the value of `v.u 0`, of the mark terms of `x.e α` read on `a`, in
the direction of the velocity at `0` of the motion of the extra marks of `α`. -/
theorem hasDerivAt_sectionInChart_sphereMarkTerms (z : OnePoint ℂ) :
    HasDerivAt (StableMap.sectionInChart (I := I)
      (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
      (v.u 0 (x.domain.spherePoint ha z))
      (fun τ w' ↦ v.u τ (x.domain.spherePoint w'.1.prop w'.2))
      (fun τ w' ↦ LinearMap.toContinuousLinearMap (∑ α : A, complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
          (OnePoint ℂ)).almostComplexStructureAt w'.2).toLinearMap
        ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
            (v.u τ (x.domain.spherePoint w'.1.prop w'.2))).toLinearMap
        (x.domain.segmentSphereTerm (x.start_lt_stop α) (fun z' ↦
          (x.markTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z'
            (v.u τ (x.domain.spherePoint w'.1.prop w'.2))).toLinearMap) w'.1.val w'.2)))
      ⟨⟨a, ha⟩, z⟩)
      (LinearMap.toContinuousLinearMap (∑ α : A, complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
          (OnePoint ℂ)).almostComplexStructureAt z).toLinearMap
        ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
            (v.u 0 (x.domain.spherePoint ha z))).toLinearMap
        (x.domain.segmentSphereTerm (x.start_lt_stop α) (fun z' ↦
          (x.markTermIn w α (x.e α) z' (v.u 0 (x.domain.spherePoint ha z))
            (ContinuousLinearMap.pi (fun j ↦ x.markDirectionL α j ∘L
              fderiv ℝ (v.displacement (x.extraMarkPoint α j)) 0) 1)).toLinearMap) a z)) :
        ℂ →L[ℝ] E) 0 := by
  set γ : ℝ → M := fun τ ↦ v.u τ (x.domain.spherePoint ha z)
  have hγ : MDifferentiableAt 𝓘(ℝ) I γ 0 :=
    (v.contMDiff_u_apply (x.domain.spherePoint ha z)).mdifferentiableAt (by simp)
  set T : ∀ q : M, TangentSpace I q →L[ℝ] E :=
    fun q ↦ (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ q
  -- The velocity of the motion of the marks of each datum.
  set m' : ∀ α : A, Fin α.val.2.r → ℂ := fun α ↦ ContinuousLinearMap.pi (fun j ↦
    x.markDirectionL α j ∘L fderiv ℝ (v.displacement (x.extraMarkPoint α j)) 0) 1
  -- The mark term of each datum read on `a`, in the trivialization at `γ 0`, vanishes at `0`
  -- with the derivative given by the mark term in the direction `m' α`.
  have hDα (α : A) :
      HasDerivAt (fun τ ↦ T (γ τ) ∘L LinearMap.toContinuousLinearMap
        (x.domain.segmentSphereTerm (x.start_lt_stop α) (fun z' ↦ (x.markTerm w α (v.e τ α)
          (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z' (γ τ)).toLinearMap) a z))
        (LinearMap.toContinuousLinearMap (x.domain.segmentSphereTerm (x.start_lt_stop α)
          (fun z' ↦ (x.markTermIn w α (x.e α) z' (γ 0) (m' α)).toLinearMap) a z) :
            ℂ →L[ℝ] E) 0 ∧
      T (γ 0) ∘L LinearMap.toContinuousLinearMap
        (x.domain.segmentSphereTerm (x.start_lt_stop α) (fun z' ↦ (x.markTerm w α (v.e 0 α)
          (v.u 0) (x.domain.simplexCoord (v.flowLine 0)) z' (γ 0)).toLinearMap) a z) = 0 := by
    by_cases hvs : a ∈ x.domain.segmentSet (x.start α) (x.stop α)
    · obtain ⟨hd, h0⟩ := v.hasDerivAt_markTerm_e w α hγ
        ⟨(⟨a, hvs⟩ : x.domain.segmentSet (x.start α) (x.stop α)), z⟩
      simp only [TrajectoryDomain.segmentSphereTerm_of_mem _ hvs]
      -- `LinearMap.toContinuousLinearMap` of the linear map of a continuous linear map is that
      -- map, which `simp` does not see through the tangent spaces.
      exact ⟨(hd.congr_deriv (ContinuousLinearMap.ext fun _ ↦ rfl)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ ContinuousLinearMap.ext fun _ ↦ rfl),
        (ContinuousLinearMap.ext fun _ ↦ rfl).trans h0⟩
    · simp only [TrajectoryDomain.segmentSphereTerm_of_notMem _ hvs]
      -- `LinearMap.toContinuousLinearMap 0` is `0`, which `simp` does not see through the
      -- tangent spaces.
      have h0 : ∀ τ, T (γ τ) ∘L LinearMap.toContinuousLinearMap
          (0 : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (γ τ)) = 0 := fun τ ↦
        ContinuousLinearMap.ext fun _ ↦ (ContinuousLinearMap.comp_apply _ _ _).trans (map_zero _)
      exact ⟨((hasDerivAt_const (0 : ℝ) (0 : ℂ →L[ℝ] E)).congr_of_eventuallyEq
        (Eventually.of_forall h0)).congr_deriv (ContinuousLinearMap.ext fun _ ↦ rfl), h0 0⟩
  exact σ.hasDerivAt_sectionInChart_sum_complexAntilinearPart
    (V := {a // a ∉ range x.domain.cylinders})
    (u := fun τ w' ↦ v.u τ (x.domain.spherePoint w'.1.prop w'.2)) (p := ⟨⟨a, ha⟩, z⟩)
    hγ.continuousAt continuous_const
    (fun α τ w' ↦ x.domain.segmentSphereTerm (x.start_lt_stop α) (fun z' ↦
      (x.markTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z'
        (v.u τ (x.domain.spherePoint w'.1.prop w'.2))).toLinearMap) w'.1.val w'.2)
    (fun α ↦ x.domain.segmentSphereTerm (x.start_lt_stop α) (fun z' ↦
      (x.markTermIn w α (x.e α) z' (γ 0) (m' α)).toLinearMap) a z)
    (fun α ↦ (hDα α).1) (fun α ↦ (hDα α).2)

/-- **The derivative of the mark terms on a sphere at a frozen structure.** Let `v` be a
variation of `x`, `a` a sphere of its domain and `J_a` the structure of the flow line at the point
of attachment of `a`. At the point `z` of `a`, the derivative at `τ = 0` (`StableMap.sectionDeriv`,
on the sphere components) of the family that sends `τ` to the sum over the data `α` of the
antilinear parts, for `J_a` at the value of `v.u τ`, of the mark terms of `v.e τ α` read on `a`
(`TrajectoryDomain.segmentSphereTerm`), is the sum of the antilinear parts, for `J_a` at the value
of `x.u`, of the mark terms of `x.e α` read on `a`, in the direction of the velocity at `0` of the
motion of the extra marks of `α` (`Variation.hasMFDerivAt_markDirection`). -/
theorem sectionDeriv_sphereMarkTerms (z : OnePoint ℂ) :
    StableMap.sectionDeriv (I := I)
      (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
      (fun τ w' ↦ v.u τ (x.domain.spherePoint w'.1.prop w'.2))
      (fun τ w' ↦ LinearMap.toContinuousLinearMap (∑ α : A, complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
          (OnePoint ℂ)).almostComplexStructureAt w'.2).toLinearMap
        ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
            (v.u τ (x.domain.spherePoint w'.1.prop w'.2))).toLinearMap
        (x.domain.segmentSphereTerm (x.start_lt_stop α) (fun z' ↦
          (x.markTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z'
            (v.u τ (x.domain.spherePoint w'.1.prop w'.2))).toLinearMap) w'.1.val w'.2)))
      ⟨⟨a, ha⟩, z⟩ =
      LinearMap.toContinuousLinearMap (∑ α : A, complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
          (OnePoint ℂ)).almostComplexStructureAt z).toLinearMap
        ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
            (x.u (x.domain.spherePoint ha z))).toLinearMap
        (x.domain.segmentSphereTerm (x.start_lt_stop α) (fun z' ↦
          (x.markTermIn w α (x.e α) z' (x.u (x.domain.spherePoint ha z))
            (ContinuousLinearMap.pi (fun j ↦ x.markDirectionL α j ∘L
              fderiv ℝ (v.displacement (x.extraMarkPoint α j)) 0) 1)).toLinearMap) a z)) := by
  rw [StableMap.sectionDeriv_eq_deriv_self
    (v.contMDiff_u_apply (x.domain.spherePoint ha z)).continuous.continuousAt,
    (v.hasDerivAt_sectionInChart_sphereMarkTerms w ha z).deriv]
  -- The value of `v.u 0` at the point is that of `x.u`; it also occurs in the types of the
  -- tangent spaces, so it is generalized before the substitution.
  have h0 : v.u 0 (x.domain.spherePoint ha z) = x.u (x.domain.spherePoint ha z) :=
    congrFun v.u_zero _
  generalize v.u 0 (x.domain.spherePoint ha z) = y₀ at h0 ⊢
  subst h0
  rfl

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
