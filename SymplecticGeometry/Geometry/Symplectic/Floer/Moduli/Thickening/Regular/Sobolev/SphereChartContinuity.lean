/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MarkTerm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation
public import SymplecticGeometry.Geometry.Symplectic.StableMap.SectionDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Deriv.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.SphereFrozenTerm
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic
import SymplecticGeometry.Geometry.Symplectic.StableMap.Linearization

/-!
# Continuity in a chart of the differential plus the regular terms on a sphere

Let `v` be a variation of a thickened Floer trajectory `x`, `a` a sphere of its domain and `z` a
point of it. Along `v`, the sphere linearization (`ThickenedTrajectory.sphereLinearization`)
differentiates the family `τ ↦ ½ (L τ + J ∘ L τ ∘ j)`, where `L τ` is the differential at `z` of
`v.u τ` on the sphere plus the regular terms
`x.regSphereTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) ha z` of the data.
To split off the motion of the structure `J`, which follows the flow lines,
`StableMap.sectionDeriv_eq_sectionDeriv_add_smul_mfderiv_comp` asks that the reading of `L` in
the chart of `M` at `v.u 0 (x.domain.spherePoint ha z)` be continuous at `τ = 0`. This file
proves it (`ThickenedTrajectory.continuousAt_sectionInChart_mfderiv_add_regSphereTerm`), term by
term:

* the differential, by `StableMap.differentiableAt_sectionInChart_mfderiv`, since the family of
  maps on the spheres is smooth (`Variation.isSmoothFamily_sphere`);
* the perturbation term of each datum (`ThickeningDatum.spherePerturbation`), which depends on
  the map only through its value at the point (`ThickeningDatum.spherePerturbation_eq_const`), is
  smooth in that value (`ThickeningDatum.contMDiff_spherePerturbation_tangentBundle`) and linear
  in the vector, which moves continuously (`Variation.contDiff_e`);
* the mark term of each datum (`ThickenedTrajectory.markTerm`), which vanishes off the segment of
  the datum, is linear in the vector, and for a fixed vector has a derivative at `0`
  (`Variation.hasDerivAt_markTerm`).

Both linear families are continuous at `0` as maps into continuous linear maps, since the
obstruction spaces are finite-dimensional (Mathlib's `continuousAt_clm_apply`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open AlgebraicTopology HomotopyGroup Set TauCeti Filter
open scoped Manifold Topology TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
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
  {x : ThickenedTrajectory σ p q β h 𝔰 A} (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))
  {a : x.domain.V} (ha : a ∉ range x.domain.cylinders) (v : x.Variation) (z : OnePoint ℂ)

/-- The perturbation term of a datum along a variation, read in the chart at
`v.u 0 (spherePoint ha z)`, is continuous at `0`. -/
private theorem continuousAt_sectionInChart_spherePerturbation (α : A) :
    ContinuousAt (StableMap.sectionInChart (I := I)
      (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
      (v.u 0 (x.domain.spherePoint ha z))
      (fun τ p ↦ v.u τ (x.domain.spherePoint p.1.prop p.2))
      (fun τ p ↦ LinearMap.toContinuousLinearMap
        (α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) (v.e τ α) (x.φ α) (v.u τ)
          p.1.prop p.2))
      ⟨⟨a, ha⟩, z⟩) 0 := by
  set γ : ℝ → M := fun τ ↦ v.u τ (x.domain.spherePoint ha z)
  set T : ∀ q : M, TangentSpace I q →L[ℝ] E :=
    fun q ↦ (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ q
  have hγ : ContinuousAt γ 0 := (v.isSmoothFamily_sphere.continuous ⟨⟨a, ha⟩, z⟩).continuousAt
  -- The term of a vector `e` at the constant map with value `q`, read through `T q`.
  set G : α.val.2.E → M → ℂ →L[ℝ] E := fun e q ↦ T q ∘L LinearMap.toContinuousLinearMap
    (α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α) (fun _ ↦ q) ha z)
  have hG (e : α.val.2.E) : ContinuousAt (fun τ ↦ G e (γ τ)) 0 := by
    let S := DomainDependentHomSection.ofContMDiffTangentBundle
      (fun q : OnePoint ℂ × M ↦ LinearMap.toContinuousLinearMap
        (α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α) (fun _ ↦ q.2)
          ha q.1))
      (α.val.2.contMDiff_spherePerturbation_tangentBundle (x.start_lt_stop α) (x.marking α) e
        (x.φ α) ha)
    have hS := (S.contMDiffOn_continuousLinearMapAt_comp_tangentHom z (γ 0)).continuousOn
    refine ((hS.continuousAt ((chartAt E (γ 0)).open_source.mem_nhds
      (mem_chart_source E (γ 0)))).comp hγ).congr (Eventually.of_forall fun τ ↦ ?_)
    exact congrArg (T (γ τ) ∘L ·)
      (DomainDependentHomSection.tangentHom_ofContMDiffTangentBundle _ _ (z, γ τ))
  -- The family of linear maps `e ↦ G e (γ τ)`, continuous at `0`.
  let c : ℝ → α.val.2.E →L[ℝ] ℂ →L[ℝ] E := fun τ ↦ LinearMap.toContinuousLinearMap
    { toFun := fun e ↦ G e (γ τ)
      map_add' := fun e e' ↦ ContinuousLinearMap.ext fun u ↦ by
        simp only [G]
        rw [ThickeningDatum.spherePerturbation_add]
        exact map_add (T (γ τ)) _ _
      map_smul' := fun r e ↦ ContinuousLinearMap.ext fun u ↦ by
        simp only [G]
        rw [ThickeningDatum.spherePerturbation_smul]
        exact map_smul (T (γ τ)) r _ }
  have hc' : ContinuousAt c 0 := continuousAt_clm_apply.2 hG
  refine (hc'.clm_apply ((continuous_apply α).comp v.contDiff_e.continuous).continuousAt).congr ?_
  filter_upwards [StableMap.sectionInChart_eventuallyEq_continuousLinearMapAt_comp_self
    (I := I) (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
    (u := fun τ p ↦ v.u τ (x.domain.spherePoint p.1.prop p.2))
    (s := fun τ p ↦ LinearMap.toContinuousLinearMap
        (α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) (v.e τ α) (x.φ α) (v.u τ)
          p.1.prop p.2)) (z := ⟨⟨a, ha⟩, z⟩) hγ] with τ hτ
  rw [hτ]
  -- The term at `v.u τ` is that at the constant map with value `γ τ`.
  simp only [c, G, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_apply]
  rw [ThickeningDatum.spherePerturbation_eq_const _ _ _ _ (v.u τ)]
  rfl

/-- The mark term of a datum along a variation, read on the sphere `a` and in the chart at
`v.u 0 (spherePoint ha z)`, is continuous at `0`. -/
private theorem continuousAt_sectionInChart_segmentSphereTerm (α : A) :
    ContinuousAt (StableMap.sectionInChart (I := I)
      (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
      (v.u 0 (x.domain.spherePoint ha z))
      (fun τ p ↦ v.u τ (x.domain.spherePoint p.1.prop p.2))
      (fun τ p ↦ LinearMap.toContinuousLinearMap
        (x.domain.segmentSphereTerm (x.start_lt_stop α)
          (fun z' ↦ (x.markTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z'
            (v.u τ (x.domain.spherePoint p.1.prop p.2))).toLinearMap) p.1.val p.2))
      ⟨⟨a, ha⟩, z⟩) 0 := by
  set γ : ℝ → M := fun τ ↦ v.u τ (x.domain.spherePoint ha z)
  by_cases hvs : a ∈ x.domain.segmentSet (x.start α) (x.stop α)
  swap
  · refine (continuousAt_const (y := (0 : ℂ →L[ℝ] E))).congr (Eventually.of_forall fun τ ↦ ?_)
    rw [StableMap.sectionInChart_def]
    beta_reduce
    rw [TrajectoryDomain.segmentSphereTerm_of_notMem _ hvs, map_zero]
    exact (ContinuousLinearMap.comp_zero _).symm
  set T : ∀ q : M, TangentSpace I q →L[ℝ] E :=
    fun q ↦ (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ q
  set pz : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ :=
    ⟨(⟨a, hvs⟩ : x.domain.segmentSet (x.start α) (x.stop α)), z⟩
  have hγd : MDifferentiableAt 𝓘(ℝ) I γ 0 :=
    (v.isSmoothFamily_sphere.contMDiff_apply_left ⟨⟨a, ha⟩, z⟩).mdifferentiableAt (by simp)
  -- The family of linear maps `f ↦ T (γ τ) ∘ markTerm f`, continuous at `0`.
  let c : ℝ → α.val.2.E →L[ℝ] ℂ →L[ℝ] E := fun τ ↦ LinearMap.toContinuousLinearMap
    { toFun := fun f ↦ T (γ τ) ∘L
        x.markTerm w α f (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) pz (γ τ)
      map_add' := fun f f' ↦ ContinuousLinearMap.ext fun u ↦ by
        rw [markTerm_add]
        exact map_add (T (γ τ)) _ _
      map_smul' := fun r f ↦ ContinuousLinearMap.ext fun u ↦ by
        rw [markTerm_smul]
        exact map_smul (T (γ τ)) r _ }
  have hc' : ContinuousAt c 0 :=
    continuousAt_clm_apply.2 fun f ↦ (v.hasDerivAt_markTerm w α f hγd pz).continuousAt
  refine (hc'.clm_apply ((continuous_apply α).comp v.contDiff_e.continuous).continuousAt).congr ?_
  filter_upwards [StableMap.sectionInChart_eventuallyEq_continuousLinearMapAt_comp_self
    (I := I) (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
    (u := fun τ p ↦ v.u τ (x.domain.spherePoint p.1.prop p.2))
    (s := fun τ p ↦ LinearMap.toContinuousLinearMap
      (x.domain.segmentSphereTerm (x.start_lt_stop α)
        (fun z' ↦ (x.markTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z'
          (v.u τ (x.domain.spherePoint p.1.prop p.2))).toLinearMap) p.1.val p.2))
    (z := ⟨⟨a, ha⟩, z⟩) hγd.continuousAt] with τ hτ
  rw [hτ]
  simp only [c, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    TrajectoryDomain.segmentSphereTerm_of_mem _ hvs]
  rfl

/-- **The differential plus the regular terms on a sphere is continuous in a chart along a
variation.** Let `v` be a variation of a thickened trajectory `x`, `a` a sphere of its domain and
`z` a point of it. Let `L τ` be the differential at `z` of `v.u τ` on the sphere plus the sum over
the data `α` of the regular terms
`x.regSphereTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) ha z`, as continuous
linear maps into the tangent space of `M` at `v.u τ (x.domain.spherePoint ha z)`. Then the reading
of `L` in the extended chart of `M` at `v.u 0 (x.domain.spherePoint ha z)` is continuous at
`τ = 0`. -/
theorem continuousAt_sectionInChart_mfderiv_add_regSphereTerm :
    ContinuousAt (StableMap.sectionInChart (I := I)
      (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
      (v.u 0 (x.domain.spherePoint ha z))
      (fun τ p ↦ v.u τ (x.domain.spherePoint p.1.prop p.2))
      (fun τ p ↦ mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ v.u τ (x.domain.spherePoint p.1.prop y)) p.2 +
        ∑ α : A, LinearMap.toContinuousLinearMap
          (x.regSphereTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) p.1.prop
            p.2))
      ⟨⟨a, ha⟩, z⟩) 0 := by
  rw [StableMap.sectionInChart_add, StableMap.sectionInChart_sum]
  refine ContinuousAt.add ?_ (tendsto_finsetSum _ fun α _ ↦ ?_)
  · exact (StableMap.differentiableAt_sectionInChart_mfderiv
      (u := fun τ (p : Σ _ : {a // a ∉ range x.domain.cylinders}, OnePoint ℂ) ↦
        v.u τ (x.domain.spherePoint p.1.prop p.2))
      (v.isSmoothFamily_sphere.contMDiffAt (n := 2) ⟨a, ha⟩ (0, z))).continuousAt
  · simp only [regSphereTerm_def, map_add]
    rw [StableMap.sectionInChart_add]
    exact (continuousAt_sectionInChart_spherePerturbation ha v z α).add
      (continuousAt_sectionInChart_segmentSphereTerm w ha v z α)

end ThickenedTrajectory

end Floer

end SymplecticGeometry
