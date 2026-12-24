/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.SectionDeriv
public import SymplecticGeometry.LinearAlgebra.Complex.LinearPart
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import SymplecticGeometry.Analysis.Normed.Operator.ComplexLinearPart
import SymplecticGeometry.Geometry.Symplectic.Floer.Chart
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.ChartRegularity
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# The derivative of a sum of antilinear parts on a sphere

Let `σ : Floer.JHSimplex ω n` be a family of Floer data over a simplex, `u τ` a family of maps
from a disjoint union of spheres to `M`, and `g τ` a continuous family of points of the simplex.
This file computes the derivative at `τ = 0` of the chart reading
(`StableMap.sectionInChart`) of a finite sum of antilinear parts, for the structures
`σ.J (g τ)`, of terms `t i τ` from the tangent spaces of the spheres to those of `M`, when the
readings of the terms in a trivialization vanish at `τ = 0`. Then the motion of the structure
does not enter, and the derivative is the sum of the antilinear parts of the derivatives of the
terms.

The thickened operator of a Floer trajectory on a sphere adds such antilinear parts to the
Cauchy–Riemann section ([Pardon2016], §10 and Appendix C), and this lemma computes the
derivatives of the mark terms (`Sobolev/SphereMarkDeriv.lean`) and of the moving terms
(`MovingPullback/Deriv/Sphere.lean`) along a variation.

## Main results

* `Floer.JHSimplex.hasDerivAt_sectionInChart_sum_complexAntilinearPart`: on a disjoint union of
  spheres, the chart reading of a finite sum of antilinear parts, for a continuous family
  `σ.J (g τ)` of structures of the simplex, of terms whose readings in the trivialization vanish
  at `0` has at `0` the derivative given by the antilinear parts of their derivatives.

## Proof

Let `γ τ` be the value of `u τ` at the point. Read in the trivialization of the tangent bundle of
`M` at `γ 0`, the antilinear part for `σ.J (g τ)` at `γ τ` becomes the antilinear part for that
structure read in the chart, which is continuous in `τ`
(`TauCeti.Floer.isComplexLinear_continuousLinearMapAt_almostComplexInChartAt`,
`Floer.JHSimplex.contDiffOn_almostComplexInChartAt_J_comp`), applied to the sum `D τ` of the
readings of the terms. Since `D 0 = 0`, the motion of the structure does not enter
(`HasFDerivWithinAt.clm_apply_of_eq_zero`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open Set TauCeti Filter
open scoped Manifold Topology TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

variable [I.Boundaryless]

namespace JHSimplex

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

end Floer

end SymplecticGeometry

end
