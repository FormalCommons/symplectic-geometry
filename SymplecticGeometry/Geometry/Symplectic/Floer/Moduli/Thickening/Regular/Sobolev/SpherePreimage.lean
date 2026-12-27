/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder

/-!
# Weighted preimages of smooth forms are smooth on the spheres

Let `x` be a thickened Floer trajectory and `sobolevL w Φ hf 𝒜 κ p` its weighted realization,
for `2 < p`. On a sphere `a` of the domain, the realization sends an element `u` of
`sobolevDomain Φ 𝒜 κ p` to the elliptic part `sphereSobolevSuccL (hf a) (𝒜 a) p 0` of its section
`ξ a`, plus the term of finite rank `sphereSobolevK` of `Q = sobolevPointEvalL Φ 𝒜 κ p u`. This
file shows that if that image is the Sobolev form of a smooth one-form `η`, then `ξ a` is the
Sobolev section of a smooth section `ξ₀` of `J_a.pullbackComplexStructure (f a)`, on which the
linearized operator of the frozen term gives `η` minus the smooth form
`x.sphereSplittingForm w G (hf a) Q`.

## Main results

* `Floer.ThickenedTrajectory.exists_contMDiffSection_of_sobolevL_snd_eq`: the statement above.

## Implementation notes

The proof is that of the sphere step of the library's
`SymplecticGeometry.StableMap.LinearizationSplitting.exists_linearization_eq_of_sobolevL_eq`
(`StableMap/Sobolev/Regularity.lean`), with the sphere component of the weighted realization in
place of a component of `StableMap.LinearizationSplitting.sobolevL`: by `sobolevL_apply` and
`coe_sphereSobolevK` the term of finite rank moves to the right-hand side, where it is the Sobolev
form of a smooth form, and the library's smooth range regularity
`TauCeti.IsRealCauchyRiemannOperator.exists_contMDiffSection_of_sobolevSuccL_eq_ofContMDiffSection`
(`Manifold/VectorBundle/Sobolev/CauchyRiemann/HigherOrder`) applies to `sphereSobolevSuccL`
(`sphereSobolevSuccL_def`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Lemma 9.2.9.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Theorem C.2.3.
-/

public noncomputable section

open Set TauCeti MeasureTheory

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

open scoped ContDiff ENNReal Manifold TauCeti.ComplexManifold VectorBundle.ComplexToReal

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
  (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))
  {Φ : ∀ i, x.CylinderFrame i F}
  {f : ∀ _ : {a : x.domain.V // a ∉ range x.domain.cylinders}, C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯}
  (hf : ∀ a y, f a y = x.u (x.domain.spherePoint a.property y))
  {𝒜 : ∀ a, FiniteBundleAtlas ℂ (OnePoint ℂ) G
    ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
        (f a)).Fiber}
  {κ : ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (2 < p)]

/-- **Weighted preimages of smooth forms are smooth on a sphere.** Let `2 < p`, `u` an element of
`sobolevDomain Φ 𝒜 κ p` and `a` a sphere of the domain of `x`. If the weighted realization
`sobolevL w Φ hf 𝒜 κ p` sends `u`, on `a`, to the Sobolev form of a smooth one-form `η` with values
in `J_a.pullbackComplexStructure (f a)`, then the section of `u` on `a` is the Sobolev section of
a smooth section `ξ₀` of that bundle, and the linearized operator at `f a` of the inhomogeneous
equation of the frozen term `x.sphereFrozenTerm a.property x.e` sends `ξ₀` to `η` minus the term
of finite rank `x.sphereSplittingForm w G (hf a)` at `sobolevPointEvalL Φ 𝒜 κ p u`. -/
theorem exists_contMDiffSection_of_sobolevL_snd_eq (u : sobolevDomain Φ 𝒜 κ p)
    (a : {a : x.domain.V // a ∉ range x.domain.cylinders})
    (η : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] G, fun y : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ]
      ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
          (f a)).Fiber y⟯)
    (hu : ((sobolevL w Φ hf 𝒜 κ p u).2 a : SobolevSection (𝒜 a).tangentHom volume p 0) =
      SobolevSection.ofContMDiffSection (𝒜 a).tangentHom volume p 0
        (ContMDiffSection.ofLE ENat.LEInfty.out η)) :
    ∃ ξ₀ : Cₛ^∞⟮𝓘(ℝ, ℂ); G,
        ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
            (f a)).Fiber⟯,
      u.val.2.1 a = SobolevSection.ofContMDiffSection (𝒜 a) volume p 1
          (ContMDiffSection.ofLE ENat.LEInfty.out ξ₀) ∧
        inhomogeneousLinearizedCauchyRiemannOperator (f a)
            (σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
              (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1))
            (x.sphereFrozenTerm a.property x.e) ξ₀ =
          ⇑(η - x.sphereSplittingForm w G (hf a) (sobolevPointEvalL Φ 𝒜 κ p u)) := by
  set Q := sobolevPointEvalL Φ 𝒜 κ p u
  -- The term of finite rank is the Sobolev form of a smooth form, so it moves to the right.
  have hD : (sphereSobolevSuccL (hf a) (𝒜 a) p 0 (u.val.2.1 a) :
        SobolevSection (𝒜 a).tangentHom volume p 0) =
      SobolevSection.ofContMDiffSection (𝒜 a).tangentHom volume p 0
        ⟨⇑(η - x.sphereSplittingForm w G (hf a) Q),
          (η - x.sphereSplittingForm w G (hf a) Q).contMDiff.of_le (by simp)⟩ := by
    have hi : (sphereSobolevSuccL (hf a) (𝒜 a) p 0 (u.val.2.1 a) :
          SobolevSection (𝒜 a).tangentHom volume p 0) +
        SobolevSection.ofContMDiffSection (𝒜 a).tangentHom volume p 0
          (ContMDiffSection.ofLE (by simp) (x.sphereSplittingForm w G (hf a) Q)) =
        SobolevSection.ofContMDiffSection (𝒜 a).tangentHom volume p 0
          (ContMDiffSection.ofLE ENat.LEInfty.out η) := by
      rwa [sobolevL_apply, Submodule.coe_add, coe_sphereSobolevK] at hu
    rw [eq_sub_of_add_eq hi, ← map_sub]
    refine congrArg _ (ContMDiffSection.ext fun y ↦ ?_)
    simp only [ContMDiffSection.coe_sub, ContMDiffSection.coe_ofLE, ContMDiffSection.coeFn_mk,
      Pi.sub_apply]
  rw [sphereSobolevSuccL_def] at hD
  obtain ⟨ξ₀, hξ₀, hDξ₀⟩ :=
    IsRealCauchyRiemannOperator.exists_contMDiffSection_of_sobolevSuccL_eq_ofContMDiffSection
      (A := 𝒜 a) (hD := isRealCauchyRiemannOperator_sphereFrozenTerm G (hf a))
      (hDs := contMDiffCovariantDerivativeOn_sphereFrozenTerm G (hf a)) (p := p) (k := 0)
      (ENNReal.one_lt_two.trans Fact.out) hD
  exact ⟨ξ₀, hξ₀.trans (congrArg _ (ContMDiffSection.ofLE_eq_mk _ _).symm), hDξ₀⟩

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
