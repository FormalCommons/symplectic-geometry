/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Sobolev.Cylinder.RestrictSeminorm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.ReadBack

/-!
# The seminorms of the cylinder cores of the glued domain

Let `x` be a thickened trajectory, `g : x.GluingParam` a gluing parameter, `ρ₀` a radius and
`i` a cylinder of `x.domain`. In the coordinates `(s, t)` the core of the cylinder is the set
`g.cylinderCore ρ₀ i ⊆ ℝ × ℝ` (`Gluing/ReadBack.lean`). On the cylinders, the weighted realization
`x.sobolevL` measures sections by elements of Tau Ceti's `TauCeti.CylinderSobolev.W1p F r`,
`L^r` jets `(ζ, ∂_s ζ, ∂_t ζ)` for the measure `stripMeasure` on `ℝ × [0, 1]`, and one-forms by
elements of `Lp F r stripMeasure`. The seminorms that measure both on the core only are the
general seminorms on a set applied to the core:

* `MeasureTheory.Lp.restrictSeminorm ℝ (g.cylinderCore ρ₀ i)` on `Lp F r stripMeasure`, the
  `L^r` norm on the core;
* `TauCeti.CylinderSobolev.W1p.restrictSeminorm F r (g.cylinderCore ρ₀ i)` on `W1p F r`, the
  `L^r` norm of the jet on the core.

Their API (the value as an `eLpNorm` for `stripMeasure` restricted to the core, the dependence on
the values on the core only, the bound by the norm) is in the files of these seminorms. This file
connects them with the read-back of `Gluing/ReadBack.lean` through a family of linear
isomorphisms `Φ : ℝ × ℝ → F ≃L[ℝ] E`, such as the frame `(Φ i).toEquiv` of `x.sobolevL`, which
reads tangent vectors in `F`, and a weight `κ : ℝ → ℝ`, such as the weight of `x.sobolevDomain`:
an element of `W1p F r` measures a section `ξ` of the glued domain with values in `E` on the core
when its value agrees there with `q ↦ e^{κ(q.1)} (Φ q)⁻¹ (g.cylinderCoreSection hr ρ₀ i ξ q)`,
and an element of `Lp F r stripMeasure` measures a one-form `η` when it agrees there with
`q ↦ e^{κ(q.1)} (Φ q)⁻¹ (g.cylinderCoreForm hr ρ₀ i η q (1, 0))`, the value of the read-back on
`∂_s` (for a `(0,1)`-form its value on `∂_t` follows, by
`GluingParam.cylinderCoreForm_apply_zero_one`). The weight `κ = 0` gives the unweighted
read-back, and at the parameter `0` the relation for sections is the one that
`GluingParam.fst_ae_eq_cylinderCoreSection_of_sobolevEvalL` (`Gluing/ZeroRepresentative.lean`)
proves for the cylinder components of `x.sobolevDomain`. Two
such elements have the same seminorm (`lpRestrictSeminorm_cylinderCore_eq_of_cylinderCoreForm`),
and so do two elements of `W1p` (`w1pRestrictSeminorm_cylinderCore_eq_of_cylinderCoreSection`):
their derivatives then agree almost everywhere on the core too, by Stampacchia's theorem, as
`TauCeti.CylinderSobolev.W1p.restrictSeminorm_eq_of_fst_ae_eq` says. Both proofs apply that lemma
and its `Lᵖ` analogue `MeasureTheory.Lp.restrictSeminorm_eq_of_ae_eq` to the read-back, extended
by `0` off the core.

Following [Pardon2016], §C.4, each old component of the glued curve keeps its own scale: the later
steps sum these seminorms, and those of the sphere cores, into the norms of the glued domain.

## Main results

* `GluingParam.lpRestrictSeminorm_cylinderCore_eq_of_cylinderCoreForm`,
  `GluingParam.w1pRestrictSeminorm_cylinderCore_eq_of_cylinderCoreSection`:
  the seminorms of the core depend only on the read-backs.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4.
-/

public noncomputable section

open MeasureTheory TauCeti
open StripSobolev (stripMeasure)
open scoped ENNReal Manifold

namespace SymplecticGeometry

namespace Floer

namespace ThickenedTrajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}
  {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}

namespace GluingParam

variable (g : x.GluingParam)

section ReadBack

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord
    g.deformDomain.specialVector (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
  {ρ₀ : ℝ} {i : Fin (x.domain.length + 1)} (Φ : ℝ × ℝ → F ≃L[ℝ] E) {κ : ℝ → ℝ}
  {r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- **The `L^r` seminorm on the core of a cylinder measures the read-back of a one-form**: two
elements `f`, `f'` of `Lp F r stripMeasure` that both agree almost everywhere on the core with the
weighted read-back `q ↦ e^{κ(q.1)} (Φ q)⁻¹ (g.cylinderCoreForm hr ρ₀ i η q (1, 0))` of a
one-form `η` of the glued domain with values in `E`, read in the isomorphisms `Φ`, have the same
seminorm. -/
theorem lpRestrictSeminorm_cylinderCore_eq_of_cylinderCoreForm
    {η : ∀ _ z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E} {f f' : Lp F r stripMeasure}
    (hf : ∀ᵐ q ∂stripMeasure.restrict (g.cylinderCore ρ₀ i), ∀ hq : q ∈ g.cylinderCore ρ₀ i,
      f q = Real.exp (κ q.1) • (Φ q).symm (g.cylinderCoreForm hr ρ₀ i η ⟨q, hq⟩ (1, 0)))
    (hf' : ∀ᵐ q ∂stripMeasure.restrict (g.cylinderCore ρ₀ i), ∀ hq : q ∈ g.cylinderCore ρ₀ i,
      f' q = Real.exp (κ q.1) • (Φ q).symm (g.cylinderCoreForm hr ρ₀ i η ⟨q, hq⟩ (1, 0))) :
    Lp.restrictSeminorm ℝ (g.cylinderCore ρ₀ i) f =
      Lp.restrictSeminorm ℝ (g.cylinderCore ρ₀ i) f' := by
  -- The read-back is defined on the core only; extend it by `0`.
  classical
  refine Lp.restrictSeminorm_eq_of_ae_eq ℝ (φ := fun q ↦ if hq : q ∈ g.cylinderCore ρ₀ i then
    Real.exp (κ q.1) • (Φ q).symm (g.cylinderCoreForm hr ρ₀ i η ⟨q, hq⟩ (1, 0)) else 0) ?_ ?_ <;>
  filter_upwards [hf, hf', ae_restrict_mem (g.measurableSet_cylinderCore ρ₀ i)]
    with q h h' hq <;>
  simp only [hq, ↓reduceDIte, h hq, h' hq]

/-- **The `W^{1,r}` seminorm on the core of a cylinder measures the read-back of a section**: two
elements `ζ`, `ζ'` of `W1p F r` whose values both agree almost everywhere on the core with the
weighted read-back `q ↦ e^{κ(q.1)} (Φ q)⁻¹ (g.cylinderCoreSection hr ρ₀ i ξ q)` of a section `ξ`
of the glued domain with values in `E`, read in the isomorphisms `Φ`, have the same seminorm. -/
theorem w1pRestrictSeminorm_cylinderCore_eq_of_cylinderCoreSection
    {ξ : NodalGluing.GluedCurve (g.glueDomain hr).data → E} {ζ ζ' : CylinderSobolev.W1p F r}
    (hζ : ∀ᵐ q ∂stripMeasure.restrict (g.cylinderCore ρ₀ i), ∀ hq : q ∈ g.cylinderCore ρ₀ i,
      ((ζ : Lp (F × F × F) r stripMeasure) q).1 =
        Real.exp (κ q.1) • (Φ q).symm (g.cylinderCoreSection hr ρ₀ i ξ ⟨q, hq⟩))
    (hζ' : ∀ᵐ q ∂stripMeasure.restrict (g.cylinderCore ρ₀ i), ∀ hq : q ∈ g.cylinderCore ρ₀ i,
      ((ζ' : Lp (F × F × F) r stripMeasure) q).1 =
        Real.exp (κ q.1) • (Φ q).symm (g.cylinderCoreSection hr ρ₀ i ξ ⟨q, hq⟩)) :
    CylinderSobolev.W1p.restrictSeminorm F r (g.cylinderCore ρ₀ i) ζ =
      CylinderSobolev.W1p.restrictSeminorm F r (g.cylinderCore ρ₀ i) ζ' := by
  have := (Φ 0).toLinearEquiv.symm.finiteDimensional
  -- The read-back is defined on the core only; extend it by `0`.
  classical
  refine CylinderSobolev.W1p.restrictSeminorm_eq_of_fst_ae_eq (φ := fun q ↦
    if hq : q ∈ g.cylinderCore ρ₀ i then
      Real.exp (κ q.1) • (Φ q).symm (g.cylinderCoreSection hr ρ₀ i ξ ⟨q, hq⟩) else 0) ?_ ?_ <;>
  filter_upwards [hζ, hζ', ae_restrict_mem (g.measurableSet_cylinderCore ρ₀ i)]
    with q h h' hq <;>
  simp only [hq, ↓reduceDIte, h hq, h' hq]

end ReadBack

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
