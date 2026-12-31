/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.ReadBack
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Basic
public import TauCeti.Analysis.Sobolev.Cylinder

/-!
# The seminorms of the cylinder cores of the glued domain

Let `x` be a thickened trajectory, `g : x.GluingParam` a gluing parameter, `ρ₀` a radius and
`i` a cylinder of `x.domain`. In the coordinates `(s, t)` the core of the cylinder is the set
`g.cylinderCore ρ₀ i ⊆ ℝ × ℝ` (`Gluing/ReadBack.lean`). On the cylinders, the weighted realization
`x.sobolevL` measures sections by elements of Tau Ceti's `TauCeti.CylinderSobolev.W1p F r`,
`L^r` jets `(ζ, ∂_s ζ, ∂_t ζ)` for the measure `stripMeasure` on `ℝ × [0, 1]`, and one-forms by
elements of `Lp F r stripMeasure`. This file measures both on the core only:

* `GluingParam.cylinderCoreLpSeminorm ρ₀ i r`: the seminorm `f ↦ ‖f‖_{L^r(core)}` on
  `Lp F r stripMeasure`, the norm of the restriction of `f` to the core
  (Mathlib's `MeasureTheory.LpToLpRestrictCLM`);
* `GluingParam.cylinderCoreW1pSeminorm ρ₀ i r`: the seminorm on `W1p F r` that takes `ζ` to the
  `L^r` norm of its jet on the core, that is `cylinderCoreLpSeminorm` of the jet.

Both depend on `g` only through the core. Each is the `L^r` norm on the core of any function that
agrees with its argument almost everywhere on the core (`cylinderCoreLpSeminorm_eq_eLpNorm`,
`cylinderCoreLpSeminorm_congr`, and the same for `W1p`), and is at most the norm
(`cylinderCoreLpSeminorm_le_norm`, `cylinderCoreW1pSeminorm_le_norm`).

They meet the read-back of `Gluing/ReadBack.lean` through a frame `Φ : x.CylinderFrame i F`, the
frame `Φ i` of `x.sobolevL`, which reads tangent vectors in `F`: an element of `W1p F r` measures
a section `ξ` of the glued domain with values in `E` on the core when its value agrees there with
`q ↦ (Φ q)⁻¹ (g.cylinderCoreSection hr ρ₀ i ξ q)`, and an element of `Lp F r stripMeasure`
measures a one-form `η` when it agrees there with `q ↦ (Φ q)⁻¹ (g.cylinderCoreForm hr ρ₀ i η q
(1, 0))`, the value of the read-back on `∂_s` (for a `(0,1)`-form its value on `∂_t` follows,
by `GluingParam.cylinderCoreForm_apply_zero_one`). Two such elements have the same seminorm
(`cylinderCoreLpSeminorm_eq_of_cylinderCoreForm`), and for `W1p` so do two whose derivatives also
agree on the core (`cylinderCoreW1pSeminorm_eq_of_cylinderCoreSection`).

Following [Pardon2016], §C.4, each old component of the glued curve keeps its own scale: the later
steps sum these seminorms, and those of the sphere cores, into the norms of the glued domain.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.cylinderCoreLpSeminorm`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.cylinderCoreW1pSeminorm`: the `L^r`
  and `W^{1,r}` seminorms of the core of a cylinder.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.cylinderCoreLpSeminorm_congr`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.cylinderCoreW1pSeminorm_congr`: the
  seminorms depend only on the values on the core.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.cylinderCoreLpSeminorm_le_norm`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.cylinderCoreW1pSeminorm_le_norm`: the
  bounds by the norms.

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

/-! ### The `L^r` seminorm of the core of a cylinder -/

section Lp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (ρ₀ : ℝ) (i : Fin (x.domain.length + 1)) (r : ℝ≥0∞) [Fact (1 ≤ r)]

/-- **The `L^r` seminorm of the core of a cylinder**: on `Lp F r stripMeasure`, the seminorm that
takes `f` to the norm of its restriction to the core `g.cylinderCore ρ₀ i`, that is the `L^r` norm
of `f` for `stripMeasure` restricted to the core (`cylinderCoreLpSeminorm_eq_eLpNorm`). -/
def cylinderCoreLpSeminorm : Seminorm ℝ (Lp F r stripMeasure) :=
  (normSeminorm ℝ (Lp F r (stripMeasure.restrict (g.cylinderCore ρ₀ i)))).comp
    (LpToLpRestrictCLM (ℝ × ℝ) F ℝ stripMeasure r (g.cylinderCore ρ₀ i)).toLinearMap

theorem cylinderCoreLpSeminorm_def (f : Lp F r stripMeasure) :
    g.cylinderCoreLpSeminorm ρ₀ i r f =
      ‖LpToLpRestrictCLM (ℝ × ℝ) F ℝ stripMeasure r (g.cylinderCore ρ₀ i) f‖ :=
  (rfl)

/-- The `L^r` seminorm of the core of a cylinder is the `L^r` norm on the core. -/
theorem cylinderCoreLpSeminorm_eq_eLpNorm (f : Lp F r stripMeasure) :
    g.cylinderCoreLpSeminorm ρ₀ i r f =
      (eLpNorm f r (stripMeasure.restrict (g.cylinderCore ρ₀ i))).toReal := by
  rw [cylinderCoreLpSeminorm_def, Lp.norm_def, eLpNorm_congr_ae (LpToLpRestrictCLM_coeFn ℝ _ f)]

/-- The `L^r` seminorm of the core of a cylinder is the `L^r` norm on the core of any function
that agrees with its argument almost everywhere on the core. -/
theorem cylinderCoreLpSeminorm_eq_eLpNorm_of_ae_eq {f : Lp F r stripMeasure} {φ : ℝ × ℝ → F}
    (hf : f =ᵐ[stripMeasure.restrict (g.cylinderCore ρ₀ i)] φ) :
    g.cylinderCoreLpSeminorm ρ₀ i r f =
      (eLpNorm φ r (stripMeasure.restrict (g.cylinderCore ρ₀ i))).toReal := by
  rw [cylinderCoreLpSeminorm_eq_eLpNorm, eLpNorm_congr_ae hf]

/-- **The `L^r` seminorm of the core of a cylinder depends only on the values on the core**: two
elements of `Lp F r stripMeasure` that agree almost everywhere on the core have the same
seminorm. -/
theorem cylinderCoreLpSeminorm_congr {f f' : Lp F r stripMeasure}
    (h : f =ᵐ[stripMeasure.restrict (g.cylinderCore ρ₀ i)] f') :
    g.cylinderCoreLpSeminorm ρ₀ i r f = g.cylinderCoreLpSeminorm ρ₀ i r f' := by
  rw [cylinderCoreLpSeminorm_eq_eLpNorm_of_ae_eq g ρ₀ i r h, cylinderCoreLpSeminorm_eq_eLpNorm]

/-- The `L^r` seminorm of the core of a cylinder is at most the `L^r` norm. -/
theorem cylinderCoreLpSeminorm_le_norm (f : Lp F r stripMeasure) :
    g.cylinderCoreLpSeminorm ρ₀ i r f ≤ ‖f‖ := by
  rw [cylinderCoreLpSeminorm_eq_eLpNorm, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

end Lp

/-! ### The `W^{1,r}` seminorm of the core of a cylinder -/

section W1p

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (ρ₀ : ℝ) (i : Fin (x.domain.length + 1)) (r : ℝ≥0∞) [Fact (1 ≤ r)]

/-- **The `W^{1,r}` seminorm of the core of a cylinder**: on Tau Ceti's `W1p F r`, the seminorm
that takes `ζ` to the `L^r` norm on the core `g.cylinderCore ρ₀ i` of its jet
`(ζ, ∂_s ζ, ∂_t ζ)`, the seminorm `cylinderCoreLpSeminorm` of the jet. -/
def cylinderCoreW1pSeminorm : Seminorm ℝ (CylinderSobolev.W1p F r) :=
  (g.cylinderCoreLpSeminorm ρ₀ i r).comp (CylinderSobolev.W1p F r).subtype

@[simp]
theorem cylinderCoreW1pSeminorm_apply (ζ : CylinderSobolev.W1p F r) :
    g.cylinderCoreW1pSeminorm ρ₀ i r ζ =
      g.cylinderCoreLpSeminorm ρ₀ i r (ζ : Lp (F × F × F) r stripMeasure) :=
  (rfl)

/-- The `W^{1,r}` seminorm of the core of a cylinder is the `L^r` norm of the jet on the core. -/
theorem cylinderCoreW1pSeminorm_eq_eLpNorm (ζ : CylinderSobolev.W1p F r) :
    g.cylinderCoreW1pSeminorm ρ₀ i r ζ =
      (eLpNorm (ζ : Lp (F × F × F) r stripMeasure) r
        (stripMeasure.restrict (g.cylinderCore ρ₀ i))).toReal := by
  rw [cylinderCoreW1pSeminorm_apply, cylinderCoreLpSeminorm_eq_eLpNorm]

/-- **The `W^{1,r}` seminorm of the core of a cylinder depends only on the jets on the core**: two
elements of `W1p F r` whose jets agree almost everywhere on the core have the same seminorm. -/
theorem cylinderCoreW1pSeminorm_congr {ζ ζ' : CylinderSobolev.W1p F r}
    (h : (ζ : Lp (F × F × F) r stripMeasure) =ᵐ[stripMeasure.restrict (g.cylinderCore ρ₀ i)]
      (ζ' : Lp (F × F × F) r stripMeasure)) :
    g.cylinderCoreW1pSeminorm ρ₀ i r ζ = g.cylinderCoreW1pSeminorm ρ₀ i r ζ' := by
  rw [cylinderCoreW1pSeminorm_apply, cylinderCoreW1pSeminorm_apply,
    cylinderCoreLpSeminorm_congr g ρ₀ i r h]

/-- The `W^{1,r}` seminorm of the core of a cylinder is at most the `W^{1,r}` norm. -/
theorem cylinderCoreW1pSeminorm_le_norm (ζ : CylinderSobolev.W1p F r) :
    g.cylinderCoreW1pSeminorm ρ₀ i r ζ ≤ ‖ζ‖ := by
  rw [cylinderCoreW1pSeminorm_apply, ← Submodule.norm_coe]
  exact g.cylinderCoreLpSeminorm_le_norm ρ₀ i r _

end W1p

/-! ### The seminorms of the read-backs in a frame -/

section ReadBack

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord
    g.deformDomain.specialVector (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
  {ρ₀ : ℝ} {i : Fin (x.domain.length + 1)} (Φ : x.CylinderFrame i F) {r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- **The `L^r` seminorm of the core of a cylinder measures the read-back of a one-form**: two
elements `f`, `f'` of `Lp F r stripMeasure` that both agree almost everywhere on the core with the
read-back `q ↦ (Φ q)⁻¹ (g.cylinderCoreForm hr ρ₀ i η q (1, 0))` of a one-form `η` of the glued
domain with values in `E`, read in the frame `Φ`, have the same seminorm. -/
theorem cylinderCoreLpSeminorm_eq_of_cylinderCoreForm
    {η : ∀ _ z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E} {f f' : Lp F r stripMeasure}
    (hf : ∀ᵐ q ∂stripMeasure.restrict (g.cylinderCore ρ₀ i), ∀ hq : q ∈ g.cylinderCore ρ₀ i,
      f q = (Φ.toEquiv q).symm (g.cylinderCoreForm hr ρ₀ i η ⟨q, hq⟩ (1, 0)))
    (hf' : ∀ᵐ q ∂stripMeasure.restrict (g.cylinderCore ρ₀ i), ∀ hq : q ∈ g.cylinderCore ρ₀ i,
      f' q = (Φ.toEquiv q).symm (g.cylinderCoreForm hr ρ₀ i η ⟨q, hq⟩ (1, 0))) :
    g.cylinderCoreLpSeminorm ρ₀ i r f = g.cylinderCoreLpSeminorm ρ₀ i r f' := by
  refine g.cylinderCoreLpSeminorm_congr ρ₀ i r ?_
  filter_upwards [hf, hf', ae_restrict_mem (g.measurableSet_cylinderCore ρ₀ i)]
    with q h h' hq
  exact (h hq).trans (h' hq).symm

/-- **The `W^{1,r}` seminorm of the core of a cylinder measures the read-back of a section**: two
elements `ζ`, `ζ'` of `W1p F r` whose values both agree almost everywhere on the core with the
read-back `q ↦ (Φ q)⁻¹ (g.cylinderCoreSection hr ρ₀ i ξ q)` of a section `ξ` of the glued domain
with values in `E`, read in the frame `Φ`, and whose derivatives `(∂_s, ∂_t)` agree almost
everywhere on the core, have the same seminorm. -/
theorem cylinderCoreW1pSeminorm_eq_of_cylinderCoreSection
    {ξ : NodalGluing.GluedCurve (g.glueDomain hr).data → E} {ζ ζ' : CylinderSobolev.W1p F r}
    (hζ : ∀ᵐ q ∂stripMeasure.restrict (g.cylinderCore ρ₀ i), ∀ hq : q ∈ g.cylinderCore ρ₀ i,
      ((ζ : Lp (F × F × F) r stripMeasure) q).1 =
        (Φ.toEquiv q).symm (g.cylinderCoreSection hr ρ₀ i ξ ⟨q, hq⟩))
    (hζ' : ∀ᵐ q ∂stripMeasure.restrict (g.cylinderCore ρ₀ i), ∀ hq : q ∈ g.cylinderCore ρ₀ i,
      ((ζ' : Lp (F × F × F) r stripMeasure) q).1 =
        (Φ.toEquiv q).symm (g.cylinderCoreSection hr ρ₀ i ξ ⟨q, hq⟩))
    (hd : ∀ᵐ q ∂stripMeasure.restrict (g.cylinderCore ρ₀ i),
      ((ζ : Lp (F × F × F) r stripMeasure) q).2 = ((ζ' : Lp (F × F × F) r stripMeasure) q).2) :
    g.cylinderCoreW1pSeminorm ρ₀ i r ζ = g.cylinderCoreW1pSeminorm ρ₀ i r ζ' := by
  refine g.cylinderCoreW1pSeminorm_congr ρ₀ i r ?_
  filter_upwards [hζ, hζ', hd,
    ae_restrict_mem (g.measurableSet_cylinderCore ρ₀ i)] with q h h' hd hq
  exact Prod.ext ((h hq).trans (h' hq).symm) hd

end ReadBack

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
