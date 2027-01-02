/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Sobolev.Cylinder.DiscEndForm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.CylinderNodeForm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.Realization
public import SymplecticGeometry.MeasureTheory.Function.LpSpace.LinearLift

/-!
# The cylinder side of a bubble node in the weighted end space of one-forms

Let `x` be a thickened trajectory, `g : x.GluingParam` a gluing parameter with radii `hr` that fit
the necks, `Ψ` a frame of the glued domain, `e` a branch of `x.domain`, `i` a cylinder with a frame
`Φ`, `κ` a weight, `0 < ρ₀` and `1 ≤ r < ∞`. An element `η` of the codomain
`ThickenedTrajectory.SobolevFormProduct F 𝒜 r` of the weighted realization `x.sobolevL Φ 𝒜 κ r`
has the component `η.1 i ∈ Lp F r stripMeasure` on the cylinder `i`. This file turns it, linearly
in `η`, into an element of the weighted end space `SymplecticGeometry.endFormSpace F r δ` of
one-forms, `δ = 1 - 2 / r`: the one-form `GluingParam.cylinderNodeForm` of a representative of
`η.1 i`, read in the centred coordinate of `e` and in the frame `Ψ`, pulled back along the neck
coordinates `Complex.neckExp ρ₀`.

The representative is `MeasureTheory.Lp.linearLift ℝ (η.1 i)`, a representative chosen linearly in
`η.1 i`, so that the map is linear on the nose and not only almost everywhere. Its weighted end
norm is bounded by a constant times `‖η.1 i‖`:
`SymplecticGeometry.endFormENorm_comp_fderiv_neckExp_le` bounds it by the `Lʳ`
norm of the one-form on the closed disc of radius `ρ₀`, and
`GluingParam.exists_eLpNorm_cylinderNodeForm_le` bounds that by the `Lʳ` norm of the
representative, which is that of `η.1 i`. This needs the hypotheses of that lemma: the Möbius
transformation `g.sideMoebius e` sends the closed disc into `ℂ \ {0}`, the weight `κ` is
continuous, and the change of frame from `Φ` to `Ψ` is continuous on the disc. The map takes
them as arguments.

At the gluing parameter `0`, for a bubble node whose source is the cylinder `i`, this element
agrees almost everywhere on the end with the framed read-back `GluingParam.neckFrameForm` of any
one-form of the glued domain related to `η.1 i` as
`GluingParam.ae_eq_glueCylinderForm_zero_of_coreClass` takes it, and whose reading in `Φ`
is a `(0,1)`-form near the node
(`GluingParam.ae_neckFrameForm_zero_eq_cylinderNodeForm_comp`). So it is the cylinder side of the
bubble node of the representatives of `η`; its sphere side is built from the sphere components.

## Main definitions

* `GluingParam.cylinderNodeEndFormL`: the element of `endFormSpace F r (1 - 2 / r)` given by the
  cylinder component of `η`, linear in `η`.

## Main results

* `GluingParam.exists_endFormSeminorm_cylinderNodeEndFormL_le`: its weighted end seminorm is at
  most `C ‖η‖`, with `C` independent of `η` and of the sphere data `f`, `𝒜`.
* `GluingParam.ae_neckFrameForm_zero_eq_cylinderNodeEndFormL`: at the gluing parameter `0`, it
  agrees almost everywhere on the end with the framed read-back of a one-form of the glued domain
  that is related to the cylinder component of `η`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4 and §C.6: the weighted norms of
  one-forms near the nodes of the glued domain.
-/

public noncomputable section

open MeasureTheory Metric Set TauCeti NodalGluing
open TauCeti.StripSobolev (stripMeasure)
open scoped ENNReal NNReal Manifold TauCeti.ComplexManifold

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

open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
  {f : ∀ _ : {a : x.domain.V // a ∉ range x.domain.cylinders}, C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯}
  {𝒜 : ∀ a, FiniteBundleAtlas ℂ (OnePoint ℂ) G
    ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
        (f a)).Fiber}
  {r : ℝ≥0∞} [Fact (1 ≤ r)]

namespace GluingParam

/-! ### The one-form on the end, as a function -/

section General

variable (g : x.GluingParam)
  (hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord
    g.deformDomain.specialVector (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
  (Ψ : GluedCurve (g.glueDomain hr).data → F ≃L[ℝ] E)
  {i : Fin (x.domain.length + 1)} (Φ : x.CylinderFrame i F) (κ : ℝ → ℝ)
  (e : x.domain.Flag × Bool) (ρ₀ : ℝ)

variable (𝒜 r) in
/-- The one-form on the end `[0, ∞) × [0, 1]` of the cylinder component `η.1 i` of
`η`: the one-form `GluingParam.cylinderNodeForm` of the representative
`MeasureTheory.Lp.linearLift ℝ (η.1 i)`, pulled back along `Complex.neckExp ρ₀` by
`SymplecticGeometry.neckExpPullback`: its value at `p` is the one-form at `Complex.neckExp ρ₀ p`
composed with the derivative of `Complex.neckExp ρ₀` at `p`. It is linear in `η`. -/
def cylinderNodeEndFun :
    SobolevFormProduct F 𝒜 r →ₗ[ℝ] ℝ × ℝ → (ℝ × ℝ →L[ℝ] F) :=
  neckExpPullback F ρ₀ ∘ₗ g.cylinderNodeForm hr Ψ Φ κ e ∘ₗ Lp.linearLift ℝ ∘ₗ
    LinearMap.proj i ∘ₗ LinearMap.fst ℝ _ (SphereFormProduct 𝒜 r)

theorem cylinderNodeEndFun_apply (η : SobolevFormProduct F 𝒜 r) :
    g.cylinderNodeEndFun 𝒜 r hr Ψ Φ κ e ρ₀ η =
      neckExpPullback F ρ₀ (g.cylinderNodeForm hr Ψ Φ κ e (Lp.linearLift ℝ (η.1 i))) :=
  (rfl)

end General

/-! ### The element of the weighted end space and its bound -/

section Bound

variable {g : x.GluingParam}
  {hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord
    g.deformDomain.specialVector (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r}
  {Ψ : GluedCurve (g.glueDomain hr).data → F ≃L[ℝ] E}
  {i : Fin (x.domain.length + 1)} {Φ : x.CylinderFrame i F} {κ : ℝ → ℝ}
  {e : x.domain.Flag × Bool} {ρ₀ : ℝ}
  (hρ₀ : 0 < ρ₀) (hrt : r ≠ ⊤)
  (he : ∀ w ∈ closedBall (0 : ℂ) ρ₀, g.sideMoebius e • (w : OnePoint ℂ) ≠ OnePoint.infty ∧
      g.sideMoebius e • (w : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ))
  (hκ : Continuous κ)
  (hΦΨ : ContinuousOn (fun w ↦ ((Ψ (g.centeredIncl hr e w)).symm : E →L[ℝ] F).comp
    (Φ ((g.sideMoebius e).cylinderChart w))) (closedBall (0 : ℂ) ρ₀))

include hρ₀ hrt he hκ hΦΨ in
/-- **The weighted end norm of the one-form of the cylinder component is bounded**: under the
hypotheses of `GluingParam.exists_eLpNorm_cylinderNodeForm_le`, for `0 < ρ₀` and `r < ∞` there
is a finite constant `C` such that for every family `f` of maps of the sphere components, every
family `𝒜` of bundle atlases over them and every `η` in `SobolevFormProduct F 𝒜 r`, the weighted
end norm `endFormENorm r (1 - 2 / r)` of `g.cylinderNodeEndFun 𝒜 r hr Ψ Φ κ e ρ₀ η` is at most
`C` times the `Lʳ` norm of the cylinder component `η.1 i`. So `C` depends neither on `f` nor on
`𝒜` nor on `η`. -/
theorem exists_endFormENorm_cylinderNodeEndFun_le :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (f : ∀ _ : {a : x.domain.V // a ∉ range x.domain.cylinders},
        C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯)
      -- the type of `𝒜`, a family of bundle atlases over the spheres `f`, is that of the
      -- argument of `SobolevFormProduct`
      (𝒜 : _)
      (η : SobolevFormProduct (G := G) (f := f) F 𝒜 r),
      endFormENorm r (1 - 2 / r.toReal) (g.cylinderNodeEndFun 𝒜 r hr Ψ Φ κ e ρ₀ η) ≤
        C * eLpNorm (η.1 i) r stripMeasure := by
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_cylinderNodeForm_le he hκ hΦΨ (F := F) r
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  refine ⟨ENNReal.ofReal (ρ₀ / (2 * Real.pi * ρ₀ ^ 2) ^ r.toReal⁻¹) * C,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, fun _ 𝒜 η ↦ ?_⟩
  have hmeas := aestronglyMeasurable_cylinderNodeForm he hκ hΦΨ
    (Lp.aestronglyMeasurable_linearLift ℝ (η.1 i))
  rw [cylinderNodeEndFun_apply]
  calc _ ≤ ENNReal.ofReal (ρ₀ / (2 * Real.pi * ρ₀ ^ 2) ^ r.toReal⁻¹) *
        eLpNorm (g.cylinderNodeForm hr Ψ Φ κ e (Lp.linearLift ℝ (η.1 i))) r
          (volume.restrict (closedBall 0 ρ₀)) :=
        endFormENorm_comp_fderiv_neckExp_le hρ₀ hr0 hrt hmeas
    _ ≤ ENNReal.ofReal (ρ₀ / (2 * Real.pi * ρ₀ ^ 2) ^ r.toReal⁻¹) *
        (C * eLpNorm (η.1 i) r stripMeasure) := by
        gcongr
        rw [← Lp.eLpNorm_linearLift ℝ (η.1 i)]
        exact hle _ (Lp.aestronglyMeasurable_linearLift ℝ (η.1 i))
    _ = _ := (mul_assoc _ _ _).symm

variable (𝒜) in
/-- **The cylinder side of a bubble node in the weighted end space of one-forms**: for
`η` in the codomain of `x.sobolevL Φ 𝒜 κ r`, the element
`g.cylinderNodeEndFun 𝒜 r hr Ψ Φ κ e ρ₀ η` of `endFormSpace F r (1 - 2 / r)`, the one-form of a
representative of `η.1 i` read in the centred coordinate of `e` and in the frame `Ψ`, pulled back
along `Complex.neckExp ρ₀`. It is linear in `η`, and lies in that space by
`SymplecticGeometry.neckExpPullback_mem_endFormSpace`, since the one-form has finite `Lʳ` norm on
the disc by `GluingParam.exists_eLpNorm_cylinderNodeForm_le`, whose hypotheses it takes.

For the gluing parameter `0` and a bubble node whose source is the cylinder `i`, it agrees on the
end with the framed read-back of the one-forms of the glued domain related to `η.1 i`
(`GluingParam.ae_neckFrameForm_zero_eq_cylinderNodeEndFormL`). -/
def cylinderNodeEndFormL :
    SobolevFormProduct F 𝒜 r →ₗ[ℝ] endFormSpace F r (1 - 2 / r.toReal) :=
  (g.cylinderNodeEndFun 𝒜 r hr Ψ Φ κ e ρ₀).codRestrict _ fun η ↦ by
    obtain ⟨C, hC, hle⟩ := exists_eLpNorm_cylinderNodeForm_le he hκ hΦΨ (F := F) r
    have hm := Lp.aestronglyMeasurable_linearLift ℝ (η.1 i)
    rw [cylinderNodeEndFun_apply]
    refine neckExpPullback_mem_endFormSpace hρ₀ hrt
      (aestronglyMeasurable_cylinderNodeForm he hκ hΦΨ hm)
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top hC ?_) (hle _ hm))
    rw [Lp.eLpNorm_linearLift]
    exact Lp.eLpNorm_ne_top (η.1 i)

theorem coe_cylinderNodeEndFormL_apply (η : SobolevFormProduct F 𝒜 r) :
    (cylinderNodeEndFormL 𝒜 hρ₀ hrt he hκ hΦΨ η : ℝ × ℝ → (ℝ × ℝ →L[ℝ] F)) =
      g.cylinderNodeEndFun 𝒜 r hr Ψ Φ κ e ρ₀ η :=
  (rfl)

include hρ₀ hrt he hκ hΦΨ in
/-- **The weighted end seminorm of the cylinder side of a bubble node is bounded by the norm**:
under the hypotheses of `GluingParam.cylinderNodeEndFormL`, there is a constant `C ≥ 0` such
that `endFormSeminorm r (1 - 2 / r) (cylinderNodeEndFormL … η) ≤ C ‖η‖` for every family `f` of
maps of the sphere components, every family `𝒜` of bundle atlases over them and every `η` in the
codomain `SobolevFormProduct F 𝒜 r` of `x.sobolevL Φ 𝒜 κ r`. So `C` depends neither on `f` nor
on `𝒜` nor on `η`. -/
theorem exists_endFormSeminorm_cylinderNodeEndFormL_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ∀ _ : {a : x.domain.V // a ∉ range x.domain.cylinders},
        C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯)
      -- the type of `𝒜`, a family of bundle atlases over the spheres `f`, is that of the
      -- argument of `SobolevFormProduct`
      (𝒜 : _)
      (η : SobolevFormProduct (G := G) (f := f) F 𝒜 r),
      endFormSeminorm r (1 - 2 / r.toReal) (cylinderNodeEndFormL 𝒜 hρ₀ hrt he hκ hΦΨ η) ≤
        C * ‖η‖ := by
  obtain ⟨C, hC, hle⟩ :=
    exists_endFormENorm_cylinderNodeEndFun_le (G := G) hρ₀ hrt he hκ hΦΨ
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun _ 𝒜 η ↦ ?_⟩
  rw [endFormSeminorm_apply, coe_cylinderNodeEndFormL_apply]
  calc _ ≤ (C * eLpNorm (η.1 i) r stripMeasure).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hC (Lp.eLpNorm_ne_top (η.1 i))) (hle _ 𝒜 η)
    _ = C.toReal * ‖η.1 i‖ := by rw [ENNReal.toReal_mul, Lp.norm_def]
    _ ≤ C.toReal * ‖η‖ := by gcongr; exact η.norm_fst_apply_le i

end Bound

/-! ### Agreement with the framed read-back at the gluing parameter `0` -/

variable (hr : ∃ r, (0 : x.GluingParam).deformDomain.NeckDiscs
    (0 : x.GluingParam).deformDomain.centeredCoord (0 : x.GluingParam).deformDomain.specialVector
    ((0 : x.GluingParam).deformDomain.glueParam (0 : x.GluingParam).glueBreakParam
      (0 : x.GluingParam).nodeParam) r)
  {Ψ : GluedCurve ((0 : x.GluingParam).glueDomain hr).data → F ≃L[ℝ] E}
  {i : Fin (x.domain.length + 1)} {Φ : x.CylinderFrame i F} {κ : ℝ → ℝ}
  {e : x.domain.Flag × Bool} {ρ₀ : ℝ}

/-- **At the gluing parameter `0`, the cylinder side of a bubble node is the framed read-back**:
let `e` be a branch whose source is the cylinder `x.domain.cylinders i`, and take the hypotheses of
`GluingParam.cylinderNodeEndFormL` for the gluing parameter `0`; write
`q = ((0 : x.GluingParam).sideMoebius e).cylinderChart`. Let `η` be in the codomain of
`x.sobolevL Φ 𝒜 κ r`, and `ζ` a one-form of the glued domain of the parameter `0` such that
`(Φ (q w))⁻¹ ∘ ζ` is a `(0,1)`-form at each point `exp (2π (q w))` of the class of the cylinder
`i` over the closed disc of radius `ρ₀`, and such that the component `η.1 i` agrees almost
everywhere, for the strip measure on a set `S` that contains the points
`((q w).1, Int.fract (q w).2)` of the disc, with the value of `ζ` on `∂_s` in the class of the
cylinder `i`, read in `Φ` and weighted by `e^{κ}`, as
`GluingParam.ae_eq_glueCylinderForm_zero_of_coreClass` takes it. Then the framed read-back
`GluingParam.neckFrameForm hr Ψ ρ₀ e ζ` agrees almost everywhere on the end with
`cylinderNodeEndFormL 𝒜 hρ₀ hrt he hκ hΦΨ η`. -/
theorem ae_neckFrameForm_zero_eq_cylinderNodeEndFormL (hρ₀ : 0 < ρ₀) (hrt : r ≠ ⊤)
    (hsrc : (serreGraph (0 : x.GluingParam).deformDomain.data).src e = x.domain.cylinders i)
    (he : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      (0 : x.GluingParam).sideMoebius e • (w : OnePoint ℂ) ≠ OnePoint.infty ∧
        (0 : x.GluingParam).sideMoebius e • (w : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ))
    (hκ : Continuous κ)
    (hΦΨ : ContinuousOn (fun w ↦ ((Ψ ((0 : x.GluingParam).centeredIncl hr e w)).symm :
        E →L[ℝ] F).comp (Φ (((0 : x.GluingParam).sideMoebius e).cylinderChart w)))
      (closedBall (0 : ℂ) ρ₀))
    {ζ : ∀ (_ : ((0 : x.GluingParam).glueDomain hr).V) (z : OnePoint ℂ),
      TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E}
    (hζ : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
      OnePoint.almostComplexStructure.IsZeroOneForm (V := fun _ ↦ F)
        (((Φ.toEquiv (((0 : x.GluingParam).sideMoebius e).cylinderChart w)).symm :
            E →L[ℝ] F).comp
          (ζ ((0 : x.GluingParam).coreClass hr (x.domain.cylinders i))
            ((Complex.cylinderExp
              ((((0 : x.GluingParam).sideMoebius e).cylinderChart w).1,
                ((((0 : x.GluingParam).sideMoebius e).cylinderChart w).2 :
                  AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ))))
    {S : Set (ℝ × ℝ)}
    (hS : MapsTo (fun w ↦ ((((0 : x.GluingParam).sideMoebius e).cylinderChart w).1,
      Int.fract (((0 : x.GluingParam).sideMoebius e).cylinderChart w).2)) (closedBall 0 ρ₀) S)
    (η : SobolevFormProduct F 𝒜 r)
    (hη : ∀ᵐ q ∂stripMeasure.restrict S,
      (η.1 i : ℝ × ℝ → F) q = Real.exp (κ q.1) • (Φ.toEquiv q).symm
        (ζ ((0 : x.GluingParam).coreClass hr (x.domain.cylinders i))
          ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)
          (OnePoint.cylinderExpDeriv q (1, 0)))) :
    (0 : x.GluingParam).neckFrameForm hr Ψ ρ₀ e ζ =ᵐ[cylinderEndMeasure]
      (cylinderNodeEndFormL 𝒜 hρ₀ hrt he hκ hΦΨ η : ℝ × ℝ → (ℝ × ℝ →L[ℝ] F)) := by
  have hf : ∀ᵐ q ∂stripMeasure.restrict S,
      Lp.linearLift ℝ (η.1 i) q = Real.exp (κ q.1) • (Φ.toEquiv q).symm
        (ζ ((0 : x.GluingParam).coreClass hr (x.domain.cylinders i))
          ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)
          (OnePoint.cylinderExpDeriv q (1, 0))) := by
    filter_upwards [ae_restrict_of_ae (Lp.linearLift_ae_eq ℝ (η.1 i)), hη] with q h₁ h₂
    rw [h₁, h₂]
  filter_upwards [ae_neckFrameForm_zero_eq_cylinderNodeForm_comp hr hρ₀ hsrc he hζ hS hf]
    with p hp
  rw [hp, coe_cylinderNodeEndFormL_apply, cylinderNodeEndFun_apply, neckExpPullback_apply]

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
