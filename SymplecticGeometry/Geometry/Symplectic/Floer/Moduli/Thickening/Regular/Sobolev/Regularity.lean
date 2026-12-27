/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Linearization
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Fredholm
import SymplecticGeometry.Analysis.Sobolev.Strip.PeriodicDensity
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Density

/-!
# Regularity and the weighted Sobolev realization

Let `x` be a thickened Floer trajectory, `Φ` frames along its cylinders, `κ` an admissible weight
of rate `δ` (`SymplecticGeometry.Floer.ThickenedTrajectory.IsAdmissibleWeight`) and `2 < p < ∞`.
This file compares the regularity of `x`
(`SymplecticGeometry.Floer.ThickenedTrajectory.IsRegularAt`), which asks that the linearizations
reach smooth targets, with the surjectivity of the weighted Sobolev realization
`SymplecticGeometry.Floer.ThickenedTrajectory.sobolevL`.

* `SymplecticGeometry.Floer.ThickenedTrajectory.surjective_sobolevL_of_isRegularAt`: if `x` is
  regular, then `x.sobolevL w Φ hf 𝒜 κ p` is onto.

The range of `sobolevL` is closed, since `sobolevL` is Fredholm
(`SymplecticGeometry.Floer.ThickenedTrajectory.isFredholm_sobolevL`). Take on each cylinder `i` a
smooth map `g i : ℝ × ℝ → F`, of period one in `t` and zero for `|s|` large, and on each sphere `a`
a smooth `(0,1)`-form `σ a` with values in the pulled back bundle. Then the vector fields
`z ↦ Φ i z (e^{-κ(s)} g i z)` and the forms `σ a`, read in `TM`, are targets as `IsRegularAt`
asks for, so a variation `v` reaches
them, and `SymplecticGeometry.Floer.ThickenedTrajectory.sobolevL_of_variation` sends the element of
`sobolevDomain` that `v` defines to the classes of the `g i` and the Sobolev forms of the `σ a`.
These classes are dense in the codomain: on the cylinders by
`TauCeti.StripSobolev.dense_contDiff_periodic_eventually_eq_zero`, on the spheres by Tau Ceti's
`TauCeti.dense_ofContMDiffSection_zeroOneSobolevSections`. So the closed range is everything.

The proof follows that of
`SymplecticGeometry.StableMap.LinearizationSplitting.surjective_sobolevL_of_isRegularAt`
(`StableMap/Sobolev/Regularity`) for stable maps, with weighted spaces on the cylinders.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Lemma 9.2.9.
-/

public section

noncomputable section

open Bundle Set Filter MeasureTheory TauCeti SmoothAlmostComplexStructure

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
  (𝒜 : ∀ a, FiniteBundleAtlas ℂ (OnePoint ℂ) G
    ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
        (f a)).Fiber)
  {κ : ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (2 < p)]

/-- **A regular thickened trajectory has an onto weighted realization.** For an admissible weight
`κ` of rate `δ` and `2 < p < ∞`, if the thickened trajectory `x` is regular for the unfoldings `w`,
then its weighted Sobolev realization `x.sobolevL w Φ hf 𝒜 κ p` is surjective.

The argument is that of Pardon's proof of Lemma 9.2.9, as for stable maps in
`StableMap.LinearizationSplitting.surjective_sobolevL_of_isRegularAt`, with the weight `e^{κ}`
on the cylinders. -/
theorem surjective_sobolevL_of_isRegularAt {δ : ℝ} (hκ : IsAdmissibleWeight Φ κ δ) (hp : p ≠ ⊤)
    (hreg : x.IsRegularAt w) : Function.Surjective (sobolevL w Φ hf 𝒜 κ p) := by
  have hclosed := (isFredholm_sobolevL w hf 𝒜 hκ hp).isClosed_range
  -- On each cylinder, the classes of smooth maps of period one in `t`, zero for `|s|` large.
  set D₁ : Set (Lp F p StripSobolev.stripMeasure) := {y | ∃ g : ℝ × ℝ → F,
    y =ᵐ[StripSobolev.stripMeasure] g ∧ ContDiff ℝ ∞ g ∧ (∀ s t, g (s, t + 1) = g (s, t)) ∧
      ∃ R, ∀ z : ℝ × ℝ, R ≤ |z.1| → g z = 0}
  -- On each sphere, the Sobolev forms of smooth `(0,1)`-forms.
  set D₂ : ∀ a, Set (zeroOneSobolevSections (𝒜 a) volume p 0) := fun a ↦ {y |
    ∃ σ' : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] G, fun z : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ]
      ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
          (f a)).Fiber z⟯,
      (∀ z, (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).IsZeroOneForm
        (σ' z)) ∧
      (y : SobolevSection (𝒜 a).tangentHom volume p 0) =
        SobolevSection.ofContMDiffSection (𝒜 a).tangentHom volume p 0
          (ContMDiffSection.ofLE ENat.LEInfty.out σ')}
  have hdense : Dense (univ.pi (fun _ : Fin (x.domain.length + 1) ↦ D₁) ×ˢ univ.pi D₂) :=
    (dense_pi univ fun _ _ ↦ StripSobolev.dense_contDiff_periodic_eventually_eq_zero hp).prod
      (dense_pi univ fun a _ ↦ dense_ofContMDiffSection_zeroOneSobolevSections (𝒜 a) volume 0 hp)
  have hsub : univ.pi (fun _ : Fin (x.domain.length + 1) ↦ D₁) ×ˢ univ.pi D₂ ⊆
      range (sobolevL w Φ hf 𝒜 κ p) := by
    rintro y ⟨hy₁, hy₂⟩
    choose g hg hgs hgp hgR using fun i ↦ hy₁ i (mem_univ i)
    choose σ' hσ' hy₂ using fun a ↦ hy₂ a (mem_univ a)
    have hκs : ContDiff ℝ ∞ κ := hκ.contDiff.of_le (by simp)
    -- The cylinder targets `z ↦ Φ i z (e^{-κ(s)} g i z)` and the sphere targets, the forms `σ' a`
    -- read in `TM`.
    obtain ⟨v, hv₁, hv₂⟩ := (x.isRegularAt_iff w).1 hreg
      (fun i z ↦ Φ i z (Real.exp (-κ z.1) • g i z))
      (fun a z ↦ ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).fiberEquivComp (f a)
          (σ' a z) : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ]
            TangentSpace I (x.u (x.domain.spherePoint a.prop z))))
      (fun i ↦ ((Φ i).contMDiff_totalSpace_mk_toEquiv_apply.comp
          (contMDiff_id.prodMk ((((Real.contDiff_exp.comp
            (hκs.comp contDiff_fst).neg).smul (hgs i)).contMDiff)))).congr fun z ↦ by
        rw [Function.comp_apply, CylinderFrame.toEquiv_apply, x.cylinderMap_apply]
        rfl)
      (fun i z ↦ by rw [(Φ i).apply_add_one, hgp])
      (fun i ↦ (hgR i).imp fun R hR z hz ↦ by
        rw [hR z hz, smul_zero]
        exact map_zero (Φ i z))
      (fun a ↦ ((contMDiff_hom_pullback_fiberEquiv_comp_iff
          (J := σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
            (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1))
          G (f a).contMDiff (σ' a)).1 (σ' a).contMDiff).congr fun y ↦ by rw [hf])
      (fun a z ↦ by
        have := (isZeroOneForm_iff_isComplexAntilinear_pullback_fiberEquiv_comp
          _ _ (f a) (σ' a z)).1 (hσ' a z)
        rw [OnePoint.almostComplexStructure_def]
        exact hf a z ▸ this)
    have hv (i) : ∃ R, ∀ z : ℝ × ℝ, R ≤ |z.1| → x.cylinderLinearization w v i z = 0 :=
      (hgR i).imp fun R hR z hz ↦ by
        rw [hv₁, hR z hz, smul_zero]
        exact map_zero (Φ i z)
    -- The variation on each sphere, read in the pulled back bundle.
    let ξ (a : {a : x.domain.V // a ∉ range x.domain.cylinders}) :
        Cₛ^((0 + 1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); G,
          ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
            (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
              (f a)).Fiber⟯ :=
      ⟨_, (contMDiff_pullback_fiberEquiv_symm G _ (f a).contMDiff
        (s := fun y ↦ StableMap.variation I
          (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
          (fun τ z' ↦ v.u τ (x.domain.spherePoint z'.1.prop z'.2)) ⟨a, y⟩)
        ((v.isSmoothFamily_sphere.contMDiff_variation a).congr fun y ↦ by
          rw [hf, ← v.u_zero])).of_le (by simp)⟩
    obtain ⟨h₁, h₂⟩ := sobolevL_of_variation w Φ hf 𝒜 κ p hκ hp v hv (ξ := ξ)
      (fun a y ↦ ContinuousLinearEquiv.apply_symm_apply _ _)
      (η := fun a ↦ ContMDiffSection.ofLE ENat.LEInfty.out (σ' a))
      (fun a y ζ ↦ by
        rw [ContMDiffSection.coe_ofLE, hv₂]
        exact (fiberEquivComp_apply _ _ _ _).symm)
    refine ⟨_, Prod.ext (funext fun i ↦ Lp.ext ((h₁ i).trans ?_))
      (funext fun a ↦ Subtype.ext ((h₂ a).trans (hy₂ a).symm))⟩
    refine (EventuallyEq.of_eq (funext fun z ↦ ?_)).trans (hg i).symm
    rw [hv₁, (Φ i).inverse_apply, ← CylinderFrame.toEquiv_apply,
      ContinuousLinearEquiv.symm_apply_apply, smul_smul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_smul]
  rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe] at hclosed
  rw [← range_eq_univ, ← hclosed.closure_eq]
  exact eq_univ_of_univ_subset (hdense.closure_eq ▸ closure_mono hsub)

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
