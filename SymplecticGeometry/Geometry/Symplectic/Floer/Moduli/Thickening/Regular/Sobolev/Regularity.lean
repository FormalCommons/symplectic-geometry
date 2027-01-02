/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Linearization
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.RegLocus
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Fredholm
import SymplecticGeometry.Analysis.Sobolev.Strip.PeriodicDensity
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Density
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Analysis.Sobolev.Strip.Jet
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.FieldRealization
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderPreimage
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Variation
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.SphereComparison
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.SpherePreimage
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.VectorField
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.Variation

/-!
# Regularity and the weighted Sobolev realization

Let `x` be a thickened Floer trajectory, `Φ` frames along its cylinders, `κ` an admissible weight
of rate `δ` (`SymplecticGeometry.Floer.ThickenedTrajectory.IsAdmissibleWeight`) and `2 < r < ∞`.
This file compares the regularity of `x`
(`SymplecticGeometry.Floer.ThickenedTrajectory.IsRegularAt`), which asks that the linearizations
reach smooth targets, with the surjectivity of the weighted Sobolev realization
`SymplecticGeometry.Floer.ThickenedTrajectory.sobolevL`.

* `SymplecticGeometry.Floer.ThickenedTrajectory.surjective_sobolevL_of_isRegularAt`: if `x` is
  regular, then `x.sobolevL w Φ hf 𝒜 κ r` is onto.
* `SymplecticGeometry.Floer.ThickenedTrajectory.isRegularAt_of_surjective_sobolevL`: conversely,
  if `x.sobolevL w Φ hf 𝒜 κ r` is onto, then `x` is regular.
* `SymplecticGeometry.Floer.ThickenedTrajectory.isRegularAt_iff_surjective_sobolevL`: the two
  directions together.
* `SymplecticGeometry.Floer.thickenedModuli.mk_mem_regLocus_iff_surjective_sobolevL`: the class of
  a stable `x` lies in the regular locus exactly when its automorphism group is trivial and
  `x.sobolevL w Φ hf 𝒜 κ r` is onto for some family `w` of unfoldings. It follows from the
  equivalence and `SymplecticGeometry.Floer.thickenedModuli.mk_mem_regLocus_iff`, as
  `SymplecticGeometry.StableMap.mk_mem_regLocus_iff_surjective_sobolevL`
  (`StableMap/Sobolev/Thickening`) does for stable maps.

The range of `sobolevL` is closed, since `sobolevL` is Fredholm
(`SymplecticGeometry.Floer.ThickenedTrajectory.isFredholm_sobolevL`). Take on each cylinder `i` a
smooth map `g i : ℝ × ℝ → F`, of period one in `t` and zero for `|s|` large, and on each sphere `a`
a smooth `(0,1)`-form `σ a` with values in the pulled back bundle. Then the vector fields
`z ↦ Φ i z (e^{-κ(s)} g i z)` and the forms `σ a`, read in `TM`, are targets as `IsRegularAt`
asks for, so a variation `v` reaches
them, and `SymplecticGeometry.Floer.ThickenedTrajectory.sobolevL_of_variation` sends the element of
`sobolevDomain` that `v` defines to the classes of the `g i` and the Sobolev forms of the `σ a`.
These classes are dense in the codomain: on the cylinders, where the `g i` range over the
smooth test sections, by
`SymplecticGeometry.CylinderSobolev.denseRange_toLp_smoothTestSection`, on the spheres by Tau
Ceti's `TauCeti.dense_ofContMDiffSection_zeroOneSobolevSections`. So the closed range is everything.

The proof follows that of
`SymplecticGeometry.StableMap.LinearizationSplitting.surjective_sobolevL_of_isRegularAt`
(`StableMap/Sobolev/Regularity`) for stable maps, with weighted spaces on the cylinders. The
variation on each sphere is read in its pulled back bundle by the same lemma,
`SymplecticGeometry.StableMap.IsSmoothFamily.contMDiff_fiberEquiv_symm_variation`
(`StableMap/Linearization`).

For the converse, take targets `η` on the cylinders and `ζ` on the spheres as `IsRegularAt` asks
for, and a preimage `u` under `sobolevL` of the class of the weighted readings of the `η i` and of
the Sobolev forms of the `ζ a`. Its sections are smooth on the cylinders
(`SymplecticGeometry.Floer.ThickenedTrajectory.contMDiff_weightedEvalL_of_sobolevL_fst_ae_eq`) and
on the spheres
(`SymplecticGeometry.Floer.ThickenedTrajectory.exists_contMDiffSection_of_sobolevL_snd_eq`), and
tend to zero at the ends of the cylinders
(`SymplecticGeometry.Floer.ThickenedTrajectory.IsAdmissibleWeight.tendsto_weightedEvalL`). So the
vector field of `u` (`SymplecticGeometry.Floer.ThickenedTrajectory.sobolevVectorFieldL`), with
its directions of the flow lines and of the obstruction spaces, is the first-order data of a
variation `v` (`SymplecticGeometry.Floer.ThickenedTrajectory.exists_variation_of_contMDiff`). On a
cylinder, the weighted reading of the linearization along `v` is that of `η i` almost everywhere
(`Variation.coeFn_weightedOperatorL_add_weightedFiniteTermL_of_continuousValue`),
hence everywhere, since both are continuous and of period one in `t`
(`TauCeti.CylinderSobolev.eq_zero_of_ae_eq_zero`). On a sphere, the linearization along `v` is the
operator on the smooth section of `u` plus the term of finite rank
(`SymplecticGeometry.Floer.ThickenedTrajectory.sphereLinearization_eq_add`), which is `ζ a`. This
follows `SymplecticGeometry.StableMap.LinearizationSplitting.isRegularAt_of_surjective_sobolevL`
and `SymplecticGeometry.StableMap.LinearizationSplitting.exists_linearization_eq_of_sobolevL_eq`
for stable maps.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Lemma 9.2.9, and the paragraph after
  Definition 10.3.2 (the regular locus of the thickened moduli spaces of Floer trajectories).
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
  {κ : ℝ → ℝ} {r : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (2 < r)]

/-- **A regular thickened trajectory has an onto weighted realization.** For an admissible weight
`κ` of rate `δ` and `2 < r < ∞`, if the thickened trajectory `x` is regular for the unfoldings `w`,
then its weighted Sobolev realization `x.sobolevL w Φ hf 𝒜 κ r` is surjective.

The argument is that of Pardon's proof of Lemma 9.2.9, as for stable maps in
`StableMap.LinearizationSplitting.surjective_sobolevL_of_isRegularAt`, with the weight `e^{κ}`
on the cylinders. -/
theorem surjective_sobolevL_of_isRegularAt {δ : ℝ} (hκ : IsAdmissibleWeight Φ κ δ) (hr : r ≠ ⊤)
    (hreg : x.IsRegularAt w) : Function.Surjective (sobolevL w Φ hf 𝒜 κ r) := by
  have hclosed := (isFredholm_sobolevL w hf 𝒜 hκ hr).isClosed_range
  -- On each cylinder, the classes of the smooth test sections.
  set D₁ : Set (Lp F r StripSobolev.stripMeasure) :=
    range fun ξ : CylinderSobolev.smoothTestSection F ↦
      (CylinderSobolev.memLp_of_mem_smoothTestSection ξ.property r).toLp (ξ : ℝ × ℝ → F)
  -- On each sphere, the Sobolev forms of smooth `(0,1)`-forms.
  set D₂ : ∀ a, Set (zeroOneSobolevSections (𝒜 a) volume r 0) := fun a ↦ {y |
    ∃ σ' : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] G, fun z : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ]
      ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
          (f a)).Fiber z⟯,
      (∀ z, (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).IsZeroOneForm
        (σ' z)) ∧
      (y : SobolevSection (𝒜 a).tangentHom volume r 0) =
        SobolevSection.ofContMDiffSection (𝒜 a).tangentHom volume r 0
          (ContMDiffSection.ofLE ENat.LEInfty.out σ')}
  have hdense : Dense (univ.pi (fun _ : Fin (x.domain.length + 1) ↦ D₁) ×ˢ univ.pi D₂) :=
    (dense_pi univ fun _ _ ↦ CylinderSobolev.denseRange_toLp_smoothTestSection hr).prod
      (dense_pi univ fun a _ ↦ dense_ofContMDiffSection_zeroOneSobolevSections (𝒜 a) volume 0 hr)
  have hsub : univ.pi (fun _ : Fin (x.domain.length + 1) ↦ D₁) ×ˢ univ.pi D₂ ⊆
      range (sobolevL w Φ hf 𝒜 κ r) := by
    rintro y ⟨hy₁, hy₂⟩
    choose ξ₀ hξ₀ using fun i ↦ hy₁ i (mem_univ i)
    set g : Fin (x.domain.length + 1) → ℝ × ℝ → F := fun i ↦ ξ₀ i
    have hg (i) : y.1 i =ᵐ[StripSobolev.stripMeasure] g i := hξ₀ i ▸ MemLp.coeFn_toLp _
    have hgs (i) : ContDiff ℝ ∞ (g i) :=
      (CylinderSobolev.mem_smoothTestSection_iff.1 (ξ₀ i).property).1
    have hgp (i) (s t : ℝ) : g i (s, t + 1) = g i (s, t) :=
      (CylinderSobolev.mem_smoothTestSection_iff.1 (ξ₀ i).property).2.1 s t
    have hgR (i) : ∃ R, ∀ z : ℝ × ℝ, R ≤ |z.1| → g i z = 0 :=
      CylinderSobolev.exists_eq_zero_of_mem_smoothTestSection (ξ₀ i).property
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
      (fun i ↦ (Φ i).contMDiff_totalSpace_mk_apply
        ((Real.contDiff_exp.comp (hκs.comp contDiff_fst).neg).smul (hgs i)))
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
      ⟨_, (v.isSmoothFamily_sphere.contMDiff_fiberEquiv_symm_variation (f a) fun y ↦ by
        rw [hf, ← v.u_zero]).of_le (by simp)⟩
    obtain ⟨h₁, h₂⟩ := sobolevL_of_variation w Φ hf 𝒜 κ r hκ hr v hv (ξ := ξ)
      (fun a y ↦ ContinuousLinearEquiv.apply_symm_apply _ _)
      (η := fun a ↦ ContMDiffSection.ofLE ENat.LEInfty.out (σ' a))
      (fun a y ζ ↦ by
        rw [ContMDiffSection.coe_ofLE, hv₂]
        exact (fiberEquivComp_apply _ _ _ _).symm)
    refine ⟨_, Prod.ext (funext fun i ↦ Lp.ext ((h₁ i).trans ?_))
      (funext fun a ↦ Subtype.ext ((h₂ a).trans (hy₂ a).symm))⟩
    refine (EventuallyEq.of_eq (funext fun z ↦ ?_)).trans (hg i).symm
    rw [hv₁, ((Φ i).isInvertible z).inverse_apply_self, Real.exp_neg,
      smul_inv_smul₀ (Real.exp_ne_zero _)]
  rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe] at hclosed
  exact range_eq_univ.1 (hclosed.dense_iff.1 (hdense.mono hsub))

/-- The step of `isRegularAt_of_surjective_sobolevL` on a cylinder: for `u` in the domain whose
argument of the terms of finite rank is that of a variation `v` (`hQ`) and whose section on the
cylinder `i` is the weighted reading of the variation of `v` there (`hcv`), if `sobolevL` sends
`u`, on `i`, to the weighted reading of a smooth periodic target `η`, then the cylinder
linearization of `v` is `η`. Both readings agree almost everywhere, and they are continuous and
periodic. -/
private theorem cylinderLinearization_eq_of_sobolevL_fst_ae_eq {δ : ℝ}
    (hκ : IsAdmissibleWeight Φ κ δ) (hr : r ≠ ⊤) (u : sobolevDomain Φ 𝒜 κ r) (v : x.Variation)
    (hQ : sobolevPointEvalL Φ 𝒜 κ r u =
      ((fun z : x.extraMarks ↦ v.mapVariation z, deriv v.χ 0), deriv v.e 0))
    (i : Fin (x.domain.length + 1))
    (hcv : ⇑(CylinderSobolev.continuousValue r (u.val.1 i)) =
      fun z ↦ Real.exp (κ z.1) • (Φ i z).inverse (v.cylinderVariation i z))
    {η : ∀ z : ℝ × ℝ, TangentSpace I (x.u (x.domain.cylinderPoint i z))}
    (hηs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞)
      fun z : ℝ × ℝ ↦ (⟨x.u (x.domain.cylinderPoint i z), η z⟩ : TangentBundle I M))
    (hηper : ∀ z : ℝ × ℝ, η (z.1, z.2 + 1) = η z)
    (hu : (sobolevL w Φ hf 𝒜 κ r u).1 i =ᵐ[StripSobolev.stripMeasure]
      fun z ↦ Real.exp (κ z.1) • (Φ i z).inverse (η z)) (z : ℝ × ℝ) :
    x.cylinderLinearization w v i z = η z := by
  have hae : (fun z ↦ Real.exp (κ z.1) • (Φ i z).inverse (η z)) =ᵐ[StripSobolev.stripMeasure]
      fun z ↦ Real.exp (κ z.1) • (Φ i z).inverse (x.cylinderLinearization w v i z) := by
    refine hu.symm.trans ?_
    rw [sobolevL_apply]
    dsimp only
    rw [hQ]
    exact v.coeFn_weightedOperatorL_add_weightedFiniteTermL_of_continuousValue w hκ Fact.out hr
      i (u.val.1 i) hcv
  have hD := CylinderSobolev.eq_zero_of_ae_eq_zero
    (ξ := fun z ↦ ((Φ i).toEquiv z).symm (x.cylinderLinearization w v i z) -
      ((Φ i).toEquiv z).symm (η z))
    (((Φ i).continuous_toEquiv_symm_cylinderLinearization w v).sub
      ((Φ i).continuous_toEquiv_symm_apply hηs.continuous))
    (fun s t ↦ by
      rw [(Φ i).toEquiv_symm_cylinderLinearization_add_one, (Φ i).toEquiv_add_one, hηper (s, t)])
    (hae.mono fun z hz ↦ by
      beta_reduce at hz ⊢
      rw [(Φ i).inverse_apply z (η z),
        (Φ i).inverse_apply z (x.cylinderLinearization w v i z)] at hz
      rw [Pi.zero_apply, sub_eq_zero]
      exact (smul_right_injective _ (Real.exp_pos _).ne' hz).symm)
  exact ((Φ i).toEquiv z).symm.injective (sub_eq_zero.1 (congrFun hD z))

/-- The step of `isRegularAt_of_surjective_sobolevL` on a sphere: for `u` in the domain whose
argument of the terms of finite rank is that of a variation `v` (`hQ`), a smooth section `ξ`
that reads the variation of `v` on the sphere `a` (`hξ`) and is sent by the linearized operator
to the form of a target `ζ` minus the term of finite rank at `u` (`hD`), the sphere linearization
of `v` is `ζ`. -/
private theorem sphereLinearization_eq_of_sobolevL_snd_eq (u : sobolevDomain Φ 𝒜 κ r)
    (v : x.Variation)
    (hQ : sobolevPointEvalL Φ 𝒜 κ r u =
      ((fun z : x.extraMarks ↦ v.mapVariation z, deriv v.χ 0), deriv v.e 0))
    (a : {a : x.domain.V // a ∉ range x.domain.cylinders})
    {ξ : Cₛ^∞⟮𝓘(ℝ, ℂ); G,
      ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
          (f a)).Fiber⟯}
    (hξ : ∀ y, ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
        (f a)).fiberEquiv y (ξ y) =
      StableMap.variation I (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
        (fun τ z' ↦ v.u τ (x.domain.spherePoint z'.1.prop z'.2)) ⟨a, y⟩)
    {ζ : ∀ y : OnePoint ℂ,
      TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] TangentSpace I (x.u (x.domain.spherePoint a.prop y))}
    (hζ : ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent (⊤ : ℕ∞)
      fun y : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) ↦
        (⟨f a y.proj, ζ y.proj y.snd⟩ : TangentBundle I M))
    (hD : inhomogeneousLinearizedCauchyRiemannOperator (f a)
        (σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1))
        (x.sphereFrozenTerm a.prop x.e) ξ =
      ⇑((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackFormSection G (f a)
          (fun y ↦ ζ y) hζ - x.sphereSplittingForm w G (hf a) (sobolevPointEvalL Φ 𝒜 κ r u)))
    (y : OnePoint ℂ) :
    x.sphereLinearization w v a.prop y = ζ y := by
  refine ContinuousLinearMap.ext fun ζ' ↦ ?_
  have hK := fiberEquiv_sphereSplittingForm_apply (w := w) G (hf a)
    (sobolevPointEvalL Φ 𝒜 κ r u) y ζ'
  rw [hQ] at hK
  -- The two summands live in the pulled back fibre and in the tangent space of `M`, which are
  -- `E` only by definition, so the sum is typed explicitly.
  refine (sphereLinearization_eq_add v (hf a) hξ y ζ').trans
    ((congrArg (HAdd.hAdd (α := TangentSpace I (x.u (x.domain.spherePoint a.prop y)))
      (β := TangentSpace I (x.u (x.domain.spherePoint a.prop y))) _) hK.symm).trans
        ((map_add _ _ _).symm.trans ?_))
  rw [← hQ, hD, ContMDiffSection.coe_sub, Pi.sub_apply, sub_apply, sub_add_cancel]
  exact SmoothAlmostComplexStructure.fiberEquiv_pullbackFormSection_apply y ζ'

/-- **An onto weighted realization makes a thickened trajectory regular.** For an admissible
weight `κ` of rate `δ` and `2 < r < ∞`, if the weighted Sobolev realization
`x.sobolevL w Φ hf 𝒜 κ r` of the thickened trajectory `x` is surjective, then `x` is regular for
the unfoldings `w`.

This is the converse of `surjective_sobolevL_of_isRegularAt`, and the Floer analogue of
`StableMap.LinearizationSplitting.isRegularAt_of_surjective_sobolevL`, the other direction of the
equivalence in Pardon's proof of Lemma 9.2.9, with the weight `e^{κ}` on the cylinders. -/
theorem isRegularAt_of_surjective_sobolevL {δ : ℝ} (hκ : IsAdmissibleWeight Φ κ δ) (hr : r ≠ ⊤)
    (hsurj : Function.Surjective (sobolevL w Φ hf 𝒜 κ r)) : x.IsRegularAt w := by
  refine (x.isRegularAt_iff w).2 fun η ζ hηs hηper hηR hζs hζa ↦ ?_
  -- On each cylinder, the weighted reading `z ↦ e^{κ(s)} (Φ i z)⁻¹ (η i z)` of the target, which
  -- is continuous and zero for `|s|` large, so lies in `L^r`.
  have hgc (i) : Continuous fun z : ℝ × ℝ ↦ Real.exp (κ z.1) • (Φ i z).inverse (η i z) :=
    ((Φ i).contDiff_exp_smul_inverse hκ.contDiff (hηs i)).continuous
  have hgR (i) : ∃ R, ∀ z : ℝ × ℝ, R < |z.1| →
      Real.exp (κ z.1) • (Φ i z).inverse (η i z) = 0 :=
    (hηR i).imp fun R hR z hz ↦ by
      rw [hR z hz.le]
      exact smul_eq_zero_of_right _ (map_zero (Φ i z).inverse)
  -- On each sphere, the target read as a smooth `(0,1)`-form with values in the pulled back
  -- bundle.
  let σ' (a : {a : x.domain.V // a ∉ range x.domain.cylinders}) :=
    (σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackFormSection G (f a)
        (fun y ↦ ζ a y) ((hζs a).congr fun v ↦ by rw [hf])
  have hσ' (a) (y : OnePoint ℂ) :
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).IsZeroOneForm (σ' a y) := by
    refine (SmoothAlmostComplexStructure.isZeroOneForm_pullbackFormSection_iff _ y).2 ?_
    have := hζa a y
    rw [OnePoint.almostComplexStructure_def] at this
    exact (hf a y).symm ▸ this
  have hg (i) := StripSobolev.memLp_stripMeasure_of_continuous (hgc i) (hgR i).choose_spec r
  obtain ⟨u, hu⟩ := hsurj
    (fun i ↦ (hg i).toLp _,
      fun a ↦ ⟨_, ofContMDiffSection_mem_zeroOneSobolevSections (A := 𝒜 a) (μ := volume) (p := r)
        (σ := ContMDiffSection.ofLE ENat.LEInfty.out (σ' a))
        (by simpa only [ContMDiffSection.coe_ofLE] using hσ' a)⟩)
  have hu₁ (i) : (sobolevL w Φ hf 𝒜 κ r u).1 i =ᵐ[StripSobolev.stripMeasure]
      fun z ↦ Real.exp (κ z.1) • (Φ i z).inverse (η i z) := by
    rw [hu]
    exact (hg i).coeFn_toLp
  have hu₂ (a) : ((sobolevL w Φ hf 𝒜 κ r u).2 a : SobolevSection (𝒜 a).tangentHom volume r 0) =
      SobolevSection.ofContMDiffSection (𝒜 a).tangentHom volume r 0
        (ContMDiffSection.ofLE ENat.LEInfty.out (σ' a)) := by
    rw [hu]
  -- By elliptic regularity, the sections of `u` on the spheres are those of smooth sections.
  choose ξ hξ hDξ using fun a ↦ exists_contMDiffSection_of_sobolevL_snd_eq w hf u a (σ' a) (hu₂ a)
  -- The vector field of `u`, its values on the cylinders and on the spheres.
  set V := sobolevVectorFieldL Φ 𝒜 κ r u with hV
  have hVcyl (i) (z : ℝ × ℝ) : V (x.domain.cylinderPoint i z) =
      (Φ i).weightedEvalL κ r z (u.val.1 i) :=
    sobolevVectorFieldL_apply_cylinderPoint u i z
  have hVsph (a : {a : x.domain.V // a ∉ range x.domain.cylinders}) (y : OnePoint ℂ) :
      V (x.domain.spherePoint a.prop y) =
        ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
            (f a)).fiberEquiv y (ξ a y) := by
    rw [hV, sobolevVectorFieldL_apply_spherePoint, hξ a,
      SobolevSection.toSection_ofContMDiffSection,
      SmoothAlmostComplexStructure.pullbackFiberEquivModel_apply, ContMDiffSection.coe_ofLE]
  -- It is smooth, decays at the ends, and with the directions of `u` gives a variation.
  obtain ⟨v, hvV, hvχ, hve⟩ := exists_variation_of_contMDiff V
    (fun i ↦ (contMDiff_weightedEvalL_of_sobolevL_fst_ae_eq w hf hκ hr u i (hηs i) (hηper i)
      (hu₁ i)).congr fun z ↦ by rw [hVcyl])
    (fun i ↦ (hκ.tendsto_weightedEvalL Fact.out hr i (u.val.1 i)).congr fun z ↦ by rw [hVcyl])
    (fun a ↦ ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).contMDiff_pullback_fiberEquiv
        G (f a).contMDiff (ξ a).contMDiff).congr fun y ↦ by rw [hVsph, hf])
    (mem_sobolevDomain_iff.1 u.property).2 u.val.2.2.2
  -- The argument of the terms of finite rank at `u` is that of the variation.
  have hQ : sobolevPointEvalL Φ 𝒜 κ r u =
      ((fun z : x.extraMarks ↦ v.mapVariation z, deriv v.χ 0), deriv v.e 0) := by
    rw [sobolevPointEvalL_apply, hvχ, hve, hvV]
    simp only [hV, sobolevVectorFieldL_apply]
    -- The sides differ only in the type of the values at the extra marks, `E` on the left and
    -- `TangentSpace I (x.u z)` on the right, which is `E` by definition.
    rfl
  refine ⟨v, fun i z ↦ ?_, fun a y ↦ ?_⟩
  · exact cylinderLinearization_eq_of_sobolevL_fst_ae_eq w hf 𝒜 hκ hr u v hQ i
      (funext fun z ↦ by
        rw [Variation.cylinderVariation_def, hvV, hVcyl, (Φ i).exp_smul_inverse_weightedEvalL])
      (hηs i) (hηper i) (hu₁ i) z
  · exact sphereLinearization_eq_of_sobolevL_snd_eq w hf 𝒜 u v hQ a
      (fun y ↦ by rw [← hVsph, ← hvV, Variation.mapVariation_apply, StableMap.variation_apply])
      _ (hDξ a) y

/-- **Regularity is the surjectivity of the weighted realization.** For an admissible weight `κ`
of rate `δ` and `2 < r < ∞`, the thickened trajectory `x` is regular for the unfoldings `w`
exactly when its weighted Sobolev realization `x.sobolevL w Φ hf 𝒜 κ r` is surjective.

This is the equivalence in Pardon's proof of Lemma 9.2.9, for Floer trajectories with the weight
`e^{κ}` on the cylinders, as `StableMap.LinearizationSplitting.isRegularAt_iff_surjective_sobolevL`
is for stable maps. -/
theorem isRegularAt_iff_surjective_sobolevL {δ : ℝ} (hκ : IsAdmissibleWeight Φ κ δ)
    (hr : r ≠ ⊤) : x.IsRegularAt w ↔ Function.Surjective (sobolevL w Φ hf 𝒜 κ r) :=
  ⟨surjective_sobolevL_of_isRegularAt w hf 𝒜 hκ hr,
    isRegularAt_of_surjective_sobolevL w hf 𝒜 hκ hr⟩

end ThickenedTrajectory

namespace thickenedModuli

open ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q β h 𝔰 A)
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

open scoped ContDiff ENNReal Manifold TauCeti.ComplexManifold VectorBundle.ComplexToReal

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
  {Φ : ∀ i, x.CylinderFrame i F}
  {f : ∀ _ : {a : x.domain.V // a ∉ range x.domain.cylinders}, C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯}
  (hf : ∀ a y, f a y = x.u (x.domain.spherePoint a.property y))
  (𝒜 : ∀ a, FiniteBundleAtlas ℂ (OnePoint ℂ) G
    ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
        (f a)).Fiber)
  {κ : ℝ → ℝ} {r : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (2 < r)]

/-- **The regular locus is the weighted Sobolev surjectivity condition.** Let `x` be a stable
thickened trajectory, `Φ` frames along its cylinders, `f a` smooth maps that agree with `x.u` on
the spheres (`hf`), `𝒜 a` finite bundle atlases of the pulled back bundles along the `f a`, `κ`
an admissible weight of rate `δ` and `2 < r < ∞`. The class of `x` is in the regular locus
exactly when the automorphism group of `x` is trivial and, for some family `w` of unfoldings of
the charts at the points `x.b α`, the weighted Sobolev realization `x.sobolevL w Φ hf 𝒜 κ r`,
from weighted `W^{1,r}` to weighted `L^r` on the cylinders, is surjective. This is the condition
of [Pardon2016], the paragraph after Definition 10.3.2, in order one with an exponent `r > 2`,
where Pardon uses weighted `W^{k,2}`. -/
theorem mk_mem_regLocus_iff_surjective_sobolevL (hx : x.IsStable) {δ : ℝ}
    (hκ : IsAdmissibleWeight Φ κ δ) (hr : r ≠ ⊤) :
    CategoryTheory.ObjectProperty.IsoClasses.mk x hx ∈ regLocus σ p q β h 𝔰 A ↔
      Subsingleton (CategoryTheory.Aut x) ∧
        ∃ w : ∀ α : A, α.val.2.chart.Unfolding (x.b α),
          Function.Surjective (sobolevL w Φ hf 𝒜 κ r) := by
  rw [mk_mem_regLocus_iff]
  exact and_congr_right fun _ ↦ exists_congr fun w ↦
    isRegularAt_iff_surjective_sobolevL w hf 𝒜 hκ hr

end thickenedModuli

end Floer

end SymplecticGeometry

end
