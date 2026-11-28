/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.ComplexStructure
public import SymplecticGeometry.Geometry.Manifold.Complex.Orientation
public import SymplecticGeometry.Geometry.Manifold.Distribution.TwoForm
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.MapFiber
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.StructureGroup
public import SymplecticGeometry.Geometry.Manifold.Orientation.PositiveForm
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.ChernNumber.Axioms
public import SymplecticGeometry.Geometry.Symplectic.Fibration.Basic
import SymplecticGeometry.Geometry.Diffeomorphism.Orientation
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ChernNumber.Basic
public import SymplecticGeometry.Geometry.Symplectic.Fibration.AreaForm
public import SymplecticGeometry.Geometry.Symplectic.Fibration.ChernClass
import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.Smale
import SymplecticGeometry.Geometry.Manifold.FiberBundle.Vertical
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Pullback
import TauCeti.Geometry.Sphere.Connected
import TauCeti.Geometry.Symplectic.Manifold.Sphere

/-!
# The vertical Chern number of an oriented sphere bundle over a surface

Let `proj : M → S` be an oriented `S²`-bundle over a closed connected oriented surface `S`: a
smooth atlas `A` of `proj` with model fibre `OnePoint ℂ` whose coordinate changes lie in
`diffPlus`. The vertical spaces of `proj` form a smooth plane bundle over `M`, and its pull-back
along a smooth map `s : S → M`, typically a section, is a plane bundle over `S`. A two-form `τ`
on `M` that is nondegenerate on the vertical spaces makes it a symplectic bundle of rank two
(`SymplecticGeometry.verticalSymplecticSurfaceBundle`). The vertical Chern number
`SymplecticGeometry.verticalChernNumber` is its first Chern number for a form `τ` whose
pull-back to every fibre is positive for the complex orientation of `OnePoint ℂ`. Such a form
exists because the coordinate changes preserve that orientation
(`TauCeti.MapFiber.Atlas.exists_restricts_isPositive_area`), and the number does not depend on
which one is taken.

## Main definitions

* `SymplecticGeometry.verticalSymplecticSurfaceBundle hA τ hτ s hs`: the pull-back along `s` of
  the vertical bundle of `proj`, with the restriction of a vertically nondegenerate form `τ`.
* `SymplecticGeometry.verticalChernNumber hA hH s hs`: its first Chern number, for a form chosen
  positive on the fibres.

## Main results

* `SymplecticGeometry.symplecticChernNumber_verticalSymplecticSurfaceBundle`: the number of the
  bundle, read on the pull-back of the vertical distribution with any complex model.
* `SymplecticGeometry.symplecticChernNumber_verticalSymplecticSurfaceBundle_eq`: forms that are
  positive multiples of each other on the vertical spaces give the same number.
* `SymplecticGeometry.verticalChernNumber_eq_symplecticChernNumber`: every form whose pull-backs
  to the fibres are positive for the complex orientation gives the number `verticalChernNumber`.
  Two such forms are positive multiples of each other on each vertical space
  (`TauCeti.MapFiber.Atlas.exists_pos_bilinFormAt_apply_eq_mul_of_isPositive`).
* `SymplecticGeometry.symplecticChernNumber_modEq_verticalChernNumber`: every smooth
  nondegenerate form on the pull-back of the vertical bundle has a first Chern number congruent
  to `verticalChernNumber` modulo `2`, by `symplecticChernNumber_modEq_two`.
* `SymplecticGeometry.even_symplecticChernNumber_pullback_tangentSpace_onePoint`: for a smooth
  map `g : S → OnePoint ℂ`, every nondegenerate form on the pull-back along `g` of the tangent
  bundle of `OnePoint ℂ` has even first Chern number. Through `roundSphereDiffeomorph` the
  bundle is the pull-back of the tangent bundle of the round sphere, whose number is
  `deg * (2 - 2 * genus)` (`SymplecticSurfaceBundle.symplecticChernNumber_pullback`,
  `SymplecticSurfaceBundle.symplecticChernNumber_tangent`).
* `SymplecticGeometry.even_verticalChernNumber_prod`: on the product `S × OnePoint ℂ`, the
  section `x ↦ (x, g x)` of every smooth `g` has even vertical Chern number, since the
  derivatives of `v ↦ (x, v)` identify the pull-back of the vertical bundle with the pull-back
  of the tangent bundle of `OnePoint ℂ` along `g` (`mfderivProdMkKerEquiv`).

## Implementation notes

The vertical bundle is the one that a proof `hD` that the vertical spaces form a smooth
distribution gives (`TauCeti.MapFiber.Atlas.IsContMDiff.isContMDiffDistribution_ker_mfderiv`),
as in `Geometry/Symplectic/Fibration/ChernClass.lean`; it depends only on that proof, so every
`hD` gives the same bundle. Its model fibre is `Fin (dim M - 2) → ℝ`, of dimension two since
the fibre `OnePoint ℂ` has dimension two
(`TauCeti.MapFiber.Atlas.IsContMDiff.finrank_sub_finrank_eq`).

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.2 (Lemma 6.2.3).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

/-! ### The vertical bundle along a map and its first Chern number -/

namespace SymplecticGeometry

open TauCeti SymplecticGeometry.Bundle

variable {S : ClosedConnectedOrientedSurface}
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {proj : M → S} {A : MapFiber.Atlas (OnePoint ℂ) proj}

/-- The **vertical bundle along a map**, as a symplectic bundle over `S`: for a smooth atlas `A`
of `proj : M → S` with fibre `OnePoint ℂ`, a two-form `τ` on `M` nondegenerate on the vertical
spaces of `proj`, and a smooth map `s : S → M`, the pull-back along `s` of the vertical bundle of
`proj`, with the pull-back of the restriction of `τ`. It has rank two. -/
@[expose]
def verticalSymplecticSurfaceBundle (hA : A.IsContMDiff ∞ (𝓡 2) 𝓘(ℝ, ℂ) IM)
    (τ : SmoothTwoForm IM M) (hτ : SmoothTwoForm.IsVerticallyNondegenerate (𝓡 2) proj τ)
    (s : S → M) (hs : ContMDiff (𝓡 2) IM ∞ s) : SymplecticSurfaceBundle S :=
  have hD := hA.isContMDiffDistribution_ker_mfderiv (m := ∞) le_rfl
  letI := hD.fiberBundle; letI := hD.vectorBundle; letI := hD.contMDiffVectorBundle
  have : Nonempty M := ⟨s (Classical.arbitrary S)⟩
  { n := 1
    F := Fin (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ
    finrank_eq := by
      rw [Module.finrank_fin_fun, hA.finrank_sub_finrank_eq (by simp), Complex.finrank_real_complex]
    V := ((⟨s, hs.continuous⟩ : C(S, M)) : S → M) *ᵖ
      fun x ↦ (mfderiv IM (𝓡 2) proj x).ker
    contMDiffVectorBundle :=
      Bundle.Pullback.contMDiffVectorBundle (f := (⟨s, hs.continuous⟩ : C(S, M))) hs
    form := (hD.restrictTwoForm τ).pullback (⟨s, hs.continuous⟩ : C(S, M)) hs
    isNondegenerate :=
      ((SmoothTwoForm.isNondegenerate_restrictTwoForm_ker_iff hD).2 hτ).pullback _ hs }

/-- **The first Chern number of the vertical bundle along a map**, computed with the bundle
structure of any proof `hD` that the vertical spaces form a smooth distribution and with any
complex model `G`: the number of the pull-back along `s` of the restriction of `τ`. -/
theorem symplecticChernNumber_verticalSymplecticSurfaceBundle
    (hA : A.IsContMDiff ∞ (𝓡 2) 𝓘(ℝ, ℂ) IM) (τ : SmoothTwoForm IM M)
    (hτ : SmoothTwoForm.IsVerticallyNondegenerate (𝓡 2) proj τ) (s : S → M)
    (hs : ContMDiff (𝓡 2) IM ∞ s)
    (hD : IsContMDiffDistribution IM ∞ (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2)))
      fun x ↦ (mfderiv IM (𝓡 2) proj x).ker)
    (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ (Fin (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ) =
      2 * finrank ℂ G)] :
    letI := hD.fiberBundle; letI := hD.vectorBundle
    (verticalSymplecticSurfaceBundle hA τ hτ s hs).symplecticChernNumber =
      Bundle.symplecticChernNumber
        (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) G
        ((hD.restrictTwoForm τ).pullback (⟨s, hs.continuous⟩ : C(S, M)) hs) := by
  rw [SymplecticSurfaceBundle.symplecticChernNumber_def]
  -- The instance for `G` is stated for the model fibre itself, not for the field `F`.
  have : Fact (finrank ℝ (verticalSymplecticSurfaceBundle hA τ hτ s hs).F =
      2 * finrank ℂ G) :=
    ‹Fact _›
  exact symplecticChernNumber_congr_model _ _ G _ _

/-- **Positive multiples on the vertical spaces give the same number.** If at every point of `M`
the form `τ'` is, on the vertical space, a positive multiple of `τ`, then the vertical bundles
along `s` with the restrictions of `τ` and of `τ'` have the same first Chern number. -/
theorem symplecticChernNumber_verticalSymplecticSurfaceBundle_eq
    (hA : A.IsContMDiff ∞ (𝓡 2) 𝓘(ℝ, ℂ) IM) {τ τ' : SmoothTwoForm IM M}
    (hτ : SmoothTwoForm.IsVerticallyNondegenerate (𝓡 2) proj τ)
    (hτ' : SmoothTwoForm.IsVerticallyNondegenerate (𝓡 2) proj τ')
    (h : ∀ x, ∃ c : ℝ, 0 < c ∧ ∀ u ∈ (mfderiv IM (𝓡 2) proj x).ker,
      ∀ v ∈ (mfderiv IM (𝓡 2) proj x).ker, τ'.bilinFormAt x u v = c * τ.bilinFormAt x u v)
    (s : S → M) (hs : ContMDiff (𝓡 2) IM ∞ s) :
    (verticalSymplecticSurfaceBundle hA τ' hτ' s hs).symplecticChernNumber =
      (verticalSymplecticSurfaceBundle hA τ hτ s hs).symplecticChernNumber := by
  have hD := hA.isContMDiffDistribution_ker_mfderiv (m := ∞) le_rfl
  let := hD.fiberBundle; let := hD.vectorBundle
  have : Fact
      (finrank ℝ (Fin (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ) =
        2 * finrank ℂ (Fin 1 → ℂ)) :=
    (verticalSymplecticSurfaceBundle hA τ hτ s hs).fact_finrank_eq
  rw [symplecticChernNumber_verticalSymplecticSurfaceBundle hA τ hτ s hs hD (Fin 1 → ℂ),
    symplecticChernNumber_verticalSymplecticSurfaceBundle hA τ' hτ' s hs hD (Fin 1 → ℂ)]
  refine symplecticChernNumber_eq_of_forall_bilinFormAt_eq_pos_smul _ _ _ fun p ↦ ?_
  set x := (⟨s, hs.continuous⟩ : C(S, M)) p
  obtain ⟨c, hc, hcx⟩ := h x
  refine ⟨c, hc, ?_⟩
  rw [ContMDiffTwoForm.bilinFormAt_pullback, ContMDiffTwoForm.bilinFormAt_pullback,
    IsContMDiffDistribution.bilinFormAt_restrictTwoForm,
    IsContMDiffDistribution.bilinFormAt_restrictTwoForm]
  have key : (τ'.bilinFormAt x).restrict (mfderiv IM (𝓡 2) proj x).ker =
      c • (τ.bilinFormAt x).restrict (mfderiv IM (𝓡 2) proj x).ker := by
    refine LinearMap.ext₂ fun u v ↦ ?_
    simpa using hcx u u.property v v.property
  -- The two sides differ from `key` only in the fibre type, `(s *ᵖ V) p` against `V (s p)`.
  exact key

variable (hA : A.IsContMDiff ∞ (𝓡 2) 𝓘(ℝ, ℂ) IM) (hH : A.HasStructureGroup diffPlus)

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] in
include hH in
/-- Some two-form on `M` pulls back along the fibre inclusion of every chart `A.trivAt b` over
`b` to a form positive for the complex orientation of `OnePoint ℂ`. -/
theorem exists_isPositive_complexCurveOrientation_mpullback :
    ∃ τ : SmoothTwoForm IM M, ∀ b, (complexCurveOrientation ℂ (OnePoint ℂ)).IsPositive
      (SmoothForm.mpullback _ ((A.trivAt b).contMDiff_fiberInclusionMap
        (hA.contMDiffOn_trivAt_symm b) (A.mem_baseSet_trivAt b)) τ).val := by
  have hH' : A.HasStructureGroup (Diffeomorph.orientationPreservingSubgroup (n := ∞) (by simp)
      (complexCurveOrientation ℂ (OnePoint ℂ))) := by
    rwa [complexCurveOrientation_def, Diffeomorph.orientationPreservingSubgroup_reindex,
      ← diffPlus_def]
  obtain ⟨τ, hτ⟩ := MapFiber.Atlas.exists_restricts_isPositive_area hA hH'
  exact ⟨τ, fun b ↦ (hτ b b (A.mem_baseSet_trivAt b)).1⟩

/-- The **vertical Chern number** of an oriented `S²`-bundle `proj : M → S` along a smooth map
`s : S → M`: the first Chern number of the pull-back along `s` of the vertical bundle of `proj`,
with the restriction of a two-form whose pull-back to every fibre is positive for the complex
orientation of `OnePoint ℂ`. Every such form gives this number
(`SymplecticGeometry.verticalChernNumber_eq_symplecticChernNumber`), and every nondegenerate form
on that bundle gives a number of the same parity
(`SymplecticGeometry.symplecticChernNumber_modEq_verticalChernNumber`). -/
def verticalChernNumber (s : S → M) (hs : ContMDiff (𝓡 2) IM ∞ s) : ℤ :=
  (verticalSymplecticSurfaceBundle hA _ (MapFiber.Atlas.isVerticallyNondegenerate_of_isPositive hA
    (exists_isPositive_complexCurveOrientation_mpullback hA hH).choose_spec) s hs
    ).symplecticChernNumber

theorem verticalChernNumber_def (s : S → M) (hs : ContMDiff (𝓡 2) IM ∞ s) :
    verticalChernNumber hA hH s hs =
      (verticalSymplecticSurfaceBundle hA _ (MapFiber.Atlas.isVerticallyNondegenerate_of_isPositive
        hA (exists_isPositive_complexCurveOrientation_mpullback hA hH).choose_spec) s hs
        ).symplecticChernNumber :=
  (rfl)

/-- **The vertical Chern number does not depend on the form.** For every two-form `τ` on `M`
whose pull-back along the fibre inclusion of each chart `A.trivAt b` over `b` is positive for the
complex orientation of `OnePoint ℂ`, the vertical bundle along `s` with the restriction of `τ`
has first Chern number `verticalChernNumber hA hH s hs`. -/
theorem verticalChernNumber_eq_symplecticChernNumber {τ : SmoothTwoForm IM M}
    (hτ : ∀ b, (complexCurveOrientation ℂ (OnePoint ℂ)).IsPositive
      (SmoothForm.mpullback _ ((A.trivAt b).contMDiff_fiberInclusionMap
        (hA.contMDiffOn_trivAt_symm b) (A.mem_baseSet_trivAt b)) τ).val)
    (s : S → M) (hs : ContMDiff (𝓡 2) IM ∞ s) :
    verticalChernNumber hA hH s hs =
      (verticalSymplecticSurfaceBundle hA τ
        (MapFiber.Atlas.isVerticallyNondegenerate_of_isPositive hA hτ) s hs
        ).symplecticChernNumber :=
  symplecticChernNumber_verticalSymplecticSurfaceBundle_eq hA _ _
    (MapFiber.Atlas.exists_pos_bilinFormAt_apply_eq_mul_of_isPositive hA hτ
      (exists_isPositive_complexCurveOrientation_mpullback hA hH).choose_spec) s hs

/-- **Every form on the vertical bundle gives the vertical Chern number modulo two.** For a
smooth map `s : S → M` and every smooth nondegenerate two-form `β` on the pull-back along `s` of
the vertical bundle of `proj`, with the bundle structure of any proof `hD` that the vertical spaces
form a smooth distribution, the first Chern number of `β`, with any complex model `G`, is
congruent to `verticalChernNumber hA hH s hs` modulo `2`. -/
theorem symplecticChernNumber_modEq_verticalChernNumber (s : S → M)
    (hs : ContMDiff (𝓡 2) IM ∞ s)
    (hD : IsContMDiffDistribution IM ∞ (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2)))
      fun x ↦ (mfderiv IM (𝓡 2) proj x).ker)
    (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ (Fin (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ) =
      2 * finrank ℂ G)] :
    letI := hD.fiberBundle; letI := hD.vectorBundle
    ∀ β : ContMDiffTwoForm (𝓡 2) ⊤
      (Fin (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ)
      (((⟨s, hs.continuous⟩ : C(S, M)) : S → M) *ᵖ
        fun x ↦ (mfderiv IM (𝓡 2) proj x).ker),
    β.IsNondegenerate →
      Bundle.symplecticChernNumber
          (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
          (finrank_euclideanSpace_fin (n := 2)) G β ≡
        verticalChernNumber hA hH s hs [ZMOD 2] := by
  let := hD.fiberBundle; let := hD.vectorBundle; let := hD.contMDiffVectorBundle
  let := Bundle.Pullback.contMDiffVectorBundle
    (F := Fin (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ)
    (E := fun x ↦ (mfderiv IM (𝓡 2) proj x).ker) (f := (⟨s, hs.continuous⟩ : C(S, M))) hs
  intro β hβ
  obtain ⟨τ, hτ⟩ := exists_isPositive_complexCurveOrientation_mpullback hA hH
  have hτv := MapFiber.Atlas.isVerticallyNondegenerate_of_isPositive hA hτ
  have hF :
      finrank ℝ (Fin (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ) = 2 :=
    (verticalSymplecticSurfaceBundle hA τ hτv s hs).finrank_eq
  rw [verticalChernNumber_eq_symplecticChernNumber hA hH hτ,
    symplecticChernNumber_verticalSymplecticSurfaceBundle hA τ hτv s hs hD G]
  exact symplecticChernNumber_modEq_two _ _ G hF
    (((SmoothTwoForm.isNondegenerate_restrictTwoForm_ker_iff hD).2 hτv).pullback _ hs) hβ

/-! ### Sections of the product -/

/-- **Bundles pulled back from the tangent bundle of the Riemann sphere have even Chern number.**
For a smooth map `g : S → OnePoint ℂ`, every smooth nondegenerate two-form on the pull-back along
`g` of the tangent bundle of `OnePoint ℂ` has even first Chern number, computed with any complex
model `G`. -/
theorem even_symplecticChernNumber_pullback_tangentSpace_onePoint (g : C(S, OnePoint ℂ))
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g)
    (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ ℂ = 2 * finrank ℂ G)]
    {η : ContMDiffTwoForm (𝓡 2) ⊤ ℂ ((g : S → OnePoint ℂ) *ᵖ (TangentSpace 𝓘(ℝ, ℂ)))}
    (hη : η.IsNondegenerate) :
    Even (Bundle.symplecticChernNumber
      (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
      (finrank_euclideanSpace_fin (n := 2)) G η) := by
  let := Bundle.Pullback.contMDiffVectorBundle (F := ℂ) (E := TangentSpace 𝓘(ℝ, ℂ)) (f := g) hg
  -- The round sphere, oriented by its area form.
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hσ : SmoothTwoForm.IsNondegenerate sphereAreaForm :=
    isSymplectic_sphereAreaForm.isNondegenerate
  let S₂ : ClosedConnectedOrientedSurface :=
    { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
      connectedSpace := connectedSpace_sphere 2
      o := hσ.volumeOrientation (n := 1) finrank_euclideanSpace_fin }
  let ψ : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ S₂ := roundSphereDiffeomorph
  have hh : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun x ↦ ψ (g x)) := ψ.contMDiff.comp hg
  -- The pull-back of the tangent bundle of the sphere has number `deg (ψ ∘ g) * 2`.
  let E := (SymplecticSurfaceBundle.tangent S₂ sphereAreaForm hσ).pullback _ hh
  have hE : Even E.symplecticChernNumber := by
    rw [SymplecticSurfaceBundle.symplecticChernNumber_pullback,
      SymplecticSurfaceBundle.symplecticChernNumber_tangent S₂ hσ rfl]
    exact Even.mul_left ⟨1 - _, by ring⟩ _
  -- The derivatives of `ψ` carry the pull-back of the tangent bundle of `OnePoint ℂ` onto `E`.
  let Φ : ∀ x, ((g : S → OnePoint ℂ) *ᵖ (TangentSpace 𝓘(ℝ, ℂ))) x ≃L[ℝ] E.V x := fun x ↦
    ψ.mfderivToContinuousLinearEquiv (by simp) (g x)
  have hΦ : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℂ)) ((𝓡 2).prod 𝓘(ℝ, E.F)) ∞
      (fun p : TotalSpace ℂ ((g : S → OnePoint ℂ) *ᵖ (TangentSpace 𝓘(ℝ, ℂ))) ↦
        TotalSpace.mk' E.F p.proj (Φ p.proj p.snd)) := by
    refine (ψ.pullbackTangentDiffeomorph (n := ∞) (by simp) g hg
      (⟨fun x ↦ ψ (g x), hh.continuous⟩ : C(S, S₂)) fun _ ↦ rfl).contMDiff.congr fun p ↦ ?_
    refine (Eq.trans (Diffeomorph.pullbackTangentDiffeomorph_apply ..) ?_).symm
    exact TotalSpace.ext rfl (heq_of_eq (ψ.mfderivToContinuousLinearEquiv_apply _ _ _).symm)
  let ω₀ := (ContMDiffTwoForm.pushforward Φ hΦ).symm E.form
  have hω₀ : ω₀.IsNondegenerate := by
    rw [← ContMDiffTwoForm.isNondegenerate_pushforward_iff Φ hΦ, LinearEquiv.apply_symm_apply]
    exact E.isNondegenerate
  have : Fact (finrank ℝ E.F = 2 * finrank ℂ (Fin E.n → ℂ)) := E.fact_finrank_eq
  have h₁ := symplecticChernNumber_congr
    (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
    (finrank_euclideanSpace_fin (n := 2)) G (Fin E.n → ℂ) hω₀ Φ hΦ
    ((ContMDiffTwoForm.pushforward_eq_iff Φ hΦ).1 (LinearEquiv.apply_symm_apply _ _))
  rw [← SymplecticSurfaceBundle.symplecticChernNumber_def] at h₁
  -- On a bundle of rank two, all nondegenerate forms give the same number up to sign.
  have h₂ := symplecticChernNumber_modEq_two
    (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
    (finrank_euclideanSpace_fin (n := 2)) G Complex.finrank_real_complex hω₀ hη
  have := Int.even_iff.1 (h₁ ▸ hE)
  exact Int.even_iff.2 (h₂.eq.trans this)

/-- **Sections of the product bundle have even vertical Chern number.** For the product
`Prod.fst : S × OnePoint ℂ → S` with its product atlas, and every smooth map
`g : S → OnePoint ℂ`, the vertical Chern number of the section `x ↦ (x, g x)` is even. -/
theorem even_verticalChernNumber_prod (g : S → OnePoint ℂ) (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g) :
    Even (verticalChernNumber (MapFiber.Atlas.isContMDiff_productAtlas (B := S) (F := OnePoint ℂ))
      (MapFiber.Atlas.hasStructureGroup_productAtlas diffPlus) (fun x ↦ (x, g x))
      (contMDiff_id.prodMk hg)) := by
  have hA := MapFiber.Atlas.isContMDiff_productAtlas (n := ∞) (IB := 𝓡 2) (IF := 𝓘(ℝ, ℂ))
    (B := S) (F := OnePoint ℂ)
  have hD := hA.isContMDiffDistribution_ker_mfderiv (m := ∞) le_rfl
  let := hD.fiberBundle; let := hD.vectorBundle; let := hD.contMDiffVectorBundle
  let g' : C(S, OnePoint ℂ) := ⟨g, hg.continuous⟩
  let σ : C(S, S × OnePoint ℂ) := ⟨fun x ↦ (x, g x), continuous_id.prodMk hg.continuous⟩
  let := Bundle.Pullback.contMDiffVectorBundle (F := ℂ) (E := TangentSpace 𝓘(ℝ, ℂ)) (f := g') hg
  -- The derivatives of `v ↦ (x, v)` carry the pull-back of the tangent bundle of `OnePoint ℂ`
  -- along `g` onto the pull-back of the vertical bundle along `x ↦ (x, g x)`.
  let Ψ : ∀ x, ((g' : S → OnePoint ℂ) *ᵖ (TangentSpace 𝓘(ℝ, ℂ))) x ≃L[ℝ]
      ((σ : S → S × OnePoint ℂ) *ᵖ fun z ↦ (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℂ)) (𝓡 2) Prod.fst z).ker) x :=
    fun x ↦ mfderivProdMkKerEquiv (𝓡 2) 𝓘(ℝ, ℂ) x (g' x)
  have hΨ : ContMDiff _ _ ∞ _ := contMDiff_mfderivProdMkKerEquiv hD g' hg
  have : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩
  have : Fact (finrank ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℂ) -
      finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ) = 2 * finrank ℂ ℂ) := ⟨by simp⟩
  -- Pull a form on the vertical bundle back to the tangent bundle of `OnePoint ℂ` along `Ψ`.
  obtain ⟨τ, hτ⟩ := exists_isPositive_complexCurveOrientation_mpullback hA
    (MapFiber.Atlas.hasStructureGroup_productAtlas diffPlus)
  have hτv := MapFiber.Atlas.isVerticallyNondegenerate_of_isPositive hA hτ
  let β := (hD.restrictTwoForm τ).pullback σ (contMDiff_id.prodMk hg)
  have hβ : β.IsNondegenerate :=
    ((SmoothTwoForm.isNondegenerate_restrictTwoForm_ker_iff hD).2 hτv).pullback _ _
  let η := (ContMDiffTwoForm.pushforward Ψ hΨ).symm β
  have hη : η.IsNondegenerate := by
    rw [← ContMDiffTwoForm.isNondegenerate_pushforward_iff Ψ hΨ, LinearEquiv.apply_symm_apply]
    exact hβ
  have h := symplecticChernNumber_congr
    (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
    (finrank_euclideanSpace_fin (n := 2)) ℂ ℂ hη Ψ hΨ
    ((ContMDiffTwoForm.pushforward_eq_iff Ψ hΨ).1 (LinearEquiv.apply_symm_apply _ _))
  rw [verticalChernNumber_eq_symplecticChernNumber hA _ hτ,
    symplecticChernNumber_verticalSymplecticSurfaceBundle hA τ hτv _ _ hD ℂ]
  obtain ⟨k, hk⟩ := even_symplecticChernNumber_pullback_tangentSpace_onePoint g' hg ℂ hη
  exact ⟨k, h.trans hk⟩

end SymplecticGeometry

end
