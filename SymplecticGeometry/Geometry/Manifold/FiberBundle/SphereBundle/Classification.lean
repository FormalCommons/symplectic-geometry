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
import SymplecticGeometry.Geometry.Manifold.FiberBundle.Vertical
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ChernNumber.Basic
public import SymplecticGeometry.Geometry.Symplectic.Fibration.AreaForm
public import SymplecticGeometry.Geometry.Symplectic.Fibration.ChernClass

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
* `SymplecticGeometry.verticalChernNumber_modEq_of_diffeomorph`: a diffeomorphism over `S`
  between two oriented `S²`-bundles keeps the parity of the vertical Chern number, along `s` and
  along its image. Its derivatives on the vertical spaces
  (`Diffeomorph.contMDiff_mfderivKerEquiv`) carry a chosen form on the first bundle to a
  nondegenerate form on the second with the same number (`symplecticChernNumber_congr`).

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

omit [IM.Boundaryless] [IsManifold IM ∞ M] in
/-- The model fibre `Fin (dim M - 2) → ℝ` of the vertical bundle of `proj` has real dimension
twice the complex dimension of `Fin 1 → ℂ`, since the fibre `OnePoint ℂ` has dimension two. -/
theorem fact_finrank_vertical_eq (hA : A.IsContMDiff ∞ (𝓡 2) 𝓘(ℝ, ℂ) IM) [Nonempty M] :
    Fact (finrank ℝ (Fin (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ) =
      2 * finrank ℂ (Fin 1 → ℂ)) :=
  ⟨by rw [Module.finrank_fin_fun, hA.finrank_sub_finrank_eq (by simp), Complex.finrank_real_complex]
      simp⟩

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
  have : Nonempty M := ⟨s (Classical.arbitrary S)⟩
  have := fact_finrank_vertical_eq hA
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

section Diffeomorph

variable {EM' : Type} [NormedAddCommGroup EM'] [NormedSpace ℝ EM'] [FiniteDimensional ℝ EM']
  {HM' : Type*} [TopologicalSpace HM'] {IM' : ModelWithCorners ℝ EM' HM'} [IM'.Boundaryless]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace HM' M'] [IsManifold IM' ∞ M']
  {proj' : M' → S} {A' : MapFiber.Atlas (OnePoint ℂ) proj'}

/-- **The vertical Chern number modulo two is invariant under isomorphism over the base.** Let
`Φ : M → M'` be a diffeomorphism between oriented `S²`-bundles over `S` with `proj' ∘ Φ = proj`.
For every smooth map `s : S → M`, the vertical Chern number of `proj'` along `Φ ∘ s` is congruent
modulo `2` to that of `proj` along `s`. -/
theorem verticalChernNumber_modEq_of_diffeomorph (hA' : A'.IsContMDiff ∞ (𝓡 2) 𝓘(ℝ, ℂ) IM')
    (hH' : A'.HasStructureGroup diffPlus) (Φ : M ≃ₘ⟮IM, IM'⟯ M') (h : proj' ∘ Φ = proj)
    (s : S → M) (hs : ContMDiff (𝓡 2) IM ∞ s) :
    verticalChernNumber hA' hH' (Φ ∘ s) (Φ.contMDiff.comp hs) ≡
      verticalChernNumber hA hH s hs [ZMOD 2] := by
  have hD := hA.isContMDiffDistribution_ker_mfderiv (m := ∞) le_rfl
  have hD' := hA'.isContMDiffDistribution_ker_mfderiv (m := ∞) le_rfl
  let := hD.fiberBundle; let := hD.vectorBundle; let := hD.contMDiffVectorBundle
  let := hD'.fiberBundle; let := hD'.vectorBundle; let := hD'.contMDiffVectorBundle
  let σ : C(S, M) := ⟨s, hs.continuous⟩
  let := Bundle.Pullback.contMDiffVectorBundle
    (F := Fin (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ)
    (E := fun x ↦ (mfderiv IM (𝓡 2) proj x).ker) (f := σ) hs
  obtain ⟨τ, hτ⟩ := exists_isPositive_complexCurveOrientation_mpullback hA hH
  have hτv := MapFiber.Atlas.isVerticallyNondegenerate_of_isPositive hA hτ
  have hω : ((hD.restrictTwoForm τ).pullback σ hs).IsNondegenerate :=
    ((SmoothTwoForm.isNondegenerate_restrictTwoForm_ker_iff hD).2 hτv).pullback _ hs
  -- The derivatives of `Φ` on the vertical spaces along `s`, between the two pulled-back bundles.
  let Ψ (p : S) : ((σ : S → M) *ᵖ fun x ↦ (mfderiv IM (𝓡 2) proj x).ker) p ≃L[ℝ]
      (((⟨Φ ∘ σ, Φ.continuous.comp σ.continuous⟩ : C(S, M')) : S → M') *ᵖ
        fun z ↦ (mfderiv IM' (𝓡 2) proj' z).ker) p :=
    Φ.mfderivKerEquiv (𝓡 2) (by simp) h (s p)
  have hΨ := Φ.contMDiff_mfderivKerEquiv (m := ∞) (by simp) h (by simp) hD hD' σ hs
  have : Nonempty M := ⟨s (Classical.arbitrary S)⟩
  have : Nonempty M' := ⟨Φ (s (Classical.arbitrary S))⟩
  have := fact_finrank_vertical_eq hA
  have := fact_finrank_vertical_eq hA'
  rw [verticalChernNumber_eq_symplecticChernNumber hA hH hτ,
    symplecticChernNumber_verticalSymplecticSurfaceBundle hA τ hτv s hs hD (Fin 1 → ℂ),
    ← symplecticChernNumber_congr _ _ _ (Fin 1 → ℂ)
    (ω₂ := ContMDiffTwoForm.pushforward Ψ hΨ ((hD.restrictTwoForm τ).pullback σ hs)) hω Ψ hΨ
    ((ContMDiffTwoForm.pushforward_eq_iff Ψ hΨ).1 rfl)]
  exact (symplecticChernNumber_modEq_verticalChernNumber hA' hH' (Φ ∘ s) (Φ.contMDiff.comp hs)
    hD' (Fin 1 → ℂ) _ (hω.pushforward Ψ hΨ)).symm

end Diffeomorph

end SymplecticGeometry

end
