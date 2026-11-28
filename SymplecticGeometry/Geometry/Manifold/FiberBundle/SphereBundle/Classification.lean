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
import SymplecticGeometry.Geometry.Manifold.FiberBundle.RestrictsTo
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ChernNumber.Basic
import SymplecticGeometry.Geometry.Symplectic.Fibration.AreaForm
public import SymplecticGeometry.Geometry.Symplectic.Fibration.ChernClass
import SymplecticGeometry.Geometry.Symplectic.Manifold.Surface
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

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

* `TauCeti.Manifold.Orientation.IsPositiveAt.exists_pos_smul`: two top forms positive for the
  same orientation at a point are positive multiples of each other there.
* `TauCeti.MapFiber.Atlas.isVerticallyNondegenerate_of_isPositive`: a form whose pull-backs to
  the fibres of a surface fibration are positive for an orientation is vertically nondegenerate.
* `TauCeti.MapFiber.Atlas.exists_pos_bilinFormAt_eq_smul_of_isPositive`: two forms on `M` whose
  pull-backs to the fibres are positive for the same orientation are, on the vertical space at
  each point, positive multiples of each other.
* `SymplecticGeometry.symplecticChernNumber_verticalSymplecticSurfaceBundle_eq`: forms that are
  positive multiples of each other on the vertical spaces give the same number.
* `SymplecticGeometry.verticalChernNumber_eq_symplecticChernNumber`: every form whose pull-backs
  to the fibres are positive for the complex orientation gives the number `verticalChernNumber`.
* `SymplecticGeometry.symplecticChernNumber_modEq_verticalChernNumber`: every smooth
  nondegenerate form on the pull-back of the vertical bundle has a first Chern number congruent
  to `verticalChernNumber` modulo `2`.

## Implementation notes

The vertical bundle is the one that a proof `hD` that the vertical spaces form a smooth
distribution gives (`TauCeti.MapFiber.Atlas.IsContMDiff.isContMDiffDistribution_ker_mfderiv`),
as in `Geometry/Symplectic/Fibration/ChernClass.lean`; it depends only on that proof, so every
`hD` gives the same bundle. Its model fibre is `Fin (dim M - 2) → ℝ`, of dimension two since
the fibre `OnePoint ℂ` has dimension two
(`TauCeti.MapFiber.Atlas.IsContMDiff.finrank_sub_finrank_eq`).

## Proofs

`Bundle.Trivialization.apply_eq_of_mpullback_fiberInclusionMap_apply_eq` adapts the proof of the
library's `Bundle.Trivialization.apply_eq_of_mpullback_fiberInclusionMap_eq` to pull-backs that
agree at one point of the fibre only: the vertical space at `x` is the image of the tangent space
of the fibre under the derivative of a fibre inclusion. Two forms positive on the fibres differ
there by a positive factor at that point, so the comparison is made pointwise.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.2 (Lemma 6.2.3).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

/-! ### Positive top forms at a point -/

namespace TauCeti.Manifold.Orientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {k : ℕ} [NeZero k] {o : Manifold.Orientation I M (Fin k)}
  {φ ψ : RoughForm I M ℝ k} {x : M}

/-- Two top forms positive for the same orientation `o` at `x` are positive multiples of each
other at `x`: `ψ x = c • φ x` for some `c > 0`. -/
theorem IsPositiveAt.exists_pos_smul (hφ : IsPositiveAt o φ x) (hψ : IsPositiveAt o ψ x) :
    ∃ c : ℝ, 0 < c ∧ ψ x = c • φ x := by
  classical
  have hb := (o.orientationAt x).someBasis_orientation (o.finrank_tangentSpace_eq x).symm
  set b := (o.orientationAt x).someBasis (o.finrank_tangentSpace_eq x).symm
  have hφb := hφ.apply_pos hb
  refine ⟨ψ x b / φ x b, div_pos (hψ.apply_pos hb) hφb, ?_⟩
  ext v
  rw [ContinuousAlternatingMap.smul_apply, (ψ x).apply_eq_det_mul b v, (φ x).apply_eq_det_mul b v,
    smul_eq_mul]
  field_simp

end TauCeti.Manifold.Orientation

/-! ### Forms positive on the fibres of an atlas -/

namespace Bundle.Trivialization

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B]
  [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {proj : M → B} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- **Forms are determined on vertical vectors by their pull-backs to a fibre, at one point.**
For a trivialization `e` that is differentiable with differentiable inverse, two forms on `M`
whose pull-backs along the fibre inclusion of `e` over `proj x` agree at the fibre coordinate of
`x` take the same value at `x` on every tuple of vertical vectors. -/
theorem apply_eq_of_mpullback_fiberInclusionMap_apply_eq {e : Trivialization F proj}
    (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF)) {x : M}
    (hx : proj x ∈ e.baseSet) {α β : TauCeti.RoughForm IM M V k}
    (h : TauCeti.mpullback IF IM (e.fiberInclusionMap hx) α (e x).2 =
      TauCeti.mpullback IF IM (e.fiberInclusionMap hx) β (e x).2)
    {u : Fin k → TangentSpace IM x} (hu : ∀ i, u i ∈ (mfderiv IM IB proj x).ker) :
    α x u = β x u := by
  -- Read `x` as the image of its fibre coordinate under the fibre inclusion; the statement is
  -- generalized over that point, since the tangent vectors depend on it.
  have key : ∀ (y : M) (_ : y = e.fiberInclusionMap hx (e x).2) {u : Fin k → TangentSpace IM y},
      (∀ i, u i ∈ (mfderiv IM IB proj y).ker) → α y u = β y u := by
    rintro y rfl u hu
    have hr := e.range_mfderiv_fiberInclusionMap he hx (e x).2
    choose w hw using fun i ↦ (hr ▸ hu i : u i ∈ LinearMap.range _)
    have hu' : u = fun i ↦ mfderiv IF IM (e.fiberInclusionMap hx) (e x).2 (w i) :=
      funext fun i ↦ (hw i).symm
    rw [hu', ← TauCeti.mpullback_apply, ← TauCeti.mpullback_apply, h]
  exact key x (e.fiberInclusionMap_snd_apply hx).symm hu

end Bundle.Trivialization

namespace TauCeti.MapFiber.Atlas

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B]
  [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF] {HF : Type*}
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F]
  [ChartedSpace HF F] [IsManifold IF ∞ F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]
  {proj : M → B} {A : Atlas F proj} {o : Manifold.Orientation IF F (Fin 2)}
  {τ τ' : SmoothTwoForm IM M}

/-- **Forms positive on the fibres are vertically nondegenerate.** If the pull-back of `τ` along
the fibre inclusion of each chart `A.trivAt b` over `b` is positive for an orientation `o` of the
surface `F`, then `τ` is nondegenerate on the vertical spaces of `proj`. -/
theorem isVerticallyNondegenerate_of_isPositive (hA : A.IsContMDiff ∞ IB IF IM)
    (hτ : ∀ b, o.IsPositive (SmoothForm.mpullback _ ((A.trivAt b).contMDiff_fiberInclusionMap
      (hA.contMDiffOn_trivAt_symm b) (A.mem_baseSet_trivAt b)) τ).val) :
    SmoothTwoForm.IsVerticallyNondegenerate IB proj τ :=
  isVerticallyNondegenerate_of_isNondegenerate_mpullback hA fun b ↦
    (hτ b).isSymplectic.isNondegenerate

/-- **Forms positive on the fibres are proportional on vertical vectors.** If the pull-backs of
`τ` and `τ'` along the fibre inclusion of each chart `A.trivAt b` over `b` are positive for the
same orientation `o` of the surface `F`, then at every point `x` of `M` there is `c > 0` with
`τ'_x(u, v) = c τ_x(u, v)` for all vertical vectors `u` and `v`. -/
theorem exists_pos_bilinFormAt_eq_smul_of_isPositive (hA : A.IsContMDiff ∞ IB IF IM)
    (hτ : ∀ b, o.IsPositive (SmoothForm.mpullback _ ((A.trivAt b).contMDiff_fiberInclusionMap
      (hA.contMDiffOn_trivAt_symm b) (A.mem_baseSet_trivAt b)) τ).val)
    (hτ' : ∀ b, o.IsPositive (SmoothForm.mpullback _ ((A.trivAt b).contMDiff_fiberInclusionMap
      (hA.contMDiffOn_trivAt_symm b) (A.mem_baseSet_trivAt b)) τ').val) (x : M) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ (mfderiv IM IB proj x).ker,
      ∀ v ∈ (mfderiv IM IB proj x).ker, τ'.bilinFormAt x u v = c * τ.bilinFormAt x u v := by
  obtain ⟨c, hc, hcx⟩ :=
    ((hτ (proj x)).isPositiveAt _).exists_pos_smul ((hτ' (proj x)).isPositiveAt _)
  refine ⟨c, hc, fun u hu v hv ↦ ?_⟩
  have key := (A.trivAt (proj x)).apply_eq_of_mpullback_fiberInclusionMap_apply_eq
    (hA.mdifferentiable_trivAt (by simp) _) (A.mem_baseSet_trivAt (proj x))
    (α := τ'.val) (β := c • τ.val)
    (by rw [TauCeti.mpullback_smul, Pi.smul_apply]; simpa only [SmoothForm.coe_mpullback] using hcx)
    (u := ![u, v]) (Fin.forall_fin_two.2 ⟨hu, hv⟩)
  simpa [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply] using key

end TauCeti.MapFiber.Atlas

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
  obtain ⟨c, hc, hcx⟩ := h (s p)
  refine ⟨c, hc, ?_⟩
  rw [ContMDiffTwoForm.bilinFormAt_pullback, ContMDiffTwoForm.bilinFormAt_pullback,
    IsContMDiffDistribution.bilinFormAt_restrictTwoForm,
    IsContMDiffDistribution.bilinFormAt_restrictTwoForm]
  ext u v
  simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply]
  exact hcx u u.property v v.property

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
    (MapFiber.Atlas.exists_pos_bilinFormAt_eq_smul_of_isPositive hA hτ
      (exists_isPositive_complexCurveOrientation_mpullback hA hH).choose_spec) s hs

/-- **Every form on the vertical bundle gives the vertical Chern number modulo two.** For a
smooth map `s : S → M` and every smooth nondegenerate two-form `ω` on the pull-back along `s` of
the vertical bundle of `proj`, with the bundle structure of any proof `hD` that the vertical spaces
form a smooth distribution, the first Chern number of `ω`, with any complex model `G`, is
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

end SymplecticGeometry

end
