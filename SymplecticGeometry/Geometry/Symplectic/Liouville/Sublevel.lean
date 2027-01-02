/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic
public import SymplecticGeometry.Geometry.Symplectic.Liouville.Filling
public import TauCeti.Geometry.Manifold.Distribution.Horizontal
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Outward
import TauCeti.Geometry.Symplectic.Lagrangian.SymplecticTangent
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.LieDeriv
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Geometry.Symplectic.Liouville.VectorField

/-!
# Regular sublevels of Liouville fields are strong fillings

Let `σ` be a symplectic form on a boundaryless manifold `M`, `c` a regular value of a smooth
function `f : M → ℝ`, and `X` a vector field that, on an open set `U` containing `{f ≤ c}`, is
smooth and satisfies `L_X σ = σ`, with `df(X) > 0` along the level `f⁻¹(c)`. Then the sublevel
`W = {f ≤ c}`, a manifold with boundary for Tau Ceti's atlas
`TauCeti.scalarRegularSublevelChartedSpace`, with the pull-back of `σ` along the inclusion
`ι : W → M` and the pull-back of `X`, is a strong filling, Liouville on all of `W`.

The differential of `ι` is invertible at every point, also on the boundary
(`TauCeti.isInvertible_mfderiv_subtypeVal_scalarRegularSublevel`). So `ι^*σ` is symplectic
(`TauCeti.SmoothTwoForm.IsNondegenerate.HasSymplecticTangentImages.isSymplectic_mpullback`). The
inclusion maps `W` into `U`, where `X` is smooth, so the pulled-back field is smooth at every
point (`ContMDiffAt.mpullback_vectorField_preimage`). It is `ι`-related to `X`, and near each
point of `W` the map `ι` lands in `U`, so at each point the Lie derivative of `ι^*σ` along it is
the pull-back of `L_X σ = σ` (`TauCeti.mpullback_mlieDerivForm_apply_of_eventually_related`),
which makes it Liouville for `ι^*σ`. Along the boundary, which is
the level (`TauCeti.boundary_scalarRegularSublevel`), a tangent vector of `W` points outward
exactly when `df` is positive on its image under `dι`
(`TauCeti.isOutwardPointing_scalarRegularSublevel_iff_mfderiv`), and `dι` sends the pulled-back
field to `X` (`VectorField.mfderiv_apply_mpullback`), so `df(X) > 0` gives the condition.

## Main results

* `SymplecticGeometry.isStrongFilling_scalarRegularSublevel_of_subset`: the regular sublevel is a
  strong filling whose field is Liouville on all of it, when the field is smooth and Liouville
  only on an open set that contains the sublevel; the Lie derivative is compared point by point
  (`TauCeti.mpullback_mlieDerivForm_apply_of_eventually_related`).
* `SymplecticGeometry.isStrongFilling_scalarRegularSublevel`: the case of a field smooth and
  Liouville on all of `M`.
* `SymplecticGeometry.fillingContactForm_scalarRegularSublevel_eq_neg_mpullback_interiorₗ`: when
  a regular sublevel is a strong filling for the pull-backs of `σ` and of a smooth field `X`, its
  contact form is minus the pull-back of `ι_X σ` along the inclusion of the level, since `dι`
  sends the pulled-back field to `X`.
* `SymplecticGeometry.isHorizontalMap_kerDistribution_fillingContactForm_scalarRegularSublevel`:
  when a regular sublevel is a strong filling for the pull-backs of `σ` and `X`, a map into the
  level is horizontal for the kernel of its contact form when its composite with the inclusion
  lies in a set `S` such that `ι_X σ` vanishes on the differential of every map into `S`. The
  contact form is `-ι^*(ι_Y ι^*σ)` for the pulled-back field `Y`, and `dι` sends `Y` to `X`, so
  the chain rule gives this.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Definition 3.5.38 (strong fillings)
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §11.1, for Liouville cobordisms and domains, whose field points outward along the (positive)
  boundary, and for the exhaustions of a Liouville manifold by compact domains with this property
-/

public section

open Module Set TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- **A regular sublevel of a field that is Liouville near it is a strong filling.** Let `σ` be a
symplectic form on a boundaryless manifold `M` of dimension `n + 1`, `c` a regular value of a
smooth function `f : M → ℝ`, and `U` an open set that contains the sublevel `{f ≤ c}`. Let `X` be
a vector field that is smooth on `U` and satisfies `L_X σ = σ` at every point of `U`, with
`df_x (X x) > 0` at every point `x` of the level `f⁻¹(c)`. Then the sublevel `{f ≤ c}`, with its
atlas `TauCeti.scalarRegularSublevelChartedSpace`, the pull-back of `σ` along the inclusion and
the pull-back of `X` along the inclusion, is a strong filling whose field is Liouville
everywhere. -/
theorem isStrongFilling_scalarRegularSublevel_of_subset (hn : finrank ℝ E = n + 1)
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {c : ℝ} (hc : IsRegularValue I 𝓘(ℝ) f c) {U : Set M} (hU : IsOpen U)
    (hfU : f ⁻¹' Iic c ⊆ U) {X : (x : M) → TangentSpace I x}
    (hX : ContMDiffOn I I.tangent ∞ (T% X) U)
    (hXσ : ∀ x ∈ U, mlieDerivForm X σ.val x = σ.val x)
    (hXf : ∀ x, f x = c → 0 < mvfderiv I f x (X x)) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hc hn
    haveI := isManifold_scalarRegularSublevel hc hn (by simp) hf
    IsStrongFilling
      (SmoothForm.mpullback Subtype.val
        (contMDiff_subtypeVal_scalarRegularSublevel hc hn (by simp) hf) σ)
      univ (VectorField.mpullback (𝓡∂ (n + 1)) I Subtype.val X) := by
  let := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hc hn
  have := isManifold_scalarRegularSublevel hc hn (by simp) hf
  have hι := contMDiff_subtypeVal_scalarRegularSublevel hc hn (by simp) hf
  have hinv := isInvertible_mfderiv_subtypeVal_scalarRegularSublevel (hf.of_le (by simp)) hc hn
  -- The field is smooth near each point of the sublevel, which lies in the open set `U`.
  have hXat (x : {x | f x ≤ c}) : ContMDiffAt I I.tangent ∞ (T% X) (x : M) :=
    hX.contMDiffAt (hU.mem_nhds (hfU x.property))
  -- The pulled-back field is smooth, and it is `ι`-related to `X` since `dι` is invertible.
  have hY : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (T% (VectorField.mpullback (𝓡∂ (n + 1)) I Subtype.val X)) := fun x ↦
    (hXat x).mpullback_vectorField_preimage (hι x) (hinv x) (by simp)
  refine ⟨(hσ.isNondegenerate.hasSymplecticTangentImages_of_surjective
      fun x ↦ (hinv x).surjective).isSymplectic_mpullback hσ hι fun x ↦ (hinv x).injective,
    isOpen_univ, subset_univ _, .intro hY fun x hx ↦ ?_, fun x _ ↦ ?_⟩
  · rw [boundary_scalarRegularSublevel hc hn (by simp) hf] at hx
    rw [isOutwardPointing_scalarRegularSublevel_iff_mfderiv (hf.of_le (by simp)) hn hc hx,
      VectorField.mfderiv_apply_mpullback (hinv x)]
    exact hXf x hx
  · -- At each point, `L_Y (ι^* σ) = ι^* (L_X σ) = ι^* σ`.
    rw [SmoothForm.coe_mpullback, ← mpullback_mlieDerivForm_apply_of_eventually_related
      ((hι x).of_le (by simp)) ((σ.isSmoothForm.of_le (by simp)).contMDiff (x : M))
      (((σ.isSmoothForm.mpullback hι).of_le (by simp)).contMDiff.mdifferentiable one_ne_zero x)
      (.of_forall fun _ ↦ rfl) ((hXat x).of_le (by simp))
      ((hY x).mdifferentiableAt (by simp))
      (.of_forall fun y ↦ VectorField.mfderiv_apply_mpullback (hinv y) X)]
    exact mpullback_apply_congr (hXσ _ (hfU x.property))

/-- **A regular sublevel of a Liouville field is a strong filling.** Let `σ` be a symplectic form
on a boundaryless manifold `M` of dimension `n + 1`, `X` a smooth Liouville vector field of `σ`,
and `c` a regular value of a smooth function `f : M → ℝ` with `df_x (X x) > 0` at every point `x`
of the level `f⁻¹(c)`. Then the sublevel `{f ≤ c}`, with its atlas
`TauCeti.scalarRegularSublevelChartedSpace`, the pull-back of `σ` along the inclusion and the
pull-back of `X` along the inclusion, is a strong filling whose field is Liouville everywhere. -/
theorem isStrongFilling_scalarRegularSublevel (hn : finrank ℝ E = n + 1)
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X)) (hXσ : IsLiouvilleVectorField σ.val X)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {c : ℝ}
    (hc : IsRegularValue I 𝓘(ℝ) f c)
    (hXf : ∀ x, f x = c → 0 < mvfderiv I f x (X x)) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hc hn
    haveI := isManifold_scalarRegularSublevel hc hn (by simp) hf
    IsStrongFilling
      (SmoothForm.mpullback Subtype.val
        (contMDiff_subtypeVal_scalarRegularSublevel hc hn (by simp) hf) σ)
      univ (VectorField.mpullback (𝓡∂ (n + 1)) I Subtype.val X) :=
  isStrongFilling_scalarRegularSublevel_of_subset hn hσ hf hc isOpen_univ (subset_univ _)
    hX.contMDiffOn (fun x _ ↦ congrFun (isLiouvilleVectorField_iff.1 hXσ) x) hXf

/-- **The contact form of a regular sublevel is minus the restriction of `ι_X σ`.** Let `f` be a
smooth function on a boundaryless manifold `M` of dimension `n + 1`, `c` a regular value of `f`,
`σ` a smooth two-form and `X` a smooth vector field on `M`. Suppose that the sublevel
`W = {f ≤ c}`, with its atlas `TauCeti.scalarRegularSublevelChartedSpace` and the pull-backs `σ'`
and `Y` of `σ` and `X` along the inclusion `W → M`, is a strong filling `hW`. Then the contact
form `fillingContactForm σ' Y` on the boundary `∂W` is minus the pull-back of `ι_X σ` along the
inclusion `∂W → M`. -/
theorem fillingContactForm_scalarRegularSublevel_eq_neg_mpullback_interiorₗ
    (hn : finrank ℝ E = n + 1) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {c : ℝ}
    (hc : IsRegularValue I 𝓘(ℝ) f c) (σ : SmoothTwoForm I M) {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X)) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hc hn
    haveI := isManifold_scalarRegularSublevel hc hn (by simp) hf
    ∀ {U : Set {x | f x ≤ c}} (hW : IsStrongFilling
        (SmoothForm.mpullback Subtype.val
          (contMDiff_subtypeVal_scalarRegularSublevel hc hn (by simp) hf) σ)
        U (VectorField.mpullback (𝓡∂ (n + 1)) I Subtype.val X))
      (hι : ContMDiff (𝓡 n) I ∞
        (fun v : (𝓡∂ (n + 1)).boundary {x | f x ≤ c} ↦ ((v : {x | f x ≤ c}) : M))),
      fillingContactForm
          (SmoothForm.mpullback Subtype.val
            (contMDiff_subtypeVal_scalarRegularSublevel hc hn (by simp) hf) σ)
          hW.fieldSection =
        -SmoothForm.mpullback _ hι (σ.interiorₗ ⟨X, hX⟩) := by
  let := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hc hn
  have := isManifold_scalarRegularSublevel hc hn (by simp) hf
  have hW := contMDiff_subtypeVal_scalarRegularSublevel hc hn (by simp) hf
  have hinv := isInvertible_mfderiv_subtypeVal_scalarRegularSublevel (hf.of_le (by simp)) hc hn
  have hb :=
    (isSmoothEmbedding_subtypeVal_boundary (n := n) (k := (⊤ : ℕ∞)) {x | f x ≤ c}).contMDiff
  intro U hF hι
  rw [fillingContactForm_def]
  congr 1
  refine Subtype.ext (funext fun v ↦ ?_)
  -- The inclusion `∂W → M` is the composite of the inclusions `∂W → W` and `W → M`, and the
  -- differential of `W → M` sends the pulled-back field to `X`.
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, SmoothTwoForm.coe_interiorₗ,
    SmoothTwoForm.coe_interiorₗ,
    ← Function.comp_def Subtype.val Subtype.val,
    mpullback_comp_at ((hb v).mdifferentiableAt (by simp)) ((hW _).mdifferentiableAt (by simp))]
  refine mpullback_apply_congr (Eq.symm ((mpullback_interior_at Subtype.val _ X _
    (VectorField.mfderiv_apply_mpullback (hinv _) X)).trans ?_))
  rw [IsStrongFilling.coe_fieldSection, SmoothForm.coe_mpullback]

section Horizontal

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- **Maps into a set on which `ι_X σ` vanishes are horizontal in a regular level.** Let `f` be a
smooth function on a boundaryless manifold `M` of dimension `n + 1`, `c` a regular value of `f`,
`σ` a two-form and `X` a vector field on `M`, and `S` a set of `M` such that the one-form
`ι_X σ` vanishes at `g y` on the image of the differential of `g` at `y`, for every map
`g : N → M` with range in `S` that is differentiable at `y`. Suppose that the sublevel
`W = {f ≤ c}`, with its atlas `TauCeti.scalarRegularSublevelChartedSpace` and the pull-backs `σ'`
and `Y` of `σ` and `X` along the inclusion `W → M`, is a strong filling `hW` (as
`isStrongFilling_scalarRegularSublevel` gives for a Liouville field), and give the boundary of
`W`, which is the level `{f = c}`, the contact form `α = fillingContactForm σ' Y`. Then every map
`γ : N → ∂W` whose composite with the inclusion `∂W → M` takes values in `S` is horizontal for
the kernel distribution of `α`. -/
theorem isHorizontalMap_kerDistribution_fillingContactForm_scalarRegularSublevel
    (hn : finrank ℝ E = n + 1) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {c : ℝ}
    (hc : IsRegularValue I 𝓘(ℝ) f c) {σ : SmoothTwoForm I M} {X : (x : M) → TangentSpace I x}
    {S : Set M}
    (hS : ∀ {g : N → M} {y : N}, range g ⊆ S → MDifferentiableAt IN I g y →
      ∀ v : TangentSpace IN y, RoughForm.interior X σ.val (g y) ![mfderiv IN I g y v] = 0) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hc hn
    haveI := isManifold_scalarRegularSublevel hc hn (by simp) hf
    ∀ {U : Set {x | f x ≤ c}} (hW : IsStrongFilling
        (SmoothForm.mpullback Subtype.val
          (contMDiff_subtypeVal_scalarRegularSublevel hc hn (by simp) hf) σ)
        U (VectorField.mpullback (𝓡∂ (n + 1)) I Subtype.val X))
      {γ : N → (𝓡∂ (n + 1)).boundary {x | f x ≤ c}},
      range (fun y ↦ ((γ y : {x | f x ≤ c}) : M)) ⊆ S →
      IsHorizontalMap IN (SmoothForm.kerDistribution (fillingContactForm
        (SmoothForm.mpullback Subtype.val
          (contMDiff_subtypeVal_scalarRegularSublevel hc hn (by simp) hf) σ)
        hW.fieldSection)) γ := by
  let := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hc hn
  have := isManifold_scalarRegularSublevel hc hn (by simp) hf
  have hι := contMDiff_subtypeVal_scalarRegularSublevel hc hn (by simp) hf
  have hinv := isInvertible_mfderiv_subtypeVal_scalarRegularSublevel (hf.of_le (by simp)) hc hn
  have hb :=
    (isSmoothEmbedding_subtypeVal_boundary (n := n) (k := (⊤ : ℕ∞)) {x | f x ≤ c}).contMDiff
  intro U hW γ hs
  rw [isHorizontalMap_iff_range_mfderiv_le]
  intro y
  by_cases hγ : MDifferentiableAt IN (𝓡 n) γ y
  swap
  · simp [mfderiv_zero_of_not_mdifferentiableAt hγ]
  rintro _ ⟨v, rfl⟩
  let w : {x | f x ≤ c} := (γ y).val
  have hιw : MDifferentiableAt (𝓡∂ (n + 1)) I Subtype.val w :=
    (hι w).mdifferentiableAt (by simp)
  have hbw := (hb (γ y)).mdifferentiableAt (by simp)
  have hbγ := hbw.comp y hγ
  have h0 := hS (g := Subtype.val ∘ Subtype.val ∘ γ) hs (hιw.comp y hbγ) v
  rw [mfderiv_comp_apply y hιw hbγ, mfderiv_comp_apply y hbw hγ, Function.comp_apply,
    Function.comp_apply, ← mpullback_apply_one, mpullback_interior_at _ _ _ _
    (VectorField.mfderiv_apply_mpullback (hinv w) X)] at h0
  rw [SmoothForm.mem_kerDistribution, coe_fillingContactForm, Pi.neg_apply,
    neg_apply, mpullback_apply_one, IsStrongFilling.coe_fieldSection,
    SmoothForm.coe_mpullback]
  exact neg_eq_zero.2 h0

end Horizontal

end SymplecticGeometry

end
