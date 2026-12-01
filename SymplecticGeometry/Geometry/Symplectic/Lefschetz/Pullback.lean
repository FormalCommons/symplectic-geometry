/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
public import SymplecticGeometry.Geometry.Manifold.ModelTransport.Remodel
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.LocalPullback
import SymplecticGeometry.LinearAlgebra.BilinearForm.Nondegenerate
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Pulling Lefschetz charts, fibrations and pencils back along a diffeomorphism

Let `φ : X → Y` be a smooth diffeomorphism of finite-dimensional real manifolds. A Lefschetz chart
`ψ` of `π : Y → ℂℙ¹` at `φ x`, for an almost complex structure `J`, gives the Lefschetz chart
`φ` followed by `ψ` of `π ∘ φ` at `x`, for Tau Ceti's pulled-back structure
`SmoothAlmostComplexStructure.pullback φ J`, with the same affine chart of `ℂℙ¹`
(`SymplecticGeometry.IsLefschetzChart.pullback`).

So a Lefschetz fibration `π` for a two-form `σ` and `J` gives the Lefschetz fibration `π ∘ φ`
for the pulled-back form `SmoothForm.mpullback φ _ σ` and `J.pullback φ`
(`SymplecticGeometry.IsLefschetzFibration.pullback`). The critical set of `π ∘ φ` is the preimage
of that of `π` (`IsLocalDiffeomorph.criticalSet_comp`), tameness is Tau Ceti's
`TauCeti.SmoothTwoForm.Tames.pullback`, and on kernels of derivatives the derivative of `φ`
carries the bilinear form of the pulled-back form to that of `σ`
(`LinearMap.BilinForm.nondegenerate_restrict_comap_iff`). Pulling back again along `φ⁻¹`
(Tau Ceti's `TauCeti.SmoothForm.mpullback_symm_mpullback` and the library's
`TauCeti.SmoothAlmostComplexStructure.pullback_symm_pullback`) gives the converse
(`SymplecticGeometry.isLefschetzFibration_pullback_iff`).

The same holds pointwise along a smooth map `φ` that is only a local diffeomorphism at `x`, and
for maps that agree with `π ∘ φ` only near `x`. If `φ` is pseudoholomorphic near `x`, a
Lefschetz chart `ψ` of `π` at `φ x` gives one of `π ∘ φ` at `x`: a partial diffeomorphism that
agrees with `φ` (a restriction of the inverse of Mathlib's
`IsLocalDiffeomorphAt.localInverse`), followed by `ψ`, with source in any given neighbourhood of
`x` (`SymplecticGeometry.IsLefschetzChart.exists_trans_of_isLocalDiffeomorphAt`). A form that
agrees at `x` with the pull-back of `σ` is nondegenerate on the kernel of the derivative of
`π ∘ φ` at `x` exactly when `σ` is so at `φ x`
(`SymplecticGeometry.nondegenerate_restrict_ker_mfderiv_iff_of_isLocalDiffeomorphAt`,
and `SymplecticGeometry.nondegenerate_restrict_ker_mfderiv_mpullback_comp_iff` for the
pulled-back form itself, which gives the kernel step of the global case).

For a pencil `π`, defined off a finite set `B` of `Y`, take a finite set `B'` of `X` whose
complement `φ` maps onto that of `B`, such as the image of `B` under `φ⁻¹`. Off the base loci,
`φ` restricts to Tau Ceti's diffeomorphism `Diffeomorph.subtype`, along which the fibration
part is pulled back; this needs that restricting a pulled-back form or almost complex structure
is pulling back the restriction (Tau Ceti's `SmoothForm.mpullback_mpullback_of_comp_eq` and the
library's `TauCeti.SmoothAlmostComplexStructure.restrictOpen_pullback`). At a base point the chart
is `φ` followed by a chart at its image. So `π` composed with the restriction of `φ` is a
Lefschetz pencil with base locus `B'` (`SymplecticGeometry.IsLefschetzPencil.pullback`), with
converse `SymplecticGeometry.isLefschetzPencil_pullback_iff`, and its fibre closures are the
preimages under `φ` of those of `π` (`SymplecticGeometry.fiberClosure_comp_subtype`).

For a diffeomorphism of model spaces `Φ`, the diffeomorphism `remodelDiffeomorph Φ X` from `X` to
`Remodel Φ X` is the identity of the underlying type, so the same map, the same base locus and
the same fibre closures serve on both sides (`SymplecticGeometry.isLefschetzFibration_remodel_iff`,
`SymplecticGeometry.isLefschetzPencil_remodel_iff`, `SymplecticGeometry.fiberClosure_remodel`).

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Definition 7.4.10.
-/

public section

open TauCeti Filter Set
open scoped Manifold ContDiff LinearAlgebra.Projectivization Topology

namespace SymplecticGeometry

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' ∞ Y]
  {J : SmoothAlmostComplexStructure I' Y}

section Fibration

variable {π : Y → ℙ ℂ (Fin 2 → ℂ)}

namespace IsLefschetzChart

/-- **Pulling a Lefschetz chart back along a diffeomorphism.** If `ψ` is a Lefschetz chart of
`π` at `φ x` for `J`, then `φ` followed by `ψ` is a Lefschetz chart of `π ∘ φ` at `x` for the
pulled-back structure `J.pullback φ`, with the same affine chart. -/
theorem pullback {x : X} {ψ : PartialDiffeomorph I' 𝓘(ℝ, Fin 2 → ℂ) Y (Fin 2 → ℂ) ∞} {i : Fin 2}
    (φ : X ≃ₘ⟮I, I'⟯ Y) (h : IsLefschetzChart J π (φ x) ψ i) :
    IsLefschetzChart (J.pullback φ) (π ∘ φ) x (φ.toPartialDiffeomorph.trans ψ) i := by
  have hsrc : (φ.toPartialDiffeomorph.trans ψ).source = φ ⁻¹' ψ.source := by
    simp
  have hcoe : ⇑(φ.toPartialDiffeomorph.trans ψ) = ψ ∘ φ := by
    rw [PartialDiffeomorph.coe_trans, Diffeomorph.coe_toPartialDiffeomorph]
  refine ⟨?_, ?_, fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hsrc]
    exact h.mem_source
  · rw [hcoe, Function.comp_apply]
    exact h.apply_eq_zero
  · rw [hsrc] at hy
    exact h.source_subset hy
  · rw [hsrc] at hy
    rw [hcoe]
    exact (h.isPseudoholomorphicAt _ hy).comp
      (isPseudoholomorphic_iff.1 (SmoothAlmostComplexStructure.isPseudoholomorphic_pullback φ J) y)
  · rw [hsrc] at hy
    rw [hcoe]
    exact h.affineChart_apply _ hy

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- **Lefschetz charts along a local diffeomorphism.** Let `φ : X → Y` be a local diffeomorphism
at `x` that is pseudoholomorphic from `J₀` to `J` near `x`, and let `f` agree with `π ∘ φ` near
`x`. If `ψ` is a Lefschetz chart of `π` at `φ x` for `J`, then for every neighbourhood `U` of `x`
there is a partial diffeomorphism `Φ`, agreeing with `φ` on its source and with source in `U`,
such that `Φ` followed by `ψ` is a Lefschetz chart of `f` at `x` for `J₀`, with the same affine
chart. -/
theorem exists_trans_of_isLocalDiffeomorphAt {x : X} {φ : X → Y}
    {ψ : PartialDiffeomorph I' 𝓘(ℝ, Fin 2 → ℂ) Y (Fin 2 → ℂ) ∞} {i : Fin 2}
    (h : IsLefschetzChart J π (φ x) ψ i) (hφ : IsLocalDiffeomorphAt I I' ∞ φ x)
    {J₀ : SmoothAlmostComplexStructure I X} (hJ : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt J₀ J φ y)
    {f : X → ℙ ℂ (Fin 2 → ℂ)} (hf : f =ᶠ[𝓝 x] π ∘ φ) {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ Φ : PartialDiffeomorph I I' X Y ∞, Φ.source ⊆ U ∧ EqOn φ Φ Φ.source ∧
      IsLefschetzChart J₀ f x (Φ.trans ψ) i := by
  set Φ := hφ.localInverse.symm
  have hxΦ : x ∈ Φ.source := by simpa [Φ] using hφ.localInverse_mem_target
  have hφΦ : EqOn φ Φ Φ.source := by simpa [Φ] using hφ.eqOn_localInverse_symm
  obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hU hJ) hf)
  set Φ' := Φ.restrOpen W hWo
  have hsrc : Φ'.source = Φ.source ∩ W := Φ.restrOpen_source hWo
  have hφΦ' : EqOn φ Φ' Φ'.source := by
    rw [hsrc, Φ.coe_restrOpen hWo]
    exact hφΦ.mono inter_subset_left
  have hW : ∀ y ∈ Φ'.source, (y ∈ U ∧ IsPseudoholomorphicAt J₀ J φ y) ∧ f y = π (φ y) :=
    fun y hy ↦ hWsub (hsrc ▸ hy).2
  have hx : x ∈ Φ'.source := hsrc ▸ ⟨hxΦ, hxW⟩
  have hφx : φ x = Φ' x := hφΦ' hx
  refine ⟨Φ', fun y hy ↦ (hW y hy).1.1, hφΦ', ?_, ?_, fun y hy ↦ ?_, fun y hy ↦ ?_,
    fun y hy ↦ ?_⟩
  · rw [PartialDiffeomorph.trans_source]
    exact ⟨hx, show Φ' x ∈ ψ.source from hφx ▸ h.mem_source⟩
  · rw [PartialDiffeomorph.coe_trans, Function.comp_apply, ← hφx]
    exact h.apply_eq_zero
  · rw [PartialDiffeomorph.trans_source] at hy
    rw [Set.mem_preimage, (hW y hy.1).2, hφΦ' hy.1]
    exact h.source_subset hy.2
  · rw [PartialDiffeomorph.trans_source] at hy
    rw [PartialDiffeomorph.coe_trans]
    exact (h.isPseudoholomorphicAt _ hy.2).comp ((hW y hy.1).1.2.congr_of_eventuallyEq
      (eventuallyEq_of_mem (Φ'.open_source.mem_nhds hy.1) hφΦ').symm)
  · rw [PartialDiffeomorph.trans_source] at hy
    rw [(hW y hy.1).2, (hW x hx).2, PartialDiffeomorph.coe_trans, Function.comp_apply,
      hφΦ' hy.1]
    exact h.affineChart_apply _ hy.2

end IsLefschetzChart

section Kernel

variable {F G Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {I'' : ModelWithCorners ℝ F G} [TopologicalSpace Z] [ChartedSpace G Z]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- **The kernel condition along a local diffeomorphism.** Let `φ : X → Y` be a local
diffeomorphism at `x`, let `f : X → Z` agree with `g ∘ φ` near `x`, and let the two-form `τ` at
`x` be the pull-back of `σ` at `φ x` by the derivative of `φ`. Then `τ` is nondegenerate on the
kernel of the derivative of `f` at `x` if and only if `σ` is nondegenerate on the kernel of the
derivative of `g` at `φ x`. -/
theorem nondegenerate_restrict_ker_mfderiv_iff_of_isLocalDiffeomorphAt {x : X} {φ : X → Y}
    (hφ : IsLocalDiffeomorphAt I I' ∞ φ x) {τ : SmoothTwoForm I X} {σ : SmoothTwoForm I' Y}
    (hτ : ∀ v w, τ.eval₂ x v w = σ.eval₂ (φ x) (mfderiv I I' φ x v) (mfderiv I I' φ x w))
    {g : Y → Z} {f : X → Z} (hf : f =ᶠ[𝓝 x] g ∘ φ) :
    ((τ.bilinFormAt x).restrict (mfderiv I I'' f x).ker).Nondegenerate ↔
      ((σ.bilinFormAt (φ x)).restrict (mfderiv I' I'' g (φ x)).ker).Nondegenerate := by
  have hker : (mfderiv I I'' f x).ker = (mfderiv I I'' (g ∘ φ) x).ker := by
    ext v
    simp [hf.mfderiv_eq]
  have he : (hφ.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.toLinearMap =
      (mfderiv I I' φ x).toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap (hφ.mfderivToContinuousLinearEquiv_coe (by simp))
  rw [hker, hφ.mfderiv_comp (by simp), ContinuousLinearMap.toLinearMap_comp,
    LinearMap.ker_comp, ← he, LinearMap.BilinForm.nondegenerate_restrict_comap_iff _ fun u v ↦ ?_]
  rw [SmoothForm.bilinFormAt_apply, SmoothForm.bilinFormAt_apply, hτ,
    ContinuousLinearEquiv.coe_toLinearEquiv,
    ← ContinuousLinearEquiv.coe_coe (hφ.mfderivToContinuousLinearEquiv _),
    hφ.mfderivToContinuousLinearEquiv_coe]

/-- **The kernel condition for a pulled-back form.** If the smooth map `φ : X → Y` is a local
diffeomorphism at `x`, then the pull-back of `σ` along `φ` is nondegenerate on the kernel of the
derivative of `g ∘ φ` at `x` if and only if `σ` is nondegenerate on the kernel of the derivative
of `g` at `φ x`. -/
theorem nondegenerate_restrict_ker_mfderiv_mpullback_comp_iff {x : X} {φ : X → Y}
    (hφc : ContMDiff I I' ∞ φ) (hφ : IsLocalDiffeomorphAt I I' ∞ φ x) (σ : SmoothTwoForm I' Y)
    (g : Y → Z) :
    (((SmoothForm.mpullback φ hφc σ).bilinFormAt x).restrict
        (mfderiv I I'' (g ∘ φ) x).ker).Nondegenerate ↔
      ((σ.bilinFormAt (φ x)).restrict (mfderiv I' I'' g (φ x)).ker).Nondegenerate :=
  nondegenerate_restrict_ker_mfderiv_iff_of_isLocalDiffeomorphAt hφ
    (SmoothForm.eval₂_mpullback φ hφc σ x) EventuallyEq.rfl

end Kernel

namespace IsLefschetzFibration

variable {σ : SmoothTwoForm I' Y}

/-- **Pulling a Lefschetz fibration back along a diffeomorphism.** If `π` is a Lefschetz fibration
on `Y` for `σ` and `J`, then `π ∘ φ` is one on `X` for the pulled-back form and almost complex
structure. -/
theorem pullback (h : IsLefschetzFibration σ J π) (φ : X ≃ₘ⟮I, I'⟯ Y) :
    IsLefschetzFibration (SmoothForm.mpullback φ φ.contMDiff σ) (J.pullback φ) (π ∘ φ) := by
  have hcrit : criticalSet I 𝓘(ℝ, Fin 1 → ℂ) (π ∘ φ) =
      φ ⁻¹' criticalSet I' 𝓘(ℝ, Fin 1 → ℂ) π :=
    φ.isLocalDiffeomorph.criticalSet_comp (by simp) π
  refine ⟨h.contMDiff.comp φ.contMDiff, h.tames.pullback φ, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [hcrit]
    exact fun x hx y hy hxy ↦ φ.injective (h.injOn_criticalPoints hx hy hxy)
  · rw [hcrit]
    intro p hp
    obtain ⟨ψ, i, hψ⟩ := h.exists_model (φ p) hp
    exact ⟨_, i, hψ.pullback φ⟩
  · exact (nondegenerate_restrict_ker_mfderiv_mpullback_comp_iff φ.contMDiff
      (φ.isLocalDiffeomorph x) σ π).2
      (h.isNondegenerate_ker (φ x) ((φ.isRegularPoint_comp_iff (by simp)).1 hx))

end IsLefschetzFibration

/-- **Lefschetz fibrations along a diffeomorphism.** For a diffeomorphism `φ : X → Y`, the map
`π ∘ φ` is a Lefschetz fibration on `X` for the pulled-back form and almost complex structure if
and only if `π` is a Lefschetz fibration on `Y` for `σ` and `J`. -/
theorem isLefschetzFibration_pullback_iff {σ : SmoothTwoForm I' Y} (φ : X ≃ₘ⟮I, I'⟯ Y) :
    IsLefschetzFibration (SmoothForm.mpullback φ φ.contMDiff σ) (J.pullback φ) (π ∘ φ) ↔
      IsLefschetzFibration σ J π := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pullback φ⟩
  have h' := h.pullback φ.symm
  rwa [SmoothForm.mpullback_symm_mpullback, SmoothAlmostComplexStructure.pullback_symm_pullback,
    Function.comp_assoc, show (φ : X → Y) ∘ φ.symm = id from funext φ.apply_symm_apply,
    Function.comp_id] at h'

end Fibration

namespace IsLefschetzPencil

variable [T1Space X] [T1Space Y] {σ : SmoothTwoForm I' Y} {B : Finset Y}
  {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)} {B' : Finset X}

/-- **Pulling a Lefschetz pencil back along a diffeomorphism.** Let `φ : X → Y` be a
diffeomorphism carrying the complement of the finite set `B'` onto that of `B`. If `π` is a
Lefschetz pencil on `Y` with base locus `B` for `σ` and `J`, then `π` composed with the
restriction of `φ` is a Lefschetz pencil on `X` with base locus `B'` for the pulled-back form and
almost complex structure. -/
theorem pullback (h : IsLefschetzPencil σ J B π) (φ : X ≃ₘ⟮I, I'⟯ Y)
    (hB : ∀ x, x ∈ B'.complOpens ↔ φ x ∈ B.complOpens) :
    IsLefschetzPencil (SmoothForm.mpullback φ φ.contMDiff σ) (J.pullback φ) B'
      (π ∘ φ.subtype hB) where
  tames := h.tames.pullback φ
  isLefschetzFibration := by
    rw [SmoothForm.mpullback_mpullback_of_comp_eq _ _ (φ.subtype hB).contMDiff
        contMDiff_subtypeVal (funext (φ.subtype_apply_coe hB)).symm,
      SmoothAlmostComplexStructure.restrictOpen_pullback φ hB]
    exact h.isLefschetzFibration.pullback (φ.subtype hB)
  exists_chart b hb := by
    have hφb : φ b ∈ B := by
      simpa using (hB b).not.1 (by simpa using hb)
    obtain ⟨ψ, h0, h1, h2, h3⟩ := h.exists_chart (φ b) hφb
    have hsrc : (φ.toPartialDiffeomorph.trans ψ).source = φ ⁻¹' ψ.source := by
      simp
    have hcoe : ⇑(φ.toPartialDiffeomorph.trans ψ) = ψ ∘ φ := by
      rw [PartialDiffeomorph.coe_trans, Diffeomorph.coe_toPartialDiffeomorph]
    refine ⟨φ.toPartialDiffeomorph.trans ψ, ?_, ?_, fun y hy ↦ ?_, fun x hx hx0 ↦ ?_⟩
    · rw [hsrc]
      exact h0
    · rw [hcoe, Function.comp_apply]
      exact h1
    · rw [hsrc] at hy
      rw [hcoe]
      exact (h2 _ hy).comp (isPseudoholomorphic_iff.1
        (SmoothAlmostComplexStructure.isPseudoholomorphic_pullback φ J) y)
    · rw [hsrc, Set.mem_preimage] at hx
      simp only [hcoe, Function.comp_apply] at hx0 ⊢
      simp only [← φ.subtype_apply_coe hB] at hx hx0 ⊢
      exact h3 (φ.subtype hB x) hx hx0

end IsLefschetzPencil

/-- **Lefschetz pencils along a diffeomorphism.** Let `φ : X → Y` be a diffeomorphism carrying the
complement of the finite set `B'` onto that of `B`. Then `π` composed with the restriction of `φ`
is a Lefschetz pencil on `X` with base locus `B'` for the pulled-back form and almost complex
structure if and only if `π` is a Lefschetz pencil on `Y` with base locus `B` for `σ` and `J`. -/
theorem isLefschetzPencil_pullback_iff [T1Space X] [T1Space Y] {σ : SmoothTwoForm I' Y}
    {B : Finset Y} {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)} {B' : Finset X} (φ : X ≃ₘ⟮I, I'⟯ Y)
    (hB : ∀ x, x ∈ B'.complOpens ↔ φ x ∈ B.complOpens) :
    IsLefschetzPencil (SmoothForm.mpullback φ φ.contMDiff σ) (J.pullback φ) B'
        (π ∘ φ.subtype hB) ↔ IsLefschetzPencil σ J B π := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pullback φ hB⟩
  have hB' : ∀ y, y ∈ B.complOpens ↔ φ.symm y ∈ B'.complOpens := fun y ↦ by
    rw [hB, Diffeomorph.apply_symm_apply]
  have h' := h.pullback φ.symm hB'
  have hπ : (π ∘ φ.subtype hB) ∘ φ.symm.subtype hB' = π :=
    funext fun y ↦ congrArg π (Subtype.ext (by
      rw [φ.subtype_apply_coe, φ.symm.subtype_apply_coe, φ.apply_symm_apply]))
  rwa [SmoothForm.mpullback_symm_mpullback, SmoothAlmostComplexStructure.pullback_symm_pullback,
    hπ] at h'

omit [FiniteDimensional ℝ E] [IsManifold I ∞ X] [FiniteDimensional ℝ E'] [IsManifold I' ∞ Y] in
/-- The fibre closures of the pull-back `π ∘ φ.subtype hB` of a map `π` on the complement of `B`
along a diffeomorphism `φ` are the preimages under `φ` of those of `π`. -/
theorem fiberClosure_comp_subtype [T1Space X] [T1Space Y] {B : Finset Y} {B' : Finset X}
    {Z : Type*} (π : B.complOpens → Z) (φ : X ≃ₘ⟮I, I'⟯ Y)
    (hB : ∀ x, x ∈ B'.complOpens ↔ φ x ∈ B.complOpens) (t : Z) :
    fiberClosure B' (π ∘ φ.subtype hB) t = φ ⁻¹' fiberClosure B π t :=
  fiberClosure_comp_eq_preimage hB (φ.subtype_apply_coe hB) π t

/-! ### Re-modelling

For a diffeomorphism of model spaces `Φ : H → H'`, the diffeomorphism `remodelDiffeomorph Φ X`
is the identity of the underlying type, so the transports above keep the map, the base locus and
the fibre closures as they are. -/

section Remodel

variable (Φ : H ≃ₘ⟮I, I'⟯ H')

/-- **Lefschetz fibrations on a re-modelled manifold.** A map `π` on `Remodel Φ X` is a Lefschetz
fibration for `σ` and `J` if and only if the same map on `X` is one for the form and almost
complex structure pulled back along `remodelDiffeomorph Φ X`. -/
theorem isLefschetzFibration_remodel_iff {σ : SmoothTwoForm I' (Remodel Φ X)}
    {J : SmoothAlmostComplexStructure I' (Remodel Φ X)} {π : Remodel Φ X → ℙ ℂ (Fin 2 → ℂ)} :
    IsLefschetzFibration
        (SmoothForm.mpullback (remodelDiffeomorph Φ X) (remodelDiffeomorph Φ X).contMDiff σ)
        (J.pullback (remodelDiffeomorph Φ X)) (fun x : X ↦ π x) ↔
      IsLefschetzFibration σ J π := by
  have hπ : π ∘ remodelDiffeomorph Φ X = fun x : X ↦ π x := by
    rw [coe_remodelDiffeomorph, coe_remodelHomeomorph]
    rfl
  rw [← hπ]
  exact isLefschetzFibration_pullback_iff _

variable [T1Space X] (B : Finset (Remodel Φ X))

/-- **Lefschetz pencils on a re-modelled manifold.** A map `π` on the complement of `B` in
`Remodel Φ X` is a Lefschetz pencil with base locus `B` for `σ` and `J` if and only if the same
map, on the complement of the same set `B` in `X`, is one for the form and almost complex
structure pulled back along `remodelDiffeomorph Φ X`. -/
theorem isLefschetzPencil_remodel_iff {σ : SmoothTwoForm I' (Remodel Φ X)}
    {J : SmoothAlmostComplexStructure I' (Remodel Φ X)} {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)} :
    IsLefschetzPencil
        (SmoothForm.mpullback (remodelDiffeomorph Φ X) (remodelDiffeomorph Φ X).contMDiff σ)
        (J.pullback (remodelDiffeomorph Φ X)) (B : Finset X)
        (fun x : (B : Finset X).complOpens ↦ π ⟨x, x.property⟩) ↔
      IsLefschetzPencil σ J B π := by
  rw [← comp_subtype_remodelDiffeomorph Φ X B π]
  exact isLefschetzPencil_pullback_iff _ _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ X] [FiniteDimensional ℝ E'] in
/-- The fibre closures of a map `π` on the complement of `B` in `Remodel Φ X`, read on the
complement of `B` in `X`, are those of `π`. -/
theorem fiberClosure_remodel {Z : Type*} (π : B.complOpens → Z) (t : Z) :
    fiberClosure (B : Finset X)
        (fun x : (B : Finset X).complOpens ↦ π ⟨x, x.property⟩) t =
      fiberClosure B π t := by
  rw [← comp_subtype_remodelDiffeomorph Φ X B π]
  exact (fiberClosure_comp_subtype π (remodelDiffeomorph Φ X) _ t).trans (by
    rw [coe_remodelDiffeomorph, coe_remodelHomeomorph]
    exact Set.preimage_id)

end Remodel

end SymplecticGeometry

end
