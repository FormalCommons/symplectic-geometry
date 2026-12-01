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

open TauCeti
open scoped Manifold ContDiff LinearAlgebra.Projectivization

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

end IsLefschetzChart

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
  · have hx' := (φ.isRegularPoint_comp_iff (by simp)).1 hx
    rw [mfderiv_comp x ((h.contMDiff (φ x)).mdifferentiableAt (by simp))
        (φ.mdifferentiable (by simp) x), ContinuousLinearMap.toLinearMap_comp, LinearMap.ker_comp,
      ← φ.mfderivToContinuousLinearEquiv_toLinearMap (by simp) x,
      LinearMap.BilinForm.nondegenerate_restrict_comap_iff _ fun u v ↦ ?_]
    · exact h.isNondegenerate_ker (φ x) hx'
    · rw [SmoothForm.bilinFormAt_apply, SmoothForm.bilinFormAt_apply, SmoothForm.eval₂_mpullback]
      simp only [ContinuousLinearEquiv.coe_toLinearEquiv,
        Diffeomorph.mfderivToContinuousLinearEquiv_apply]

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

omit [FiniteDimensional ℝ E] [IsManifold I ∞ X] [FiniteDimensional ℝ E'] in
/-- `remodelDiffeomorph Φ X` maps the complement of a finite set `B` in `X` onto that of `B` in
`Remodel Φ X`. -/
theorem mem_complOpens_iff_remodelDiffeomorph_mem (x : X) :
    x ∈ (B : Finset X).complOpens ↔ remodelDiffeomorph Φ X x ∈ B.complOpens := by
  rw [remodelDiffeomorph_apply]
  exact mem_complOpens_remodel_iff Φ X B x

omit [FiniteDimensional ℝ E] [IsManifold I ∞ X] [FiniteDimensional ℝ E'] in
/-- A map `π` on the complement of `B` in `Remodel Φ X`, composed with the restriction of
`remodelDiffeomorph Φ X`, is the same map read on the complement of `B` in `X`. -/
theorem comp_subtype_remodelDiffeomorph {Z : Type*} (π : B.complOpens → Z) :
    π ∘ (remodelDiffeomorph Φ X).subtype (mem_complOpens_iff_remodelDiffeomorph_mem Φ B) =
      fun x : (B : Finset X).complOpens ↦
        π ⟨x, (mem_complOpens_remodel_iff Φ X B _).1 x.property⟩ :=
  funext fun x ↦ congrArg π (Subtype.ext
    (((remodelDiffeomorph Φ X).subtype_apply_coe
      (mem_complOpens_iff_remodelDiffeomorph_mem Φ B) x).trans
      (remodelDiffeomorph_apply Φ X x.val)))

/-- **Lefschetz pencils on a re-modelled manifold.** A map `π` on the complement of `B` in
`Remodel Φ X` is a Lefschetz pencil with base locus `B` for `σ` and `J` if and only if the same
map, on the complement of the same set `B` in `X`, is one for the form and almost complex
structure pulled back along `remodelDiffeomorph Φ X`. -/
theorem isLefschetzPencil_remodel_iff {σ : SmoothTwoForm I' (Remodel Φ X)}
    {J : SmoothAlmostComplexStructure I' (Remodel Φ X)} {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)} :
    IsLefschetzPencil
        (SmoothForm.mpullback (remodelDiffeomorph Φ X) (remodelDiffeomorph Φ X).contMDiff σ)
        (J.pullback (remodelDiffeomorph Φ X)) (B : Finset X)
        (fun x : (B : Finset X).complOpens ↦
          π ⟨x, (mem_complOpens_remodel_iff Φ X B _).1 x.property⟩) ↔
      IsLefschetzPencil σ J B π := by
  rw [← comp_subtype_remodelDiffeomorph]
  exact isLefschetzPencil_pullback_iff _ _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ X] [FiniteDimensional ℝ E'] in
/-- The fibre closures of a map `π` on the complement of `B` in `Remodel Φ X`, read on the
complement of `B` in `X`, are those of `π`. -/
theorem fiberClosure_remodel {Z : Type*} (π : B.complOpens → Z) (t : Z) :
    fiberClosure (B : Finset X)
        (fun x : (B : Finset X).complOpens ↦
          π ⟨x, (mem_complOpens_remodel_iff Φ X B _).1 x.property⟩)
        t =
      fiberClosure B π t := by
  rw [← comp_subtype_remodelDiffeomorph]
  exact (fiberClosure_comp_subtype π (remodelDiffeomorph Φ X) _ t).trans (by
    rw [coe_remodelDiffeomorph, coe_remodelHomeomorph]
    exact Set.preimage_id)

end Remodel

end SymplecticGeometry

end
