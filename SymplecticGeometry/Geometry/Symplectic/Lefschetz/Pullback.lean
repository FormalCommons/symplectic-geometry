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
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.LocalPullback
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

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
`TauCeti.SmoothTwoForm.Tames.pullback`, and the kernel condition holds at `x` for the pulled-back
form exactly when it holds at `φ x` for `σ`
(`TauCeti.SmoothTwoForm.nondegenerate_restrict_ker_mfderiv_mpullback_comp_iff`, from
`SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph`). Pulling back
again along `φ⁻¹` (Tau Ceti's `TauCeti.SmoothForm.mpullback_symm_mpullback` and the library's
`TauCeti.SmoothAlmostComplexStructure.pullback_symm_pullback`) gives the converse
(`SymplecticGeometry.isLefschetzFibration_pullback_iff`).

Both chart results come from one for a partial diffeomorphism `Φ` that is pseudoholomorphic on
its source: `Φ` followed by a Lefschetz chart of `π` at `Φ x` is one of `π ∘ Φ` at `x`
(`SymplecticGeometry.IsLefschetzChart.trans`), followed by `IsLefschetzChart.congr` to change the
map on the source of the chart. So the same holds pointwise along a smooth map `φ` that is only a
local diffeomorphism at `x`, and for maps that agree with `π ∘ φ` only near `x`. If `φ` is
pseudoholomorphic near `x`, a Lefschetz chart `ψ` of `π` at `φ x` gives one of `π ∘ φ` at `x`: a
partial diffeomorphism that agrees with `φ` and is pseudoholomorphic on its source, which lies in
any given neighbourhood of `x`
(`IsLocalDiffeomorphAt.exists_partialDiffeomorph_isPseudoholomorphicAt`, in
`SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.LocalPullback`), followed by `ψ`
(`SymplecticGeometry.IsLefschetzChart.exists_trans_of_isLocalDiffeomorphAt`).

For a pencil `π`, defined off a finite set `B` of `Y`, take a finite set `B'` of `X` whose
complement `φ` maps onto that of `B`, such as the image of `B` under `φ⁻¹`. Off the base loci,
`φ` restricts to Tau Ceti's diffeomorphism `Diffeomorph.subtype`, along which the fibration
part is pulled back; this needs that restricting a pulled-back form or almost complex structure
is pulling back the restriction (Tau Ceti's `SmoothForm.mpullback_mpullback_of_comp_eq` and the
library's `TauCeti.SmoothAlmostComplexStructure.restrictOpen_pullback`). At a base point the chart
is `φ` followed by a chart at its image; this works along any partial diffeomorphism `Φ`
that is pseudoholomorphic on its source and sends `b` to a base point
(`SymplecticGeometry.IsPencilChart.trans`), so it also serves for a map that is only a local
diffeomorphism. So `π` composed with the restriction of `φ` is a
Lefschetz pencil with base locus `B'` (`SymplecticGeometry.IsLefschetzPencil.pullback`), with
converse `SymplecticGeometry.isLefschetzPencil_pullback_iff`, and its fibre closures are the
preimages under `φ` of those of `π` (`SymplecticGeometry.fiberClosure_comp_subtype`).

For a diffeomorphism of model spaces `Φ`, the diffeomorphism `remodelDiffeomorph Φ X` from `X` to
`Remodel Φ X` is the identity of the underlying type, so the same map, the same base locus and
the same fibre closures serve on both sides (`SymplecticGeometry.isLefschetzFibration_remodel_iff`,
`SymplecticGeometry.isLefschetzPencil_remodel_iff`, `SymplecticGeometry.fiberClosure_remodel`).

A pencil with empty base locus is defined on the open set `∅.complOpens`, which is all of `X`;
and along Tau Ceti's `Diffeomorph.ofTop`, the inclusion of that set, it is a Lefschetz
fibration on `X` (`SymplecticGeometry.IsLefschetzPencil.isLefschetzFibration_of_empty`).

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

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- **Lefschetz charts along a partial diffeomorphism.** Let `Φ : X → Y` be a partial
diffeomorphism that is defined at `x` and pseudoholomorphic from `J₀` to `J` at each point of
its source. If `ψ` is a Lefschetz chart of `π` at `Φ x` for `J`, then `Φ` followed by `ψ` is a
Lefschetz chart of `π ∘ Φ` at `x` for `J₀`, with the same affine chart. -/
theorem trans {x : X} {ψ : PartialDiffeomorph I' 𝓘(ℝ, Fin 2 → ℂ) Y (Fin 2 → ℂ) ∞} {i : Fin 2}
    {J₀ : SmoothAlmostComplexStructure I X} (Φ : PartialDiffeomorph I I' X Y ∞)
    (h : IsLefschetzChart J π (Φ x) ψ i) (hx : x ∈ Φ.source)
    (hJ : ∀ y ∈ Φ.source, IsPseudoholomorphicAt J₀ J Φ y) :
    IsLefschetzChart J₀ (π ∘ Φ) x (Φ.trans ψ) i :=
  ⟨⟨hx, h.mem_source⟩, h.apply_eq_zero, fun _ hy ↦ h.source_subset hy.2,
    fun y hy ↦ (h.isPseudoholomorphicAt _ hy.2).comp (hJ y hy.1),
    fun _ hy ↦ h.affineChart_apply _ hy.2⟩

/-- **Pulling a Lefschetz chart back along a diffeomorphism.** If `ψ` is a Lefschetz chart of
`π` at `φ x` for `J`, then `φ` followed by `ψ` is a Lefschetz chart of `π ∘ φ` at `x` for the
pulled-back structure `J.pullback φ`, with the same affine chart. -/
theorem pullback {x : X} {ψ : PartialDiffeomorph I' 𝓘(ℝ, Fin 2 → ℂ) Y (Fin 2 → ℂ) ∞} {i : Fin 2}
    (φ : X ≃ₘ⟮I, I'⟯ Y) (h : IsLefschetzChart J π (φ x) ψ i) :
    IsLefschetzChart (J.pullback φ) (π ∘ φ) x (φ.toPartialDiffeomorph.trans ψ) i :=
  (trans φ.toPartialDiffeomorph (by simpa using h) (by simp) fun y _ ↦ by
    simpa using isPseudoholomorphic_iff.1
      (SmoothAlmostComplexStructure.isPseudoholomorphic_pullback φ J) y).congr fun _ _ ↦ by simp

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
  obtain ⟨Φ, hx, hΦU, hφΦ, hJΦ⟩ :=
    hφ.exists_partialDiffeomorph_isPseudoholomorphicAt hJ (inter_mem hU hf)
  refine ⟨Φ, fun y hy ↦ (hΦU hy).1, hφΦ,
    (trans Φ (hφΦ hx ▸ h) hx hJΦ).congr fun y hy ↦ ?_⟩
  exact ((hΦU hy.1).2.trans (congrArg π (hφΦ hy.1))).symm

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
  · exact (SmoothTwoForm.nondegenerate_restrict_ker_mfderiv_mpullback_comp_iff φ.contMDiff
      (by simp) (φ.isLocalDiffeomorph x) σ π).2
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

section Pencil

variable [T1Space X] [T1Space Y]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- **Pencil charts along a partial diffeomorphism.** Let `Φ : X → Y` be a partial diffeomorphism
that is defined at `b` and pseudoholomorphic from `J₀` to `J` at each point of its source. Let
`f` be a map on the complement of the finite set `B'` such that `Φ` sends each point of its source
off `B'` to a point off `B`, where `f` agrees with `π ∘ Φ`. If `ψ` is a pencil chart of `π` at
`Φ b` for `J`, then `Φ` followed by `ψ` is a pencil chart of `f` at `b` for `J₀`. -/
theorem IsPencilChart.trans {B : Finset Y} {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)} {B' : Finset X}
    {f : B'.complOpens → ℙ ℂ (Fin 2 → ℂ)} {b : X} {J₀ : SmoothAlmostComplexStructure I X}
    {ψ : PartialDiffeomorph I' 𝓘(ℝ, Fin 2 → ℂ) Y (Fin 2 → ℂ) ∞}
    (Φ : PartialDiffeomorph I I' X Y ∞) (h : IsPencilChart J B π (Φ b) ψ) (hb : b ∈ Φ.source)
    (hJ : ∀ y ∈ Φ.source, IsPseudoholomorphicAt J₀ J Φ y)
    (hf : ∀ x : B'.complOpens, (x : X) ∈ Φ.source →
      ∃ hx : Φ x ∈ B.complOpens, f x = π ⟨Φ x, hx⟩) :
    IsPencilChart J₀ B' f b (Φ.trans ψ) where
  mem_source := ⟨hb, h.mem_source⟩
  apply_eq_zero := h.apply_eq_zero
  isPseudoholomorphicAt y hy := (h.isPseudoholomorphicAt _ hy.2).comp (hJ y hy.1)
  apply_eq_mk x hx hx0 := by
    obtain ⟨hΦx, hfx⟩ := hf x hx.1
    exact hfx.trans (h.apply_eq_mk ⟨Φ x, hΦx⟩ hx.2 hx0)

end Pencil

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
    obtain ⟨ψ, hψ⟩ := h.exists_chart (φ b) hφb
    refine ⟨φ.toPartialDiffeomorph.trans ψ, .trans φ.toPartialDiffeomorph (by simpa using hψ)
      (by simp) (fun y _ ↦ ?_) (fun x _ ↦ ⟨by simpa using (hB x).1 x.property, ?_⟩)⟩
    · simpa using isPseudoholomorphic_iff.1
        (SmoothAlmostComplexStructure.isPseudoholomorphic_pullback φ J) y
    · exact congrArg π (Subtype.ext (by simp [φ.subtype_apply_coe hB]))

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

section Empty

variable [T1Space X] {σ : SmoothTwoForm I X} {J : SmoothAlmostComplexStructure I X}
  {π : (∅ : Finset X).complOpens → ℙ ℂ (Fin 2 → ℂ)}

/-- A Lefschetz pencil with empty base locus is a Lefschetz fibration on the whole manifold. -/
theorem IsLefschetzPencil.isLefschetzFibration_of_empty (h : IsLefschetzPencil σ J ∅ π) :
    IsLefschetzFibration σ J
      (fun x ↦ π ⟨x, Finset.mem_complOpens.2 (Finset.notMem_empty x)⟩) := by
  have hU : (∅ : Finset X).complOpens = ⊤ := by ext; simp
  set φ : (∅ : Finset X).complOpens ≃ₘ⟮I, I⟯ X := Diffeomorph.ofTop _ hU
  have hφ : ⇑φ = Subtype.val := Diffeomorph.coe_ofTop
  refine (isLefschetzFibration_pullback_iff φ).1 ?_
  have hσ : SmoothForm.mpullback φ φ.contMDiff σ =
      SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ := by
    simp only [hφ]
  have hp : IsPseudoholomorphic (J.restrictOpen _) J φ := by
    rw [hφ]
    exact SmoothAlmostComplexStructure.isPseudoholomorphic_subtype_val J _
  have hJ : J.pullback φ = J.restrictOpen _ :=
    ((SmoothAlmostComplexStructure.eq_pullback_iff φ J).2 fun x v ↦
      (isPseudoholomorphic_iff.1 hp x).mfderiv_apply_commute v).symm
  have hπ : (fun x ↦ π ⟨x, Finset.mem_complOpens.2 (Finset.notMem_empty x)⟩) ∘ φ = π := by
    rw [hφ]
    -- the two sides differ by the eta rule for the subtype
    rfl
  rw [hσ, hJ, hπ]
  exact h.isLefschetzFibration

end Empty

end SymplecticGeometry

end
