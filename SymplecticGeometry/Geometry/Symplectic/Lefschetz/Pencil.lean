/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Pencil.BlowupStep
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Pullback
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet

/-!
# The Lefschetz fibration on the blowup of a pencil at all its base points

Let `M` be a compact connected Hausdorff four-manifold, modelled on `Fin 2 → ℂ`, with a symplectic
form `σ`, a Lefschetz pencil `π` for `(σ, J)` with base locus `B`, and normalized base data for
`(σ, J, B, π)`. Blowing up the base points one after another, by
`SymplecticGeometry.IsNormalizedBaseData.exists_blowup`, removes them all: the result is a
manifold `X` of the same kind with a symplectic form `σ'` compatible with an almost complex
structure `J'`, a Lefschetz fibration `π̃ : X → ℂℙ¹` for `(σ', J')`, and a blowdown map
`β : X → M` that is a diffeomorphism off a closed set `E`, the union of the exceptional divisors,
which it maps onto `B`. Off `E`, `π̃ = π ∘ β`; `β` maps the critical points of `π̃` bijectively
onto those of `π`, and each fibre of `π̃` homeomorphically onto the fibre closure of `π` over the
same point. With the volume orientations of `σ` and `σ'`, `X` is the oriented connected sum of
`M` with `B.card` copies of the reversed projective plane, in the sense of
`SymplecticGeometry.IsReversedProjectiveSum`.

## Main results

* `SymplecticGeometry.IsLefschetzPencil.isLefschetzFibration_of_eq_empty`: a Lefschetz pencil
  with empty base locus is a Lefschetz fibration on the whole manifold.
* `SymplecticGeometry.IsNormalizedBaseData.exists_blowup_isLefschetzFibration`: the blowup of a
  Lefschetz pencil with normalized base data at all of its base points, with its blowdown.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  the sketch of proof after Theorem 7.4.12.
* R. E. Gompf, A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, AMS (1999), §8.2.
-/

public section

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace SymplecticGeometry

open TauCeti

section Empty

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [T1Space X] {σ : SmoothTwoForm I X} {J : SmoothAlmostComplexStructure I X}
  {π : (∅ : Finset X).complOpens → ℙ ℂ (Fin 2 → ℂ)}

/-- A Lefschetz pencil with empty base locus is a Lefschetz fibration on the whole manifold. -/
theorem IsLefschetzPencil.isLefschetzFibration_of_eq_empty (h : IsLefschetzPencil σ J ∅ π) :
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
    rfl
  rw [hσ, hJ, hπ]
  exact h.isLefschetzFibration

end Empty

section Iterate

/-- The induction behind `IsNormalizedBaseData.exists_blowup_isLefschetzFibration`: blowing up
all `n` base points one after another gives a pencil with empty base locus. -/
private theorem exists_blowup_all (n : ℕ) :
    ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (Fin 2 → ℂ) M]
      [IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [DecidableEq M] {σ : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) M}
      {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) M} {B : Finset M}
      {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)} {δ : ℝ} {ψ : M → StdSpace (Fin 2) → M}
      {g : M → GL (Fin 2) ℂ} (hσ : σ.IsSymplectic), IsLefschetzPencil σ J B π →
      IsNormalizedBaseData σ J B π δ ψ g → B.card = n →
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (Fin 2 → ℂ) X)
      (_ : IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : ConnectedSpace X) (σ' : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) X)
      (J' : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) X)
      (π' : (∅ : Finset X).complOpens → ℙ ℂ (Fin 2 → ℂ)) (β : X → M) (hσ' : σ'.IsSymplectic),
      σ'.Compatible J' ∧ IsLefschetzPencil σ' J' ∅ π' ∧
      ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞ β ∧ IsPseudoholomorphic J' J β ∧
      (∃ E : Set X, IsClosed E ∧ β '' E = B ∧
        (∃ (U : Opens X) (V : Opens M), (U : Set X) = Eᶜ ∧ (V : Set M) = (B : Set M)ᶜ ∧
          ∃ e : U ≃ₘ^∞⟮𝓘(ℝ, Fin 2 → ℂ), 𝓘(ℝ, Fin 2 → ℂ)⟯ V, ∀ x, (e x : M) = β x) ∧
        ∀ x : (∅ : Finset X).complOpens, (x : X) ∉ E →
          ∃ y : B.complOpens, (y : M) = β x ∧ π' x = π y) ∧
      BijOn β (Subtype.val '' criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π')
        (Subtype.val '' criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π) ∧
      (∀ t, ∃ e : fiberClosure ∅ π' t ≃ₜ fiberClosure B π t, ∀ x, (e x : M) = β x) ∧
      ∀ {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
        {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} {M₀ : Type}
        [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
        {oM₀ : Manifold.Orientation I₀ M₀ (Fin 4)} {N : ℕ},
        IsReversedProjectiveSum oM₀ (euclideanVolumeOrientation hσ.isNondegenerate) N →
          IsReversedProjectiveSum oM₀ (euclideanVolumeOrientation hσ'.isNondegenerate)
            (N + n) := by
  induction n with
  | zero =>
    intro M _ _ _ _ _ _ _ σ J B π δ ψ g hσ hP hD hB
    obtain rfl := Finset.card_eq_zero.1 hB
    refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, σ, J, π, id, hσ, hD.compatible, hP, contMDiff_id, isPseudoholomorphic_id J,
      ⟨∅, isClosed_empty, by simp, ⟨(∅ : Finset M).complOpens, (∅ : Finset M).complOpens,
        by simp, by simp, Diffeomorph.refl _ _ _, fun _ ↦ rfl⟩,
        fun x _ ↦ ⟨x, rfl, rfl⟩⟩, bijOn_id _, fun t ↦ ⟨Homeomorph.refl _, fun _ ↦ rfl⟩,
      fun h ↦ h⟩
  | succ n ih =>
    intro M _ _ _ _ _ _ _ σ J B π δ ψ g hσ hP hD hB
    obtain ⟨b₀, hb₀⟩ : B.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨X₁, _, _, _, _, _, _, σ₁, J₁, B₁, π₁, β₁, hσ₁, -, hP₁, hcard₁, ⟨δ₁, ψ₁, g₁, hD₁⟩,
      hβ₁s, hβ₁J, ⟨E₁, hE₁c, hE₁, ⟨U₁, V₁, hU₁, hV₁, e₁, he₁⟩, hπ₁⟩, hB₁, hcrit₁, hfib₁,
      hor₁⟩ := hD.exists_blowup hσ hP hb₀
    classical
    obtain ⟨X, _, _, _, _, _, _, σ', J', π', β₂, hσ', hJ', hP', hβ₂s, hβ₂J,
      ⟨E₂, hE₂c, hE₂, ⟨U₂, V₂, hU₂, hV₂, e₂, he₂⟩, hπ₂⟩, hcrit₂, hfib₂, hor₂⟩ :=
      ih hσ₁ hP₁ hD₁ (by omega)
    have memU₁ : ∀ y, y ∈ U₁ ↔ y ∉ E₁ := fun y ↦ by rw [← SetLike.mem_coe, hU₁]; rfl
    have memU₂ : ∀ x, x ∈ U₂ ↔ x ∉ E₂ := fun x ↦ by rw [← SetLike.mem_coe, hU₂]; rfl
    -- `β₁` is injective off `E₁`, and `β₂` is onto.
    have hinj₁ : InjOn β₁ E₁ᶜ := fun y hy z hz hyz ↦ by
      have h : (e₁ ⟨y, (memU₁ y).2 hy⟩ : M) = e₁ ⟨z, (memU₁ z).2 hz⟩ := by
        rw [he₁, he₁]
        exact hyz
      exact congrArg Subtype.val (e₁.injective (Subtype.ext h))
    have hsurj₂ : Surjective β₂ := fun y ↦ by
      by_cases hy : y ∈ B₁
      · obtain ⟨x, -, hx⟩ := (hE₂.symm ▸ hy : y ∈ β₂ '' E₂)
        exact ⟨x, hx⟩
      · have hyV : y ∈ V₂ := by rw [← SetLike.mem_coe, hV₂]; exact hy
        exact ⟨e₂.symm ⟨y, hyV⟩, by rw [← he₂, Diffeomorph.apply_symm_apply]⟩
    have hb₀E : ∀ y ∈ E₁, β₁ y = b₀ := fun y hy ↦ by
      simpa using (hE₁ ▸ mem_image_of_mem β₁ hy : β₁ y ∈ ({b₀} : Set M))
    have hB₁E : ∀ y ∈ B₁, y ∉ E₁ := fun y hy hyE ↦ by
      have := hB₁.mapsTo (Finset.mem_coe.2 hy)
      simp [hb₀E y hyE] at this
    -- The composite blowdown and its exceptional set.
    set E : Set X := E₂ ∪ β₂ ⁻¹' E₁
    have hEc : IsClosed E := hE₂c.union (hE₁c.preimage hβ₂s.continuous)
    have hmemB : ∀ y, y ∉ E₁ → (y ∈ B₁ ↔ β₁ y ∈ B) := fun y hy ↦ by
      refine ⟨fun h ↦ Finset.mem_of_mem_erase (hB₁.mapsTo (Finset.mem_coe.2 h)), fun h ↦ ?_⟩
      have hne : β₁ y ≠ b₀ := by
        have hyU : y ∈ U₁ := by rw [← SetLike.mem_coe, hU₁]; exact hy
        have := (e₁ ⟨y, hyU⟩).property
        rw [← SetLike.mem_coe, hV₁, he₁] at this
        exact this
      obtain ⟨z, hz, hzy⟩ := hB₁.surjOn (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, h⟩))
      rw [← hinj₁ (hB₁E z hz) hy hzy]
      exact hz
    let W : Opens X₁ := ⟨(B₁ : Set X₁)ᶜ ∩ E₁ᶜ,
      (Finset.finite_toSet B₁).isClosed.isOpen_compl.inter hE₁c.isOpen_compl⟩
    let U : Opens X := ⟨Eᶜ, hEc.isOpen_compl⟩
    have hUU₂ : U ≤ U₂ := fun x hx ↦ by
      rw [← SetLike.mem_coe, hU₂]; exact fun h ↦ hx (Or.inl h)
    have hWV₂ : W ≤ V₂ := fun y hy ↦ by
      rw [← SetLike.mem_coe, hV₂]; exact hy.1
    have hWU₁ : W ≤ U₁ := fun y hy ↦ by
      rw [← SetLike.mem_coe, hU₁]; exact hy.2
    have hBV₁ : B.complOpens ≤ V₁ := fun y hy ↦ by
      rw [← SetLike.mem_coe, hV₁]
      exact fun h ↦ (Finset.mem_complOpens.1 hy) (h ▸ hb₀)
    let e₂' := e₂.restrOpens hUU₂ hWV₂ fun x ↦ by
      have hx : (x : X) ∉ E₂ := (memU₂ x).1 x.property
      have hxB : β₂ x ∉ B₁ := by
        have := (e₂ x).property
        rw [← SetLike.mem_coe, hV₂, he₂] at this
        exact this
      change (x : X) ∉ E ↔ (e₂ x : X₁) ∉ B₁ ∧ (e₂ x : X₁) ∉ E₁
      simp only [E, he₂, mem_union, mem_preimage, not_or]
      tauto
    let e₁' := e₁.restrOpens hWU₁ hBV₁ fun y ↦ by
      have hy : (y : X₁) ∉ E₁ := (memU₁ y).1 y.property
      change (y : X₁) ∉ B₁ ∧ (y : X₁) ∉ E₁ ↔ (e₁ y : M) ∈ B.complOpens
      rw [Finset.mem_complOpens, he₁, ← hmemB _ hy]
      tauto
    refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, σ', J', π', β₁ ∘ β₂, hσ', hJ', hP', hβ₁s.comp hβ₂s, hβ₁J.comp hβ₂J,
      ⟨E, hEc, ?_, ⟨U, B.complOpens, rfl, Finset.coe_complOpens B, e₂'.trans e₁', fun x ↦ ?_⟩,
        fun x hx ↦ ?_⟩, hcrit₁.comp hcrit₂, fun t ↦ ?_, fun h ↦ ?_⟩
    · rw [image_comp, image_union, hE₂, image_preimage_eq _ hsurj₂, image_union, hE₁,
        hB₁.image_eq]
      ext y
      simp only [Finset.coe_erase, mem_union, mem_sdiff, Finset.mem_coe, mem_singleton_iff]
      constructor
      · rintro (⟨h, -⟩ | rfl) <;> assumption
      · intro h
        by_cases hy : y = b₀
        · exact Or.inr hy
        · exact Or.inl ⟨h, hy⟩
    · simp [e₁', e₂', Diffeomorph.coe_restrOpens_apply, he₁, he₂]
    · have hx₂ : (x : X) ∉ E₂ := fun h ↦ hx (Or.inl h)
      obtain ⟨y₁, hy₁, hπy₁⟩ := hπ₂ x hx₂
      have hy₁E : (y₁ : X₁) ∉ E₁ := by rw [hy₁]; exact fun h ↦ hx (Or.inr h)
      obtain ⟨y, hy, hπy⟩ := hπ₁ y₁ hy₁E
      exact ⟨y, by rw [hy, hy₁]; rfl, hπy₁.trans hπy⟩
    · obtain ⟨f₂, hf₂⟩ := hfib₂ t
      obtain ⟨f₁, hf₁⟩ := hfib₁ t
      exact ⟨f₂.trans f₁, fun x ↦ by simp [hf₁, hf₂]⟩
    · have := hor₂ (hor₁ h)
      rwa [Nat.add_right_comm] at this

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Fin 2 → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [DecidableEq M]
  {σ : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) M} {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) M}
  {B : Finset M} {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)} {δ : ℝ} {ψ : M → StdSpace (Fin 2) → M}
  {g : M → GL (Fin 2) ℂ}

/-- **The Lefschetz fibration on the blowup at all base points.** Let `M` be compact, connected
and Hausdorff, `σ` symplectic, and `π` a Lefschetz pencil for `(σ, J)` with base locus `B` and
normalized base data. Then there are a compact connected Hausdorff manifold `X` modelled on
`Fin 2 → ℂ`, a symplectic form `σ'` on it, compatible with an almost complex structure `J'`, a
Lefschetz fibration `π̃ : X → ℂℙ¹` for `(σ', J')`, and a map `β : X → M` such that:
* `β` is smooth and pseudoholomorphic from `J'` to `J`;
* there is a closed set `E ⊆ X` with `β '' E = B`, such that `β` restricts to a diffeomorphism
  from `Eᶜ` onto the complement of `B`, and `π̃ x = π (β x)` at every `x ∉ E`;
* `β` maps the critical points of `π̃` bijectively onto those of `π`;
* for each `t`, `β` restricts to a homeomorphism from the fibre of `π̃` over `t` onto the fibre
  closure of `π` over `t`;
* `X`, re-modelled on `EuclideanSpace ℂ (Fin 2)` with the volume orientation of `σ'`, is the
  sum of `M`, re-modelled in the same way with the volume orientation of `σ`, with `B.card`
  copies of the reversed projective plane. -/
theorem IsNormalizedBaseData.exists_blowup_isLefschetzFibration (hσ : σ.IsSymplectic)
    (hP : IsLefschetzPencil σ J B π) (hD : IsNormalizedBaseData σ J B π δ ψ g) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (Fin 2 → ℂ) X)
      (_ : IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : ConnectedSpace X) (σ' : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) X)
      (J' : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) X) (π' : X → ℙ ℂ (Fin 2 → ℂ))
      (β : X → M) (hσ' : σ'.IsSymplectic),
      σ'.Compatible J' ∧ IsLefschetzFibration σ' J' π' ∧
      ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞ β ∧ IsPseudoholomorphic J' J β ∧
      (∃ E : Set X, IsClosed E ∧ β '' E = B ∧
        (∃ (U : Opens X) (V : Opens M), (U : Set X) = Eᶜ ∧ (V : Set M) = (B : Set M)ᶜ ∧
          ∃ e : U ≃ₘ^∞⟮𝓘(ℝ, Fin 2 → ℂ), 𝓘(ℝ, Fin 2 → ℂ)⟯ V, ∀ x, (e x : M) = β x) ∧
        ∀ x ∉ E, ∃ y : B.complOpens, (y : M) = β x ∧ π' x = π y) ∧
      BijOn β (criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π')
        (Subtype.val '' criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π) ∧
      (∀ t, ∃ e : π' ⁻¹' {t} ≃ₜ fiberClosure B π t, ∀ x, (e x : M) = β x) ∧
      IsReversedProjectiveSum (euclideanVolumeOrientation hσ.isNondegenerate)
        (euclideanVolumeOrientation hσ'.isNondegenerate) B.card := by
  obtain ⟨X, _, _, _, _, _, _, σ', J', π', β, hσ', hJ', hP', hβs, hβJ,
    ⟨E, hEc, hE, hdiff, hπ⟩, hcrit, hfib, hor⟩ := exists_blowup_all B.card hσ hP hD rfl
  set f : X → ℙ ℂ (Fin 2 → ℂ) := fun x ↦ π' ⟨x, Finset.mem_complOpens.2 (Finset.notMem_empty x)⟩
  have hfπ : (fun x : (∅ : Finset X).complOpens ↦ f x) = π' := rfl
  have hcritf : Subtype.val '' criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π' =
      criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) f := by
    rw [← hfπ, image_val_criticalSet_comp_val]
    simp
  have hfib' : ∀ t, fiberClosure ∅ π' t = f ⁻¹' {t} := fun t ↦ by
    ext x
    simp [mem_fiberClosure_iff, f]
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, σ', J', f, β, hσ', hJ', hP'.isLefschetzFibration_of_eq_empty, hβs, hβJ,
    ⟨E, hEc, hE, hdiff, fun x hx ↦ hπ ⟨x, _⟩ hx⟩, hcritf ▸ hcrit, fun t ↦ ?_, ?_⟩
  · obtain ⟨e, he⟩ := hfib t
    exact ⟨(Homeomorph.setCongr (hfib' t)).symm.trans e, fun x ↦ he _⟩
  · simpa using hor isReversedProjectiveSum_refl

end Iterate

end SymplecticGeometry

end
