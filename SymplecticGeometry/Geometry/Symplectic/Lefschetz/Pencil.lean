/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Pencil.BlowupStep
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Pullback
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.FiberClosure
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.EulerCharacteristic
public import SymplecticGeometry.Geometry.Manifold.ConnectedSum.Iterate
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.Geometry.Manifold.Morse.CWModel
import SymplecticGeometry.AlgebraicTopology.Singular.SurfaceGenus
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.NormalizedBaseData
import SymplecticGeometry.Geometry.Symplectic.Manifold.Volume
import TauCeti.Geometry.Manifold.ModelTransport.Boundaryless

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
same point. Re-modelled on `EuclideanSpace ℂ (Fin 2)`, with the volume orientations of `σ` and
`σ'`, `X` is the oriented connected sum of `M` with `B.card` copies of the reversed projective
plane, in the sense of `SymplecticGeometry.IsReversedProjectiveSum`. The blowups end with a
pencil of empty base locus, which is a Lefschetz fibration on all of `X`
(`SymplecticGeometry.IsLefschetzPencil.isLefschetzFibration_of_empty`).

The same holds when `M` is modelled on any four-dimensional real space `E`, with a boundaryless
model `I`: following the charts of `M` by `I` (`TauCeti.BoundarylessModel`) and by a real linear
isomorphism `E ≃ (Fin 2 → ℂ)` (`SymplecticGeometry.Remodel`) gives a diffeomorphism onto `M` from
a manifold modelled on `Fin 2 → ℂ`. Along it the form, the pencil and its normalized base data
pull back (`SymplecticGeometry.IsLefschetzPencil.pullback`,
`SymplecticGeometry.IsNormalizedBaseData.pullback`), and the conclusion comes back to `M`: the
blowdown composed with the diffeomorphism is still one (`Diffeomorph.isBlowdown`,
`SymplecticGeometry.IsBlowdown.comp`), and the diffeomorphism preserves the symplectic
orientations (`TauCeti.SmoothTwoForm.IsNondegenerate.isOrientationPreservingAt_volumeOrientation`),
so that the sum starts from `M` with the volume orientation of `σ`
(`SymplecticGeometry.IsReversedProjectiveSum.of_diffeomorph`).

## Main results

* `SymplecticGeometry.IsNormalizedBaseData.exists_blowup_isLefschetzFibration`: the blowup of a
  Lefschetz pencil with normalized base data at all of its base points, with its blowdown.
* `SymplecticGeometry.IsNormalizedBaseData.exists_blowup_isLefschetzFibration_of_finrank_eq_four`:
  the same for `M` modelled on any four-dimensional real space, with the conclusion read on `M`.
* `SymplecticGeometry.card_criticalPoints`: the number of critical points of that fibration,
  `3 k² m - 2 k ⟨K ⌣ a, [M]⟩ + χ(M)` when the fibre closures represent `(-k a) ⌢ [M]` and
  `B` has `k² m` points, `m = ⟨a ⌣ a, [M]⟩`. It compares the Euler characteristic of the blowup
  computed from the fibration (`SymplecticGeometry.IsLefschetzFibration.eulerChar_eq`) with the
  one computed from the connected sum (`SymplecticGeometry.IsReversedProjectiveSum.eulerChar_eq`),
  and uses the genus of the fibre closures (`SymplecticGeometry.two_mul_genus_sub_two`).
* `SymplecticGeometry.IsNormalizedBaseData.isConnected_fiberClosure_of_isConnected`: if one
  fibre closure of the pencil over a regular value is connected, all of them are, since they are
  homeomorphic to regular fibres of the fibration on the blowup, which are homeomorphic to one
  another (`SymplecticGeometry.IsLefschetzFibration.nonempty_homeomorph_fiber`).
* `SymplecticGeometry.exists_isLefschetzPencil`: Donaldson's theorem in dimension four. For an
  integral lift `a` of `[σ]` on a closed connected symplectic four-manifold and all large `k`,
  the pencils of `SymplecticGeometry.eventually_exists_isLefschetzPencil_of_integral` have
  connected fibre closures whose genus is given by `SymplecticGeometry.two_mul_genus_sub_two`,
  and their blowups at all base points carry Lefschetz fibrations with the number of critical
  points that `SymplecticGeometry.card_criticalPoints` gives.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  the sketch of proof after Theorem 7.4.12.
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* R. E. Gompf, A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, AMS (1999), §8.2.
-/

public section

noncomputable section

open Set Function
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace SymplecticGeometry

open TauCeti

section Iterate

/-- The induction behind `IsNormalizedBaseData.exists_blowup_isLefschetzFibration`: blowing up
all `n` base points one after another gives a pencil with empty base locus. -/
private theorem exists_blowup_all (n : ℕ) :
    ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (Fin 2 → ℂ) M]
      [IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      {σ : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) M}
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
      IsPseudoholomorphic J' J β ∧
      (∃ E : Set X, IsBlowdown 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞ β E B ∧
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
    intro M _ _ _ _ _ _ σ J B π δ ψ g hσ hP hD hB
    obtain rfl := Finset.card_eq_zero.1 hB
    refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, σ, J, π, id, hσ, hD.compatible, hP, isPseudoholomorphic_id J,
      ⟨∅, by simpa using IsBlowdown.id 𝓘(ℝ, Fin 2 → ℂ) ∞, fun x _ ↦ ⟨x, rfl, rfl⟩⟩, bijOn_id _,
      fun t ↦ ⟨Homeomorph.refl _, fun _ ↦ rfl⟩, fun h ↦ h⟩
  | succ n ih =>
    intro M _ _ _ _ _ _ σ J B π δ ψ g hσ hP hD hB
    classical
    obtain ⟨b₀, hb₀⟩ : B.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨X₁, _, _, _, _, _, _, σ₁, J₁, B₁, π₁, β₁, hσ₁, -, hP₁, hcard₁, ⟨δ₁, ψ₁, g₁, hD₁⟩,
      hβ₁J, ⟨E₁, hβ₁, hπ₁⟩, hB₁, hcrit₁, hfib₁, hor₁⟩ := hD.exists_blowup hσ hP hb₀
    obtain ⟨X, _, _, _, _, _, _, σ', J', π', β₂, hσ', hJ', hP', hβ₂J, ⟨E₂, hβ₂, hπ₂⟩, hcrit₂,
      hfib₂, hor₂⟩ := ih hσ₁ hP₁ hD₁ (by omega)
    have hB : (B.erase b₀ : Set M) ∪ {b₀} = B := by
      rw [Finset.coe_erase, sdiff_union_self, union_eq_left.2 (singleton_subset_iff.2 hb₀)]
    have hβ := hβ₁.comp hβ₂ hB₁.image_eq (by rw [Finset.coe_erase]; exact disjoint_sdiff_left)
    rw [hB] at hβ
    refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, σ', J', π', β₁ ∘ β₂, hσ', hJ', hP', hβ₁J.comp hβ₂J, ⟨_, hβ, fun x hx ↦ ?_⟩,
      hcrit₁.comp hcrit₂, fun t ↦ ?_, fun h ↦ ?_⟩
    · have hx₂ : (x : X) ∉ E₂ := fun h ↦ hx (Or.inl h)
      obtain ⟨y₁, hy₁, hπy₁⟩ := hπ₂ x hx₂
      have hy₁E : (y₁ : X₁) ∉ E₁ := by rw [hy₁]; exact fun h ↦ hx (Or.inr h)
      obtain ⟨y, hy, hπy⟩ := hπ₁ y₁ hy₁E
      exact ⟨y, by rw [hy, hy₁, comp_apply], hπy₁.trans hπy⟩
    · obtain ⟨f₂, hf₂⟩ := hfib₂ t
      obtain ⟨f₁, hf₁⟩ := hfib₁ t
      exact ⟨f₂.trans f₁, fun x ↦ by simp [hf₁, hf₂]⟩
    · have := hor₂ (hor₁ h)
      rwa [Nat.add_right_comm] at this

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Fin 2 → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) M} {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) M}
  {B : Finset M} {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)} {δ : ℝ} {ψ : M → StdSpace (Fin 2) → M}
  {g : M → GL (Fin 2) ℂ}

/-- **The Lefschetz fibration on the blowup at all base points.** Let `M` be compact, connected
and Hausdorff, `σ` symplectic, and `π` a Lefschetz pencil for `(σ, J)` with base locus `B` and
normalized base data. Then there are a compact connected Hausdorff manifold `X` modelled on
`Fin 2 → ℂ`, a symplectic form `σ'` on it, compatible with an almost complex structure `J'`, a
Lefschetz fibration `π̃ : X → ℂℙ¹` for `(σ', J')`, and a map `β : X → M` such that:
* `β` is pseudoholomorphic from `J'` to `J`;
* `β` is a smooth blowdown (`SymplecticGeometry.IsBlowdown`) with an exceptional set `E` over
  `B`: `E` is closed, `β '' E = B`, and `β` restricts to a diffeomorphism from `Eᶜ` onto the
  complement of `B`; and `π̃ x = π (β x)` at every `x ∉ E`;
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
      IsPseudoholomorphic J' J β ∧
      (∃ E : Set X, IsBlowdown 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞ β E B ∧
        ∀ x ∉ E, ∃ y : B.complOpens, (y : M) = β x ∧ π' x = π y) ∧
      BijOn β (criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π')
        (Subtype.val '' criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π) ∧
      (∀ t, ∃ e : π' ⁻¹' {t} ≃ₜ fiberClosure B π t, ∀ x, (e x : M) = β x) ∧
      IsReversedProjectiveSum (euclideanVolumeOrientation hσ.isNondegenerate)
        (euclideanVolumeOrientation hσ'.isNondegenerate) B.card := by
  obtain ⟨X, _, _, _, _, _, _, σ', J', π', β, hσ', hJ', hP', hβJ, ⟨E, hβ, hπ⟩, hcrit, hfib,
    hor⟩ := exists_blowup_all B.card hσ hP hD rfl
  set f : X → ℙ ℂ (Fin 2 → ℂ) := fun x ↦ π' ⟨x, Finset.mem_complOpens.2 (Finset.notMem_empty x)⟩
  have hfπ : (fun x : (∅ : Finset X).complOpens ↦ f x) = π' :=
    -- the two sides differ by the eta rule for the subtype
    rfl
  have hcritf : Subtype.val '' criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π' =
      criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) f := by
    rw [← hfπ, image_val_criticalSet_comp_val]
    simp
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, σ', J', f, β, hσ', hJ', hP'.isLefschetzFibration_of_empty, hβJ,
    ⟨E, hβ, fun x hx ↦ hπ ⟨x, _⟩ hx⟩, hcritf ▸ hcrit, fun t ↦ ?_, ?_⟩
  · obtain ⟨e, he⟩ := hfib t
    exact ⟨(Homeomorph.setCongr (fiberClosure_empty π' t)).symm.trans e, fun x ↦ he _⟩
  · simpa using hor isReversedProjectiveSum_refl

end Iterate

section Model

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I ∞ M] [T2Space M] {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {B : Finset M} {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)} {δ : ℝ} {ψ : M → StdSpace (Fin 2) → M}
  {g : M → GL (Fin 2) ℂ}

/-- The step behind `IsNormalizedBaseData.exists_blowup_isLefschetzFibration_of_finrank_eq_four`:
the blowup of `M` at all base points, read through a diffeomorphism `φ` onto `M` from a manifold
`M₀` modelled on `Fin 2 → ℂ`, where the pencil, its normalized base data and the form are pulled
back and `IsNormalizedBaseData.exists_blowup_isLefschetzFibration` applies. -/
private theorem exists_blowup_isLefschetzFibration_of_diffeomorph {M₀ : Type}
    [TopologicalSpace M₀] [ChartedSpace (Fin 2 → ℂ) M₀] [IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ M₀]
    [T2Space M₀] [CompactSpace M₀] [ConnectedSpace M₀] (φ : M₀ ≃ₘ⟮𝓘(ℝ, Fin 2 → ℂ), I⟯ M)
    (hE : finrank ℝ E = 4) (hσ : σ.IsSymplectic) (hP : IsLefschetzPencil σ J B π)
    (hD : IsNormalizedBaseData σ J B π δ ψ g) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (Fin 2 → ℂ) X)
      (_ : IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : ConnectedSpace X) (σ' : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) X)
      (J' : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) X) (π' : X → ℙ ℂ (Fin 2 → ℂ))
      (β : X → M) (hσ' : σ'.IsSymplectic),
      σ'.Compatible J' ∧ IsLefschetzFibration σ' J' π' ∧
      IsPseudoholomorphic J' J β ∧
      (∃ S : Set X, IsBlowdown 𝓘(ℝ, Fin 2 → ℂ) I ∞ β S B ∧
        ∀ x ∉ S, ∃ y : B.complOpens, (y : M) = β x ∧ π' x = π y) ∧
      BijOn β (criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π')
        (Subtype.val '' criticalSet I 𝓘(ℝ, Fin 1 → ℂ) π) ∧
      (∀ t, ∃ e : π' ⁻¹' {t} ≃ₜ fiberClosure B π t, ∀ x, (e x : M) = β x) ∧
      IsReversedProjectiveSum (hσ.isNondegenerate.volumeOrientation (n := 2) hE)
        (euclideanVolumeOrientation hσ'.isNondegenerate) B.card := by
  -- Pull the pencil, its base data and the form back to `M₀`, with base locus `φ⁻¹ '' B`.
  set B₀ : Finset M₀ := B.map φ.symm.toEquiv.toEmbedding
  have hB : ∀ x, x ∈ B₀.complOpens ↔ φ x ∈ B.complOpens := fun x ↦ by
    simp [B₀, Finset.mem_complOpens]
  have hσ₀ : SmoothTwoForm.IsSymplectic (SmoothForm.mpullback φ φ.contMDiff σ) :=
    (φ.isLocalDiffeomorph.isSymplectic_mpullback_iff φ.surjective).2 hσ
  obtain ⟨X, _, _, _, _, _, _, σ', J', π', β₀, hσ', hJ', hπ', hβJ, ⟨S, hβ, hπ⟩, hcrit, hfib,
    hor⟩ := (hD.pullback φ hB).exists_blowup_isLefschetzFibration hσ₀ (hP.pullback φ hB)
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, σ', J', π', φ ∘ β₀, hσ', hJ', hπ',
    (SmoothAlmostComplexStructure.isPseudoholomorphic_pullback φ J).comp hβJ,
    ⟨S, ?_, fun x hx ↦ ?_⟩, ?_, fun t ↦ ?_, ?_⟩
  · have hB₀ : φ '' (B₀ : Set M₀) = B := by simp [B₀]
    simpa using φ.isBlowdown.comp hβ hB₀ (disjoint_empty _)
  · obtain ⟨y, hy, hπy⟩ := hπ x hx
    exact ⟨φ.subtype hB y, by simp [hy], hπy⟩
  · -- `φ` maps the critical points of the pulled-back pencil onto those of `π`.
    rw [(φ.subtype hB).isLocalDiffeomorph.criticalSet_comp (by simp) π] at hcrit
    refine BijOn.comp ⟨?_, φ.injective.injOn, ?_⟩ hcrit
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨φ.subtype hB a, ha, φ.subtype_apply_coe hB a⟩
    · rintro _ ⟨c, hc, rfl⟩
      refine ⟨(φ.subtype hB).symm c, ⟨_, by rwa [mem_preimage, Diffeomorph.apply_symm_apply],
        rfl⟩, ?_⟩
      rw [← φ.subtype_apply_coe hB, Diffeomorph.apply_symm_apply]
  · obtain ⟨e, he⟩ := hfib t
    refine ⟨e.trans (φ.toHomeomorph.sets (fiberClosure_comp_subtype π φ hB t)), fun x ↦ ?_⟩
    simp [Homeomorph.sets, he]
  · -- `φ⁻¹`, followed by the re-modelling, carries the symplectic orientation of `σ` to the
    -- orientation of the re-modelled copy of `M₀` from which the sum starts.
    rw [Finset.card_map] at hor
    refine hor.of_diffeomorph (φ.symm.trans (remodelDiffeomorphRestrictScalars ℝ _ M₀))
      fun x ↦ ?_
    rw [Diffeomorph.coe_trans, coe_remodelDiffeomorphRestrictScalars]
    have h := (isOrientationPreservingAt_remodelHomeomorph_euclideanVolumeOrientation
      hσ₀.isNondegenerate (φ.symm x)).comp
      ((hσ.isNondegenerate.isOrientationPreservingAt_volumeOrientation hσ₀.isNondegenerate hE
        (by simp) φ.symm.contMDiff (SmoothForm.mpullback_symm_mpullback φ σ) x).reindex
        (finCongr (by ring)))
    rwa [finCongr_refl, Manifold.Orientation.reindex_refl] at h

/-- **The Lefschetz fibration on the blowup, for any model of `M`.** Let `M` be a compact,
connected, Hausdorff manifold modelled on a boundaryless model `I` of a four-dimensional real
space `E`, `σ` a symplectic form on `M`, and `π` a Lefschetz pencil for `(σ, J)` with base locus
`B` and normalized base data. Then there are a compact connected Hausdorff manifold `X` modelled
on `Fin 2 → ℂ`, a symplectic form `σ'` on it, compatible with an almost complex structure `J'`,
a Lefschetz fibration `π̃ : X → ℂℙ¹` for `(σ', J')`, and a map `β : X → M` such that:
* `β` is pseudoholomorphic from `J'` to `J`;
* `β` is a smooth blowdown (`SymplecticGeometry.IsBlowdown`) with an exceptional set `S` over
  `B`, and `π̃ x = π (β x)` at every `x ∉ S`;
* `β` maps the critical points of `π̃` bijectively onto those of `π`;
* for each `t`, `β` restricts to a homeomorphism from the fibre of `π̃` over `t` onto the fibre
  closure of `π` over `t`;
* `X`, re-modelled on `EuclideanSpace ℂ (Fin 2)` with the volume orientation of `σ'`, is the
  sum of `M`, with the volume orientation of `σ`, with `B.card` copies of the reversed projective
  plane.

This is `SymplecticGeometry.IsNormalizedBaseData.exists_blowup_isLefschetzFibration` read through
a diffeomorphism from a manifold modelled on `Fin 2 → ℂ` onto `M`. -/
theorem IsNormalizedBaseData.exists_blowup_isLefschetzFibration_of_finrank_eq_four
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M] (hE : finrank ℝ E = 4)
    (hσ : σ.IsSymplectic) (hP : IsLefschetzPencil σ J B π)
    (hD : IsNormalizedBaseData σ J B π δ ψ g) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (Fin 2 → ℂ) X)
      (_ : IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : ConnectedSpace X) (σ' : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) X)
      (J' : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) X) (π' : X → ℙ ℂ (Fin 2 → ℂ))
      (β : X → M) (hσ' : σ'.IsSymplectic),
      σ'.Compatible J' ∧ IsLefschetzFibration σ' J' π' ∧
      IsPseudoholomorphic J' J β ∧
      (∃ S : Set X, IsBlowdown 𝓘(ℝ, Fin 2 → ℂ) I ∞ β S B ∧
        ∀ x ∉ S, ∃ y : B.complOpens, (y : M) = β x ∧ π' x = π y) ∧
      BijOn β (criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π')
        (Subtype.val '' criticalSet I 𝓘(ℝ, Fin 1 → ℂ) π) ∧
      (∀ t, ∃ e : π' ⁻¹' {t} ≃ₜ fiberClosure B π t, ∀ x, (e x : M) = β x) ∧
      IsReversedProjectiveSum (hσ.isNondegenerate.volumeOrientation (n := 2) hE)
        (euclideanVolumeOrientation hσ'.isNondegenerate) B.card := by
  -- `M`, with charts followed by `I` and by a real linear isomorphism `E ≃ Fin 2 → ℂ`.
  let L : E ≃L[ℝ] (Fin 2 → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [hE, Complex.finrank_real_pi])
  exact exists_blowup_isLefschetzFibration_of_diffeomorph
    ((BoundarylessModel.diffeomorph I ∞).trans
      (remodelDiffeomorph L.toDiffeomorph (BoundarylessModel I M))).symm hE hσ hP hD

end Model

section CriticalPoints

open Module CategoryTheory MonoidalCategory

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {X : Type} [TopologicalSpace X] [ChartedSpace (Fin 2 → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ X] [T2Space X] [CompactSpace X]
  {σ' : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) X} {J' : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) X}
  {π' : X → ℙ ℂ (Fin 2 → ℂ)} {E : Set X}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type} [TopologicalSpace H]
  {M : Type} [TopologicalSpace M] [T2Space M] {B : Finset M}
  {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)} {β : X → M}

section Model

variable [ChartedSpace H M] {I : ModelWithCorners ℝ F H}

omit [IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ X] [T2Space X] [CompactSpace X] in
/-- Let `β : X → M` carry a set `E` onto `B`, with `π' = π ∘ β` off `E`, and map the critical
points of `π'` to critical points of `π`. Then every critical value of `π'` is a critical value
of `π`; so every regular value of `π` is one of `π'`. -/
theorem image_criticalSet_subset_of_mapsTo
    (hE : β '' E = B) (hπ : ∀ x ∉ E, ∃ y : B.complOpens, (y : M) = β x ∧ π' x = π y)
    (hcrit : MapsTo β (criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π')
      (Subtype.val '' criticalSet I 𝓘(ℝ, Fin 1 → ℂ) π)) :
    π' '' criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π' ⊆
      π '' criticalSet I 𝓘(ℝ, Fin 1 → ℂ) π := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hcrit hx
  have hxE : x ∉ E := fun h ↦
    Finset.mem_complOpens.1 y.property
      (by rw [← Finset.mem_coe, ← hE, hyx]; exact mem_image_of_mem β h)
  obtain ⟨y', hy', hπy'⟩ := hπ x hxE
  obtain rfl : y' = y := Subtype.ext (hy'.trans hyx.symm)
  exact ⟨y', hy, hπy'.symm⟩

/-- **Connectedness passes between regular fibre closures.** Let `π` be a map on the complement
of a finite set `B` of a Hausdorff manifold `M` with any model `I`, and `π' : X → ℂℙ¹` a
Lefschetz fibration of a compact Hausdorff four-manifold `X`, related by a map `β : X → M` as
`SymplecticGeometry.IsNormalizedBaseData.exists_blowup_isLefschetzFibration` relates them:
`π' = π ∘ β` off a set `E` with `β '' E = B`, `β` maps critical points of `π'` to critical points
of `π`, and the fibres of `π'` over `t₀` and `t` are homeomorphic to the fibre closures of `π`
over them. If the fibre closure of `π` over one regular value `t₀` of `π` is connected, then so is
the fibre closure over every regular value `t` of `π`. -/
theorem isConnected_fiberClosure_of_isConnected (hπ' : IsLefschetzFibration σ' J' π')
    (hE : β '' E = B) (hπ : ∀ x ∉ E, ∃ y : B.complOpens, (y : M) = β x ∧ π' x = π y)
    (hcrit : MapsTo β (criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π')
      (Subtype.val '' criticalSet I 𝓘(ℝ, Fin 1 → ℂ) π))
    {t₀ t : ℙ ℂ (Fin 2 → ℂ)} (hfib₀ : Nonempty (π' ⁻¹' {t₀} ≃ₜ fiberClosure B π t₀))
    (hfib : Nonempty (π' ⁻¹' {t} ≃ₜ fiberClosure B π t))
    (ht₀ : IsRegularValue I 𝓘(ℝ, Fin 1 → ℂ) π t₀)
    (ht : IsRegularValue I 𝓘(ℝ, Fin 1 → ℂ) π t)
    (hconn : IsConnected (fiberClosure B π t₀)) : IsConnected (fiberClosure B π t) := by
  have hsub := image_criticalSet_subset_of_mapsTo hE hπ hcrit
  have ht₀' := ht₀.of_image_criticalSet_subset hsub
  have ht' := ht.of_image_criticalSet_subset hsub
  obtain ⟨e₀⟩ := hfib₀
  obtain ⟨e⟩ := hfib
  -- The regular fibres of `π'` over `t` and `t₀` are homeomorphic.
  obtain ⟨e₁⟩ := hπ'.nonempty_homeomorph_fiber ht' ht₀'
  have f : fiberClosure B π t ≃ₜ fiberClosure B π t₀ := e.symm.trans (e₁.trans e₀)
  have : ConnectedSpace (fiberClosure B π t₀) := isConnected_iff_connectedSpace.1 hconn
  exact isConnected_iff_connectedSpace.2 (f.connectedSpace_iff.2 this)

end Model

variable [ChartedSpace F M] {I : ModelWithCorners ℝ F F} [IsManifold I ∞ M] [CompactSpace M]
  {σ : SmoothTwoForm I M}

/-- **The number of critical points of the fibration on the blowup.** Let `M` be a compact
Hausdorff manifold of finite CW type, modelled on a four-dimensional real vector space `F` by a
boundaryless model `I`, with a nondegenerate two-form `σ`, and let `π` be a map on the
complement of a finite set `B`, such as a Lefschetz pencil with base locus `B`. Let
`π' : X → ℂℙ¹` be a Lefschetz fibration, for a nondegenerate two-form `σ'`, of a compact
Hausdorff four-manifold `X` modelled on `Fin 2 → ℂ`, and `β : X → M` a map, with the properties
that `SymplecticGeometry.IsNormalizedBaseData.exists_blowup_isLefschetzFibration` gives when `M`
is modelled on `Fin 2 → ℂ`: `π' = π ∘ β` off a set `E` with `β '' E = B`, `β` maps critical
points of `π'` to critical points of `π`, the fibre of `π'` over `t` is homeomorphic to the fibre
closure of `π` over `t`, and `X`, re-modelled on `EuclideanSpace ℂ (Fin 2)` with the volume
orientation of `σ'`, is the sum of `M`, with the volume orientation of `σ`, with `B.card` copies
of the reversed projective plane. For `M` modelled on `Fin 2 → ℂ`, the last property follows from
the one stated there by `SymplecticGeometry.IsReversedProjectiveSum.of_diffeomorph`, along
`SymplecticGeometry.remodelDiffeomorphRestrictScalars`, and
`SymplecticGeometry.isOrientationPreservingAt_remodelHomeomorph_euclideanVolumeOrientation`.

Let `t` be a regular value of `π` whose fibre closure is connected and is the image of a symplectic
submanifold embedding `i : Z → M` of a closed surface, let `a ∈ H²(M; ℤ)` and `k ∈ ℤ` with
`(-k a) ⌢ [M] = i_*[Z]` and `B.card = k ^ 2 * ⟨a ⌣ a, [M]⟩`, both fundamental classes taken for
the symplectic orientations. Write `K` for minus the first Chern class of `TM` with an almost
complex structure `J` that `σ` tames, and `G` for a complex model of its tangent bundle. Then
the number `ℓ` of critical points of `π'` is
`ℓ = 3 * k ^ 2 * ⟨a ⌣ a, [M]⟩ - 2 * k * ⟨K ⌣ a, [M]⟩ + χ(M)`.

The sign of the middle term is that of `SymplecticGeometry.two_mul_genus_sub_two`, opposite to the
usual one, as `ERRATA.md` records. -/
theorem card_criticalPoints [FiniteDimensional ℝ F] [I.Boundaryless] [FiniteCWType M]
    (hF : finrank ℝ F = 4) (hσ : σ.IsNondegenerate)
    (hσ' : σ'.IsNondegenerate)
    (hπ' : IsLefschetzFibration σ' J' π') (hE : β '' E = B)
    (hπ : ∀ x ∉ E, ∃ y : B.complOpens, (y : M) = β x ∧ π' x = π y)
    (hcrit : MapsTo β (criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π')
      (Subtype.val '' criticalSet I 𝓘(ℝ, Fin 1 → ℂ) π))
    (hsum : IsReversedProjectiveSum (hσ.volumeOrientation (n := 2) hF)
      (euclideanVolumeOrientation hσ') B.card)
    {t : ℙ ℂ (Fin 2 → ℂ)} (ht : IsRegularValue I 𝓘(ℝ, Fin 1 → ℂ) π t)
    (hfib : Nonempty (π' ⁻¹' {t} ≃ₜ fiberClosure B π t))
    (hconn : IsConnected (fiberClosure B π t))
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (hE' : finrank ℝ E' = 2) {Z : Type} [TopologicalSpace Z] [ChartedSpace E' Z]
    [IsManifold 𝓘(ℝ, E') ∞ Z] [CompactSpace Z] [T2Space Z] {i : Z → M}
    (hi : hσ.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, E') i)
    (hrange : range i = fiberClosure B π t)
    (a : (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) (k : ℤ)
    (hcard : (B.card : ℤ) = k ^ 2 *
      ((hσ.volumeOrientation (n := 2) hF).toHomologicalOrientation
        (n := 3) hF).uliftCupPairing hF (p := 2) (q := 2) rfl a a)
    (hk : ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 2 4 rfl (-(k • a))).hom
        (((hσ.volumeOrientation (n := 2) hF).toHomologicalOrientation
          (n := 3) hF).fundamentalClass hF) =
      ((hi.isNondegenerate_mpullback.volumeOrientation (n := 1) hE').toHomologicalOrientation
        (n := 1) hE').mapFundamentalClass hE' ⟨i, hi.isSmoothEmbedding.contMDiff.continuous⟩)
    {J : SmoothAlmostComplexStructure I M} (hJ : σ.Tames J)
    (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ F = 2 * finrank ℂ G)] :
    ((criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π').ncard : ℤ) =
      3 * k ^ 2 * ((hσ.volumeOrientation (n := 2) hF).toHomologicalOrientation
        (n := 3) hF).uliftCupPairing hF (p := 2) (q := 2) rfl a a -
      2 * k * ((hσ.volumeOrientation (n := 2) hF).toHomologicalOrientation
        (n := 3) hF).uliftCupPairing hF (p := 2) (q := 2) rfl
          (-firstChernClass G (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber) a +
      eulerChar M := by
  obtain ⟨e⟩ := hfib
  have ht' := ht.of_image_criticalSet_subset (image_criticalSet_subset_of_mapsTo hE hπ hcrit)
  -- The fibre of `π'` over `t` is homeomorphic to `Z`, through the fibre closure.
  have eZ : Z ≃ₜ fiberClosure B π t :=
    hi.isSmoothEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have eF : {x // π' x = t} ≃ₜ Z :=
    ((Homeomorph.refl X).subtype fun x ↦ by simp).trans (e.trans eZ.symm)
  have : ConnectedSpace (fiberClosure B π t) := isConnected_iff_connectedSpace.1 hconn
  have : ConnectedSpace Z := eZ.symm.surjective.connectedSpace eZ.symm.continuous
  have hconnF : IsConnected (π' ⁻¹' {t}) :=
    isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)
  have := FiniteCWType.of_isManifold Z 𝓘(ℝ, E')
  have : FiniteCWType {x // π' x = t} := eF.finiteCWType
  have := FiniteCWType.of_isManifold X 𝓘(ℝ, Fin 2 → ℂ)
  -- The Euler characteristic of the re-modelled copy of `X`.
  have := (remodelHomeomorph (EuclideanSpace.equiv (Fin 2) ℂ).toDiffeomorph.symm X
    ).symm.finiteCWType
  have hsumχ := hsum.eulerChar_eq
  rw [← (remodelHomeomorph _ X).eulerChar_eq] at hsumχ
  have hχX := hπ'.eulerChar_eq ht' hconnF
  rw [eF.eulerChar_eq, ((hi.isNondegenerate_mpullback.volumeOrientation (n := 1) hE'
    ).toHomologicalOrientation (n := 1) hE').eulerChar_eq_two_sub_two_mul_surfaceGenus hE'] at hχX
  have hg := two_mul_genus_sub_two hF hE' hσ hi a k hk hJ G
  linear_combination -hχX + hsumχ + hcard + 2 * hg

end CriticalPoints

/-- **Every regular fibre closure of a pencil is connected once one is.** Let `M` be a compact
connected Hausdorff four-manifold, modelled on `Fin 2 → ℂ`, `σ` symplectic, and `π` a Lefschetz
pencil for `(σ, J)` with base locus `B` and normalized base data. If the fibre closure of `π`
over one regular value `t₀` of `π` is connected, then so is the fibre closure over every regular
value `t` of `π`. -/
theorem IsNormalizedBaseData.isConnected_fiberClosure_of_isConnected {M : Type}
    [TopologicalSpace M] [ChartedSpace (Fin 2 → ℂ) M] [IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] {σ : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) M} {B : Finset M}
    {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)} {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) M}
    {δ : ℝ} {ψ : M → StdSpace (Fin 2) → M} {g : M → GL (Fin 2) ℂ} (hσ : σ.IsSymplectic)
    (hP : IsLefschetzPencil σ J B π) (hD : IsNormalizedBaseData σ J B π δ ψ g)
    {t₀ t : ℙ ℂ (Fin 2 → ℂ)} (ht₀ : IsRegularValue 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π t₀)
    (ht : IsRegularValue 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π t)
    (hconn : IsConnected (fiberClosure B π t₀)) : IsConnected (fiberClosure B π t) := by
  obtain ⟨X, _, _, _, _, _, _, σ', J', π', β, -, -, hπ', -, ⟨E, hβ, hπ⟩, hcrit, hfib, -⟩ :=
    hD.exists_blowup_isLefschetzFibration hσ hP
  exact SymplecticGeometry.isConnected_fiberClosure_of_isConnected hπ' hβ.image_eq hπ hcrit.mapsTo
    ((hfib t₀).elim fun e _ ↦ ⟨e⟩) ((hfib t).elim fun e _ ↦ ⟨e⟩) ht₀ ht hconn

section Milestone

open Module CategoryTheory MonoidalCategory

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- **Donaldson's Lefschetz pencils in dimension four.** Let `(M, σ)` be a closed connected
symplectic four-manifold, modelled on `E`, let `a ∈ H²(M; ℤ)` (with `ULift ℤ` values) be an
integral lift of `[σ]`, and write `m = ⟨a ⌣ a, [M]⟩` for the fundamental class of the symplectic
orientation. Let `J` be an almost complex structure tamed by `σ`, for instance a compatible one,
`G` a complex model of its tangent bundle, and `K = -c₁(TM, J)`. Then for all large `k` there are
an almost complex structure `J'` on `M`, a set `B` of `m k²` points and a Lefschetz pencil `π`
for `(σ, J')` with base locus `B` such that:

* for every regular value `t` of `π`, the fibre closure over `t` is the image of a symplectic
  submanifold embedding `i : Z → M` of a closed connected surface `Z`, modelled on `E'`, with
  `(-k a) ⌢ [M] = i_*[Z]` for the fundamental classes of the symplectic orientations, and the
  genus `g` of `Z` satisfies `2 g - 2 = m k² - k ⟨K ⌣ a, [M]⟩`;
* there are a compact connected Hausdorff four-manifold `X` modelled on `Fin 2 → ℂ`, a symplectic
  form `σ'` on `X` compatible with an almost complex structure `J''`, a Lefschetz fibration
  `π̃ : X → ℂℙ¹` for `(σ', J'')` and a smooth blowdown `β : X → M` with an exceptional set `S`
  over `B` (`SymplecticGeometry.IsBlowdown`: `β` maps `S` onto `B` and restricts to a
  diffeomorphism from the complement of `S` onto that of `B`), with `π̃ = π ∘ β` off `S`;
  re-modelled on `EuclideanSpace ℂ (Fin 2)` with the volume orientation of `σ'`, `X` is the
  oriented connected sum of `M`, with the volume orientation of `σ`, with `B.card = m k²` copies
  of the reversed projective plane; and the number of critical points of `π̃` is
  `3 m k² - 2 k ⟨K ⌣ a, [M]⟩ + χ(M)`. Each fibre of a Lefschetz fibration has at most one
  critical point (`IsLefschetzFibration.injOn_criticalPoints`), so this is the number of
  singular fibres.

The fibre closures represent `-k` times the lift, and so the middle terms of the genus and of
the count have the sign opposite to that of the usual formulas, as `ERRATA.md` records.

Milestone: *Donaldson's Lefschetz pencil theorem in dimension four*. -/
theorem exists_isLefschetzPencil (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 2)
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    (a : (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (ha : (TopCat.of M).singularCohomologyRealImageAddMonoidHom 2 a =
      deRhamHom I M 2 (deRhamCohomology.mk I 2 ⟨σ, hσ.isClosed.mem_closedForms⟩))
    {J : SmoothAlmostComplexStructure I M} (hJ : σ.Tames J)
    (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ E = 2 * finrank ℂ G)] :
    ∀ᶠ k : ℕ in Filter.atTop, ∃ (J' : SmoothAlmostComplexStructure I M) (B : Finset M)
      (π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)),
      (B.card : ℤ) =
        ((hσ.isNondegenerate.volumeOrientation (n := 2) hE).toHomologicalOrientation (n := 3)
          hE).uliftCupPairing hE (p := 2) (q := 2) rfl a a * (k : ℤ) ^ 2 ∧
      IsLefschetzPencil σ J' B π ∧
      (∀ t, IsRegularValue I 𝓘(ℝ, Fin 1 → ℂ) π t →
        ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace E' Z)
          (_ : IsManifold 𝓘(ℝ, E') ∞ Z) (_ : CompactSpace Z) (_ : T2Space Z)
          (_ : ConnectedSpace Z) (i : Z → M)
          (hi : hσ.isNondegenerate.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, E') i),
          range i = fiberClosure B π t ∧
          ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 2 4 rfl (-((k : ℤ) • a))).hom
            (((hσ.isNondegenerate.volumeOrientation (n := 2) hE).toHomologicalOrientation
              (n := 3) hE).fundamentalClass hE) =
            ((hi.isNondegenerate_mpullback.volumeOrientation (n := 1) hE').toHomologicalOrientation
              (n := 1) hE').mapFundamentalClass hE'
              ⟨i, hi.isSmoothEmbedding.contMDiff.continuous⟩ ∧
          2 * (surfaceGenus Z : ℤ) - 2 =
            ((hσ.isNondegenerate.volumeOrientation (n := 2) hE).toHomologicalOrientation
              (n := 3) hE).uliftCupPairing hE (p := 2) (q := 2) rfl a a * (k : ℤ) ^ 2 -
            k * ((hσ.isNondegenerate.volumeOrientation (n := 2) hE).toHomologicalOrientation
              (n := 3) hE).uliftCupPairing hE (p := 2) (q := 2) rfl
                (-firstChernClass G (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber) a) ∧
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (Fin 2 → ℂ) X)
        (_ : IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ X) (_ : T2Space X) (_ : CompactSpace X)
        (_ : ConnectedSpace X) (σ' : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) X)
        (J'' : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) X) (π' : X → ℙ ℂ (Fin 2 → ℂ))
        (β : X → M) (hσ' : σ'.IsSymplectic),
        σ'.Compatible J'' ∧ IsLefschetzFibration σ' J'' π' ∧
        (∃ S : Set X, IsBlowdown 𝓘(ℝ, Fin 2 → ℂ) I ∞ β S B ∧
          ∀ x ∉ S, ∃ y : B.complOpens, (y : M) = β x ∧ π' x = π y) ∧
        IsReversedProjectiveSum (hσ.isNondegenerate.volumeOrientation (n := 2) hE)
          (euclideanVolumeOrientation hσ'.isNondegenerate) B.card ∧
        ((criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π').ncard : ℤ) =
          3 * ((hσ.isNondegenerate.volumeOrientation (n := 2) hE).toHomologicalOrientation
            (n := 3) hE).uliftCupPairing hE (p := 2) (q := 2) rfl a a * (k : ℤ) ^ 2 -
          2 * k * ((hσ.isNondegenerate.volumeOrientation (n := 2) hE).toHomologicalOrientation
            (n := 3) hE).uliftCupPairing hE (p := 2) (q := 2) rfl
              (-firstChernClass G (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber) a +
          (haveI := FiniteCWType.of_isManifold M I; eulerChar M) := by
  filter_upwards [eventually_exists_isLefschetzPencil_of_integral hE hE' hσ a ha] with k hk
  obtain ⟨J', B, π, hcard, hP, ⟨δ, ψ, g, hD⟩, hfibers, ht₁, -, hconn₁, -⟩ := hk
  obtain ⟨X, _, _, _, _, _, _, σ', J'', π', β, hσ', hJ'', hπ', -, ⟨S, hβ, hπ⟩, hcrit, hfib,
    hsum⟩ := hD.exists_blowup_isLefschetzFibration_of_finrank_eq_four hE hσ hP
  -- Every regular fibre closure is connected, since the one over `[0 : 1]` is.
  have hconn : ∀ t, IsRegularValue I 𝓘(ℝ, Fin 1 → ℂ) π t → IsConnected (fiberClosure B π t) :=
    fun t ht ↦ isConnected_fiberClosure_of_isConnected hπ' hβ.image_eq hπ hcrit.mapsTo
      ((hfib _).elim fun e _ ↦ ⟨e⟩) ((hfib t).elim fun e _ ↦ ⟨e⟩) ht₁ ht hconn₁.isConnected
  refine ⟨J', B, π, by rw [hcard, mul_comm], hP, fun t ht ↦ ?_, X, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, σ', J'', π', β, hσ', hJ'', hπ',
    ⟨S, hβ, hπ⟩, hsum, ?_⟩
  · obtain ⟨Z, _, _, _, _, _, i, hi, hrange, hk⟩ := hfibers t ht
    -- `Z` is homeomorphic to the fibre closure, which is connected.
    have eZ : Z ≃ₜ fiberClosure B π t :=
      hi.isSmoothEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
    have : ConnectedSpace (fiberClosure B π t) := isConnected_iff_connectedSpace.1 (hconn t ht)
    have : ConnectedSpace Z := eZ.symm.surjective.connectedSpace eZ.symm.continuous
    refine ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, i, hi, hrange, hk, ?_⟩
    rw [two_mul_genus_sub_two hE hE' hσ.isNondegenerate hi a k hk hJ G]
    ring
  · obtain ⟨Z, _, _, _, _, _, i, hi, hrange, hk⟩ := hfibers _ ht₁
    have := FiniteCWType.of_isManifold M I
    rw [card_criticalPoints hE hσ.isNondegenerate hσ'.isNondegenerate hπ' hβ.image_eq hπ
      hcrit.mapsTo hsum ht₁ ((hfib _).elim fun e _ ↦ ⟨e⟩) (hconn _ ht₁) hE' hi hrange a k
      hcard hk hJ G]
    ring

end Milestone

end SymplecticGeometry

end
