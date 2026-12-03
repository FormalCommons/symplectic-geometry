/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike
public import TauCeti.Geometry.Manifold.Morse.Index
public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Basic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Geometry.Symplectic.Liouville.VectorField
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Pushing a local Liouville field and a Morse function forward along a local diffeomorphism

Let `ψ : M → M'` be a smooth local diffeomorphism at `p`, `ω` a smooth two-form on `M'`, and
`(ω', X', f')` a two-form, a vector field and a function on an open set `U ∋ p`, with `ω' = ψ^* ω`
near `p`, `X'` a smooth Liouville field of `ω'`, `p` a nondegenerate critical point of `f'` and
`X'` gradient-like for `f'` near `p`. Then
`SymplecticGeometry.IsGradientLikeAt.exists_isLiouvilleVectorField_of_isLocalDiffeomorphAt` gives
an open `U₁ ∋ ψ p`, a smooth Liouville field `X₁` of the restriction of `ω` to `U₁`, extended to a
field `Y₁` on `M'`, and a function `f₁` smooth on `U₁`, such that `ψ p` is a nondegenerate
critical point of `f₁` with the value and Morse index of `f'` at `p`, `Y₁` is gradient-like for
`f₁` near `ψ p`, and near `p` the fields `X'` and `Y₁` are `ψ`-related and `f₁ ∘ ψ = f'`.

This carries a local structure along a change of chart, as in the proof of Proposition 12.12 of
[CieliebakEliashberg2012]: the field `X₁` comes from
`TauCeti.IsLiouvilleVectorField.exists_mfderiv_apply_eq_of_isLocalDiffeomorphAt`, and `f₁` is
`f'` composed with a local inverse of `ψ` restricted to `U`. Nondegeneracy and the Morse index
move along that local diffeomorphism by Tau Ceti's
`IsLocalDiffeomorphAt.isManifoldNondegenerateCriticalPoint_comp_iff` and
`IsLocalDiffeomorphAt.manifoldMorseIndex_comp`, and the gradient-like condition by
`SymplecticGeometry.IsGradientLikeAt.of_isLocalDiffeomorphAt`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Filter TopologicalSpace TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E M'] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M']

/-- **Pushing a local Liouville field and a Morse function forward along a local
diffeomorphism.** Let `ψ : M → M'` be a smooth local diffeomorphism at `p`, `ω` a smooth two-form
on `M'`, `U ∋ p` open and `ω'` a smooth two-form on `U` equal to `ψ^* ω` near `p`. Let `X'` be a
smooth Liouville field of `ω'`, and `f'` a smooth function on `U` with a nondegenerate critical
point at `p`, for which `X'` is gradient-like near `p`. Then there are an open `U₁ ∋ ψ p`, a
smooth Liouville field `X₁` of the restriction of `ω` to `U₁`, a field `Y₁` on `M'` equal to `X₁`
on `U₁`, and a function `f₁` smooth on `U₁` such that

* `ψ p` is a nondegenerate critical point of `f₁`, with `f₁ (ψ p) = f' p` and the Morse index of
  `f'` at `p`;
* `Y₁` is gradient-like for `f₁` near `ψ p`;
* for `y ∈ U` near `p`, `dψ_y (X' y) = Y₁ (ψ y)` and `f₁ (ψ y) = f' y`. -/
theorem IsGradientLikeAt.exists_isLiouvilleVectorField_of_isLocalDiffeomorphAt [T2Space M']
    [SigmaCompactSpace M'] {ψ : M → M'} {p : M}
    (hψ : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) (⊤ : ℕ∞) ψ p)
    {ω : SmoothTwoForm 𝓘(ℝ, E) M'} {U : Opens M} (hp : p ∈ U) {ω' : SmoothTwoForm 𝓘(ℝ, E) U}
    (hω' : ∀ᶠ y : U in 𝓝 ⟨p, hp⟩, mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) ψ ω.val y = ω'.val y)
    {X' : (x : U) → TangentSpace 𝓘(ℝ, E) x}
    (hX' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X'))
    (hX'ω' : IsLiouvilleVectorField ω'.val X') {f' : U → ℝ}
    (hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) f')
    (hpf' : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f' ⟨p, hp⟩)
    (hX'f' : IsGradientLikeAt f' X' ⟨p, hp⟩) :
    ∃ U₁ : Opens M', ψ p ∈ U₁ ∧ ∃ X₁ : (x : U₁) → TangentSpace 𝓘(ℝ, E) x,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X₁) ∧
      IsLiouvilleVectorField
        (SmoothForm.mpullback (Subtype.val : U₁ → M') contMDiff_subtypeVal ω).val X₁ ∧
      ∃ Y₁ : (x : M') → TangentSpace 𝓘(ℝ, E) x, (∀ x (hx : x ∈ U₁), Y₁ x = X₁ ⟨x, hx⟩) ∧
      ∃ f₁ : M' → ℝ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) f₁ U₁ ∧
        IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f₁ (ψ p) ∧ f₁ (ψ p) = f' ⟨p, hp⟩ ∧
        manifoldMorseIndex 𝓘(ℝ, E) f₁ (ψ p) = manifoldMorseIndex 𝓘(ℝ, E) f' ⟨p, hp⟩ ∧
        IsGradientLikeAt f₁ Y₁ (ψ p) ∧
        (∀ᶠ y : U in 𝓝 ⟨p, hp⟩, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ y (X' y) = Y₁ (ψ y)) ∧
        ∀ᶠ y : U in 𝓝 ⟨p, hp⟩, f₁ (ψ y) = f' y := by
  obtain ⟨U₂, hpU₂, X₂, hX₂, hX₂ω, hψX₂⟩ :=
    hX'ω'.exists_mfderiv_apply_eq_of_isLocalDiffeomorphAt hψ hp hω' hX'
  -- `ψ` restricted to `U` is a local diffeomorphism at `p`; `f₁` is `f'` after its local inverse.
  have hπ : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) (⊤ : ℕ∞) (ψ ∘ (Subtype.val : U → M)) ⟨p, hp⟩ :=
    IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorph_subtype_val _) (hg := hψ)
  set Ψ := hπ.localInverse
  set f₁ : M' → ℝ := f' ∘ Ψ
  have hf₁π : f₁ ∘ (ψ ∘ Subtype.val) =ᶠ[𝓝 ⟨p, hp⟩] f' :=
    hπ.localInverse_eventuallyEq_left.mono fun y hy ↦ congrArg f' hy
  -- The open set `U₁`, where `X₂` lives and `Ψ` is smooth.
  set U₁ : Opens M' := U₂ ⊓ ⟨Ψ.source, Ψ.open_source⟩
  have hU₁ : U₁ ≤ U₂ := inf_le_left
  have hpU₁ : ψ p ∈ U₁ := ⟨hpU₂, hπ.localInverse_mem_source⟩
  obtain ⟨hX₁, hX₁ω⟩ := hX₂ω.contMDiff_and_mpullback_inclusion (by simp) hU₁ hX₂
  set X₁ : (x : U₁) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ X₂ (Opens.inclusion hU₁ x)
  set Y₁ : (x : M') → TangentSpace 𝓘(ℝ, E) x :=
    TauCeti.extendSectionByZero (V := TangentSpace 𝓘(ℝ, E)) X₁
  have hY₁ (x : M') (hx : x ∈ U₁) : Y₁ x = X₁ ⟨x, hx⟩ :=
    TauCeti.extendSectionByZero_of_mem (V := TangentSpace 𝓘(ℝ, E)) X₁ hx
  -- Near `p`, `ψ` maps `U` into `U₁`, where `Y₁` is `X₂`.
  have hψU₁ : ∀ᶠ y : U in 𝓝 ⟨p, hp⟩, ψ y ∈ U₁ :=
    hπ.contMDiffAt.continuousAt.preimage_mem_nhds (U₁.isOpen.mem_nhds hpU₁)
  have hψY₁ : ∀ᶠ y : U in 𝓝 ⟨p, hp⟩, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ y (X' y) = Y₁ (ψ y) := by
    filter_upwards [hψX₂, hψU₁] with y ⟨_, hy⟩ hyU₁
    rw [hy, hY₁ _ hyU₁]
  have hcrit := (hπ.isManifoldNondegenerateCriticalPoint_comp_iff (by simp)).1
    ((hpf'.congr_of_eventuallyEq hf₁π.symm))
  refine ⟨U₁, hpU₁, X₁, hX₁, hX₁ω, Y₁, hY₁, f₁,
    hf'.comp_contMDiffOn (hπ.contMDiffOn_localInverse.mono fun x hx ↦ hx.2), hcrit,
    hf₁π.eq_of_nhds, ?_, ?_, hψY₁, hf₁π⟩
  · rw [← manifoldMorseIndex_congr_of_eventuallyEq hf₁π,
      hπ.manifoldMorseIndex_comp (by simp) hcrit.contMDiffAt hcrit.mem_criticalPoints]
    rfl
  · exact hX'f'.of_isLocalDiffeomorphAt hπ hf₁π
      (hψY₁.mono fun y hy ↦ by rw [Manifold.mfderiv_comp_subtype_val_apply]; exact hy)

end SymplecticGeometry

end
