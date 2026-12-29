/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Instances.Sign
import TauCeti.LinearAlgebra.Determinant.Quotient
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Determinants of quotient maps along a continuous family

Let `E` be a finite-dimensional real normed space, `L` a subspace of `E`, and `D x`, for `x` in a
preconnected set `T`, a family of invertible continuous linear endomorphisms of `E` that preserve
`L` and depend continuously on `x`. If one of them is the identity, then the endomorphism that
each of them induces on `E ⧸ L` has positive determinant, so that it preserves every orientation
of `E ⧸ L` (`Orientation.map_eq_iff_det_pos`).

The proof reads the induced endomorphisms on a complement `K` of `L`, through Tau Ceti's
`LinearMap.det_mapQ_of_isCompl`; there they depend continuously on `x`, their determinants vanish
nowhere on `T`, and the determinant at the identity is `1`, so on the preconnected set `T` they all
have the sign of `1` (`IsPreconnected.sign_eq_of_continuousOn`). This is the linear-algebra step
of Tau Ceti's `TauCeti.Manifold.Orientation.isOrientationPreservingAt_of_family_eq_id`, which
argues in the same way for a family of maps joined to the identity, on the whole tangent space
rather than on a quotient.

## Main results

* `IsPreconnected.det_mapQ_pos`: the determinants of the induced endomorphisms of `E ⧸ L` are
  positive.
* `Filter.Tendsto.eventually_det_mapQ_pos`: the version along a filter; if the family tends to
  the identity, the induced endomorphisms of `E ⧸ L` eventually have positive determinant.
-/

public section

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] {T : Set X} {D : X → E →L[ℝ] E} {L : Submodule ℝ E}

/-- **A continuous family joined to the identity preserves the orientations of a quotient.** Let
`D x`, for `x` in a preconnected set `T`, be invertible continuous linear endomorphisms of a
finite-dimensional real normed space `E` that map a subspace `L` into itself and depend
continuously on `x`. If `D x₀ = id` for some `x₀ ∈ T`, then for every `x ∈ T` the endomorphism of
`E ⧸ L` induced by `D x` has positive determinant. -/
theorem IsPreconnected.det_mapQ_pos (hT : IsPreconnected T) (hD : ContinuousOn D T)
    (hinv : ∀ x ∈ T, (D x).IsInvertible) (hL : ∀ x ∈ T, L ≤ L.comap (D x : E →ₗ[ℝ] E))
    {x₀ : X} (hx₀ : x₀ ∈ T) (h₀ : D x₀ = ContinuousLinearMap.id ℝ E) {x : X} (hx : x ∈ T) :
    0 < LinearMap.det (L.mapQ L (D x : E →ₗ[ℝ] E) (hL x hx)) := by
  obtain ⟨K, hK⟩ := L.exists_isCompl
  let P : E →L[ℝ] K := LinearMap.toContinuousLinearMap (K.projectionOnto L hK.symm)
  -- the determinant of the endomorphism induced on `E ⧸ L`, read on `K`
  let g : X → ℝ := fun x ↦ ((P ∘L D x) ∘L K.subtypeL).det
  have hg (x : X) (hx : x ∈ T) : LinearMap.det (L.mapQ L (D x : E →ₗ[ℝ] E) (hL x hx)) = g x := by
    rw [LinearMap.det_mapQ_of_isCompl hK]
    rfl
  have hgc : ContinuousOn g T :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      ((continuousOn_const.clm_comp hD).clm_comp continuousOn_const)
  have hne (x : X) (hx : x ∈ T) : g x ≠ 0 := by
    rw [← hg x hx]
    have hsurj := Submodule.mapQ_surjective L L _ (hL x hx) (hinv x hx).surjective
    exact (LinearMap.isUnit_det _ ((Module.End.isUnit_iff _).2
      ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩)).ne_zero
  have hg₀ : g x₀ = 1 := by
    rw [← hg x₀ hx₀]
    have key : ∀ (f : E →L[ℝ] E) (_ : f = .id ℝ E) (h : L ≤ L.comap (f : E →ₗ[ℝ] E)),
        LinearMap.det (L.mapQ L (f : E →ₗ[ℝ] E) h) = 1 := by
      rintro f rfl h
      simp [Submodule.mapQ_id]
    exact key _ h₀ _
  rw [hg x hx, ← sign_eq_one_iff, hT.sign_eq_of_continuousOn hgc hne hx hx₀, hg₀, sign_one]

/-- **A family tending to the identity preserves the orientations of a quotient eventually.** Let
`D x`, for `x` in a type `X` with a filter `l`, be continuous linear endomorphisms of a
finite-dimensional real normed space `E` that tend to the identity along `l` and eventually map a
subspace `L` into itself. Then eventually along `l` the endomorphism of `E ⧸ L` induced by `D x`
has positive determinant. -/
theorem Filter.Tendsto.eventually_det_mapQ_pos {X : Type*} {l : Filter X} {D : X → E →L[ℝ] E}
    (hD : Tendsto D l (𝓝 (ContinuousLinearMap.id ℝ E)))
    (hL : ∀ᶠ x in l, L ≤ L.comap (D x : E →ₗ[ℝ] E)) :
    ∀ᶠ x in l, ∃ h : L ≤ L.comap (D x : E →ₗ[ℝ] E),
      0 < LinearMap.det (L.mapQ L (D x : E →ₗ[ℝ] E) h) := by
  obtain ⟨K, hK⟩ := L.exists_isCompl
  let P : E →L[ℝ] K := LinearMap.toContinuousLinearMap (K.projectionOnto L hK.symm)
  -- the determinant of the endomorphism induced on `E ⧸ L`, read on `K`
  let g : (E →L[ℝ] E) → ℝ := fun F ↦ ((P ∘L F) ∘L K.subtypeL).det
  have hgc : Continuous g := ContinuousLinearMap.continuous_det.comp
    ((continuous_const.clm_comp continuous_id).clm_comp continuous_const)
  have hg₀ : g (ContinuousLinearMap.id ℝ E) = 1 := by
    have h : L ≤ L.comap ((ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) :=
      fun v hv ↦ hv
    have key : LinearMap.det (L.mapQ L _ h) = 1 := by simp [Submodule.mapQ_id]
    rw [LinearMap.det_mapQ_of_isCompl hK] at key
    exact key
  filter_upwards [hL, ((hgc.tendsto _).comp hD).eventually (lt_mem_nhds (hg₀ ▸ zero_lt_one))]
    with x hx hgx
  refine ⟨hx, ?_⟩
  rw [LinearMap.det_mapQ_of_isCompl hK]
  exact hgx
