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
# Determinants of quotient maps along a family of endomorphisms

Let `E` be a finite-dimensional real normed space and `L` a subspace of `E`. A continuous linear
endomorphism of `E` that preserves `L` induces an endomorphism of `E ⧸ L`. This file shows that
the induced endomorphism has positive determinant, so that it preserves every orientation of
`E ⧸ L` (`Orientation.map_eq_iff_det_pos`), in two situations:

* for a family `D x`, `x` in a preconnected set `T`, of invertible endomorphisms preserving `L`
  that depends continuously on `x` and takes the value `id` at a point of `T`;
* eventually along a filter, for a family that tends to `id` and eventually preserves `L`.

Both rest on `Submodule.exists_continuous_det_mapQ`: the determinant of the induced endomorphism
of `E ⧸ L` is the restriction to the endomorphisms preserving `L` of a continuous function on
`E →L[ℝ] E`. It is the determinant of the compression to a complement `K` of `L`, through Tau
Ceti's `LinearMap.det_mapQ_of_isCompl`. That function takes the value `1` at the identity.

On a preconnected set, the determinants vanish nowhere because each `D x` is invertible, so they
all have the sign of `1` (`IsPreconnected.sign_eq_of_continuousOn`). This is the linear-algebra
step of Tau Ceti's `TauCeti.Manifold.Orientation.isOrientationPreservingAt_of_family_eq_id`,
which argues in the same way for a family of maps joined to the identity, on the whole tangent
space rather than on a quotient. Along a filter no invertibility is needed: near the identity the
continuous function is close to its value `1` there, hence positive.

## Main results

* `Submodule.exists_continuous_det_mapQ`: the determinant of the induced endomorphism of `E ⧸ L`
  is the value of a continuous function on `E →L[ℝ] E`.
* `IsPreconnected.det_mapQ_pos`: the determinants of the induced endomorphisms of `E ⧸ L` are
  positive.
* `Filter.Tendsto.eventually_det_mapQ_pos`: the version along a filter; if the family tends to
  the identity, the induced endomorphisms of `E ⧸ L` eventually have positive determinant.
-/

public section

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] {T : Set X} {D : X → E →L[ℝ] E} {L : Submodule ℝ E}

/-- **The determinant of a quotient map depends continuously on the map.** For a subspace `L` of
a finite-dimensional real normed space `E`, there is a continuous function `g` on the continuous
linear endomorphisms of `E` whose value at each `F` that maps `L` into itself is the determinant
of the endomorphism of `E ⧸ L` induced by `F`. It is the determinant of the compression of `F` to
a complement of `L` (`LinearMap.det_mapQ_of_isCompl`). -/
theorem Submodule.exists_continuous_det_mapQ (L : Submodule ℝ E) :
    ∃ g : (E →L[ℝ] E) → ℝ, Continuous g ∧
      ∀ (F : E →L[ℝ] E) (h : L ≤ L.comap (F : E →ₗ[ℝ] E)),
        LinearMap.det (L.mapQ L (F : E →ₗ[ℝ] E) h) = g F := by
  obtain ⟨K, hK⟩ := L.exists_isCompl
  let P : E →L[ℝ] K := LinearMap.toContinuousLinearMap (K.projectionOnto L hK.symm)
  refine ⟨fun F ↦ ((P ∘L F) ∘L K.subtypeL).det, ContinuousLinearMap.continuous_det.comp
    ((continuous_const.clm_comp continuous_id).clm_comp continuous_const), fun F h ↦ ?_⟩
  rw [LinearMap.det_mapQ_of_isCompl hK]
  -- `ContinuousLinearMap.det` is by definition the determinant of the underlying linear map, and
  -- the composite and `P` coerce to the composite of linear maps and to the projection
  rfl

/-- **A continuous family joined to the identity preserves the orientations of a quotient.** Let
`D x`, for `x` in a preconnected set `T`, be invertible continuous linear endomorphisms of a
finite-dimensional real normed space `E` that map a subspace `L` into itself and depend
continuously on `x`. If `D x₀ = id` for some `x₀ ∈ T`, then for every `x ∈ T` the endomorphism of
`E ⧸ L` induced by `D x` has positive determinant. -/
theorem IsPreconnected.det_mapQ_pos (hT : IsPreconnected T) (hD : ContinuousOn D T)
    (hinv : ∀ x ∈ T, (D x).IsInvertible) (hL : ∀ x ∈ T, L ≤ L.comap (D x : E →ₗ[ℝ] E))
    {x₀ : X} (hx₀ : x₀ ∈ T) (h₀ : D x₀ = ContinuousLinearMap.id ℝ E) {x : X} (hx : x ∈ T) :
    0 < LinearMap.det (L.mapQ L (D x : E →ₗ[ℝ] E) (hL x hx)) := by
  obtain ⟨g, hgc, hg⟩ := L.exists_continuous_det_mapQ
  have hg₀ : g (ContinuousLinearMap.id ℝ E) = 1 := by
    rw [← hg (ContinuousLinearMap.id ℝ E) fun _ ↦ id]
    simp [Submodule.mapQ_id]
  have hne (x : X) (hx : x ∈ T) : g (D x) ≠ 0 := by
    rw [← hg _ (hL x hx)]
    have hsurj := Submodule.mapQ_surjective L L _ (hL x hx) (hinv x hx).surjective
    exact (LinearMap.isUnit_det _ ((Module.End.isUnit_iff _).2
      ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩)).ne_zero
  have hs := hT.sign_eq_of_continuousOn (f := g ∘ D) (hgc.comp_continuousOn hD) hne hx hx₀
  rw [Function.comp_apply, Function.comp_apply, h₀, hg₀, sign_one] at hs
  rw [hg, ← sign_eq_one_iff, hs]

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
  obtain ⟨g, hgc, hg⟩ := L.exists_continuous_det_mapQ
  have hg₀ : g (ContinuousLinearMap.id ℝ E) = 1 := by
    rw [← hg (ContinuousLinearMap.id ℝ E) fun _ ↦ id]
    simp [Submodule.mapQ_id]
  filter_upwards [hL, ((hgc.tendsto _).comp hD).eventually
    (lt_mem_nhds (hg₀.symm ▸ zero_lt_one))] with x hx hgx
  exact ⟨hx, (hg _ hx).symm ▸ hgx⟩
