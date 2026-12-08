/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
public import TauCeti.Geometry.Manifold.SmoothIsotopy.Diffeotopy
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic

/-!
# Smooth isotopies from diffeotopies

A smooth embedding `f : P → M` and a diffeotopy `Φ` of `P` give the smooth isotopy
`(t, x) ↦ f (Φ (t, x))`, from `f` to `f ∘ Φ₁`: each slice is `f` precomposed with the
diffeomorphism `Φ_t` (Tau Ceti's `TauCeti.isSmoothEmbedding_comp_diffeomorph`). The construction
follows Tau Ceti's `TauCeti.Diffeotopy.smoothIsotopy`
(`TauCeti/Geometry/Manifold/SmoothIsotopy/Diffeotopy.lean`), which moves `f` by a diffeotopy of
`M` instead.

Conversely, a diffeotopy `Φ` of `M` that fixes a neighbourhood of a set `A` and whose final
diffeomorphism sends `S` into `U` moves the identity of `M`, through Tau Ceti's
`TauCeti.Diffeotopy.smoothIsotopy`, to a map sending `S` into `U`, by a smooth isotopy that
fixes a neighbourhood of `A`.

## Main definitions

* `TauCeti.Diffeotopy.precompSmoothIsotopy Φ f`: the isotopy `(t, x) ↦ f (Φ (t, x))` of a smooth
  embedding `f` by a diffeotopy `Φ` of its source, from `f` to `f ∘ Φ₁`.
* `TauCeti.SmoothIsotopy.precompDiffeotopy F Ψ`: the isotopy `(t, x) ↦ F (t, Ψ (t, x))` of a smooth
  isotopy `F` by a diffeotopy `Ψ` of its source, from `f₀` to `f₁ ∘ Ψ₁`. Applied to the constant
  isotopy at an embedding `f`, it gives `precompSmoothIsotopy Ψ f`, which is defined as that
  special case.

## Main results

* `TauCeti.Diffeotopy.exists_smoothIsotopy_id_of_mapsTo_final`: the smooth isotopy of the
  identity along a diffeotopy, with what it fixes and where its final map sends a set.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 8, §8.1.
-/

public noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothIsotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  {n : ℕ∞ω} {f₀ f₁ : C^n⟮J, P; I, M⟯}

/-- The smooth isotopy `(t, x) ↦ F (t, Ψ (t, x))` of a smooth isotopy `F` of maps `P → M` and a
diffeotopy `Ψ` of its source, from `f₀` to `f₁ ∘ Ψ₁`: its slice at `t` is `F_t ∘ Ψ_t`. -/
def precompDiffeotopy [IsManifold J n P] (F : SmoothIsotopy f₀ f₁) (Ψ : Diffeotopy J n P) :
    SmoothIsotopy f₀ (f₁.comp Ψ.final.toContMDiffMap) where
  toContMDiffMap := ⟨fun p ↦ F (p.1, Ψ p), F.contMDiff.comp (contMDiff_fst.prodMk Ψ.contMDiff)⟩
  map_zero_left x := by simp
  map_one_left x := by simp [Ψ.final_apply]
  isSmoothEmbedding t := by
    convert isSmoothEmbedding_comp_diffeomorph (Ψ.timeSlice t) (F.isSmoothEmbedding t) using 1
    ext x
    simp [Diffeotopy.timeSlice_apply]

@[simp]
theorem precompDiffeotopy_apply [IsManifold J n P] (F : SmoothIsotopy f₀ f₁)
    (Ψ : Diffeotopy J n P) (p : unitInterval × P) : F.precompDiffeotopy Ψ p = F (p.1, Ψ p) :=
  (rfl)

/-- The slice at `t` of `F.precompDiffeotopy Ψ` is the slice of `F` at `t` precomposed with the
diffeomorphism `Ψ_t`. -/
theorem timeSlice_precompDiffeotopy [IsManifold J n P] (F : SmoothIsotopy f₀ f₁)
    (Ψ : Diffeotopy J n P) (t : unitInterval) :
    (F.precompDiffeotopy Ψ).timeSlice t = (F.timeSlice t).compDiffeomorph (Ψ.timeSlice t) := by
  ext x
  simp [Diffeotopy.timeSlice_apply]

end TauCeti.SmoothIsotopy

namespace TauCeti.Diffeotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  {n : ℕ∞ω} [IsManifold J n P]

/-- The smooth isotopy `(t, x) ↦ f (Φ (t, x))` of a smooth embedding `f : P → M` given by a
diffeotopy `Φ` of its source, from `f` to `f ∘ Φ₁`: the constant isotopy at `f` precomposed with
`Φ`. It is the source-side counterpart of Tau Ceti's `TauCeti.Diffeotopy.smoothIsotopy`, which
moves `f` by a diffeotopy of its target. -/
def precompSmoothIsotopy (Φ : Diffeotopy J n P) (f : SmoothEmbedding J I n P M) :
    SmoothIsotopy f.toContMDiffMap (f.compDiffeomorph Φ.final).toContMDiffMap :=
  -- The special case ends at `f.toContMDiffMap.comp Φ.final.toContMDiffMap`; only the endpoint
  -- is restated, for the bundled embedding `f.compDiffeomorph Φ.final`.
  let G := (f.toContMDiffMap.smoothIsotopyRefl f.isSmoothEmbedding).precompDiffeotopy Φ
  { toContMDiffMap := G.toContMDiffMap
    map_zero_left := G.map_zero_left
    map_one_left x := (G.map_one_left x).trans (f.compDiffeomorph_apply Φ.final x).symm
    isSmoothEmbedding := G.isSmoothEmbedding }

@[simp]
theorem precompSmoothIsotopy_apply (Φ : Diffeotopy J n P) (f : SmoothEmbedding J I n P M)
    (p : unitInterval × P) : Φ.precompSmoothIsotopy f p = f (Φ p) :=
  ContMDiffMap.smoothIsotopyRefl_apply _ _ (p.1, Φ p)

/-- **The smooth isotopy of the identity along a diffeotopy.** Let `Φ` be a diffeotopy of `M`
that fixes every point of some neighbourhood of `A` at all times, and whose final diffeomorphism
maps `S` into `U`. Then there are a `C^n` map `f : M → M` sending `S` into `U` and a
`C^n` isotopy `F` of embeddings from the identity to `f` that fixes every point of some
neighbourhood of `A` at all times. -/
theorem exists_smoothIsotopy_id_of_mapsTo_final [IsManifold I n M] (Φ : Diffeotopy I n M)
    {A S U : Set M} (hA : ∃ V ∈ 𝓝ˢ A, ∀ t, ∀ x ∈ V, Φ (t, x) = x) (hS : MapsTo Φ.final S U) :
    ∃ (f : C^n⟮I, M; I, M⟯) (F : SmoothIsotopy ContMDiffMap.id f),
      (∃ V ∈ 𝓝ˢ A, ∀ t, ∀ x ∈ V, F (t, x) = x) ∧ MapsTo f S U := by
  obtain ⟨V, hV, hΦV⟩ := hA
  refine ⟨_, Φ.smoothIsotopy ContMDiffMap.id Manifold.IsSmoothEmbedding.id,
    ⟨V, hV, fun t x hx ↦ (Φ.smoothIsotopy_apply _ _ (t, x)).trans (hΦV t x hx)⟩, fun x hx ↦ ?_⟩
  simpa using hS hx

end TauCeti.Diffeotopy

end
