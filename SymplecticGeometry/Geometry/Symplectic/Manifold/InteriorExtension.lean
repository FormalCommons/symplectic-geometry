/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

/-!
# Continuous maps that extend a symplectic diffeomorphism of the interior

For a manifold `W` with boundary, modelled on a half-space, a manifold `M`, two-forms `σ_W` on
`W` and `σ` on `M`, and an open set `O` of `M`, this file names the condition on a continuous
map `q : W → M`, a diffeomorphism `Ψ` of the charted interior of `W` onto `O` and a map `g` on
the boundary `∂W`: `q` restricts to `Ψ` on the interior and to `g` on the boundary, and `Ψ` is
a symplectic map from the restriction of `σ_W` to the restriction of `σ`. Compactifications of
open symplectic manifolds by manifolds with boundary, such as the fillings and Weinstein domains
of the complement of a zero set in Giroux's Proposition 5, are stated with it.

## Main definitions

* `SymplecticGeometry.IsSymplecticInteriorExtension`: a continuous map from a manifold with
  boundary that is, on the interior, a diffeomorphism `Ψ` onto an open set pulling one two-form
  back to the other, and a given map on the boundary.

## Main results

* `SymplecticGeometry.isSymplecticInteriorExtension_iff`: the condition as a conjunction.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A.
-/

public section

open TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **A map extending a symplectic diffeomorphism of the interior.** For a two-form `σ` on `M`,
an open set `O` of `M`, a manifold `W` with boundary and a two-form `σ_W` on `W`: the continuous
map `q : W → M` is the diffeomorphism `Ψ` of the charted interior of `W` onto `O` on the
interior, `Ψ` pulls the restriction of `σ` to `O` back to the restriction of `σ_W` to the
interior, and `q` is the map `g` on the boundary `∂W`. -/
structure IsSymplecticInteriorExtension {n : ℕ} (σ : SmoothTwoForm I M)
    {O : TopologicalSpace.Opens M} {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [IsManifold (𝓡∂ (n + 1)) ∞ W]
    (σW : SmoothTwoForm (𝓡∂ (n + 1)) W) (q : C(W, M))
    (Ψ : (𝓡∂ (n + 1)).interior W ≃ₘ⟮𝓡 (n + 1), I⟯ O) (g : (𝓡∂ (n + 1)).boundary W → M) :
    Prop where
  /-- `q` is `Ψ` on the interior. -/
  apply_interior : ∀ x : (𝓡∂ (n + 1)).interior W, q x = Ψ x
  /-- `Ψ` pulls the restriction of `σ` to `O` back to the restriction of `σ_W`. -/
  isSymplecticMap : SmoothTwoForm.IsSymplecticMap
    (SmoothForm.mpullback Subtype.val
      ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (n := ∞)).contMDiff σW)
    (SmoothForm.mpullback (Subtype.val : O → M) contMDiff_subtypeVal σ) Ψ
  /-- `q` is `g` on the boundary. -/
  apply_boundary : ∀ x : (𝓡∂ (n + 1)).boundary W, q x = g x

/-- The conditions of `SymplecticGeometry.IsSymplecticInteriorExtension`, as a conjunction. -/
theorem isSymplecticInteriorExtension_iff {n : ℕ} {σ : SmoothTwoForm I M}
    {O : TopologicalSpace.Opens M} {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [IsManifold (𝓡∂ (n + 1)) ∞ W]
    {σW : SmoothTwoForm (𝓡∂ (n + 1)) W} {q : C(W, M)}
    {Ψ : (𝓡∂ (n + 1)).interior W ≃ₘ⟮𝓡 (n + 1), I⟯ O} {g : (𝓡∂ (n + 1)).boundary W → M} :
    IsSymplecticInteriorExtension σ σW q Ψ g ↔
      (∀ x : (𝓡∂ (n + 1)).interior W, q x = Ψ x) ∧
      SmoothTwoForm.IsSymplecticMap
        (SmoothForm.mpullback Subtype.val
          ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (n := ∞)).contMDiff σW)
        (SmoothForm.mpullback (Subtype.val : O → M) contMDiff_subtypeVal σ) Ψ ∧
      ∀ x : (𝓡∂ (n + 1)).boundary W, q x = g x :=
  ⟨fun h ↦ ⟨h.apply_interior, h.isSymplecticMap, h.apply_boundary⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

end SymplecticGeometry

end
