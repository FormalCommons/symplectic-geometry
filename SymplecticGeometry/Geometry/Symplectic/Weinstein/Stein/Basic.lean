/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Exhaustion
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Global

/-!
# From Weinstein to Stein structures up to homotopy

Let `M` be a Hausdorff real manifold modelled on a finite-dimensional complex space `E`, with a
Weinstein structure `(σ, X, f)`. We show that, after identifying `M` with a complex manifold `N`
by a diffeomorphism `e : N ≃ M`, the structure is Weinstein homotopic to the Weinstein structure
`(ω_ψ, X_ψ, ψ)` of a Stein function `ψ` on `N`, where `ω_ψ = d(-dψ ∘ i)` and `X_ψ` is the
Liouville field of `ψ` (`SymplecticGeometry.dCLiouvilleField`). Both structures are compared on
`N`: the first one is pulled back along `e`.

The proof puts together two earlier steps. The induction over sublevels
(`SymplecticGeometry.IsWeinsteinStructure.exists_areWeinsteinHomotopic_isSteinStructureOn_top`)
joins `(σ, X, f)` to a Weinstein structure that is a Stein structure on all of `M`; such a
structure is, through the diffeomorphism from the complex manifold of its almost complex
structure, the Weinstein structure of a Stein function
(`SymplecticGeometry.IsSteinStructureOn.exists_isSteinFunction_of_top`). Pulling the homotopy back
along that diffeomorphism (`SymplecticGeometry.AreWeinsteinHomotopic.pullback`) gives the result.

Together with the converse direction, that a Stein function `φ` gives a Weinstein structure
through a Morse perturbation of `exp ∘ φ`
(`SymplecticGeometry.IsSteinFunction.exists_isWeinsteinStructure`), this gives the passage between
Stein and Weinstein structures (Cieliebak–Eliashberg, Theorem 1.1 (a) and Theorem 13.9), with
three differences. The book keeps the function along the homotopy, up to an increasing
reparametrization of its values, and the library does not. A Weinstein homotopy here has one
regular barrier on all of `[0, 1]`, where the book's may be a composition of several. Its members,
and the given structure, are gradient-like with a positive continuous `δ` in place of the book's
constant. The entries *Cieliebak–Eliashberg's Weinstein homotopies with a single regular barrier*
and *Cieliebak–Eliashberg's gradient-like condition with a constant* in `ERRATA.md` compare the
two notions. Neither direction assumes anything on the dimension: in
odd real dimension there is no complex model `E`, and the library's induction over sublevels needs
no restriction in even dimension.

## Main declarations

* `SymplecticGeometry.IsWeinsteinStructure.exists_isSteinFunction_areWeinsteinHomotopic`: every
  Weinstein structure is, up to a diffeomorphism from a complex manifold, Weinstein homotopic to
  the Weinstein structure of a Stein function.
* `SymplecticGeometry.exists_isWeinsteinStructure_of_isSteinFunction_and_areWeinsteinHomotopic`:
  both directions of the passage between Stein and Weinstein structures.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017]
-/

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry

open TauCeti TauCeti.Manifold TauCeti.SmoothAlmostComplexStructure

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- **From Weinstein to Stein up to homotopy.** Let `(σ, X, f)` be a Weinstein structure on a
Hausdorff real manifold `M` modelled on a finite-dimensional complex space `E`. Then there are a
complex manifold `N` modelled on `E`, a diffeomorphism `e : N ≃ M` of real manifolds and a
generalized Morse Stein function `ψ` on `N` whose Liouville field `X_ψ` is complete, such that the
pullback `(e^* σ, e^* X, f ∘ e)` is Weinstein homotopic to the Weinstein structure
`(ω_ψ, X_ψ, ψ)` of `ψ`, where `ω_ψ = d(-dψ ∘ i)`.

Unlike Theorem 13.9 of [CieliebakEliashberg2012], whose homotopy has the given function at every
time after an increasing reparametrization of `ℝ`, here the function may change along the
homotopy, and `ψ` is not claimed to be `g ∘ f ∘ e` for an increasing `g`. The homotopy is one with a
single regular barrier, and Weinstein structures are gradient-like with a positive continuous `δ`
rather than a constant, so neither the hypothesis nor the conclusion is the book's; the module
docstring says how they compare. -/
theorem IsWeinsteinStructure.exists_isSteinFunction_areWeinsteinHomotopic {M : Type u}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}
    (hW : IsWeinsteinStructure σ X f) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace E N)
      (_ : IsManifold 𝓘(ℂ, E) ∞ N) (e : N ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)
      (ψ : C^∞⟮𝓘(ℝ, E), N; ℝ⟯),
      IsSteinFunction E ψ ∧ IsGeneralizedMorse E ψ ∧
      IsCompleteVectorField (dCLiouvilleField ψ) ∧
      AreWeinsteinHomotopic (SmoothForm.mpullback e e.contMDiff σ)
        (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e X) (f ∘ e)
        (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E N).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ))))
        (dCLiouvilleField ψ) ψ := by
  obtain ⟨J', σ', X', f', hW', hhom, hS⟩ := hW.exists_areWeinsteinHomotopic_isSteinStructureOn_top
  obtain ⟨N, _, _, _, e, ψ, hψ, hSψ, hσ, hX, hWψ⟩ := hS.exists_isSteinFunction_of_top hW'
  refine ⟨N, _, _, _, e, ψ, hSψ, hWψ.isGeneralizedMorse, hWψ.isCompleteVectorField, ?_⟩
  rw [← hσ, ← hX, hψ]
  exact hhom.pullback e

/-- **Passage between Stein and Weinstein structures.** For a finite-dimensional complex space
`E` and Hausdorff manifolds modelled on it, in a universe `u`:

* for every Stein function `φ` on a complex manifold `M` there are a smooth `φ'` with
  `|φ' - φ| < 1` everywhere and a Stein function `ψ = exp ∘ φ'` such that `(ω_ψ, X_ψ, ψ)` is a
  Weinstein structure, where `ω_ψ = d(-dψ ∘ i)` and `X_ψ` is the Liouville field of `ψ`, which is
  therefore complete;
* for every Weinstein structure `(σ, X, f)` on a real manifold `M` modelled on `E` there are a
  complex manifold `N`, a diffeomorphism `e : N ≃ M` and a generalized Morse Stein function `ψ`
  on `N` such that the pullback `(e^* σ, e^* X, f ∘ e)` is Weinstein homotopic to
  `(ω_ψ, X_ψ, ψ)`.

Milestone: *Passage between Stein and Weinstein structures*. -/
theorem exists_isWeinsteinStructure_of_isSteinFunction_and_areWeinsteinHomotopic :
    (∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
      [T2Space M] (φ : M → ℝ), IsSteinFunction E φ →
      ∃ φ' ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, (∀ x, |φ' x - φ x| < 1) ∧
        ⇑ψ = Real.exp ∘ φ' ∧ IsSteinFunction E ψ ∧
        IsWeinsteinStructure (mextDerivₗ 𝓘(ℝ, E) 1
          ((ofComplexManifold E M).covectorComplexStructure
            (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ)))) (dCLiouvilleField ψ) ψ) ∧
    (∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] (σ : SmoothTwoForm 𝓘(ℝ, E) M) (X : (x : M) → TangentSpace 𝓘(ℝ, E) x)
      (f : M → ℝ), IsWeinsteinStructure σ X f →
      ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace E N)
        (_ : IsManifold 𝓘(ℂ, E) ∞ N) (e : N ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)
        (ψ : C^∞⟮𝓘(ℝ, E), N; ℝ⟯),
        IsSteinFunction E ψ ∧ IsGeneralizedMorse E ψ ∧
        AreWeinsteinHomotopic (SmoothForm.mpullback e e.contMDiff σ)
          (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e X) (f ∘ e)
          (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E N).covectorComplexStructure
            (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ))))
          (dCLiouvilleField ψ) ψ) := by
  refine ⟨fun M _ _ _ _ φ hφ ↦ ?_, fun M _ _ _ _ σ X f hW ↦ ?_⟩
  · obtain ⟨φ', -, -, -, hd, ψ, hψ, -, hSψ, hWψ⟩ := hφ.exists_isWeinsteinStructure
    exact ⟨φ', ψ, hd, hψ, hSψ, hWψ⟩
  · obtain ⟨N, _, _, _, e, ψ, hSψ, hm, -, hhom⟩ :=
      hW.exists_isSteinFunction_areWeinsteinHomotopic
    exact ⟨N, _, _, _, e, ψ, hSψ, hm, hhom⟩

end SymplecticGeometry

end
