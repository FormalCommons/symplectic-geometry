/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothIsotopy.DiscTheorem
import SymplecticGeometry.Geometry.Manifold.SmoothIsotopy.Family

/-!
# The ambient disc theorem with the centre fixed

Let `f g : E → M` be smooth embeddings of a finite-dimensional real normed space into a
Hausdorff, σ-compact boundaryless manifold modelled on `E`, with the same centre `f 0 = g 0` and
derivatives at `0` of the same orientation in the chart at the centre. Tau Ceti's
`TauCeti.SmoothEmbedding.exists_diffeotopy_eqOn_of_det_chartAt_mul_pos` gives a compactly
supported diffeotopy `Φ` of `M` with `Φ.final ∘ f = g` on a compact `A ⊆ E`. Here `Φ`
moreover fixes the centre at every time
(`TauCeti.SmoothEmbedding.exists_diffeotopy_forall_apply_eq_self_eqOn_of_det_chartAt_mul_pos`).

The proof follows that of Tau Ceti's theorem, with the isotopy extension at every time
(`TauCeti.SmoothIsotopy.exists_diffeotopy_forall_apply_eq`) in place of the one at the final
time: the isotopy from `f` to `g` given by
`TauCeti.SmoothEmbedding.exists_smoothIsotopy_of_det_chartAt_mul_pos` fixes the centre, and it is
extended on the compact set `insert 0 A`.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 8, §1 (isotopy
  extension) and §3 (isotopy of discs).
* [R. Palais, *Extending diffeomorphisms*][Palais1960].
-/

public section

open Set Manifold
open scoped ContDiff

namespace TauCeti.SmoothEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- **The ambient disc theorem with the centre fixed.** Let `f` and `g` be smooth embeddings of
`E` into a Hausdorff, σ-compact boundaryless manifold `M` modelled on `E`, with `f 0 = g 0`, whose
derivatives at `0` read in the chart at `f 0` have determinants of positive product, and let
`A ⊆ E` be compact. Then there is a smooth diffeotopy `Φ` of `M` fixing every point outside a
compact set `K` and fixing `f 0` at every time, with `Φ.final ∘ f = g` on `A`. -/
theorem exists_diffeotopy_forall_apply_eq_self_eqOn_of_det_chartAt_mul_pos
    (f g : SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ E M) (hcentre : f 0 = g 0)
    (hdet : 0 < (fderiv ℝ (chartAt E (f 0) ∘ f) 0).det *
      (fderiv ℝ (chartAt E (f 0) ∘ g) 0).det) {A : Set E} (hA : IsCompact A) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, E) ∞ M, ∃ K : Set M, IsCompact K ∧ (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
      (∀ t, Φ (t, f 0) = f 0) ∧ EqOn (Φ.final ∘ f) g A := by
  obtain ⟨G, hG⟩ := exists_smoothIsotopy_of_det_chartAt_mul_pos f g hcentre hdet
  obtain ⟨Φ, K, hK, hΦK, hΦ⟩ := G.exists_diffeotopy_forall_apply_eq (hA.insert 0)
  refine ⟨Φ, K, hK, hΦK, fun t ↦ (hΦ t 0 (mem_insert _ _)).trans (hG t), fun x hx ↦ ?_⟩
  simpa [Diffeotopy.final_apply, SmoothIsotopy.apply_one] using hΦ 1 x (mem_insert_of_mem _ hx)

end TauCeti.SmoothEmbedding
