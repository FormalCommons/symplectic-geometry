/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Contact.Isotropic

/-!
# Horizontal embeddings of half-dimensional manifolds are Legendrian

Let `M` be a `(2 k + 1)`-dimensional manifold with a contact form `α`. A smooth embedding
`f : L → M` of a nonempty manifold of dimension `k` that is horizontal for `ker α` is a Legendrian
embedding (`TauCeti.SmoothForm.IsContactForm.isLegendrianEmbedding_of_isHorizontalMap`): the
kernel of `α` is a contact structure
(`TauCeti.SmoothForm.isContactForm_iff_isContactDistribution_kerDistribution`), and `L` has the
largest dimension that Tau Ceti's bound `TauCeti.isLegendrianImmersion_iff_finrank_le` allows.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Chapters 1 and 2 (isotropic and Legendrian submanifolds and the bound on their
  dimension).
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.SmoothForm.IsContactForm

variable {k : ℕ} {M L : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * k + 1))) M] [IsManifold (𝓡 (2 * k + 1)) ∞ M]
  [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin k)) L] [IsManifold (𝓡 k) ∞ L]
  [Nonempty L]

/-- **A horizontal embedding of a half-dimensional manifold is Legendrian.** Let `M` be a
`(2 k + 1)`-dimensional manifold with a contact form `α`, and `f : L → M` a smooth embedding
of a nonempty manifold of dimension `k`, horizontal for `ker α`. Then `f` is a Legendrian
embedding for `ker α`. -/
theorem isLegendrianEmbedding_of_isHorizontalMap
    {α : SmoothForm (𝓡 (2 * k + 1)) M ℝ 1} (hα : α.IsContactForm) {f : L → M}
    (hf : Manifold.IsSmoothEmbedding (𝓡 k) (𝓡 (2 * k + 1)) ∞ f)
    (hfα : IsHorizontalMap (𝓡 k) α.kerDistribution f) :
    IsLegendrianEmbedding (𝓡 k) α.kerDistribution f := by
  refine (isLegendrianEmbedding_iff_of_isSmoothEmbedding hf).2 <|
    (isLegendrianImmersion_iff_finrank_le
      (isContactForm_iff_isContactDistribution_kerDistribution (n := 1) |>.1 hα) le_rfl
      hf.isImmersion hfα).2 ?_
  simp

end TauCeti.SmoothForm.IsContactForm

end
