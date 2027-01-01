/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Contact.Isotropic

/-!
# Horizontal maps of half-dimensional manifolds are Legendrian

Let `M` be a `(2 k + 1)`-dimensional manifold with a contact form `α`. A smooth immersion
`f : L → M` of a manifold of dimension `k` that is horizontal for `ker α` is a Legendrian
immersion (`TauCeti.SmoothForm.IsContactForm.isLegendrianImmersion_of_isHorizontalMap`), and a
smooth embedding that is horizontal for `ker α` is a Legendrian embedding
(`TauCeti.SmoothForm.IsContactForm.isLegendrianEmbedding_of_isHorizontalMap`). The kernel of `α`
is a contact structure
(`TauCeti.SmoothForm.isContactForm_iff_isContactDistribution_kerDistribution`), and the model
spaces of `L` and `M` have the dimensions `k` and `2 k + 1` that Tau Ceti's
`TauCeti.IsLegendrianImmersion` asks for.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Chapters 1 and 2 (isotropic and Legendrian submanifolds).
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.SmoothForm.IsContactForm

variable {k : ℕ} {M L : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * k + 1))) M] [IsManifold (𝓡 (2 * k + 1)) ∞ M]
  [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin k)) L]
  {α : SmoothForm (𝓡 (2 * k + 1)) M ℝ 1} {f : L → M}

/-- **A horizontal immersion of a half-dimensional manifold is Legendrian.** Let `M` be a
`(2 k + 1)`-dimensional manifold with a contact form `α`, and `f : L → M` a smooth immersion
of a manifold of dimension `k`, horizontal for `ker α`. Then `f` is a Legendrian immersion for
`ker α`. -/
theorem isLegendrianImmersion_of_isHorizontalMap (hα : α.IsContactForm)
    (hf : Manifold.IsImmersion (𝓡 k) (𝓡 (2 * k + 1)) ∞ f)
    (hfα : IsHorizontalMap (𝓡 k) α.kerDistribution f) :
    IsLegendrianImmersion (𝓡 k) α.kerDistribution f :=
  ⟨isContactForm_iff_isContactDistribution_kerDistribution (n := 1) |>.1 hα, hf, hfα, by simp⟩

/-- **A horizontal embedding of a half-dimensional manifold is Legendrian.** Let `M` be a
`(2 k + 1)`-dimensional manifold with a contact form `α`, and `f : L → M` a smooth embedding
of a manifold of dimension `k`, horizontal for `ker α`. Then `f` is a Legendrian embedding for
`ker α`. -/
theorem isLegendrianEmbedding_of_isHorizontalMap (hα : α.IsContactForm)
    (hf : Manifold.IsSmoothEmbedding (𝓡 k) (𝓡 (2 * k + 1)) ∞ f)
    (hfα : IsHorizontalMap (𝓡 k) α.kerDistribution f) :
    IsLegendrianEmbedding (𝓡 k) α.kerDistribution f :=
  ⟨hα.isLegendrianImmersion_of_isHorizontalMap hf.isImmersion hfα, hf.isEmbedding⟩

end TauCeti.SmoothForm.IsContactForm

end
