/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.RelativeFundamentalClass

/-!
# The relative fundamental class is determined at one interior point

Take an oriented manifold `M`, openly embedded by `ι : M → X` in a compact Hausdorff `X`, with
`X ∖ ι(M)` the image of a collared map, so that Tau Ceti's
`TauCeti.HomologicalOrientation.fundamentalClassRel` is defined. If `M` is preconnected, a class
of `Hₙ(X, X ∖ ι(M); ℤ)` whose local image at a single interior point is the local orientation
there is the relative fundamental class: the local images of its difference with the relative
fundamental class vanish at that point, hence at every point of `M` by
`TauCeti.localHomologyRestriction_eq_zero_of_isPreconnected_of_isOpenEmbedding`.

## Main results

* `TauCeti.HomologicalOrientation.eq_fundamentalClassRel_of_localHomologyRestriction_eq`: on a
  preconnected interior, a class with the local orientation at one interior point is the relative
  fundamental class.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.3, Lemma 3.27 and its proof: for
  compact `A`, a class of `Hₙ(M, M ∖ A)` is determined by its images at the points of `A`.
-/

public section

open CategoryTheory Set Topology Module

namespace TauCeti

namespace HomologicalOrientation

variable {X M : Type} {N : Type*} [TopologicalSpace X] [TopologicalSpace N] {ι : M → X}
  {f : N → X} [TopologicalSpace M] [T2Space X] [CompactSpace X] [T2Space M] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}
  (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n) (hι : IsOpenEmbedding ι)
  (hιf : range ι = (range f)ᶜ) (hf : IsCollared f)

/-- **The relative fundamental class is determined at one interior point.** Let `ι : M → X` be an
open embedding of a preconnected oriented `n`-manifold `M` into a compact Hausdorff space `X` whose
complement `∂X = X ∖ ι(M)` is the image of a collared map. A class of `Hₙ(X, ∂X; ℤ)` whose image
in the local homology at one interior point `ι x₀` is the local orientation `o x₀` is the relative
fundamental class.

Hatcher's uniqueness statement (Section 3.3, Lemma 3.27) compares the local images at every point;
here one point suffices, because `M` is preconnected and the local images of the difference of the
two classes vanish on an open and closed set. -/
theorem eq_fundamentalClassRel_of_localHomologyRestriction_eq [PreconnectedSpace M]
    {γ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) (range ι) n}
    (x₀ : M) (hγ : localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
      (singleton_subset_iff.2 (mem_range_self x₀)) n γ =
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hι x₀ n).hom
          (o x₀).val) :
    γ = o.fundamentalClassRel hn hι hιf hf := by
  refine o.eq_fundamentalClassRel hn hι hιf hf fun x ↦ ?_
  -- The difference of `γ` and the relative fundamental class vanishes at `ι x₀`, so everywhere.
  have h := localHomologyRestriction_eq_zero_of_isPreconnected_of_isOpenEmbedding (E := E)
    (ModuleCat.of ℤ (ULift.{0} ℤ)) hι isOpen_univ isPreconnected_univ subset_rfl
    (image_univ.subset) (θ := γ - o.fundamentalClassRel hn hι hιf hf) (mem_univ x₀) (mem_univ x)
    (by rw [map_sub, hγ, o.localHomologyRestriction_fundamentalClassRel, sub_self])
  rwa [map_sub, o.localHomologyRestriction_fundamentalClassRel, sub_eq_zero] at h

end HomologicalOrientation

end TauCeti
