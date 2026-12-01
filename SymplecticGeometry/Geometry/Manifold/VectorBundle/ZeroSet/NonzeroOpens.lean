/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Norm
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.ZeroSet.Embedding

/-!
# The complement of the zero set of a transverse section

For a `C^m` section `s`, `m ≠ 0`, of a Riemannian vector bundle that is transverse to the zero
section, the open set `Bundle.nonzeroOpens` where `s` does not vanish is the complement of the
image of the inclusion `TauCeti.SmoothEmbedding.ofTransverseSection` of its zero set.

## Main results

* `Bundle.coe_nonzeroOpens_eq_compl_range_ofTransverseSection`.
-/

public section

open Bundle Function Module Set
open scoped ContDiff Manifold

variable {V G X F' E : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace G] {J : ModelWithCorners ℝ V G} [J.Boundaryless]
  [TopologicalSpace X] [ChartedSpace G X]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {E' : X → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ x, NormedAddCommGroup (E' x)]
  [∀ x, InnerProductSpace ℝ (E' x)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {m : ℕ∞ω} [IsManifold J m X] [ContMDiffVectorBundle m F' E' J]
  [IsContMDiffRiemannianBundle J m F' E'] {s : ∀ x, E' x}

namespace Bundle

/-- The open set where a transverse section of a Riemannian vector bundle does not vanish is the
complement of the image of the inclusion of its zero set. -/
theorem coe_nonzeroOpens_eq_compl_range_ofTransverseSection (hm : m ≠ 0)
    (hsm : ContMDiff J (J.prod 𝓘(ℝ, F')) m fun x ↦ TotalSpace.mk' F' x (s x))
    (hs : ∀ x, s x = 0 → Surjective (TauCeti.sectionLinearization (F := F') J _root_.id s x))
    (hE : finrank ℝ E + finrank ℝ F' = finrank ℝ V) :
    letI := SymplecticGeometry.transverseZeroSetChartedSpace hm hsm hs hE
    (nonzeroOpens hsm : Set X) =
      (range (TauCeti.SmoothEmbedding.ofTransverseSection hm hsm hs hE))ᶜ := by
  let := SymplecticGeometry.transverseZeroSetChartedSpace hm hsm hs hE
  rw [TauCeti.SmoothEmbedding.range_ofTransverseSection]
  ext x
  simp

end Bundle

end
