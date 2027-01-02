/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import SymplecticGeometry.Geometry.Manifold.Boundary.HalfSpaceChart

/-!
# The inclusion of a regular sublevel is a smooth embedding

For a regular value `a` of a `C^m` function `f`, `1 ≤ m`, on a boundaryless manifold `M` of
dimension `n + 1`, the sublevel `{f ≤ a}` with Tau Ceti's atlas
`TauCeti.scalarRegularSublevelChartedSpace` is a manifold with boundary, and this file shows that
its inclusion into `M` is a smooth embedding
(`TauCeti.isSmoothEmbedding_subtypeVal_scalarRegularSublevel`). It is the case of Tau Ceti's
half-space-chart atlases treated in `SymplecticGeometry.Geometry.Manifold.Boundary.HalfSpaceChart`.

The inclusion bundled as a `TauCeti.SmoothEmbedding` is
`TauCeti.scalarRegularSublevelEmbedding`. Since the differential of the inclusion is invertible at
every point of the sublevel, also on the level `f⁻¹(a)`
(`TauCeti.isInvertible_mfderiv_subtypeVal_scalarRegularSublevel`), its tangent range is the whole
tangent space of `M` (`TauCeti.tangentRange_scalarRegularSublevelEmbedding`).

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Springer GTM 218 (2013),
  Proposition 5.47 (regular sublevel sets are regular domains) and Theorem 5.51.
-/

public section

open Module Set Topology OpenPartialHomeomorph
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] {m : ℕ∞ω} [IsManifold I m M] {n : ℕ}

/-- **The inclusion of a regular sublevel is a smooth embedding.** For a regular value `a` of a
`C^m` function `f`, `1 ≤ m`, on a boundaryless manifold of dimension `n + 1`, the inclusion of the
sublevel `{f ≤ a}`, with Tau Ceti's atlas `TauCeti.scalarRegularSublevelChartedSpace`, into `M` is
a `C^m` smooth embedding. -/
theorem isSmoothEmbedding_subtypeVal_scalarRegularSublevel {f : M → ℝ} {a : ℝ}
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1) (hm : 1 ≤ m)
    (hf : ContMDiff I 𝓘(ℝ) m f) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
    Manifold.IsSmoothEmbedding (𝓡∂ (n + 1)) I m (Subtype.val : {x | f x ≤ a} → M) :=
  letI := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
  isSmoothEmbedding_subtypeVal_of_forall_mem_atlas_halfSpaceChart hn
    (forall_mem_atlas_scalarRegularSublevel hreg hn hm hf)

/-- The inclusion of the regular sublevel `{f ≤ a}`, with Tau Ceti's atlas
`TauCeti.scalarRegularSublevelChartedSpace`, into `M`, as a bundled `C^m` smooth embedding. -/
noncomputable def scalarRegularSublevelEmbedding {f : M → ℝ} {a : ℝ}
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1) (hm : 1 ≤ m)
    (hf : ContMDiff I 𝓘(ℝ) m f) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
    SmoothEmbedding (𝓡∂ (n + 1)) I m {x | f x ≤ a} M :=
  letI := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
  .ofIsSmoothEmbedding Subtype.val
    (isSmoothEmbedding_subtypeVal_scalarRegularSublevel hreg hn hm hf)

@[simp]
theorem coe_scalarRegularSublevelEmbedding {f : M → ℝ} {a : ℝ}
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1) (hm : 1 ≤ m)
    (hf : ContMDiff I 𝓘(ℝ) m f) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
    ⇑(scalarRegularSublevelEmbedding hreg hn hm hf) = Subtype.val :=
  letI := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
  SmoothEmbedding.coe_ofIsSmoothEmbedding _ _

/-- At every point `x` of the regular sublevel `{f ≤ a}`, also on the level `f⁻¹(a)`, the
tangent range of its inclusion is the whole tangent space of `M`. -/
@[simp]
theorem tangentRange_scalarRegularSublevelEmbedding {f : M → ℝ} {a : ℝ}
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1) (hm : 1 ≤ m)
    (hf : ContMDiff I 𝓘(ℝ) m f) (x : {x | f x ≤ a}) (hm₀ : m ≠ 0) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
    (scalarRegularSublevelEmbedding hreg hn hm hf).isImmersion.tangentRange x hm₀ = ⊤ := by
  let := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
  have : IsManifold I 1 M := IsManifold.of_le hm
  rw [Manifold.IsImmersion.tangentRange_def, coe_scalarRegularSublevelEmbedding,
    LinearMap.range_eq_top]
  exact (isInvertible_mfderiv_subtypeVal_scalarRegularSublevel (hf.of_le hm) hreg hn x).surjective

end TauCeti

end
