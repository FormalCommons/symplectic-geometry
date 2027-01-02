/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Submanifold
public import SymplecticGeometry.Geometry.Manifold.RegularValue.SublevelEmbedding

/-!
# Almost complex structures restricted to regular sublevels

Let `M` be a boundaryless manifold modelled on a real space `E` of dimension `n + 1`, let
`f : M → ℝ` be smooth with regular value `a`, and give the sublevel `{x | f x ≤ a}` Tau Ceti's
atlas `TauCeti.scalarRegularSublevelChartedSpace`, modelled on `EuclideanHalfSpace (n + 1)`.
Its inclusion into `M` is a smooth embedding
(`TauCeti.isSmoothEmbedding_subtypeVal_scalarRegularSublevel`) with invertible differential at
every point, also on the level `f⁻¹(a)`
(`TauCeti.isInvertible_mfderiv_subtypeVal_scalarRegularSublevel`).
So every tangent space of `M` along the sublevel is the image of a tangent space of the sublevel,
and a smooth almost complex structure `J` on `M` preserves these images. The restriction of
`J` to a smooth embedding with invariant tangent images, `SmoothAlmostComplexStructure.restrict`
(`AlmostComplex/Submanifold.lean`), then gives a smooth almost complex structure
`J.restrictScalarRegularSublevel hreg hn hf` on the sublevel, a manifold with boundary. At `x` it
is `(dι_x)⁻¹ ∘ J_x ∘ dι_x` for the inclusion `ι`.

## Main declarations

* `TauCeti.SmoothAlmostComplexStructure.restrictScalarRegularSublevel`: the restriction of `J` to
  the regular sublevel.
* `TauCeti.SmoothAlmostComplexStructure.mfderiv_restrictScalarRegularSublevel_apply` and
  `TauCeti.SmoothAlmostComplexStructure.eq_restrictScalarRegularSublevel_iff`: the differential of
  the inclusion carries the restriction to `J`, and the restriction is the only almost complex
  structure on the sublevel with this property.
* `TauCeti.SmoothAlmostComplexStructure.nijenhuis_restrictScalarRegularSublevel_eq_zero`: if the
  Nijenhuis tensor of `J` vanishes, so does that of its restriction.
* `TauCeti.SmoothAlmostComplexStructure.nijenhuis_restrictScalarRegularSublevel_ofComplexManifold`:
  for the almost complex structure of a complex manifold, whose Nijenhuis tensor vanishes by Tau
  Ceti's `TauCeti.SmoothAlmostComplexStructure.nijenhuis_ofComplexManifold`, the Nijenhuis tensor
  of the restriction vanishes.

Integrability in the sense of `TauCeti.SmoothAlmostComplexStructure.IsIntegrable` asks for charts
onto open subsets of the model space, which points of the level `f⁻¹(a)` do not have; so on the
sublevel the vanishing of the Nijenhuis tensor is what is stated.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 2.1
* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Springer GTM 218 (2013),
  Proposition 5.47 (regular sublevel sets are regular domains)
-/

public section

open Module Set
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.SmoothAlmostComplexStructure

section Sublevel

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {f : M → ℝ} {a : ℝ}

/-- The inclusion of the regular sublevel `{x | f x ≤ a}` into `M`, as a bundled smooth embedding
for Tau Ceti's atlas of the sublevel. -/
private def sublevelEmbedding (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
    SmoothEmbedding (𝓡∂ (n + 1)) I ∞ {x | f x ≤ a} M :=
  letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
  .ofIsSmoothEmbedding Subtype.val
    (isSmoothEmbedding_subtypeVal_scalarRegularSublevel hreg hn (by simp) hf)

private theorem coe_sublevelEmbedding (hreg : IsRegularValue I 𝓘(ℝ) f a)
    (hn : finrank ℝ E = n + 1) (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
    ⇑(sublevelEmbedding hreg hn hf) = Subtype.val :=
  letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
  SmoothEmbedding.coe_ofIsSmoothEmbedding _ _

/-- Every tangent vector of `M` at a point of the regular sublevel is the image of a tangent vector
of the sublevel, so every almost complex structure preserves the tangent images. -/
private theorem mapsTo_tangentRange_sublevelEmbedding (J : SmoothAlmostComplexStructure I M)
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1) (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
    ∀ x, MapsTo (J (sublevelEmbedding hreg hn hf x))
      ((sublevelEmbedding hreg hn hf).isImmersion.tangentRange x (by simp))
      ((sublevelEmbedding hreg hn hf).isImmersion.tangentRange x (by simp)) := by
  let := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
  intro x v _
  refine (Manifold.IsImmersion.mem_tangentRange_iff _ _ _ _).2 ?_
  rw [coe_sublevelEmbedding]
  exact (isInvertible_mfderiv_subtypeVal_scalarRegularSublevel (hf.of_le (by simp)) hreg hn
    x).surjective _

/-- The structure induced by `J`, a smooth almost complex structure on `M`, on the regular sublevel
`{x | f x ≤ a}` with Tau Ceti's atlas, a manifold with boundary: at `x` it is
`(dι_x)⁻¹ ∘ J_x ∘ dι_x`, where `ι` is the inclusion, whose differential is invertible at every
point of the sublevel. -/
def restrictScalarRegularSublevel (J : SmoothAlmostComplexStructure I M)
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1) (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn (by simp) hf
    SmoothAlmostComplexStructure (𝓡∂ (n + 1)) {x | f x ≤ a} :=
  letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
  haveI := isManifold_scalarRegularSublevel hreg hn (by simp) hf
  J.restrict (sublevelEmbedding hreg hn hf) (mapsTo_tangentRange_sublevelEmbedding J hreg hn hf)

variable (J : SmoothAlmostComplexStructure I M) (hreg : IsRegularValue I 𝓘(ℝ) f a)
  (hn : finrank ℝ E = n + 1) (hf : ContMDiff I 𝓘(ℝ) ∞ f)

/-- The differential of the inclusion carries the restriction of `J` to the regular sublevel to
`J`: `dι_x (J|_W x v) = J_x (dι_x v)`. -/
theorem mfderiv_restrictScalarRegularSublevel_apply :
    letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn (by simp) hf
    ∀ (x : {x | f x ≤ a}) (v : TangentSpace (𝓡∂ (n + 1)) x),
      mfderiv (𝓡∂ (n + 1)) I Subtype.val x (J.restrictScalarRegularSublevel hreg hn hf x v) =
        J x (mfderiv (𝓡∂ (n + 1)) I Subtype.val x v) := by
  let := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn (by simp) hf
  intro x v
  have h := mfderiv_restrict_apply (mapsTo_tangentRange_sublevelEmbedding J hreg hn hf) x v
  rwa [coe_sublevelEmbedding] at h

/-- The restriction of `J` to the regular sublevel is the only almost complex structure on the
sublevel for which every differential of the inclusion is complex linear into `J`. -/
theorem eq_restrictScalarRegularSublevel_iff :
    letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn (by simp) hf
    ∀ K : SmoothAlmostComplexStructure (𝓡∂ (n + 1)) {x | f x ≤ a},
      K = J.restrictScalarRegularSublevel hreg hn hf ↔
        ∀ (x : {x | f x ≤ a}) (v : TangentSpace (𝓡∂ (n + 1)) x),
          mfderiv (𝓡∂ (n + 1)) I Subtype.val x (K x v) =
            J x (mfderiv (𝓡∂ (n + 1)) I Subtype.val x v) := by
  let := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn (by simp) hf
  intro K
  have h := eq_restrict_iff (K := K) (mapsTo_tangentRange_sublevelEmbedding J hreg hn hf)
  rwa [coe_sublevelEmbedding] at h

/-- If the Nijenhuis tensor of `J` vanishes, so does that of its restriction to the regular
sublevel. -/
theorem nijenhuis_restrictScalarRegularSublevel_eq_zero (h : J.nijenhuis = 0) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn (by simp) hf
    (J.restrictScalarRegularSublevel hreg hn hf).nijenhuis = 0 :=
  letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
  haveI := isManifold_scalarRegularSublevel hreg hn (by simp) hf
  nijenhuis_restrict_eq_zero (mapsTo_tangentRange_sublevelEmbedding J hreg hn hf) h

end Sublevel

section ComplexManifold

open scoped TauCeti.ComplexManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {n : ℕ} {f : M → ℝ} {a : ℝ}

/-- **The complex structure of a complex manifold on a regular sublevel.** The restriction of the
almost complex structure of a complex manifold `M` to the regular sublevel `{x | f x ≤ a}` of a
smooth function, a manifold with boundary, has vanishing Nijenhuis tensor. -/
theorem nijenhuis_restrictScalarRegularSublevel_ofComplexManifold
    (hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn (by simp) hf
    ((ofComplexManifold E M).restrictScalarRegularSublevel hreg hn hf).nijenhuis = 0 :=
  nijenhuis_restrictScalarRegularSublevel_eq_zero _ hreg hn hf nijenhuis_ofComplexManifold

end ComplexManifold

end TauCeti.SmoothAlmostComplexStructure

end
