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
Its inclusion into `M` is the smooth embedding `TauCeti.scalarRegularSublevelEmbedding`, whose
tangent range is the whole tangent space of `M` at every point, also on the level `f⁻¹(a)`
(`TauCeti.tangentRange_scalarRegularSublevelEmbedding`). So a smooth almost complex structure `J`
on `M` preserves these tangent ranges
(`TauCeti.SmoothAlmostComplexStructure.mapsTo_tangentRange_scalarRegularSublevelEmbedding`).
The restriction of `J` to a smooth embedding with invariant tangent images,
`SmoothAlmostComplexStructure.restrict` (`AlmostComplex/Submanifold.lean`), then gives a smooth
almost complex structure `J.restrictScalarRegularSublevel hreg hn hf` on the sublevel, a manifold
with boundary. At `x` it is `(dι_x)⁻¹ ∘ J_x ∘ dι_x` for the inclusion `ι`.

## Main declarations

* `TauCeti.SmoothAlmostComplexStructure.restrictScalarRegularSublevel`: the restriction of `J` to
  the regular sublevel.
* `TauCeti.SmoothAlmostComplexStructure.restrictScalarRegularSublevel_def`: it is
  `SmoothAlmostComplexStructure.restrict` along `TauCeti.scalarRegularSublevelEmbedding`, so the
  rest of the API of `AlmostComplex/Submanifold.lean` applies to it.
* `TauCeti.SmoothAlmostComplexStructure.isPseudoholomorphic_restrictScalarRegularSublevel`: the
  inclusion is pseudoholomorphic from the restriction to `J`.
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

/-- Every tangent vector of `M` at a point of the regular sublevel is the image of a tangent vector
of the sublevel, so every almost complex structure preserves the tangent images. -/
theorem mapsTo_tangentRange_scalarRegularSublevelEmbedding (J : SmoothAlmostComplexStructure I M)
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1) (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
    ∀ x, MapsTo (J (scalarRegularSublevelEmbedding hreg hn (by simp) hf x))
      ((scalarRegularSublevelEmbedding hreg hn (by simp) hf).isImmersion.tangentRange x (by simp))
      ((scalarRegularSublevelEmbedding hreg hn (by simp) hf).isImmersion.tangentRange x
        (by simp)) := by
  let := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
  intro x
  rw [tangentRange_scalarRegularSublevelEmbedding]
  exact fun _ _ ↦ Submodule.mem_top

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
  J.restrict (scalarRegularSublevelEmbedding hreg hn (by simp) hf)
    (mapsTo_tangentRange_scalarRegularSublevelEmbedding J hreg hn hf)

variable (J : SmoothAlmostComplexStructure I M) (hreg : IsRegularValue I 𝓘(ℝ) f a)
  (hn : finrank ℝ E = n + 1) (hf : ContMDiff I 𝓘(ℝ) ∞ f)

/-- The restriction of `J` to the regular sublevel is `SmoothAlmostComplexStructure.restrict` along
the inclusion `TauCeti.scalarRegularSublevelEmbedding`. -/
theorem restrictScalarRegularSublevel_def :
    letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn (by simp) hf
    J.restrictScalarRegularSublevel hreg hn hf =
      J.restrict (scalarRegularSublevelEmbedding hreg hn (by simp) hf)
        (mapsTo_tangentRange_scalarRegularSublevelEmbedding J hreg hn hf) :=
  (rfl)

/-- The inclusion of the regular sublevel is pseudoholomorphic from the restriction of `J` to `J`.
-/
theorem isPseudoholomorphic_restrictScalarRegularSublevel :
    letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn (by simp) hf
    IsPseudoholomorphic (J.restrictScalarRegularSublevel hreg hn hf) J
      (Subtype.val : {x | f x ≤ a} → M) := by
  let := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn (by simp) hf
  have h := isPseudoholomorphic_restrict
    (mapsTo_tangentRange_scalarRegularSublevelEmbedding J hreg hn hf)
  rwa [← restrictScalarRegularSublevel_def, coe_scalarRegularSublevelEmbedding] at h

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
  rw [restrictScalarRegularSublevel_def]
  have h := mfderiv_restrict_apply
    (mapsTo_tangentRange_scalarRegularSublevelEmbedding J hreg hn hf) x v
  rwa [coe_scalarRegularSublevelEmbedding] at h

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
  rw [restrictScalarRegularSublevel_def]
  have h := eq_restrict_iff (K := K)
    (mapsTo_tangentRange_scalarRegularSublevelEmbedding J hreg hn hf)
  rwa [coe_scalarRegularSublevelEmbedding] at h

/-- If the Nijenhuis tensor of `J` vanishes, so does that of its restriction to the regular
sublevel. -/
theorem nijenhuis_restrictScalarRegularSublevel_eq_zero (h : J.nijenhuis = 0) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn (by simp) hf
    (J.restrictScalarRegularSublevel hreg hn hf).nijenhuis = 0 := by
  let := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn (by simp) hf
  rw [restrictScalarRegularSublevel_def]
  exact nijenhuis_restrict_eq_zero _ h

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
