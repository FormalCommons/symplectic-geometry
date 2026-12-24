/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ComplexTangentBundle
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
public import TauCeti.Topology.VectorBundle.Complex.Orientation
import SymplecticGeometry.LinearAlgebra.ComplexStructure.Orientation

/-!
# The orientation of a manifold given by a complex structure on its tangent bundle

A continuous complex structure `J` on the tangent bundle of a manifold `M` (Tau Ceti's
`TauCeti.Bundle.ContinuousComplexStructure`) orients each tangent space by its complex
orientation `J.orientation`, and so orients `M`
(`TauCeti.Manifold.Orientation.ofVectorBundleOrientation`).

* `TauCeti.Bundle.ContinuousComplexStructure.tangentOrientation`: that orientation of `M`, with
  `TauCeti.Bundle.ContinuousComplexStructure.tangentOrientation_def`;
* `TauCeti.Bundle.ContinuousComplexStructure.toVectorBundleOrientation_tangentOrientation`: its
  tangent orientations are those of `J.orientation`;
* `TauCeti.SmoothAlmostComplexStructure.orientation_eq_tangentOrientation`: for a smooth almost
  complex structure, Tau Ceti's `TauCeti.SmoothAlmostComplexStructure.orientation` is this
  orientation of the underlying continuous structure; on tangent bundle orientations this is
  Tau Ceti's `TauCeti.SmoothAlmostComplexStructure.toVectorBundleOrientation_orientation`.
* `TauCeti.SmoothAlmostComplexStructure.orientation_ofComplexManifold_eq`: on a complex manifold
  of complex dimension `r + 1`, the complex orientation of its almost complex structure is the
  canonical orientation `SymplecticGeometry.complexManifoldOrientationOfFinrank`.
* `SymplecticGeometry.orientation_eq_orientationAt_complexCurveOrientation`: on a complex curve,
  a real tangent frame `(e, J e)`, for its almost complex structure `J`, induces the orientation
  `SymplecticGeometry.complexCurveOrientation`. This is Tau Ceti's
  `SmoothAlmostComplexStructure.orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold`
  for any model `E` of complex dimension one, written with `complexCurveOrientation`.

## Proof

Tau Ceti's `TauCeti.SmoothAlmostComplexStructure.orientation` is defined by the same term as
`tangentOrientation`, but its body is not exposed to other modules, so
`TauCeti.SmoothAlmostComplexStructure.orientation_eq_tangentOrientation` compares the two
orientations at each point, adapting the proof of Tau Ceti's
`TauCeti.SmoothAlmostComplexStructure.orientationAt_orientation`.
`TauCeti.SmoothAlmostComplexStructure.orientation_ofComplexManifold_eq` reindexes Tau Ceti's
`TauCeti.SmoothAlmostComplexStructure.orientation_ofComplexManifold`.
-/

public section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti.Bundle.ContinuousComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  (J : ContinuousComplexStructure E (TangentSpace I : M → Type _)) {k : ℕ}

/-- **The orientation of a manifold given by a complex structure on its tangent bundle.** A
continuous complex structure `J` on the tangent bundle of `M`, with `finrank ℝ E = k`, orients
`M`: this is the orientation of `M` whose tangent orientation at each point is the complex
orientation `J.orientation hk` of the tangent space there. -/
noncomputable def tangentOrientation (hk : finrank ℝ E = k) : Manifold.Orientation I M (Fin k) :=
  Manifold.Orientation.ofVectorBundleOrientation (finBasisOfFinrankEq ℝ E hk).orientation
    ((Fintype.card_fin k).trans hk.symm) (J.orientation hk)

theorem tangentOrientation_def (hk : finrank ℝ E = k) :
    J.tangentOrientation hk =
      Manifold.Orientation.ofVectorBundleOrientation (finBasisOfFinrankEq ℝ E hk).orientation
        ((Fintype.card_fin k).trans hk.symm) (J.orientation hk) :=
  (rfl)

/-- The tangent bundle orientation of `J.tangentOrientation hk` is the complex orientation
`J.orientation hk`. -/
@[simp]
theorem toVectorBundleOrientation_tangentOrientation (hk : finrank ℝ E = k) :
    (J.tangentOrientation hk).toVectorBundleOrientation = J.orientation hk := by
  rw [tangentOrientation_def,
    Manifold.Orientation.toVectorBundleOrientation_ofVectorBundleOrientation]

end TauCeti.Bundle.ContinuousComplexStructure

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- For a smooth almost complex structure `J` on `M`, Tau Ceti's complex orientation
`J.orientation hk` is `tangentOrientation` of `J` seen as a continuous complex structure on the
tangent bundle. -/
theorem orientation_eq_tangentOrientation (J : SmoothAlmostComplexStructure I M) {k : ℕ}
    (hk : finrank ℝ E = k) :
    J.orientation hk = (J.toContMDiff 0).toContinuousComplexStructure.tangentOrientation hk := by
  rw [Bundle.ContinuousComplexStructure.tangentOrientation_def,
    ← toVectorBundleOrientation_orientation J hk 0,
    Manifold.Orientation.ofVectorBundleOrientation_toVectorBundleOrientation]

section ComplexManifold

open scoped ComplexManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- On a complex manifold of complex dimension `r + 1`, the complex orientation of its almost
complex structure, indexed by `Fin (2 * r + 1 + 1)`, is the canonical orientation
`SymplecticGeometry.complexManifoldOrientationOfFinrank`. -/
theorem orientation_ofComplexManifold_eq {r : ℕ} (hE : finrank ℂ E = r + 1)
    (hk : finrank ℝ E = 2 * r + 1 + 1) :
    (ofComplexManifold E M).orientation hk =
      SymplecticGeometry.complexManifoldOrientationOfFinrank E M hE := by
  refine Manifold.Orientation.ext fun x ↦ ?_
  have h₀ := congrArg (·.orientationAt x) (orientation_ofComplexManifold (E := E) (M := M))
  simp only [orientationAt_orientation,
    orientationAt_complexManifoldOrientation_eq_complexOrientation] at h₀
  rw [orientationAt_orientation,
    SymplecticGeometry.orientationAt_complexManifoldOrientationOfFinrank]
  have h₁ :=
    (AlmostComplexStructure.orientation_eq_reindex _ (finrank_real_of_complex E)).symm.trans h₀
  exact (AlmostComplexStructure.orientation_eq_reindex _ hk).trans <|
    (Orientation.reindex_finCongr_reindex_finCongr (finrank_real_of_complex E)
      (by rw [hE]; ring) _).symm.trans (congrArg _ h₁)

end ComplexManifold

end TauCeti.SmoothAlmostComplexStructure

namespace SymplecticGeometry

open TauCeti
open scoped ComplexManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **A complex curve is oriented by its complex frames.** On a complex curve `M`, with
`finrank ℂ E = 1`, a real frame `(b 0, b 1)` of the tangent plane at `c` with
`b 1 = J (b 0)`, for the almost complex structure `J` of `M`, induces the orientation
`complexCurveOrientation` at `c`. -/
theorem orientation_eq_orientationAt_complexCurveOrientation (h : finrank ℂ E = 1) (c : M)
    (b : Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) c))
    (hb : b 1 = SmoothAlmostComplexStructure.ofComplexManifold E M c (b 0)) :
    b.orientation = (complexCurveOrientation E M h).orientationAt c := by
  rw [orientationAt_complexCurveOrientation]
  -- The tangent plane `TangentSpace 𝓘(ℝ, E) c` is `E` itself, with its complex structure.
  let b' : Basis (Fin 2) ℝ E := b
  exact b'.orientation_eq_complexOrientation_of_apply_one_eq_I_smul h
    (hb.trans (SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace c (b 0)))

end SymplecticGeometry

end
