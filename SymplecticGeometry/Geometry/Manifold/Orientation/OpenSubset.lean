/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Orientation.Pullback
import SymplecticGeometry.Topology.VectorBundle.Orientation.Dense

/-!
# Extending an orientation from a dense open subset

## Main results

* `TauCeti.Manifold.Orientation.exists_restrict_eq_of_dense`: if `U` is dense and every point has
  arbitrarily small open neighbourhoods `V` with `V ∩ U` preconnected, every orientation of `U`
  is the restriction of an orientation of `M`. Its tangent orientations, carried to `M`, extend
  to an orientation of the tangent bundle by
  `TauCeti.VectorBundleOrientation.exists_forall_eq_of_dense`; their local constancy comes from
  Tau Ceti's `IsLocalDiffeomorphAt.eventually_mapOrientation_eq`, as in the proof of Tau Ceti's
  `TauCeti.Manifold.Orientation.glue`.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], second edition, Graduate Texts in
  Mathematics 218, Springer (2013), Chapter 15 (orientations of open submanifolds).
-/

public section

open TopologicalSpace
open scoped Topology

namespace TauCeti.Manifold.Orientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {ι : Type*} [Fintype ι]

/-- **Extending an orientation from a dense open subset.** Let `U` be a dense open subset of `M`
such that every point `x` has arbitrarily small open neighbourhoods `V` with `V ∩ U`
preconnected, as the interior of a manifold with boundary or corners has
(`ModelWithCorners.exists_isOpen_isPreconnected_inter_interior`). Then every orientation of `U`
is the restriction of an orientation of `M`. -/
theorem exists_restrict_eq_of_dense {U : Opens M} (hU : Dense (U : Set M))
    (hloc : ∀ x, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V ∩ (U : Set M)))
    (o' : Orientation I U ι) : ∃ o : Orientation I M ι, o.restrict U = o' := by
  classical
  -- An orientation of `E`, used off `U`, where its value plays no role.
  let ω : _root_.Orientation ℝ E ι :=
    ((Module.finBasisOfFinrankEq ℝ E o'.card_eq.symm).reindex (Fintype.equivFin ι).symm).orientation
  -- The tangent orientations of `o'`, carried to `M` along the inclusion.
  let τ : ∀ x : M, _root_.Orientation ℝ (TangentSpace I x) ι := fun x ↦
    if hx : x ∈ U then
      _root_.Orientation.map ι (tangentSpaceOpenEquiv (I := I) ⟨x, hx⟩).toLinearEquiv
        (o'.orientationAt ⟨x, hx⟩)
    else ω
  have hτ : ∀ z : U, τ z = _root_.Orientation.map ι (tangentSpaceOpenEquiv (I := I) z).toLinearEquiv
      (o'.orientationAt z) := fun z ↦ by simp only [τ, z.property, ↓reduceDIte]
  obtain ⟨σ, hσ⟩ := TauCeti.VectorBundleOrientation.exists_forall_eq_of_dense o'.card_eq hU hloc
    τ fun x hx ↦ by
      have h := (isLocalDiffeomorph_subtype_val (I := I) (n := 1) (U := U) ⟨x, hx⟩)
        |>.eventually_mapOrientation_eq o' τ (.of_forall fun z ↦
          ⟨tangentSpaceOpenEquiv (I := I) z, (mfderiv_subtype_val z).symm, (hτ z).symm⟩)
      exact h.mono fun y hy _ ↦ hy
  refine ⟨ofVectorBundleOrientation ω o'.card_eq σ, (eq_restrict_iff.2 fun z ↦ ?_).symm⟩
  refine (isOrientationPreservingAt_iff_of_coe_eq _ _ _ z (tangentSpaceOpenEquiv (I := I) z)
    (mfderiv_subtype_val z).symm).2 ?_
  rw [orientationAt_ofVectorBundleOrientation, hσ z z.property, hτ]

end TauCeti.Manifold.Orientation

end
