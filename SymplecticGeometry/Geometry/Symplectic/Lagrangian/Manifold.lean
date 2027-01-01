/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Manifold
import TauCeti.Geometry.Symplectic.Lagrangian.Presymplectic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Dual
import SymplecticGeometry.Geometry.Manifold.Immersion.Basic
import SymplecticGeometry.LinearAlgebra.Symplectic.Subspace

/-!
# Isotropic maps and Lagrangian immersions

This file adds to Tau Ceti's `TauCeti/Geometry/Symplectic/Lagrangian/Manifold.lean`, which
defines isotropic maps (`TauCeti.SmoothTwoForm.IsNondegenerate.IsIsotropicMap`) and Lagrangian
immersions (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianImmersion`). The tangent images
`W = df_x(T_x N)` of an isotropic map are their own radicals, so the pulled-back form `f^* σ`
vanishes and each of its kernels is the whole tangent space of `N`.
From an empty source, the immersion and isotropy conditions hold vacuously, so only the
dimension count `2 * dim N = dim M` is left. Into a zero-dimensional target, every map is
Lagrangian, since the zero subspace of a zero space is Lagrangian.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.isLagrangianImmersion_iff_of_isEmpty`: a map from an
  empty manifold is a Lagrangian immersion exactly when the source has half the dimension of
  the target.
* `TauCeti.SmoothTwoForm.IsNondegenerate.isLagrangianMap_of_subsingleton`: every map into a
  zero-dimensional manifold is a Lagrangian map.
* `TauCeti.SmoothTwoForm.IsNondegenerate.IsIsotropicMap.range_mfderiv_le_orthogonal`:
  `W ≤ W^ω` for the tangent images `W` of an isotropic map.
* `TauCeti.SmoothTwoForm.IsNondegenerate.IsIsotropicMap.range_mfderiv_inf_orthogonal`:
  `W ∩ W^ω = W` for the tangent images `W` of an isotropic map.
* `TauCeti.SmoothTwoForm.IsNondegenerate.IsIsotropicMap.ker_bilinFormAt_mpullback_eq_top`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.IsIsotropicMap.finrank_ker_bilinFormAt_mpullback`: the
  kernels of `f^* σ` are the tangent spaces of `N`, of dimension `dim N`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §3.4
-/

public section

open Module Manifold
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {f : N → M}

/-- A map from an empty manifold `N` is a Lagrangian immersion exactly when the model space of
`N` has half the dimension of that of `M`. -/
theorem isLagrangianImmersion_iff_of_isEmpty [IsEmpty N] :
    hσ.IsLagrangianImmersion J f ↔ 2 * finrank ℝ E' = finrank ℝ E :=
  ⟨fun h ↦ h.two_mul_finrank, fun h ↦
    ⟨IsImmersion.of_isEmpty J I ∞ f, isIsotropicMap_iff_forall.2 isEmptyElim, h⟩⟩

omit [FiniteDimensional ℝ E] in
/-- **Maps into a zero-dimensional manifold.** When the model space of `M` is zero, every map
`f : N → M` is a Lagrangian map: each tangent space of `M` is zero, and its zero subspace is
Lagrangian. -/
theorem isLagrangianMap_of_subsingleton [Subsingleton E] (f : N → M) :
    hσ.IsLagrangianMap J f := isLagrangianMap_iff_forall.mpr fun x ↦ by
  rw [Subsingleton.elim (LinearMap.range _) ⊥]
  exact SymplecticForm.isLagrangian_bot_iff.mpr inferInstance

omit [FiniteDimensional ℝ E] in
/-- The tangent images `W = df_x(T_x N)` of an isotropic map lie in their symplectic
orthogonals: `W ≤ W^ω` for `ω = σ_{f x}`. -/
theorem IsIsotropicMap.range_mfderiv_le_orthogonal (h : hσ.IsIsotropicMap J f) (x : N) :
    (mfderiv J I f x).range ≤ (hσ.symplecticFormAt (f x)).orthogonal (mfderiv J I f x).range :=
  SymplecticForm.isIsotropic_iff_le.1 (isIsotropicMap_iff_forall.1 h x)

omit [FiniteDimensional ℝ E] in
/-- The tangent images `W = df_x(T_x N)` of an isotropic map are their own radicals:
`W ∩ W^ω = W` for `ω = σ_{f x}`. -/
theorem IsIsotropicMap.range_mfderiv_inf_orthogonal (h : hσ.IsIsotropicMap J f) (x : N) :
    (mfderiv J I f x).range ⊓ (hσ.symplecticFormAt (f x)).orthogonal (mfderiv J I f x).range =
      (mfderiv J I f x).range :=
  inf_eq_left.2 (h.range_mfderiv_le_orthogonal x)

omit [FiniteDimensional ℝ E] in
/-- The pulled-back form `f^* σ` of a smooth isotropic map vanishes, so each of its kernels is
the whole tangent space. -/
theorem IsIsotropicMap.ker_bilinFormAt_mpullback_eq_top [IsManifold J ∞ N]
    (h : hσ.IsIsotropicMap J f) (hf : ContMDiff J I ∞ f) (x : N) :
    LinearMap.ker ((SmoothForm.mpullback f hf σ).bilinFormAt x) = ⊤ := by
  rw [hσ.ker_bilinFormAt_mpullback_eq_comap_orthogonal hf, LinearMap.range_le_iff_comap.1
    (h.range_mfderiv_le_orthogonal x)]

omit [FiniteDimensional ℝ E] in
/-- The kernels of the pulled-back form `f^* σ` of a smooth isotropic map have dimension
`dim N`. -/
theorem IsIsotropicMap.finrank_ker_bilinFormAt_mpullback [IsManifold J ∞ N]
    (h : hσ.IsIsotropicMap J f) (hf : ContMDiff J I ∞ f) (x : N) :
    finrank ℝ (LinearMap.ker ((SmoothForm.mpullback f hf σ).bilinFormAt x)) = finrank ℝ E' := by
  rw [h.ker_bilinFormAt_mpullback_eq_top hf, finrank_top, finrank_tangentSpace]

end TauCeti.SmoothTwoForm.IsNondegenerate

end
