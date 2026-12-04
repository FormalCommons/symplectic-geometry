/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
public import TauCeti.LinearAlgebra.TotallyReal.Basic
import SymplecticGeometry.LinearAlgebra.TotallyReal.Basic

/-!
# Pulling back almost complex structures and tame forms along diffeomorphisms

For a smooth diffeomorphism `φ : M → N`, an almost complex structure `J` on `N` and one `K` on
`M`, the inverse `φ⁻¹` pulls `K` back to `J` exactly when `φ` pulls `J` back to `K`
(`TauCeti.SmoothAlmostComplexStructure.pullback_symm_eq_iff`). This complements Tau Ceti's
`pullback_refl` and `pullback_trans`, from which it follows; its special cases
`pullback_symm_pullback` and `pullback_pullback_symm` say that the two pull-backs undo each other.

Tau Ceti's `TauCeti.SmoothTwoForm.Tames.pullback`, `Invariant.pullback` and
`Compatible.pullback` carry tameness, invariance and compatibility of a two-form `σ` and an almost
complex structure `J` on `N` to `φ^* σ` and `φ^* J` on `M`. Pulling back along `φ⁻¹` gives the
converses, so each relation holds on `N` exactly when it holds for the pull-backs on `M`
(`TauCeti.SmoothTwoForm.tames_mpullback_iff`, `invariant_mpullback_iff`,
`compatible_mpullback_iff`). For the form alone, Tau Ceti's
`IsLocalDiffeomorph.isSymplectic_mpullback_iff` and `isNondegenerate_mpullback_iff` already give
the same along a diffeomorphism, which is a surjective local diffeomorphism. Tau Ceti's
`SmoothAlmostComplexStructure.tames_descend_iff` and its siblings in `AlmostComplex/Descent.lean`
do the same for an almost complex structure that descends along a surjective local
diffeomorphism.

Since `φ` is pseudoholomorphic from `φ^* J` to `J` (Tau Ceti's
`SmoothAlmostComplexStructure.isPseudoholomorphic_pullback`), and `φ⁻¹` from `J` to `φ^* J`
(`SmoothAlmostComplexStructure.isPseudoholomorphic_symm_pullback`), Tau
Ceti's chain rule `IsPseudoholomorphicAt.comp` shows that a map `u` into `M` is pseudoholomorphic
at a point for `φ^* J` exactly when `φ ∘ u` is for `J`
(`Diffeomorph.isPseudoholomorphicAt_diffeomorph_comp_iff`).

In the group `TauCeti.Diff I M ∞` of smooth self-diffeomorphisms, where `φ * ψ = ψ.trans φ`,
Tau Ceti's `pullback_refl` and `pullback_trans` become `pullback_one` and `pullback_mul`: pulling
back is a right action. The group form of `pullback_symm_eq_iff` is `pullback_inv_eq_iff`.

The differential of `φ` at a point carries `φ^* J` to `J` (Tau Ceti's `mfderiv_pullback_apply`),
so a subspace of the tangent space at `x` is (maximal) totally real for `φ^* J` exactly when its
image under it is for `J`
(`TauCeti.SmoothAlmostComplexStructure.isTotallyReal_pullback_iff`,
`isMaximalTotallyReal_pullback_iff`).
It carries the tangent image of a map `f` into `M` at `x` onto that of `φ ∘ f` (Tau Ceti's
`Diffeomorph.range_mfderiv_diffeomorph_comp`), and the first is (maximal) totally real for
`φ^* J` exactly when the second is for `J`
(`TauCeti.SmoothAlmostComplexStructure.isTotallyReal_pullback_range_mfderiv_iff`,
`isMaximalTotallyReal_pullback_range_mfderiv_iff`, from `LinearEquiv.isTotallyReal_map_iff` and
Tau Ceti's `LinearEquiv.isMaximalTotallyReal_map_iff`). Where `φ` is the identity near a point,
its differential there is the identity, so `φ^* J` agrees with `J` at that point
(`TauCeti.SmoothAlmostComplexStructure.pullback_apply_of_eventuallyEq_id`). So if `φ` is the
identity off a closed set `Z'` and `J` agrees with `J₀` off a set `Z`, then `φ^* J` agrees with
`J₀` off `φ⁻¹ Z ∪ Z'` (`TauCeti.SmoothAlmostComplexStructure.pullback_apply_eq_of_notMem`).

## References

* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §4.1
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- The inverse of a diffeomorphism `φ` pulls `K` back to `J` exactly when `φ` pulls `J` back
to `K`. -/
theorem pullback_symm_eq_iff (φ : M ≃ₘ⟮I, I'⟯ N) {J : SmoothAlmostComplexStructure I' N}
    {K : SmoothAlmostComplexStructure I M} : K.pullback φ.symm = J ↔ J.pullback φ = K := by
  constructor <;> rintro rfl
  · rw [← pullback_trans, Diffeomorph.self_trans_symm, pullback_refl]
  · rw [← pullback_trans, Diffeomorph.symm_trans_self, pullback_refl]

/-- Pulling back along a diffeomorphism `φ` and then along its inverse gives the almost complex
structure back. -/
@[simp]
theorem pullback_symm_pullback (φ : M ≃ₘ⟮I, I'⟯ N) (J : SmoothAlmostComplexStructure I' N) :
    (J.pullback φ).pullback φ.symm = J :=
  (pullback_symm_eq_iff φ).2 rfl

/-- Pulling back along the inverse of a diffeomorphism `φ` and then along `φ` gives the almost
complex structure back. -/
@[simp]
theorem pullback_pullback_symm (φ : M ≃ₘ⟮I, I'⟯ N) (K : SmoothAlmostComplexStructure I M) :
    (K.pullback φ.symm).pullback φ = K := by
  simpa using pullback_symm_pullback φ.symm K

/-- The inverse of a diffeomorphism `φ` is pseudoholomorphic from `J` to the pull-back `φ^* J`. -/
theorem isPseudoholomorphic_symm_pullback (φ : M ≃ₘ⟮I, I'⟯ N)
    (J : SmoothAlmostComplexStructure I' N) : IsPseudoholomorphic J (J.pullback φ) φ.symm := by
  simpa only [pullback_symm_pullback] using isPseudoholomorphic_pullback φ.symm (J.pullback φ)

/-- Pulling back along the identity of the diffeomorphism group does nothing. -/
@[simp]
theorem pullback_one (J : SmoothAlmostComplexStructure I M) :
    J.pullback (1 : TauCeti.Diff I M ∞) = J := by
  rw [Diffeomorph.one_def, pullback_refl]

/-- Pulling back along a product `φ * ψ` (first `ψ`, then `φ`) is pulling back along `φ`, then
along `ψ`. -/
theorem pullback_mul (J : SmoothAlmostComplexStructure I M) (φ ψ : TauCeti.Diff I M ∞) :
    J.pullback (φ * ψ) = (J.pullback φ).pullback ψ := by
  rw [Diffeomorph.mul_def, pullback_trans]

/-- In the diffeomorphism group, `φ⁻¹` pulls `K` back to `J` exactly when `φ` pulls `J` back to
`K`. -/
theorem pullback_inv_eq_iff (φ : TauCeti.Diff I M ∞) {J K : SmoothAlmostComplexStructure I M} :
    K.pullback φ⁻¹ = J ↔ J.pullback φ = K := by
  rw [Diffeomorph.inv_def, pullback_symm_eq_iff]

end TauCeti.SmoothAlmostComplexStructure

namespace TauCeti.SmoothTwoForm

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {σ : SmoothTwoForm I' N} {J : SmoothAlmostComplexStructure I' N}

/-- For a diffeomorphism `φ : M → N`, the pull-back `φ^* σ` tames `φ^* J` exactly when `σ` tames
`J`. -/
@[simp]
theorem tames_mpullback_iff (φ : M ≃ₘ⟮I, I'⟯ N) :
    SmoothTwoForm.Tames (SmoothForm.mpullback φ φ.contMDiff σ) (J.pullback φ) ↔ σ.Tames J :=
  ⟨fun h ↦ by simpa using h.pullback φ.symm, fun h ↦ h.pullback φ⟩

/-- For a diffeomorphism `φ : M → N`, the pull-back `φ^* σ` is invariant under `φ^* J` exactly
when `σ` is invariant under `J`. -/
@[simp]
theorem invariant_mpullback_iff (φ : M ≃ₘ⟮I, I'⟯ N) :
    SmoothTwoForm.Invariant (SmoothForm.mpullback φ φ.contMDiff σ) (J.pullback φ) ↔
      σ.Invariant J :=
  ⟨fun h ↦ by simpa using h.pullback φ.symm, fun h ↦ h.pullback φ⟩

/-- For a diffeomorphism `φ : M → N`, the pull-back `φ^* σ` is compatible with `φ^* J` exactly
when `σ` is compatible with `J`. -/
@[simp]
theorem compatible_mpullback_iff (φ : M ≃ₘ⟮I, I'⟯ N) :
    SmoothTwoForm.Compatible (SmoothForm.mpullback φ φ.contMDiff σ) (J.pullback φ) ↔
      σ.Compatible J :=
  ⟨fun h ↦ by simpa using h.pullback φ.symm, fun h ↦ h.pullback φ⟩

end TauCeti.SmoothTwoForm

namespace Diffeomorph

open TauCeti

variable {E H M E' H' N E'' H'' X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace X] [ChartedSpace H'' X]
  [IsManifold I'' ∞ X]

/-- For a diffeomorphism `φ : M → N` and an almost complex structure `J` on `N`, a map
`u : X → M` composed with `φ` is pseudoholomorphic at `x` from `j` to `J` exactly when `u` is
pseudoholomorphic at `x` from `j` to `φ^* J`. For the push-forward `(φ⁻¹)^* K` of a structure `K`
on `M`, `pullback_pullback_symm` turns the right side into pseudoholomorphy from `j` to `K`. -/
theorem isPseudoholomorphicAt_diffeomorph_comp_iff (φ : M ≃ₘ⟮I, I'⟯ N)
    {j : SmoothAlmostComplexStructure I'' X} {J : SmoothAlmostComplexStructure I' N} {u : X → M}
    {x : X} :
    IsPseudoholomorphicAt j J (φ ∘ u) x ↔ IsPseudoholomorphicAt j (J.pullback φ) u x := by
  refine ⟨fun h ↦ ?_, fun h ↦
    (isPseudoholomorphic_iff.1
      (SmoothAlmostComplexStructure.isPseudoholomorphic_pullback φ J) (u x)).comp h⟩
  simpa only [Function.comp_def, symm_apply_apply] using
    (isPseudoholomorphic_iff.1 (J.isPseudoholomorphic_symm_pullback φ) _).comp (u := φ ∘ u) h

end Diffeomorph

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M E' H' N E'' H'' X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace X] [ChartedSpace H'' X]

/-- For a diffeomorphism `φ : M → N` and an almost complex structure `J` on `N`, a subspace `L` of
the tangent space of `M` at `x` is totally real for `φ^* J` exactly when its image under the
differential of `φ` at `x` is totally real for `J`. -/
theorem isTotallyReal_pullback_iff (φ : M ≃ₘ⟮I, I'⟯ N)
    (J : SmoothAlmostComplexStructure I' N) (x : M) (L : Submodule ℝ (TangentSpace I x)) :
    IsTotallyReal ((J.pullback φ).toEndomorphism x).toLinearMap L ↔
      IsTotallyReal (J.toEndomorphism (φ x)).toLinearMap
        (L.map (mfderiv I I' φ x).toLinearMap) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  rw [← φ.mfderivToContinuousLinearEquiv_toLinearMap hn, LinearEquiv.isTotallyReal_map_iff]
  ext v
  simp [Diffeomorph.mfderivToContinuousLinearEquiv_apply]

/-- For a diffeomorphism `φ : M → N` and an almost complex structure `J` on `N`, the tangent image
of a map `f : X → M` at `x` is totally real for `φ^* J` exactly when the tangent image of `φ ∘ f`
at `x` is totally real for `J`. -/
theorem isTotallyReal_pullback_range_mfderiv_iff (φ : M ≃ₘ⟮I, I'⟯ N)
    (J : SmoothAlmostComplexStructure I' N) (f : X → M) (x : X) :
    IsTotallyReal ((J.pullback φ).toEndomorphism (f x)).toLinearMap
        (LinearMap.range (mfderiv I'' I f x).toLinearMap) ↔
      IsTotallyReal (J.toEndomorphism (φ (f x))).toLinearMap
        (LinearMap.range (mfderiv I'' I' (φ ∘ f) x).toLinearMap) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  rw [φ.range_mfderiv_diffeomorph_comp hn, φ.mfderivToContinuousLinearEquiv_toLinearMap hn]
  exact isTotallyReal_pullback_iff φ J (f x) _

/-- For a diffeomorphism `φ : M → N` and an almost complex structure `J` on `N`, a subspace `L` of
the tangent space of `M` at `x` is maximal totally real for `φ^* J` exactly when its image under
the differential of `φ` at `x` is maximal totally real for `J`. -/
theorem isMaximalTotallyReal_pullback_iff (φ : M ≃ₘ⟮I, I'⟯ N)
    (J : SmoothAlmostComplexStructure I' N) (x : M) (L : Submodule ℝ (TangentSpace I x)) :
    IsMaximalTotallyReal ((J.pullback φ).toEndomorphism x).toLinearMap L ↔
      IsMaximalTotallyReal (J.toEndomorphism (φ x)).toLinearMap
        (L.map (mfderiv I I' φ x).toLinearMap) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  rw [← φ.mfderivToContinuousLinearEquiv_toLinearMap hn, LinearEquiv.isMaximalTotallyReal_map_iff]
  ext v
  simp [Diffeomorph.mfderivToContinuousLinearEquiv_apply]

/-- For a diffeomorphism `φ : M → N` and an almost complex structure `J` on `N`, the tangent image
of a map `f : X → M` at `x` is maximal totally real for `φ^* J` exactly when the tangent image of
`φ ∘ f` at `x` is maximal totally real for `J`. -/
theorem isMaximalTotallyReal_pullback_range_mfderiv_iff (φ : M ≃ₘ⟮I, I'⟯ N)
    (J : SmoothAlmostComplexStructure I' N) (f : X → M) (x : X) :
    IsMaximalTotallyReal ((J.pullback φ).toEndomorphism (f x)).toLinearMap
        (LinearMap.range (mfderiv I'' I f x).toLinearMap) ↔
      IsMaximalTotallyReal (J.toEndomorphism (φ (f x))).toLinearMap
        (LinearMap.range (mfderiv I'' I' (φ ∘ f) x).toLinearMap) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  rw [φ.range_mfderiv_diffeomorph_comp hn, φ.mfderivToContinuousLinearEquiv_toLinearMap hn]
  exact isMaximalTotallyReal_pullback_iff φ J (f x) _

/-- If a diffeomorphism `φ` of `M` is the identity near `x`, then the pullback `φ^* J` agrees
with `J` at `x`. -/
theorem pullback_apply_of_eventuallyEq_id (φ : M ≃ₘ⟮I, I⟯ M) (J : SmoothAlmostComplexStructure I M)
    {x : M} (hφ : (φ : M → M) =ᶠ[nhds x] id) : J.pullback φ x = J x := by
  -- The differential of `φ` at `x` is the identity.
  have hd (v : TangentSpace I x) : mfderiv I I φ x v = v := by
    rw [hφ.mfderiv_eq, mfderiv_id]
    exact ContinuousLinearMap.id_apply v
  funext v
  have h := mfderiv_pullback_apply φ J x v
  rw [hd, hd] at h
  exact h.trans (J.apply_congr hφ.eq_of_nhds v)

/-- If a diffeomorphism `φ` of `M` is the identity off a closed set `Z'`, and two almost complex
structures `J` and `J₀` on `M` agree off a set `Z`, then the pullback `φ^* J` agrees with `J₀` at
every point outside `φ⁻¹ Z ∪ Z'`. -/
theorem pullback_apply_eq_of_notMem (φ : M ≃ₘ⟮I, I⟯ M) {J J₀ : SmoothAlmostComplexStructure I M}
    {Z Z' : Set M} (hJ : ∀ y ∉ Z, J y = J₀ y) (hZ' : IsClosed Z') (hφ : ∀ y ∉ Z', φ y = y)
    {x : M} (hx : x ∉ φ ⁻¹' Z ∪ Z') : J.pullback φ x = J₀ x := by
  rw [Set.mem_union, not_or, Set.mem_preimage] at hx
  rw [pullback_apply_of_eventuallyEq_id φ J
    (Filter.eventually_of_mem (hZ'.isOpen_compl.mem_nhds hx.2) hφ), hJ x (hφ x hx.2 ▸ hx.1)]

end TauCeti.SmoothAlmostComplexStructure

end
