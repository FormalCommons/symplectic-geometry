/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.PartialDiffeomorph
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible

/-!
# Symplectic maps on a set, and on open subsets

A map `φ` that is symplectic on a set `s` from `σ` to `σ'`, in the sense of Tau Ceti's
`TauCeti.SmoothTwoForm.IsSymplecticMapOn`, pulls `σ'` back to `σ` at each point of `s`
(`TauCeti.SmoothTwoForm.IsSymplecticMapOn.mpullback_apply`). This is the pointwise form, on a
set and with no regularity of `φ`, of Tau Ceti's
`TauCeti.SmoothTwoForm.isSymplecticMap_iff_mpullback_eq`, and it characterizes such maps
(`TauCeti.SmoothTwoForm.isSymplecticMapOn_iff_mpullback_apply`). Along a smooth map `j` with values
in `s`, the composite `φ ∘ j` pulls `σ'` back to the pull-back of `σ` along `j`
(`TauCeti.SmoothTwoForm.IsSymplecticMapOn.mpullback_comp_eq`). A smooth map `φ` is symplectic
into the pull-back of `σ'` along a smooth map `ψ` exactly when `ψ ∘ φ` is symplectic into `σ'`
(`TauCeti.SmoothTwoForm.isSymplecticMap_mpullback_iff_comp`).

A smooth symplectic map out of a nondegenerate form, between manifolds whose model spaces have
the same finite dimension, is a local diffeomorphism at each interior point
(`TauCeti.SmoothTwoForm.IsSymplecticMap.isLocalDiffeomorphAt`): its differential is injective by
Tau Ceti's `TauCeti.SmoothTwoForm.IsSymplecticMap.mfderiv_injective`, hence bijective, and Tau
Ceti's inverse function theorem `TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv` applies.
For the same reason, a map that is symplectic on a set `s` out of a nondegenerate form, between
such manifolds, has invertible differential at each point of `s`
(`TauCeti.SmoothTwoForm.IsSymplecticMapOn.isInvertible_mfderiv`), with no regularity of the map.

If `φ` is symplectic on `s` from `σ` to `σ'`, `x` lies in `s`, the pull-back of a one-form `η`
along `φ` equals `ι_Y σ` at `x`, and the differential of `φ` at `x` is surjective, then
`ι_{dφ (Y x)} σ'_{φ x} = η_{φ x}`
(`TauCeti.SmoothTwoForm.IsSymplecticMapOn.eval₂_mfderiv_eq_of_mpullback_eq`). If moreover the
flat map of `σ` at `x` is invertible and `M` is modelled on a finite-dimensional space, then the
flat map of `σ'` at `φ x` is invertible
(`TauCeti.SmoothTwoForm.IsSymplecticMapOn.isInvertible_flat`).

At a point `x ∈ s`, the flat map of `σ` is that of `σ'` at `φ x` composed with the differential
of `φ` on both sides (`TauCeti.SmoothTwoForm.IsSymplecticMapOn.flat_apply`). Where moreover that
differential is invertible, the inverse flat maps correspond:
`dφ_x ((σ♭_x)⁻¹ (ℓ ∘ dφ_x)) = (σ'♭_{φ x})⁻¹ ℓ`
(`TauCeti.SmoothTwoForm.IsSymplecticMapOn.mfderiv_inverse_flat_comp`). So, with `φ`
differentiable at `x` and a function `g` differentiable at `φ x`, the differential of `φ` carries
the Hamiltonian vector field of `g ∘ φ` at `x` to that of `g` at `φ x`, with Tau Ceti's sign
`ι_X σ = dg` (`TauCeti.SmoothTwoForm.IsSymplecticMapOn.mfderiv_hamiltonianVectorField_comp`).
Neither needs nondegeneracy of the forms nor finite dimension. These are the versions on a set
of Tau Ceti's `TauCeti.SmoothTwoForm.IsSymplecticMap.flat_apply`,
`TauCeti.SmoothTwoForm.IsSymplecticMap.mfderiv_inverse_flat_comp` and
`TauCeti.SmoothTwoForm.IsSymplecticMap.mfderiv_hamiltonianVectorField_comp`, and their proofs
adapt Tau Ceti's proofs of those theorems.

Symplectomorphisms restrict to open subsets that correspond under them, for the restricted forms:
`TauCeti.SmoothTwoForm.IsSymplectomorphism.subtype`, for Tau Ceti's `Diffeomorph.subtype`;
`TauCeti.SmoothTwoForm.isSymplectomorphism_nestedOpen`, for Tau Ceti's `Diffeomorph.nestedOpen`;
`TauCeti.SmoothTwoForm.isSymplectomorphism_setCongr`, for `Diffeomorph.setCongr`, the
identity between equal open subsets; and, composing the first two,
`TauCeti.SmoothTwoForm.IsSymplectomorphism.restrOpens`, for `Diffeomorph.restrOpens`,
a symplectomorphism between open subsets restricted to smaller open subsets. A partial
diffeomorphism that is symplectic on its source is a symplectomorphism from its
source onto its target, for Tau Ceti's `PartialDiffeomorph.toDiffeomorphSourceTarget`
(`TauCeti.SmoothTwoForm.IsSymplecticMapOn.isSymplectomorphism_toDiffeomorphSourceTarget`).

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.1.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {σ : SmoothTwoForm I M} {σ' : SmoothTwoForm I' M'} {φ : M → M'} {s : Set M}

/-- A map is symplectic on `s` from `σ` to `σ'` exactly when it pulls `σ'` back to `σ` at each
point of `s`. -/
theorem isSymplecticMapOn_iff_mpullback_apply :
    σ.IsSymplecticMapOn σ' φ s ↔ ∀ x ∈ s, TauCeti.mpullback I I' φ σ'.val x = σ.val x := by
  refine isSymplecticMapOn_iff.trans <| forall₂_congr fun x _ ↦ ?_
  simp only [SmoothBundleForm.eval₂_apply, ← TauCeti.mpullback_apply_pair]
  exact ⟨ContinuousAlternatingMap.ext_fin_two, fun h v w ↦ by rw [h]⟩

/-- A symplectic map on `s` from `σ` to `σ'` pulls `σ'` back to `σ` at each point of `s`. -/
theorem IsSymplecticMapOn.mpullback_apply (h : σ.IsSymplecticMapOn σ' φ s) {x : M}
    (hx : x ∈ s) : TauCeti.mpullback I I' φ σ'.val x = σ.val x :=
  isSymplecticMapOn_iff_mpullback_apply.1 h x hx

/-- **Pulling back along a map into the set where a map is symplectic.** If `φ` is symplectic on
`s` from `σ` to `σ'`, and `j : N → M` is a smooth map with values in `s` at whose values `φ` is
differentiable, then pulling `σ'` back along `φ ∘ j` gives the pull-back of `σ` along `j`. -/
theorem IsSymplecticMapOn.mpullback_comp_eq {F G N : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N]
    [ChartedSpace G N] [IsManifold J ∞ N] (h : σ.IsSymplecticMapOn σ' φ s) {j : N → M}
    (hj : ContMDiff J I ∞ j) (hjs : ∀ y, j y ∈ s) (hφ : ∀ y, MDifferentiableAt I I' φ (j y))
    (hφj : ContMDiff J I' ∞ (φ ∘ j)) :
    SmoothForm.mpullback (φ ∘ j) hφj σ' = SmoothForm.mpullback j hj σ :=
  (isSymplecticMap_iff_mpullback_eq hφj).1 <| isSymplecticMapOn_univ.1 <|
    h.comp ((isSymplecticMap_mpullback σ hj).isSymplecticMapOn _) (fun y _ ↦ hjs y)
      (fun y _ ↦ hφ y) (fun _ _ ↦ hj.mdifferentiableAt (by simp))

/-- A smooth map `φ : M → N` is a symplectic map from `σ` to the pull-back of `σ'` along a smooth
map `ψ : N → M'` exactly when `ψ ∘ φ` is a symplectic map from `σ` to `σ'`. -/
theorem isSymplecticMap_mpullback_iff_comp {F G N : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N]
    [ChartedSpace G N] [IsManifold J ∞ N] {ψ : N → M'} (hψ : ContMDiff J I' ∞ ψ) {φ : M → N}
    (hφ : ContMDiff I J ∞ φ) :
    σ.IsSymplecticMap (SmoothForm.mpullback ψ hψ σ') φ ↔ σ.IsSymplecticMap σ' (ψ ∘ φ) := by
  rw [isSymplecticMap_iff_mpullback_eq hφ, isSymplecticMap_iff_mpullback_eq (hψ.comp hφ),
    SmoothForm.mpullback_mpullback]

/-- **A symplectic map between manifolds of the same dimension is a local diffeomorphism.** Let
`φ` be smooth and a symplectic map from `σ` to `σ'`, with `σ` nondegenerate, and let the model
spaces of `M` and `M'` have the same finite dimension. Then `φ` is a smooth local diffeomorphism
at each interior point of `M`. -/
theorem IsSymplecticMap.isLocalDiffeomorphAt [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (h : σ.IsSymplecticMap σ' φ) (hσ : σ.IsNondegenerate) (hφ : ContMDiff I I' ∞ φ)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E') {x : M} (hx : I.IsInteriorPoint x) :
    IsLocalDiffeomorphAt I I' ∞ φ x :=
  isLocalDiffeomorphAt_of_injective_mfderiv hφ.contMDiffOn isOpen_univ (Set.mem_univ x) hx
    (by simp) (h.mfderiv_injective hσ x) hdim

/-- **Symplectic maps on a set have invertible differentials there.** Out of a nondegenerate form,
the differential of a symplectic map on `s`, between manifolds whose models have the same finite
dimension, is invertible at every point of `s`. -/
theorem IsSymplecticMapOn.isInvertible_mfderiv [FiniteDimensional ℝ E']
    (h : σ.IsSymplecticMapOn σ' φ s) (hσ : σ.IsNondegenerate)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E') {x : M} (hx : x ∈ s) :
    (mfderiv I I' φ x).IsInvertible :=
  (isInvertible_mfderiv_iff_injective hdim).2 (h.mfderiv_injective hσ hx)

/-- Let `φ` be symplectic on `s` from `σ` to `σ'`, let `x ∈ s`, let the pull-back along `φ` of a
one-form `η` on `M'` equal `ι_Y σ` at `x`, and let the differential of `φ` at `x` be surjective.
Then `ι_{dφ (Y x)} σ'_{φ x} = η_{φ x}`: `σ'_{φ x}(dφ (Y x), v) = η_{φ x}(v)` for every tangent
vector `v` of `M'` at `φ x`. -/
theorem IsSymplecticMapOn.eval₂_mfderiv_eq_of_mpullback_eq (h : σ.IsSymplecticMapOn σ' φ s)
    {η : TauCeti.RoughForm I' M' ℝ 1} {Y : Π x, TangentSpace I x} {x : M} (hxs : x ∈ s)
    (hη : TauCeti.mpullback I I' φ η x = TauCeti.RoughForm.interior Y σ.val x)
    (hx : Function.Surjective (mfderiv I I' φ x)) (v : TangentSpace I' (φ x)) :
    σ'.eval₂ (φ x) (mfderiv I I' φ x (Y x)) v = η (φ x) ![v] := by
  obtain ⟨w, rfl⟩ := hx v
  have hp := congrArg (fun β ↦ β ![w]) hη
  simp only [TauCeti.mpullback_apply_one, TauCeti.RoughForm.interior_apply] at hp
  rw [h.apply hxs, SmoothBundleForm.eval₂_apply, hp]

/-- **Nondegeneracy through a map symplectic on a set.** Let `φ` be symplectic on `s` from `σ` to
`σ'`, let `x ∈ s`, let the differential of `φ` at `x` be surjective, and let the flat map of `σ`
at `x` be invertible, with `M` modelled on a finite-dimensional space. Then the flat map of `σ'`
at `φ x` is invertible. -/
theorem IsSymplecticMapOn.isInvertible_flat [FiniteDimensional ℝ E]
    (h : σ.IsSymplecticMapOn σ' φ s) {x : M} (hxs : x ∈ s)
    (hx : Function.Surjective (mfderiv I I' φ x)) (hσ : (σ.flat x).IsInvertible) :
    (σ'.flat (φ x)).IsInvertible := by
  have : FiniteDimensional ℝ (TangentSpace I' (φ x)) :=
    Module.Finite.of_surjective (mfderiv I I' φ x).toLinearMap hx
  refine ContinuousLinearMap.isInvertible_of_injective <|
    (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  obtain ⟨u, rfl⟩ := hx v
  have hu : σ.flat x u = 0 := ContinuousLinearMap.ext fun w ↦ by
    rw [flat_apply, ← h.apply hxs, ← flat_apply, hv, zero_apply, zero_apply]
  rw [hσ.injective (hu.trans (map_zero _).symm), map_zero]

/-- At a point `x` of `s`, the flat map of `σ` at `x` is that of `σ'` at `φ x` composed on both
sides with the differential of a map `φ` symplectic on `s`. -/
theorem IsSymplecticMapOn.flat_apply (h : σ.IsSymplecticMapOn σ' φ s) {x : M} (hxs : x ∈ s)
    (v : TangentSpace I x) :
    σ.flat x v = (σ'.flat (φ x) (mfderiv I I' φ x v)).comp (mfderiv I I' φ x) :=
  ContinuousLinearMap.ext fun w ↦ by
    rw [SmoothTwoForm.flat_apply, ContinuousLinearMap.comp_apply, SmoothTwoForm.flat_apply,
      h.apply hxs]

/-- **Inverse flat maps through a map symplectic on a set.** Let `φ` be symplectic on `s` from
`σ` to `σ'`, and let `x ∈ s` be a point where the differential `dφ_x` is invertible. Then
`dφ_x ((σ♭_x)⁻¹ (ℓ ∘ dφ_x)) = (σ'♭_{φ x})⁻¹ ℓ` for every covector `ℓ` at `φ x`. No nondegeneracy
is assumed: when the flat maps are not invertible, both inverses are zero. -/
theorem IsSymplecticMapOn.mfderiv_inverse_flat_comp (h : σ.IsSymplecticMapOn σ' φ s) {x : M}
    (hxs : x ∈ s) (hx : (mfderiv I I' φ x).IsInvertible) (ℓ : TangentSpace I' (φ x) →L[ℝ] ℝ) :
    mfderiv I I' φ x ((σ.flat x).inverse (ℓ.comp (mfderiv I I' φ x))) =
      (σ'.flat (φ x)).inverse ℓ := by
  obtain ⟨e, he⟩ := hx
  -- Precomposition with `e` identifies the dual of `T_{φ x} M'` with the dual of `T_x M`, and
  -- conjugates the flat map of `σ'` into that of `σ`.
  let A := e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hflat : σ.flat x =
      (A.symm : _ →L[ℝ] _).comp ((σ'.flat (φ x)).comp (e : _ →L[ℝ] _)) := by
    ext v w
    simp [A, h.flat_apply hxs, ← he]
  have hA : A (ℓ.comp (e : _ →L[ℝ] _)) = ℓ := ContinuousLinearMap.ext fun u ↦ by simp [A]
  rw [hflat, ContinuousLinearMap.inverse_equiv_comp, ContinuousLinearMap.inverse_comp_equiv, ← he]
  simp [hA]

/-- **Hamiltonian vector fields through a map symplectic on a set.** Let `φ` be symplectic on `s`
from `σ` to `σ'`, let `x ∈ s`, and let `φ` be differentiable at `x` with invertible differential
there. For a function `g` differentiable at `φ x`, the differential of `φ` at `x` carries the
Hamiltonian vector field of `g ∘ φ` at `x` to the Hamiltonian vector field of `g` at `φ x`. No
nondegeneracy of the forms is assumed. -/
theorem IsSymplecticMapOn.mfderiv_hamiltonianVectorField_comp (h : σ.IsSymplecticMapOn σ' φ s)
    {x : M} (hxs : x ∈ s) (hφ : MDifferentiableAt I I' φ x)
    (hx : (mfderiv I I' φ x).IsInvertible) {g : M' → ℝ}
    (hg : MDifferentiableAt I' 𝓘(ℝ) g (φ x)) :
    mfderiv I I' φ x (σ.hamiltonianVectorField (g ∘ φ) x) =
      σ'.hamiltonianVectorField g (φ x) := by
  rw [hamiltonianVectorField_def, hamiltonianVectorField_def, mvfderiv_comp x hg hφ]
  exact h.mfderiv_inverse_flat_comp hxs hx _

/-! ### Restriction to open subsets -/

section Opens

open TopologicalSpace

/-- **Restricting a symplectomorphism to open sets.** If a diffeomorphism `φ : M ≃ M'` is a
symplectomorphism from `σ` to `σ'` and maps the open set `U` of `M` onto the open set `U'` of
`M'`, its restriction `U ≃ U'` is a symplectomorphism from the restriction of `σ` to `U` to the
restriction of `σ'` to `U'`. -/
theorem IsSymplectomorphism.subtype {φ : M ≃ₘ⟮I, I'⟯ M'} (hφ : σ.IsSymplectomorphism σ' φ)
    {U : TopologicalSpace.Opens M} {U' : TopologicalSpace.Opens M'} (h : ∀ x, x ∈ U ↔ φ x ∈ U') :
    SmoothTwoForm.IsSymplectomorphism (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ)
      (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ') (φ.subtype h) := by
  rw [isSymplectomorphism_iff_mpullback_eq] at hφ ⊢
  rw [SmoothForm.mpullback_mpullback_of_comp_eq _ _ contMDiff_subtypeVal φ.contMDiff
    (funext (φ.subtype_apply_coe h)), hφ]

/-- For open subsets `U ≤ D` of `M`, Tau Ceti's `Diffeomorph.nestedOpen`, from the preimage of `U`
in `D` onto `U`, is a symplectomorphism from the restriction of `σ|D` to `σ|U`. -/
theorem isSymplectomorphism_nestedOpen (σ : SmoothTwoForm I M) {U D : Opens M} (h : U ≤ D) :
    IsSymplectomorphism
      (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal
        (SmoothForm.mpullback (Subtype.val : D → M) contMDiff_subtypeVal σ))
      (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ)
      (Diffeomorph.nestedOpen (I := I) (n := ∞) h) := by
  rw [isSymplectomorphism_iff_mpullback_eq]
  exact SmoothForm.mpullback_mpullback_of_comp_eq _ _ contMDiff_subtypeVal contMDiff_subtypeVal
    (funext fun x ↦ by simp only [Function.comp_apply, Diffeomorph.nestedOpen_apply]) σ

/-- For equal open subsets `U = V` of `M`, the identity `Diffeomorph.setCongr` from `U` to `V`
is a symplectomorphism from the restriction of `σ` to `U` to its restriction to `V`. -/
theorem isSymplectomorphism_setCongr (σ : SmoothTwoForm I M) {U V : Opens M} (h : U = V) :
    IsSymplectomorphism (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ)
      (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ)
      (Diffeomorph.setCongr (I := I) (n := ∞) h) := by
  rw [Diffeomorph.setCongr_def]
  exact (isSymplectomorphism_refl σ).subtype _

/-- **Restricting a symplectomorphism between open subsets.** Let `Φ` be a symplectomorphism from
`σ|U₀` to `σ'|V₀`, for open subsets `U₀` of `M` and `V₀` of `M'`, and let `U ≤ U₀` and `V ≤ V₀` be
open subsets that correspond under `Φ`. Then its restriction `Diffeomorph.restrOpens`, the
diffeomorphism from `U` onto `V` that takes the values of `Φ`, is a symplectomorphism from `σ|U`
to `σ'|V`. -/
theorem IsSymplectomorphism.restrOpens {U₀ U : Opens M} {V₀ V : Opens M'}
    {Φ : U₀ ≃ₘ⟮I, I'⟯ V₀}
    (hΦ : IsSymplectomorphism (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ)
      (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ') Φ)
    (hU : U ≤ U₀) (hV : V ≤ V₀) (h : ∀ x : U₀, (x : M) ∈ U ↔ (Φ x : M') ∈ V) :
    IsSymplectomorphism (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ)
      (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ') (Φ.restrOpens hU hV h) := by
  rw [Diffeomorph.restrOpens_def]
  exact ((isSymplectomorphism_nestedOpen σ hU).symm (by simp)).trans
    ((hΦ.subtype _).trans (isSymplectomorphism_nestedOpen σ' hV) (by simp)) (by simp)

/-- **A partial diffeomorphism symplectic on its source is a symplectomorphism of open subsets.**
If a partial diffeomorphism `Φ` from `M` to `M'` is a symplectic map from `σ` to `σ'` on its
source, then `Φ.toDiffeomorphSourceTarget`, from the source of `Φ` onto its target, is a
symplectomorphism from the restriction of `σ` to the source to the restriction of `σ'` to the
target. -/
theorem IsSymplecticMapOn.isSymplectomorphism_toDiffeomorphSourceTarget
    {Φ : PartialDiffeomorph I I' M M' ∞} (h : σ.IsSymplecticMapOn σ' Φ Φ.source) :
    IsSymplectomorphism (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ)
      (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ') Φ.toDiffeomorphSourceTarget := by
  rw [isSymplectomorphism_iff_mpullback_eq]
  exact (SmoothForm.mpullback_toDiffeomorphSourceTarget_eq_iff _).2 fun _ hx ↦
    h.mpullback_apply hx

end Opens

end TauCeti.SmoothTwoForm

end
