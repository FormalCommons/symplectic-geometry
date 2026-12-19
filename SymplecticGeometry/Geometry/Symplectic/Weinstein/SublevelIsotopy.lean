/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
import SymplecticGeometry.Geometry.Diffeomorphism.Diffeotopy.Pullback
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Geometry.Manifold.ContMDiff.TimeExtension
import SymplecticGeometry.Geometry.Manifold.Morse.SublevelIsotopy
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph

/-!
# Moving a regular sublevel of a Weinstein homotopy back to a fixed one

Let `t ↦ (ω t, X t, f t)` be a Weinstein homotopy whose functions equal `f 0` off a compact set,
and `d` a smooth path of values with `d t` a regular value of `f t` at every time. This file
pulls the homotopy back along a diffeotopy `η`, by
`SymplecticGeometry.IsWeinsteinHomotopy.pullback_diffeotopy`, so that the moving sublevels
`{f t ≤ d t}` become the fixed sublevel `{f 0 ≤ d 0}`, and near the level `{f 0 = d 0}` the
pulled-back functions are `f 0 + (d t - d 0)`. The diffeotopy is the identity off a compact set
and near a given closed set `A` that the levels `{f t = d t}` avoid, so there the homotopy does not
change; and when all critical points of `f t` lie in `A`, the new function at time `t` has the
same critical points.

## Main declarations

* `SymplecticGeometry.IsWeinsteinHomotopy.exists_diffeotopy_preimage_Iic_eq`: the diffeotopy and
  the properties of the pulled-back homotopy.

## Implementation notes

The diffeotopy is that of
`SymplecticGeometry.exists_diffeotopy_comp_eq_add_of_isRegularValue`, which asks for a family of
functions over `ℝ`. The family `f` and the path `d`, given over `unitInterval`, are extended to
`ℝ` by `SymplecticGeometry.timeExtend`, Seeley's extension in the time variable, which is smooth
and agrees with them on `[0, 1]`; so no stationarity near the ends of the homotopy is needed.
The critical points of the pulled-back functions are the preimages of those of `f t`, by Tau
Ceti's `IsLocalDiffeomorph.criticalPoints_comp`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
* [J. Milnor, *Morse Theory*][Milnor1963], Annals of Mathematics Studies 51,
  Princeton University Press, 1963,
  Theorem 3.1.
-/

public section

open Set Topology TauCeti
open scoped Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  [T2Space M]
  {ω : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M}
  {X : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : unitInterval → M → ℝ}

namespace IsWeinsteinHomotopy

/-- **Moving the regular sublevels of a Weinstein homotopy back to a fixed one.** Let
`t ↦ (ω t, X t, f t)` be a Weinstein homotopy on a Hausdorff manifold whose functions equal `f 0`
off a compact set `K`, let `d` be a smooth function on `[0, 1]` with `d t` a regular value of
`f t` for every `t`, and let `A` be a closed set on which `f t ≠ d t` at every time. Then there is
a diffeotopy `η` such that the family `t ↦ (η_t^* ω t, η_t^* X t, f t ∘ η_t)` pulled back along
its time slices `η_t` is a Weinstein homotopy, which at `t = 0` is `(ω 0, X 0, f 0)`, and:
* `η` fixes at every time each point of an open set `W ⊇ A` with compact complement, and on `W`
  the pulled-back form, field and function at time `t` are `ω t`, `X t` and `f t`;
* on a neighbourhood of the level `{f 0 = d 0}`, `f t ∘ η_t = f 0 + (d t - d 0)`;
* the sublevel `{f t ∘ η_t ≤ d t}` is `{f 0 ≤ d 0}` at every time;
* at a time `t` at which every critical point of `f t` lies in `A`, the critical points of
  `f t ∘ η_t` are those of `f t`. -/
theorem exists_diffeotopy_preimage_Iic_eq (h : IsWeinsteinHomotopy ω X f) {K : Set M}
    (hK : IsCompact K) (hfK : ∀ t, ∀ x ∉ K, f t x = f 0 x) {d : unitInterval → ℝ}
    (hd : ContMDiff (𝓡∂ 1) 𝓘(ℝ) (⊤ : ℕ∞) d)
    (hreg : ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (f t) (d t)) {A : Set M} (hA : IsClosed A)
    (hAd : ∀ t, ∀ x ∈ A, f t x ≠ d t) :
    ∃ η : Diffeotopy 𝓘(ℝ, E) (⊤ : ℕ∞) M,
      IsWeinsteinHomotopy
        (fun t ↦ SmoothForm.mpullback (η.timeSlice t) (η.timeSlice t).contMDiff (ω t))
        (fun t ↦ VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (η.timeSlice t) (X t))
        (fun t ↦ f t ∘ η.timeSlice t) ∧
      (SmoothForm.mpullback (η.timeSlice 0) (η.timeSlice 0).contMDiff (ω 0) = ω 0 ∧
        VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (η.timeSlice 0) (X 0) = X 0 ∧
        f 0 ∘ η.timeSlice 0 = f 0) ∧
      (∃ W, IsOpen W ∧ A ⊆ W ∧ IsCompact Wᶜ ∧ (∀ t, ∀ x ∈ W, η (t, x) = x) ∧
        ∀ t, ∀ x ∈ W,
          (SmoothForm.mpullback (η.timeSlice t) (η.timeSlice t).contMDiff (ω t)).val x =
            (ω t).val x ∧
          VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (η.timeSlice t) (X t) x = X t x ∧
          (f t ∘ η.timeSlice t) x = f t x) ∧
      (∃ V ∈ 𝓝ˢ (f 0 ⁻¹' {d 0}), ∀ t, ∀ x ∈ V,
        (f t ∘ η.timeSlice t) x = f 0 x + (d t - d 0)) ∧
      (∀ t, (f t ∘ η.timeSlice t) ⁻¹' Iic (d t) = f 0 ⁻¹' Iic (d 0)) ∧
      ∀ t, criticalPoints 𝓘(ℝ, E) (f t) ⊆ A →
        criticalPoints 𝓘(ℝ, E) (f t ∘ η.timeSlice t) = criticalPoints 𝓘(ℝ, E) (f t) := by
  -- Extend the functions and the path to `ℝ` in the time variable.
  set F : ℝ → M → ℝ := fun s x ↦ timeExtend (fun p : unitInterval × M ↦ f p.1 p.2) (s, x)
  set e : ℝ → ℝ := fun s ↦ timeExtend (fun p : unitInterval × ℝ ↦ d p.1) (s, 0)
  have hFt (t : unitInterval) : F t = f t := funext fun x ↦ timeExtend_apply_coe _ t x
  have het (t : unitInterval) : e t = d t := timeExtend_apply_coe _ t 0
  have hF0 : F 0 = f 0 := by simpa using hFt 0
  have he0 : e 0 = d 0 := by simpa using het 0
  have hF : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞) fun p : ℝ × M ↦ F p.1 p.2 :=
    h.contMDiff_function.timeExtend
  have he : ContDiff ℝ (⊤ : ℕ∞) e := contMDiff_iff_contDiff.1 <|
    (ContMDiff.timeExtend (I := 𝓘(ℝ)) (hd.comp contMDiff_fst)).comp
      (contMDiff_id.prodMk contMDiff_const)
  obtain ⟨η, ⟨C, hC, hηC⟩, ⟨V, hV, hηV⟩, ⟨V', hV', hlev⟩, hsub⟩ :=
    exists_diffeotopy_comp_eq_add_of_isRegularValue hF
      (hF0 ▸ (h.isWeinsteinStructure 0).isProperMap) hK
      (fun t ht x hx ↦ by lift t to unitInterval using ht; rw [hFt, hF0]; exact hfK t x hx) he
      (fun t ht ↦ by lift t to unitInterval using ht; rw [hFt, het]; exact hreg t) hA
      (fun t ht x hx ↦ by lift t to unitInterval using ht; rw [hFt, het]; exact hAd t x hx)
  -- The open set that `η` fixes at every time.
  set W := interior V ∪ Cᶜ
  have hW : IsOpen W := isOpen_interior.union hC.isClosed.isOpen_compl
  have hηW (t : unitInterval) (x : M) (hx : x ∈ W) : η (t, x) = x :=
    hx.elim (fun hx ↦ hηV t x (interior_subset hx)) (hηC t x)
  have hηW' (t : unitInterval) (x : M) (hx : x ∈ W) : (f t ∘ η.timeSlice t) x = f t x := by
    rw [Function.comp_apply, η.timeSlice_apply, hηW t x hx]
  have hη0 : ⇑(η.timeSlice 0) = id := by rw [η.timeSlice_zero, Diffeomorph.coe_refl]
  refine ⟨η, h.pullback_diffeotopy η,
    ⟨SmoothForm.mpullback_eq_self_of_eq_id _ hη0 _,
      funext fun x ↦ VectorField.mpullback_apply_eq_self_of_eventuallyEq_id (by rw [hη0]) _,
      by rw [hη0, Function.comp_id]⟩,
    ⟨W, hW, subset_interior_iff_mem_nhdsSet.2 hV |>.trans subset_union_left,
      hC.of_isClosed_subset hW.isClosed_compl fun x hx ↦ by
        by_contra hxC; exact hx (Or.inr hxC),
      hηW, fun t x hx ↦ ⟨Diffeotopy.mpullback_timeSlice_apply_of_mem hW hηW _ t hx,
        Diffeotopy.vectorField_mpullback_timeSlice_apply_of_mem hW hηW _ t hx, hηW' t x hx⟩⟩,
    ⟨V', by rwa [hF0, he0] at hV', fun t x hx ↦ ?_⟩, fun t ↦ ?_, fun t hcA ↦ ?_⟩
  · have := hlev t x hx
    rwa [hFt, hF0, het, he0, ← η.timeSlice_apply] at this
  · have := hsub t
    rw [hFt, hF0, het, he0] at this
    rw [preimage_comp, ← this, preimage_image_eq _ (EquivLike.injective (η.timeSlice t))]
  · -- The critical points of `f t ∘ η_t` are the preimages of those of `f t`, which lie in `W`,
    -- where `η_t` is the identity.
    have hcW : criticalPoints 𝓘(ℝ, E) (f t) ⊆ W :=
      hcA.trans (subset_interior_iff_mem_nhdsSet.2 hV |>.trans subset_union_left)
    have hfix (x : M) (hx : x ∈ W) : η.timeSlice t x = x := by
      rw [η.timeSlice_apply]; exact hηW t x hx
    rw [(η.timeSlice t).isLocalDiffeomorph.criticalPoints_comp (by simp)]
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [mem_preimage, hfix x (hcW hx)]; exact hx⟩
    have hx' : η.timeSlice t x = x :=
      EquivLike.injective (η.timeSlice t) (hfix _ (hcW hx))
    rwa [mem_preimage, hx'] at hx

end IsWeinsteinHomotopy

end SymplecticGeometry

end
