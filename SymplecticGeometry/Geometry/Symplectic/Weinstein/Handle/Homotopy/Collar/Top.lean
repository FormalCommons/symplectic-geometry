/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.Collar.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.TimeExtension
import SymplecticGeometry.Order.Monotone.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# A scaled top above a homotopy with a fixed marked sublevel

Let `(ωt t, Xt t, Ft t)` be a Weinstein homotopy starting at `(ωt 0, Xt 0, f)`, and let `m < b`
be such that `f` has no critical point with value in `(m, b)`. Assume that near the level
`{f = m}` the functions only move by a constant, `Ft t = f + (d t - m)` on an open `V ⊇ {f = m}`
for a smooth path `d ≤ m`, and that `Ft t ≤ d t` on `{f ≤ m}`. This file replaces the homotopy
above a collar `{c' ≤ f ≤ c''}`, `m < c' < c'' < b`, by the constant structure `(ωt 0, Xt 0, f)`
with its form rescaled by `exp (C t)`, keeps it below `c'`, and puts no critical point on the
collar.

It applies `SymplecticGeometry.IsWeinsteinHomotopy.isWeinsteinHomotopy_collarForm` to the
Liouville forms of the homotopy, read as the slices of one form `Λ` on `ℝ × M`
(`SymplecticGeometry.IsWeinsteinHomotopy.exists_mpullback_eq_interior`), to the offset
`e t = d t - m`, to an antitone cut-off from `TauCeti.exists_contDiff_antitone_cutoff` and to the
constant `C` of `SymplecticGeometry.exists_forall_abs_mvfderiv_le_mul`. The levels `c' < c''`
are taken so close to `m` that `f ⁻¹' Icc m c''` lies in `V`: as `f` is proper it is a closed
map, so the levels whose whole fibre lies in `V` form an open set (`isClosedMap_iff_kernImage`)
around `m`.

## Main results

* `SymplecticGeometry.IsWeinsteinHomotopy.exists_mpullback_eq_interior`: the Liouville forms
  `ι_{Xt s} ωt s` of a Weinstein homotopy are the slices at `s ∈ [0, 1]` of one smooth form on
  `ℝ × M`.
* `SymplecticGeometry.IsWeinsteinHomotopy.exists_isWeinsteinHomotopy_exp_smul_above`: the
  homotopy with the scaled top.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back: Symplectic Geometry of
  Affine Complex Manifolds*][CieliebakEliashberg2012]
-/

public section

namespace SymplecticGeometry

open Set TauCeti
open scoped Manifold ContDiff Topology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

variable {ωt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M}
  {Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x} {Ft : unitInterval → M → ℝ}

/-- **The Liouville forms of a Weinstein homotopy as one form.** For a Weinstein homotopy
`(ωt t, Xt t, Ft t)`, there is a smooth one-form `Λ` on `ℝ × M` whose slice at each
`s ∈ [0, 1]` is the Liouville form `ι_{Xt s} ωt s`. -/
theorem IsWeinsteinHomotopy.exists_mpullback_eq_interior (hH : IsWeinsteinHomotopy ωt Xt Ft) :
    ∃ Λ : SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (ℝ × M) ℝ 1, ∀ (s : unitInterval) (x : M),
      (SmoothForm.mpullback (Prod.mk (s : ℝ)) (contMDiff_const.prodMk contMDiff_id) Λ).val x =
        RoughForm.interior (Xt s) (ωt s).val x := by
  let X : unitInterval → Cₛ^∞⟮𝓘(ℝ, E); E, TangentSpace 𝓘(ℝ, E) (M := M)⟯ :=
    fun t ↦ ⟨Xt t, (hH.isWeinsteinStructure t).contMDiff_field⟩
  obtain ⟨β, hβ, hβα⟩ := (hH.isSmoothFamily.interiorₗ (X := X) hH.contMDiff_field).exists_extend
  obtain ⟨Λ, hΛ⟩ := isSmoothFamily_def.1 hβ
  refine ⟨Λ, fun s x ↦ ?_⟩
  rw [hΛ, hβα, SmoothTwoForm.coe_interiorₗ, ContMDiffSection.coeFn_mk]

variable [T2Space M]

/-- **A scaled top above a homotopy with a fixed marked sublevel.** Let `(ωt t, Xt t, Ft t)` be
a Weinstein homotopy on a Hausdorff manifold with `Ft 0 = f`, and `m < b` levels such that `f`
has no critical point with value in `(m, b)`. Let `d` be a smooth path with `d t ≤ m`, let
`V ⊇ {f = m}` be open with `Ft t = f + (d t - m)` on `V`, and assume `Ft t ≤ d t` on `{f ≤ m}`.
Then there are `m < c' < c'' < b`, a constant `C` and a Weinstein homotopy
`(ω' t, X' t, G t)` with
* the same start `(ωt 0, Xt 0, f)`;
* `(ω' t, X' t, G t) = (ωt t, Xt t, Ft t)` at the points of `{f ≤ c'}`;
* `(ω' t, X' t, G t) = (exp (C t) • ωt 0, Xt 0, f)` at the points of `{f ≥ c''}`;
* `G t ≤ c''` on `{f ≤ c''}`, and `d t < G t` on `{f ≥ c'}`;
* every critical point of `G t` is a critical point of `Ft t` in `{f < c'}` or a critical point
  of `f` in `{f > c''}`. -/
theorem IsWeinsteinHomotopy.exists_isWeinsteinHomotopy_exp_smul_above
    (hH : IsWeinsteinHomotopy ωt Xt Ft) {f : M → ℝ} (hF₀ : Ft 0 = f) {m b : ℝ} (hmb : m < b)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo m b = ∅) {d : unitInterval → ℝ}
    (hd : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ d) (hdm : ∀ t, d t ≤ m) {V : Set M} (hV : IsOpen V)
    (hfV : f ⁻¹' {m} ⊆ V) (hFV : ∀ t, ∀ x ∈ V, Ft t x = f x + (d t - m))
    (hFd : ∀ t x, f x ≤ m → Ft t x ≤ d t) :
    ∃ c' c'' C : ℝ, m < c' ∧ c' < c'' ∧ c'' < b ∧
      ∃ (ω' : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M)
        (X' : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (G : unitInterval → M → ℝ),
        IsWeinsteinHomotopy ω' X' G ∧ ω' 0 = ωt 0 ∧ X' 0 = Xt 0 ∧ G 0 = f ∧
        (∀ t x, f x ≤ c' → (ω' t).val x = (ωt t).val x ∧ X' t x = Xt t x ∧ G t x = Ft t x) ∧
        (∀ t x, c'' ≤ f x → (ω' t).val x = Real.exp (C * t) • (ωt 0).val x ∧
          X' t x = Xt 0 x ∧ G t x = f x) ∧
        (∀ t x, f x ≤ c'' → G t x ≤ c'') ∧ (∀ t x, c' ≤ f x → d t < G t x) ∧
        ∀ t, criticalPoints 𝓘(ℝ, E) (G t) ⊆
          criticalPoints 𝓘(ℝ, E) (Ft t) ∩ f ⁻¹' Iio c' ∪ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioi c''
    := by
  obtain ⟨Λ, hΛ⟩ := hH.exists_mpullback_eq_interior
  have hW : IsWeinsteinStructure (ωt 0) (Xt 0) f := hF₀ ▸ hH.isWeinsteinStructure 0
  -- From here on `f` is bundled as a smooth map.
  obtain ⟨f, rfl⟩ : ∃ g : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ⇑g = f :=
    ⟨⟨f, (isGeneralizedMorse_iff.1 hW.isGeneralizedMorse).1⟩, ContMDiffMap.coeFn_mk _ _⟩
  -- The levels: the points whose fibre lies in `V` form an open set around `m`.
  have hU : kernImage f V ∈ 𝓝 m :=
    (isClosedMap_iff_kernImage.1 hW.isProperMap.isClosedMap hV).mem_nhds fun x hx ↦ hfV hx
  obtain ⟨u, hu, hIco⟩ := exists_Ico_subset_of_mem_nhds hU (exists_gt m)
  have hmu : m < min u b := lt_min hu hmb
  set c'' := (m + min u b) / 2 with hc''
  set c' := (m + c'') / 2 with hc'
  have h₁ : m < c' := by linarith
  have h₂ : c' < c'' := by linarith
  have h₃ : c'' < b := by linarith [min_le_right u b]
  have h₄ : c'' < u := by linarith [min_le_left u b]
  have hmV : f ⁻¹' Icc m c'' ⊆ V := fun x hx ↦ hIco ⟨hx.1, hx.2.trans_lt h₄⟩ rfl
  have hcV : f ⁻¹' Icc c' c'' ⊆ V := fun x hx ↦ hmV ⟨h₁.le.trans hx.1, hx.2⟩
  have hcrit' : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc c' c'' = ∅ :=
    eq_empty_of_subset_empty (hcrit ▸ inter_subset_inter_right _
      (preimage_mono (Icc_subset_Ioo h₁ h₃)))
  -- The offset and the cut-off.
  set e : unitInterval → ℝ := fun t ↦ d t - m with he_def
  have he : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ e := hd.sub contMDiff_const
  have he₀ (t : unitInterval) : e t ≤ 0 := sub_nonpos.2 (hdm t)
  have hFc' (t : unitInterval) (x : M) (hx : f x ≤ c') : Ft t x ≤ c' := by
    rcases le_or_gt (f x) m with hxm | hxm
    · linarith [hFd t x hxm, hdm t]
    · rw [hFV t x (hmV ⟨hxm.le, hx.trans h₂.le⟩)]
      linarith [hdm t]
  obtain ⟨χ₀, hχc, hχ, -, hχ0, hχ1, -⟩ := exists_contDiff_antitone_cutoff h₂ zero_le_one
  obtain ⟨χ, rfl⟩ : ∃ χ : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯, ⇑χ = χ₀ :=
    ⟨⟨χ₀, hχc.contMDiff⟩, ContMDiffMap.coeFn_mk _ _⟩
  -- The constant `C`.
  obtain ⟨C, hC⟩ := exists_forall_abs_mvfderiv_le_mul Λ (f.contMDiff.of_le (by simp))
    hW.isProperMap (c' := c') (c'' := c'')
    (fun s hs x _ ↦ by
      rw [← SmoothForm.mextDerivₗ_mpullback]
      exact hH.isInvertible_flat_mextDerivₗ_mpullback Λ hΛ hs x)
    (fun s hs x hx ↦ by
      rw [show moserField _ (-Λ) 1 s = Xt ⟨s, hs⟩ from funext (hH.moserField_neg_eq Λ hΛ hs)]
      exact (isGradientLikeAt_add_const_iff _).1
        (((hH.isWeinsteinStructure _).isGradientLike.isGradientLikeAt x).congr_of_eventuallyEq
          (EqOn.eventuallyEq_of_mem (hFV _) (hV.mem_nhds (hcV hx))).symm))
    hcrit'
  obtain ⟨hG, hω₀, hX₀, hlow, hhigh⟩ := hH.isWeinsteinHomotopy_collarForm Λ (C := C) hF₀ hΛ
    hcrit' (hC C le_rfl) hχ hχ1 hχ0 he he₀ hV hcV hFV hFc'
  refine ⟨c', c'', C, h₁, h₂, h₃, _, _, _, hG, hω₀, hX₀, ?_, fun t x hx ↦ ?_, fun t x hx ↦ ?_,
    fun t x hx ↦ collarFunction_le hχ h₂.le hχ0 (he₀ t) (hFc' t) hx, fun t x hx ↦ ?_,
    fun t ↦ criticalPoints_collarFunction_subset hcrit' hχ hχ1 hχ0 (he₀ t) hV hcV (hFV t)⟩
  · -- The start: `e 0 = 0` wherever the collar meets `V`, and `χ = 0` above `c''`.
    funext x
    rcases le_or_gt (f x) c' with h | h
    · rw [collarFunction_apply_of_le h, hF₀]
    rw [collarFunction_apply_of_lt h]
    rcases le_or_gt (f x) c'' with h' | h'
    · have h0 := hFV 0 x (hcV ⟨h.le, h'⟩)
      rw [hF₀] at h0
      have : e 0 = 0 := by simp only [he_def]; linarith
      rw [this, zero_mul, add_zero]
    · rw [hχ0 _ h'.le, mul_zero, add_zero]
  · obtain ⟨-, h₂', h₃'⟩ := hlow t x hx
    exact ⟨h₂', h₃', collarFunction_apply_of_le hx⟩
  · obtain ⟨-, h₂', h₃'⟩ := hhigh t x hx
    refine ⟨h₂', h₃', ?_⟩
    rw [collarFunction_apply_of_lt (h₂.trans_le hx), hχ0 _ hx, mul_zero, add_zero]
  · rcases le_or_gt (f x) c' with h | h
    · rw [collarFunction_apply_of_le h, hFV t x (hcV ⟨hx, h.trans h₂.le⟩)]
      linarith
    · rw [collarFunction_apply_of_lt h]
      have : e t ≤ e t * χ (f x) := by
        nlinarith [he₀ t, (Antitone.mem_Icc_of_eqOn_Iic_of_eqOn_Ici hχ hχ1 hχ0 (f x)).2]
      simp only [he_def] at this ⊢
      linarith

end SymplecticGeometry

end
