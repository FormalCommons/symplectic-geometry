/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.Collar
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.TimeExtension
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
map, so the values of `f` off `V` form a closed set that misses `m`.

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
  have hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f := (isGeneralizedMorse_iff.1 hW.isGeneralizedMorse).1
  let fC : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨f, hfs⟩
  -- The levels: the values of `f` off `V` form a closed set that misses `m`.
  have hU : (f '' Vᶜ)ᶜ ∈ 𝓝 m :=
    (hW.isProperMap.isClosedMap _ hV.isClosed_compl).isOpen_compl.mem_nhds
      fun ⟨x, hx, hxm⟩ ↦ hx (hfV hxm)
  obtain ⟨u, hu, hIco⟩ := exists_Ico_subset_of_mem_nhds hU (exists_gt m)
  have hmu : m < min u b := lt_min hu hmb
  set c'' := (m + min u b) / 2 with hc''
  set c' := (m + c'') / 2 with hc'
  have h₁ : m < c' := by linarith
  have h₂ : c' < c'' := by linarith
  have h₃ : c'' < b := by linarith [min_le_right u b]
  have h₄ : c'' < u := by linarith [min_le_left u b]
  have hmV : f ⁻¹' Icc m c'' ⊆ V := fun x hx ↦ by
    by_contra hxV
    exact hIco ⟨hx.1, hx.2.trans_lt h₄⟩ ⟨x, hxV, rfl⟩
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
  obtain ⟨χ₀, hχc, hχ, hχnn, hχ0, hχ1, -⟩ := exists_contDiff_antitone_cutoff h₂ zero_le_one
  let χ : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯ := ⟨χ₀, hχc.contMDiff⟩
  have hχle (r : ℝ) : χ₀ r ≤ 1 := by
    rcases le_or_gt r c' with hr | hr
    · exact (hχ1 r hr).le
    · exact (hχ hr.le).trans (hχ1 c' le_rfl).le
  -- The constant `C`.
  obtain ⟨C, hC⟩ := exists_forall_abs_mvfderiv_le_mul Λ (fC.contMDiff.of_le (by simp))
    hW.isProperMap (c' := c') (c'' := c'')
    (fun s hs x _ ↦ by
      rw [← SmoothForm.mextDerivₗ_mpullback]
      exact hH.isInvertible_flat_mextDerivₗ_mpullback Λ hΛ hs x)
    (fun s hs x hx ↦ by
      rw [show moserField _ (-Λ) 1 s = Xt ⟨s, hs⟩ from funext (hH.moserField_neg_eq Λ hΛ hs)]
      have hFx : Ft ⟨s, hs⟩ =ᶠ[𝓝 x] fun y ↦ f y + e ⟨s, hs⟩ := by
        filter_upwards [hV.mem_nhds (hcV hx)] with y hy using hFV _ y hy
      exact (isGradientLikeAt_add_const_iff _).1
        (((hH.isWeinsteinStructure _).isGradientLike.isGradientLikeAt x).congr_of_eventuallyEq
          hFx.symm))
    hcrit'
  obtain ⟨hG, hω₀, hX₀, hlow, hhigh⟩ := hH.isWeinsteinHomotopy_collarForm Λ (f := fC) (χ := χ)
    (C := C) hF₀ hΛ hcrit' (hC C le_rfl) hχ hχ1 hχ0 he he₀ hV hcV hFV hFc'
  -- On `V`, the functions are `f + e t * χ ∘ f`.
  have hGV (t : unitInterval) {y : M} (hy : y ∈ V) :
      (if f y ≤ c' then Ft t y else f y + e t * χ₀ (f y)) = f y + e t * χ₀ (f y) := by
    split_ifs with h
    · rw [hFV t y hy, hχ1 _ h, mul_one]
    · rfl
  refine ⟨c', c'', C, h₁, h₂, h₃, _, _, _, hG, hω₀, hX₀, ?_, fun t x hx ↦ ?_, fun t x hx ↦ ?_,
    fun t x hx ↦ ?_, fun t x hx ↦ ?_, fun t x hx ↦ ?_⟩
  · -- The start: `e 0 = 0` wherever the collar meets `V`, and `χ = 0` above `c''`.
    funext x
    simp only [fC, χ, ContMDiffMap.coeFn_mk]
    split_ifs with h
    · rw [hF₀]
    · rcases le_or_gt (f x) c'' with h' | h'
      · have h0 := hFV 0 x (hcV ⟨(not_le.1 h).le, h'⟩)
        rw [hF₀] at h0
        have : e 0 = 0 := by simp only [he_def]; linarith
        rw [this, zero_mul, add_zero]
      · rw [hχ0 _ h'.le, mul_zero, add_zero]
  · obtain ⟨-, h₂', h₃'⟩ := hlow t x hx
    exact ⟨h₂', h₃', ite_eq_left hx⟩
  · obtain ⟨-, h₂', h₃'⟩ := hhigh t x hx
    refine ⟨h₂', h₃', ?_⟩
    simp only [fC, χ, ContMDiffMap.coeFn_mk]
    rw [ite_eq_right (not_le.2 (h₂.trans_le hx)), hχ0 _ hx, mul_zero, add_zero]
  · simp only [fC, χ, ContMDiffMap.coeFn_mk]
    split_ifs with h
    · exact (hFc' t x h).trans h₂.le
    · nlinarith [he₀ t, hχnn (f x)]
  · simp only [fC, χ, ContMDiffMap.coeFn_mk]
    split_ifs with h
    · rw [hFV t x (hcV ⟨hx, h.trans h₂.le⟩)]
      linarith
    · have : e t ≤ e t * χ₀ (f x) := by nlinarith [he₀ t, hχle (f x)]
      simp only [he_def] at this ⊢
      linarith
  · -- Critical points: below `c'` those of `Ft t`, above `c''` those of `f`, none between.
    simp only [fC, χ, ContMDiffMap.coeFn_mk] at hx
    have hfc := hfs.continuous
    rcases lt_or_ge (f x) c' with h | h
    · refine Or.inl ⟨?_, h⟩
      have hev : (fun y ↦ if f y ≤ c' then Ft t y else f y + e t * χ₀ (f y)) =ᶠ[𝓝 x] Ft t := by
        filter_upwards [(isOpen_lt hfc continuous_const).mem_nhds h] with y hy
        exact ite_eq_left (show f y < c' from hy).le
      exact hev.mem_criticalPoints_iff.1 hx
    rcases lt_or_ge c'' (f x) with h' | h'
    · refine Or.inr ⟨?_, h'⟩
      have hev : (fun y ↦ if f y ≤ c' then Ft t y else f y + e t * χ₀ (f y)) =ᶠ[𝓝 x] f := by
        filter_upwards [(isOpen_lt continuous_const hfc).mem_nhds h'] with y hy
        have hy : c'' < f y := hy
        rw [ite_eq_right (not_le.2 (h₂.trans hy)), hχ0 _ hy.le, mul_zero, add_zero]
      exact hev.mem_criticalPoints_iff.1 hx
    · exfalso
      have hev : (fun y ↦ if f y ≤ c' then Ft t y else f y + e t * χ₀ (f y)) =ᶠ[𝓝 x]
          (fun r ↦ r + e t * χ₀ r) ∘ f := by
        filter_upwards [hV.mem_nhds (hcV ⟨h, h'⟩)] with y hy using hGV t hy
      have hh : HasDerivAt (fun r ↦ r + e t * χ₀ r) (1 + e t * deriv χ₀ (f x)) (f x) :=
        (hasDerivAt_id' _).add ((hχc.differentiable (by simp) _).hasDerivAt.const_mul (e t))
      rw [hev.mem_criticalPoints_iff, mem_criticalPoints, mvfderiv_scalar_comp
        (hfs.mdifferentiableAt (by simp)) hh.differentiableAt, hh.deriv] at hx
      have hpos : 0 < 1 + e t * deriv χ₀ (f x) := by
        nlinarith [mul_nonneg_of_nonpos_of_nonpos (he₀ t) (hχ.deriv_nonpos (x := f x))]
      exact eq_empty_iff_forall_notMem.1 hcrit x
        ⟨mem_criticalPoints.2 ((smul_eq_zero.1 hx).resolve_left hpos.ne'),
          h₁.trans_le h, h'.trans_lt h₃⟩

end SymplecticGeometry

end
