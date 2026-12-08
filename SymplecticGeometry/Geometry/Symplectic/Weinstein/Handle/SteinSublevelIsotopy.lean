/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import SymplecticGeometry.Geometry.Manifold.Morse.CriticalPoints
import SymplecticGeometry.Geometry.Manifold.Morse.Hessian
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.LocalPullback
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.SteinSublevel
import SymplecticGeometry.Geometry.Symplectic.Weinstein.SublevelIsotopy

/-!
# Across one critical level with a fixed marked sublevel

Let `(σ, X, f)` be a Weinstein structure on `M` which is the Stein structure of `f` for an almost
complex structure `J` on an open set around `{f ≤ l}`, with `l` a regular value of `f`, and let
`p` be the only critical point of `f` with value in `[l, b]`, nondegenerate. For levels `a < l`
and `m ∈ (f p, b]`,
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_preimage_Iic_eq`
gives a Weinstein homotopy `(ωt, Xt, ft)` from `(σ, X, f)` and a smooth path `d` of levels,
starting at `m` and staying in `(f p, m]`, such that `d t` is a regular value of `ft t` whose
sublevel `{ft t ≤ d t}` is `{f ≤ m}` at every time. Near the level `{f = m}` the function `ft t`
is `f + (d t - m)`; the homotopy is fixed near `{f ≤ a}` and off a compact set, it keeps
`ft t > a` where `f > a`, and creates no critical point. At the end, `p` lies below `d 1`, and the
structure is the Stein structure of `ft 1`, for an almost complex structure `J'` that equals `J`
near `{f ≤ a}`, on an open set around `{f ≤ m}`.

The proof is written for `l = 0`, and the general statement applies it to `f - l`, through
the lemmas that move Weinstein and Stein structures, critical points and regular values along
the addition of a constant to the function (such as
`SymplecticGeometry.isSteinStructureOn_sub_const_iff`). At the level `0`, it starts from the
homotopy of
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_sublevel_of_lt`
(`Handle/SteinSublevel.lean`), whose end is Stein around its sublevel `c₁`, with no critical
value of the end function in `[c₁, m]`. It joins that homotopy with the constant one at its end by
`SymplecticGeometry.IsWeinsteinHomotopy.trans_of_isRegularValue_of_notMem`, and takes the path
`d t = m - (m - c₁) * smoothTransition (2 t - 1)`, which is `m` on the first half of the join and
moves from `m` down to `c₁` on the constant second half. Then
`SymplecticGeometry.IsWeinsteinHomotopy.exists_diffeotopy_preimage_Iic_eq`
(`Weinstein/SublevelIsotopy.lean`) pulls the join back along a diffeotopy `η` that fixes the
moving sublevel, for the closed set `{f ≤ a} ∪ criticalPoints f`, on which no function of the
join takes the value `d t`. Since `η t` is a bijection that fixes this set, it maps its
complement into itself, which keeps the lower bound and the critical points. The almost complex
structure `J'` is the pullback of the end structure of the first theorem along `η 1`
(`SymplecticGeometry.IsSteinStructureOn.pullback`).

This is step 10 of the library's proof of Proposition 13.12 of [CieliebakEliashberg2012], with
the pullback of the almost complex structure of its step 12.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Set Filter TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- The step across one critical level with a fixed marked sublevel, at the regular level `0`.
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_preimage_Iic_eq` reads it at
an arbitrary regular level. -/
private theorem IsWeinsteinStructure.exists_homotopy_preimage_Iic_eq_zero
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}
    (hW : IsWeinsteinStructure σ X f) {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    {O : Opens M} (hS : IsSteinStructureOn J σ X f O) (hO : f ⁻¹' Iic 0 ⊆ O)
    (hl : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f 0) {b : ℝ} {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc 0 b = {p}) {a m : ℝ} (ha : a < 0)
    (hpm : f p < m) (hmb : m ≤ b) :
    ∃ (ωt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M)
      (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
      IsWeinsteinHomotopy ωt Xt ft ∧ ωt 0 = σ ∧ Xt 0 = X ∧ ft 0 = f ∧
      (∃ U ∈ 𝓝ˢ (f ⁻¹' Iic a), ∀ t, ∀ x ∈ U,
        (ωt t).val x = σ.val x ∧ Xt t x = X x ∧ ft t x = f x) ∧
      (∃ K : Set M, IsCompact K ∧ ∀ t, ∀ x ∉ K,
        (ωt t).val x = σ.val x ∧ Xt t x = X x ∧ ft t x = f x) ∧
      (∀ t x, a < f x → a < ft t x) ∧
      (∀ t, criticalPoints 𝓘(ℝ, E) (ft t) ⊆ criticalPoints 𝓘(ℝ, E) f) ∧
      ∃ d : unitInterval → ℝ, ContMDiff (𝓡∂ 1) 𝓘(ℝ) (⊤ : ℕ∞) d ∧ d 0 = m ∧
        (∀ t, f p < d t ∧ d t ≤ m) ∧
        (∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) (d t) ∧ ft t ⁻¹' Iic (d t) = f ⁻¹' Iic m) ∧
        ft 1 p < d 1 ∧
        (∃ V ∈ 𝓝ˢ (f ⁻¹' {m}), ∀ t, ∀ x ∈ V, ft t x = f x + (d t - m)) ∧
        ∃ (J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (O' : Opens M),
          f ⁻¹' Iic m ⊆ O' ∧ IsSteinStructureOn J' (ωt 1) (Xt 1) (ft 1) O' ∧
          ∃ G : Opens M, f ⁻¹' Iic a ⊆ G ∧
            ∀ x ∈ G, J'.toEndomorphism x = J.toEndomorphism x := by
  have hcont : Continuous f := hW.isGeneralizedMorse.contMDiff.continuous
  have hfp : 0 ≤ f p := (show p ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc 0 b from hcrit ▸ rfl).2.1
  /- Step 1: the homotopy of steps 1 to 9. -/
  obtain ⟨ωt, Xt, ft, hH, hω0, hX0, hf0, ⟨U, hU, hUfix⟩, hlow, ⟨K, B, hK, -, hKfix, hKim, hKreg⟩,
      hcritH, hmH, hmcrit, c₁, hpc₁, hc₁m, hp1, hcrit1, hcritf1, J₉, -, ⟨O₉, hO₉, hS₉⟩, hJ₉⟩ :=
    hW.exists_isWeinsteinHomotopy_isSteinStructureOn_sublevel_of_lt hS hO hl hp hcrit ha hpm hmb
  /- Step 2: the join with the constant homotopy at its end. -/
  obtain ⟨hG, hsl, hGfix, -, -⟩ :=
    hH.trans_of_isRegularValue_of_notMem (IsWeinsteinHomotopy.refl (hH.isWeinsteinStructure 1))
      rfl rfl rfl (bddAbove_Ioo (a := a) (b := B)) (C := K) (K := ∅)
      (fun t x hx ↦ by rw [hω0, hX0, hf0]; exact hKfix t x hx) (fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩)
      hKim (fun _ ↦ by simp) (fun c hc hcS ↦ hKreg c (hf0 ▸ hc) hcS)
      (fun c hc hcS _ ↦ hKreg c (hf0 ▸ hc) hcS 1)
  set Ω := collaredConcat ωt fun _ ↦ ωt 1 with hΩ
  set Y := collaredConcat Xt fun _ ↦ Xt 1 with hY
  set g := collaredConcat ft fun _ ↦ ft 1 with hg
  -- Each time slice of the join is one of the first homotopy.
  have hslice (t : unitInterval) : ∃ s, Ω t = ωt s ∧ Y t = Xt s ∧ g t = ft s := by
    obtain h | ⟨_, h⟩ := hsl t
    exacts [h, ⟨1, h⟩]
  have hgU (t : unitInterval) (x : M) (hx : x ∈ U) :
      (Ω t).val x = σ.val x ∧ Y t x = X x ∧ g t x = f x := by
    obtain ⟨s, h₁, h₂, h₃⟩ := hslice t
    rw [h₁, h₂, h₃]
    exact hUfix s x hx
  have hgK (t : unitInterval) (x : M) (hx : x ∉ K) :
      (Ω t).val x = σ.val x ∧ Y t x = X x ∧ g t x = f x := by
    have h := hGfix t x (by simpa using hx)
    rwa [hω0, hX0, hf0] at h
  have hglow (t : unitInterval) (x : M) (hx : a < f x) : a < g t x := by
    obtain ⟨s, -, -, h₃⟩ := hslice t
    rw [h₃]
    exact hlow s x hx
  have hgcrit (t : unitInterval) : criticalPoints 𝓘(ℝ, E) (g t) ⊆ criticalPoints 𝓘(ℝ, E) f := by
    obtain ⟨s, -, -, h₃⟩ := hslice t
    rw [h₃]
    exact hcritH s
  have hg0 : g 0 = f := by rw [hg, collaredConcat_zero, hf0]
  have hg1 : g 1 = ft 1 := by rw [hg, collaredConcat_one]
  /- Step 3: the path of the marked level, `m` on the first half and down to `c₁` on the
  second. -/
  set d : unitInterval → ℝ := fun t ↦ m - (m - c₁) * Real.smoothTransition (2 * t - 1) with hd
  have hdsmooth : ContMDiff (𝓡∂ 1) 𝓘(ℝ) (⊤ : ℕ∞) d :=
    (contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))).contMDiff.comp
      contMDiff_subtypeVal_Icc
  have hd_of_le (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) : d t = m := by
    simp only [hd, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * (t : ℝ) - 1 ≤ 0),
      mul_zero, sub_zero]
  have hd_mem (t : unitInterval) : d t ∈ Icc c₁ m := by
    have h0 := Real.smoothTransition.nonneg (2 * (t : ℝ) - 1)
    have h1 := Real.smoothTransition.le_one (2 * (t : ℝ) - 1)
    constructor <;> simp only [hd] <;> nlinarith
  have hd0 : d 0 = m := hd_of_le 0 (by simp)
  have hd1 : d 1 = c₁ := by
    simp only [hd, Set.Icc.coe_one, Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤
      2 * 1 - 1)]
    ring
  -- On the second half the join is its end, which has no critical value in `[c₁, m]`.
  have hg_of_lt (t : unitInterval) (ht : ¬(t : ℝ) ≤ 1 / 2) : g t = ft 1 := by
    rw [hg, collaredConcat_of_lt (not_le.1 ht)]
  have hgreg (t : unitInterval) : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (g t) (d t) := by
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [hd_of_le t ht, hg, collaredConcat_of_le ht]
      exact hmH _
    · rw [hg_of_lt t ht]
      exact isRegularValue_iff_notMem_image_criticalPoints.2 fun ⟨x, hx, hxd⟩ ↦
        hcrit1 x hx (hxd ▸ hd_mem t)
  /- Step 4: the diffeotopy, for the closed set `A = {f ≤ a} ∪ criticalPoints f`. -/
  set A := f ⁻¹' Iic a ∪ criticalPoints 𝓘(ℝ, E) f
  have hAc : IsClosed A := (isClosed_Iic.preimage hcont).union
    (TauCeti.isClosed_criticalPoints (hW.isGeneralizedMorse.contMDiff.of_le (by simp)))
  have hAd (t : unitInterval) (x : M) (hx : x ∈ A) : g t x ≠ d t := by
    rcases hx with hx | hx
    · rw [(hgU t x (subset_of_mem_nhdsSet hU hx)).2.2]
      exact (by linarith [mem_Iic.1 hx, (hd_mem t).1] : f x < d t).ne
    · by_cases ht : (t : ℝ) ≤ 1 / 2
      · rw [hd_of_le t ht, hg, collaredConcat_of_le ht]
        exact hmcrit _ x hx
      · rw [hg_of_lt t ht]
        exact fun h ↦ hcritf1 x hx (h ▸ hd_mem t)
  obtain ⟨η, hHη, ⟨hη0ω, hη0X, hη0f⟩, ⟨W, hWo, hAW, hWc, hηW, hWdata⟩, ⟨V, hV, hVeq⟩, hpre,
      hcritη⟩ :=
    hG.exists_diffeotopy_preimage_Iic_eq hK
      (fun t x hx ↦ by rw [hg0]; exact (hgK t x hx).2.2) hdsmooth hgreg hAc hAd
  rw [hg0, hd0] at hV hVeq hpre
  -- `η t` fixes `W`, so a point that it moves into `W` is fixed.
  have hfix (t : unitInterval) (x : M) (hx : η.timeSlice t x ∈ W) : η.timeSlice t x = x :=
    EquivLike.injective (η.timeSlice t) ((η.timeSlice_apply t _).trans (hηW t _ hx))
  have hfixW (t : unitInterval) (x : M) (hx : x ∈ W) : η.timeSlice t x = x := by
    rw [η.timeSlice_apply]; exact hηW t x hx
  have hWnhds : W ∈ 𝓝ˢ (f ⁻¹' Iic a) := hWo.mem_nhdsSet.2 (subset_union_left.trans hAW)
  have hpW : p ∈ W := hAW (Or.inr hp.mem_criticalPoints)
  refine ⟨_, _, _, hHη, hη0ω.trans (by rw [hΩ, collaredConcat_zero, hω0]),
    hη0X.trans (by rw [hY, collaredConcat_zero, hX0]), hη0f.trans hg0,
    ⟨U ∩ W, inter_mem hU hWnhds, fun t x hx ↦ ?_⟩, ⟨K ∪ Wᶜ, hK.union hWc, fun t x hx ↦ ?_⟩,
    fun t x hx ↦ ?_, fun t ↦ ?_, d, hdsmooth, hd0, fun t ↦ ⟨hpc₁.trans_le (hd_mem t).1,
    (hd_mem t).2⟩, fun t ↦ ⟨((η.timeSlice t).isRegularValue_comp_iff (by simp)).2 (hgreg t),
    hpre t⟩, ?_, ⟨V, hV, hVeq⟩,
    SmoothAlmostComplexStructure.localPullback (η.timeSlice 1).isLocalDiffeomorph J₉,
    O₉.comap ⟨η.timeSlice 1, (η.timeSlice 1).continuous⟩, fun x hx ↦ ?_, ?_,
    ⟨interior {x | J₉.toEndomorphism x = J.toEndomorphism x}, isOpen_interior⟩ ⊓ ⟨W, hWo⟩,
    fun x hx ↦ ⟨subset_interior_iff_mem_nhdsSet.2 hJ₉ hx, hAW (Or.inl hx)⟩, fun x hx ↦ ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hWdata t x hx.2
    rw [h₁, h₂, h₃]
    exact hgU t x hx.1
  · rw [mem_union, not_or, mem_compl_iff, not_not] at hx
    obtain ⟨h₁, h₂, h₃⟩ := hWdata t x hx.2
    rw [h₁, h₂, h₃]
    exact hgK t x hx.1
  · -- `η t` maps the complement of `{f ≤ a}` into itself.
    refine hglow t _ (lt_of_not_ge fun h ↦ ?_)
    rw [hfix t x (hAW (Or.inl h))] at h
    exact (not_le.2 hx) h
  · rw [hcritη t ((hgcrit t).trans subset_union_right)]
    exact hgcrit t
  · rw [Function.comp_apply, hfixW 1 p hpW, hg1, hd1]
    exact hp1
  · -- `η 1` carries `{f ≤ m}` onto `{ft 1 ≤ c₁}`, which `O₉` contains.
    have hx' : x ∈ (g 1 ∘ η.timeSlice 1) ⁻¹' Iic (d 1) := by rw [hpre 1]; exact hx
    rw [hg1, hd1] at hx'
    exact hO₉ hx'
  · rw [hΩ, hY, hg, collaredConcat_one, collaredConcat_one, collaredConcat_one]
    exact hS₉.pullback (η.timeSlice 1).isLocalDiffeomorph
  · -- Near a point of `W` the diffeomorphism `η 1` is the identity.
    have hev : ⇑(η.timeSlice 1) =ᶠ[𝓝 x] id :=
      eventually_of_mem (hWo.mem_nhds hx.2) fun y hy ↦ hfixW 1 y hy
    rw [SmoothAlmostComplexStructure.localPullback_toEndomorphism_of_eventuallyEq_id _ _ hev]
    exact interior_subset hx.1

/-- **A Weinstein homotopy across one critical level with a fixed marked sublevel.** Let
`(σ, X, f)` be a Weinstein structure on a Hausdorff manifold which is the Stein structure of `f`
for `J` on an open set `O ⊇ {f ≤ l}`, with `l` a regular value of `f`, and let `p` be a
nondegenerate critical point that is the only critical point of `f` with value in `[l, b]`. Let
`a < l` and `f p < m ≤ b`.

Then there is a Weinstein homotopy `(ωt, Xt, ft)` starting at `(σ, X, f)` such that
* it is fixed on a neighbourhood of `{f ≤ a}` and off a compact set, and `a < ft t x` wherever
  `a < f x`;
* the critical points of every `ft t` are critical points of `f`;
* there is a smooth path `d` with `d 0 = m` and `f p < d t ≤ m`, `d t` a regular value of `ft t`
  with `{ft t ≤ d t} = {f ≤ m}` at every time, and `ft 1 p < d 1`;
* on a neighbourhood of the level `{f = m}`, `ft t = f + (d t - m)` at every time;
* there are an almost complex structure `J'` and an open set `O' ⊇ {f ≤ m}` on which
  `(ωt 1, Xt 1, ft 1)` is the Stein structure of `ft 1` for `J'`, and `J' = J` on an open set
  containing `{f ≤ a}`. -/
theorem IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_preimage_Iic_eq
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}
    (hW : IsWeinsteinStructure σ X f) {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    {O : Opens M} (hS : IsSteinStructureOn J σ X f O) {l : ℝ} (hO : f ⁻¹' Iic l ⊆ O)
    (hl : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f l) {b : ℝ} {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc l b = {p}) {a m : ℝ} (ha : a < l)
    (hpm : f p < m) (hmb : m ≤ b) :
    ∃ (ωt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M)
      (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
      IsWeinsteinHomotopy ωt Xt ft ∧ ωt 0 = σ ∧ Xt 0 = X ∧ ft 0 = f ∧
      (∃ U ∈ 𝓝ˢ (f ⁻¹' Iic a), ∀ t, ∀ x ∈ U,
        (ωt t).val x = σ.val x ∧ Xt t x = X x ∧ ft t x = f x) ∧
      (∃ K : Set M, IsCompact K ∧ ∀ t, ∀ x ∉ K,
        (ωt t).val x = σ.val x ∧ Xt t x = X x ∧ ft t x = f x) ∧
      (∀ t x, a < f x → a < ft t x) ∧
      (∀ t, criticalPoints 𝓘(ℝ, E) (ft t) ⊆ criticalPoints 𝓘(ℝ, E) f) ∧
      ∃ d : unitInterval → ℝ, ContMDiff (𝓡∂ 1) 𝓘(ℝ) (⊤ : ℕ∞) d ∧ d 0 = m ∧
        (∀ t, f p < d t ∧ d t ≤ m) ∧
        (∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) (d t) ∧ ft t ⁻¹' Iic (d t) = f ⁻¹' Iic m) ∧
        ft 1 p < d 1 ∧
        (∃ V ∈ 𝓝ˢ (f ⁻¹' {m}), ∀ t, ∀ x ∈ V, ft t x = f x + (d t - m)) ∧
        ∃ (J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (O' : Opens M),
          f ⁻¹' Iic m ⊆ O' ∧ IsSteinStructureOn J' (ωt 1) (Xt 1) (ft 1) O' ∧
          ∃ G : Opens M, f ⁻¹' Iic a ⊆ G ∧
            ∀ x ∈ G, J'.toEndomorphism x = J.toEndomorphism x := by
  -- Translate `f` by `l` and apply the statement at the level `0` to `f - l`.
  have hIic (c : ℝ) : (fun x ↦ f x - l) ⁻¹' Iic (c - l) = f ⁻¹' Iic c := by ext; simp
  have hIcc : (fun x ↦ f x - l) ⁻¹' Icc 0 (b - l) = f ⁻¹' Icc l b := by ext; simp
  have hsing : (fun x ↦ f x - l) ⁻¹' {m - l} = f ⁻¹' {m} := by ext; simp
  obtain ⟨ωt, Xt, ft, hH, hω0, hX0, hf0, ⟨U, hU, hUfix⟩, ⟨K, hK, hKfix⟩, hlow, hcritH, d, hd,
      hd0, hdm, hreg, hp1, ⟨V, hV, hVeq⟩, J', O', hO', hS', G, hG, hJ'⟩ :=
    IsWeinsteinStructure.exists_homotopy_preimage_Iic_eq_zero
      ((isWeinsteinStructure_sub_const_iff l).2 hW) ((isSteinStructureOn_sub_const_iff l).2 hS)
      (by rw [← sub_self l, hIic]; exact hO) (by simpa using hl)
      ((isManifoldNondegenerateCriticalPoint_sub_const_iff l).2 hp)
      (by rw [criticalPoints_sub_const, hIcc]; exact hcrit) (a := a - l) (m := m - l)
      (by linarith) (by simpa using hpm) (by linarith)
  rw [hIic] at hU hO' hG
  rw [hsing] at hV
  refine ⟨ωt, Xt, fun t x ↦ ft t x + l, (isWeinsteinHomotopy_add_const_iff l).2 hH, hω0, hX0,
    funext fun x ↦ by simp [hf0], ⟨U, hU, fun t x hx ↦ ?_⟩, ⟨K, hK, fun t x hx ↦ ?_⟩,
    fun t x hx ↦ by linarith [hlow t x (by simpa using hx)], fun t ↦ by
      rw [criticalPoints_add_const, ← criticalPoints_sub_const f l]; exact hcritH t,
    fun t ↦ d t + l, hd.add contMDiff_const, by simp [hd0], fun t ↦ ?_, fun t ↦ ⟨?_, ?_⟩,
    by simpa using hp1, ⟨V, hV, fun t x hx ↦ ?_⟩, J', O', hO', ?_, G, hG, hJ'⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hUfix t x hx
    exact ⟨h₁, h₂, by simp [h₃]⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hKfix t x hx
    exact ⟨h₁, h₂, by simp [h₃]⟩
  · obtain ⟨h₁, h₂⟩ := hdm t
    constructor <;> simp only at h₁ h₂ ⊢ <;> linarith
  · simpa using (hreg t).1
  · ext x
    simpa using congrArg (x ∈ ·) (hreg t).2
  · simp only [hVeq t x hx]
    ring
  · exact (isSteinStructureOn_add_const_iff l).2 hS'

end SymplecticGeometry

end
