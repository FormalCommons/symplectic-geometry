/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import SymplecticGeometry.Geometry.Manifold.Morse.BirthDeath.Basic
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.SteinSurround
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.SurroundAlmostComplex
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.SurroundConjugation
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.SurroundFunction

/-!
# A Weinstein homotopy across one critical level that ends Stein near a sublevel set

Let `(σ, X, f)` be a Weinstein structure on `M` which is the Stein structure of `f` for an almost
complex structure `J` on an open set around `{f ≤ 0}`, with `0` a regular value of `f`, and let
`p` be the only critical point of `f` with value in `[0, b]`, nondegenerate. For levels `a < 0`
and `m ∈ (f p, b)`,
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_sublevel_of_lt`
gives a Weinstein homotopy `(ωt, Xt, ft)` starting at `(σ, X, f)` such that

* it is fixed on a neighbourhood of `{f ≤ a}`, and `ft t > a` wherever `f > a`;
* it is fixed off a compact set `K` on which `f > a`, and for some `B`, every `ft t` maps `K`
  into `(a, B)` and keeps every regular value of `f` outside `(a, B)` regular; these are the
  hypotheses of `SymplecticGeometry.IsWeinsteinHomotopy.trans_of_isRegularValue_of_notMem`;
* every critical point of every `ft t` is one of `f`, and `m` is a regular value of every `ft t`;
* for some `c₁ ∈ (f p, m)`, `ft 1 p < c₁` and `ft 1` has no critical value in `[c₁, m]`;
* there are an almost complex structure `J₉` on `M`, compatible with `ωt 1`, and an open set
  around `{ft 1 ≤ c₁}` on which the end structure is the Stein structure of `ft 1` for `J₉`, and
  `J₉ = J` near `{f ≤ a}`.

The proof chains four results of this folder. The relative surrounding
`SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_eqOn_steinSurround`
(`Handle/SteinSurround.lean`) gives the first homotopy and a Stein structure that agrees with
its end near the stable sets;
`SymplecticGeometry.IsWeinsteinStructure.exists_isSteinStructureOn_conjugation`
(`Handle/SurroundConjugation.lean`) conjugates the end onto it;
`SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_sublevel_of_isRegularValue`
(`Handle/SurroundFunction.lean`) changes the function so that its sublevel `c₁` is that of the
conjugated function; and
`SymplecticGeometry.IsWeinsteinStructure.exists_isSteinStructureOn_restrictOpen_localPullback`
(`Handle/SurroundAlmostComplex.lean`) gives `J₉`. The two homotopies are glued by
`SymplecticGeometry.IsWeinsteinHomotopy.trans_of_isRegularValue_of_notMem`, with the bounded set
`(a, B)`.

The levels: as `f` is proper and generalized Morse, it has finitely many critical points in
`f ⁻¹' [-1, 0]`, none at the regular value `0`, so none with value in `(-s, 0]` for some
`s > 0`. The `ε` of the surrounding is taken below `f p`, `m - f p`, `s / 12` and `-a / 3`.

This is steps 1 to 9 of the library's proof of Proposition 13.12 of [CieliebakEliashberg2012],
which follows the proof of their Theorem 13.6 with a point as parameter space.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Set Filter TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- **A Weinstein homotopy across one critical level, ending Stein near a sublevel set.** Let
`(σ, X, f)` be a Weinstein structure on a Hausdorff manifold which is the Stein structure of `f`
for `J` on an open set `O ⊇ {f ≤ 0}`, with `0` a regular value of `f`, and let `p` be a
nondegenerate critical point that is the only critical point of `f` with value in `[0, b]`. Let
`a < 0` and `f p < m < b`.

Then there is a Weinstein homotopy `(ωt, Xt, ft)` starting at `(σ, X, f)` such that
* it is fixed on a neighbourhood of `{f ≤ a}`, and `a < ft t x` wherever `a < f x`;
* it is fixed off a compact set `K` on which `a < f`, and for some `B`, each `ft t` maps `K` into
  `(a, B)` and keeps every regular value of `f` outside `(a, B)` regular;
* the critical points of every `ft t` are critical points of `f`, and `m` is a regular value of
  every `ft t`;
* there is `c₁` with `f p < c₁ < m` and `ft 1 p < c₁`, such that `ft 1` has no critical value in
  `[c₁, m]`, and an almost complex structure `J₉` compatible with `ωt 1`, such that
  `(ωt 1, Xt 1, ft 1)` is the Stein structure of `ft 1` for `J₉` on an open set containing
  `{ft 1 ≤ c₁}`, and `J₉ = J` near `{f ≤ a}`. -/
theorem IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_sublevel_of_lt
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}
    (hW : IsWeinsteinStructure σ X f) {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    {O : Opens M} (hS : IsSteinStructureOn J σ X f O) (hO : f ⁻¹' Iic 0 ⊆ O)
    (hl : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f 0) {b : ℝ} {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc 0 b = {p}) {a m : ℝ} (ha : a < 0)
    (hpm : f p < m) (hmb : m < b) :
    ∃ (ωt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M)
      (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
      IsWeinsteinHomotopy ωt Xt ft ∧ ωt 0 = σ ∧ Xt 0 = X ∧ ft 0 = f ∧
      (∃ U ∈ 𝓝ˢ (f ⁻¹' Iic a), ∀ t, ∀ x ∈ U,
        (ωt t).val x = σ.val x ∧ Xt t x = X x ∧ ft t x = f x) ∧
      (∀ t x, a < f x → a < ft t x) ∧
      (∃ (K : Set M) (B : ℝ), IsCompact K ∧ (∀ x ∈ K, a < f x) ∧
        (∀ t, ∀ x ∉ K, (ωt t).val x = σ.val x ∧ Xt t x = X x ∧ ft t x = f x) ∧
        (∀ t, ft t '' K ⊆ Ioo a B) ∧
        ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Ioo a B →
          ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c) ∧
      (∀ t, criticalPoints 𝓘(ℝ, E) (ft t) ⊆ criticalPoints 𝓘(ℝ, E) f) ∧
      (∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) m) ∧
      ∃ c₁, f p < c₁ ∧ c₁ < m ∧ ft 1 p < c₁ ∧
        (∀ x ∈ criticalPoints 𝓘(ℝ, E) (ft 1), ft 1 x ∉ Icc c₁ m) ∧
      ∃ J₉ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M, (ωt 1).Compatible J₉ ∧
        (∃ O₉ : Opens M, {x | ft 1 x ≤ c₁} ⊆ O₉ ∧
          IsSteinStructureOn J₉ (ωt 1) (Xt 1) (ft 1) O₉) ∧
        ∀ᶠ x in 𝓝ˢ (f ⁻¹' Iic a), J₉.toEndomorphism x = J.toEndomorphism x := by
  have hcont : Continuous f := hW.isGeneralizedMorse.contMDiff.continuous
  have hpc : p ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc 0 b := hcrit ▸ rfl
  have hfp : 0 < f p := lt_of_le_of_ne hpc.2.1 fun h ↦
    isRegularValue_iff_notMem_image_criticalPoints.1 hl ⟨p, hpc.1, h.symm⟩
  /- Step 1, the levels. No critical value of `f` lies in `(-s, 0]`, as there are finitely many
  in `[-1, 0]` and `0` is not one. -/
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1
    (((hW.isGeneralizedMorse.finite_criticalPoints_inter
      (hW.isProperMap.isCompact_preimage (isCompact_Icc (a := -1) (b := 0)))).image
        f).isClosed.isOpen_compl) 0 fun ⟨x, hx, hx0⟩ ↦
      isRegularValue_iff_notMem_image_criticalPoints.1 hl ⟨x, hx.1, hx0⟩
  set s := min δ 1
  have hs0 : 0 < s := lt_min hδ one_pos
  have hsδ : s ≤ δ := min_le_left _ _
  have hs1 : s ≤ 1 := min_le_right _ _
  have hcritf (x : M) (hx : x ∈ criticalPoints 𝓘(ℝ, E) f) (hfx : f x ∈ Icc (-s / 2) b) :
      x = p := by
    rcases lt_or_ge (f x) 0 with h | h
    · refine (hδV ?_ ⟨x, ⟨hx, by linarith [hfx.1], h.le⟩, rfl⟩).elim
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt]
      constructor <;> linarith [hfx.1]
    · have hx' : x ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc 0 b := ⟨hx, h, hfx.2⟩
      rw [hcrit] at hx'
      exact hx'
  set ε := min (min (f p / 2) ((m - f p) / 2)) (min (s / 24) (-a / 6))
  have hε1 : ε ≤ f p / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ (m - f p) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ s / 24 := (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : ε ≤ -a / 6 := (min_le_right _ _).trans (min_le_right _ _)
  have hε0 : 0 < ε := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith)
    (by linarith))
  set aS := (a + -3 * ε) / 2 with haS
  /- Steps 2 to 7: the relative surrounding of the Stein germ along the stable disc. -/
  obtain ⟨ωt, Xt, ft, hH, hω0, hX0, hf0, C, hC, hCf, hCfix, hCcrit, hCim, hCreg, σ₁, X₁, f₁,
      hW₁, K₁, -, -, -, -, -, hpf₁, hf₁p, k, -, -, ι, r, -, hι0, -, -, -, -, -, N', -, -, hpN',
      -, hN', J', U', -, -, -, -, -, G', -, -, hG', hJ'G', ψ', c₀, hc₀, W, σS, XS, hSW, hKW,
      O₈, hO₈, hO₈W, hO₈sub, hSE, hψ', hcritW⟩ :=
    hW.exists_isWeinsteinHomotopy_eqOn_steinSurround hS hO hp hfp (a₁ := -s / 2) (a₂ := -s / 4)
      (by linarith) hε0 (by linarith) (by linarith)
      fun x hx ↦ hcritf x hx.1 ⟨hx.2.1, by linarith [hx.2.2]⟩
  set hE := hH.isWeinsteinStructure 1
  have hEcont : Continuous (ft 1) := hE.isGeneralizedMorse.contMDiff.continuous
  have hoff (x : M) (hx : f x ≤ -ε) : x ∉ C := fun hxC ↦ (not_le.2 (hCf x hxC)) hx
  have hoffE (x : M) (hx : ft 1 x ≤ -ε) : x ∉ C := fun hxC ↦
    (not_le.2 (hCim 1 ⟨x, hxC, rfl⟩).1) hx
  have hlow1 (t : unitInterval) (x : M) (hx : a < f x) : a < ft t x := by
    by_cases hxC : x ∈ C
    · linarith [(hCim t ⟨x, hxC, rfl⟩).1]
    · rw [(hCfix t x hxC).2.2]
      exact hx
  /- Step 8, the conjugation, at the level `-2 * ε`. -/
  have ha' (x : W) (hx : ψ' x < -2 * ε) : ft 1 x < -2 * ε := by
    have hfx : f x < -2 * ε := (Set.ext_iff.1 hψ' x).1 hx
    rw [(hCfix 1 x (hoff x (by linarith))).2.2]
    exact hfx
  have ha'O : {x | ft 1 x < -2 * ε} ⊆ O₈ := fun x hx ↦ by
    have hfx : ft 1 x < -2 * ε := hx
    have hxC := hoffE x (by linarith)
    rw [(hCfix 1 x hxC).2.2] at hfx
    exact hO₈sub (Or.inl (Or.inl hfx))
  obtain ⟨R, h, hh, θ, -, -, hSR, -, -, hgrad, hlow, hcritθ, hcritE, ha'θ, hcpt⟩ :=
    hE.exists_isSteinStructureOn_conjugation hSW hKW hO₈ hO₈W hSE hcritW ha' ha'O
  -- The point `p` is a critical point of the end function, in `O₈`, with the same value.
  have hEp : ft 1 p = f p := (hN' p hpN').2.2.trans hf₁p
  have hpE : p ∈ criticalPoints 𝓘(ℝ, E) (ft 1) :=
    ((hE.isGradientLike.isGradientLikeAt p).eq_zero_iff).1 (by
      rw [(hN' p hpN').2.1]
      exact (hW₁.isGradientLike.isGradientLikeAt p).eq_zero_iff.2 hpf₁.mem_criticalPoints)
  obtain ⟨hpR, -, hθp⟩ := hcritE p hpE (hO₈sub (Or.inr ⟨0, by simp, hι0⟩))
  have hpcrit (x : M) (hx : x ∈ criticalPoints 𝓘(ℝ, E) (ft 1)) (hxm : ft 1 x ∈ Icc (-2 * ε) m) :
      x = p := by
    refine hcritf x (hCcrit 1 hx) ?_
    by_cases hxC : x ∈ C
    · have h0 := hCim 0 ⟨x, hxC, rfl⟩
      rw [hf0] at h0
      exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
    · rw [(hCfix 1 x hxC).2.2] at hxm
      exact ⟨by linarith [hxm.1], by linarith [hxm.2]⟩
  have hmf : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f m :=
    isRegularValue_iff_notMem_image_criticalPoints.2 fun ⟨x, hx, hxm⟩ ↦ by
      have hxp := hcritf x hx ⟨by linarith, by linarith⟩
      rw [hxp] at hxm
      linarith
  have hmE (t : unitInterval) : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) m :=
    hCreg m hmf (fun h ↦ by linarith [h.2]) t
  /- Step 8, the function, with `f p < c₁ < c₂ ≤ c₀` and `c₂ < c₄ < m`. -/
  set d := min c₀ m
  have hd₀ : d ≤ c₀ := min_le_left _ _
  have hdm : d ≤ m := min_le_right _ _
  have hpd : f p < d := lt_min hc₀ hpm
  set c₁ := f p + (d - f p) / 4 with hc₁
  set c₂ := f p + (d - f p) / 2 with hc₂
  set c₄ := (c₂ + m) / 2 with hc₄
  have hc₂₀ : c₂ ≤ c₀ := by linarith
  obtain ⟨F, hF, hF0, hFa, hFa', -, ⟨C', hC', hC'fix⟩, hFreg, hFm, hF1, hF1s, hF1crit, hF1p⟩ :=
    hE.exists_isWeinsteinHomotopy_sublevel_of_isRegularValue (contMDiffOn_univ.1 hSR.contMDiffOn)
      (fun y _ ↦ hgrad y) (a := aS) (a' := -2 * ε) (c₁ := c₁) (c₂ := c₂) (c₄ := c₄)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (hmE 1)
      (fun x hx ↦ ⟨(hlow x hx).1, (hlow x hx).2.2⟩) ha'θ (hcpt c₂ hc₂₀)
      (fun y hy hyc ↦ (hcritθ y hy (hyc.trans hc₂₀)).2) hpR hθp.self_of_nhds (by linarith)
      hpcrit
  have hFge (t : unitInterval) (x : M) (hx : aS ≤ ft 1 x) : aS ≤ F t x := by
    rcases le_or_gt (ft 1 x) aS with h' | h'
    · rw [hFa t x h']
      exact hx
    · exact (hFa' t x h').le
  /- Step 9, the almost complex structure. -/
  have hLow (x : M) (hx : f x < aS) :
      ∃ hx : x ∈ R, (h ⟨x, hx⟩ : M) = x ∧ θ x = ft 1 x ∧ ft 1 x = f x := by
    have hxC := hoff x (by linarith)
    have hE' : ft 1 x < -2 * ε := by rw [(hCfix 1 x hxC).2.2]; linarith
    obtain ⟨hxR, hhx, hθx⟩ := hlow x hE'
    exact ⟨hxR, hhx, hθx, (hCfix 1 x hxC).2.2⟩
  have hU : {x | f x < aS} ∈ 𝓝ˢ (f ⁻¹' Iic a) :=
    (isOpen_lt hcont continuous_const).mem_nhdsSet.2 fun x hx ↦ by
      have hx' : f x ≤ a := hx
      change f x < aS
      linarith
  obtain ⟨J₉, hJ₉, ⟨O₉, -, hsubO₉, hSO₉⟩, hJ₉L⟩ :=
    hE.exists_isSteinStructureOn_restrictOpen_localPullback (J := J) hh hSR (hcpt c₁ (by linarith))
      hF1 (L := f ⁻¹' Iic a) (fun x hx ↦ by
        have hx' : f x ≤ a := hx
        obtain ⟨hxR, -, hθx, hfx⟩ := hLow x (by linarith)
        exact ⟨hxR, by linarith⟩)
      (by
        filter_upwards [hU] with x hx
        obtain ⟨hxR, hhx, -, -⟩ := hLow x hx
        have _hx' : f x < aS := hx
        exact ⟨hxR, hhx, hJ'G' x (hG' (show f x ≤ 0 by linarith))⟩)
  /- Step 10, the gluing, with the bounded set `(a, B)`. -/
  set K := C' ∩ ft 1 ⁻¹' Ici aS
  have hKc : IsCompact K := hC'.inter_right (isClosed_le continuous_const hEcont)
  obtain ⟨B₀, hB₀⟩ := (isCompact_univ.prod hKc).bddAbove_image
    hF.contMDiff_function.continuous.continuousOn
  set B := max (max (f p + ε) c₄) B₀ + 1
  have hm₁ := le_max_left (max (f p + ε) c₄) B₀
  have hm₂ := le_max_right (max (f p + ε) c₄) B₀
  have _hm₃ := le_max_left (f p + ε) c₄
  have hm₄ := le_max_right (f p + ε) c₄
  have hB₁ : f p + ε < B := by linarith
  have _hB₂ : c₄ < B := by linarith
  have _hB₃ : B₀ < B := by linarith
  have hregS (c : ℝ) (hc : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c) (hcS : c ∉ Ioo a B) (t : unitInterval) :
      IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c :=
    hCreg c hc (fun h' ↦ hcS ⟨by linarith [h'.1], by linarith [h'.2]⟩) t
  obtain ⟨hG, hsl, hGfix, hGimg, hGreg⟩ :=
    hH.trans_of_isRegularValue_of_notMem hF (ω' := fun _ ↦ ωt 1) (X' := fun _ ↦ Xt 1) rfl rfl
      hF0.symm (bddAbove_Ioo (a := a) (b := B)) (C := C) (K := K)
      (fun t x hx ↦ by rw [hω0, hX0, hf0]; exact hCfix t x hx)
      (fun t x hx ↦ ⟨rfl, rfl, by
        rw [hF0]
        by_cases hxC' : x ∈ C'
        · exact hFa t x (le_of_lt (not_le.1 fun h' ↦ hx ⟨hxC', h'⟩))
        · exact hC'fix t hxC'⟩)
      (fun t ↦ (hCim t).trans (Ioo_subset_Ioo (by linarith) hB₁.le))
      (fun t ↦ by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨by linarith [hFge t x hx.2], by linarith [hB₀ ⟨(t, x), ⟨trivial, hx⟩, rfl⟩]⟩)
      (fun c hc hcS ↦ hregS c (hf0 ▸ hc) hcS)
      (fun c hc hcS ↦ hFreg c (hregS c (hf0 ▸ hc) hcS 1)
        (fun h' ↦ hcS ⟨by linarith [h'.1], by linarith [h'.2]⟩))
  refine ⟨collaredConcat ωt (fun _ ↦ ωt 1), collaredConcat Xt (fun _ ↦ Xt 1),
    collaredConcat ft F, hG, by rw [collaredConcat_zero, hω0], by rw [collaredConcat_zero, hX0],
    by rw [collaredConcat_zero, hf0], ⟨_, hU, fun t x hx ↦ ?_⟩, fun t x hx ↦ ?_,
    ⟨C ∪ K, B, hC.union hKc, fun x hx ↦ ?_, fun t x hx ↦ ?_, hGimg,
      fun c hc hcS ↦ hGreg c (by rwa [hf0]) hcS⟩, fun t ↦ ?_, fun t ↦ ?_, c₁, by linarith,
    by linarith, ?_, ?_, J₉, ?_⟩
  · have hx' : f x < aS := hx
    have hxC := hoff x (by linarith)
    rcases hsl t with ⟨s', h1, h2, h3⟩ | ⟨s', h1, h2, h3⟩ <;> rw [h1, h2, h3]
    · exact hCfix s' x hxC
    · obtain ⟨-, -, -, hfx⟩ := hLow x hx'
      exact ⟨(hCfix 1 x hxC).1, (hCfix 1 x hxC).2.1, by rw [hFa s' x (by linarith), hfx]⟩
  · have h1 := hlow1 1 x hx
    rcases hsl t with ⟨s', -, -, h3⟩ | ⟨s', -, -, h3⟩ <;> rw [h3]
    · exact hlow1 s' x hx
    · rcases le_or_gt (ft 1 x) aS with h' | h'
      · rw [hFa s' x h']
        exact h1
      · linarith [hFa' s' x h']
  · rcases hx with hx | hx
    · linarith [hCf x hx]
    · by_cases hxC : x ∈ C
      · linarith [hCf x hxC]
      · have hx2 : aS ≤ ft 1 x := hx.2
        rw [(hCfix 1 x hxC).2.2] at hx2
        linarith
  · have := hGfix t x hx
    rwa [hω0, hX0, hf0] at this
  · rcases hsl t with ⟨s', -, -, h3⟩ | ⟨s', -, -, h3⟩ <;> rw [h3]
    · exact hCcrit s'
    · exact fun x hx ↦ hCcrit 1
        (((hF.isWeinsteinStructure s').isGradientLike.criticalPoints_eq
          hE.isGradientLike).subset hx)
  · rcases hsl t with ⟨s', -, -, h3⟩ | ⟨s', -, -, h3⟩ <;> rw [h3]
    · exact hmE s'
    · exact hFm s'
  · rw [collaredConcat_one, hF1p, hEp]
    linarith
  · rw [collaredConcat_one]
    exact hF1crit
  · simp only [collaredConcat_one]
    refine ⟨hJ₉, ⟨O₉, ?_, hSO₉⟩, hJ₉L⟩
    rw [hF1s]
    exact hsubO₉

end SymplecticGeometry

end
