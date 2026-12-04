/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.Flow.TimeDependent
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.RegularValue
import Mathlib.Topology.Order.Compact
import SymplecticGeometry.Geometry.Manifold.Flow.TimeDependent
import SymplecticGeometry.Geometry.Manifold.VectorField.VerticalFamily
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Flow
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Moving a regular sublevel along a family of functions

Let `F : ℝ → M → ℝ` be a smooth family of functions on a manifold, with `F 0` proper and `F t`
equal to `F 0` off a compact set for `t ∈ [0, 1]`, and let `d` be a smooth path of values with
`d t` a regular value of `F t`. This file builds a diffeotopy `η` of `M`, compactly supported and
fixed near a closed set `A` that the levels `{F t = d t}` avoid, which carries the sublevel
`{F 0 ≤ d 0}` onto `{F t ≤ d t}` at every time `t`, and along which `F t ∘ η t = F 0 + (d t - d 0)`
near the level `{F 0 = d 0}` (`SymplecticGeometry.exists_diffeotopy_comp_eq_add_of_isRegularValue`).

The proof follows Milnor's proof of the regular interval theorem, with the time as a parameter.
Write `Φ (t, x) = F t x - d t`. The level set `L` of `Φ` over `[0, 1]` is compact and consists of
points where the slice `Φ (t, ·)` is regular, so the library's
`SymplecticGeometry.exists_timeDependentVectorField_mvfderiv_eq_one` (which adapts Tau Ceti's
`TauCeti.exists_vectorField_mvfderiv_eq_neg_one`) gives a compactly supported family `W` with
`d(Φ t)(W t) = 1` near `L`, vanishing near `A`. The time-dependent field `X t = -(∂ₜ Φ) • W t`
then makes the derivative of `Φ` along the suspension `(1, X)` vanish near `L`; it is run by
Tau Ceti's `TauCeti.timeDependentFlowDiffeotopy`. On a band `|Φ| < δ` over `[0, 1]` inside the
region where this holds, `Φ` is constant along orbits, which gives the formula near the level; and
an orbit meets the moving level only if it stays on it, so the sign of `Φ` is constant along
orbits, which gives the image of the sublevel.

The steps are stated on their own. `SymplecticGeometry.apply_timeDependentFlowOf_eq_of_abs_lt`
says that a function on `ℝ × M` whose derivative along the suspension `(1, X)` of a time-dependent
field vanishes near a band `|Φ| < δ` over `[a, b]` is constant at the times of `[a, b]` along each
flow curve that meets the band at such a time, and
`SymplecticGeometry.apply_timeDependentFlowOf_nonpos_iff` that along every flow curve it is
nonpositive at all times of `[a, b]` or at none. The field near a compact set of regular slices
is built by
`SymplecticGeometry.exists_timeDependentVectorField_mvfderiv_timeDependentSuspensionField_eq_zero`.
Tau Ceti's `IsMIntegralCurveOn.apply_eq_of_mvfderiv_apply_eq_zero` gives the local constancy along
orbits, and the library's `TauCeti.isMIntegralCurve_prodMk_timeDependentFlowOf` the orbits.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.1.
-/

public section

open Function Set Topology TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Conservation

variable [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {X : ℝ → (x : M) → TangentSpace I x}
  (hX : ContMDiff (𝓘(ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
  (hc : IsCompleteVectorField (timeDependentSuspensionField X))
  {Φ : ℝ × M → ℝ} (hΦ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 Φ) {U : Set (ℝ × M)} (hU : IsOpen U)
  (hΦU : ∀ p ∈ U, mvfderiv (𝓘(ℝ).prod I) Φ p (timeDependentSuspensionField X p) = 0)
  {a b δ : ℝ} (hδU : ∀ p : ℝ × M, p.1 ∈ Icc a b → |Φ p| < δ → p ∈ U)
include hX hc hΦ hU hΦU hδU

/-- **Conservation in a band.** Let `X` be a `C¹` time-dependent vector field with complete
suspension, and `Φ : ℝ × M → ℝ` a `C¹` function whose derivative along the suspension `(1, X)`
vanishes on an open set `U` containing the band `{(t, x) | t ∈ [a, b], |Φ (t, x)| < δ}`. If the
curve `t ↦ (t, timeDependentFlowOf X r t x)` meets the band at a time `s ∈ [a, b]`, then `Φ` takes
the same value along it at every time of `[a, b]`. -/
theorem apply_timeDependentFlowOf_eq_of_abs_lt (r : ℝ) (x : M) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hsδ : |Φ (s, timeDependentFlowOf X r s x)| < δ) :
    Φ (t, timeDependentFlowOf X r t x) = Φ (s, timeDependentFlowOf X r s x) := by
  set γ : ℝ → ℝ × M := fun τ ↦ (τ, timeDependentFlowOf X r τ x)
  have hγ := isMIntegralCurve_prodMk_timeDependentFlowOf hX hc r x
  -- `Φ ∘ γ` is locally constant at the times where `γ` lies in `U`.
  have hloc (τ : ℝ) (hτ : γ τ ∈ U) : ∀ᶠ w in 𝓝 τ, Φ (γ w) = Φ (γ τ) := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hγ.continuous) τ hτ
    filter_upwards [Metric.ball_mem_nhds τ hε] with w hw
    exact (hγ.isMIntegralCurveOn _).apply_eq_of_mvfderiv_apply_eq_zero
      (convex_ball τ ε).isPreconnected (fun _ _ ↦ (hΦ _).mdifferentiableAt one_ne_zero)
      (fun _ hu ↦ hΦU _ (hball hu)) (Metric.mem_ball_self hε) hw
  -- At a time of `[a, b]` where `Φ ∘ γ` takes its value at `s`, `γ` lies in the band.
  have hU' (v : ℝ) (hv : v ∈ Icc a b) (hgv : Φ (γ v) = Φ (γ s)) : γ v ∈ U :=
    hδU _ hv (hgv ▸ hsδ)
  -- So the times where `Φ ∘ γ` is locally equal to its value at `s` are open and closed in
  -- `[a, b]`.
  have hsub : Icc a b ⊆ {v | ∀ᶠ w in 𝓝 v, Φ (γ w) = Φ (γ s)} := by
    refine isPreconnected_Icc.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨s, hs, hloc s (hU' s hs rfl)⟩ ?_
    rintro v ⟨hv, hvab⟩
    have hgv : Φ (γ v) = Φ (γ s) :=
      closure_minimal (t := {w | Φ (γ w) = Φ (γ s)})
        (fun _ hw ↦ Filter.Eventually.self_of_nhds hw)
        (isClosed_eq (hΦ.continuous.comp hγ.continuous) continuous_const) hv
    exact (hloc v (hU' v hvab hgv)).mono fun w hw ↦ Eq.trans hw hgv
  exact (hsub ht).self_of_nhds

/-- **A function conserved in a band keeps its sign along the flow.** Under the hypotheses of
`SymplecticGeometry.apply_timeDependentFlowOf_eq_of_abs_lt`, with `0 < δ`, the function `Φ` is
nonpositive along the curve `t ↦ (t, timeDependentFlowOf X r t x)` at one time of `[a, b]` if and
only if it is at any other: such a curve can reach the level `{Φ = 0}` only by staying on it. -/
theorem apply_timeDependentFlowOf_nonpos_iff (hδ : 0 < δ) (r : ℝ) (x : M) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    Φ (s, timeDependentFlowOf X r s x) ≤ 0 ↔ Φ (t, timeDependentFlowOf X r t x) ≤ 0 := by
  set g : ℝ → ℝ := fun τ ↦ Φ (τ, timeDependentFlowOf X r τ x)
  have hg : Continuous g :=
    hΦ.continuous.comp (isMIntegralCurve_prodMk_timeDependentFlowOf hX hc r x).continuous
  by_contra hne
  -- Otherwise `g` vanishes between `s` and `t`, and is then constant on `[a, b]`.
  have h0 : (0 : ℝ) ∈ uIcc (g s) (g t) := by
    rw [mem_uIcc]
    rcases le_or_gt (g s) 0 with h | h
    · exact Or.inl ⟨h, (lt_of_not_ge fun h' ↦ hne ⟨fun _ ↦ h', fun _ ↦ h⟩).le⟩
    · exact Or.inr ⟨not_lt.1 fun h' ↦ hne ⟨fun h'' ↦ absurd h'' (not_le.2 h),
        fun h'' ↦ absurd h'' (not_le.2 h')⟩, h.le⟩
  obtain ⟨u, hu, hgu⟩ := intermediate_value_uIcc hg.continuousOn h0
  have hua : u ∈ Icc a b := uIcc_subset_Icc hs ht hu
  have hgu' : |g u| < δ := by rw [hgu, abs_zero]; exact hδ
  exact hne (by
    rw [apply_timeDependentFlowOf_eq_of_abs_lt hX hc hΦ hU hΦU hδU r x hua hs hgu',
      apply_timeDependentFlowOf_eq_of_abs_lt hX hc hΦ hU hΦU hδU r x hua ht hgu'])

end Conservation

variable [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] [IsManifold I ∞ M]

/-- **A time-dependent field along which a function is conserved near a compact set of regular
slices.** Let `Φ : ℝ × M → ℝ` be smooth, `L ⊆ ℝ × M` compact and contained in an open set `O`,
and suppose that the slice `Φ (t, ·)` has a nonzero differential at `x` for every `(t, x) ∈ L`.
Then there is a jointly smooth time-dependent vector field `X` on `M`, vanishing outside a compact
subset of `O`, such that the derivative of `Φ` along the suspension `(1, X)` vanishes on an open
neighbourhood of `L`. -/
theorem exists_timeDependentVectorField_mvfderiv_timeDependentSuspensionField_eq_zero
    {Φ : ℝ × M → ℝ} (hΦ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ Φ)
    {L : Set (ℝ × M)} (hL : IsCompact L) {O : Set (ℝ × M)} (hO : IsOpen O) (hLO : L ⊆ O)
    (hreg : ∀ p ∈ L, mfderiv I 𝓘(ℝ) (fun y ↦ Φ (p.1, y)) p.2 ≠ 0) :
    ∃ X : ℝ → (x : M) → TangentSpace I x,
      ContMDiff (𝓘(ℝ).prod I) I.tangent ∞
        (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) ∧
      (∃ U, IsOpen U ∧ L ⊆ U ∧
        ∀ p ∈ U, mvfderiv (𝓘(ℝ).prod I) Φ p (timeDependentSuspensionField X p) = 0) ∧
      ∃ C ⊆ O, IsCompact C ∧ ∀ p ∉ C, X p.1 p.2 = 0 := by
  obtain ⟨W, hWs, ⟨U, hUo, hLU, hWU⟩, C, hCO, hC, hWC⟩ :=
    exists_timeDependentVectorField_mvfderiv_eq_one hΦ hL hO hLO hreg
  -- The time derivative `∂ₜ Φ`, as the derivative along the suspension `(1, 0)` of `0`.
  set Z₀ : (p : ℝ × M) → TangentSpace (𝓘(ℝ).prod I) p :=
    timeDependentSuspensionField (fun _ _ ↦ (0 : TangentSpace I _)) with hZ₀
  have hZ₀s : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
      (fun p : ℝ × M ↦ (⟨p, Z₀ p⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M))) :=
    contMDiff_timeDependentSuspensionField (X := fun _ _ ↦ (0 : TangentSpace I _))
      (contMDiff_tangentBundle_mk_zero contMDiff_snd)
  set a : ℝ × M → ℝ := fun p ↦ mvfderiv (𝓘(ℝ).prod I) Φ p (Z₀ p) with ha_def
  have h1 : ContMDiff (𝓘(ℝ).prod I).tangent 𝓘(ℝ) ∞
      (fun p : TangentBundle (𝓘(ℝ).prod I) (ℝ × M) ↦ mvfderiv (𝓘(ℝ).prod I) Φ p.proj p.snd) :=
    hΦ.contMDiff_mvfderiv_apply (m := ∞) (by simp)
  have h2 := h1.comp hZ₀s
  have ha : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ a := by
    rw [ha_def]
    exact h2
  -- The field `X t = -(∂ₜ Φ) • W t`.
  set X : ℝ → (x : M) → TangentSpace I x := fun t x ↦ -(a (t, x) • W t x) with hX_def
  have hXv (q : ℝ × M) : verticalField 𝓘(ℝ) X q = -(a q • verticalField 𝓘(ℝ) W q) := by
    rw [hX_def, verticalField_neg, verticalField_smul]
  refine ⟨X, contMDiff_verticalField_iff.1 ?_, ⟨U, hUo, hLU, fun p hp ↦ ?_⟩, C, hCO, hC,
    fun p hp ↦ by simp [hX_def, hWC p hp]⟩
  · simp_rw [hXv]
    exact (ha.smul_section (contMDiff_verticalField hWs)).neg_section
  -- Along `(1, X)`, the derivative of `Φ` is `∂ₜ Φ + dΦ_t (X) = ∂ₜ Φ (1 - dΦ_t (W)) = 0`.
  have hd := (hΦ p).mdifferentiableAt (by simp)
  have e1 := hd.mvfderiv_prod_eq_add_apply (timeDependentSuspensionField X p)
  have e0 := hd.mvfderiv_prod_eq_add_apply (Z₀ p)
  have hZ₀1 : (Z₀ p).1 = (timeDependentSuspensionField X p).1 := by
    simp only [hZ₀, timeDependentSuspensionField_fst]
  have hZ₀2 : mvfderiv I (fun y ↦ Φ (p.1, y)) p.2 (Z₀ p).2 = 0 := by
    simp only [hZ₀, timeDependentSuspensionField_snd]
    exact map_zero _
  have hXp : mvfderiv I (fun y ↦ Φ (p.1, y)) p.2 (timeDependentSuspensionField X p).2 =
      -a p := by
    simp only [hX_def, timeDependentSuspensionField_snd]
    rw [map_neg, map_smul, hWU p hp, smul_eq_mul, mul_one]
  rw [hZ₀1, hZ₀2, add_zero] at e0
  rw [e1, hXp, ← e0]
  exact add_neg_cancel _

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The band `|F t - d t| ≤ 1` over `[0, 1]` is compact when `F 0` is proper and `F t = F 0` off
a compact set. -/
private theorem isCompact_band {F : ℝ → M → ℝ} (hF : Continuous fun p : ℝ × M ↦ F p.1 p.2)
    (hF₀ : IsProperMap (F 0)) {K : Set M} (hK : IsCompact K)
    (hFK : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (F t) (F 0) Kᶜ) {d : ℝ → ℝ} (hd : Continuous d) :
    IsCompact {p : ℝ × M | p.1 ∈ Icc (0 : ℝ) 1 ∧ |F p.1 p.2 - d p.1| ≤ 1} := by
  obtain ⟨R, hR⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hd.continuousOn
  refine ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).prod (hK.union (hF₀.isCompact_preimage
    (isCompact_Icc (a := -(R + 1)) (b := R + 1))))).of_isClosed_subset
    ((isClosed_Icc.preimage continuous_fst).inter
      (isClosed_le (continuous_abs.comp (hF.sub (hd.comp continuous_fst))) continuous_const))
    ?_
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  refine ⟨ht, ?_⟩
  by_cases hxK : x ∈ K
  · exact Or.inl hxK
  refine Or.inr ?_
  have h1 := hR t ht
  rw [Real.norm_eq_abs] at h1
  simp only [hFK t ht hxK] at hx
  simp only [mem_preimage, mem_Icc]
  constructor <;> linarith [abs_le.1 hx, abs_le.1 h1]


/-- **A regular sublevel moved along a family of functions by a diffeotopy.** Let
`F : ℝ → M → ℝ` be jointly smooth, with `F 0` proper and `F t = F 0` off a compact set `K` for
`t ∈ [0, 1]`, let `d : ℝ → ℝ` be smooth with `d t` a regular value of `F t` for `t ∈ [0, 1]`, and
let `A` be a closed set on which `F t ≠ d t` for `t ∈ [0, 1]`. Then there is a diffeotopy `η` of
`M`, the identity off a compact set and on a neighbourhood of `A`, such that
`F t (η t x) = F 0 x + (d t - d 0)` for `x` near the level `{F 0 = d 0}`, and `η t` carries
`{F 0 ≤ d 0}` onto `{F t ≤ d t}` for every `t ∈ [0, 1]`. -/
theorem exists_diffeotopy_comp_eq_add_of_isRegularValue
    {F : ℝ → M → ℝ} (hF : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × M ↦ F p.1 p.2)
    (hF₀ : IsProperMap (F 0)) {K : Set M} (hK : IsCompact K)
    (hFK : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (F t) (F 0) Kᶜ) {d : ℝ → ℝ} (hd : ContDiff ℝ ∞ d)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, IsRegularValue I 𝓘(ℝ) (F t) (d t))
    {A : Set M} (hA : IsClosed A) (hAd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, F t x ≠ d t) :
    ∃ η : Diffeotopy I ∞ M, (∃ C, IsCompact C ∧ ∀ t, ∀ x ∉ C, η (t, x) = x) ∧
      (∃ V ∈ 𝓝ˢ A, ∀ t, ∀ x ∈ V, η (t, x) = x) ∧
      (∃ V ∈ 𝓝ˢ (F 0 ⁻¹' {d 0}), ∀ t : unitInterval, ∀ x ∈ V,
        F t (η (t, x)) = F 0 x + (d t - d 0)) ∧
      ∀ t : unitInterval, η.timeSlice t '' (F 0 ⁻¹' Iic (d 0)) = F t ⁻¹' Iic (d t) := by
  set T := Icc (0 : ℝ) 1
  set T := Icc (0 : ℝ) 1
  -- `Φ (t, x) = F t x - d t`, and its level set `L` over `[0, 1]`, inside a compact band.
  set Φ : ℝ × M → ℝ := fun p ↦ F p.1 p.2 - d p.1 with hΦdef
  have hΦ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ Φ := hF.sub (hd.contMDiff.comp contMDiff_fst)
  have hΦc : Continuous Φ := hΦ.continuous
  set B := {p : ℝ × M | p.1 ∈ T ∧ |Φ p| ≤ 1}
  have hB : IsCompact B := isCompact_band hF.continuous hF₀ hK hFK hd.continuous
  set L := {p : ℝ × M | p.1 ∈ T ∧ Φ p = 0}
  have hL : IsCompact L := hB.of_isClosed_subset
    ((isClosed_Icc.preimage continuous_fst).inter (isClosed_eq hΦc continuous_const))
    fun p hp ↦ ⟨hp.1, by simp [hp.2]⟩
  -- `L` avoids `ℝ × A`, and the slices of `Φ` are regular on it.
  set O := {p : ℝ × M | p.2 ∉ A}
  have hO : IsOpen O := hA.isOpen_compl.preimage continuous_snd
  have hLO : L ⊆ O := fun p hp hpA ↦ hAd p.1 hp.1 p.2 hpA (sub_eq_zero.1 hp.2)
  have hregL (p : ℝ × M) (hp : p ∈ L) : mfderiv I 𝓘(ℝ) (fun y ↦ Φ (p.1, y)) p.2 ≠ 0 := by
    intro h
    have h' := mvfderiv_eq_zero_iff.2 h
    simp only [hΦdef, sub_eq_add_neg, mvfderiv_add_const, mvfderiv_eq_zero_iff] at h'
    obtain ⟨v, hv⟩ := isRegularPoint_iff.1
      ((hreg p.1 hp.1).isRegularPoint (sub_eq_zero.1 hp.2)) (1 : ℝ)
    rw [h'] at hv
    exact (one_ne_zero : (1 : ℝ) ≠ 0) hv.symm
  obtain ⟨X, hX, ⟨U, hUo, hLU, hZU⟩, C, hCO, hC, hXC⟩ :=
    exists_timeDependentVectorField_mvfderiv_timeDependentSuspensionField_eq_zero hΦ hL hO hLO
      hregL
  -- `X` vanishes off the compact set `C'`, whose complement is a neighbourhood of `A`.
  set C' := Prod.snd '' C
  have hC' : IsCompact C' := hC.image continuous_snd
  have hXC' (u : ℝ) (y : M) (hy : y ∉ C') : X u y = 0 := hXC (u, y) fun h ↦ hy ⟨_, h, rfl⟩
  have hX₁ := hX.of_le (n := ∞) (m := 1) (by simp)
  have hc := isCompleteVectorField_timeDependentSuspensionField hX₁ hC' hXC'
  -- A band `|Φ| < δ` over `[0, 1]` lies in `U`.
  obtain ⟨b, hb0, hb⟩ := (hB.diff hUo).exists_forall_le' (f := fun p ↦ |Φ p|)
    (continuous_abs.comp hΦc).continuousOn (a := 0)
    fun p hp ↦ abs_pos.2 fun h ↦ hp.2 (hLU ⟨hp.1.1, h⟩)
  set δ := min 1 b
  have hδ : 0 < δ := lt_min one_pos hb0
  have hδU (p : ℝ × M) (hp : p.1 ∈ T) (hpδ : |Φ p| < δ) : p ∈ U := by
    by_contra hpU
    exact (hpδ.trans_le (min_le_right _ _)).not_ge
      (hb p ⟨⟨hp, hpδ.le.trans (min_le_left _ _)⟩, hpU⟩)
  have hT0 : (0 : ℝ) ∈ T := ⟨le_rfl, zero_le_one⟩
  have hφ0 (x : M) : timeDependentFlowOf X 0 0 x = x := timeDependentFlowOf_self X 0 x
  refine ⟨timeDependentFlowDiffeotopy le_top hX hc,
    ⟨C', hC', fun t x hx ↦ timeDependentFlowDiffeotopy_apply_of_forall_eq_zero _ _ _
      (fun u ↦ hXC' u x hx) t⟩,
    ⟨C'ᶜ, hC'.isClosed.isOpen_compl.mem_nhdsSet.2 fun y hyA ⟨p, hp, hpy⟩ ↦ hCO hp (by rwa [hpy]),
      fun t x hx ↦ timeDependentFlowDiffeotopy_apply_of_forall_eq_zero _ _ _
        (fun u ↦ hXC' u x hx) t⟩,
    ⟨{x | |Φ (0, x)| < δ}, (isOpen_lt (continuous_abs.comp (hΦc.comp
      (Continuous.prodMk_right 0))) continuous_const).mem_nhdsSet.2 fun x hx ↦ ?_,
      fun t x hx ↦ ?_⟩, fun t ↦ ?_⟩
  · rw [mem_preimage, mem_singleton_iff] at hx
    simpa [hΦdef, hx] using hδ
  · -- Near the level, `Φ` is conserved along the orbits.
    have h := apply_timeDependentFlowOf_eq_of_abs_lt hX₁ hc (hΦ.of_le (by simp)) hUo hZU hδU 0 x hT0
      t.property (by rw [hφ0]; exact hx)
    simp only [hΦdef, hφ0] at h
    simp only [timeDependentFlowDiffeotopy_apply]
    linarith
  · -- The sign of `Φ` is constant along the orbits.
    have key (x : M) : F 0 x ≤ d 0 ↔ F t (timeDependentFlowOf X 0 t x) ≤ d t := by
      have h := apply_timeDependentFlowOf_nonpos_iff hX₁ hc (hΦ.of_le (by simp)) hUo hZU hδU hδ 0 x
        hT0 t.property
      simpa only [hΦdef, hφ0, sub_nonpos] using h
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_preimage, Diffeotopy.timeSlice_timeDependentFlowDiffeotopy]
      exact (key x).1 hx
    · intro hy
      obtain ⟨x, rfl⟩ :=
        ((timeDependentFlowDiffeotopy le_top hX hc).timeSlice t).toEquiv.surjective y
      rw [Diffeomorph.coe_toEquiv] at hy ⊢
      refine ⟨x, (key x).2 ?_, rfl⟩
      rwa [mem_preimage, Diffeotopy.timeSlice_timeDependentFlowDiffeotopy] at hy

end SymplecticGeometry

end
