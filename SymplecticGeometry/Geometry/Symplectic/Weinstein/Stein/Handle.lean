/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet

/-!
# A Stein structure across one critical level

Cieliebak–Eliashberg's Theorem 13.6 is proved one critical level at a time: starting from a
Weinstein structure `(σ, X, f)` that is the Stein structure of `f` for an almost complex structure
`J` on an open set around a regular sublevel below a critical point `p`, a Weinstein homotopy
makes it the Stein structure of its function, for a new almost complex structure, on an open set
around a sublevel `{f ≤ m}` with `m > f p`. This file holds the outcome of one such step.

## Main declarations

* `SymplecticGeometry.SteinSublevelStep J σ X f a b p`: the data and properties that one step
  produces. Its fields are the Weinstein homotopy `t ↦ (σt t, Xt t, ft t)` from `(σ, X, f)`, a
  neighbourhood `U` of `{f ≤ a}` on which it is fixed, a marked level `m` and a level `c''` with
  `f p < m < c'' < b`, above which the function and the field are fixed and the form is scaled by
  `exp (μ t)`, a smooth path `ρ` of regular values of `ft t` in `(f p, m]` whose sublevels are
  `{f ≤ m}` throughout, and an almost complex structure `J'`, equal to `J` on an open set `V`
  around `{f ≤ a}`, for which the end structure is a Stein structure on an open set `O'` around
  `{f ≤ m}`.
* `SymplecticGeometry.SteinSublevelStep.isRegularValue_ft`: the barriers of a step. Every regular
  value of `f` outside `Ioc a c''` is a regular value of every `ft t`, as asked by
  `SymplecticGeometry.IsWeinsteinHomotopy.trans_of_isRegularValue` with `f₀ = f` and
  `S = Ioc a c''`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

open Set TopologicalSpace TauCeti TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **One step of a Stein structure across a critical level.** For an almost complex structure
`J`, a two-form `σ`, a vector field `X` and a function `f` on `M`, levels `a` and `b` and a point
`p`, this bundles a Weinstein homotopy `t ↦ (σt t, Xt t, ft t)` starting at `(σ, X, f)`, a set
`U`, levels `m`, `c''` and a constant `μ`, a path `ρ : [0, 1] → ℝ`, an almost complex structure
`J'` and open sets `O'` and `V` of `M`, such that:
* the homotopy is fixed on `U`, a neighbourhood of `{f ≤ a}`;
* every critical point of every `ft t` is a critical point of `f`;
* `f p < m < c'' < b`, and on `{f ≥ c''}` the function and the field are fixed while the form at
  time `t` is `exp (μ t) • σ`;
* every `ft t` maps the band `{a < f ≤ c''}` into `Ioc a c''`;
* `ρ` is smooth, `ρ 0 = m` and `f p < ρ t ≤ m`; each `ρ t` is a regular value of `ft t`, with
  `{ft t ≤ ρ t} = {f ≤ m}`; and `ft 1 p < ρ 1`;
* `(J', σt 1, Xt 1, ft 1)` is a Stein structure on `O'`, which contains `{f ≤ m}`;
* `J'` equals `J` on `V`, which contains `{f ≤ a}`.

When `p` is the only critical point of `f` in `f ⁻¹' Icc l b` for some `l > a`, the critical
points of `ft 1` in `{f ≤ m}` are therefore among `p` and the critical points of `f` below `l`. -/
structure SteinSublevelStep (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M)
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (f : M → ℝ)
    (a b : ℝ) (p : M) where
  /-- The forms of the homotopy. -/
  σt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M
  /-- The vector fields of the homotopy. -/
  Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x
  /-- The functions of the homotopy. -/
  ft : unitInterval → M → ℝ
  /-- The family is a Weinstein homotopy. -/
  isWeinsteinHomotopy : IsWeinsteinHomotopy σt Xt ft
  /-- The homotopy starts at the form `σ`. -/
  σt_zero : σt 0 = σ
  /-- The homotopy starts at the field `X`. -/
  Xt_zero : Xt 0 = X
  /-- The homotopy starts at the function `f`. -/
  ft_zero : ft 0 = f
  /-- The set near `{f ≤ a}` on which the homotopy is fixed. -/
  U : Set M
  /-- The set `U` is a neighbourhood of `{f ≤ a}`. -/
  U_mem_nhdsSet : U ∈ 𝓝ˢ (f ⁻¹' Iic a)
  /-- The forms are fixed on `U`. -/
  σt_apply_of_mem (t : unitInterval) {x : M} (hx : x ∈ U) : (σt t).val x = σ.val x
  /-- The fields are fixed on `U`. -/
  Xt_apply_of_mem (t : unitInterval) {x : M} (hx : x ∈ U) : Xt t x = X x
  /-- The functions are fixed on `U`. -/
  ft_apply_of_mem (t : unitInterval) {x : M} (hx : x ∈ U) : ft t x = f x
  /-- No critical point is created. -/
  criticalPoints_subset (t : unitInterval) :
    criticalPoints 𝓘(ℝ, E) (ft t) ⊆ criticalPoints 𝓘(ℝ, E) f
  /-- The marked level. -/
  m : ℝ
  /-- The level above which the function and the field are fixed. -/
  c'' : ℝ
  /-- The rate at which the form is scaled above `c''`. -/
  μ : ℝ
  /-- The marked level lies above the critical value `f p`. -/
  apply_lt_m : f p < m
  /-- The marked level lies below `c''`. -/
  m_lt_c'' : m < c''
  /-- The level `c''` lies below `b`. -/
  c''_lt : c'' < b
  /-- Above `c''` the form at time `t` is `σ` scaled by `exp (μ t)`. -/
  σt_apply_of_le (t : unitInterval) {x : M} (hx : c'' ≤ f x) :
    (σt t).val x = Real.exp (μ * t) • σ.val x
  /-- The fields are fixed above `c''`. -/
  Xt_apply_of_le (t : unitInterval) {x : M} (hx : c'' ≤ f x) : Xt t x = X x
  /-- The functions are fixed above `c''`. -/
  ft_apply_of_le (t : unitInterval) {x : M} (hx : c'' ≤ f x) : ft t x = f x
  /-- Every function of the homotopy maps the band `{a < f ≤ c''}` into `Ioc a c''`. -/
  mapsTo (t : unitInterval) : MapsTo (ft t) (f ⁻¹' Ioc a c'') (Ioc a c'')
  /-- The path of the marked level. -/
  ρ : unitInterval → ℝ
  /-- The path of the marked level is smooth. -/
  contMDiff_ρ : ContMDiff (𝓡∂ 1) 𝓘(ℝ) (⊤ : ℕ∞) ρ
  /-- The path of the marked level starts at `m`. -/
  ρ_zero : ρ 0 = m
  /-- The marked level stays above `f p`. -/
  apply_lt_ρ (t : unitInterval) : f p < ρ t
  /-- The marked level does not rise above `m`. -/
  ρ_le (t : unitInterval) : ρ t ≤ m
  /-- The marked level at time `t` is a regular value of `ft t`. -/
  isRegularValue_ρ (t : unitInterval) : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) (ρ t)
  /-- The sublevel of `ft t` at the marked level is `{f ≤ m}` at every time. -/
  preimage_Iic_ρ (t : unitInterval) : ft t ⁻¹' Iic (ρ t) = f ⁻¹' Iic m
  /-- At the end, `p` lies below the marked level. -/
  ft_one_apply_lt : ft 1 p < ρ 1
  /-- The almost complex structure of the end. -/
  J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M
  /-- The open set on which the end structure is Stein. -/
  O' : Opens M
  /-- The open set `O'` contains `{f ≤ m}`. -/
  preimage_Iic_m_subset : f ⁻¹' Iic m ⊆ O'
  /-- The end structure is the Stein structure of `ft 1` for `J'` on `O'`. -/
  isSteinStructureOn : IsSteinStructureOn J' (σt 1) (Xt 1) (ft 1) O'
  /-- The open set around `{f ≤ a}` on which `J'` equals `J`. -/
  V : Opens M
  /-- The open set `V` contains `{f ≤ a}`. -/
  preimage_Iic_a_subset : f ⁻¹' Iic a ⊆ V
  /-- The almost complex structure `J'` equals `J` on `V`. -/
  toEndomorphism_eq (x : M) (hx : x ∈ V) : J'.toEndomorphism x = J.toEndomorphism x

namespace SteinSublevelStep

variable {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ} {a b : ℝ} {p : M}
  (s : SteinSublevelStep J σ X f a b p)

/-- **The barriers of a step.** Every regular value `v` of `f` outside `Ioc a c''` is a regular
value of every function `ft t` of the homotopy. A level `v ≤ a` is taken by `ft t` only where
`f ≤ a`, near which `ft t = f`; a level `v > c''` only where `f > c''`, where `ft t = f`. -/
theorem isRegularValue_ft {v : ℝ} (hv : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f v)
    (hvS : v ∉ Ioc a s.c'') (t : unitInterval) : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (s.ft t) v := by
  rcases le_or_gt v a with hva | hva
  · -- Off the interior of `U` the function `ft t` stays above `a`.
    refine hv.of_eqOn_compl isOpen_interior.isClosed_compl
      (fun x hx ↦ s.ft_apply_of_mem t (interior_subset (not_not.1 hx))) ?_
    rintro ⟨x, hx, rfl⟩
    have hxa : a < f x := lt_of_not_ge fun h ↦
      hx (subset_interior_iff_mem_nhdsSet.2 s.U_mem_nhdsSet h)
    rcases le_or_gt (f x) s.c'' with h | h
    · exact (s.mapsTo t ⟨hxa, h⟩).1.not_ge hva
    · rw [s.ft_apply_of_le t h.le] at hva
      exact hxa.not_ge hva
  · -- On `{f ≤ c''}` the function `ft t` stays at most `c''`.
    have hvc : s.c'' < v := lt_of_not_ge fun h ↦ hvS ⟨hva, h⟩
    -- `f` is continuous, being the proper function of the Weinstein structure at time `0`.
    have hf : Continuous f :=
      s.ft_zero ▸ (s.isWeinsteinHomotopy.isWeinsteinStructure 0).isProperMap.continuous
    refine hv.of_eqOn_compl (isClosed_le hf continuous_const) (K := {x | f x ≤ s.c''})
      (fun x hx ↦ s.ft_apply_of_le t (le_of_lt (not_le.1 hx))) ?_
    rintro ⟨x, hx, rfl⟩
    rcases le_or_gt (f x) a with h | h
    · rw [s.ft_apply_of_mem t (subset_of_mem_nhdsSet s.U_mem_nhdsSet h)] at hvc
      exact hvc.not_ge hx
    · exact (s.mapsTo t ⟨h, hx⟩).2.not_gt hvc

end SteinSublevelStep

end SymplecticGeometry

end
