/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Basic
public import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice
public import TauCeti.Geometry.Manifold.Morse.Stable.Transversality
import SymplecticGeometry.Geometry.Manifold.Morse.CriticalPoints
import SymplecticGeometry.Geometry.Manifold.Morse.Hessian
import TauCeti.Geometry.Manifold.Morse.Index
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Existence

/-!
# Changing the function under a fixed adapted pseudo-gradient

Let `X` be a pseudo-gradient adapted to `f : M → ℝ` (`TauCeti.IsAdaptedPseudoGradient f X`), and
let `g : M → ℝ` be a second function such that

* `g` strictly decreases along `X` wherever `df ≠ 0`: `dg(X) < 0` there;
* near each critical point `p` of `f`, `g` is `f` plus a constant.

Every rearrangement of the critical levels of a Morse function along a gradient-like field, as in
Milnor's proof of the rearrangement theorem, builds the new function so that these two conditions
hold. This file shows that the Morse data of `(f, X)` then carry over to `(g, X)`.

## Main results

* `TauCeti.mfderiv_eq_zero_iff_of_eventuallyEq_add_const` (at one point) and
  `TauCeti.criticalPoints_eq_of_forall_eventuallyEq_add_const`: `f` and `g` have the same
  critical points. `Set.equivOfEq` of this equality is the identity on points.
  `TauCeti.exists_eventuallyEq_add_const_of_mem_criticalPoints`: so `g` is `f` plus a constant
  near each critical point of `g`.
* `TauCeti.isManifoldNondegenerateCriticalPoint_iff_of_eventuallyEq_add_const` and
  `TauCeti.manifoldMorseIndex_eq_of_eventuallyEq_add_const`: at one point, they have the same
  nondegenerate critical points, with the same Morse indices. These lemmas, like the first,
  take their hypotheses only at that point, so they apply when `f` changes near a single
  critical point. `TauCeti.manifoldMorseIndex_eq_of_forall_eventuallyEq_add_const` gives the
  equality of the Morse indices at every critical point of `f`.
  `TauCeti.criticalPointsOfIndexEquivOfForallEventuallyEqAddConst`: so the critical points of
  `f` of index `n` are identified with those of `g` of index `n`, each point with itself.
* `TauCeti.IsMorse.of_forall_eventuallyEq_add_const`: if `f` is Morse and `g` is smooth, then `g`
  is Morse.
* `TauCeti.MorseChart.congrAddConst`: a Morse chart of `f` is a Morse chart, with the same chart,
  coordinates and weights, of a function that differs from `f` by a constant on its source.
* `TauCeti.MorseChart.congrEventuallyAddConst`: when `g` is `f` plus a constant near `x`, a Morse
  chart of `f` at `x`, cut down with `TauCeti.MorseChart.restr` to the interior of the set where
  `g` is `f` plus `g x - f x`, as a Morse chart of `g`. That set depends only on `f`, `g` and `x`,
  so the chart involves no choice.
  `TauCeti.MorseChart.coord_mfderiv_congrEventuallyAddConst`: a field that is linear in the chart
  of `f` is linear in the chart of `g`.
* `TauCeti.IsAdaptedPseudoGradient.of_forall_eventuallyEq_add_const`: `X` is a pseudo-gradient
  adapted to `g`, with the charts `TauCeti.MorseChart.congrEventuallyAddConst` of the Morse charts
  of `f` in which `X` is linear.
* `TauCeti.IsAdaptedPseudoGradient.flow_congr`: the flow of an adapted pseudo-gradient depends
  only on the field, so `f` and `g` give the same flow, hence the same stable and unstable sets
  and the same relation `TauCeti.IsAdaptedPseudoGradient.FlowsTo`
  (`TauCeti.IsAdaptedPseudoGradient.flowsTo_congr`).
* `TauCeti.IsAdaptedPseudoGradient.not_flowsTo_iff_disjoint`: there is no trajectory from `p` to
  `q` exactly when the unstable set of `p` and the stable set of `q` are disjoint.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.congr`: the Morse–Smale condition depends only on
  the field, so it passes from `f` to `g`.

`TauCeti.IsAdaptedPseudoGradient.flow_congr` is Tau Ceti's
`TauCeti.IsBottAdaptedPseudoGradient.flow_congr`, read through
`TauCeti.IsAdaptedPseudoGradient.isBottAdaptedPseudoGradient_flow`.

`TauCeti.MorseChart.congrAddConst` and its lemmas `congrAddConst_toChart`, `congrAddConst_coord`
and `congrAddConst_weight` adapt Tau Ceti's `TauCeti.MorseBottChart.congr`, `congr_toChart`,
`congr_coord` and `congr_weight` to Morse charts, allowing a constant to be added to the function.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965], §4.
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f g : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- If `g` is `f` plus a constant near `x`, then `x` lies in the interior of the set where `g` is
`f` plus `g x - f x`. -/
theorem mem_interior_setOfPred_eq_add_sub {x : M} (h : ∃ c, g =ᶠ[𝓝 x] fun y ↦ f y + c) :
    x ∈ interior {y | g y = f y + (g x - f x)} := by
  obtain ⟨c, hc⟩ := h
  have hcx : c = g x - f x := by
    have := hc.self_of_nhds
    simp only at this
    linarith
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hc] with y hy
  rw [hy, hcx]

namespace MorseChart

section CongrAddConst

variable {x : M} (φ : MorseChart E f x) {c : ℝ} (h : ∀ y ∈ φ.toChart.source, g y = f y + c)

/-- A Morse chart of `f` at `x` is a Morse chart of every function `g` that differs from `f` by a
constant `c` on its source, with the same chart, coordinates and weights. -/
-- Exposed and reducible, as Tau Ceti's `TauCeti.MorseChart.pullback`: the types of the unstable
-- frame and of the normal coordinates of a chart depend on its weights, which must reduce to
-- those of `φ` for the comparison lemmas of `Rearrangement/Frame.lean` to be stated and used.
@[expose, reducible]
noncomputable def congrAddConst : MorseChart E g x where
  toChart := φ.toChart
  mem_maximalAtlas := φ.mem_maximalAtlas
  mem_source := φ.mem_source
  apply_self := φ.apply_self
  coord := φ.coord
  weight := φ.weight
  weight_eq_neg_one_or_eq_zero_or_eq_one := φ.weight_eq_neg_one_or_eq_zero_or_eq_one
  eq_quadratic y hy := by
    rw [h y hy, h x φ.mem_source, φ.eq_quadratic y hy]
    ring
  weight_eq_neg_one_or_eq_one := φ.weight_eq_neg_one_or_eq_one
  ncard_weight_neg := by
    have hfg : (fun y ↦ f y + c) =ᶠ[𝓝 x] g :=
      eventually_of_mem (φ.toChart.open_source.mem_nhds φ.mem_source) fun y hy ↦ (h y hy).symm
    rw [← manifoldMorseIndex_congr_of_eventuallyEq hfg, manifoldMorseIndex_add_const]
    exact φ.ncard_weight_neg

/-- The chart of `φ.congrAddConst h` is the chart of `φ`. -/
theorem congrAddConst_toChart : (φ.congrAddConst h).toChart = φ.toChart := by
  rw [congrAddConst]

/-- The coordinates of `φ.congrAddConst h` are those of `φ`. -/
theorem congrAddConst_coord : (φ.congrAddConst h).coord = φ.coord := by
  rw [congrAddConst]

/-- The weights of `φ.congrAddConst h` are those of `φ`. -/
theorem congrAddConst_weight : (φ.congrAddConst h).weight = φ.weight := by
  rw [congrAddConst]

end CongrAddConst

section CongrEventuallyAddConst

variable {x : M} (φ : MorseChart E f x) (h : ∃ c, g =ᶠ[𝓝 x] fun y ↦ f y + c)

/-- On the source of `φ` cut down to the interior of the set where `g` is `f` plus `g x - f x`,
`g` is `f` plus `g x - f x`. -/
theorem eq_add_sub_of_mem_restr_source {y : M}
    (hy : y ∈ (φ.restr isOpen_interior (mem_interior_setOfPred_eq_add_sub h)).toChart.source) :
    g y = f y + (g x - f x) := by
  rw [restr_source] at hy
  exact interior_subset hy.2

/-- **A Morse chart of `f` as a Morse chart of `g`, where `g` is `f` plus a constant near the
centre.** The chart `φ` is cut down to the interior of the set where `g` is `f` plus `g x - f x`,
and read there as a Morse chart of `g`, with the same coordinates and weights. -/
noncomputable def congrEventuallyAddConst : MorseChart E g x :=
  (φ.restr isOpen_interior (mem_interior_setOfPred_eq_add_sub h)).congrAddConst (c := g x - f x)
    fun _ ↦ φ.eq_add_sub_of_mem_restr_source h

/-- The defining formula of `φ.congrEventuallyAddConst h`. -/
theorem congrEventuallyAddConst_def :
    φ.congrEventuallyAddConst h =
      (φ.restr isOpen_interior (mem_interior_setOfPred_eq_add_sub h)).congrAddConst (c := g x - f x)
        fun _ ↦ φ.eq_add_sub_of_mem_restr_source h :=
  (rfl)

/-- The chart of `φ.congrEventuallyAddConst h` is that of `φ`, restricted to the interior of the
set where `g` is `f` plus `g x - f x`. -/
theorem congrEventuallyAddConst_toChart :
    (φ.congrEventuallyAddConst h).toChart =
      φ.toChart.restr (interior {y | g y = f y + (g x - f x)}) := by
  rw [congrEventuallyAddConst_def, congrAddConst_toChart, restr_toChart]

/-- As a map, the chart of `φ.congrEventuallyAddConst h` is that of `φ`. -/
@[simp]
theorem coe_congrEventuallyAddConst_toChart :
    ⇑(φ.congrEventuallyAddConst h).toChart = φ.toChart := by
  rw [congrEventuallyAddConst_toChart, OpenPartialHomeomorph.restr_apply]

/-- The source of `φ.congrEventuallyAddConst h` is that of `φ`, intersected with the interior of
the set where `g` is `f` plus `g x - f x`. -/
@[simp]
theorem congrEventuallyAddConst_source :
    (φ.congrEventuallyAddConst h).toChart.source =
      φ.toChart.source ∩ interior {y | g y = f y + (g x - f x)} := by
  rw [congrEventuallyAddConst_def, congrAddConst_toChart, restr_source]

/-- The coordinates of `φ.congrEventuallyAddConst h` are those of `φ`. -/
@[simp]
theorem congrEventuallyAddConst_coord : (φ.congrEventuallyAddConst h).coord = φ.coord := by
  rw [congrEventuallyAddConst_def, congrAddConst_coord, restr_coord]

/-- The weights of `φ.congrEventuallyAddConst h` are those of `φ`. -/
@[simp]
theorem congrEventuallyAddConst_weight : (φ.congrEventuallyAddConst h).weight = φ.weight := by
  rw [congrEventuallyAddConst_def, congrAddConst_weight, restr_weight]

/-- The source of `φ.congrEventuallyAddConst h` lies in that of `φ`. -/
theorem congrEventuallyAddConst_source_subset :
    (φ.congrEventuallyAddConst h).toChart.source ⊆ φ.toChart.source := by
  rw [congrEventuallyAddConst_source]
  exact inter_subset_left

/-- On the source of `φ.congrEventuallyAddConst h`, the function `g` is `f` plus `g x - f x`. -/
theorem apply_eq_add_sub_of_mem_congrEventuallyAddConst_source {y : M}
    (hy : y ∈ (φ.congrEventuallyAddConst h).toChart.source) : g y = f y + (g x - f x) := by
  rw [congrEventuallyAddConst_source] at hy
  exact interior_subset hy.2

variable {φ} in
/-- **Linear fields stay linear.** If `X` is the linear field `z ↦ (-wᵢ zᵢ)ᵢ` in the Morse chart
`φ` of `f`, then it is the same linear field in the Morse chart `φ.congrEventuallyAddConst h` of
`g`. -/
theorem coord_mfderiv_congrEventuallyAddConst
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i)) :
    ∀ y ∈ (φ.congrEventuallyAddConst h).toChart.source,
      (φ.congrEventuallyAddConst h).coord
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.congrEventuallyAddConst h).toChart y (X y)) =
        fun i ↦ -((φ.congrEventuallyAddConst h).weight i *
          (φ.congrEventuallyAddConst h).coord ((φ.congrEventuallyAddConst h).toChart y) i) := by
  intro y hy
  rw [coe_congrEventuallyAddConst_toChart, congrEventuallyAddConst_coord,
    congrEventuallyAddConst_weight]
  exact hφ y (φ.congrEventuallyAddConst_source_subset h hy)

end CongrEventuallyAddConst

end MorseChart

section ChangeOfFunction

/-! ### Critical points, nondegeneracy and the Morse index -/

/-- **A change of function under a fixed field keeps a critical point, or a regular point.** If
`g` strictly decreases along `X` at `x` when `df x ≠ 0`, and is `f` plus a constant near `x` when
`df x = 0`, then `dg x = 0` exactly when `df x = 0`. -/
theorem mfderiv_eq_zero_iff_of_eventuallyEq_add_const {x : M}
    (hdg : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0 → mvfderiv 𝓘(ℝ, E) g x (X x) < 0)
    (hloc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 → ∃ c, g =ᶠ[𝓝 x] fun y ↦ f y + c) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ) g x = 0 ↔ mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 := by
  by_cases hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0
  · obtain ⟨c, hc⟩ := hloc hx
    rw [← mem_criticalPoints_iff_mfderiv_eq_zero, hc.mem_criticalPoints_iff,
      criticalPoints_add_const, mem_criticalPoints_iff_mfderiv_eq_zero]
  · refine iff_of_false (fun h ↦ (hdg hx).ne ?_) hx
    simp [mvfderiv_eq_zero_iff.2 h]

/-- **A change of function under a fixed field keeps the critical points.** If `g` strictly
decreases along `X` wherever `df ≠ 0`, and is `f` plus a constant near each critical point of `f`,
then `f` and `g` have the same critical points. -/
theorem criticalPoints_eq_of_forall_eventuallyEq_add_const
    (hdg : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0 → mvfderiv 𝓘(ℝ, E) g x (X x) < 0)
    (hloc : ∀ p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 → ∃ c, g =ᶠ[𝓝 p] fun x ↦ f x + c) :
    criticalPoints 𝓘(ℝ, E) g = criticalPoints 𝓘(ℝ, E) f :=
  Set.ext fun x ↦ by
    rw [mem_criticalPoints_iff_mfderiv_eq_zero, mem_criticalPoints_iff_mfderiv_eq_zero,
      mfderiv_eq_zero_iff_of_eventuallyEq_add_const (hdg x) (hloc x)]

/-- Under the hypotheses of `TauCeti.criticalPoints_eq_of_forall_eventuallyEq_add_const`, `g` is
`f` plus a constant near each critical point of `g`. -/
theorem exists_eventuallyEq_add_const_of_mem_criticalPoints
    (hdg : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0 → mvfderiv 𝓘(ℝ, E) g x (X x) < 0)
    (hloc : ∀ p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 → ∃ c, g =ᶠ[𝓝 p] fun x ↦ f x + c)
    {p : M} (hp : p ∈ criticalPoints 𝓘(ℝ, E) g) : ∃ c, g =ᶠ[𝓝 p] fun x ↦ f x + c :=
  hloc p ((mfderiv_eq_zero_iff_of_eventuallyEq_add_const (hdg p) (hloc p)).1
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp))

/-- **A change of function under a fixed field keeps a nondegenerate critical point.** If `g`
strictly decreases along `X` at `x` when `df x ≠ 0`, and is `f` plus a constant near `x` when
`df x = 0`, then `x` is a nondegenerate critical point of `g` exactly when it is one of `f`. -/
theorem isManifoldNondegenerateCriticalPoint_iff_of_eventuallyEq_add_const {x : M}
    (hdg : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0 → mvfderiv 𝓘(ℝ, E) g x (X x) < 0)
    (hloc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 → ∃ c, g =ᶠ[𝓝 x] fun y ↦ f y + c) :
    IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) g x ↔
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f x := by
  by_cases hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0
  · obtain ⟨c, hc⟩ := hloc hx
    rw [hc.isManifoldNondegenerateCriticalPoint_iff,
      isManifoldNondegenerateCriticalPoint_add_const_iff]
  · have hgx := (mfderiv_eq_zero_iff_of_eventuallyEq_add_const hdg hloc).not.2 hx
    exact iff_of_false (fun h ↦ hgx (mem_criticalPoints_iff_mfderiv_eq_zero.1 h.mem_criticalPoints))
      (fun h ↦ hx (mem_criticalPoints_iff_mfderiv_eq_zero.1 h.mem_criticalPoints))

/-- **A change of function keeps the Morse index.** If `g` is `f` plus a constant near `p`, then
the Morse index of `g` at `p` is that of `f`. -/
theorem manifoldMorseIndex_eq_of_eventuallyEq_add_const {p : M} {c : ℝ}
    (hc : g =ᶠ[𝓝 p] fun y ↦ f y + c) :
    manifoldMorseIndex 𝓘(ℝ, E) g p = manifoldMorseIndex 𝓘(ℝ, E) f p := by
  rw [manifoldMorseIndex_congr_of_eventuallyEq hc, manifoldMorseIndex_add_const]

/-- If `g` is `f` plus a constant near each critical point of `f`, then at each critical point of
`f` the Morse index of `g` is that of `f`. -/
theorem manifoldMorseIndex_eq_of_forall_eventuallyEq_add_const
    (hloc : ∀ p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 → ∃ c, g =ᶠ[𝓝 p] fun x ↦ f x + c)
    {p : M} (hp : p ∈ criticalPoints 𝓘(ℝ, E) f) :
    manifoldMorseIndex 𝓘(ℝ, E) g p = manifoldMorseIndex 𝓘(ℝ, E) f p :=
  manifoldMorseIndex_eq_of_eventuallyEq_add_const
    (hloc p (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp)).choose_spec

section CriticalPointsOfIndex

variable (hdg : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0 → mvfderiv 𝓘(ℝ, E) g x (X x) < 0)
  (hloc : ∀ p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 → ∃ c, g =ᶠ[𝓝 p] fun x ↦ f x + c)

/-- **The critical points of index `n` of `f` and of `g`.** If `g` strictly decreases along `X`
wherever `df ≠ 0`, and is `f` plus a constant near each critical point of `f`, the critical points
of `f` of Morse index `n` are identified with those of `g` of Morse index `n`, each point with
itself. -/
noncomputable def criticalPointsOfIndexEquivOfForallEventuallyEqAddConst (n : ℕ) :
    {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} ≃
      {p : criticalPoints 𝓘(ℝ, E) g // manifoldMorseIndex 𝓘(ℝ, E) g p = n} :=
  (Set.equivOfEq (criticalPoints_eq_of_forall_eventuallyEq_add_const hdg hloc).symm).subtypeEquiv
    fun p ↦ by
      rw [Set.equivOfEq_apply, manifoldMorseIndex_eq_of_forall_eventuallyEq_add_const hloc
        p.property]

/-- The identification of the critical points of index `n` keeps each point. -/
@[simp]
theorem coe_criticalPointsOfIndexEquivOfForallEventuallyEqAddConst_apply (n : ℕ)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) :
    (criticalPointsOfIndexEquivOfForallEventuallyEqAddConst hdg hloc n p :
        criticalPoints 𝓘(ℝ, E) g) =
      Set.equivOfEq (criticalPoints_eq_of_forall_eventuallyEq_add_const hdg hloc).symm p :=
  (rfl)

/-- The inverse identification of the critical points of index `n` keeps each point. -/
@[simp]
theorem coe_criticalPointsOfIndexEquivOfForallEventuallyEqAddConst_symm_apply (n : ℕ)
    (p : {p : criticalPoints 𝓘(ℝ, E) g // manifoldMorseIndex 𝓘(ℝ, E) g p = n}) :
    ((criticalPointsOfIndexEquivOfForallEventuallyEqAddConst hdg hloc n).symm p :
        criticalPoints 𝓘(ℝ, E) f) =
      Set.equivOfEq (criticalPoints_eq_of_forall_eventuallyEq_add_const hdg hloc) p :=
  (rfl)

end CriticalPointsOfIndex

/-- **A change of function under a fixed field keeps the Morse property.** If `f` is Morse, `g`
is smooth, `g` strictly decreases along `X` wherever `df ≠ 0`, and `g` is `f` plus a constant near
each critical point of `f`, then `g` is Morse. -/
theorem IsMorse.of_forall_eventuallyEq_add_const (hf : IsMorse 𝓘(ℝ, E) f)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g)
    (hdg : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0 → mvfderiv 𝓘(ℝ, E) g x (X x) < 0)
    (hloc : ∀ p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 → ∃ c, g =ᶠ[𝓝 p] fun x ↦ f x + c) :
    IsMorse 𝓘(ℝ, E) g := by
  refine isMorse_iff.2 ⟨hg, fun x hx ↦ ?_⟩
  have hxg := (mfderiv_eq_zero_iff_of_eventuallyEq_add_const (hdg x) (hloc x)).1
    (mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm.2 hx)
  exact (isManifoldNondegenerateCriticalPoint_iff_of_eventuallyEq_add_const (hdg x)
    (hloc x)).2 (hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero hxg)

/-! ### The adapted pseudo-gradient -/

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **A change of function under a fixed adapted pseudo-gradient.** Let `X` be a pseudo-gradient
adapted to `f`. If `g` strictly decreases along `X` wherever `df ≠ 0`, and is `f` plus a constant
near each critical point of `f`, then `X` is a pseudo-gradient adapted to `g`. The Morse chart of
`g` at a critical point `p` is a Morse chart of `f` at `p` in which `X` is linear, cut down to an
open set on which `g` is `f` plus a constant. -/
theorem IsAdaptedPseudoGradient.of_forall_eventuallyEq_add_const
    (hX : IsAdaptedPseudoGradient f X)
    (hdg : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0 → mvfderiv 𝓘(ℝ, E) g x (X x) < 0)
    (hloc : ∀ p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 → ∃ c, g =ᶠ[𝓝 p] fun x ↦ f x + c) :
    IsAdaptedPseudoGradient g X := by
  have hcrit x := mfderiv_eq_zero_iff_of_eventuallyEq_add_const (hdg x) (hloc x)
  refine ⟨hX.contMDiff, fun x hx ↦ hdg x ((hcrit x).not.1 hx), fun p hp ↦ ?_⟩
  rw [hcrit] at hp
  obtain ⟨φ, hφ⟩ := hX.exists_morseChart p hp
  exact ⟨φ.congrEventuallyAddConst (hloc p hp),
    MorseChart.coord_mfderiv_congrEventuallyAddConst _ hφ⟩

/-! ### The flow and the Morse–Smale condition -/

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]

/-- **The flow depends only on the field**: two proofs that `X` is an adapted pseudo-gradient,
possibly for different functions, give the same flow. -/
theorem IsAdaptedPseudoGradient.flow_congr (hX : IsAdaptedPseudoGradient f X)
    (hX' : IsAdaptedPseudoGradient g X) : hX.flow = hX'.flow := by
  rw [← hX.isBottAdaptedPseudoGradient_flow, ← hX'.isBottAdaptedPseudoGradient_flow,
    hX.isBottAdaptedPseudoGradient.flow_congr hX'.isBottAdaptedPseudoGradient]

/-- **The trajectory relation depends only on the field**: two proofs that `X` is an adapted
pseudo-gradient, possibly for different functions, give the same relation
`TauCeti.IsAdaptedPseudoGradient.FlowsTo`. -/
theorem IsAdaptedPseudoGradient.flowsTo_congr (hX : IsAdaptedPseudoGradient f X)
    (hX' : IsAdaptedPseudoGradient g X) {p q : M} : hX.FlowsTo p q ↔ hX'.FlowsTo p q := by
  rw [flowsTo_iff, flowsTo_iff, hX.flow_congr hX']

/-- There is no trajectory from `p` to `q` exactly when the unstable set of `p` and the stable set
of `q` are disjoint. -/
theorem IsAdaptedPseudoGradient.not_flowsTo_iff_disjoint (hX : IsAdaptedPseudoGradient f X)
    {p q : M} : ¬ hX.FlowsTo p q ↔ Disjoint (hX.flow.unstableSet p) (hX.flow.stableSet q) := by
  rw [flowsTo_iff, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]

/-- **The Morse–Smale condition depends only on the field.** If `X` is a Morse–Smale
pseudo-gradient adapted to `f`, and `X` is also a pseudo-gradient adapted to `g`, then it is
Morse–Smale as a pseudo-gradient adapted to `g`. With
`TauCeti.IsAdaptedPseudoGradient.of_forall_eventuallyEq_add_const`, this passes the Morse–Smale
condition from `f` to a function `g` as there. -/
theorem IsAdaptedPseudoGradient.IsMorseSmale.congr {hX : IsAdaptedPseudoGradient f X}
    (h : hX.IsMorseSmale) (hX' : IsAdaptedPseudoGradient g X) : hX'.IsMorseSmale := by
  refine IsMorseSmale.of_forall fun a b y _ _ hy ↦ ?_
  rw [← hX.flow_congr hX'] at hy ⊢
  exact h.span_mtangentConeAt_sup_eq_top hy

end ChangeOfFunction

end TauCeti

end
