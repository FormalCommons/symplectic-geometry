/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Rearrangement.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.Integral
import TauCeti.LinearAlgebra.Orientation.Basic
import TauCeti.LinearAlgebra.Orientation.Prod

/-!
# Orientation data under a change of function with a fixed pseudo-gradient

Let `X` be a pseudo-gradient adapted to `f : M → ℝ`, and let `g : M → ℝ` strictly decrease along
`X` wherever `df ≠ 0` and be `f` plus a constant near each critical point of `f`, so that `X` is
also a pseudo-gradient adapted to `g`
(`TauCeti.IsAdaptedPseudoGradient.of_forall_eventuallyEq_add_const`). This file carries the
orientation data `TauCeti.MorseOrientation f X`, which the signs of the integral Morse complex are
built from, over to `(g, X)`.

At a critical point `p`, the Morse chart of `g` is the Morse chart of `f` cut down to the interior
of the set where `g` is `f` plus `g p - f p`, and read as a chart of `g`. Its weights are those of
the chart of `f`, but only up to an equality that does not hold by definition, so its space of
coordinates of negative weight is a different type. The orientation of that space is moved across
by the linear equivalence that keeps each coordinate, and its index type is recast along the
equality of the Morse indices of `f` and `g` at `p`.

## Main definitions

* `TauCeti.MorseChart.negativeWeightCongr`: for two Morse charts with the same weights, the linear
  equivalence between their spaces of coordinates of negative weight that keeps each coordinate.
* `TauCeti.MorseChart.congrEventuallyAddConst`: a Morse chart of `f` at `x`, cut down to the
  interior of the set where `g` is `f` plus `g x - f x`, as a Morse chart of `g`, when `g` is `f`
  plus a constant near `x`.
* `TauCeti.MorseOrientation.congrAddConst`: orientation data for `(f, X)` give orientation data
  for `(g, X)`.

## Main results

* `TauCeti.MorseChart.coord_mfderiv_congrEventuallyAddConst`: a field that is linear in the chart
  of `f` is linear in the chart of `g`.
* `TauCeti.MorseOrientation.congrAddConst_chart` and `congrAddConst_orientation`: the charts and
  orientations of the new orientation data.
* `TauCeti.MorseChart.trajectoryTargetOrientation_congrEventuallyAddConst`: the orientation of
  `ℝ × V`, for `V` the coordinates of negative weight, against which the signs of trajectories
  are measured, is carried across in the same way.

`TauCeti.MorseOrientation.congrAddConst` and its lemmas follow Tau Ceti's
`TauCeti.MorseOrientation.pullback`, `pullback_chart`, `pullback_orientation` and
`TauCeti.MorseChart.trajectoryTargetOrientation_pullback`, where the weights agree by definition
and only the index type of the orientation is recast.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 4.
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
theorem mem_interior_setOf_eq_add_sub {x : M} (h : ∃ c, g =ᶠ[𝓝 x] fun y ↦ f y + c) :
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

section NegativeWeightCongr

variable {x y : M} (φ : MorseChart E f x) (ψ : MorseChart E g y) (h : φ.weight = ψ.weight)

/-- For two Morse charts `φ` and `ψ`, possibly of different functions at different points, with
the same weights, the linear equivalence between their spaces of coordinates of negative weight
that keeps each coordinate. -/
noncomputable def negativeWeightCongr :
    ({i // φ.weight i < 0} → ℝ) ≃ₗ[ℝ] ({i // ψ.weight i < 0} → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ (Equiv.subtypeEquivRight fun i ↦ by rw [h])

/-- `φ.negativeWeightCongr ψ h` keeps each coordinate. -/
@[simp]
theorem negativeWeightCongr_apply (c : {i // φ.weight i < 0} → ℝ) (i : {i // ψ.weight i < 0}) :
    φ.negativeWeightCongr ψ h c i = c ⟨i, by rw [h]; exact i.property⟩ :=
  (rfl)

/-- The inverse of `φ.negativeWeightCongr ψ h` is `ψ.negativeWeightCongr φ h.symm`. -/
@[simp]
theorem negativeWeightCongr_symm :
    (φ.negativeWeightCongr ψ h).symm = ψ.negativeWeightCongr φ h.symm :=
  (rfl)

/-- The linear equivalence from a Morse chart to itself is the identity. -/
@[simp]
theorem negativeWeightCongr_self : φ.negativeWeightCongr φ rfl = LinearEquiv.refl ℝ _ :=
  (rfl)

end NegativeWeightCongr

section CongrEventuallyAddConst

variable {x : M} (φ : MorseChart E f x) (h : ∃ c, g =ᶠ[𝓝 x] fun y ↦ f y + c)

/-- **A Morse chart of `f` as a Morse chart of `g`, where `g` is `f` plus a constant near the
centre.** The chart `φ` is cut down to the interior of the set where `g` is `f` plus `g x - f x`,
and read there as a Morse chart of `g`, with the same coordinates and weights. -/
noncomputable def congrEventuallyAddConst : MorseChart E g x :=
  (φ.restr isOpen_interior (mem_interior_setOf_eq_add_sub h)).congrAddConst (c := g x - f x)
    fun y hy ↦ by
      rw [restr_source] at hy
      exact interior_subset hy.2

/-- The defining formula of `φ.congrEventuallyAddConst h`. -/
theorem congrEventuallyAddConst_def :
    φ.congrEventuallyAddConst h =
      (φ.restr isOpen_interior (mem_interior_setOf_eq_add_sub h)).congrAddConst (c := g x - f x)
        fun y hy ↦ by
          rw [restr_source] at hy
          exact interior_subset hy.2 :=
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

/-- **The target orientation is carried across.** Moving the orientation `oq` of the coordinates
of negative weight of `φ` to `φ.congrEventuallyAddConst h`, along the linear equivalence that keeps
each coordinate and the equality of the Morse indices of `f` and `g` at `x`, moves the target
orientation of the trajectories ending at `x` along the product of the identity of `ℝ` with that
linear equivalence, and recasts its index type. -/
theorem trajectoryTargetOrientation_congrEventuallyAddConst {p : M}
    (oq : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)))
    (hx : manifoldMorseIndex 𝓘(ℝ, E) g x = manifoldMorseIndex 𝓘(ℝ, E) f x)
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) g p = manifoldMorseIndex 𝓘(ℝ, E) g x + 1)
    (hpq' : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f x + 1)
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) g p) :
    (φ.congrEventuallyAddConst h).trajectoryTargetOrientation
        (Orientation.reindex ℝ _ (finCongr hx.symm)
          (Orientation.map _ (φ.negativeWeightCongr (φ.congrEventuallyAddConst h)
            (φ.congrEventuallyAddConst_weight h).symm) oq)) hpq =
      Orientation.reindex ℝ _ (finCongr hp)
        (Orientation.map _ ((LinearEquiv.refl ℝ ℝ).prodCongr
          (φ.negativeWeightCongr (φ.congrEventuallyAddConst h)
            (φ.congrEventuallyAddConst_weight h).symm))
          (φ.trajectoryTargetOrientation oq hpq')) := by
  rw [trajectoryTargetOrientation_def, trajectoryTargetOrientation_def,
    Orientation.prod_reindex_finCongr_right, Orientation.reindex_finCongr_reindex_finCongr,
    Orientation.map_reindex, Orientation.reindex_finCongr_reindex_finCongr, Orientation.map_prod,
    Orientation.map_refl, Equiv.refl_apply]

end CongrEventuallyAddConst

end MorseChart

namespace MorseOrientation

variable (𝔬 : MorseOrientation f X)
  (hdg : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0 → mvfderiv 𝓘(ℝ, E) g x (X x) < 0)
  (hloc : ∀ p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 → ∃ c, g =ᶠ[𝓝 p] fun x ↦ f x + c)

/-- **Orientation data under a change of function with a fixed pseudo-gradient.** If `g` strictly
decreases along `X` wherever `df ≠ 0`, and is `f` plus a constant near each critical point of `f`,
orientation data `𝔬` for `(f, X)` give orientation data for `(g, X)`: at a critical point `p`, the
Morse chart of `𝔬` at `p` cut down to the interior of the set where `g` is `f` plus `g p - f p`
(`TauCeti.MorseChart.congrEventuallyAddConst`), with the orientation of `𝔬` at `p` moved along
the linear equivalence of the coordinates of negative weight that keeps each coordinate, and its
index type recast along the equality of the Morse indices of `f` and `g` at `p`. -/
-- The body is exposed: the type of `orientation` depends on `chart`, and stating
-- `congrAddConst_orientation` needs `(𝔬.congrAddConst hdg hloc).chart` to reduce to the new charts.
@[expose]
noncomputable def congrAddConst : MorseOrientation g X where
  chart p :=
    (𝔬.chart ⟨p, criticalPoints_eq_of_forall_eventuallyEq_add_const hdg hloc ▸ p.property⟩)
    |>.congrEventuallyAddConst
      (exists_eventuallyEq_add_const_of_mem_criticalPoints hdg hloc p.property)
  coord_mfderiv_chart p := MorseChart.coord_mfderiv_congrEventuallyAddConst _
    (𝔬.coord_mfderiv_chart
      ⟨p, criticalPoints_eq_of_forall_eventuallyEq_add_const hdg hloc ▸ p.property⟩)
  orientation p := Orientation.reindex ℝ _
    (finCongr (by
      obtain ⟨c, hc⟩ := exists_eventuallyEq_add_const_of_mem_criticalPoints hdg hloc p.property
      exact (manifoldMorseIndex_eq_of_eventuallyEq_add_const hc).symm))
    (Orientation.map _ (MorseChart.negativeWeightCongr _ _
      (MorseChart.congrEventuallyAddConst_weight _ _).symm)
      (𝔬.orientation
        ⟨p, criticalPoints_eq_of_forall_eventuallyEq_add_const hdg hloc ▸ p.property⟩))

section Chart

variable (p : criticalPoints 𝓘(ℝ, E) g) (hp : (p : M) ∈ criticalPoints 𝓘(ℝ, E) f)
  (h : ∃ c, g =ᶠ[𝓝 (p : M)] fun x ↦ f x + c)

/-- The Morse chart of `𝔬.congrAddConst hdg hloc` at `p` is that of `𝔬`, cut down and read as a
chart of `g`. -/
theorem congrAddConst_chart :
    (𝔬.congrAddConst hdg hloc).chart p = (𝔬.chart ⟨p, hp⟩).congrEventuallyAddConst h :=
  rfl

/-- The orientation of `𝔬.congrAddConst hdg hloc` at `p` is that of `𝔬`, moved along the linear
equivalence of the coordinates of negative weight that keeps each coordinate, with its index type
recast. -/
theorem congrAddConst_orientation
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) g p) :
    (𝔬.congrAddConst hdg hloc).orientation p = Orientation.reindex ℝ _ (finCongr hind)
      (Orientation.map _ ((𝔬.chart ⟨p, hp⟩).negativeWeightCongr
        ((𝔬.chart ⟨p, hp⟩).congrEventuallyAddConst h)
        ((𝔬.chart ⟨p, hp⟩).congrEventuallyAddConst_weight h).symm)
        (𝔬.orientation ⟨p, hp⟩)) :=
  rfl

end Chart

variable (p : criticalPoints 𝓘(ℝ, E) g)

/-- As a map, the Morse chart of `𝔬.congrAddConst hdg hloc` at `p` is that of `𝔬`. -/
@[simp]
theorem coe_congrAddConst_chart_toChart :
    ⇑((𝔬.congrAddConst hdg hloc).chart p).toChart =
      (𝔬.chart ⟨p, criticalPoints_eq_of_forall_eventuallyEq_add_const hdg hloc ▸
        p.property⟩).toChart := by
  rw [congrAddConst_chart _ _ _ _ _
    (exists_eventuallyEq_add_const_of_mem_criticalPoints hdg hloc p.property),
    MorseChart.coe_congrEventuallyAddConst_toChart]

/-- The source of the Morse chart of `𝔬.congrAddConst hdg hloc` at `p` is that of `𝔬`,
intersected with the interior of the set where `g` is `f` plus `g p - f p`. -/
@[simp]
theorem congrAddConst_chart_source :
    ((𝔬.congrAddConst hdg hloc).chart p).toChart.source =
      (𝔬.chart ⟨p, criticalPoints_eq_of_forall_eventuallyEq_add_const hdg hloc ▸
        p.property⟩).toChart.source ∩ interior {y | g y = f y + (g p - f p)} := by
  rw [congrAddConst_chart _ _ _ _ _
    (exists_eventuallyEq_add_const_of_mem_criticalPoints hdg hloc p.property),
    MorseChart.congrEventuallyAddConst_source]

/-- The coordinates of the Morse chart of `𝔬.congrAddConst hdg hloc` at `p` are those of `𝔬`. -/
@[simp]
theorem congrAddConst_chart_coord :
    ((𝔬.congrAddConst hdg hloc).chart p).coord =
      (𝔬.chart ⟨p, criticalPoints_eq_of_forall_eventuallyEq_add_const hdg hloc ▸
        p.property⟩).coord := by
  rw [congrAddConst_chart _ _ _ _ _
    (exists_eventuallyEq_add_const_of_mem_criticalPoints hdg hloc p.property),
    MorseChart.congrEventuallyAddConst_coord]

/-- The weights of the Morse chart of `𝔬.congrAddConst hdg hloc` at `p` are those of `𝔬`. -/
@[simp]
theorem congrAddConst_chart_weight :
    ((𝔬.congrAddConst hdg hloc).chart p).weight =
      (𝔬.chart ⟨p, criticalPoints_eq_of_forall_eventuallyEq_add_const hdg hloc ▸
        p.property⟩).weight := by
  rw [congrAddConst_chart _ _ _ _ _
    (exists_eventuallyEq_add_const_of_mem_criticalPoints hdg hloc p.property),
    MorseChart.congrEventuallyAddConst_weight]

end MorseOrientation

end TauCeti

end
