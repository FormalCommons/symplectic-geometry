/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.FootprintMap

/-!
# The thickened map of a stable map for one datum

For a stable map `x` and a thickening datum `α` whose divisor `x` meets transversally,
`SymplecticGeometry.StableMap.ThickenedMap.ofStableMap` is the `{α}`-thickened map with the
parameter, the curve and the map of `x`, the vector `0`, and a given marking of the curve by the
marks of `x` and the points that `x` sends into the divisor of `α`, point of the base of the chart
of `α`, and isomorphism from the marked curve to the fibre of the chart over that point. The
thickened equation holds because `x` is pseudoholomorphic and the perturbation of the vector `0`
vanishes. This is the thickened map that Pardon builds from a stable map and a datum to show that
the footprints of the thickened spaces cover the moduli space ([Pardon2016], Lemma 9.2.9).

Its vector vanishes (`ofStableMap_e`), so its class lies in the zero set of the Kuranishi map of
`α`, the zero set of `∅ ⊆ {α}` (`ofStableMap_mem_kuranishiZeroSet`). The stable map of its
restriction to the empty set of data is `x`
(`ofStableMap_toStableMap`). So the footprint map of `∅ ⊆ {α}` sends its class to the class of
`x` in the moduli set, read through `SymplecticGeometry.StableMap.thickenedEmptyEquiv`
(`thickenedEmptyEquiv_footprintMap_ofStableMap`).

The finiteness of the automorphism group of the thickened map, which its class in the thickened
space needs, is a hypothesis of these statements.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma 9.2.9.
-/

public noncomputable section

open scoped Manifold ContDiff
open CategoryTheory TauCeti TauCeti.NodalGluing Set

namespace SymplecticGeometry

namespace StableMap

namespace ThickenedMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M}
  {β : secondHomology M}

/-- **The thickened map of a stable map for one datum** `α`, whose divisor the map meets
transversally: the parameter, the curve and the map of `x`, the vector `0`, and the marking `m'`
by the marks of `x` and the points sent into the divisor of `α`, the point `b` of the base of the
chart of `α` and the isomorphism `φ` from the curve marked by `m'` to the fibre over `b`. The
thickened equation is the pseudoholomorphy of `x`, since the perturbation of `0` vanishes. -/
-- Exposed, as `ThickenedMap.restrict` is, so that the curve of the thickened map is that of `x`
-- in the types of its fields.
@[expose] def ofStableMap (x : StableMap Jfam g n β) (α : Datum I M g n)
    (hT : IsTransverse x.curve.marking x.u α.divisor) (m' : Marking x.curve.data (Fin n ⊕ Fin α.r))
    (hm₁ : ∀ a, m'.point (.inl a) = x.curve.marking.point (.inl a))
    (hm₂ : range (fun k ↦ m'.point (.inr k)) = transversePoints x.u α.divisor) (b : α.chart.B)
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m' (α.chart.fibre b).marking) : ThickenedMap Jfam β {α} where
  toSmoothNodalMap := x.toSmoothNodalMap
  p := x.p
  e _ := 0
  -- The fields at the datum `a` of `{α}` live over `a.val`, which is `α`.
  isTransverse := fun ⟨a, ha⟩ ↦ by obtain rfl := Finset.mem_singleton.mp ha; exact hT
  marking := fun ⟨a, ha⟩ ↦ by obtain rfl := Finset.mem_singleton.mp ha; exact m'
  marking_point_inl := fun ⟨a, ha⟩ ↦ by obtain rfl := Finset.mem_singleton.mp ha; exact hm₁
  range_marking_point_inr := fun ⟨a, ha⟩ ↦ by
    obtain rfl := Finset.mem_singleton.mp ha; exact hm₂
  b := fun ⟨a, ha⟩ ↦ by obtain rfl := Finset.mem_singleton.mp ha; exact b
  φ := fun ⟨a, ha⟩ ↦ by obtain rfl := Finset.mem_singleton.mp ha; exact φ
  delbar_add_sum_eq_zero z := by
    simp only [map_zero, ZeroMemClass.coe_zero, CurveChart.pullback_zero, Finset.sum_const_zero,
      add_zero, x.isPrestableMap.delbar_eq_zero z, ContinuousLinearMap.toLinearMap_zero]

section OfStableMap

variable (x : StableMap Jfam g n β) (α : Datum I M g n)
  (hT : IsTransverse x.curve.marking x.u α.divisor)
  (m' : Marking x.curve.data (Fin n ⊕ Fin α.r))
  (hm₁ : ∀ a, m'.point (.inl a) = x.curve.marking.point (.inl a))
  (hm₂ : range (fun k ↦ m'.point (.inr k)) = transversePoints x.u α.divisor) (b : α.chart.B)
  (φ : AuxiliaryIso 𝓘(ℂ) ∞ m' (α.chart.fibre b).marking)

@[simp]
theorem ofStableMap_toSmoothNodalMap :
    (ofStableMap x α hT m' hm₁ hm₂ b φ).toSmoothNodalMap = x.toSmoothNodalMap :=
  (rfl)

theorem ofStableMap_curve : (ofStableMap x α hT m' hm₁ hm₂ b φ).curve = x.curve :=
  (rfl)

@[simp]
theorem ofStableMap_u : (ofStableMap x α hT m' hm₁ hm₂ b φ).u = x.u :=
  (rfl)

@[simp]
theorem ofStableMap_p : (ofStableMap x α hT m' hm₁ hm₂ b φ).p = x.p :=
  (rfl)

/-- The vector of the thickened map of a stable map vanishes. -/
@[simp]
theorem ofStableMap_e (a : ({α} : Finset (Datum I M g n))) :
    (ofStableMap x α hT m' hm₁ hm₂ b φ).e a = 0 :=
  (rfl)

@[simp]
theorem ofStableMap_marking :
    (ofStableMap x α hT m' hm₁ hm₂ b φ).marking ⟨α, Finset.mem_singleton_self α⟩ = m' :=
  (rfl)

@[simp]
theorem ofStableMap_b :
    (ofStableMap x α hT m' hm₁ hm₂ b φ).b ⟨α, Finset.mem_singleton_self α⟩ = b :=
  (rfl)

@[simp]
theorem ofStableMap_φ :
    (ofStableMap x α hT m' hm₁ hm₂ b φ).φ ⟨α, Finset.mem_singleton_self α⟩ = φ :=
  (rfl)

/-- **The stable map of the thickened map of a stable map** is that stable map: the restriction of
`ofStableMap x …` to the empty set of data, whose vector vanishes at `α`, has the stable map `x`. -/
@[simp]
theorem ofStableMap_toStableMap
    (hx : Finite (Aut ((ofStableMap x α hT m' hm₁ hm₂ b φ).restrict (Finset.empty_subset _)
      fun a _ ↦ ofStableMap_e x α hT m' hm₁ hm₂ b φ a))) :
    ((ofStableMap x α hT m' hm₁ hm₂ b φ).restrict (Finset.empty_subset _)
      fun a _ ↦ ofStableMap_e x α hT m' hm₁ hm₂ b φ a).toStableMap hx = x :=
  StableMap.ext
    (by rw [toStableMap_toSmoothNodalMap, restrict_toSmoothNodalMap, ofStableMap_toSmoothNodalMap])
    (by rw [toStableMap_p, restrict_p, ofStableMap_p])

/-- **The class of the thickened map of a stable map is in the zero set** of `∅ ⊆ {α}`: the
Kuranishi map of `α` vanishes at it. -/
theorem ofStableMap_mem_kuranishiZeroSet (hx : Finite (Aut (ofStableMap x α hT m' hm₁ hm₂ b φ))) :
    thickened.mk (ofStableMap x α hT m' hm₁ hm₂ b φ) hx ∈
      kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) ∅ {α} :=
  mk_mem_kuranishiZeroSet_iff.mpr fun a _ ↦ ofStableMap_e x α hT m' hm₁ hm₂ b φ a

/-- **The footprint of the thickened map of a stable map** `x` is the class of `x`: the footprint
map of `∅ ⊆ {α}` sends the class of `ofStableMap x …` to the point of the thickened space of no
data that `thickenedEmptyEquiv` identifies with the class of `x` in the moduli set. -/
theorem thickenedEmptyEquiv_footprintMap_ofStableMap
    (hx : Finite (Aut (ofStableMap x α hT m' hm₁ hm₂ b φ))) :
    thickenedEmptyEquiv Jfam g n β (footprintMap (Finset.empty_subset {α})
        ⟨thickened.mk _ hx, ofStableMap_mem_kuranishiZeroSet x α hT m' hm₁ hm₂ b φ hx⟩) =
      moduli.mk x := by
  rw [footprintMap_mk, thickenedEmptyEquiv_mk, ofStableMap_toStableMap]

end OfStableMap

end ThickenedMap

end StableMap

end SymplecticGeometry

end
