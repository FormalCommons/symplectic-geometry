/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.GraphNeighbourhood
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Stabilization
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.FootprintMap
import SymplecticGeometry.Topology.Sets.VietorisTopology

/-!
# The presented map of a stable map with Pardon's data

A stable map `x` with a datum `d : GraphDatum x c` in a chart `c : CurveChart g n ℓ`
(`StableMap/GraphNeighbourhood.lean`) has a marking by its marks and `ℓ` extra points, a point of
the base of `c` and an isomorphism to the fibre there. These are the fields of a presented map
(`SymplecticGeometry.StableMap.PresentedMap`) for one thickening datum whose chart is `c` and
whose perturbation vanishes. Such a datum is `Datum.ofPerturbationForms ∅ h c Fin.elim0`, for
`h : 2 < 2 * g + n + ℓ`: the datum of `StableMap/Stabilization.lean` with the empty divisor and
no perturbation forms. Its chart is `c` and its obstruction space is `c.Γ → Fin 0 → ℝ`, a space
with one point. No new datum is defined.

Conversely, a presented map `y` whose perturbation terms all vanish solves the unperturbed
equation (`PresentedMap.delbar_eq_zero_of_perturbation_eq_zero`), so a marking by the points that
its map sends into the divisor of a datum `δ`, a point of the base of the chart of `δ` and an
isomorphism to the fibre there make it a thickened map over `{δ}` with vector `0`,
`PresentedMap.toThickenedMap`. This is how Pardon covers the moduli space by the footprints of
thickened spaces ([Pardon2016], §9.2), here for presented maps rather than stable maps: both
`PresentedMap.toThickenedMap` and `SymplecticGeometry.StableMap.ThickenedMap.ofStableMap` are
cases of `SymplecticGeometry.StableMap.ThickenedMap.ofDelbarEqZero`. No finiteness of the
isotropy group is assumed, and the automorphism group of the result is finite since its set of
data is not empty (`SymplecticGeometry.StableMap.ThickenedMap.finite_aut`).

## Main definitions

* `SymplecticGeometry.StableMap.chartGraphHomeomorph h c`: the homeomorphism from
  `P × Compacts (M × c.X)`, where the graphs of data in `c` live, onto the space
  `P × Compacts (M × ((γ : {δ₀}) → γ.val.chart.X)) × ((γ : {δ₀}) → γ.val.E)` of the graphs of
  presented maps over `{δ₀}`, for `δ₀ = Datum.ofPerturbationForms ∅ h c Fin.elim0`: the identity
  on the parameter, `Homeomorph.piUnique` through `Homeomorph.compactsCongr` on the compact
  part, and the unique point of the obstruction space.
* `SymplecticGeometry.StableMap.GraphDatum.toPresentedMap d`: the presented map over `{δ₀}` with
  the smooth nodal map and the parameter of `x`, the marking, point of the base and isomorphism of
  `d`, and the vector `0`. Its equation is the pseudoholomorphy of `x`, as for
  `SymplecticGeometry.StableMap.ThickenedMap.ofStableMap`; here `h` comes from the stability of
  the fibres of `c` (`IsStableDomainCurve.two_lt_two_mul_add_add`).
* `SymplecticGeometry.StableMap.PresentedMap.toThickenedMap`: the thickened map over `{δ}` with
  the smooth nodal map and the parameter of a presented map whose perturbation terms vanish,
  a given marking, point of the base and isomorphism, and the vector `0`.

## Main results

* `SymplecticGeometry.StableMap.GraphDatum.graph_toPresentedMap`: the graph of
  `d.toPresentedMap` is the image of the graph of `d` under `chartGraphHomeomorph`.
* `SymplecticGeometry.StableMap.PresentedMap.thickenedEmptyEquiv_footprintMap_toThickenedMap`:
  the footprint of `y.toThickenedMap …` is the class of every stable map with the smooth nodal
  map and the parameter of `y`; for `y = d.toPresentedMap`, whose smooth nodal map and
  parameter are those of `x`, this is the class of `x`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.
-/

public noncomputable section

open scoped Manifold ContDiff
open CategoryTheory TauCeti TauCeti.NodalGluing TopologicalSpace

namespace SymplecticGeometry

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M P : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n ℓ : ℕ}

/-- **The graph space of a chart as that of a datum without perturbation.** For a chart
`c : CurveChart g n ℓ` and `h : 2 < 2 * g + n + ℓ`, let `δ₀` be the datum
`Datum.ofPerturbationForms ∅ h c Fin.elim0`, whose chart is `c` and whose obstruction space has
one point. This is the homeomorphism from `P × Compacts (M × c.X)` onto the space of graphs of
presented maps over `{δ₀}` that keeps the parameter, sends a compact set `K` to its image under
`(m, y) ↦ (m, Y)`, where `Y` is the family whose value at the one datum is `y`, and adds the
unique vector. -/
def chartGraphHomeomorph [TopologicalSpace P] (h : 2 < 2 * g + n + ℓ) (c : CurveChart g n ℓ) :
    P × Compacts (M × c.X) ≃ₜ
      P × Compacts (M × ((γ : ({Datum.ofPerturbationForms (∅ : Divisor I M) h c Fin.elim0} :
          Finset (Datum I M g n))) → γ.val.chart.X)) ×
        ((γ : ({Datum.ofPerturbationForms (∅ : Divisor I M) h c Fin.elim0} :
          Finset (Datum I M g n))) → γ.val.E) :=
  (Homeomorph.refl P).prodCongr <|
    (Homeomorph.prodUnique (Compacts (M × c.X)) (c.Γ → Fin 0 → ℝ)).symm.trans <|
      (((Homeomorph.refl M).prodCongr (Homeomorph.piUnique fun γ :
          ({Datum.ofPerturbationForms (∅ : Divisor I M) h c Fin.elim0} :
            Finset (Datum I M g n)) ↦ γ.val.chart.X).symm).compactsCongr).prodCongr
        (Homeomorph.piUnique fun γ :
          ({Datum.ofPerturbationForms (∅ : Divisor I M) h c Fin.elim0} :
            Finset (Datum I M g n)) ↦ γ.val.E).symm

variable [TopologicalSpace P] (h : 2 < 2 * g + n + ℓ) (c : CurveChart g n ℓ)

@[simp]
theorem fst_chartGraphHomeomorph (q : P × Compacts (M × c.X)) :
    (chartGraphHomeomorph (I := I) h c q).1 = q.1 :=
  (rfl)

/-- The compact part of the image of `q` under `chartGraphHomeomorph` is the image of that of `q`
under `(m, y) ↦ (m, Y)`, where `Y` is the family whose value at the one datum is `y`. -/
theorem coe_fst_snd_chartGraphHomeomorph (q : P × Compacts (M × c.X)) :
    ((chartGraphHomeomorph (I := I) h c q).2.1 : Set (M × ((γ :
        ({Datum.ofPerturbationForms (∅ : Divisor I M) h c Fin.elim0} :
          Finset (Datum I M g n))) → γ.val.chart.X))) =
      (fun p ↦ (p.1, (Homeomorph.piUnique _).symm p.2)) '' (q.2 : Set (M × c.X)) := by
  have hq := (Homeomorph.prodUnique (Compacts (M × c.X)) (c.Γ → Fin 0 → ℝ)).apply_symm_apply q.2
  rw [Homeomorph.coe_prodUnique] at hq
  simp [chartGraphHomeomorph, Prod.map, hq]

omit [TopologicalSpace P]

variable {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}

namespace GraphDatum

variable {x : StableMap Jfam g n β} {c} (d : GraphDatum x c)

/-- **The presented map of a stable map with Pardon's data.** For a datum `d` of a stable map `x`
in a chart `c`, the presented map over the one datum `Datum.ofPerturbationForms ∅ h c Fin.elim0`,
whose chart is `c` and whose perturbation vanishes, with the smooth nodal map and the parameter of
`x`, the marking, point of the base and isomorphism to the fibre of `d`, and the vector `0`. Here
`h` comes from the stability of the fibre of `c` over `d.b`; its equation is the
pseudoholomorphy of `x`. -/
-- Exposed, as `ThickenedMap.ofStableMap` is, so that the curve of the presented map is that of
-- `x` in the types of its fields.
@[expose] def toPresentedMap :
    PresentedMap Jfam β (singleton (Datum.ofPerturbationForms (∅ : Divisor I M)
      (c.isStableDomainCurve_fibre d.b).two_lt_two_mul_add_add c Fin.elim0) :
        Finset (Datum I M g n)) where
  toSmoothNodalMap := x.toSmoothNodalMap
  p := x.p
  e _ := 0
  marking γ := by
    obtain ⟨_, hγ⟩ := γ
    obtain rfl := Finset.mem_singleton.mp hγ
    exact d.marking
  marking_point_inl γ i := by
    obtain ⟨_, hγ⟩ := γ
    obtain rfl := Finset.mem_singleton.mp hγ
    exact d.marking_point_inl i
  b γ := by
    obtain ⟨_, hγ⟩ := γ
    obtain rfl := Finset.mem_singleton.mp hγ
    exact d.b
  φ γ := by
    obtain ⟨_, hγ⟩ := γ
    obtain rfl := Finset.mem_singleton.mp hγ
    exact d.φ
  delbar_add_sum_eq_zero z := by
    simp only [map_zero, ZeroMemClass.coe_zero, CurveChart.pullback_zero, Finset.sum_const_zero,
      add_zero, x.isPrestableMap.delbar_eq_zero z, ContinuousLinearMap.toLinearMap_zero]

@[simp]
theorem toPresentedMap_toSmoothNodalMap : d.toPresentedMap.toSmoothNodalMap = x.toSmoothNodalMap :=
  (rfl)

@[simp]
theorem toPresentedMap_p : d.toPresentedMap.p = x.p :=
  (rfl)

@[simp]
theorem toPresentedMap_e : d.toPresentedMap.e = 0 :=
  (rfl)

/-- The marking of `d.toPresentedMap` at its datum is that of `d`. -/
@[simp]
theorem toPresentedMap_marking_mk :
    d.toPresentedMap.marking ⟨_, Finset.mem_singleton_self _⟩ = d.marking :=
  (rfl)

/-- The point of the base of `d.toPresentedMap` at its datum is that of `d`. -/
@[simp]
theorem toPresentedMap_b_mk : d.toPresentedMap.b ⟨_, Finset.mem_singleton_self _⟩ = d.b :=
  (rfl)

/-- The isomorphism of `d.toPresentedMap` at its datum is that of `d`. -/
@[simp]
theorem toPresentedMap_φ_mk : d.toPresentedMap.φ ⟨_, Finset.mem_singleton_self _⟩ = d.φ :=
  (rfl)

/-- The point that `d.toPresentedMap` assigns in the chart of its datum is the point that `d`
assigns in `c`. -/
@[simp]
theorem chartPoint_toPresentedMap_mk (w : Σ i, x.curve.X i) :
    d.toPresentedMap.chartPoint ⟨_, Finset.mem_singleton_self _⟩ w = d.chartPoint w := by
  exact (PresentedMap.chartPoint_def d.toPresentedMap _ w).trans
    ((c.pointOf_def d.φ w).symm.trans (congrFun d.chartPoint_def w).symm)

/-- **The graph of the presented map of a datum** is the image of the graph of the datum under
`chartGraphHomeomorph`. -/
theorem graph_toPresentedMap [TopologicalSpace P] :
    d.toPresentedMap.graph =
      chartGraphHomeomorph (c.isStableDomainCurve_fibre d.b).two_lt_two_mul_add_add c d.graph := by
  refine Prod.ext (by simp) (Prod.ext (Compacts.ext ?_) (funext fun γ ↦ ?_))
  swap
  · obtain ⟨_, hγ⟩ := γ
    obtain rfl := Finset.mem_singleton.mp hγ
    exact Subsingleton.elim (α := c.Γ → Fin 0 → ℝ) _ _
  rw [coe_fst_snd_chartGraphHomeomorph, PresentedMap.fst_snd_graph, PresentedMap.coe_chartImage,
    coe_snd_graph, ← Set.range_comp]
  congr 1
  funext w
  refine Prod.ext (rfl) ((Homeomorph.piUnique _).eq_symm_apply.mpr ?_)
  exact d.chartPoint_toPresentedMap_mk w

end GraphDatum

/-! ### From a presented map to a thickened map for one datum -/

namespace PresentedMap

/-- **The thickened map for one datum of a presented map** `y` whose perturbation terms vanish
(`hy`): for a datum `δ` whose divisor `y.u` meets transversally (`hT`), a marking `m'` of the
curve by the marks of `y` and the points that `y.u` sends into the divisor of `δ` (`hm₁`, `hm₂`),
a point `b` of the base of the chart of `δ` and an isomorphism `φ` from the curve marked by `m'`
to the fibre over `b`, the thickened map over `{δ}` with the smooth nodal map and the parameter of
`y`, these marking, point and isomorphism, and the vector `0`. It is
`ThickenedMap.ofDelbarEqZero`, since the `∂bar` of `y` vanishes
(`delbar_eq_zero_of_perturbation_eq_zero`). -/
-- Exposed, as `ThickenedMap.ofDelbarEqZero` is, so that the curve of the thickened map is that
-- of `y` in the types of its fields.
@[expose] def toThickenedMap {A : Finset (Datum I M g n)} (y : PresentedMap Jfam β A)
    (hy : ∀ α : A, α.val.perturbation (y.e α) = 0)
    (δ : Datum I M g n) (hT : IsTransverse y.curve.marking y.u δ.divisor)
    (m' : Marking y.curve.data (Fin n ⊕ Fin δ.r))
    (hm₁ : ∀ i, m'.point (.inl i) = y.curve.marking.point (.inl i))
    (hm₂ : Set.range (fun k ↦ m'.point (.inr k)) = transversePoints y.u δ.divisor)
    (b : δ.chart.B) (φ : AuxiliaryIso 𝓘(ℂ) ∞ m' (δ.chart.fibre b).marking) :
    ThickenedMap Jfam β {δ} :=
  ThickenedMap.ofDelbarEqZero y.toSmoothNodalMap y.p (y.delbar_eq_zero_of_perturbation_eq_zero hy)
    {δ}
    (fun γ ↦ by
      obtain ⟨_, hγ⟩ := γ
      obtain rfl := Finset.mem_singleton.mp hγ
      exact hT)
    (fun γ ↦ by
      obtain ⟨_, hγ⟩ := γ
      obtain rfl := Finset.mem_singleton.mp hγ
      exact m')
    (fun γ i ↦ by
      obtain ⟨_, hγ⟩ := γ
      obtain rfl := Finset.mem_singleton.mp hγ
      exact hm₁ i)
    (fun γ ↦ by
      obtain ⟨_, hγ⟩ := γ
      obtain rfl := Finset.mem_singleton.mp hγ
      exact hm₂)
    (fun γ ↦ by
      obtain ⟨_, hγ⟩ := γ
      obtain rfl := Finset.mem_singleton.mp hγ
      exact b)
    (fun γ ↦ by
      obtain ⟨_, hγ⟩ := γ
      obtain rfl := Finset.mem_singleton.mp hγ
      exact φ)

variable {A : Finset (Datum I M g n)} (y : PresentedMap Jfam β A)
  (hy : ∀ α : A, α.val.perturbation (y.e α) = 0) (δ : Datum I M g n)
  (hT : IsTransverse y.curve.marking y.u δ.divisor)
  (m' : Marking y.curve.data (Fin n ⊕ Fin δ.r))
  (hm₁ : ∀ i, m'.point (.inl i) = y.curve.marking.point (.inl i))
  (hm₂ : Set.range (fun k ↦ m'.point (.inr k)) = transversePoints y.u δ.divisor)
  (b : δ.chart.B) (φ : AuxiliaryIso 𝓘(ℂ) ∞ m' (δ.chart.fibre b).marking)

@[simp]
theorem toThickenedMap_toSmoothNodalMap :
    (y.toThickenedMap hy δ hT m' hm₁ hm₂ b φ).toSmoothNodalMap = y.toSmoothNodalMap :=
  ThickenedMap.ofDelbarEqZero_toSmoothNodalMap ..

theorem toThickenedMap_curve : (y.toThickenedMap hy δ hT m' hm₁ hm₂ b φ).curve = y.curve :=
  ThickenedMap.ofDelbarEqZero_curve ..

@[simp]
theorem toThickenedMap_u : (y.toThickenedMap hy δ hT m' hm₁ hm₂ b φ).u = y.u :=
  ThickenedMap.ofDelbarEqZero_u ..

@[simp]
theorem toThickenedMap_p : (y.toThickenedMap hy δ hT m' hm₁ hm₂ b φ).p = y.p :=
  ThickenedMap.ofDelbarEqZero_p ..

/-- The vector of the thickened map for one datum of a presented map vanishes. -/
@[simp]
theorem toThickenedMap_e : (y.toThickenedMap hy δ hT m' hm₁ hm₂ b φ).e = 0 :=
  funext fun _ ↦ ThickenedMap.ofDelbarEqZero_e ..

-- The families of `toThickenedMap` are defined by the case `γ = δ` of `γ ∈ {δ}`, so at `δ`
-- they are `m'`, `b` and `φ` by `rfl`.

/-- The marking of `y.toThickenedMap …` at its datum is `m'`. -/
@[simp]
theorem toThickenedMap_marking_mk :
    (y.toThickenedMap hy δ hT m' hm₁ hm₂ b φ).marking ⟨δ, Finset.mem_singleton_self δ⟩ = m' :=
  (rfl)

/-- The point of the base of `y.toThickenedMap …` at its datum is `b`. -/
@[simp]
theorem toThickenedMap_b_mk :
    (y.toThickenedMap hy δ hT m' hm₁ hm₂ b φ).b ⟨δ, Finset.mem_singleton_self δ⟩ = b :=
  (rfl)

/-- The isomorphism of `y.toThickenedMap …` at its datum is `φ`. -/
@[simp]
theorem toThickenedMap_φ_mk :
    (y.toThickenedMap hy δ hT m' hm₁ hm₂ b φ).φ ⟨δ, Finset.mem_singleton_self δ⟩ = φ :=
  (rfl)

/-- **The class of the thickened map for one datum of a presented map is in the zero set** of
every `A'`: its vector vanishes. -/
theorem toThickenedMap_mem_kuranishiZeroSet (A' : Finset (Datum I M g n)) :
    ObjectProperty.IsoClasses.mk (y.toThickenedMap hy δ hT m' hm₁ hm₂ b φ)
        (ThickenedMap.finite_aut _ (Finset.singleton_nonempty δ)) ∈
      kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A' {δ} :=
  mk_mem_kuranishiZeroSet_iff.mpr fun α _ ↦ congrFun (y.toThickenedMap_e hy δ hT m' hm₁ hm₂ b φ) α


/-- **The footprint of the thickened map for one datum of a presented map** `y` is the class of
every stable map `x` with the smooth nodal map and the parameter of `y`: the footprint map of
`∅ ⊆ {δ}` sends the class of `y.toThickenedMap …` to the point of the thickened space of no data
that `thickenedEmptyEquiv` identifies with the class of `x` in the moduli set. -/
theorem thickenedEmptyEquiv_footprintMap_toThickenedMap (x : StableMap Jfam g n β)
    (hx : x.toSmoothNodalMap = y.toSmoothNodalMap) (hp : x.p = y.p) :
    thickenedEmptyEquiv Jfam g n β (footprintMap (Finset.empty_subset {δ})
        ⟨ObjectProperty.IsoClasses.mk _ (ThickenedMap.finite_aut _ (Finset.singleton_nonempty δ)),
          y.toThickenedMap_mem_kuranishiZeroSet hy δ hT m' hm₁ hm₂ b φ ∅⟩) =
      Groupoid.IsoClasses.mk x := by
  rw [footprintMap_mk, thickenedEmptyEquiv_mk]
  congr 1
  exact StableMap.ext (by simp [hx]) (by simp [hp])

end PresentedMap

end StableMap

end SymplecticGeometry

end
