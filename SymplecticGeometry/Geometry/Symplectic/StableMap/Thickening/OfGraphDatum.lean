/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.GraphNeighbourhood
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Stabilization
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.FootprintMap
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Presented
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Transition
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.FootprintHomeomorph
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.FootprintSection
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
* `SymplecticGeometry.StableMap.PresentedMap.exists_continuousAt_toThickenedMap`: when the
  perturbations of the data of `A` vanish, the presented maps near one whose map meets the
  divisor of `δ` transversally have thickened maps over `{δ}` whose classes in the zero set
  depend continuously on the presented map at that point. Their fields come from a transition
  from the chart of a datum of `A` to that of `δ`
  (`SymplecticGeometry.StableMap.PresentedMap.exists_transition_newMarkingIso`), and the
  continuity of their images in the chart of `δ` follows the proof of
  `SymplecticGeometry.StableMap.thickened.continuousAt_extend`.
* `SymplecticGeometry.StableMap.exists_graphSet_subset_of_mem_nhds`: for a cover `𝒰` of the stable
  curves by charts with unfoldings that has transitions, every neighbourhood of the class of a
  stable map `x` in the Gromov topology contains a set `graphSet Jfam β c N` ([Pardon2016],
  Definition 9.1.3) for a chart `c` of `𝒰`, a rigid datum `d` of `x` in `c` and a neighbourhood
  `N` of the graph of `d`. The presented maps of the data near `d` are sent by
  `exists_continuousAt_toThickenedMap` into the zero set of a datum whose divisor stabilizes the
  domain of `x` (`SymplecticGeometry.StableMap.exists_divisor_stabilizes`), and the footprint
  map from that zero set is continuous for the Gromov topology.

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

variable (h : 2 < 2 * g + n + ℓ) (c : CurveChart g n ℓ)

@[simp]
theorem fst_chartGraphHomeomorph [TopologicalSpace P] (q : P × Compacts (M × c.X)) :
    (chartGraphHomeomorph (I := I) h c q).1 = q.1 :=
  (rfl)

/-- The compact part of the image of `q` under `chartGraphHomeomorph` is the image of that of `q`
under `(m, y) ↦ (m, Y)`, where `Y` is the family whose value at the one datum is `y`. -/
theorem coe_fst_snd_chartGraphHomeomorph [TopologicalSpace P] (q : P × Compacts (M × c.X)) :
    ((chartGraphHomeomorph (I := I) h c q).2.1 : Set (M × ((γ :
        ({Datum.ofPerturbationForms (∅ : Divisor I M) h c Fin.elim0} :
          Finset (Datum I M g n))) → γ.val.chart.X))) =
      (fun p ↦ (p.1, (Homeomorph.piUnique _).symm p.2)) '' (q.2 : Set (M × c.X)) := by
  have hq := (Homeomorph.prodUnique (Compacts (M × c.X)) (c.Γ → Fin 0 → ℝ)).apply_symm_apply q.2
  rw [Homeomorph.coe_prodUnique] at hq
  simp [chartGraphHomeomorph, Prod.map, hq]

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
  marking := uniqueElim d.marking
  marking_point_inl := Unique.forall_iff.mpr (by exact d.marking_point_inl)
  b := uniqueElim d.b
  φ := uniqueElim (by exact d.φ)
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
  refine Prod.ext (by simp) (Prod.ext (Compacts.ext ?_)
    (funext (Unique.forall_iff.mpr (Subsingleton.elim (α := c.Γ → Fin 0 → ℝ) _ _))))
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
    {δ} (uniqueElim hT) (uniqueElim m') (Unique.forall_iff.mpr (by exact hm₁))
    (Unique.forall_iff.mpr (by exact hm₂)) (uniqueElim b) (uniqueElim (by exact φ))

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

-- The families of `toThickenedMap` are `uniqueElim` of `m'`, `b` and `φ`, so at the
-- default element `⟨δ, Finset.mem_singleton_self δ⟩` of `{δ}` they are these by `rfl`.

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

/-- The point that `y.toThickenedMap …` assigns to `z` in the chart of its datum is the point of
the fibre over `b` that `φ` gives to `z`. -/
@[simp]
theorem chartPoint_toThickenedMap_mk (z : Σ i, y.curve.X i) :
    (y.toThickenedMap hy δ hT m' hm₁ hm₂ b φ).chartPoint ⟨δ, Finset.mem_singleton_self δ⟩ z =
      δ.chart.fibreHomeomorph b (Quotient.mk _ (φ z)) :=
  (y.toThickenedMap hy δ hT m' hm₁ hm₂ b φ).chartPoint_def _ z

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

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ F]
  [I.Boundaryless] [TopologicalSpace.PseudoMetrizableSpace M] [T2Space M]

open scoped Topology TauCeti.ComplexManifold in
/-- **The thickened map for one datum of a presented map depends continuously on it.** Let `Jfam`
be the frozen family of a smooth family of almost complex structures, let `A` be a set of data
whose perturbations all vanish, `γ₀ ∈ A`, and let `δ` be a datum whose chart lies in a family `𝒰`
of charts with transitions. Let `y₀` be a presented map over `A` whose map meets the divisor of
`δ` transversally, at the distinct points `z₀ k`, and let `ψ₀` be an isomorphism from the curve of
`y₀`, marked by its marks and the `z₀ k` (the marking `m₀`), to a fibre of the chart of `δ`.

Then there are an open set `O` of presented maps containing `y₀` and a map `s` from the presented
maps over `A` to the zero set of the Kuranishi map of `δ`, continuous at `y₀`, such that for
every `y ∈ O`, `s y` is the class of a thickened map `y.toThickenedMap …` over `{δ}`. -/
theorem exists_continuousAt_toThickenedMap
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, P) P ⊤, K.freezeSmooth = Jfam)
    {A : Finset (Datum I M g n)} (hA : ∀ α : A, α.val.perturbation = 0) (γ₀ : A)
    (y₀ : PresentedMap Jfam β A) (δ : Datum I M g n)
    (hT : IsTransverse y₀.curve.marking y₀.u δ.divisor) {z₀ : Fin δ.r → Σ i, y₀.curve.X i}
    (hz₀ : Function.Injective z₀) (hz₀D : Set.range z₀ = transversePoints y₀.u δ.divisor)
    {𝒰 : ∀ r, Set (CurveChart g n r)} (h𝒰 : HasTransitions 𝒰) (hδ : δ.chart ∈ 𝒰 δ.r)
    {b'₀ : δ.chart.B} {m₀ : Marking y₀.curve.data (Fin n ⊕ Fin δ.r)}
    (hm₀l : ∀ a, m₀.point (.inl a) = y₀.curve.marking.point (.inl a))
    (hm₀r : ∀ k, m₀.point (.inr k) = z₀ k)
    (ψ₀ : AuxiliaryIso 𝓘(ℂ) ∞ m₀ (δ.chart.fibre b'₀).marking) :
    ∃ O : Set (PresentedMap Jfam β A), IsOpen O ∧ y₀ ∈ O ∧
      ∃ s : PresentedMap Jfam β A →
          kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) ∅ {δ},
        ContinuousAt s y₀ ∧ ∀ y ∈ O,
          ∃ (hy : ∀ α : A, α.val.perturbation (y.e α) = 0)
            (hT : IsTransverse y.curve.marking y.u δ.divisor)
            (m' : Marking y.curve.data (Fin n ⊕ Fin δ.r))
            (hm₁ : ∀ i, m'.point (.inl i) = y.curve.marking.point (.inl i))
            (hm₂ : Set.range (fun k ↦ m'.point (.inr k)) = transversePoints y.u δ.divisor)
            (b : δ.chart.B) (φ : AuxiliaryIso 𝓘(ℂ) ∞ m' (δ.chart.fibre b).marking),
            (s y).val = ObjectProperty.IsoClasses.mk (y.toThickenedMap hy δ hT m' hm₁ hm₂ b φ)
              (ThickenedMap.finite_aut _ (Finset.singleton_nonempty δ)) := by
  obtain ⟨O, hO, hy₀O, ζ, hζc, -, _, _, t, -, -, _, -, -, hcl⟩ :=
    exists_transition_newMarkingIso hJ γ₀ y₀ δ hT hz₀ hz₀D h𝒰 hδ hm₀l hm₀r ψ₀
  choose hTO hiff hpos hOt _ using hcl
  have hy (y : PresentedMap Jfam β A) (α : A) : α.val.perturbation (y.e α) = 0 := by
    rw [hA α, LinearMap.zero_apply]
  -- The extra points of the marking by the points over the new marks `ζ · y` are the points that
  -- `y.u` sends into the divisor of `δ`.
  have hm₂ (y : PresentedMap Jfam β A) (hyO : y ∈ O) :=
    y.range_newMarking_point_inr γ₀ (hpos y hyO) (hiff y hyO)
  -- The thickened map over `{δ}` of a presented map of `O`.
  let Y (y : PresentedMap Jfam β A) (hyO : y ∈ O) : ThickenedMap Jfam β {δ} :=
    y.toThickenedMap (hy y) δ (hTO y hyO) (y.newMarking γ₀ (hpos y hyO))
      (y.newMarking_point_inl γ₀ (hpos y hyO)) (hm₂ y hyO) (t.base ⟨_, hOt y hyO⟩)
      ((y.newMarkingIso γ₀ (hpos y hyO)).trans (t.iso ⟨_, hOt y hyO⟩))
  let S' (y : PresentedMap Jfam β A) (hyO : y ∈ O) :
      kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) ∅ {δ} :=
    ⟨_, y.toThickenedMap_mem_kuranishiZeroSet (hy y) δ (hTO y hyO) _
      (y.newMarking_point_inl γ₀ (hpos y hyO)) (hm₂ y hyO) (t.base ⟨_, hOt y hyO⟩)
      ((y.newMarkingIso γ₀ (hpos y hyO)).trans (t.iso ⟨_, hOt y hyO⟩)) ∅⟩
  classical
  let s : PresentedMap Jfam β A →
      kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) ∅ {δ} :=
    fun y ↦ if hyO : y ∈ O then S' y hyO else S' y₀ hy₀O
  have hs (y : PresentedMap Jfam β A) (hyO : y ∈ O) : s y = S' y hyO := dite_eq_left hyO
  refine ⟨O, hO, hy₀O, s, ?_, fun y hyO ↦ ⟨hy y, hTO y hyO, _,
    y.newMarking_point_inl γ₀ (hpos y hyO), hm₂ y hyO, _, _, by rw [hs y hyO]⟩⟩
  have hOn : O ∈ 𝓝 y₀ := hO.mem_nhds hy₀O
  have hgraph : ∀ᶠ y in 𝓝 y₀, ∃ hyO : y ∈ O,
      StableMap.graph Jfam β {δ} (s y).val = (Y y hyO).toPresentedMap.graph := by
    filter_upwards [hOn] with y hyO
    exact ⟨hyO, by rw [hs y hyO, StableMap.graph_mk]⟩
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff,
    (isEmbedding_graph (Finset.singleton_nonempty δ).ne_empty).isInducing.continuousAt_iff]
  -- The parameter of `s y` is that of `y`.
  have h₁ : ContinuousAt (fun y ↦ (StableMap.graph Jfam β {δ} (s y).val).1) y₀ := by
    refine continuous_p.continuousAt.congr ?_
    filter_upwards [hgraph] with y ⟨hyO, hyg⟩
    rw [hyg, PresentedMap.fst_graph]
    exact (toThickenedMap_p ..).symm
  -- The vector of `s y` vanishes.
  have h₃ : ContinuousAt (fun y ↦ (StableMap.graph Jfam β {δ} (s y).val).2.2) y₀ := by
    refine ContinuousAt.congr (f := fun _ ↦ 0) continuousAt_const ?_
    filter_upwards [hgraph] with y ⟨hyO, hyg⟩
    rw [hyg, PresentedMap.snd_snd_graph]
    exact (toThickenedMap_e ..).symm
  -- The image in the chart of `δ` of `s y` is the image of that of `y` under a map `Ψ'` that
  -- reads the coordinate at `γ₀` through the map of the transition `t`, and that is continuous
  -- on the set `S` of pairs `(y, q)` with `y ∈ O` and `q` over `y.b γ₀`.
  let S : Set (PresentedMap Jfam β A × (M × ((a : A) → a.val.chart.X))) :=
    {p | p.1 ∈ O ∧ γ₀.val.chart.family.proj (p.2.2 γ₀) = p.1.b γ₀}
  let Ψ : S → M × ((γ : ({δ} : Finset (Datum I M g n))) → γ.val.chart.X) := fun p ↦
    (p.val.2.1, (Homeomorph.piUnique fun γ : ({δ} : Finset (Datum I M g n)) ↦ γ.val.chart.X).symm
      (t.fibreMap ⟨(⟨⟨_, hpos _ p.property.1⟩, hOt _ p.property.1⟩, p.val.2.2 γ₀), p.property.2⟩))
  have hΨ : Continuous Ψ :=
    (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal)).prodMk
      ((Homeomorph.continuous _).comp (thickened.continuous_fibreMap_b_toPresented γ₀ t
        (continuous_b γ₀) (continuousOn_pi.mpr hζc) hpos hOt))
  let Ψ' (y : PresentedMap Jfam β A) (q : M × ((a : A) → a.val.chart.X)) :
      M × ((γ : ({δ} : Finset (Datum I M g n))) → γ.val.chart.X) :=
    if hp : (y, q) ∈ S then Ψ ⟨(y, q), hp⟩ else
      Classical.choice (Y y₀ hy₀O).toPresentedMap.nonempty_prod_pi
  have hΨ' : ContinuousOn (Function.uncurry Ψ') S :=
    continuousOn_iff_continuous_domRestrict.mpr (hΨ.congr fun p ↦
      by simp only [Set.domRestrict_apply, Function.uncurry_def, Ψ', Prod.mk.eta, p.property,
        ↓reduceDIte])
  have hS : ∀ᶠ y in 𝓝 y₀, ∀ q ∈ y.chartImage, (y, q) ∈ S := by
    filter_upwards [hOn] with y hyO q hq
    exact ⟨hyO, y.proj_eq_b_of_mem γ₀ hq⟩
  have h₂ : ContinuousAt (fun y ↦ (StableMap.graph Jfam β {δ} (s y).val).2.1) y₀ := by
    refine TopologicalSpace.Compacts.continuousAt_of_coe_eq_image_of_continuousWithinAt
      continuous_chartImage.continuousAt hS
      (fun q hq ↦ hΨ'.continuousWithinAt (hS.self_of_nhds q hq)) ?_
    filter_upwards [hgraph, hS] with y ⟨hyO, hyg⟩ hyS
    rw [hyg, PresentedMap.fst_snd_graph, PresentedMap.coe_chartImage,
      PresentedMap.coe_chartImage, ← Set.range_comp]
    refine congrArg Set.range (funext fun (w : Σ i, y.curve.X i) ↦ ?_)
    have hH := hyS _ (y.mk_mem_chartImage w)
    -- The curve of `Y y hyO` is that of `y` by definition, so `w` is a point of both.
    change _ = Ψ' y (y.u w, fun α ↦ y.chartPoint α w)
    rw [show Ψ' y _ = Ψ ⟨_, hH⟩ from dite_eq_left hH]
    refine Prod.ext (congrFun (toThickenedMap_u ..) w) (funext fun γ ↦ ?_)
    obtain rfl : γ = ⟨δ, Finset.mem_singleton_self δ⟩ := Subsingleton.elim _ _
    refine (chartPoint_toThickenedMap_mk ..).trans ?_
    rw [AuxiliaryIso.trans_apply]
    refine ((t.fibreHomeomorph_iso_eq_fibreMap ⟨_, hOt y hyO⟩
      (y.newMarkingIso γ₀ (hpos y hyO) w)).trans (congrArg t.fibreMap (Subtype.ext
        (a2 := ⟨(⟨_, hOt y hyO⟩, y.chartPoint γ₀ w), y.proj_chartPoint γ₀ w⟩)
        (Prod.ext rfl (y.fibreHomeomorph_mk_newMarkingIso γ₀ _ w))))).trans ?_
    -- `⟨δ, _⟩` is the default point of `{δ}`, at which `Homeomorph.piUnique` evaluates.
    exact ((Homeomorph.piUnique fun γ : ({δ} : Finset (Datum I M g n)) ↦
      γ.val.chart.X).apply_symm_apply _).symm
  exact h₁.prodMk (h₂.prodMk h₃)

end PresentedMap

/-! ### Every Gromov neighbourhood contains one of Pardon's sets -/

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ F]
  [I.Boundaryless] [TopologicalSpace.PseudoMetrizableSpace M] [T2Space M]

open scoped Topology TauCeti.ComplexManifold in
/-- **Every Gromov neighbourhood of a stable map contains one of Pardon's sets around it.** Let
`Jfam` be the frozen family of a smooth family of almost complex structures, and let `𝒰` be a
family of charts of stable curves that covers them by charts with unfoldings and has transitions.
For a stable map `x` and a neighbourhood `U` of its class in the moduli space with the Gromov
topology, there are a chart `c` of `𝒰` with unfoldings, a rigid datum `d` of `x` in `c` and a
neighbourhood `N` of the graph of `d` whose set `graphSet Jfam β c N` lies in `U`.

A stable map whose graph in `c` is close to that of `x` is a presented map over the datum of `c`
without perturbation (`GraphDatum.toPresentedMap`) close to that of `x`. Through a datum whose
divisor stabilizes the domain of `x` (`exists_divisor_stabilizes`), with chart in `𝒰`, it is then
the footprint of a point of the zero set of that datum close to one over `x`
(`PresentedMap.exists_continuousAt_toThickenedMap`), and the Gromov topology makes the footprint
map from that zero set continuous. -/
theorem exists_graphSet_subset_of_mem_nhds
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, P) P ⊤, K.freezeSmooth = Jfam)
    {𝒰 : ∀ r, Set (CurveChart g n r)} (h𝒰 : IsUnfoldingCover 𝒰) (h𝒰' : HasTransitions 𝒰)
    (x : StableMap Jfam g n β) {U : Set (moduli Jfam g n β)}
    (hU : U ∈ 𝓝 (Groupoid.IsoClasses.mk x)) :
    ∃ (ℓ : ℕ) (c : CurveChart g n ℓ), c ∈ unfoldableCharts 𝒰 ℓ ∧
      ∃ d : GraphDatum x c, d.IsRigid ∧ ∃ N ∈ 𝓝 d.graph, graphSet Jfam β c N ⊆ U := by
  -- A datum `α` whose divisor stabilizes the domain of `x`, with its chart in `𝒰`.
  obtain ⟨D, hT, -, r, m₀, hm₀l, hm₀r, hC⟩ := x.exists_divisor_stabilizes
  obtain ⟨c₀, hc₀, b'₀, ⟨ψ₀⟩⟩ := h𝒰.exists_auxiliaryIso hC
  set α := Datum.ofPerturbationForms D hC.two_lt_two_mul_add_add c₀ Fin.elim0
  -- A rigid datum of `x`, and its presented map over the datum `δ₀` of its chart.
  obtain ⟨ℓ, c, hc, d, hd⟩ := h𝒰.exists_graphDatum_isRigid x
  set h := (c.isStableDomainCurve_fibre d.b).two_lt_two_mul_add_add
  -- The obstruction space of `δ₀` has one point, so its perturbation vanishes.
  have hA (γ : ({Datum.ofPerturbationForms (∅ : Divisor I M) h c Fin.elim0} :
      Finset (Datum I M g n))) : γ.val.perturbation = 0 := by
    obtain ⟨_, hγ⟩ := γ
    obtain rfl := Finset.mem_singleton.mp hγ
    exact Subsingleton.elim (α := (c.Γ → Fin 0 → ℝ) →ₗ[ℝ] _) _ _
  obtain ⟨O, hO, hy₀O, s, hs, hsO⟩ := PresentedMap.exists_continuousAt_toThickenedMap hJ hA
    ⟨_, Finset.mem_singleton_self _⟩ d.toPresentedMap α hT
    (m₀.point_injective.comp Sum.inr_injective) hm₀r h𝒰' (mem_unfoldableCharts_iff.mp hc₀).1
    hm₀l (fun _ ↦ rfl) ψ₀
  -- The footprint of `s y` is the class of every stable map with the map and parameter of `y`.
  have hfoot (y) (hy : y ∈ O) (x' : StableMap Jfam g n β)
      (hx' : x'.toSmoothNodalMap = y.toSmoothNodalMap) (hp : x'.p = y.p) :
      thickenedEmptyEquiv Jfam g n β (footprintMap (Finset.empty_subset {α}) (s y)) =
        Groupoid.IsoClasses.mk x' := by
    obtain ⟨hy', hT', m', hm₁, hm₂, b, φ, hsy⟩ := hsO y hy
    rw [show s y = ⟨_, y.toThickenedMap_mem_kuranishiZeroSet hy' α hT' m' hm₁ hm₂ b φ ∅⟩ from
      Subtype.ext hsy]
    exact y.thickenedEmptyEquiv_footprintMap_toThickenedMap hy' α hT' m' hm₁ hm₂ b φ x' hx' hp
  -- The preimage of the interior of `U` in the zero set of `α` is a neighbourhood of `s y₀`.
  have hV : (fun z ↦ thickenedEmptyEquiv Jfam g n β (footprintMap (Finset.empty_subset {α}) z)) ⁻¹'
      interior U ∈ 𝓝 (s d.toPresentedMap) :=
    (isOpen_interior.preimage (continuous_thickenedEmptyEquiv_footprintMap α)).mem_nhds <| by
      rw [Set.mem_preimage, hfoot _ hy₀O x rfl rfl]
      exact mem_interior_iff_mem_nhds.mpr hU
  obtain ⟨N', hN', hN'W⟩ := Filter.mem_comap.mp <|
    PresentedMap.isInducing_graph.nhds_eq_comap d.toPresentedMap ▸
      Filter.inter_mem (hO.mem_nhds hy₀O) (hs hV)
  refine ⟨ℓ, c, hc, d, hd, chartGraphHomeomorph h c ⁻¹' N',
    (chartGraphHomeomorph h c).continuous.continuousAt.preimage_mem_nhds
      (d.graph_toPresentedMap ▸ hN'), ?_⟩
  intro _ hy
  obtain ⟨x', d', rfl, hd'⟩ := mem_graphSet_iff.mp hy
  have hW : d'.toPresentedMap ∈ O ∩ s ⁻¹' ((fun z ↦ thickenedEmptyEquiv Jfam g n β
      (footprintMap (Finset.empty_subset {α}) z)) ⁻¹' interior U) :=
    hN'W (by rwa [Set.mem_preimage, d'.graph_toPresentedMap])
  exact interior_subset (hfoot _ hW.1 x' rfl rfl ▸ hW.2)

end StableMap

end SymplecticGeometry

end
