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
import SymplecticGeometry.Topology.Sets.VietorisTopology
import TauCeti.Topology.ContinuousOn.Extension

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
  the smooth nodal map and the parameter of `x`, the presentation `d` of its curve in `c`, and
  the vector `0`: the presented map `SymplecticGeometry.StableMap.PresentedMap.ofStableMap` of
  `x` for `d`, which `SymplecticGeometry.StableMap.ThickenedMap.ofStableMap` also extends; here
  `h` comes from the stability of the fibres of `c` (`IsStableDomainCurve.two_lt_two_mul_add_add`).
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
`h` comes from the stability of the fibre of `c` over `d.b`. It is `PresentedMap.ofStableMap` for
the presentation `d` at the one datum. -/
-- Exposed, as `ThickenedMap.ofStableMap` is, so that the curve of the presented map is that of
-- `x` in the types of its fields.
@[expose] def toPresentedMap :
    PresentedMap Jfam β (singleton (Datum.ofPerturbationForms (∅ : Divisor I M)
      (c.isStableDomainCurve_fibre d.b).two_lt_two_mul_add_add c Fin.elim0) :
        Finset (Datum I M g n)) :=
  PresentedMap.ofStableMap x _ (uniqueElim (by exact d))

@[simp]
theorem toPresentedMap_toSmoothNodalMap : d.toPresentedMap.toSmoothNodalMap = x.toSmoothNodalMap :=
  PresentedMap.ofStableMap_toSmoothNodalMap ..

@[simp]
theorem toPresentedMap_p : d.toPresentedMap.p = x.p :=
  PresentedMap.ofStableMap_p ..

@[simp]
theorem toPresentedMap_e : d.toPresentedMap.e = 0 :=
  PresentedMap.ofStableMap_e ..

/-- The presentation of the curve of `d.toPresentedMap` in the chart of its datum is `d`. -/
@[simp]
theorem toPresentedMap_presentation_mk :
    -- Stated at the type of the right side: the type of the left side agrees with it only up
    -- to unfolding `toPresentedMap`, so `simp` could not close the `a = a` it leaves at that type.
    @Eq (GraphDatum x c) (d.toPresentedMap.presentation ⟨_, Finset.mem_singleton_self _⟩) d :=
  PresentedMap.ofStableMap_presentation ..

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
  -- At its unique datum, the presentation of `d.toPresentedMap` is `d`, over the curve of
  -- `d.toPresentedMap`, which is that of `x` by definition.
  exact congrArg (·.chartPoint w) d.toPresentedMap_presentation_mk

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

/-- The thickened map for one datum of a presented map `y` extends the presented map with vector
`0` of the smooth nodal map and the parameter of `y`, whose presentation at the datum is the one
given by `m'`, `b` and `φ`. -/
@[simp]
theorem toThickenedMap_toPresentedMap :
    (y.toThickenedMap hy δ hT m' hm₁ hm₂ b φ).toPresentedMap =
      PresentedMap.ofDelbarEqZero y.toSmoothNodalMap y.p
        (y.delbar_eq_zero_of_perturbation_eq_zero hy) {δ} (uniqueElim ⟨m', hm₁, b, φ⟩) :=
  (ThickenedMap.ofDelbarEqZero_toPresentedMap ..).trans <| congrArg _ <|
    funext fun (α : ({δ} : Finset _)) ↦ by
      -- At the one datum of `{δ}`, both presentations are the one given by `m'`, `b` and `φ`,
      -- by `uniqueElim_default` on each side up to unfolding.
      obtain rfl := Subsingleton.elim α ⟨δ, Finset.mem_singleton_self δ⟩; rfl

@[simp]
theorem toThickenedMap_u :
    -- Stated at the type of the right side: the type of the left side agrees with it only up
    -- to unfolding `toThickenedMap`, so `simp` could not close the `a = a` it leaves at that type.
    @Eq ((Σ i, y.curve.X i) → M) (y.toThickenedMap hy δ hT m' hm₁ hm₂ b φ).u y.u :=
  ThickenedMap.ofDelbarEqZero_u ..

-- The family of presentations of `toThickenedMap` is `uniqueElim` of the one given by `m'`, `b`
-- and `φ`, so at the default element `⟨δ, Finset.mem_singleton_self δ⟩` of `{δ}` it is that one
-- by `rfl`.

/-- The presentation of `y.toThickenedMap …` at its datum is the one given by `m'`, `b` and
`φ`. -/
@[simp]
theorem toThickenedMap_presentation_mk :
    (y.toThickenedMap hy δ hT m' hm₁ hm₂ b φ).presentation ⟨δ, Finset.mem_singleton_self δ⟩ =
      ⟨m', hm₁, b, φ⟩ :=
  (rfl)

/-- The point that `y.toThickenedMap …` assigns to `z` in the chart of its datum is the point of
the fibre over `b` that `φ` gives to `z`. -/
theorem chartPoint_toThickenedMap_mk (z : Σ i, y.curve.X i) :
    ((y.toThickenedMap hy δ hT m' hm₁ hm₂ b φ).presentation
        ⟨δ, Finset.mem_singleton_self δ⟩).chartPoint z =
      δ.chart.pointOf φ z := by
  rw [toThickenedMap_presentation_mk]
  -- The presentation is over the curve of `y.toThickenedMap …`, which is that of `y` by
  -- definition, so `chartPoint_def` applies to it up to unfolding.
  exact congrFun (CurveChart.Presentation.chartPoint_def (C := y.curve) _) z

/-- **The class of the thickened map for one datum of a presented map is in the zero set** of
every `A'`: its vector vanishes. -/
theorem toThickenedMap_mem_kuranishiZeroSet (A' : Finset (Datum I M g n)) :
    ObjectProperty.IsoClasses.mk (y.toThickenedMap hy δ hT m' hm₁ hm₂ b φ)
        (ThickenedMap.finite_aut _ (Finset.singleton_nonempty δ)) ∈
      kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A' {δ} :=
  mk_mem_kuranishiZeroSet_iff.mpr (ThickenedMap.vanishesOff_ofDelbarEqZero _ _ _ {δ} _ _ _ _ _ _ A')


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

variable [TopologicalSpace P] {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P] [IsManifold IP ∞ P]
  [FiniteDimensional ℝ F]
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
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M IP P ⊤, K.freezeSmooth = Jfam)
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
    simp [Y]
  -- The vector of `s y` vanishes.
  have h₃ : ContinuousAt (fun y ↦ (StableMap.graph Jfam β {δ} (s y).val).2.2) y₀ := by
    refine ContinuousAt.congr (f := fun _ ↦ 0) continuousAt_const ?_
    filter_upwards [hgraph] with y ⟨hyO, hyg⟩
    rw [hyg, PresentedMap.snd_snd_graph]
    simp [Y]
  -- The image in the chart of `δ` of `s y` is the image of that of `y` under a map `Ψ'` that
  -- reads the coordinate at `γ₀` through the map of the transition `t`, and that is continuous
  -- on the set `S` of pairs `(y, q)` with `y ∈ O` and `q` over `(y.presentation γ₀).b`.
  let S : Set (PresentedMap Jfam β A × (M × ((a : A) → a.val.chart.X))) :=
    {p | p.1 ∈ O ∧ γ₀.val.chart.family.proj (p.2.2 γ₀) = (p.1.presentation γ₀).b}
  let Ψ : S → M × ((γ : ({δ} : Finset (Datum I M g n))) → γ.val.chart.X) := fun p ↦
    (p.val.2.1, (Homeomorph.piUnique fun γ : ({δ} : Finset (Datum I M g n)) ↦ γ.val.chart.X).symm
      (t.fibreMap ⟨(⟨⟨_, hpos _ p.property.1⟩, hOt _ p.property.1⟩, p.val.2.2 γ₀), p.property.2⟩))
  have hΨ : Continuous Ψ :=
    (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal)).prodMk
      ((Homeomorph.continuous _).comp (t.continuous_fibreMap_comp (continuous_b γ₀)
        (continuousOn_pi.mpr hζc) hpos hOt
        (fun q : M × ((a : A) → a.val.chart.X) ↦ q.2 γ₀)
        ((continuous_apply γ₀).comp continuous_snd)))
  let Ψ' := Function.curry (Function.extend Subtype.val Ψ fun _ ↦
    Classical.choice (Y y₀ hy₀O).toPresentedMap.nonempty_prod_pi)
  have hΨ' : ContinuousOn (Function.uncurry Ψ') S := by
    simpa only [Ψ', Function.uncurry_curry] using hΨ.continuousOn_extend_subtypeVal _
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
    change _ = Ψ' y (y.u w, fun α ↦ (y.presentation α).chartPoint w)
    simp only [Ψ', Function.curry_apply, Function.extend_val_apply hH]
    refine Prod.ext (congrFun (toThickenedMap_u ..) w) (funext fun γ ↦ ?_)
    obtain rfl : γ = ⟨δ, Finset.mem_singleton_self δ⟩ := Subsingleton.elim _ _
    refine (chartPoint_toThickenedMap_mk ..).trans ?_
    rw [CurveChart.pointOf_trans]
    refine ((t.pointOf_iso_eq_fibreMap ⟨_, hOt y hyO⟩
      (y.newMarkingIso γ₀ (hpos y hyO) w)).trans (congrArg t.fibreMap (Subtype.ext
        (a2 := ⟨(⟨_, hOt y hyO⟩, (y.presentation γ₀).chartPoint w),
            (y.presentation γ₀).proj_chartPoint w⟩)
        (Prod.ext rfl (y.fibreHomeomorph_mk_newMarkingIso γ₀ _ w))))).trans ?_
    -- `⟨δ, _⟩` is the default point of `{δ}`, at which `Homeomorph.piUnique` evaluates.
    exact ((Homeomorph.piUnique fun γ : ({δ} : Finset (Datum I M g n)) ↦
      γ.val.chart.X).apply_symm_apply _).symm
  exact h₁.prodMk (h₂.prodMk h₃)

end PresentedMap

/-! ### Every Gromov neighbourhood contains one of Pardon's sets -/

variable [TopologicalSpace P] {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P] [IsManifold IP ∞ P]
  [FiniteDimensional ℝ F]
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
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M IP P ⊤, K.freezeSmooth = Jfam)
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
