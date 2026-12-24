/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.FootprintMap
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.SliceRegularity
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Transition
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.FootprintHomeomorph
import TauCeti.Topology.Maps.LocalSections
import SymplecticGeometry.Topology.Sets.VietorisTopology
import SymplecticGeometry.Topology.Maps.Strict

/-!
# Local sections of the footprint maps

For finite sets `A ⊆ B` of thickening data with `A` not empty, this file shows that near the
image `c₀` of a point `d` of the zero set of the Kuranishi maps of the data of `B \ A`, the
footprint map `SymplecticGeometry.StableMap.footprintMap` of `A ⊆ B` has a section `s` with
`s c₀ = d`, as a step of the homeomorphism axiom in the proof of [Pardon2016], Theorem 9.2.10.
From these it proves that axiom for every `A`, reducing the case `A = ∅` to that of one datum.
The extension of a representative of a class near `c₀` takes the vector `0` at the data of
`B \ A` ([Pardon2016], Definition 9.2.4), and its fields there come from transitions between
charts (`SymplecticGeometry.CurveChart.Transition`).

* `SymplecticGeometry.StableMap.ThickenedMap.FollowsTransitions`: a `B`-thickened map `y` follows
  transitions `t γ` from the chart of a datum `α ∈ A` to those of the data `γ` of `B \ A`, along
  new marks `ζ γ`: at each such `γ`, its point of the base and its points in the chart are those
  that `t γ` gives at `((y.presentation α).b, ζ γ)`.
* `SymplecticGeometry.StableMap.ThickenedMap.exists_restrict_eq_transition`: an `A`-thickened
  map whose map meets the divisor of each datum `γ` of `B \ A` transversally, at the points over
  given new marks of the chart of a datum `α ∈ A` that lie in the open set of a transition from
  the chart of `α` to that of `γ`, is the restriction of a `B`-thickened map with vanishing
  vectors at the data of `B \ A`, whose fields there are read through the transitions. It is
  `ThickenedMap.extend`, with the marking by the points over the new marks
  (`PresentedMap.newMarking`) and the arrow `PresentedMap.newMarkingIso` followed by the arrow of
  the transition.
* `SymplecticGeometry.StableMap.thickened.exists_restrict_eq_transition`: the same for a class
  of `A`-thickened maps whose every representative meets these conditions: it is the class of
  the restriction of such a `B`-thickened map, whose automorphism group is finite since `B` is
  not empty (`ThickenedMap.finite_aut`).
* `SymplecticGeometry.StableMap.ThickenedMap.coe_chartImage_eq_image_restrict`: for such an
  extension, the image in the charts is the image of that of the restriction under a map that
  keeps the coordinates at the data of `A` and reads those at `B \ A` through the transitions.
* `SymplecticGeometry.StableMap.thickened.exists_extend`: the section `s` near `c₀`, on an open
  neighbourhood of `c₀` in the image of the footprint map, with the data that describe it: maps
  `ζ γ k` that follow the transverse intersection points
  (`PresentedMap.exists_transition_newMarkingIso`, read on the presented maps of the classes,
  `thickened.toPresented`, which have the graphs of their representatives), the transitions
  `t γ`, and the points `b γ` of the base that they give, continuous near `c₀`. At `c₀` the
  section takes the given representative of `d`; elsewhere it takes the extension of the class
  given by `thickened.exists_restrict_eq_transition`.
* `SymplecticGeometry.StableMap.thickened.continuous_fibreMap_b_toPresented`: the map of a
  transition from the chart of a datum `α ∈ A`, at a position of new marks over
  `((c.toPresented A).presentation α).b` that varies continuously with `c`, is continuous in `c` and
  in the point of the chart of `α` over `((c.toPresented A).presentation α).b` that it is applied
  to.
* `SymplecticGeometry.StableMap.thickened.continuousAt_extend`: this section is continuous at
  `c₀`. Its parameter and its vectors are those of the class at the data of `A` and `0` at those
  of `B \ A`. Its image in the charts is that of the class, with the coordinates at `B \ A` read
  through the continuous maps of the transitions, so it varies continuously by
  `TopologicalSpace.Compacts.continuousAt_of_coe_eq_image_of_continuousWithinAt`.
* `SymplecticGeometry.StableMap.isOpenMap_footprintMap_of_ne_empty`: so the footprint map is an
  open map, for `A ≠ ∅`.
* `SymplecticGeometry.StableMap.isOpen_of_subset_range_footprintMap`: a set of the thickened
  space of `A` inside the image of the footprint map of `A ⊆ B`, with open preimage, is open. For
  `A ≠ ∅` it is the image of its preimage under the open footprint map. The case `A = ∅` reduces
  to the case of one datum: the preimage of the set under the footprint map of `∅ ⊆ {α}`, for any
  datum `α`, is the set of points whose class over `{α}` is the image, under the open footprint
  map of `{α} ⊆ insert α B`, of an open set
  (`SymplecticGeometry.StableMap.isOpen_thickened_empty_iff`,
  `SymplecticGeometry.StableMap.mem_range_footprintMap_of_footprintMap_mem_range`,
  `SymplecticGeometry.StableMap.continuous_footprintMapZeroSet` and the cocycle condition). Only
  the charts of the data of `B` are asked to lie in `𝒰`, not that of `α`, so any datum `α` works.
* `SymplecticGeometry.StableMap.isOpen_range_footprintMap` and
  `SymplecticGeometry.StableMap.isQuotientMap_footprintMap`: the homeomorphism axiom for every
  `A`, in the form of the fields `isOpen_range_footprintMap` and `isQuotientMap_footprintMap` of
  `TauCeti.ImplicitAtlas.Core`: the range of the footprint map is open, and the footprint map is
  a quotient map onto it (`Topology.isStrictMap_of_isOpen_of_subset_range`). Both follow from
  `SymplecticGeometry.StableMap.isOpen_of_subset_range_footprintMap`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.2.4 and the proof of Theorem 9.2.10.
-/

public noncomputable section

open scoped Manifold ContDiff Topology
open TauCeti TauCeti.NodalGluing

namespace SymplecticGeometry

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {P : Type}
  {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)}

/-- **A thickened map that follows transitions.** Let `A ⊆ B`, `α ∈ A`, let `y` be a `B`-thickened
map, and for each datum `γ` of `B \ A` let `ζ γ` be a tuple of points of the smooth locus of the
chart of `α` and `t γ` a transition from the chart of `α` to that of `γ`. Then `y` follows the
transitions `t` along `ζ` when at each datum `γ` of `B \ A`, with `α` read as a datum of `B`, the
pair `((y.presentation α).b, ζ γ)` is a position of new marks in the open set of `t γ`,
`(y.presentation γ).b` is the point of the base that `t γ` gives there, and the point in the chart
of `γ` of each `z` is the image of `(y.presentation α).φ z` under the arrow of `t γ` there. -/
def ThickenedMap.FollowsTransitions {B : Finset (Datum I M g n)} (h : A ⊆ B)
    (y : ThickenedMap Jfam β B) (α : A) (ζ : ∀ γ : B, γ.val ∉ A → Fin γ.val.r → α.val.chart.Y)
    {b₀ : ∀ γ : B, γ.val ∉ A → α.val.chart.B}
    {y₀ : ∀ γ : B, γ.val ∉ A → Fin γ.val.r → α.val.chart.Y}
    {h₀ : ∀ γ hγ, (b₀ γ hγ, y₀ γ hγ) ∈ α.val.chart.newMarkPositions γ.val.r}
    {b'₀ : ∀ γ : B, γ.val ∉ A → γ.val.chart.B}
    {e : ∀ γ hγ, α.val.chart.fibreWithMarks (b₀ γ hγ) (y₀ γ hγ) (h₀ γ hγ) ⟶
      γ.val.chart.fibre (b'₀ γ hγ)}
    (t : ∀ γ hγ, α.val.chart.Transition γ.val.chart _ _ (h₀ γ hγ) (b'₀ γ hγ) (e γ hγ)) : Prop :=
  ∀ γ hγ, ∃ (hp : ((y.presentation ⟨α, h α.property⟩).b, ζ γ hγ) ∈ α.val.chart.newMarkPositions
      γ.val.r)
    (hO : ⟨_, hp⟩ ∈ (t γ hγ).O), (y.presentation γ).b = (t γ hγ).base ⟨_, hO⟩ ∧
    ∀ z, (y.presentation γ).chartPoint z = (γ.val.chart.fibreHomeomorph ((t γ hγ).base ⟨_, hO⟩)
      (Quotient.mk _
          (((t γ hγ).iso ⟨⟨((y.presentation ⟨α, h α.property⟩).b, ζ γ hγ), hp⟩, hO⟩).toIso
        ((y.presentation ⟨α, h α.property⟩).φ z))) : γ.val.chart.X)

section FollowsTransitions

variable {B : Finset (Datum I M g n)} {h : A ⊆ B} {y : ThickenedMap Jfam β B} {α : A}
  {ζ : ∀ γ : B, γ.val ∉ A → Fin γ.val.r → α.val.chart.Y}
  {b₀ : ∀ γ : B, γ.val ∉ A → α.val.chart.B}
  {y₀ : ∀ γ : B, γ.val ∉ A → Fin γ.val.r → α.val.chart.Y}
  {h₀ : ∀ γ hγ, (b₀ γ hγ, y₀ γ hγ) ∈ α.val.chart.newMarkPositions γ.val.r}
  {b'₀ : ∀ γ : B, γ.val ∉ A → γ.val.chart.B}
  {e : ∀ γ hγ, α.val.chart.fibreWithMarks (b₀ γ hγ) (y₀ γ hγ) (h₀ γ hγ) ⟶
    γ.val.chart.fibre (b'₀ γ hγ)}
  {t : ∀ γ hγ, α.val.chart.Transition γ.val.chart _ _ (h₀ γ hγ) (b'₀ γ hγ) (e γ hγ)}

theorem ThickenedMap.followsTransitions_def : y.FollowsTransitions h α ζ t ↔
    ∀ γ hγ, ∃ (hp : ((y.presentation ⟨α, h α.property⟩).b, ζ γ hγ) ∈ α.val.chart.newMarkPositions
        γ.val.r)
      (hO : ⟨_, hp⟩ ∈ (t γ hγ).O), (y.presentation γ).b = (t γ hγ).base ⟨_, hO⟩ ∧
      ∀ z, (y.presentation γ).chartPoint z = (γ.val.chart.fibreHomeomorph ((t γ hγ).base ⟨_, hO⟩)
        (Quotient.mk _
            (((t γ hγ).iso ⟨⟨((y.presentation ⟨α, h α.property⟩).b, ζ γ hγ), hp⟩, hO⟩).toIso
          ((y.presentation ⟨α, h α.property⟩).φ z))) : γ.val.chart.X) :=
  Iff.rfl

end FollowsTransitions

/-- **A thickened map extends through transitions.** Let `A ⊆ B`, `α ∈ A`, and let `x` be an
`A`-thickened map. Suppose that at each datum `γ` of `B \ A`, the map of `x` is transverse to the
divisor of `γ` and sends into it exactly the points whose points in the chart of `α` are the
`ζ γ k`, that `((x.presentation α).b, ζ γ)` is a position of new marks, and that it lies in the open
set of a transition `t γ` from the chart of `α` to that of `γ`.

Then `x` is the restriction of a `B`-thickened map `y` whose vectors vanish at the data of
`B \ A` (an extension `ThickenedMap.extend`) that follows the transitions `t` along `ζ`
(`ThickenedMap.FollowsTransitions`). -/
theorem ThickenedMap.exists_restrict_eq_transition {B : Finset (Datum I M g n)} (h : A ⊆ B)
    (x : ThickenedMap Jfam β A) (α : A)
    (hT : ∀ γ : B, γ.val ∉ A → IsTransverse x.curve.marking x.u γ.val.divisor)
    {ζ : ∀ γ : B, γ.val ∉ A → Fin γ.val.r → α.val.chart.Y}
    (hiff : ∀ γ hγ z, x.u z ∈ γ.val.divisor.carrier ↔
      ∃ k, (x.presentation α).chartPoint z = α.val.chart.family.incl (ζ γ hγ k))
    (hp : ∀ γ hγ, ((x.presentation α).b, ζ γ hγ) ∈ α.val.chart.newMarkPositions γ.val.r)
    {b₀ : ∀ γ : B, γ.val ∉ A → α.val.chart.B}
    {y₀ : ∀ γ : B, γ.val ∉ A → Fin γ.val.r → α.val.chart.Y}
    {h₀ : ∀ γ hγ, (b₀ γ hγ, y₀ γ hγ) ∈ α.val.chart.newMarkPositions γ.val.r}
    {b'₀ : ∀ γ : B, γ.val ∉ A → γ.val.chart.B}
    {e : ∀ γ hγ, α.val.chart.fibreWithMarks (b₀ γ hγ) (y₀ γ hγ) (h₀ γ hγ) ⟶
      γ.val.chart.fibre (b'₀ γ hγ)}
    (t : ∀ γ hγ, α.val.chart.Transition γ.val.chart _ _ (h₀ γ hγ) (b'₀ γ hγ) (e γ hγ))
    (hO : ∀ γ hγ, ⟨_, hp γ hγ⟩ ∈ (t γ hγ).O) :
    ∃ (y : ThickenedMap Jfam β B) (hz : ∀ γ : B, γ.val ∉ A → y.e γ = 0), y.restrict h hz = x ∧
      y.FollowsTransitions h α ζ t := by
  have hm₂ (γ : B) (hγ : γ.val ∉ A) :
      Set.range (fun k ↦ (x.newMarking α (hp γ hγ)).point (.inr k)) =
        transversePoints x.u γ.val.divisor := by
    ext z
    simp only [PresentedMap.newMarking_point_inr, Set.mem_range, mem_transversePoints, hiff γ hγ z]
    exact exists_congr fun k ↦ eq_comm.trans (x.eq_newMarkPoint_iff α (hp γ hγ))
  set y := x.extend h hT (fun γ hγ ↦ x.newMarking α (hp γ hγ))
    (fun γ hγ i ↦ x.newMarking_point_inl α (hp γ hγ) i) hm₂
    (fun γ hγ ↦ (t γ hγ).base ⟨_, hO γ hγ⟩)
    (fun γ hγ ↦ (x.newMarkingIso α (hp γ hγ)).trans ((t γ hγ).iso ⟨_, hO γ hγ⟩))
  -- At `α`, the presentation of `y` is that of `x` (`extend_presentation_of_mem`); the
  -- conditions are moved along that equality.
  have key (γ : B) (hγ : γ.val ∉ A) (d' : α.val.chart.Presentation x.curve)
      (hd : d' = x.presentation α) :
      ∃ (hp' : (d'.b, ζ γ hγ) ∈ α.val.chart.newMarkPositions γ.val.r)
        (hO' : ⟨_, hp'⟩ ∈ (t γ hγ).O),
        (t γ hγ).base ⟨_, hO γ hγ⟩ = (t γ hγ).base ⟨_, hO'⟩ ∧ ∀ z : Σ i, x.curve.X i,
          (γ.val.chart.fibreHomeomorph ((t γ hγ).base ⟨_, hO γ hγ⟩)
            (Quotient.mk _ (((t γ hγ).iso ⟨_, hO γ hγ⟩).toIso
              (x.newMarkingIso α (hp γ hγ) z))) : γ.val.chart.X) =
          γ.val.chart.fibreHomeomorph ((t γ hγ).base ⟨_, hO'⟩)
            (Quotient.mk _ (((t γ hγ).iso ⟨⟨(d'.b, ζ γ hγ), hp'⟩, hO'⟩).toIso (d'.φ z))) := by
    subst hd
    exact ⟨hp γ hγ, hO γ hγ, rfl, fun z ↦ by rw [PresentedMap.coe_newMarkingIso]⟩
  refine ⟨y, extend_e_of_notMem h x hT _ _ hm₂ _ _, restrict_extend ..,
    followsTransitions_def.mpr fun γ hγ ↦ ?_⟩
  obtain ⟨hp', hO', hb', hc'⟩ := key γ hγ _
    (extend_presentation_of_mem h x hT _ _ hm₂ _ _ ⟨α, h α.property⟩ α.property)
  have hyγ := extend_presentation_of_notMem h x hT (fun γ hγ ↦ x.newMarking α (hp γ hγ))
    (fun γ hγ i ↦ x.newMarking_point_inl α (hp γ hγ) i) hm₂
    (fun γ hγ ↦ (t γ hγ).base ⟨_, hO γ hγ⟩)
    (fun γ hγ ↦ (x.newMarkingIso α (hp γ hγ)).trans ((t γ hγ).iso ⟨_, hO γ hγ⟩)) γ hγ
  refine ⟨hp', hO', (congrArg CurveChart.Presentation.b hyγ).trans hb',
    fun (z : Σ i, x.curve.X i) ↦ ?_⟩
  exact (((congrArg (·.chartPoint z) hyγ).trans
      (CurveChart.Presentation.chartPoint_apply _ z)).trans
    (by rw [AuxiliaryIso.trans_apply, AuxiliaryIso.coe_toIso])).trans (hc' z)

/-- **The image in the charts of an extension through transitions.** Let `A ⊆ B`, `α ∈ A`, and
let `y` be a `B`-thickened map with vanishing vectors at the data of `B \ A` that follows
transitions `t` along `ζ` (`ThickenedMap.FollowsTransitions`), as in
`ThickenedMap.exists_restrict_eq_transition`.
Then the image in the charts of `y` is the image of that of its restriction to `A` under any map `F`
that, on a point `(m, v)` of the latter, keeps `m` and the coordinates `v a` at the data of `A`, and
at each `γ ∈ B \ A` takes the value of the continuous map `CurveChart.Transition.fibreMap` of `t γ`
at the position `((y.presentation α).b, ζ γ)`, wherever that lies in the open set of `t γ`, and the
point `v α`, which lies over `(y.presentation α).b`. -/
theorem ThickenedMap.coe_chartImage_eq_image_restrict {B : Finset (Datum I M g n)} (h : A ⊆ B)
    (y : ThickenedMap Jfam β B) (hz : ∀ γ : B, γ.val ∉ A → y.e γ = 0) (α : A)
    {ζ : ∀ γ : B, γ.val ∉ A → Fin γ.val.r → α.val.chart.Y}
    {b₀ : ∀ γ : B, γ.val ∉ A → α.val.chart.B}
    {y₀ : ∀ γ : B, γ.val ∉ A → Fin γ.val.r → α.val.chart.Y}
    {h₀ : ∀ γ hγ, (b₀ γ hγ, y₀ γ hγ) ∈ α.val.chart.newMarkPositions γ.val.r}
    {b'₀ : ∀ γ : B, γ.val ∉ A → γ.val.chart.B}
    {e : ∀ γ hγ, α.val.chart.fibreWithMarks (b₀ γ hγ) (y₀ γ hγ) (h₀ γ hγ) ⟶
      γ.val.chart.fibre (b'₀ γ hγ)}
    {t : ∀ γ hγ, α.val.chart.Transition γ.val.chart _ _ (h₀ γ hγ) (b'₀ γ hγ) (e γ hγ)}
    (hy : y.FollowsTransitions h α ζ t)
    (F : M × ((a : A) → a.val.chart.X) → M × ((γ : B) → γ.val.chart.X))
    (hF : ∀ q ∈ (y.restrict h hz).chartImage, (F q).1 = q.1 ∧
      (∀ a : A, (F q).2 ⟨a, h a.property⟩ = q.2 a) ∧
      ∀ γ hγ (hp : ((y.presentation ⟨α, h α.property⟩).b, ζ γ hγ) ∈ α.val.chart.newMarkPositions
          γ.val.r)
        (hO : ⟨_, hp⟩ ∈ (t γ hγ).O)
        (hq : α.val.chart.family.proj (q.2 α) = (y.presentation ⟨α, h α.property⟩).b),
        (F q).2 γ = (t γ hγ).fibreMap ⟨(⟨_, hO⟩, q.2 α), hq⟩) :
    (y.chartImage : Set (M × ((γ : B) → γ.val.chart.X))) = F '' (y.restrict h hz).chartImage := by
  rw [PresentedMap.coe_chartImage, PresentedMap.coe_chartImage, ← Set.range_comp]
  refine congrArg Set.range (funext fun w ↦ ?_)
  obtain ⟨h₁, h₂, h₃⟩ := hF _ ((y.restrict h hz).mk_mem_chartImage w)
  refine (Prod.ext h₁ (funext fun γ ↦ ?_)).symm
  by_cases hγ : γ.val ∈ A
  · exact (h₂ ⟨γ.val, hγ⟩).trans (chartPoint_restrict h y hz ⟨γ.val, hγ⟩ w)
  obtain ⟨hp, hO, -, hchart⟩ := followsTransitions_def.mp hy γ hγ
  have hq : α.val.chart.family.proj (((y.restrict h hz).presentation α).chartPoint w) =
      (y.presentation ⟨α, h α.property⟩).b :=
    (((y.restrict h hz).presentation α).proj_chartPoint w).trans
      (congrArg CurveChart.Presentation.b (restrict_presentation h y hz α))
  refine (h₃ γ hγ hp hO hq).trans (Eq.trans ?_ ((hchart w).trans
    ((t γ hγ).fibreHomeomorph_iso_eq_fibreMap ⟨_, hO⟩
        ((y.presentation ⟨α, h α.property⟩).φ w))).symm)
  exact congrArg (t γ hγ).fibreMap (Subtype.ext (Prod.ext rfl
    ((chartPoint_restrict h y hz α w).trans ((y.presentation _).chartPoint_apply w))))

/-- **A class of thickened maps extends through transitions.** Let `A ⊆ B`, `α ∈ A`, and let `c` be
a class of `A`-thickened maps. Suppose that for every representative `x` of `c` and each datum `γ`
of `B \ A`, the map of `x` is transverse to the divisor of `γ` and sends into it exactly the points
whose points in the chart of `α` are the `ζ γ k`, and that `((x.presentation α).b, ζ γ)` is a
position of new marks in the open set of a transition `t γ` from the chart of `α` to that of `γ`,
which `t γ` sends to `b γ`.
Then `c` is the class of the restriction of a `B`-thickened map `y` with finite automorphism group
and vanishing vectors at the data of `B \ A` that follows the transitions `t` along `ζ`
(`ThickenedMap.FollowsTransitions`) and has `(y.presentation γ).b = b γ` at each datum `γ` of
`B \ A`. This is `ThickenedMap.exists_restrict_eq_transition` applied to a representative of `c`. -/
theorem thickened.exists_restrict_eq_transition {B : Finset (Datum I M g n)} (h : A ⊆ B) (α : A)
    {ζ : ∀ γ : B, γ.val ∉ A → Fin γ.val.r → α.val.chart.Y}
    {b₀ : ∀ γ : B, γ.val ∉ A → α.val.chart.B}
    {y₀ : ∀ γ : B, γ.val ∉ A → Fin γ.val.r → α.val.chart.Y}
    {h₀ : ∀ γ hγ, (b₀ γ hγ, y₀ γ hγ) ∈ α.val.chart.newMarkPositions γ.val.r}
    {b'₀ : ∀ γ : B, γ.val ∉ A → γ.val.chart.B}
    {e : ∀ γ hγ, α.val.chart.fibreWithMarks (b₀ γ hγ) (y₀ γ hγ) (h₀ γ hγ) ⟶
      γ.val.chart.fibre (b'₀ γ hγ)}
    (t : ∀ γ hγ, α.val.chart.Transition γ.val.chart _ _ (h₀ γ hγ) (b'₀ γ hγ) (e γ hγ))
    {b : ∀ γ : B, γ.val ∉ A → γ.val.chart.B} {c : thickened Jfam g n β A}
    (hc : ∀ γ hγ (x : ThickenedMap Jfam β A) (hx : Finite (CategoryTheory.Aut x)),
      CategoryTheory.ObjectProperty.IsoClasses.mk x hx = c →
      IsTransverse x.curve.marking x.u γ.val.divisor ∧
      (∀ z, x.u z ∈ γ.val.divisor.carrier ↔
        ∃ k, (x.presentation α).chartPoint z = α.val.chart.family.incl (ζ γ hγ k)) ∧
      ∃ (hp : ((x.presentation α).b, ζ γ hγ) ∈ α.val.chart.newMarkPositions γ.val.r)
        (hO : ⟨_, hp⟩ ∈ (t γ hγ).O), (t γ hγ).base ⟨_, hO⟩ = b γ hγ) :
    ∃ (y : ThickenedMap Jfam β B) (hy : Finite (CategoryTheory.Aut y))
      (hz : ∀ γ : B, γ.val ∉ A → y.e γ = 0),
      CategoryTheory.ObjectProperty.IsoClasses.mk (y.restrict h hz)
        (ThickenedMap.finite_aut_restrict h hz hy) = c ∧
      y.FollowsTransitions h α ζ t ∧ ∀ γ hγ, (y.presentation γ).b = b γ hγ := by
  induction c using CategoryTheory.ObjectProperty.IsoClasses.ind with | h x hx => ?_
  choose hT hiff hp hOt hbase using fun (γ : B) (hγ : γ.val ∉ A) ↦ hc γ hγ x hx rfl
  obtain ⟨y, hz, hyx, hy⟩ := x.exists_restrict_eq_transition h α hT hiff hp t hOt
  refine ⟨y, y.finite_aut ⟨α, h α.property⟩, hz,
    CategoryTheory.ObjectProperty.IsoClasses.mk_eq_mk_of_hom _ _ (CategoryTheory.eqToHom hyx),
    hy, fun γ hγ ↦ ?_⟩
  obtain ⟨hp', hO', hb', -⟩ := ThickenedMap.followsTransitions_def.mp hy γ hγ
  have hyb : (y.presentation ⟨α, h α.property⟩).b = (x.presentation α).b := by
    rw [← hyx, ThickenedMap.restrict_presentation]
  refine hb'.trans ((congrArg (t γ hγ).base ?_).trans (hbase γ hγ))
  exact Subtype.ext (Subtype.ext (Prod.ext hyb rfl))

/-- **Reading the images in the charts through a transition is continuous.** Let `α ∈ A`, let `t` be
a transition from the chart of `α` to a chart `c'` with `r` extra marks, and let `ζ` be continuous
on a set `O` of the thickened space of `A`, such that for `c ∈ O` the new marks `ζ c` over
`((c.toPresented A).presentation α).b` form a position of new marks that lies in the open set of
`t`. Then the map of `t` at this position, applied to the `α`-coordinate of `q`, is continuous in
the pairs `(c, q)` with `c ∈ O` and the `α`-coordinate of `q` over
`((c.toPresented A).presentation α).b`. -/
theorem thickened.continuous_fibreMap_b_toPresented [TopologicalSpace P] (α : A) {r : ℕ}
    {c' : CurveChart g n r} {b₀ : α.val.chart.B} {y₀ : Fin r → α.val.chart.Y}
    {h₀ : (b₀, y₀) ∈ α.val.chart.newMarkPositions r} {b'₀ : c'.B}
    {ψ₀ : α.val.chart.fibreWithMarks b₀ y₀ h₀ ⟶ c'.fibre b'₀}
    (t : α.val.chart.Transition c' b₀ y₀ h₀ b'₀ ψ₀) {O : Set (thickened Jfam g n β A)}
    {ζ : thickened Jfam g n β A → Fin r → α.val.chart.Y} (hζ : ContinuousOn ζ O)
    (hp : ∀ c ∈ O, (((c.toPresented A).presentation α).b, ζ c) ∈ α.val.chart.newMarkPositions r)
    (ht : ∀ c (hc : c ∈ O), ⟨_, hp c hc⟩ ∈ t.O) :
    Continuous fun q : {q : thickened Jfam g n β A × (M × ((a : A) → a.val.chart.X)) //
        q.1 ∈ O ∧ α.val.chart.family.proj (q.2.2 α) = ((q.1.toPresented A).presentation α).b} ↦
      t.fibreMap ⟨(⟨⟨_, hp _ q.property.1⟩, ht _ q.property.1⟩, q.val.2.2 α), q.property.2⟩ := by
  have h₁ : Continuous fun q : {q : thickened Jfam g n β A × (M × ((a : A) → a.val.chart.X)) //
      q.1 ∈ O ∧ α.val.chart.family.proj (q.2.2 α) = ((q.1.toPresented A).presentation α).b} ↦
          q.val.1 :=
    continuous_fst.comp continuous_subtypeVal
  have h₂ := (((thickened.continuous_b_toPresented α).comp h₁).prodMk
    (hζ.comp_continuous h₁ fun q ↦ q.property.1)).subtype_mk (fun q ↦ hp _ q.property.1)
  exact t.continuous_fibreMap.comp (((h₂.subtype_mk fun q ↦ ht _ q.property.1).prodMk
    ((continuous_apply α).comp (continuous_snd.comp (continuous_snd.comp
      continuous_subtypeVal)))).subtype_mk fun q ↦ q.property.2)

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ F] [I.Boundaryless]
  [TopologicalSpace.PseudoMetrizableSpace M] [T2Space M]

open scoped TauCeti.ComplexManifold in
/-- **Near the image of a point of the zero set, the footprint map has a section.** Let `Jfam`,
`A` and `α ∈ A` be as in `PresentedMap.exists_transition_newMarkingIso`, let `A ⊆ B`, let `𝒰`
be a family of charts with transitions that contains the charts of the data of `B \ A`, and let
`d` be a point of the zero set of the Kuranishi maps of the data of `B \ A`, with image `c₀`
under the footprint map.
Then there are an open neighbourhood `O` of `c₀` in the image of the footprint map and a map `s` to
the zero set with `s c₀ = d` and `footprintMap h (s c) = c` for `c ∈ O`. Moreover, for a
representative `y₀` of `d` and each datum `γ` of `B \ A`, there are maps `ζ γ k` to the smooth locus
of the chart of `α`, continuous on `O`, that start at the points `ζ₀ γ k` in the chart of the extra
marks of `y₀` at `γ`; an arrow `e γ` that turns `(y₀.presentation α).φ` into
`(y₀.presentation γ).φ`, and a transition `t γ` through it, centred at the position of new marks
`((y₀.presentation α).b, ζ₀ γ)`; and a map `b γ`, continuous on `O`, with
`b γ c₀ = (y₀.presentation γ).b`; such that for `c ∈ O`, `s c` is the class of a `B`-thickened map
`y` with vanishing vectors at the data of `B \ A`, with restriction of class `c`, that follows the
transitions `t` along `ζ · c` (`ThickenedMap.FollowsTransitions`) and has
`(y.presentation γ).b = b γ c`.

Away from `c₀`, `y` comes from `thickened.exists_restrict_eq_transition`; at `c₀`, `y` is `y₀`.

This is a step of the proof of [Pardon2016], Theorem 9.2.10. -/
theorem thickened.exists_extend
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, P) P ⊤, K.freezeSmooth = Jfam)
    (α : A) {B : Finset (Datum I M g n)} (h : A ⊆ B)
    {𝒰 : ∀ r, Set (CurveChart g n r)} (h𝒰 : HasTransitions 𝒰)
    (hB : ∀ γ : B, γ.val ∉ A → γ.val.chart ∈ 𝒰 γ.val.r)
    (d : kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B) :
    ∃ O : Set (thickened Jfam g n β A), IsOpen O ∧ footprintMap h d ∈ O ∧
      O ⊆ Set.range (footprintMap h) ∧
      ∃ s : thickened Jfam g n β A →
          kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B,
        s (footprintMap h d) = d ∧ (∀ c ∈ O, footprintMap h (s c) = c) ∧
      ∃ (y₀ : ThickenedMap Jfam β B) (hy₀ : Finite (CategoryTheory.Aut y₀))
        (_ : ∀ γ : B, γ.val ∉ A → y₀.e γ = 0),
        CategoryTheory.ObjectProperty.IsoClasses.mk y₀ hy₀ = d.val ∧
      ∃ ζ : ∀ γ : B, γ.val ∉ A → Fin γ.val.r → thickened Jfam g n β A → α.val.chart.Y,
        (∀ γ hγ k, ContinuousOn (ζ γ hγ k) O) ∧
      ∃ ζ₀ : ∀ γ : B, γ.val ∉ A → Fin γ.val.r → α.val.chart.Y,
        (∀ γ hγ k, ζ γ hγ k (footprintMap h d) = ζ₀ γ hγ k) ∧
        (∀ γ hγ k, α.val.chart.family.incl (ζ₀ γ hγ k) =
          (y₀.presentation ⟨α, h α.property⟩).chartPoint
              ((y₀.presentation γ).marking.point (.inr k))) ∧
      ∃ (h₀ : ∀ γ hγ, ((y₀.presentation ⟨α, h α.property⟩).b, ζ₀ γ hγ) ∈
          α.val.chart.newMarkPositions γ.val.r)
        (e : ∀ γ hγ, α.val.chart.fibreWithMarks (y₀.presentation ⟨α, h α.property⟩).b _ (h₀ γ hγ) ⟶
          γ.val.chart.fibre (y₀.presentation γ).b)
        (t : ∀ γ hγ, α.val.chart.Transition γ.val.chart _ _ (h₀ γ hγ) (y₀.presentation γ).b
            (e γ hγ))
        (b : ∀ γ : B, γ.val ∉ A → thickened Jfam g n β A → γ.val.chart.B),
        (∀ γ hγ z, (e γ hγ).toIso ((y₀.presentation ⟨α, h α.property⟩).φ z) = (y₀.presentation γ).φ
            z) ∧
        (∀ γ hγ, ContinuousOn (b γ hγ) O ∧ b γ hγ (footprintMap h d) = (y₀.presentation γ).b) ∧
        ∀ c ∈ O, ∃ (y : ThickenedMap Jfam β B) (hy : Finite (CategoryTheory.Aut y))
          (hz : ∀ γ : B, γ.val ∉ A → y.e γ = 0),
          CategoryTheory.ObjectProperty.IsoClasses.mk (y.restrict h hz)
              (ThickenedMap.finite_aut_restrict h hz hy) = c ∧
          CategoryTheory.ObjectProperty.IsoClasses.mk y hy = (s c).val ∧
          y.FollowsTransitions h α (fun γ hγ k ↦ ζ γ hγ k c) t ∧
            ∀ γ hγ, (y.presentation γ).b = b γ hγ c := by
  obtain ⟨d, hd⟩ := d
  induction d using CategoryTheory.ObjectProperty.IsoClasses.ind with | h y₀ hy₀ => ?_
  have hz₀ := mk_mem_kuranishiZeroSet_iff.mp hd
  set x₀ := y₀.restrict h hz₀
  have hx₀ : Finite (CategoryTheory.Aut x₀) := ThickenedMap.finite_aut_restrict h hz₀ hy₀
  set c₀ : thickened Jfam g n β A := CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀
  have hc₀ : footprintMap h ⟨_, hd⟩ = c₀ := footprintMap_mk h y₀ hy₀ hd
  rw [hc₀]
  -- One datum of `B \ A` at a time: the fields of the extension near the presented map of `x₀`.
  choose O hO hx₀O ζ hζc hζ₀ h₀ e t he _ b hbc hb₀ hcl using fun (γ : B) (hγ : γ.val ∉ A) ↦
    PresentedMap.exists_transition_newMarkingIso hJ α x₀.toPresentedMap γ.val
      (y₀.isTransverse γ) (z₀ := fun k ↦ (y₀.presentation γ).marking.point (.inr k))
      ((y₀.presentation γ).marking.point_injective.comp Sum.inr_injective)
          (y₀.range_marking_point_inr γ)
      h𝒰 (hB γ hγ) (m₀ := (y₀.presentation γ).marking) (y₀.presentation γ).marking_point_inl
          (fun _ ↦ rfl) (y₀.presentation γ).φ
  -- A class is read through its presented map, which has the graph of each representative, so
  -- is inseparable from it: it lies in the same open sets of presented maps and has the same
  -- values of the maps `ζ` and `b`, which are continuous there with Hausdorff targets.
  have hgraph (x : ThickenedMap Jfam β A) (hx : Finite (CategoryTheory.Aut x)) :
      x.toPresentedMap.graph =
        (thickened.toPresented A (CategoryTheory.ObjectProperty.IsoClasses.mk x hx)).graph := by
    rw [thickened.graph_toPresented, graph_mk]
  have hinv (γ : B) (hγ : γ.val ∉ A) {x y : PresentedMap Jfam β A} (hy : y ∈ O γ hγ)
      (hxy : x.graph = y.graph) :
      x ∈ O γ hγ ∧ (∀ k, ζ γ hγ k x = ζ γ hγ k y) ∧ b γ hγ x = b γ hγ y := by
    have hsep := PresentedMap.inseparable_of_graph_eq hxy
    have hnhds := (hO γ hγ).mem_nhds hy
    exact ⟨(hsep.mem_open_iff (hO γ hγ)).mpr hy, fun k ↦
      (hsep.specializes.map_of_continuousAt ((hζc γ hγ k).continuousAt hnhds)).eq,
      (hsep.specializes.map_of_continuousAt ((hbc γ hγ).continuousAt hnhds)).eq⟩
  have hc₀O (γ : B) (hγ : γ.val ∉ A) : c₀.toPresented A ∈ O γ hγ :=
    (hinv γ hγ (hx₀O γ hγ) (hgraph x₀ hx₀).symm).1
  have hinv₀ (γ : B) (hγ : γ.val ∉ A) := (hinv γ hγ (hx₀O γ hγ) (hgraph x₀ hx₀).symm).2
  have hcl' (γ : B) (hγ : γ.val ∉ A) (c : thickened Jfam g n β A)
      (hc : c.toPresented A ∈ O γ hγ) (x : ThickenedMap Jfam β A)
      (hx : Finite (CategoryTheory.Aut x))
      (hxc : CategoryTheory.ObjectProperty.IsoClasses.mk x hx = c) :
      IsTransverse x.curve.marking x.u γ.val.divisor ∧
      (∀ z, x.u z ∈ γ.val.divisor.carrier ↔
        ∃ k, (x.presentation α).chartPoint z = α.val.chart.family.incl (ζ γ hγ k (c.toPresented A)))
            ∧
      ∃ (hp : ((x.presentation α).b, fun k ↦ ζ γ hγ k (c.toPresented A)) ∈
          α.val.chart.newMarkPositions γ.val.r)
        (hO : ⟨_, hp⟩ ∈ (t γ hγ).O), (t γ hγ).base ⟨_, hO⟩ = b γ hγ (c.toPresented A) := by
    subst hxc
    obtain ⟨hxO, hζx, hbx⟩ := hinv γ hγ hc (hgraph x hx)
    obtain ⟨hT, hiff, hp, hO', hbase⟩ := hcl γ hγ _ hxO
    have hζx' : (fun k ↦ ζ γ hγ k
        (thickened.toPresented A (CategoryTheory.ObjectProperty.IsoClasses.mk x hx))) =
          fun k ↦ ζ γ hγ k x.toPresentedMap :=
      funext fun k ↦ (hζx k).symm
    refine ⟨hT, fun z ↦ (hiff z).trans (by simp only [hζx]), ?_⟩
    rw [hζx', ← hbx]
    exact ⟨hp, hO', hbase⟩
  -- The same data, read on `y₀` rather than on its restriction `x₀`.
  have hζ₀' (γ : B) (hγ : γ.val ∉ A) (k : Fin γ.val.r) :
      α.val.chart.family.incl (ζ γ hγ k x₀.toPresentedMap) =
        (y₀.presentation ⟨α, h α.property⟩).chartPoint
            ((y₀.presentation γ).marking.point (.inr k)) := by
    rw [hζ₀, ThickenedMap.chartPoint_restrict]
  have he' (γ : B) (hγ : γ.val ∉ A) (z : Σ i, y₀.curve.X i) :
      (e γ hγ).toIso ((y₀.presentation ⟨α, h α.property⟩).φ z) = (y₀.presentation γ).φ z :=
    (congrArg (e γ hγ).toIso (congrFun (x₀.coe_newMarkingIso α (h₀ γ hγ)) z).symm).trans
      (he γ hγ z)
  have hb₀' (γ : B) (hγ : γ.val ∉ A) : b γ hγ (c₀.toPresented A) = (y₀.presentation γ).b :=
    (hinv₀ γ hγ).2.trans (hb₀ γ hγ)
  have hA : A ≠ ∅ := Finset.ne_empty_of_mem α.property
  set O' := ⋂ (γ : B) (hγ : γ.val ∉ A), thickened.toPresented A ⁻¹' O γ hγ
  have hO'O {c} (hc : c ∈ O') (γ : B) (hγ : γ.val ∉ A) : c.toPresented A ∈ O γ hγ :=
    Set.mem_iInter₂.mp hc γ hγ
  have hc₀O' : c₀ ∈ O' := Set.mem_iInter₂.mpr hc₀O
  -- The clause that describes `s c` through a `B`-thickened map `y`.
  let Q : thickened Jfam g n β A → ThickenedMap Jfam β B → Prop := fun c y ↦
    y.FollowsTransitions h α (fun γ hγ k ↦ ζ γ hγ k (c.toPresented A)) t ∧
      ∀ γ hγ, (y.presentation γ).b = b γ hγ (c.toPresented A)
  -- At `c₀`, the representative `y₀` satisfies the clause.
  have hQ₀ : Q c₀ y₀ := by
    have hζc₀ : (fun (γ : B) (hγ : γ.val ∉ A) k ↦ ζ γ hγ k (c₀.toPresented A)) =
        fun γ hγ k ↦ ζ γ hγ k x₀.toPresentedMap :=
      funext fun γ ↦ funext fun hγ ↦ funext fun k ↦ (hinv₀ γ hγ).1 k
    refine ⟨?_, fun γ hγ ↦ (hb₀' γ hγ).symm⟩
    rw [hζc₀]
    refine ThickenedMap.followsTransitions_def.mpr fun γ hγ ↦ ?_
    obtain ⟨hp, hO, hbase⟩ := (hcl γ hγ _ (hx₀O γ hγ)).2.2
    refine ⟨hp, hO, (hbase.trans (hb₀ γ hγ)).symm, fun z ↦ ?_⟩
    rw [CurveChart.Presentation.chartPoint_apply]
    exact (congrArg (fun w ↦ (γ.val.chart.fibreHomeomorph (y₀.presentation γ).b (Quotient.mk _ w) :
      γ.val.chart.X)) (he' γ hγ z)).symm.trans ((t γ hγ).fibreHomeomorph_iso_center _).symm
  classical
  have hext' (c : thickened Jfam g n β A) :
      ∃ (y : ThickenedMap Jfam β B) (hy : Finite (CategoryTheory.Aut y))
        (hz : ∀ γ : B, γ.val ∉ A → y.e γ = 0),
        (c ∈ O' → CategoryTheory.ObjectProperty.IsoClasses.mk (y.restrict h hz)
          (ThickenedMap.finite_aut_restrict h hz hy) = c ∧ Q c y) ∧ (c = c₀ → y = y₀) := by
    by_cases hcc : c = c₀
    · subst hcc
      exact ⟨y₀, hy₀, hz₀, fun _ ↦ ⟨rfl, hQ₀⟩, fun _ ↦ rfl⟩
    by_cases hc : c ∈ O'
    · obtain ⟨y, hy, hz, h₁, h₂⟩ := thickened.exists_restrict_eq_transition h α t
        (ζ := fun γ hγ k ↦ ζ γ hγ k (c.toPresented A))
        (b := fun γ hγ ↦ b γ hγ (c.toPresented A))
        (fun γ hγ ↦ hcl' γ hγ c (hO'O hc γ hγ))
      exact ⟨y, hy, hz, fun _ ↦ ⟨h₁, h₂⟩, fun h ↦ (hcc h).elim⟩
    · exact ⟨y₀, hy₀, hz₀, fun h ↦ (hc h).elim, fun _ ↦ rfl⟩
  choose Y hY hZ hYO hY₀ using hext'
  let s : thickened Jfam g n β A →
      kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B := fun c ↦
    ⟨CategoryTheory.ObjectProperty.IsoClasses.mk (Y c) (hY c),
      mk_mem_kuranishiZeroSet_iff.mpr (hZ c)⟩
  have hsO (c : thickened Jfam g n β A) (hc : c ∈ O') : footprintMap h (s c) = c :=
    (footprintMap_mk h (Y c) (hY c) _).trans (hYO c hc).1
  have hs₀ : s c₀ = ⟨_, hd⟩ := Subtype.ext
    (CategoryTheory.ObjectProperty.IsoClasses.mk_eq_mk_of_hom _ _
      (CategoryTheory.eqToHom (hY₀ c₀ rfl)))
  have hT := (thickened.continuous_toPresented hA).continuousOn (s := O')
  refine ⟨O', isOpen_iInter_of_finite fun γ ↦ isOpen_iInter_of_finite fun hγ ↦
      (hO γ hγ).preimage (thickened.continuous_toPresented hA), hc₀O',
    fun c hc ↦ ⟨s c, hsO c hc⟩, s, hs₀, hsO, y₀, hy₀, hz₀, rfl,
    fun γ hγ k c ↦ ζ γ hγ k (c.toPresented A),
    fun γ hγ k ↦ (hζc γ hγ k).comp hT fun c hc ↦ hO'O hc γ hγ,
    fun γ hγ k ↦ ζ γ hγ k x₀.toPresentedMap, fun γ hγ k ↦ (hinv₀ γ hγ).1 k, hζ₀', h₀, e,
    t, fun γ hγ c ↦ b γ hγ (c.toPresented A), he',
    fun γ hγ ↦ ⟨(hbc γ hγ).comp hT fun c hc ↦ hO'O hc γ hγ, hb₀' γ hγ⟩,
    fun c hc ↦ ⟨Y c, hY c, hZ c, (hYO c hc).1, rfl, (hYO c hc).2⟩⟩

open scoped TauCeti.ComplexManifold in
/-- **Near the image of a point of the zero set, the footprint map has a section continuous at
that image.** Let `Jfam`, `A`, `α ∈ A`, `B`, `𝒰` and `d` be as in `thickened.exists_extend`, and
let `c₀` be the image of `d` under the footprint map. Then there are an open neighbourhood `O` of
`c₀` and a map `s` from the thickened space of `A` to the zero set of the Kuranishi maps of the
data of `B \ A`, with `s c₀ = d` and `footprintMap h (s c) = c` for `c ∈ O`, that is continuous
at `c₀`.

The section is that of `thickened.exists_extend`. Since `B` is not empty, the topology of its
thickened space is induced by the graph map (`isEmbedding_graph`). The parameter of `s c` and its
vectors at the data of `A` are those of `c`, and its vectors at the data of `B \ A` vanish. Its
image in the charts is the image of that of `c` under a map that keeps the coordinates at the data
of `A` and reads those at `B \ A` through the continuous maps of the transitions
(`ThickenedMap.coe_chartImage_eq_image_restrict`), at the positions of new marks given by
`((c.toPresented A).presentation α).b` and the maps `ζ γ k`, which are continuous near `c₀`.

This is a step of the proof of [Pardon2016], Theorem 9.2.10. -/
theorem thickened.continuousAt_extend
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, P) P ⊤, K.freezeSmooth = Jfam)
    (α : A) {B : Finset (Datum I M g n)} (h : A ⊆ B)
    {𝒰 : ∀ r, Set (CurveChart g n r)} (h𝒰 : HasTransitions 𝒰)
    (hB : ∀ γ : B, γ.val ∉ A → γ.val.chart ∈ 𝒰 γ.val.r)
    (d : kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B) :
    ∃ O : Set (thickened Jfam g n β A), IsOpen O ∧ footprintMap h d ∈ O ∧
      ∃ s : thickened Jfam g n β A →
          kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B,
        s (footprintMap h d) = d ∧ (∀ c ∈ O, footprintMap h (s c) = c) ∧
        ContinuousAt s (footprintMap h d) := by
  obtain ⟨O, hO, hc₀, -, s, hs₀, hsO, _, _, _, _, ζ, hζ, _, _, _, _, _, t, _, _, _, hcl⟩ :=
    thickened.exists_extend hJ α h h𝒰 hB d
  refine ⟨O, hO, hc₀, s, hs₀, hsO, ?_⟩
  set c₀ := footprintMap h d
  have hA' : A ≠ ∅ := Finset.ne_empty_of_mem α.property
  have hB' : B ≠ ∅ := Finset.ne_empty_of_mem (h α.property)
  have hOn : O ∈ 𝓝 c₀ := hO.mem_nhds hc₀
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff,
    (isEmbedding_graph hB').isInducing.continuousAt_iff]
  -- The parameter of `s c` is that of `c`.
  have h₁ : ContinuousAt (fun c ↦ (graph Jfam β B (s c).val).1) c₀ := by
    refine (thickened.continuous_param_of_ne_empty hA').continuousAt.congr ?_
    filter_upwards [hOn] with c hc
    rw [fst_graph, ← thickened.param_footprintMap h, hsO c hc]
  -- The vectors of `s c` are those of `c` at the data of `A`, and `0` at those of `B \ A`.
  classical
  have h₃ : ContinuousAt (fun c ↦ (graph Jfam β B (s c).val).2.2) c₀ := by
    refine ContinuousAt.congr (f := fun c (γ : B) ↦ if hγ : γ.val ∈ A then
      (graph Jfam β A c).2.2 ⟨γ.val, hγ⟩ else 0) (continuous_pi fun γ ↦ ?_).continuousAt ?_
    · by_cases hγ : γ.val ∈ A
      · simp only [hγ, ↓reduceDIte]
        exact (continuous_apply _).comp (continuous_snd_snd_graph hA')
      · simp only [hγ, ↓reduceDIte]
        exact continuous_const
    filter_upwards [hOn] with c hc
    funext γ
    by_cases hγ : γ.val ∈ A
    · have := congrArg (fun c' ↦ (graph Jfam β A c').2.2 ⟨γ.val, hγ⟩) (hsO c hc)
      simp only [graph_footprintMap, Finset.restrict₂] at this
      rw [dite_eq_left hγ, ← this]
    · rw [dite_eq_right hγ, snd_snd_graph, mem_kuranishiZeroSet.mp (s c).property γ hγ]
  -- The image in the charts of `s c` is the image of that of `c` under a map `Ψ'` that is
  -- continuous on the set `S` of pairs `(c, q)` with `c ∈ O` and `q` over
  -- `((c.toPresented A).presentation α).b`.
  have hb (c) (hc : c ∈ O) (γ : B) (hγ : γ.val ∉ A) :
      ∃ (hp : (((c.toPresented A).presentation α).b, fun k ↦ ζ γ hγ k c) ∈
        α.val.chart.newMarkPositions γ.val.r), ⟨_, hp⟩ ∈ (t γ hγ).O := by
    obtain ⟨y, hy, hz, hyc, -, hQ⟩ := hcl c hc
    obtain ⟨hp, hO', -⟩ := ThickenedMap.followsTransitions_def.mp hQ.1 γ hγ
    have hyb : ((c.toPresented A).presentation α).b = (y.presentation ⟨α, h α.property⟩).b := by
      rw [← hyc, thickened.b_presentation_toPresented_mk, ThickenedMap.restrict_presentation]
    rw [hyb]
    exact ⟨hp, hO'⟩
  let S : Set (thickened Jfam g n β A × (M × ((a : A) → a.val.chart.X))) :=
    {p | p.1 ∈ O ∧ α.val.chart.family.proj (p.2.2 α) = ((p.1.toPresented A).presentation α).b}
  let Ψ : S → M × ((γ : B) → γ.val.chart.X) := fun p ↦ (p.val.2.1, fun γ ↦
    if hγ : γ.val ∈ A then p.val.2.2 ⟨γ.val, hγ⟩ else
      (t γ hγ).fibreMap ⟨(⟨⟨_, (hb _ p.property.1 γ hγ).fst⟩, (hb _ p.property.1 γ hγ).snd⟩,
        p.val.2.2 α), p.property.2⟩)
  have hΨ : Continuous Ψ := by
    refine (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal)).prodMk
      (continuous_pi fun γ ↦ ?_)
    by_cases hγ : γ.val ∈ A
    · simp only [hγ, ↓reduceDIte]
      exact (continuous_apply _).comp
        (continuous_snd.comp (continuous_snd.comp continuous_subtypeVal))
    · simp only [hγ, ↓reduceDIte]
      exact thickened.continuous_fibreMap_b_toPresented α (t γ hγ) (ζ := fun c k ↦ ζ γ hγ k c)
        (continuousOn_pi.mpr (hζ γ hγ)) (fun c hc ↦ (hb c hc γ hγ).fst)
        (fun c hc ↦ (hb c hc γ hγ).snd)
  -- `Ψ` extended to all pairs.
  let Ψ' (c : thickened Jfam g n β A) (q : M × ((a : A) → a.val.chart.X)) :
      M × ((γ : B) → γ.val.chart.X) :=
    if hp : (c, q) ∈ S then Ψ ⟨(c, q), hp⟩ else Classical.choice
      ((d.val.toPresented B).nonempty_prod_pi)
  have hΨ' : ContinuousOn (Function.uncurry Ψ') S :=
    continuousOn_iff_continuous_domRestrict.mpr (hΨ.congr fun p ↦
      by simp only [Set.domRestrict_apply, Function.uncurry_def, Ψ', Prod.mk.eta, p.property,
        ↓reduceDIte])
  have h₂ : ContinuousAt (fun c ↦ (graph Jfam β B (s c).val).2.1) c₀ := by
    have hS : ∀ᶠ c in 𝓝 c₀, ∀ q ∈ (graph Jfam β A c).2.1, (c, q) ∈ S := by
      filter_upwards [hOn] with c hc q hq
      exact ⟨hc, PresentedMap.proj_eq_b_of_mem _ α
        ((thickened.chartImage_toPresented c).symm ▸ hq)⟩
    refine TopologicalSpace.Compacts.continuousAt_of_coe_eq_image_of_continuousWithinAt
      ((continuous_fst_snd_graph hA').continuousAt) hS
      (fun q hq ↦ hΨ'.continuousWithinAt (hS.self_of_nhds q hq)) ?_
    filter_upwards [hOn] with c hc
    obtain ⟨y, hy, hz, hyc, hys, hQ⟩ := hcl c hc
    have hgc : (graph Jfam β A c).2.1 = (y.restrict h hz).chartImage := by
      rw [← hyc, graph_mk, PresentedMap.fst_snd_graph]
    rw [← hys, graph_mk, PresentedMap.fst_snd_graph,
      ThickenedMap.coe_chartImage_eq_image_restrict h y hz α hQ.1 (Ψ' c) ?_,
      hgc]
    intro q hq
    have hq' : q ∈ (graph Jfam β A c).2.1 := hgc ▸ hq
    have hH : (c, q) ∈ S :=
      ⟨hc, PresentedMap.proj_eq_b_of_mem _ α ((thickened.chartImage_toPresented c).symm ▸ hq')⟩
    rw [show Ψ' c q = Ψ ⟨(c, q), hH⟩ from dite_eq_left hH]
    refine ⟨rfl, fun a ↦ by simp only [Ψ, a.property, ↓reduceDIte], fun γ hγ hp hO' hq₁ ↦ ?_⟩
    simp only [Ψ, hγ, ↓reduceDIte]
    -- The two positions of new marks agree: `((c.toPresented A).presentation α).b` is the base
    -- point of `y`.
    exact congrArg (t γ hγ).fibreMap (Subtype.ext (Prod.ext
      (Subtype.ext (Subtype.ext (Prod.ext (hH.2.symm.trans hq₁) rfl))) rfl))
  exact h₁.prodMk (h₂.prodMk h₃)

/-- **The footprint maps are open for `A ≠ ∅`.** Let `Jfam` be the freezing of a smooth family of
almost complex structures, let `A ≠ ∅` be a finite set of data, let
`A ⊆ B`, and let `𝒰` be a family of charts with transitions that contains the charts of the data
of `B \ A`. Then the footprint map of `A ⊆ B` is an open map from the zero set of the Kuranishi
maps of the data of `B \ A` to the thickened space of `A`.

Each point `d` of the zero set has a section of the footprint map near its image that passes
through `d` and is continuous there (`thickened.continuousAt_extend`), so the footprint map is
open by `IsOpenMap.of_local_sections`.

This is a step of the proof of [Pardon2016], Theorem 9.2.10. -/
theorem isOpenMap_footprintMap_of_ne_empty
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, P) P ⊤, K.freezeSmooth = Jfam)
    (hA₀ : A ≠ ∅) {B : Finset (Datum I M g n)}
    (h : A ⊆ B) {𝒰 : ∀ r, Set (CurveChart g n r)} (h𝒰 : HasTransitions 𝒰)
    (hB : ∀ γ : B, γ.val ∉ A → γ.val.chart ∈ 𝒰 γ.val.r) :
    IsOpenMap (footprintMap (Jfam := Jfam) (β := β) h) := by
  obtain ⟨α, hα⟩ := Finset.ne_empty_iff_nonempty.mp hA₀
  refine IsOpenMap.of_local_sections fun d ↦ ?_
  obtain ⟨O, hO, hdO, s, hs, hsO, hcont⟩ :=
    thickened.continuousAt_extend hJ ⟨α, hα⟩ h h𝒰 hB d
  exact ⟨s, hcont, hs, Filter.mem_of_superset (hO.mem_nhds hdO) hsO⟩

/-- **A set in the image of a footprint map is open when its preimage is.** Let `Jfam` be the
freezing of a smooth family of almost complex structures, let `A ⊆ B` be finite sets of data,
let `𝒰` be a family of charts with transitions that contains the charts of the data of `B \ A`,
and let `V` be a set of the thickened space of `A` contained in the image of the footprint map
of `A ⊆ B`, whose preimage under that map is open. Then `V` is open.

For `A ≠ ∅`, `V` is the image of its preimage under the footprint map, which is open
(`isOpenMap_footprintMap_of_ne_empty`). For `A = ∅`, take a datum `α` and put
`B' := insert α B`. The preimage of `V` under the footprint map of `∅ ⊆ {α}` is the set of points
whose class over `{α}` is the image under the open footprint map of `{α} ⊆ B'` of an open set of
points over `B'`: one that meets the zero set of the data of `B'` in the points whose image over
no data lies in `V`, which the continuity of the footprint map of `B ⊆ B'` between zero sets gives
(`continuous_footprintMapZeroSet`, `mem_range_footprintMap_of_footprintMap_mem_range` and the
cocycle condition). This is the reduction of the case `A = ∅` to the case `A ≠ ∅` in the proof of
[Pardon2016], Theorem 9.2.10. -/
theorem isOpen_of_subset_range_footprintMap
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, P) P ⊤, K.freezeSmooth = Jfam)
    {B : Finset (Datum I M g n)} (h : A ⊆ B) {𝒰 : ∀ r, Set (CurveChart g n r)}
    (h𝒰 : HasTransitions 𝒰) (hB : ∀ γ : B, γ.val ∉ A → γ.val.chart ∈ 𝒰 γ.val.r)
    {V : Set (thickened Jfam g n β A)} (hVB : V ⊆ Set.range (footprintMap h))
    (hV : IsOpen (footprintMap h ⁻¹' V)) : IsOpen V := by
  classical
  obtain rfl | hA := eq_or_ne A ∅
  swap
  · rw [← Set.image_preimage_eq_of_subset hVB]
    exact isOpenMap_footprintMap_of_ne_empty hJ hA h h𝒰 hB _ hV
  refine isOpen_thickened_empty_iff.mpr fun α ↦ ?_
  set B' : Finset (Datum I M g n) := insert α B
  have hαB' : {α} ⊆ B' := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self α B)
  have hBB' : B ⊆ B' := Finset.subset_insert α B
  -- Pull the preimage of `V` back along the footprint map of `B ⊆ B'` between zero sets.
  obtain ⟨Ω, hΩ, hΩV⟩ :=
    isOpen_induced_iff.mp (hV.preimage (continuous_footprintMapZeroSet h hBB'))
  have hB'α : ∀ γ : B', γ.val ∉ ({α} : Finset _) → γ.val.chart ∈ 𝒰 γ.val.r := fun γ hγ ↦
    hB ⟨γ, (Finset.mem_insert.mp γ.property).resolve_left (Finset.notMem_singleton.mp hγ)⟩
      (Finset.notMem_empty _)
  have hO := isOpenMap_footprintMap_of_ne_empty (β := β) hJ
    (Finset.singleton_nonempty α).ne_empty hαB' h𝒰 hB'α _ (hΩ.preimage continuous_subtypeVal)
  convert hO.preimage continuous_subtypeVal using 1
  ext z
  -- A point over `B'` above `z` lies in the zero set of the data of `B'`, and its footprint
  -- over no data is that of `z`.
  have key (w : kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) {α} B')
      (hw : footprintMap hαB' w = z.val) :
      ∃ hw₀, footprintMap (Finset.empty_subset B') ⟨w.val, hw₀⟩ =
        footprintMap (Finset.empty_subset {α}) z := by
    have hwz : footprintMap hαB' w ∈
        kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) ∅ {α} :=
      hw ▸ z.property
    have hw₀ := (mem_kuranishiZeroSet_iff_footprintMap_mem hαB' w).mpr hwz
    refine ⟨hw₀, ?_⟩
    rw [← footprintMap_footprintMap (Finset.empty_subset _) hαB' w hwz hw₀]
    exact congrArg _ (Subtype.ext hw)
  constructor
  · intro hzV
    obtain ⟨w, hw⟩ := mem_range_footprintMap_of_footprintMap_mem_range α B z (hVB hzV)
    obtain ⟨hw₀, hwz⟩ := key w hw
    refine ⟨w, ?_, hw⟩
    -- `w.val ∈ Ω` is the membership of `⟨w.val, hw₀⟩` in the preimage of `Ω`.
    change (⟨w.val, hw₀⟩ : kuranishiZeroSet _ ∅ B') ∈ Subtype.val ⁻¹' Ω
    rw [hΩV]
    simpa only [Set.mem_preimage, footprintMap_footprintMapZeroSet, hwz] using hzV
  · rintro ⟨w, hwΩ, hw⟩
    obtain ⟨hw₀, hwz⟩ := key w hw
    have : (⟨w.val, hw₀⟩ : kuranishiZeroSet _ ∅ B') ∈ Subtype.val ⁻¹' Ω := hwΩ
    rw [hΩV] at this
    simpa only [Set.mem_preimage, footprintMap_footprintMapZeroSet, hwz] using this

/-- **The range of a footprint map is open**: let `Jfam` be the freezing of a smooth family of
almost complex structures, let `A ⊆ B` be finite sets of data, and let `𝒰` be a family of charts
with transitions that contains the charts of the data of `B \ A`. Then the image of the footprint
map of `A ⊆ B` is open in the thickened space of `A`. This is the form of the field
`TauCeti.ImplicitAtlas.Core.isOpen_range_footprintMap`. It is
`isOpen_of_subset_range_footprintMap`, applied to the image itself.

This is the openness part of the homeomorphism axiom in the proof of [Pardon2016],
Theorem 9.2.10. -/
theorem isOpen_range_footprintMap
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, P) P ⊤, K.freezeSmooth = Jfam)
    {B : Finset (Datum I M g n)}
    (h : A ⊆ B) {𝒰 : ∀ r, Set (CurveChart g n r)} (h𝒰 : HasTransitions 𝒰)
    (hB : ∀ γ : B, γ.val ∉ A → γ.val.chart ∈ 𝒰 γ.val.r) :
    IsOpen (Set.range (footprintMap (Jfam := Jfam) (β := β) h)) :=
  isOpen_of_subset_range_footprintMap hJ h h𝒰 hB subset_rfl
    (by rw [Set.preimage_range]; exact isOpen_univ)

/-- **A footprint map is a quotient map onto its range**: under the hypotheses of
`isOpen_range_footprintMap`, the footprint map of `A ⊆ B`, as a map onto its image, is a quotient
map. This is the form of the field `TauCeti.ImplicitAtlas.Core.isQuotientMap_footprintMap`. It is
continuous (`continuous_footprintMap`), and a set of the image whose preimage is open is open in
the thickened space of `A` (`isOpen_of_subset_range_footprintMap`), hence in the image
(`Topology.isStrictMap_of_isOpen_of_subset_range`).

This is the quotient part of the homeomorphism axiom in the proof of [Pardon2016],
Theorem 9.2.10. -/
theorem isQuotientMap_footprintMap
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, P) P ⊤, K.freezeSmooth = Jfam)
    {B : Finset (Datum I M g n)}
    (h : A ⊆ B) {𝒰 : ∀ r, Set (CurveChart g n r)} (h𝒰 : HasTransitions 𝒰)
    (hB : ∀ γ : B, γ.val ∉ A → γ.val.chart ∈ 𝒰 γ.val.r) :
    Topology.IsQuotientMap (Set.rangeFactorization (footprintMap (Jfam := Jfam) (β := β) h)) :=
  Topology.isStrictMap_iff_isQuotientMap_rangeFactorization.mp
    (Topology.isStrictMap_of_isOpen_of_subset_range (continuous_footprintMap h)
      fun _ hV hV' ↦ isOpen_of_subset_range_footprintMap hJ h h𝒰 hB hV hV')

end StableMap

end SymplecticGeometry

end
