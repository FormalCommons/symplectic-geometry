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

/-!
# Local sections of the footprint maps

For finite sets `A ⊆ B` of thickening data with `A` not empty, this file shows that near the
image `c₀` of a point `d` of the zero set of the Kuranishi maps of the data of `B \ A`, the
footprint map `SymplecticGeometry.StableMap.footprintMap` of `A ⊆ B` has a section `s` with
`s c₀ = d`, as a step of the homeomorphism axiom in the proof of [Pardon2016], Theorem 9.2.10.
The extension of a representative of a class near `c₀` takes the vector `0` at the data of
`B \ A` ([Pardon2016], Definition 9.2.4), and its fields there come from transitions between
charts (`SymplecticGeometry.CurveChart.Transition`).

* `SymplecticGeometry.StableMap.ThickenedMap.FollowsTransitions`: a `B`-thickened map `y` follows
  transitions `t γ` from the chart of a datum `α ∈ A` to those of the data `γ` of `B \ A`, along
  new marks `ζ γ`: at each such `γ`, its point of the base and its points in the chart are those
  that `t γ` gives at `(y.b α, ζ γ)`.
* `SymplecticGeometry.StableMap.ThickenedMap.exists_restrict_eq_transition`: an `A`-thickened
  map whose map meets the divisor of each datum `γ` of `B \ A` transversally, at the points over
  given new marks of the chart of a datum `α ∈ A` that lie in the open set of a transition from
  the chart of `α` to that of `γ`, is the restriction of a `B`-thickened map with vanishing
  vectors at the data of `B \ A`, whose fields there are read through the transitions. It is
  `ThickenedMap.extend`, with the marking by the points over the new marks
  (`ThickenedMap.newMarking`) and the arrow `ThickenedMap.newMarkingIso` followed by the arrow of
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
  (`thickened.exists_transition_newMarkingIso`), the transitions `t γ`, and the points `b γ` of
  the base that they give, continuous near `c₀`. At `c₀` the section takes the given
  representative of `d`; elsewhere it takes the extension of the class given by
  `thickened.exists_restrict_eq_transition`.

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

/-- **A thickened map that follows transitions.** Let `A ⊆ B`, `α ∈ A`, let `y` be a
`B`-thickened map, and for each datum `γ` of `B \ A` let `ζ γ` be a tuple of points of the smooth
locus of the chart of `α` and `t γ` a transition from the chart of `α` to that of `γ`. Then `y`
follows the transitions `t` along `ζ` when at each datum `γ` of `B \ A`, with `α` read as a datum
of `B`, the pair `(y.b α, ζ γ)` is a position of new marks in the open set of `t γ`, `y.b γ` is
the point of the base that `t γ` gives there, and the point in the chart of `γ` of each `z` is
the image of `y.φ α z` under the arrow of `t γ` there. -/
def ThickenedMap.FollowsTransitions {B : Finset (Datum I M g n)} (h : A ⊆ B)
    (y : ThickenedMap Jfam β B) (α : A) (ζ : ∀ γ : B, γ.val ∉ A → Fin γ.val.r → α.val.chart.Y)
    {b₀ : ∀ γ : B, γ.val ∉ A → α.val.chart.B}
    {y₀ : ∀ γ : B, γ.val ∉ A → Fin γ.val.r → α.val.chart.Y}
    {h₀ : ∀ γ hγ, (b₀ γ hγ, y₀ γ hγ) ∈ α.val.chart.newMarkPositions γ.val.r}
    {b'₀ : ∀ γ : B, γ.val ∉ A → γ.val.chart.B}
    {e : ∀ γ hγ, α.val.chart.fibreWithMarks (b₀ γ hγ) (y₀ γ hγ) (h₀ γ hγ) ⟶
      γ.val.chart.fibre (b'₀ γ hγ)}
    (t : ∀ γ hγ, α.val.chart.Transition γ.val.chart _ _ (h₀ γ hγ) (b'₀ γ hγ) (e γ hγ)) : Prop :=
  ∀ γ hγ, ∃ (hp : (y.b ⟨α, h α.property⟩, ζ γ hγ) ∈ α.val.chart.newMarkPositions γ.val.r)
    (hO : ⟨_, hp⟩ ∈ (t γ hγ).O), y.b γ = (t γ hγ).base ⟨_, hO⟩ ∧
    ∀ z, y.chartPoint γ z = (γ.val.chart.fibreHomeomorph ((t γ hγ).base ⟨_, hO⟩)
      (Quotient.mk _ (((t γ hγ).iso ⟨⟨(y.b ⟨α, h α.property⟩, ζ γ hγ), hp⟩, hO⟩).toIso
        (y.φ ⟨α, h α.property⟩ z))) : γ.val.chart.X)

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
    ∀ γ hγ, ∃ (hp : (y.b ⟨α, h α.property⟩, ζ γ hγ) ∈ α.val.chart.newMarkPositions γ.val.r)
      (hO : ⟨_, hp⟩ ∈ (t γ hγ).O), y.b γ = (t γ hγ).base ⟨_, hO⟩ ∧
      ∀ z, y.chartPoint γ z = (γ.val.chart.fibreHomeomorph ((t γ hγ).base ⟨_, hO⟩)
        (Quotient.mk _ (((t γ hγ).iso ⟨⟨(y.b ⟨α, h α.property⟩, ζ γ hγ), hp⟩, hO⟩).toIso
          (y.φ ⟨α, h α.property⟩ z))) : γ.val.chart.X) :=
  Iff.rfl

end FollowsTransitions

/-- **A thickened map extends through transitions.** Let `A ⊆ B`, `α ∈ A`, and let `x` be an
`A`-thickened map. Suppose that at each datum `γ` of `B \ A`, the map of `x` is transverse to the
divisor of `γ` and sends into it exactly the points whose points in the chart of `α` are the
`ζ γ k`, that `(x.b α, ζ γ)` is a position of new marks, and that it lies in the open set of a
transition `t γ` from the chart of `α` to that of `γ`.

Then `x` is the restriction of a `B`-thickened map `y` whose vectors vanish at the data of
`B \ A` (an extension `ThickenedMap.extend`) that follows the transitions `t` along `ζ`
(`ThickenedMap.FollowsTransitions`). -/
theorem ThickenedMap.exists_restrict_eq_transition {B : Finset (Datum I M g n)} (h : A ⊆ B)
    (x : ThickenedMap Jfam β A) (α : A)
    (hT : ∀ γ : B, γ.val ∉ A → IsTransverse x.curve.marking x.u γ.val.divisor)
    {ζ : ∀ γ : B, γ.val ∉ A → Fin γ.val.r → α.val.chart.Y}
    (hiff : ∀ γ hγ z, x.u z ∈ γ.val.divisor.carrier ↔
      ∃ k, x.chartPoint α z = α.val.chart.family.incl (ζ γ hγ k))
    (hp : ∀ γ hγ, (x.b α, ζ γ hγ) ∈ α.val.chart.newMarkPositions γ.val.r)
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
    simp only [newMarking_point_inr, Set.mem_range, mem_transversePoints, hiff γ hγ z]
    exact exists_congr fun k ↦ eq_comm.trans (x.eq_newMarkPoint_iff α (hp γ hγ))
  set y := x.extend h hT (fun γ hγ ↦ x.newMarking α (hp γ hγ))
    (fun γ hγ i ↦ x.newMarking_point_inl α (hp γ hγ) i) hm₂
    (fun γ hγ ↦ (t γ hγ).base ⟨_, hO γ hγ⟩)
    (fun γ hγ ↦ (x.newMarkingIso α (hp γ hγ)).trans ((t γ hγ).iso ⟨_, hO γ hγ⟩))
  -- At `α`, the fields of `y` are those of `x` (`extendFibreData_of_mem`); they are moved along
  -- that equality of dependent triples.
  have key (γ : B) (hγ : γ.val ∉ A) (m' : Marking x.curve.data (Fin n ⊕ Fin α.val.r))
      (b' : α.val.chart.B) (φ' : AuxiliaryIso 𝓘(ℂ) ∞ m' (α.val.chart.fibre b').marking)
      (hσ : (⟨m', b', φ'⟩ : (m' : Marking x.curve.data (Fin n ⊕ Fin α.val.r)) ×
        (b' : α.val.chart.B) × AuxiliaryIso 𝓘(ℂ) ∞ m' (α.val.chart.fibre b').marking) =
          ⟨x.marking α, x.b α, x.φ α⟩) :
      ∃ (hp' : (b', ζ γ hγ) ∈ α.val.chart.newMarkPositions γ.val.r)
        (hO' : ⟨_, hp'⟩ ∈ (t γ hγ).O),
        (t γ hγ).base ⟨_, hO γ hγ⟩ = (t γ hγ).base ⟨_, hO'⟩ ∧ ∀ z : Σ i, x.curve.X i,
          (γ.val.chart.fibreHomeomorph ((t γ hγ).base ⟨_, hO γ hγ⟩)
            (Quotient.mk _ (((t γ hγ).iso ⟨_, hO γ hγ⟩).toIso
              (x.newMarkingIso α (hp γ hγ) z))) : γ.val.chart.X) =
          γ.val.chart.fibreHomeomorph ((t γ hγ).base ⟨_, hO'⟩)
            (Quotient.mk _ (((t γ hγ).iso ⟨⟨(b', ζ γ hγ), hp'⟩, hO'⟩).toIso (φ' z))) := by
    cases hσ
    exact ⟨hp γ hγ, hO γ hγ, rfl, fun z ↦ by rw [coe_newMarkingIso]⟩
  refine ⟨y, extend_e_of_notMem h x hT _ _ hm₂ _ _, restrict_extend ..,
    followsTransitions_def.mpr fun γ hγ ↦ ?_⟩
  obtain ⟨hp', hO', hb', hc'⟩ := key γ hγ _ _ _
    (extendFibreData_of_mem x (fun γ hγ ↦ x.newMarking α (hp γ hγ))
      (fun γ hγ ↦ (t γ hγ).base ⟨_, hO γ hγ⟩)
      (fun γ hγ ↦ (x.newMarkingIso α (hp γ hγ)).trans ((t γ hγ).iso ⟨_, hO γ hγ⟩))
      ⟨α, h α.property⟩ α.property)
  refine ⟨hp', hO', (extend_b_of_notMem ..).trans hb', fun (z : Σ i, x.curve.X i) ↦ ?_⟩
  exact ((chartPoint_extend_of_notMem h x hT _ _ hm₂ _ _ γ hγ z).trans
    (by rw [AuxiliaryIso.trans_apply, AuxiliaryIso.coe_toIso])).trans (hc' z)

/-- **The image in the charts of an extension through transitions.** Let `A ⊆ B`, `α ∈ A`, and
let `y` be a `B`-thickened map with vanishing vectors at the data of `B \ A` that follows
transitions `t` along `ζ` (`ThickenedMap.FollowsTransitions`), as in
`ThickenedMap.exists_restrict_eq_transition`.

Then the image in the charts of `y` is the image of that of its restriction to `A` under any map
`F` that, on a point `(m, v)` of the latter, keeps `m` and the coordinates `v a` at the data of
`A`, and at each `γ ∈ B \ A` takes the value of the continuous map `CurveChart.Transition.fibreMap`
of `t γ` at the position `(y.b α, ζ γ)`, wherever that lies in the open set of `t γ`, and the
point `v α`, which lies over `y.b α`. -/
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
      ∀ γ hγ (hp : (y.b ⟨α, h α.property⟩, ζ γ hγ) ∈ α.val.chart.newMarkPositions γ.val.r)
        (hO : ⟨_, hp⟩ ∈ (t γ hγ).O)
        (hq : α.val.chart.family.proj (q.2 α) = y.b ⟨α, h α.property⟩),
        (F q).2 γ = (t γ hγ).fibreMap ⟨(⟨_, hO⟩, q.2 α), hq⟩) :
    (y.chartImage : Set (M × ((γ : B) → γ.val.chart.X))) = F '' (y.restrict h hz).chartImage := by
  rw [coe_chartImage, coe_chartImage, ← Set.range_comp]
  refine congrArg Set.range (funext fun w ↦ ?_)
  obtain ⟨h₁, h₂, h₃⟩ := hF _ ((y.restrict h hz).mk_mem_chartImage w)
  refine (Prod.ext h₁ (funext fun γ ↦ ?_)).symm
  by_cases hγ : γ.val ∈ A
  · exact (h₂ ⟨γ.val, hγ⟩).trans (chartPoint_restrict h y hz ⟨γ.val, hγ⟩ w)
  obtain ⟨hp, hO, -, hchart⟩ := followsTransitions_def.mp hy γ hγ
  have hq : α.val.chart.family.proj ((y.restrict h hz).chartPoint α w) =
      y.b ⟨α, h α.property⟩ :=
    ((y.restrict h hz).proj_chartPoint α w).trans (restrict_b h y hz α)
  refine (h₃ γ hγ hp hO hq).trans (Eq.trans ?_ ((hchart w).trans
    ((t γ hγ).fibreHomeomorph_iso_eq_fibreMap ⟨_, hO⟩ (y.φ ⟨α, h α.property⟩ w))).symm)
  exact congrArg (t γ hγ).fibreMap (Subtype.ext (Prod.ext rfl
    ((chartPoint_restrict h y hz α w).trans (chartPoint_def y _ w))))

/-- **A class of thickened maps extends through transitions.** Let `A ⊆ B`, `α ∈ A`, and let `c`
be a class of `A`-thickened maps. Suppose that for every representative `x` of `c` and each datum
`γ` of `B \ A`, the map of `x` is transverse to the divisor of `γ` and sends into it exactly the
points whose points in the chart of `α` are the `ζ γ k`, and that `(x.b α, ζ γ)` is a position of
new marks in the open set of a transition `t γ` from the chart of `α` to that of `γ`, which
`t γ` sends to `b γ`.

Then `c` is the class of the restriction of a `B`-thickened map `y` with finite automorphism group
and vanishing vectors at the data of `B \ A` that follows the transitions `t` along `ζ`
(`ThickenedMap.FollowsTransitions`) and has `y.b γ = b γ` at each datum `γ` of `B \ A`. This is
`ThickenedMap.exists_restrict_eq_transition` applied to a representative of `c`. -/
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
        ∃ k, x.chartPoint α z = α.val.chart.family.incl (ζ γ hγ k)) ∧
      ∃ (hp : (x.b α, ζ γ hγ) ∈ α.val.chart.newMarkPositions γ.val.r)
        (hO : ⟨_, hp⟩ ∈ (t γ hγ).O), (t γ hγ).base ⟨_, hO⟩ = b γ hγ) :
    ∃ (y : ThickenedMap Jfam β B) (hy : Finite (CategoryTheory.Aut y))
      (hz : ∀ γ : B, γ.val ∉ A → y.e γ = 0),
      CategoryTheory.ObjectProperty.IsoClasses.mk (y.restrict h hz)
        (ThickenedMap.finite_aut_restrict h hz hy) = c ∧
      y.FollowsTransitions h α ζ t ∧ ∀ γ hγ, y.b γ = b γ hγ := by
  induction c using CategoryTheory.ObjectProperty.IsoClasses.ind with | h x hx => ?_
  choose hT hiff hp hOt hbase using fun (γ : B) (hγ : γ.val ∉ A) ↦ hc γ hγ x hx rfl
  obtain ⟨y, hz, hyx, hy⟩ := x.exists_restrict_eq_transition h α hT hiff hp t hOt
  refine ⟨y, y.finite_aut ⟨α, h α.property⟩, hz,
    CategoryTheory.ObjectProperty.IsoClasses.mk_eq_mk_of_hom _ _ (CategoryTheory.eqToHom hyx),
    hy, fun γ hγ ↦ ?_⟩
  obtain ⟨hp', hO', hb', -⟩ := ThickenedMap.followsTransitions_def.mp hy γ hγ
  have hyb : y.b ⟨α, h α.property⟩ = x.b α := by
    rw [← hyx, ThickenedMap.restrict_b]
  refine hb'.trans ((congrArg (t γ hγ).base ?_).trans (hbase γ hγ))
  exact Subtype.ext (Subtype.ext (Prod.ext hyb rfl))

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ F] [I.Boundaryless]
  [TopologicalSpace.PseudoMetrizableSpace M]
  [∀ γ : A, TopologicalSpace.PseudoMetrizableSpace γ.val.chart.X] [T2Space M]

open scoped TauCeti.ComplexManifold in
/-- **Near the image of a point of the zero set, the footprint map has a section.** Let `Jfam`,
`A` and `α ∈ A` be as in `thickened.exists_transition_newMarkingIso`, let `A ⊆ B`, let `𝒰` be a
family of charts with transitions that contains the charts of the data of `B \ A`, and let `d`
be a point of the zero set of the Kuranishi maps of the data of `B \ A`, with image `c₀` under
the footprint map.

Then there are an open neighbourhood `O` of `c₀` in the image of the footprint map and a map `s`
to the zero set with `s c₀ = d` and `footprintMap h (s c) = c` for `c ∈ O`. Moreover, for a
representative `y₀` of `d` and each datum `γ` of `B \ A`, there are maps `ζ γ k` to the smooth
locus of the chart of `α`, continuous on `O`, that start at the points in the chart of the extra
marks of `y₀` at `γ`; an arrow `e γ` that turns `y₀.φ α` into `y₀.φ γ`, and a transition `t γ`
through it; and a map `b γ`, continuous on `O`, with `b γ c₀ = y₀.b γ`; such that for `c ∈ O`,
`s c` is the class of a `B`-thickened map `y` with vanishing vectors at the data of `B \ A`, with
restriction of class `c`, that follows the transitions `t` along `ζ · c`
(`ThickenedMap.FollowsTransitions`) and has `y.b γ = b γ c`.

Away from `c₀`, `y` comes from `thickened.exists_restrict_eq_transition`; at `c₀`, `y` is `y₀`.

This is a step of the proof of [Pardon2016], Theorem 9.2.10. -/
theorem thickened.exists_extend
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, P) P ⊤, K.freezeSmooth = Jfam)
    (hA : ∀ γ : A, γ.val.chart.HasUnfoldings) (α : A) {B : Finset (Datum I M g n)} (h : A ⊆ B)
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
        (∀ γ hγ k, α.val.chart.family.incl (ζ γ hγ k (footprintMap h d)) =
          y₀.chartPoint ⟨α, h α.property⟩ ((y₀.marking γ).point (.inr k))) ∧
      ∃ (h₀ : ∀ γ hγ, (y₀.b ⟨α, h α.property⟩, fun k ↦ ζ γ hγ k (footprintMap h d)) ∈
          α.val.chart.newMarkPositions γ.val.r)
        (e : ∀ γ hγ, α.val.chart.fibreWithMarks (y₀.b ⟨α, h α.property⟩) _ (h₀ γ hγ) ⟶
          γ.val.chart.fibre (y₀.b γ))
        (t : ∀ γ hγ, α.val.chart.Transition γ.val.chart _ _ (h₀ γ hγ) (y₀.b γ) (e γ hγ))
        (b : ∀ γ : B, γ.val ∉ A → thickened Jfam g n β A → γ.val.chart.B),
        (∀ γ hγ z, (e γ hγ).toIso (y₀.φ ⟨α, h α.property⟩ z) = y₀.φ γ z) ∧
        (∀ γ hγ, ContinuousOn (b γ hγ) O ∧ b γ hγ (footprintMap h d) = y₀.b γ) ∧
        ∀ c ∈ O, ∃ (y : ThickenedMap Jfam β B) (hy : Finite (CategoryTheory.Aut y))
          (hz : ∀ γ : B, γ.val ∉ A → y.e γ = 0),
          CategoryTheory.ObjectProperty.IsoClasses.mk (y.restrict h hz)
              (ThickenedMap.finite_aut_restrict h hz hy) = c ∧
          CategoryTheory.ObjectProperty.IsoClasses.mk y hy = (s c).val ∧
          y.FollowsTransitions h α (fun γ hγ k ↦ ζ γ hγ k c) t ∧
            ∀ γ hγ, y.b γ = b γ hγ c := by
  obtain ⟨d, hd⟩ := d
  induction d using CategoryTheory.ObjectProperty.IsoClasses.ind with | h y₀ hy₀ => ?_
  have hz₀ := mk_mem_kuranishiZeroSet_iff.mp hd
  set x₀ := y₀.restrict h hz₀
  have hx₀ : Finite (CategoryTheory.Aut x₀) := ThickenedMap.finite_aut_restrict h hz₀ hy₀
  set c₀ : thickened Jfam g n β A := CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀
  have hc₀ : footprintMap h ⟨_, hd⟩ = c₀ := footprintMap_mk h y₀ hy₀ hd
  rw [hc₀]
  -- One datum of `B \ A` at a time: the fields of the extension near `c₀`.
  choose O hO hc₀O ζ hζc hζ₀ h₀ e t he _ b hbc hb₀ hcl using fun (γ : B) (hγ : γ.val ∉ A) ↦
    thickened.exists_transition_newMarkingIso hJ hA α x₀ hx₀ γ.val (y₀.isTransverse γ)
      (z₀ := fun k ↦ (y₀.marking γ).point (.inr k))
      ((y₀.marking γ).point_injective.comp Sum.inr_injective) (y₀.range_marking_point_inr γ)
      h𝒰 (hB γ hγ) (m₀ := y₀.marking γ) (y₀.marking_point_inl γ) (fun _ ↦ rfl) (y₀.φ γ)
  -- The same data, read on `y₀` rather than on its restriction `x₀`.
  have hζ₀' (γ : B) (hγ : γ.val ∉ A) (k : Fin γ.val.r) :
      α.val.chart.family.incl (ζ γ hγ k c₀) =
        y₀.chartPoint ⟨α, h α.property⟩ ((y₀.marking γ).point (.inr k)) := by
    rw [hζ₀, ThickenedMap.chartPoint_restrict]
  have he' (γ : B) (hγ : γ.val ∉ A) (z : Σ i, y₀.curve.X i) :
      (e γ hγ).toIso (y₀.φ ⟨α, h α.property⟩ z) = y₀.φ γ z :=
    (congrArg (e γ hγ).toIso (congrFun (x₀.coe_newMarkingIso α (h₀ γ hγ)) z).symm).trans
      (he γ hγ z)
  set O' := ⋂ (γ : B) (hγ : γ.val ∉ A), O γ hγ
  have hO'O {c} (hc : c ∈ O') (γ : B) (hγ : γ.val ∉ A) : c ∈ O γ hγ :=
    Set.mem_iInter₂.mp hc γ hγ
  have hc₀O' : c₀ ∈ O' := Set.mem_iInter₂.mpr hc₀O
  -- The clause that describes `s c` through a `B`-thickened map `y`.
  let Q : thickened Jfam g n β A → ThickenedMap Jfam β B → Prop := fun c y ↦
    y.FollowsTransitions h α (fun γ hγ k ↦ ζ γ hγ k c) t ∧ ∀ γ hγ, y.b γ = b γ hγ c
  -- At `c₀`, the representative `y₀` satisfies the clause.
  have hQ₀ : Q c₀ y₀ := by
    refine ⟨ThickenedMap.followsTransitions_def.mpr fun γ hγ ↦ ?_, fun γ hγ ↦ (hb₀ γ hγ).symm⟩
    obtain ⟨hp, hO, hbase⟩ := (hcl γ hγ c₀ (hc₀O γ hγ) x₀ hx₀ rfl).2.2
    refine ⟨hp, hO, (hbase.trans (hb₀ γ hγ)).symm, fun z ↦ ?_⟩
    rw [ThickenedMap.chartPoint_def]
    exact (congrArg (fun w ↦ (γ.val.chart.fibreHomeomorph (y₀.b γ) (Quotient.mk _ w) :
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
        (fun γ hγ ↦ hcl γ hγ c (hO'O hc γ hγ))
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
  refine ⟨O', isOpen_iInter_of_finite fun γ ↦ isOpen_iInter_of_finite fun hγ ↦ hO γ hγ, hc₀O',
    fun c hc ↦ ⟨s c, hsO c hc⟩, s, hs₀, hsO,
    y₀, hy₀, hz₀, rfl, ζ, fun γ hγ k ↦ (hζc γ hγ k).mono fun c hc ↦ hO'O hc γ hγ, hζ₀', h₀, e,
    t, b, he', fun γ hγ ↦ ⟨(hbc γ hγ).mono fun c hc ↦ hO'O hc γ hγ, hb₀ γ hγ⟩,
    fun c hc ↦ ⟨Y c, hY c, hZ c, (hYO c hc).1, rfl, (hYO c hc).2⟩⟩

end StableMap

end SymplecticGeometry

end
