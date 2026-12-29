/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening
public import Mathlib.Data.Finset.Pi
import SymplecticGeometry.Algebra.BigOperators.Subset
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.CategoryTheory.Conj

/-!
# Restricting a thickened map to a subset of its data

For finite sets `A ⊆ B` of thickening data, a `B`-thickened map `x` whose vectors vanish at the
data of `B \ A` restricts to an `A`-thickened map `x.restrict h hx`
(`SymplecticGeometry.StableMap.ThickenedMap.restrict`): it keeps the curve, the map and the
parameter, and for each datum of `A` the vector, the marking, the point of the base and the
isomorphism to the fibre of `x`. The thickened equation still holds, since the terms of the data
of `B \ A` vanish (`SymplecticGeometry.CurveChart.pullback_zero`). This is the map of
thickened maps under Pardon's footprint maps ([Pardon2016], Definition 9.2.4).

* `ThickenedMap.restrictHom`: an arrow of thickened maps gives an arrow of their restrictions,
  with the same isomorphism of curves; it is functorial and injective.
* `ThickenedMap.restrict_self` and `ThickenedMap.restrict_restrict`: restricting to all the data
  is the identity, and restricting twice is restricting once; both are equalities.
* `ThickenedMap.restrict_smul`: the restriction of `γ • x` is `Finset.restrict₂ h γ` acting on the
  restriction of `x`, again an equality.
* `ThickenedMap.chartImage_restrict`: the image in the charts of the restriction is the image of
  that of `x` under the projection forgetting the charts of the data of `B \ A`.
* `ThickenedMap.exists_nonempty_hom_smul_of_hom_restrict`: two `B`-thickened maps with an arrow
  between their restrictions to `A` differ, up to isomorphism, by the action of a family of elements
  of the groups of the data of `B` that is trivial on `A`; at a datum of `B \ A`, it is the
  element of the group of its chart given by `CurveChart.exists_smul_fibreHomeomorph_eq`.
* `ThickenedMap.extend`: conversely, an `A`-thickened map extends to a `B`-thickened map with
  the same curve, map and parameter, given at each datum of `B \ A` the transversality of the map
  to its divisor, a marking by the points sent into the divisor, a point of the base and an
  isomorphism to the fibre over it; its vectors there are `0`
  (`ThickenedMap.extend_e_of_notMem`), so it restricts back to the given map
  (`ThickenedMap.restrict_extend`); when `B` is not empty, its automorphism group is finite,
  indeed trivial, as for every thickened map (`ThickenedMap.finite_aut`). This is the step of the
  proof of [Pardon2016], Theorem 9.2.10, that adds data with vanishing vectors.
* `ThickenedMap.finite_aut_restrict`: for any `A`, empty or not, the restriction of a thickened
  map with finite automorphism group has finite automorphism group. For `A` not empty its
  automorphism group is even trivial (`ThickenedMap.subsingleton_aut`). Conversely, `x` has finite
  automorphism group when its restriction has, since `restrictHom` is injective
  (`ThickenedMap.finite_aut_restrict_iff`).
* `ThickenedMap.exists_restrict_eq_of_isIsomorphic`: for disjoint `A` and `B`, an `A`-thickened
  map `x` and a `B`-thickened map `y` with vanishing vectors whose restrictions to no data are
  isomorphic come from one `(A ∪ B)`-thickened map: its restriction to `A` is `x` and its
  restriction to `B` is isomorphic to `y`. It extends `x` by the data of `y` at `B`, carried to
  the curve of `x` along the isomorphism of stable maps (`AuxiliaryIso.ofImageRangeEq`).
* `ThickenedMap.exists_restrict_eq_of_hom_restrict`: for `A ⊆ B₁` and `A ⊆ B₂`, a
  `B₁`-thickened map and a `B₂`-thickened map whose vectors vanish off `A` and whose restrictions
  to `A` are isomorphic glue to a `(B₁ ∪ B₂)`-thickened map whose vectors vanish off `A` and whose
  restriction to `B₁` is the first; the same construction, with `B₁` in place of `A`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.2.4 and the proof of Theorem 9.2.10.
-/

public noncomputable section

open scoped Manifold ContDiff
open CategoryTheory TauCeti TauCeti.NodalGluing

namespace SymplecticGeometry

namespace StableMap

namespace ThickenedMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M}
  {β : secondHomology M} {A B C : Finset (Datum I M g n)}

/-- **The restriction of a thickened map** to a subset `A` of its data `B`, when its vectors vanish
at the data of `B \ A`: the `A`-thickened map with the curve, the map and the parameter of `x`,
and, at each datum of `A`, the vector, the marking, the point of the base and the isomorphism to
the fibre of `x`. -/
-- Exposed, as the action of the groups of the data is, so that the curve of the restriction is
-- that of `x` in the types of its fields and arrows.
@[expose] def restrict (h : A ⊆ B) (x : ThickenedMap Jfam β B)
    (hx : ∀ α : B, α.val ∉ A → x.e α = 0) :
    ThickenedMap Jfam β A :=
  { x.toSmoothNodalMap with
    p := x.p
    e := fun α ↦ x.e ⟨α, h α.property⟩
    isTransverse := fun α ↦ x.isTransverse ⟨α, h α.property⟩
    presentation := fun α ↦ x.presentation ⟨α, h α.property⟩
    range_marking_point_inr := fun α ↦ x.range_marking_point_inr ⟨α, h α.property⟩
    delbar_add_sum_eq_zero := fun z ↦ by
      refine Eq.trans ?_ (x.delbar_add_sum_eq_zero z)
      congr 1
      rw [← Finset.sum_coe_sort_of_subset h fun α hαA ↦ ?_]
      simp only [hx α hαA, map_zero, ZeroMemClass.coe_zero, CurveChart.pullback_zero] }

section Fields

variable (h : A ⊆ B) (x : ThickenedMap Jfam β B) (hx : ∀ α : B, α.val ∉ A → x.e α = 0)

@[simp]
theorem restrict_toSmoothNodalMap : (x.restrict h hx).toSmoothNodalMap = x.toSmoothNodalMap :=
  (rfl)

theorem restrict_curve : (x.restrict h hx).curve = x.curve :=
  (rfl)

@[simp]
theorem restrict_u : (x.restrict h hx).u = x.u :=
  (rfl)

@[simp]
theorem restrict_p : (x.restrict h hx).p = x.p :=
  (rfl)

@[simp]
theorem restrict_e (α : A) : (x.restrict h hx).e α = x.e ⟨α, h α.property⟩ :=
  (rfl)

/-- The presentation of the restriction at a datum of `A` is that of `x`. -/
@[simp]
theorem restrict_presentation (α : A) :
    (x.restrict h hx).presentation α = x.presentation ⟨α, h α.property⟩ :=
  (rfl)

/-- The point that the restriction assigns to `z` in the chart of a datum of `A` is the point
that `x` assigns to it. -/
theorem chartPoint_restrict (α : A) (z : Σ i, x.curve.X i) :
    ((x.restrict h hx).presentation α).chartPoint z =
      (x.presentation ⟨α, h α.property⟩).chartPoint z :=
  -- The two presentations are equal (`restrict_presentation`), but over the curves of the
  -- restriction and of `x`, equal only by unfolding `restrict`; so the two sides of
  -- `chartPoint_apply` are matched up to unfolding.
  (((x.restrict h hx).presentation α).chartPoint_apply z).trans
    ((x.presentation ⟨α, h α.property⟩).chartPoint_apply z).symm

/-- The image in the charts of the restriction of `x` to `A` is the image of that of `x` under the
projection forgetting the charts of the data of `B \ A`. -/
theorem chartImage_restrict :
    (x.restrict h hx).chartImage = x.chartImage.map
      (Prod.map id (Finset.restrict₂ (π := fun α : Datum I M g n ↦ α.chart.X) h))
      (continuous_id.prodMap (Finset.continuous_restrict₂ h)) := by
  refine TopologicalSpace.Compacts.ext ?_
  rw [TopologicalSpace.Compacts.coe_map, PresentedMap.coe_chartImage, PresentedMap.coe_chartImage,
    ← Set.range_comp]
  exact congrArg Set.range
    (funext fun w ↦ Prod.ext rfl (funext fun α ↦ chartPoint_restrict h x hx α w))

end Fields

/-- Restricting to all the data is the identity. -/
@[simp]
theorem restrict_self (x : ThickenedMap Jfam β A) (hx : ∀ α : A, α.val ∉ A → x.e α = 0) :
    x.restrict (subset_refl A) hx = x :=
  (rfl)

/-- Restricting twice is restricting once. -/
@[simp]
theorem restrict_restrict (hAB : A ⊆ B) (hBC : B ⊆ C) (x : ThickenedMap Jfam β C)
    (hx : ∀ α : C, α.val ∉ B → x.e α = 0)
    (hx' : ∀ α : B, α.val ∉ A → (x.restrict hBC hx).e α = 0) :
    (x.restrict hBC hx).restrict hAB hx' =
      x.restrict (hAB.trans hBC) fun α hα ↦ by
        by_cases hαB : α.val ∈ B
        · exact hx' ⟨α, hαB⟩ hα
        · exact hx α hαB :=
  (rfl)

/-- **Restriction commutes with the action**: the restriction of `γ • x` is the restriction of
`γ` to `A` acting on the restriction of `x`. -/
theorem restrict_smul (h : A ⊆ B) (γ : (α : B) → α.val.Γ) (x : ThickenedMap Jfam β B)
    (hx : ∀ α : B, α.val ∉ A → x.e α = 0) :
    (γ • x).restrict h (fun α hα ↦ by simp [hx α hα]) =
      Finset.restrict₂ (π := fun α : Datum I M g n ↦ α.Γ) h γ • x.restrict h hx :=
  (rfl)

/-! ### Extending a thickened map by data with vanishing vectors -/

section Extend

variable (h : A ⊆ B) (x : ThickenedMap Jfam β A)
  (hT : ∀ γ : B, γ.val ∉ A → IsTransverse x.curve.marking x.u γ.val.divisor)
  (m : ∀ γ : B, γ.val ∉ A → Marking x.curve.data (Fin n ⊕ Fin γ.val.r))
  (hm₁ : ∀ γ hγ i, (m γ hγ).point (.inl i) = x.curve.marking.point (.inl i))
  (hm₂ : ∀ γ hγ, Set.range (fun k ↦ (m γ hγ).point (.inr k)) = transversePoints x.u γ.val.divisor)
  (b : ∀ γ : B, γ.val ∉ A → γ.val.chart.B)
  (φ : ∀ γ hγ, AuxiliaryIso 𝓘(ℂ) ∞ (m γ hγ) (γ.val.chart.fibre (b γ hγ)).marking)

open Classical in
include h hT hm₁ hm₂ in
/-- **The extension of a thickened map by data with vanishing vectors**, the converse of
`restrict`: for `A ⊆ B`, an `A`-thickened map `x`, and at each datum `γ` of `B \ A` the
transversality of the map of `x` to the divisor of `γ` (`hT`), a marking `m γ` of the curve that
extends the ordered marks by the points sent into the divisor of `γ` (`hm₁`, `hm₂`), a point
`b γ` of the base of the chart of `γ` and an isomorphism `φ γ` from the curve marked by `m γ` to
the fibre over `b γ`, the `B`-thickened map with the curve, the map and the parameter of `x`, the
fields of `x` at the data of `A`, and the given fields and the vector `0` at the data of `B \ A`.
The thickened equation is that of `x`, since the terms of the data of `B \ A` vanish
(`CurveChart.pullback_zero`). -/
-- Exposed, as `restrict` is, so that the curve of the extension is that of `x` in the types of
-- its fields and arrows.
@[expose] def extend : ThickenedMap Jfam β B :=
  { x.toSmoothNodalMap with
    p := x.p
    e := fun γ ↦ if hγ : γ.val ∈ A then x.e ⟨γ, hγ⟩ else 0
    isTransverse := fun γ ↦ if hγ : γ.val ∈ A then x.isTransverse ⟨γ, hγ⟩ else hT γ hγ
    presentation := fun γ ↦
      if hγ : γ.val ∈ A then x.presentation ⟨γ, hγ⟩ else ⟨m γ hγ, hm₁ γ hγ, b γ hγ, φ γ hγ⟩
    range_marking_point_inr := fun γ ↦ by
      by_cases hγ : γ.val ∈ A
      · simpa only [hγ, ↓reduceDIte] using x.range_marking_point_inr ⟨γ, hγ⟩
      · simpa only [hγ, ↓reduceDIte] using hm₂ γ hγ
    delbar_add_sum_eq_zero := fun z ↦ by
      refine Eq.trans ?_ (x.delbar_add_sum_eq_zero z)
      congr 1
      rw [← Finset.sum_coe_sort_of_subset h fun γ hγ ↦ ?_]
      · refine Finset.sum_congr rfl fun α _ ↦ ?_
        dsimp only
        rw [dite_eq_left α.property, dite_eq_left α.property]
      · rw [dite_eq_right hγ, map_zero, ZeroMemClass.coe_zero, CurveChart.pullback_zero, map_zero] }

@[simp]
theorem extend_toSmoothNodalMap :
    (x.extend h hT m hm₁ hm₂ b φ).toSmoothNodalMap = x.toSmoothNodalMap :=
  (rfl)

theorem extend_curve : (x.extend h hT m hm₁ hm₂ b φ).curve = x.curve :=
  (rfl)

@[simp]
theorem extend_u : (x.extend h hT m hm₁ hm₂ b φ).u = x.u :=
  (rfl)

@[simp]
theorem extend_p : (x.extend h hT m hm₁ hm₂ b φ).p = x.p :=
  (rfl)

open Classical in
theorem extend_e (γ : B) :
    (x.extend h hT m hm₁ hm₂ b φ).e γ = if hγ : γ.val ∈ A then x.e ⟨γ, hγ⟩ else 0 :=
  (rfl)

@[simp]
theorem extend_e_of_mem (γ : B) (hγ : γ.val ∈ A) :
    (x.extend h hT m hm₁ hm₂ b φ).e γ = x.e ⟨γ, hγ⟩ :=
  (extend_e h x hT m hm₁ hm₂ b φ γ).trans (dite_eq_left hγ)

/-- The vectors of the extension vanish at the data of `B \ A`. -/
@[simp]
theorem extend_e_of_notMem (γ : B) (hγ : γ.val ∉ A) : (x.extend h hT m hm₁ hm₂ b φ).e γ = 0 :=
  (extend_e h x hT m hm₁ hm₂ b φ γ).trans (dite_eq_right hγ)

/-- At a datum of `A`, the presentation of the extension is that of `x`. -/
@[simp]
theorem extend_presentation_of_mem (γ : B) (hγ : γ.val ∈ A) :
    (x.extend h hT m hm₁ hm₂ b φ).presentation γ = x.presentation ⟨γ, hγ⟩ :=
  dite_eq_left hγ

/-- At a datum of `B \ A`, the presentation of the extension is the one given by `m`, `b` and
`φ`. -/
@[simp]
theorem extend_presentation_of_notMem (γ : B) (hγ : γ.val ∉ A) :
    (x.extend h hT m hm₁ hm₂ b φ).presentation γ = ⟨m γ hγ, hm₁ γ hγ, b γ hγ, φ γ hγ⟩ :=
  dite_eq_right hγ

/-- **Restricting an extension gives back the thickened map.** -/
@[simp]
theorem restrict_extend :
    (x.extend h hT m hm₁ hm₂ b φ).restrict h (extend_e_of_notMem h x hT m hm₁ hm₂ b φ) = x := by
  refine ext ((restrict_toSmoothNodalMap ..).trans (extend_toSmoothNodalMap ..))
    ((restrict_p ..).trans (extend_p ..)) (funext fun α ↦ ?_) (fun α ↦ ?_)
  · rw [restrict_e, extend_e_of_mem h x hT m hm₁ hm₂ b φ ⟨α, h α.property⟩ α.property]
  · rw [restrict_presentation,
      extend_presentation_of_mem h x hT m hm₁ hm₂ b φ ⟨α, h α.property⟩ α.property]
    -- The two sides have the same type only up to `restrict_curve` and `extend_curve`, which
    -- cannot rewrite inside the type of a heterogeneous equality.
    exact .rfl

end Extend

/-! ### Arrows of restrictions -/

variable {h : A ⊆ B} {x y z : ThickenedMap Jfam β B} {hx : ∀ α : B, α.val ∉ A → x.e α = 0}
  {hy : ∀ α : B, α.val ∉ A → y.e α = 0} {hz : ∀ α : B, α.val ∉ A → z.e α = 0}

variable (h hx hy) in
/-- **An arrow of thickened maps restricts**: an arrow `x ⟶ y` gives an arrow between their
restrictions to `A`, with the same isomorphism of curves. -/
def restrictHom (f : x ⟶ y) : x.restrict h hx ⟶ y.restrict h hy :=
  homMkOfAuxiliaryIso (by rw [restrict_p, restrict_p, p_eq_of_hom f])
    (funext fun α ↦ by simp [e_eq_of_hom f])
    (homToElements f).hom (AuxiliaryMarkedCurve.val_comp_hom (homToElements f))
    fun α w ↦ (chartPoint_restrict h y hy α _).trans
      ((chartPoint_map_hom_apply f ⟨α, h α.property⟩ w).trans (chartPoint_restrict h x hx α w).symm)

@[simp]
theorem homToElements_restrictHom_hom (f : x ⟶ y) :
    (homToElements (restrictHom h hx hy f)).hom = (homToElements f).hom :=
  homToElements_homMkOfAuxiliaryIso_hom _ _ _ _ _

@[simp]
theorem restrictHom_id (x : ThickenedMap Jfam β B) (hx : ∀ α : B, α.val ∉ A → x.e α = 0) :
    restrictHom h hx hx (𝟙 x) = 𝟙 (x.restrict h hx) :=
  hom_ext (Functor.Elements.Hom.ext (by
    rw [homToElements_restrictHom_hom, homToElements_id, homToElements_id]
    -- The identity of `x.curve` is that of `(x.restrict h hx).curve` (`restrict_curve`); the
    -- curve occurs in the type of the identity, so `restrict_curve` cannot rewrite it.
    rfl))

@[simp]
theorem restrictHom_comp (f : x ⟶ y) (f' : y ⟶ z) :
    restrictHom h hx hz (f ≫ f') = restrictHom h hx hy f ≫ restrictHom h hy hz f' :=
  hom_ext (Functor.Elements.Hom.ext (by
    simp only [homToElements_restrictHom_hom, homToElements_comp, Functor.Elements.comp_hom]
    -- The left composite is taken between the curves of the restrictions, the right one between
    -- `x.curve`, `y.curve` and `z.curve`; these are the same curves (`restrict_curve`), which
    -- occur in the types of the arrows, so `restrict_curve` cannot rewrite them.
    rfl))

/-- An arrow of thickened maps is determined by its restriction. -/
theorem restrictHom_injective : Function.Injective (restrictHom (x := x) (y := y) h hx hy) :=
  fun f f' hff' ↦ hom_ext (Functor.Elements.Hom.ext (by
    rw [← homToElements_restrictHom_hom (h := h) (hx := hx) (hy := hy) f,
      ← homToElements_restrictHom_hom (h := h) (hx := hx) (hy := hy) f', hff']))

/-! ### Automorphisms of a restriction -/

variable (h hx) in
/-- **The restriction of a thickened map with finite automorphism group has finite automorphism
group**, also when `A` is empty. For `A` not empty the restriction has finite automorphism group,
as every thickened map over a nonempty set of data has (`finite_aut`), whatever the automorphisms
of `x`. For `A` empty the automorphisms of the restriction are the isotropy group of the map
(`finite_aut_iff_of_empty`), which is finite when `B` is not empty (`finite_isotropy`), and is
that of `x` when `B` is empty too. -/
theorem finite_aut_restrict (hx' : Finite (Aut x)) : Finite (Aut (x.restrict h hx)) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rcases B.eq_empty_or_nonempty with rfl | hB
    · rwa [restrict_self]
    · rw [finite_aut_iff_of_empty, restrict_toSmoothNodalMap]
      exact x.finite_isotropy hB
  · exact finite_aut _ hA

variable (h hx) in
/-- **A thickened map has finite automorphism group exactly when its restriction has.** For a
`B`-thickened map `x` whose vectors vanish at the data of `B \ A`, the restriction to `A` has
finite automorphism group if and only if `x` has. The restriction of arrows (`restrictHom`) is
injective, which gives the converse of `finite_aut_restrict`. -/
theorem finite_aut_restrict_iff : Finite (Aut (x.restrict h hx)) ↔ Finite (Aut x) := by
  refine ⟨fun hx' ↦ ?_, finite_aut_restrict h hx⟩
  rw [Groupoid.finite_aut_iff_finite_hom] at hx' ⊢
  exact Finite.of_injective _ (restrictHom_injective (h := h) (hx := hx) (hy := hx))

/-! ### Isomorphic restrictions -/

variable (hx hy) in
/-- **Thickened maps with isomorphic restrictions differ by the groups of the forgotten data**:
if there is an arrow between the restrictions to `A` of two `B`-thickened maps `x` and `y`, then
for some family `γ` of elements of the groups of the data of `B`, trivial at the data of `A`,
there is an arrow from `γ • x` to `y`. -/
theorem exists_nonempty_hom_smul_of_hom_restrict (f' : x.restrict h hx ⟶ y.restrict h hy) :
    ∃ γ : (α : B) → α.val.Γ, Finset.restrict₂ (π := fun α : Datum I M g n ↦ α.Γ) h γ = 1 ∧
      Nonempty (γ • x ⟶ y) := by
  obtain ⟨hp, he, f, hf⟩ := nonempty_hom_iff.mp ⟨f'⟩
  have key : ∀ α : B, ∃ δ : α.val.Γ, (α.val ∈ A → δ = 1) ∧ ∀ w, (y.presentation α).chartPoint
      (DFunLike.coe (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking) f.hom w) =
        δ • (x.presentation α).chartPoint w := by
    intro α
    by_cases hα : α.val ∈ A
    · refine ⟨1, fun _ ↦ rfl, fun w ↦ ?_⟩
      rw [one_smul]
      exact (chartPoint_restrict h y hy ⟨α, hα⟩ _).symm.trans
        ((hf ⟨α, hα⟩ w).trans (chartPoint_restrict h x hx ⟨α, hα⟩ w))
    · obtain ⟨δ, -, hδ⟩ := exists_chartPoint_apply_eq_smul (x := x) (y := y) f.hom
        (AuxiliaryMarkedCurve.val_comp_hom f) α
      exact ⟨δ, fun hα' ↦ absurd hα' hα, hδ⟩
  choose γ hγA hγ using key
  -- `f` relates the restrictions, whose curves and maps are those of `x` and `y`, so it is also an
  -- arrow from `(γ • x).toElements`, whose curve and map are those of `x`, to `y.toElements`.
  refine ⟨γ, funext fun α ↦ by
    simpa only [Finset.restrict₂_def, Pi.one_apply] using hγA _ α.property,
    nonempty_hom_iff.mpr
      ⟨by rw [smul_p]; simpa only [restrict_p] using hp, funext fun α ↦ ?_, f, fun α w ↦ ?_⟩⟩
  · rw [smul_e]
    by_cases hα : α.val ∈ A
    · rw [hγA α hα, map_one, one_apply_eq_self]
      simpa only [restrict_e] using congrFun he ⟨α, hα⟩
    · rw [hx α hα, hy α hα, map_zero]
  · rw [smul_presentation, CurveChart.Presentation.chartPoint_smul]
    exact hγ α w

/-! ### Combining two thickened maps with isomorphic stable maps -/

/-- **Thickened maps with isomorphic stable maps combine**: let `x` be an `A`-thickened map and
`y` a `B`-thickened map, for disjoint `A` and `B`, whose vectors all vanish, and let `f` be an
arrow between their restrictions to no data, so that they have the same parameter and isomorphic
stable maps. Then there is an `(A ∪ B)`-thickened map `z` whose vectors vanish at the data of
`B` (so that it restricts to `A`) and at those of `A` (so that it restricts to `B`), whose
restriction to `A` is `x` and whose restriction to `B` is isomorphic to `y`. It is `x` extended
(`extend`) by the markings, the points of the bases and the isomorphisms to the fibres of `y` at
the data of `B`, carried to the curve of `x` along `f`. For `A = {α}` and `α ∉ B`, the union
`{α} ∪ B` is `insert α B` (`Finset.insert_eq`, which holds by `rfl`): then a point of the zero
set of `{α}` whose footprint in the thickened space of no data is that of a point of the zero
set of `B` is the footprint of a point over `insert α B` ([Pardon2016], Definition 9.2.4 and
the proof of Theorem 9.2.10). -/
theorem exists_restrict_eq_of_isIsomorphic [DecidableEq (Datum I M g n)] (hAB : Disjoint A B)
    {x : ThickenedMap Jfam β A} {y : ThickenedMap Jfam β B} (hx : x.e = 0) (hy : y.e = 0)
    (f : x.restrict A.empty_subset (fun α _ ↦ congrFun hx α) ⟶
      y.restrict B.empty_subset (fun α _ ↦ congrFun hy α)) :
    ∃ (z : ThickenedMap Jfam β (A ∪ B)) (hzA : ∀ γ : (A ∪ B : Finset _), γ.val ∉ A → z.e γ = 0)
      (hzB : ∀ γ : (A ∪ B : Finset _), γ.val ∉ B → z.e γ = 0),
      z.restrict Finset.subset_union_left hzA = x ∧
        Nonempty (z.restrict Finset.subset_union_right hzB ⟶ y) := by
  -- The arrow of stable maps, from the curve of `x` to that of `y`; the curves of the
  -- restrictions are those of `x` and `y` (`restrict_curve`).
  let e : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking := (homToElements f).hom
  have hu : y.u ∘ e = x.u := AuxiliaryMarkedCurve.val_comp_hom (homToElements f)
  have hB : ∀ γ : (A ∪ B : Finset _), γ.val ∉ A → γ.val ∈ B :=
    fun γ hγ ↦ (Finset.mem_union.mp γ.property).resolve_left hγ
  -- The marking of `y` at a datum of `B`, carried to the curve of `x`.
  let m : ∀ γ : (A ∪ B : Finset _), γ.val ∉ A → Marking x.curve.data (Fin n ⊕ Fin γ.val.r) :=
    fun γ hγ ↦ (y.presentation ⟨γ, hB γ hγ⟩).marking.map e.toIso.symm
  have hm : ∀ γ hγ, e.toIso '' Set.range (fun k ↦ (m γ hγ).point (.inr k)) =
      Set.range (fun k ↦ (y.presentation ⟨γ, hB γ hγ⟩).marking.point (.inr k)) := fun γ hγ ↦ by
    simp only [m, Marking.point_map, ← Set.range_comp, Function.comp_def, Iso.apply_symm_apply]
  have hm₁ : ∀ γ hγ i, (m γ hγ).point (.inl i) = x.curve.marking.point (.inl i) :=
    fun γ hγ i ↦ by
      rw [Marking.point_map, (y.presentation ⟨γ, hB γ hγ⟩).marking_point_inl,
          ← AuxiliaryIso.toIso_symm, AuxiliaryIso.coe_toIso, AuxiliaryIso.apply_inl]
  have hm₂ : ∀ γ hγ, Set.range (fun k ↦ (m γ hγ).point (.inr k)) =
      transversePoints x.u γ.val.divisor := fun γ hγ ↦ by
    rw [← hu, transversePoints_comp, ← y.range_marking_point_inr ⟨γ, hB γ hγ⟩, ← hm γ hγ,
      AuxiliaryIso.coe_toIso, Set.preimage_image_eq _ (EquivLike.injective e)]
  -- The isomorphism of `y` to the fibre at a datum of `B`, read on the curve of `x`.
  let φ : ∀ γ hγ, AuxiliaryIso 𝓘(ℂ) ∞ (m γ hγ)
      (γ.val.chart.fibre (y.presentation ⟨γ, hB γ hγ⟩).b).marking := fun γ hγ ↦
    (AuxiliaryIso.ofImageRangeEq e.toIso
      (fun i ↦ by rw [hm₁ γ hγ, AuxiliaryIso.coe_toIso, AuxiliaryIso.apply_inl,
        (y.presentation ⟨γ, hB γ hγ⟩).marking_point_inl]) (hm γ hγ)).trans
            (y.presentation ⟨γ, hB γ hγ⟩).φ
  set z := x.extend Finset.subset_union_left
    (fun γ hγ ↦ hu ▸ (y.isTransverse ⟨γ, hB γ hγ⟩).comp e) m hm₁ hm₂
    (fun γ hγ ↦ (y.presentation ⟨γ, hB γ hγ⟩).b) φ with hz
  have hzA : ∀ γ : (A ∪ B : Finset _), γ.val ∉ A → z.e γ = 0 := fun γ hγ ↦ by
    rw [hz, extend_e_of_notMem _ _ _ _ _ _ _ _ γ hγ]
  have hzB : ∀ γ : (A ∪ B : Finset _), γ.val ∉ B → z.e γ = 0 := fun γ hγ ↦ by
    rw [hz, extend_e_of_mem _ _ _ _ _ _ _ _ γ ((Finset.mem_union.mp γ.property).resolve_right hγ),
      hx, Pi.zero_apply]
  have hnA : ∀ γ : B, γ.val ∉ A := fun γ hγ ↦ Finset.disjoint_left.mp hAB hγ γ.property
  -- At a datum of `B`, the point that `z` assigns to a point of the curve of `x` in its chart is
  -- the point that `y` assigns to its image under `e`.
  have hf : ∀ (γ : B) (w : Σ i, x.curve.X i),
      (y.presentation γ).chartPoint (e w) =
          (z.presentation ⟨γ, Finset.mem_union_right A γ.property⟩).chartPoint w := by
    intro γ w
    have hγ := Finset.mem_union_right A γ.property
    have hzγ : z.presentation ⟨γ, hγ⟩ =
        ⟨m ⟨γ, hγ⟩ (hnA γ), hm₁ ⟨γ, hγ⟩ (hnA γ), _, φ ⟨γ, hγ⟩ (hnA γ)⟩ :=
      extend_presentation_of_notMem Finset.subset_union_left x _ m hm₁ hm₂ _ φ ⟨γ, hγ⟩ (hnA γ)
    -- The presentation of `z` is over the curve of `z`, which is that of `x` only up to unfolding
    -- `extend`, so `chartPoint_apply` is stated for it over the curve of `x`.
    rw [hzγ, CurveChart.Presentation.chartPoint_apply]
    refine Eq.trans ?_ (CurveChart.Presentation.chartPoint_apply (C := x.curve)
      ⟨m ⟨γ, hγ⟩ (hnA γ), hm₁ ⟨γ, hγ⟩ (hnA γ), _, φ ⟨γ, hγ⟩ (hnA γ)⟩ w).symm
    simp only [φ, CurveChart.pointOf_trans, AuxiliaryIso.coe_ofImageRangeEq,
      AuxiliaryIso.coe_toIso]
  refine ⟨z, hzA, hzB, restrict_extend .., ⟨homMkOfAuxiliaryIso ?_ ?_ e hu
    fun γ w ↦ (hf γ w).trans (chartPoint_restrict Finset.subset_union_right z hzB γ w).symm⟩⟩
  · rw [restrict_p, hz, extend_p, ← restrict_p A.empty_subset x (fun α _ ↦ congrFun hx α),
      p_eq_of_hom f, restrict_p]
  · refine funext fun γ ↦ ?_
    rw [restrict_e]
    exact (hzA _ (hnA γ)).trans (congrFun hy γ).symm

/-! ### Gluing two thickened maps along isomorphic restrictions -/

/-- **Thickened maps with isomorphic restrictions glue**: let `A ⊆ B₁` and `A ⊆ B₂`, let `x` be a
`B₁`-thickened map and `y` a `B₂`-thickened map whose vectors vanish off `A`, and let `f` be an
arrow from the restriction of `x` to `A` to that of `y`. Then there is a
`(B₁ ∪ B₂)`-thickened map `z` whose vectors vanish off `A` and whose restriction to `B₁` is `x`.
It is `x` extended (`extend`) by the markings, the points of the bases and the isomorphisms to
the fibres of `y` at the data of `B₂ \ B₁`, carried to the curve of `x` along `f`; the fields of
the different data are independent of each other, which is what allows the gluing
([Pardon2016], proof of Theorem 9.2.10). At a datum of `B₁ ∩ B₂` off `A` the presentations of
`x` and `y` need not correspond under `f`, so the restriction of `z` to `B₂` need not be
isomorphic to `y`. The proof is that of `exists_restrict_eq_of_isIsomorphic`, with `B₁` in place
of `A` and an arrow over `A` in place of one over no data. -/
theorem exists_restrict_eq_of_hom_restrict [DecidableEq (Datum I M g n)]
    {B₁ B₂ : Finset (Datum I M g n)} (h₁ : A ⊆ B₁) (h₂ : A ⊆ B₂)
    {x : ThickenedMap Jfam β B₁} {y : ThickenedMap Jfam β B₂}
    (hx : ∀ α : B₁, α.val ∉ A → x.e α = 0) (hy : ∀ α : B₂, α.val ∉ A → y.e α = 0)
    (f : x.restrict h₁ hx ⟶ y.restrict h₂ hy) :
    ∃ (z : ThickenedMap Jfam β (B₁ ∪ B₂))
      (hzA : ∀ γ : (B₁ ∪ B₂ : Finset _), γ.val ∉ A → z.e γ = 0),
      z.restrict Finset.subset_union_left (fun γ hγ ↦ hzA γ fun hγA ↦ hγ (h₁ hγA)) = x := by
  -- The arrow of stable maps, from the curve of `x` to that of `y`; the curves of the
  -- restrictions are those of `x` and `y` (`restrict_curve`).
  let e : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking := (homToElements f).hom
  have hu : y.u ∘ e = x.u := AuxiliaryMarkedCurve.val_comp_hom (homToElements f)
  have hB : ∀ γ : (B₁ ∪ B₂ : Finset _), γ.val ∉ B₁ → γ.val ∈ B₂ :=
    fun γ hγ ↦ (Finset.mem_union.mp γ.property).resolve_left hγ
  -- The marking of `y` at a datum of `B₂ \ B₁`, carried to the curve of `x`.
  let m : ∀ γ : (B₁ ∪ B₂ : Finset _), γ.val ∉ B₁ → Marking x.curve.data (Fin n ⊕ Fin γ.val.r) :=
    fun γ hγ ↦ (y.presentation ⟨γ, hB γ hγ⟩).marking.map e.toIso.symm
  have hm : ∀ γ hγ, e.toIso '' Set.range (fun k ↦ (m γ hγ).point (.inr k)) =
      Set.range (fun k ↦ (y.presentation ⟨γ, hB γ hγ⟩).marking.point (.inr k)) := fun γ hγ ↦ by
    simp only [m, Marking.point_map, ← Set.range_comp, Function.comp_def, Iso.apply_symm_apply]
  have hm₁ : ∀ γ hγ i, (m γ hγ).point (.inl i) = x.curve.marking.point (.inl i) :=
    fun γ hγ i ↦ by
      rw [Marking.point_map, (y.presentation ⟨γ, hB γ hγ⟩).marking_point_inl,
          ← AuxiliaryIso.toIso_symm, AuxiliaryIso.coe_toIso, AuxiliaryIso.apply_inl]
  have hm₂ : ∀ γ hγ, Set.range (fun k ↦ (m γ hγ).point (.inr k)) =
      transversePoints x.u γ.val.divisor := fun γ hγ ↦ by
    rw [← hu, transversePoints_comp, ← y.range_marking_point_inr ⟨γ, hB γ hγ⟩, ← hm γ hγ,
      AuxiliaryIso.coe_toIso, Set.preimage_image_eq _ (EquivLike.injective e)]
  -- The isomorphism of `y` to the fibre at a datum of `B₂ \ B₁`, read on the curve of `x`.
  let φ : ∀ γ hγ, AuxiliaryIso 𝓘(ℂ) ∞ (m γ hγ)
      (γ.val.chart.fibre (y.presentation ⟨γ, hB γ hγ⟩).b).marking := fun γ hγ ↦
    (AuxiliaryIso.ofImageRangeEq e.toIso
      (fun i ↦ by rw [hm₁ γ hγ, AuxiliaryIso.coe_toIso, AuxiliaryIso.apply_inl,
        (y.presentation ⟨γ, hB γ hγ⟩).marking_point_inl]) (hm γ hγ)).trans
            (y.presentation ⟨γ, hB γ hγ⟩).φ
  refine ⟨x.extend Finset.subset_union_left
    (fun γ hγ ↦ hu ▸ (y.isTransverse ⟨γ, hB γ hγ⟩).comp e) m hm₁ hm₂
    (fun γ hγ ↦ (y.presentation ⟨γ, hB γ hγ⟩).b) φ, fun γ hγ ↦ ?_, restrict_extend ..⟩
  by_cases hγ₁ : γ.val ∈ B₁
  · rw [extend_e_of_mem _ _ _ _ _ _ _ _ γ hγ₁]
    exact hx _ hγ
  · exact extend_e_of_notMem _ _ _ _ _ _ _ _ γ hγ₁

end ThickenedMap

end StableMap

end SymplecticGeometry

end
