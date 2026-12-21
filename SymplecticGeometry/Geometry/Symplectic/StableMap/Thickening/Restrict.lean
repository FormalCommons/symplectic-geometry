/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening
public import Mathlib.Data.Finset.Pi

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
  with the same isomorphism of curves; it is functorial, so isomorphic thickened maps have
  isomorphic restrictions (`ThickenedMap.isIsomorphic_restrict`).
* `ThickenedMap.restrict_self` and `ThickenedMap.restrict_restrict`: restricting to all the data
  is the identity, and restricting twice is restricting once; both are equalities.
* `ThickenedMap.restrict_smul`: the restriction of `γ • x` is `Finset.restrict₂ h γ` acting on the
  restriction of `x`, again an equality.
* `ThickenedMap.chartImage_restrict`: the image in the charts of the restriction is the image of
  that of `x` under the projection forgetting the charts of the data of `B \ A`.
* `ThickenedMap.homOfRestrictEnd`: when `A` is not empty, an endomorphism of the restriction is one
  of `x`, with the same isomorphism of curves. Such an isomorphism fixes the points of the charts
  of a datum of `A`, hence the points of the glued curve
  (`ThickenedMap.chartPoint_eq_chartPoint_iff`), hence the points of the charts of every datum
  of `B`. It is inverse to `ThickenedMap.restrictHom`, so the endomorphism monoids of `x` and of
  its restriction are isomorphic (`ThickenedMap.endRestrictMulEquiv`), and `x` has finite
  automorphism group exactly when its restriction has (`ThickenedMap.finite_aut_restrict_iff`).
* `ThickenedMap.exists_isIsomorphic_smul_of_isIsomorphic_restrict`: two `B`-thickened maps with
  isomorphic restrictions to `A` differ, up to isomorphism, by the action of a family of elements
  of the groups of the data of `B` that is trivial on `A`; at a datum of `B \ A`, it is the
  element of the group of its chart given by `CurveChart.exists_smul_fibreHomeomorph_eq`.
* `ThickenedMap.finite_aut_restrict`: for any `A`, empty or not, the restriction of a thickened
  map with finite automorphism group has finite automorphism group.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.2.4.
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
    marking := fun α ↦ x.marking ⟨α, h α.property⟩
    marking_point_inl := fun α ↦ x.marking_point_inl ⟨α, h α.property⟩
    range_marking_point_inr := fun α ↦ x.range_marking_point_inr ⟨α, h α.property⟩
    b := fun α ↦ x.b ⟨α, h α.property⟩
    φ := fun α ↦ x.φ ⟨α, h α.property⟩
    delbar_add_sum_eq_zero := fun z ↦ by
      refine Eq.trans ?_ (x.delbar_add_sum_eq_zero z)
      congr 1
      refine Fintype.sum_of_injective (fun α : A ↦ (⟨α, h α.property⟩ : B))
        (fun _ _ hαα' ↦ Subtype.ext (congrArg (fun α : B ↦ α.val) hαα')) _ _ ?_ fun _ ↦ rfl
      intro α hα
      have hαA : α.val ∉ A := fun hαA ↦ hα ⟨⟨α, hαA⟩, rfl⟩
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

@[simp]
theorem restrict_marking (α : A) : (x.restrict h hx).marking α = x.marking ⟨α, h α.property⟩ :=
  (rfl)

@[simp]
theorem restrict_b (α : A) : (x.restrict h hx).b α = x.b ⟨α, h α.property⟩ :=
  (rfl)

@[simp]
theorem restrict_φ (α : A) : (x.restrict h hx).φ α = x.φ ⟨α, h α.property⟩ :=
  (rfl)

/-- The point that the restriction assigns to `z` in the chart of a datum of `A` is the point
that `x` assigns to it. -/
@[simp]
theorem chartPoint_restrict (α : A) (z : Σ i, x.curve.X i) :
    (x.restrict h hx).chartPoint α z = x.chartPoint ⟨α, h α.property⟩ z :=
  -- The point of the base and the isomorphism of the restriction are those of `x`
  -- (`restrict_b`, `restrict_φ`); the type of the isomorphism depends on the point, so these
  -- lemmas cannot rewrite it, and the two sides of `chartPoint_def` are matched up to unfolding.
  (chartPoint_def (x.restrict h hx) α z).trans (chartPoint_def x ⟨α, h α.property⟩ z).symm

/-- The image in the charts of the restriction of `x` to `A` is the image of that of `x` under the
projection forgetting the charts of the data of `B \ A`. -/
theorem chartImage_restrict :
    (x.restrict h hx).chartImage = x.chartImage.map
      (Prod.map id (Finset.restrict₂ (π := fun α : Datum I M g n ↦ α.chart.X) h))
      (continuous_id.prodMap (Finset.continuous_restrict₂ h)) := by
  refine TopologicalSpace.Compacts.ext ?_
  rw [TopologicalSpace.Compacts.coe_map, coe_chartImage, coe_chartImage, ← Set.range_comp]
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

/-- Isomorphic thickened maps have isomorphic restrictions. -/
theorem isIsomorphic_restrict (hxy : IsIsomorphic x y) :
    IsIsomorphic (x.restrict h hx) (y.restrict h hy) :=
  let ⟨e⟩ := hxy
  ⟨(Groupoid.isoEquivHom _ _).symm (restrictHom h hx hy e.hom)⟩

/-! ### Automorphisms of a restriction -/

variable (hx) in
/-- **An endomorphism of the restriction is one of the thickened map**, when `A` is not empty:
its isomorphism of curves fixes the points of the charts of a datum of `A`, hence the points of
the glued curve, hence the points of the charts of every datum of `B`. -/
def homOfRestrictEnd (hA : A.Nonempty) (f : x.restrict h hx ⟶ x.restrict h hx) : x ⟶ x :=
  homMkOfAuxiliaryIso rfl rfl (homToElements f).hom
    (AuxiliaryMarkedCurve.val_comp_hom (homToElements f)) fun α w ↦ by
      obtain ⟨a, ha⟩ := hA
      have hw : x.chartPoint ⟨a, h ha⟩ (DFunLike.coe
          (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking x.curve.marking) (homToElements f).hom w) =
          x.chartPoint ⟨a, h ha⟩ w :=
        (chartPoint_restrict h x hx ⟨a, ha⟩ _).symm.trans
          ((chartPoint_map_hom_apply f ⟨a, ha⟩ w).trans (chartPoint_restrict h x hx ⟨a, ha⟩ w))
      exact (x.chartPoint_eq_chartPoint_iff α).mpr ((x.chartPoint_eq_chartPoint_iff _).mp hw)

@[simp]
theorem homToElements_homOfRestrictEnd_hom (hA : A.Nonempty)
    (f : x.restrict h hx ⟶ x.restrict h hx) :
    (homToElements (homOfRestrictEnd hx hA f)).hom = (homToElements f).hom :=
  homToElements_homMkOfAuxiliaryIso_hom _ _ _ _ _

@[simp]
theorem restrictHom_homOfRestrictEnd (hA : A.Nonempty) (f : x.restrict h hx ⟶ x.restrict h hx) :
    restrictHom h hx hx (homOfRestrictEnd hx hA f) = f :=
  hom_ext (Functor.Elements.Hom.ext (by simp))

@[simp]
theorem homOfRestrictEnd_restrictHom (hA : A.Nonempty) (f : x ⟶ x) :
    homOfRestrictEnd hx hA (restrictHom h hx hx f) = f :=
  restrictHom_injective (restrictHom_homOfRestrictEnd hA _)

variable (h hx) in
/-- **The endomorphisms of a thickened map are those of its restriction**, when `A` is not empty:
`restrictHom` is an isomorphism of monoids from `End x` to `End (x.restrict h hx)`, with inverse
`homOfRestrictEnd`. -/
def endRestrictMulEquiv (hA : A.Nonempty) : End x ≃* End (x.restrict h hx) where
  toFun f := .of (restrictHom h hx hx f.asHom)
  invFun f := .of (homOfRestrictEnd hx hA f.asHom)
  left_inv f := End.ext (homOfRestrictEnd_restrictHom hA f.asHom)
  right_inv f := End.ext (restrictHom_homOfRestrictEnd hA f.asHom)
  map_mul' f f' := End.ext (restrictHom_comp f'.asHom f.asHom)

@[simp]
theorem asHom_endRestrictMulEquiv (hA : A.Nonempty) (f : End x) :
    (endRestrictMulEquiv h hx hA f).asHom = restrictHom h hx hx f.asHom :=
  (rfl)

@[simp]
theorem asHom_endRestrictMulEquiv_symm (hA : A.Nonempty) (f : End (x.restrict h hx)) :
    ((endRestrictMulEquiv h hx hA).symm f).asHom = homOfRestrictEnd hx hA f.asHom :=
  (rfl)

variable (h hx) in
/-- **Restriction keeps the finiteness of the automorphism group**: if `A` is not empty, a
thickened map has finite automorphism group exactly when its restriction to `A` has. -/
theorem finite_aut_restrict_iff (hA : A.Nonempty) :
    Finite (Aut (x.restrict h hx)) ↔ Finite (Aut x) := by
  rw [(Aut.isoEquiv.trans ((Groupoid.isoEquivHom _ _).trans End.homEquiv.symm)).finite_iff,
    (Aut.isoEquiv.trans ((Groupoid.isoEquivHom x x).trans End.homEquiv.symm)).finite_iff]
  exact (endRestrictMulEquiv h hx hA).toEquiv.finite_iff.symm

variable (h hx) in
/-- **The restriction of a thickened map with finite automorphism group has finite automorphism
group**, also when `A` is empty. For `A` not empty this is `finite_aut_restrict_iff`. For `A`
empty the automorphisms of the restriction are the isotropy group of the map
(`finite_aut_iff_of_empty`), which is finite when `B` is not empty (`finite_isotropy`), and is
that of `x` when `B` is empty too. -/
theorem finite_aut_restrict (hx' : Finite (Aut x)) : Finite (Aut (x.restrict h hx)) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rcases B.eq_empty_or_nonempty with rfl | hB
    · rwa [restrict_self]
    · rw [finite_aut_iff_of_empty, restrict_toSmoothNodalMap]
      exact x.finite_isotropy hB
  · exact (finite_aut_restrict_iff h hx hA).mpr hx'

/-! ### Isomorphic restrictions -/

variable (hx hy) in
/-- **Thickened maps with isomorphic restrictions differ by the groups of the forgotten data**:
if the restrictions to `A` of two `B`-thickened maps `x` and `y` are isomorphic, then for some
family `γ` of elements of the groups of the data of `B`, trivial at the data of `A`, `γ • x` is
isomorphic to `y`, by the same isomorphism of curves. At a datum `α` of `B \ A`, the isomorphism
of curves, read through `φ α` on both sides, is an arrow between fibres of the chart of `α`, which
is the action of an element `γ α` of its group (`CurveChart.exists_smul_fibreHomeomorph_eq`). -/
theorem exists_isIsomorphic_smul_of_isIsomorphic_restrict
    (hxy : IsIsomorphic (x.restrict h hx) (y.restrict h hy)) :
    ∃ γ : (α : B) → α.val.Γ, Finset.restrict₂ (π := fun α : Datum I M g n ↦ α.Γ) h γ = 1 ∧
      IsIsomorphic (γ • x) y := by
  obtain ⟨hp, he, f, hf⟩ := isIsomorphic_iff.mp hxy
  have key : ∀ α : B, ∃ δ : α.val.Γ, (α.val ∈ A → δ = 1) ∧ ∀ w, y.chartPoint α
      (DFunLike.coe (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking) f.hom w) =
        δ • x.chartPoint α w := by
    intro α
    by_cases hα : α.val ∈ A
    · refine ⟨1, fun _ ↦ rfl, fun w ↦ ?_⟩
      rw [one_smul]
      exact (chartPoint_restrict h y hy ⟨α, hα⟩ _).symm.trans
        ((hf ⟨α, hα⟩ w).trans (chartPoint_restrict h x hx ⟨α, hα⟩ w))
    · -- The isomorphism of curves, read through `φ α` on both sides, as an arrow of fibres.
      let φf : α.val.chart.fibre (x.b α) ⟶ α.val.chart.fibre (y.b α) :=
        ((x.φ α).symm.trans (markingIso (x := x) (y := y) f.hom
          (AuxiliaryMarkedCurve.val_comp_hom f) α)).trans (y.φ α)
      obtain ⟨δ, -, hδ⟩ := α.val.chart.exists_smul_fibreHomeomorph_eq φf
      refine ⟨δ, fun hα' ↦ absurd hα' hα, fun w ↦ ?_⟩
      rw [chartPoint_def, chartPoint_def, hδ, Iso.gluedCurveHomeomorph_mk, AuxiliaryIso.coe_toIso]
      simp only [φf, AuxiliaryIso.trans_apply, AuxiliaryIso.symm_apply_apply]
      exact congrArg (fun z ↦ (α.val.chart.fibreHomeomorph (y.b α) (Quotient.mk _ (y.φ α z)) :
        α.val.chart.X)) (congrFun (coe_markingIso (x := x) (y := y) _ _ α) w).symm
  choose γ hγA hγ using key
  -- `f` relates the restrictions, whose curves and maps are those of `x` and `y`, so it is also an
  -- arrow from `(γ • x).toElements`, whose curve and map are those of `x`, to `y.toElements`.
  refine ⟨γ, funext fun α ↦ by
    simpa only [Finset.restrict₂_def, Pi.one_apply] using hγA _ α.property,
    isIsomorphic_iff.mpr
      ⟨by rw [smul_p]; simpa only [restrict_p] using hp, funext fun α ↦ ?_, f, fun α w ↦ ?_⟩⟩
  · rw [smul_e]
    by_cases hα : α.val ∈ A
    · rw [hγA α hα, map_one, one_apply_eq_self]
      simpa only [restrict_e] using congrFun he ⟨α, hα⟩
    · rw [hx α hα, hy α hα, map_zero]
  · rw [chartPoint_smul]
    exact hγ α w

end ThickenedMap

end StableMap

end SymplecticGeometry

end
