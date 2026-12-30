/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Action
import SymplecticGeometry.Algebra.BigOperators.Subset
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Stability

/-!
# Restricting a thickened trajectory to a subset of its data

For finite sets `A ⊆ B` of indices of thickening data, a `B`-thickened Floer trajectory `x` whose
vectors `e α` vanish at the indices of `B \ A` (`ThickenedTrajectory.VanishesOff A x`) restricts
to an `A`-thickened trajectory `x.restrict hAB hx`
(`SymplecticGeometry.Floer.ThickenedTrajectory.restrict`): it keeps the pre-trajectory, and at
each index of `A` the punctures, the marking, the vector, the point of the base and the
identification with the fibre of `x`. The perturbed equations still hold, since the
perturbation terms of the indices of `B \ A` vanish (`ThickeningDatum.cylinderPerturbation_zero`,
`ThickeningDatum.spherePerturbation_zero`). This is the map of thickened trajectories under
Pardon's footprint maps ([Pardon2016], Definitions 9.2.4 and 10.3.2).

* `ThickenedTrajectory.VanishesOff A x`: the vectors of `x` vanish at the indices of `B \ A`. It
  holds for larger sets of indices (`VanishesOff.mono`), is kept by the action of the symmetric
  groups (`VanishesOff.smul`), and passes from a restriction to `x` (`VanishesOff.of_restrict`).

* `ThickenedTrajectory.restrict_self` and `ThickenedTrajectory.restrict_restrict`: restricting to
  all the data is the identity, and restricting twice is restricting once; both are equalities.
* `ThickenedTrajectory.restrict_smul`: restriction commutes with the action of the symmetric
  groups (`ThickenedTrajectory.smul`), the group of `B` acting on the restriction through
  `Finset.restrict₂`; an equality too.
* `ThickenedTrajectory.restrictFunctor`: restriction is a functor on the full subcategory of the
  thickened trajectories whose vectors vanish at the indices of `B \ A`
  (`ThickenedTrajectory.VanishesOff`), built by `ThickenedTrajectory.keepPreTrajectoryFunctor`
  since it keeps the pre-trajectory (`ThickenedTrajectory.keepsPreTrajectory_restrict`). Its value
  `ThickenedTrajectory.restrictHom` on an isomorphism of thickened trajectories is the isomorphism
  of their restrictions with the same isomorphism of pre-trajectories
  (`ThickenedTrajectory.val_hom_restrictHom`); it is injective.
* `ThickenedTrajectory.IsStable.restrict`: the restriction of a stable thickened trajectory is
  stable. It has the same pre-trajectory as `x`, so the same trivial components, and on `x`
  each of them carries three or more special points
  (`ThickenedTrajectory.IsStable.two_lt_encard_specialPoints`), which suffices
  (`ThickenedTrajectory.isStable_of_forall_two_lt_encard_specialPoints`). The argument of the
  stable-map counterpart, `SymplecticGeometry.StableMap.ThickenedMap.finite_aut_restrict`, does
  not carry over, since the identification `φ α` of a datum sees only the segment of `α`.
* `ThickenedTrajectory.isStable_restrict_iff`: conversely, `x` is stable when its restriction is,
  since `restrictHom` is injective; so the restriction is stable exactly when `x` is.

The construction follows `SymplecticGeometry.StableMap.ThickenedMap.restrict` and
`SymplecticGeometry.StableMap.ThickenedMap.restrictHom`, its counterpart for thickened stable
maps, `ThickenedTrajectory.restrict_smul` follows
`SymplecticGeometry.StableMap.ThickenedMap.restrict_smul`, and the lemmas on
`ThickenedTrajectory.VanishesOff` follow those on
`SymplecticGeometry.StableMap.ThickenedMap.VanishesOff`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.4 and 10.3.2.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory HomotopyGroup TauCeti

namespace SymplecticGeometry

namespace Floer

namespace ThickenedTrajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}
  {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A B C : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}

variable (A) in
/-- The `B`-thickened trajectories whose vectors vanish at the indices of `B \ A`: those that
restrict to `A`. -/
def VanishesOff : ObjectProperty (ThickenedTrajectory σ p q β h 𝔰 B) :=
  fun x ↦ ∀ α : B, α.val ∉ A → x.e α = 0

theorem vanishesOff_iff {x : ThickenedTrajectory σ p q β h 𝔰 B} :
    VanishesOff A x ↔ ∀ α : B, α.val ∉ A → x.e α = 0 :=
  Iff.rfl

/-- Vanishing off `A` implies vanishing off any larger set of indices. -/
theorem VanishesOff.mono {A' : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
    (hAA' : A ⊆ A') {x : ThickenedTrajectory σ p q β h 𝔰 B} (hx : VanishesOff A x) :
    VanishesOff A' x :=
  vanishesOff_iff.mpr fun α hα ↦ vanishesOff_iff.mp hx α fun hαA ↦ hα (hAA' hαA)

/-- The action of the symmetric groups keeps the vectors that vanish off `A`, since the
representations are linear. -/
theorem VanishesOff.smul (γ : (α : B) → Equiv.Perm (Fin α.val.2.r))
    {x : ThickenedTrajectory σ p q β h 𝔰 B} (hx : VanishesOff A x) : VanishesOff A (γ • x) :=
  vanishesOff_iff.mpr fun α hα ↦ by rw [smul_e, vanishesOff_iff.mp hx α hα, map_zero]

/-- **The restriction of a thickened trajectory** to a subset `A` of its indices `B`, when its
vectors vanish at the indices of `B \ A`: the `A`-thickened trajectory with the pre-trajectory of
`x` and, at each index of `A`, the punctures `start` and `stop`, the marking, the vector, the
point of the base and the identification with the fibre of `x`. -/
-- Exposed, as `StableMap.ThickenedMap.restrict` is, so that the pre-trajectory of the restriction
-- is that of `x` in the types of its fields and arrows.
@[expose] def restrict (hAB : A ⊆ B) (x : ThickenedTrajectory σ p q β h 𝔰 B)
    (hx : VanishesOff A x) : ThickenedTrajectory σ p q β h 𝔰 A where
  toPreTrajectory := x.toPreTrajectory
  isBrokenAtLeast := x.isBrokenAtLeast
  start α := x.start ⟨α, hAB α.property⟩
  stop α := x.stop ⟨α, hAB α.property⟩
  start_lt_stop α := x.start_lt_stop ⟨α, hAB α.property⟩
  orbit_start α := x.orbit_start ⟨α, hAB α.property⟩
  orbit_stop α := x.orbit_stop ⟨α, hAB α.property⟩
  marking α := x.marking ⟨α, hAB α.property⟩
  marking_point_inl α := x.marking_point_inl ⟨α, hAB α.property⟩
  isTransverse_cylinder α := x.isTransverse_cylinder ⟨α, hAB α.property⟩
  isTransverse_sphere α := x.isTransverse_sphere ⟨α, hAB α.property⟩
  mem_divisor_iff α := x.mem_divisor_iff ⟨α, hAB α.property⟩
  disjoint_closure_essBoundary α := x.disjoint_closure_essBoundary ⟨α, hAB α.property⟩
  e α := x.e ⟨α, hAB α.property⟩
  b α := x.b ⟨α, hAB α.property⟩
  φ α := x.φ ⟨α, hAB α.property⟩
  perm_φ_eq_one α := x.perm_φ_eq_one ⟨α, hAB α.property⟩
  cylinderOperatorOfTerms_eq_zero i z := by
    refine Eq.trans (TrajectoryDomain.cylinderOperatorOfTerms_congr_sum _ σ _ _ i z ?_)
      (x.cylinderOperatorOfTerms_eq_zero i z)
    rw [← Finset.sum_coe_sort_of_subset hAB fun α hαA ↦ ?_]
    simp only [vanishesOff_iff.mp hx α hαA, ThickeningDatum.cylinderPerturbation_zero]
  sphereOperatorOfTerms_eq_zero v hv z := by
    refine Eq.trans (TrajectoryDomain.sphereOperatorOfTerms_congr_sum _ σ _ _ hv z ?_)
      (x.sphereOperatorOfTerms_eq_zero v hv z)
    rw [← Finset.sum_coe_sort_of_subset hAB fun α hαA ↦ ?_]
    simp only [vanishesOff_iff.mp hx α hαA, ThickeningDatum.spherePerturbation_zero]

section Fields

variable (hAB : A ⊆ B) (x : ThickenedTrajectory σ p q β h 𝔰 B)
  (hx : VanishesOff A x)

@[simp]
theorem restrict_toPreTrajectory : (x.restrict hAB hx).toPreTrajectory = x.toPreTrajectory :=
  (rfl)

@[simp]
theorem restrict_start (α : A) : (x.restrict hAB hx).start α = x.start ⟨α, hAB α.property⟩ :=
  (rfl)

@[simp]
theorem restrict_stop (α : A) : (x.restrict hAB hx).stop α = x.stop ⟨α, hAB α.property⟩ :=
  (rfl)

@[simp]
theorem restrict_marking (α : A) :
    (x.restrict hAB hx).marking α = x.marking ⟨α, hAB α.property⟩ :=
  (rfl)

@[simp]
theorem restrict_e (α : A) : (x.restrict hAB hx).e α = x.e ⟨α, hAB α.property⟩ :=
  (rfl)

@[simp]
theorem restrict_b (α : A) : (x.restrict hAB hx).b α = x.b ⟨α, hAB α.property⟩ :=
  (rfl)

@[simp]
theorem restrict_φ (α : A) : (x.restrict hAB hx).φ α = x.φ ⟨α, hAB α.property⟩ :=
  (rfl)

end Fields

/-- If `x` vanishes off `B` and its restriction to `B` vanishes off `A`, then `x` vanishes off
`A`. -/
theorem VanishesOff.of_restrict {hBC : B ⊆ C} {x : ThickenedTrajectory σ p q β h 𝔰 C}
    (hx : VanishesOff B x) (hx' : VanishesOff A (x.restrict hBC hx)) : VanishesOff A x :=
  vanishesOff_iff.mpr fun α hα ↦ by
    by_cases hαB : α.val ∈ B
    · exact vanishesOff_iff.mp hx' ⟨α, hαB⟩ hα
    · exact vanishesOff_iff.mp hx α hαB

/-- Restricting to all the data is the identity. -/
@[simp]
theorem restrict_self (x : ThickenedTrajectory σ p q β h 𝔰 A)
    (hx : VanishesOff A x) :
    x.restrict (subset_refl A) hx = x :=
  (rfl)

/-- Restricting twice is restricting once. -/
@[simp]
theorem restrict_restrict (hAB : A ⊆ B) (hBC : B ⊆ C) (x : ThickenedTrajectory σ p q β h 𝔰 C)
    (hx : VanishesOff B x) (hx' : VanishesOff A (x.restrict hBC hx)) :
    (x.restrict hBC hx).restrict hAB hx' =
      x.restrict (hAB.trans hBC) (hx.of_restrict hx') :=
  (rfl)

/-- **Restriction commutes with the action**: the restriction to `A` of `γ • x` is the
restriction of `γ` to `A` acting on the restriction of `x`. -/
theorem restrict_smul (hAB : A ⊆ B) (γ : (α : B) → Equiv.Perm (Fin α.val.2.r))
    (x : ThickenedTrajectory σ p q β h 𝔰 B) (hx : VanishesOff A x) :
    (γ • x).restrict hAB (hx.smul γ) =
      Finset.restrict₂ (π := fun α ↦ Equiv.Perm (Fin α.2.r)) hAB γ • x.restrict hAB hx :=
  (rfl)

/-! ### Isomorphisms of restrictions -/

variable {hAB : A ⊆ B} {x y z : ThickenedTrajectory σ p q β h 𝔰 B}
  {hx : VanishesOff A x} {hy : VanishesOff A y} {hz : VanishesOff A z}

variable (hAB) in
/-- Read through restriction, which keeps the pre-trajectory, the isomorphism of pre-trajectories
of an arrow `f : X ⟶ Y` of the full subcategory of trajectories whose vectors vanish at the
indices of `B \ A` is that of `f`. -/
@[simp]
theorem keepPreTrajectoryHom_restrict
    {X Y : (VanishesOff (σ := σ) (p := p) (q := q) (β := β) (h := h) (B := B) A).FullSubcategory}
    (hG : ∀ W : (VanishesOff (σ := σ) (p := p) (q := q) (β := β) (h := h) A).FullSubcategory,
      (W.obj.restrict hAB W.property).toPreTrajectory =
        ((VanishesOff A).ι.obj W).toPreTrajectory)
    (f : X ⟶ Y) :
    keepPreTrajectoryHom (Φ := (VanishesOff A).ι) hG f = (f.hom : X.obj.Iso Y.obj).val.hom := by
  rw [keepPreTrajectoryHom_def, ObjectProperty.ι_map]
  -- `eqToHom_refl` applies only up to unfolding `restrict`, whose pre-trajectory is that of
  -- `X.obj`.
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

variable (hAB) in
/-- **Restriction keeps the pre-trajectory**: on the full subcategory of the thickened
trajectories whose vectors vanish at the indices of `B \ A`, the isomorphism of pre-trajectories
of an arrow keeps the thickening data of the restrictions. -/
theorem keepsPreTrajectory_restrict :
    KeepsPreTrajectory (VanishesOff (σ := σ) (p := p) (q := q) (β := β) (h := h) A).ι
      fun x ↦ x.obj.restrict hAB x.property where
  toPreTrajectory_eq x := restrict_toPreTrajectory ..
  keepsThickening {x y} f := by
    rw [keepPreTrajectoryHom_restrict]
    have hf := Iso.keepsThickening f.hom
    exact
      { val_start α := hf.val_start ⟨α, hAB α.property⟩
        val_stop α := hf.val_stop ⟨α, hAB α.property⟩
        e_eq α := hf.e_eq ⟨α, hAB α.property⟩
        domainIso_segmentIncl_marking_point_inr α :=
          hf.domainIso_segmentIncl_marking_point_inr ⟨α, hAB α.property⟩ }

variable (hAB) in
/-- **Restriction as a functor** (`keepPreTrajectoryFunctor`), from the full subcategory of the
`B`-thickened trajectories whose vectors vanish at the indices of `B \ A` to the `A`-thickened
trajectories: it sends `x` to its restriction and keeps the isomorphisms of pre-trajectories. -/
@[expose, reducible] def restrictFunctor :
    (VanishesOff (σ := σ) (p := p) (q := q) (β := β) (h := h) (B := B) A).FullSubcategory ⥤
      ThickenedTrajectory σ p q β h 𝔰 A :=
  keepPreTrajectoryFunctor (keepsPreTrajectory_restrict hAB)

variable (hAB hx hy) in
/-- **An isomorphism of thickened trajectories restricts**: an isomorphism `x ⟶ y` gives an
isomorphism between their restrictions to `A`, with the same isomorphism of pre-trajectories
(`restrictFunctor`). -/
def restrictHom (f : x ⟶ y) : x.restrict hAB hx ⟶ y.restrict hAB hy :=
  (restrictFunctor hAB).map (X := ⟨x, hx⟩) (Y := ⟨y, hy⟩) (ObjectProperty.homMk f)

/-- The value of `restrictFunctor` on an arrow of the full subcategory is the restriction of the
isomorphism. -/
@[simp]
theorem restrictFunctor_map
    {X Y : (VanishesOff (σ := σ) (p := p) (q := q) (β := β) (h := h) (B := B) A).FullSubcategory}
    (f : X ⟶ Y) : (restrictFunctor hAB).map f = restrictHom hAB X.property Y.property f.hom :=
  (rfl)

/-- The restriction of an isomorphism has the same isomorphism of pre-trajectories. -/
@[simp]
theorem val_hom_restrictHom (f : x ⟶ y) :
    (restrictHom hAB hx hy f).val.hom = (f : x.Iso y).val.hom := by
  rw [restrictHom, val_hom_keepPreTrajectoryFunctor_map, keepPreTrajectoryHom_restrict,
    ObjectProperty.homMk_hom]

/-- The restriction of the identity of `x` is the identity of its restriction
(`restrictFunctor` keeps identities). -/
@[simp]
theorem restrictHom_id (x : ThickenedTrajectory σ p q β h 𝔰 B)
    (hx : VanishesOff A x) :
    restrictHom hAB hx hx (𝟙 x) = 𝟙 (x.restrict hAB hx) :=
  (restrictFunctor hAB).map_id ⟨x, hx⟩

/-- The restriction of a composite is the composite of the restrictions (`restrictFunctor` keeps
composites). -/
@[simp]
theorem restrictHom_comp (f : x ⟶ y) (f' : y ⟶ z) :
    restrictHom hAB hx hz (f ≫ f') = restrictHom hAB hx hy f ≫ restrictHom hAB hy hz f' :=
  (restrictFunctor hAB).map_comp (X := ⟨x, hx⟩) (Y := ⟨y, hy⟩) (Z := ⟨z, hz⟩)
    (ObjectProperty.homMk f) (ObjectProperty.homMk f')

/-- An isomorphism of thickened trajectories is determined by its restriction. -/
theorem restrictHom_injective :
    Function.Injective (restrictHom (x := x) (y := y) hAB hx hy) :=
  fun f f' hff' ↦ InducedWideGroupoid.hom_ext <| by
    rw [← val_hom_restrictHom (hAB := hAB) (hx := hx) (hy := hy) f,
      ← val_hom_restrictHom (hAB := hAB) (hx := hx) (hy := hy) f', hff']

/-! ### Stability of restrictions -/

/-- **The restriction of a stable thickened trajectory is stable.** If a `B`-thickened trajectory
`x` whose vectors vanish at the indices of `B \ A` has finitely many automorphisms, so does its
restriction to `A`. -/
theorem IsStable.restrict (hAB : A ⊆ B) {x : ThickenedTrajectory σ p q β h 𝔰 B}
    (hx : VanishesOff A x) (hst : x.IsStable) :
    (x.restrict hAB hx).IsStable :=
  -- The restriction has the pre-trajectory of `x` (`restrict_toPreTrajectory`), so its trivial
  -- components are those of `x`.
  (x.restrict hAB hx).isStable_of_forall_two_lt_encard_specialPoints fun _ _ hv ↦
    IsStable.two_lt_encard_specialPoints x hst hv

/-- **A thickened trajectory is stable exactly when its restriction is.** For a `B`-thickened
trajectory `x` whose vectors vanish at the indices of `B \ A`, the restriction to `A` is stable if
and only if `x` is. The restriction of isomorphisms (`restrictHom`) is injective, which gives the
converse of `IsStable.restrict`. -/
theorem isStable_restrict_iff (hAB : A ⊆ B) {x : ThickenedTrajectory σ p q β h 𝔰 B}
    (hx : VanishesOff A x) : (x.restrict hAB hx).IsStable ↔ x.IsStable := by
  refine ⟨fun hst ↦ ?_, IsStable.restrict hAB hx⟩
  rw [isStable_iff_finite_iso] at hst ⊢
  exact Finite.of_injective _ (restrictHom_injective (hAB := hAB) (hx := hx) (hy := hx))

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
