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
vectors `e α` vanish at the indices of `B \ A` restricts to an `A`-thickened trajectory
`x.restrict hAB hx` (`SymplecticGeometry.Floer.ThickenedTrajectory.restrict`): it keeps the
pre-trajectory, and at each index of `A` the punctures, the marking, the vector, the point of the
base and the identification with the fibre of `x`. The perturbed equations still hold, since the
perturbation terms of the indices of `B \ A` vanish (`ThickeningDatum.cylinderPerturbation_zero`,
`ThickeningDatum.spherePerturbation_zero`). This is the map of thickened trajectories under
Pardon's footprint maps ([Pardon2016], Definitions 9.2.4 and 10.3.2).

* `ThickenedTrajectory.restrict_self` and `ThickenedTrajectory.restrict_restrict`: restricting to
  all the data is the identity, and restricting twice is restricting once; both are equalities.
* `ThickenedTrajectory.restrict_smul`: restriction commutes with the action of the symmetric
  groups (`ThickenedTrajectory.smul`), the group of `B` acting on the restriction through
  `Finset.restrict₂`; an equality too.
* `ThickenedTrajectory.restrictHom`: an isomorphism of thickened trajectories gives an
  isomorphism of their restrictions, with the same isomorphism of pre-trajectories
  (`ThickenedTrajectory.val_hom_restrictHom`); it is functorial and injective.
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
maps, and `ThickenedTrajectory.restrict_smul` follows
`SymplecticGeometry.StableMap.ThickenedMap.restrict_smul`.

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
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {harea : ∀ y a, area (hurewiczIntHom M y 1 a) =
    sphereIntegralHom y (SmoothForm.isSmoothForm_of_leInfty ω 1)
      ((SmoothForm.isClosed_def ω).1 hω.isClosed) a}
  {chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a}
  {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A B C : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}

/-- **The restriction of a thickened trajectory** to a subset `A` of its indices `B`, when its
vectors vanish at the indices of `B \ A`: the `A`-thickened trajectory with the pre-trajectory of
`x` and, at each index of `A`, the punctures `start` and `stop`, the marking, the vector, the
point of the base and the identification with the fibre of `x`. -/
-- Exposed, as `StableMap.ThickenedMap.restrict` is, so that the pre-trajectory of the restriction
-- is that of `x` in the types of its fields and arrows.
@[expose] def restrict (hAB : A ⊆ B) (x : ThickenedTrajectory σ p q β h 𝔰 B)
    (hx : ∀ α : B, α.val ∉ A → x.e α = 0) : ThickenedTrajectory σ p q β h 𝔰 A where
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
    simp only [hx α hαA, ThickeningDatum.cylinderPerturbation_zero]
  sphereOperatorOfTerms_eq_zero v hv z := by
    refine Eq.trans (TrajectoryDomain.sphereOperatorOfTerms_congr_sum _ σ _ _ hv z ?_)
      (x.sphereOperatorOfTerms_eq_zero v hv z)
    rw [← Finset.sum_coe_sort_of_subset hAB fun α hαA ↦ ?_]
    simp only [hx α hαA, ThickeningDatum.spherePerturbation_zero]

section Fields

variable (hAB : A ⊆ B) (x : ThickenedTrajectory σ p q β h 𝔰 B)
  (hx : ∀ α : B, α.val ∉ A → x.e α = 0)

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

/-- Restricting to all the data is the identity. -/
@[simp]
theorem restrict_self (x : ThickenedTrajectory σ p q β h 𝔰 A)
    (hx : ∀ α : A, α.val ∉ A → x.e α = 0) :
    x.restrict (subset_refl A) hx = x :=
  (rfl)

/-- Restricting twice is restricting once. -/
@[simp]
theorem restrict_restrict (hAB : A ⊆ B) (hBC : B ⊆ C) (x : ThickenedTrajectory σ p q β h 𝔰 C)
    (hx : ∀ α : C, α.val ∉ B → x.e α = 0)
    (hx' : ∀ α : B, α.val ∉ A → (x.restrict hBC hx).e α = 0) :
    (x.restrict hBC hx).restrict hAB hx' =
      x.restrict (hAB.trans hBC) fun α hα ↦ by
        by_cases hαB : α.val ∈ B
        · exact hx' ⟨α, hαB⟩ hα
        · exact hx α hαB :=
  (rfl)

/-- **Restriction commutes with the action**: the restriction to `A` of `γ • x` is the
restriction of `γ` to `A` acting on the restriction of `x`. -/
theorem restrict_smul (hAB : A ⊆ B) (γ : (α : B) → Equiv.Perm (Fin α.val.2.r))
    (x : ThickenedTrajectory σ p q β h 𝔰 B) (hx : ∀ α : B, α.val ∉ A → x.e α = 0) :
    (γ • x).restrict hAB (fun α hα ↦ by rw [smul_e, hx α hα, map_zero]) =
      Finset.restrict₂ (π := fun α ↦ Equiv.Perm (Fin α.2.r)) hAB γ • x.restrict hAB hx :=
  (rfl)

/-! ### Isomorphisms of restrictions -/

variable {hAB : A ⊆ B} {x y z : ThickenedTrajectory σ p q β h 𝔰 B}
  {hx : ∀ α : B, α.val ∉ A → x.e α = 0} {hy : ∀ α : B, α.val ∉ A → y.e α = 0}
  {hz : ∀ α : B, α.val ∉ A → z.e α = 0}

variable (hAB hx hy) in
/-- **An isomorphism of thickened trajectories restricts**: an isomorphism `x ⟶ y` gives an
isomorphism between their restrictions to `A`, with the same isomorphism of pre-trajectories. -/
def restrictHom (f : x ⟶ y) : x.restrict hAB hx ⟶ y.restrict hAB hy :=
  ⟨⟨(f : x.Iso y).val.hom⟩, mem_isoSubgroupoid_arrows_iff.2
    { val_start α := (Iso.keepsThickening f).val_start ⟨α, hAB α.property⟩
      val_stop α := (Iso.keepsThickening f).val_stop ⟨α, hAB α.property⟩
      e_eq α := (Iso.keepsThickening f).e_eq ⟨α, hAB α.property⟩
      domainIso_segmentIncl_marking_point_inr α :=
        (Iso.keepsThickening f).domainIso_segmentIncl_marking_point_inr ⟨α, hAB α.property⟩ }⟩

/-- The restriction of an isomorphism has the same isomorphism of pre-trajectories. -/
@[simp]
theorem val_hom_restrictHom (f : x ⟶ y) :
    (restrictHom hAB hx hy f).val.hom = (f : x.Iso y).val.hom :=
  (rfl)

@[simp]
theorem restrictHom_id (x : ThickenedTrajectory σ p q β h 𝔰 B)
    (hx : ∀ α : B, α.val ∉ A → x.e α = 0) :
    restrictHom hAB hx hx (𝟙 x) = 𝟙 (x.restrict hAB hx) :=
  InducedWideGroupoid.hom_ext (by
    rw [val_hom_restrictHom, InducedWideGroupoid.val_hom_id, InducedWideGroupoid.val_hom_id]
    -- The identity of `x.toPreTrajectory` is that of `(x.restrict hAB hx).toPreTrajectory`
    -- (`restrict_toPreTrajectory`); the pre-trajectory occurs in the type of the identity, so
    -- `restrict_toPreTrajectory` cannot rewrite it.
    rfl)

@[simp]
theorem restrictHom_comp (f : x ⟶ y) (f' : y ⟶ z) :
    restrictHom hAB hx hz (f ≫ f') = restrictHom hAB hx hy f ≫ restrictHom hAB hy hz f' :=
  InducedWideGroupoid.hom_ext (by
    rw [val_hom_restrictHom, InducedWideGroupoid.val_hom_comp, InducedWideGroupoid.val_hom_comp,
      val_hom_restrictHom, val_hom_restrictHom]
    -- The left composite is taken between the pre-trajectories of `x`, `y` and `z`, the right one
    -- between those of their restrictions; these are the same (`restrict_toPreTrajectory`), and
    -- occur in the types of the arrows, so `restrict_toPreTrajectory` cannot rewrite them.
    rfl)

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
    (hx : ∀ α : B, α.val ∉ A → x.e α = 0) (hst : x.IsStable) :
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
    (hx : ∀ α : B, α.val ∉ A → x.e α = 0) : (x.restrict hAB hx).IsStable ↔ x.IsStable := by
  refine ⟨fun hst ↦ ?_, IsStable.restrict hAB hx⟩
  rw [isStable_iff_finite_iso] at hst ⊢
  exact Finite.of_injective _ (restrictHom_injective (hAB := hAB) (hx := hx) (hy := hx))

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
