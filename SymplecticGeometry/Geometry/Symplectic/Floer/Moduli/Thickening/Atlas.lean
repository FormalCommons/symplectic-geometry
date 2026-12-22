/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Restrict
public import TauCeti.Topology.ImplicitAtlas.Basic

/-!
# The Kuranishi and footprint maps of the thickened spaces of Floer trajectories

For a finite set `A` of indices of thickening data, the Kuranishi map
`SymplecticGeometry.Floer.thickenedModuli.kuranishi A α` of an index `α ∈ A` sends the class of a
stable `A`-thickened trajectory to its vector `e α` in the obstruction space
`SymplecticGeometry.Floer.thickenedModuli.obsSpace α`; an isomorphism keeps that vector
(`ThickenedTrajectory.KeepsThickening.e_eq`).

The action of `Γ_A = (α : A) → Equiv.Perm (Fin α.val.2.r)` on the `A`-thickened trajectories
(`ThickenedTrajectory.smul`) descends to a `MulAction` on the thickened space of `A`
(`SymplecticGeometry.Floer.thickenedModuli.smul_mk`), and `thickenedModuli.act` is this action as
a homomorphism to the permutations of the thickened space (`act_mk`); the topology of the thickened
spaces will make it a homomorphism to their homeomorphisms.

For `A ⊆ B`, the footprint map `SymplecticGeometry.Floer.thickenedModuli.footprintMap h`
([Pardon2016], Definition 9.2.4, in the setting of Definition 10.3.2) goes from the zero set
`TauCeti.kuranishiZeroSet` of the Kuranishi maps of the indices of `B \ A` to the thickened space
of `A`: it sends the class of a stable `B`-thickened trajectory `x` to the class of its
restriction `x.restrict h _` (`ThickenedTrajectory.restrict`), which is stable by
`ThickenedTrajectory.IsStable.restrict` (`footprintMap_mk`).

The maps have the types of the fields `kuranishi` and `footprintMap` of Tau Ceti's
`TauCeti.ImplicitAtlas.Core`, and the compatibilities below are stated as its fields of the same
names:

* `kuranishi_act`: the Kuranishi map of `α` intertwines the action with the representation
  `α.val.2.ρ` (`kuranishi_smul` for the action written `γ • c`);
* `footprintMap_act`: the footprint map of `A ⊆ B` is equivariant, `Γ_B` acting on the thickened
  space of `A` through `Finset.restrict₂` (`ThickenedTrajectory.restrict_smul`);
* `kuranishi_footprintMap`: the Kuranishi maps of the indices of `A` commute with the footprint
  map of `A ⊆ B`;
* `footprintMap_self`: the footprint map of `A ⊆ A` is the identity;
* `footprintMap_footprintMap`: the cocycle condition for `A ⊆ B ⊆ C`.

`range_footprintMap` describes the image of the footprint map of `A ⊆ B`: the classes of the
restrictions of the stable `B`-thickened trajectories whose vectors vanish at the indices of
`B \ A`; equivalently (`mk_mem_range_footprintMap_iff`), the classes of the `A`-thickened
trajectories to which such a restriction is isomorphic.

The construction follows `SymplecticGeometry.StableMap.kuranishi` and
`SymplecticGeometry.StableMap.footprintMap`, their counterparts for thickened stable maps, and the
proofs follow theirs; the action and its lemmas follow the `MulAction` instance of
`SymplecticGeometry.StableMap.thickened` (`SymplecticGeometry.StableMap.thickened.smul_mk`),
`SymplecticGeometry.StableMap.act`, `SymplecticGeometry.StableMap.kuranishi_act` and
`SymplecticGeometry.StableMap.footprintMap_act`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.4 and 10.3.2.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory HomotopyGroup TauCeti Set

namespace SymplecticGeometry

namespace Floer

namespace thickenedModuli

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
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A B C : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}

open ObjectProperty.IsoClasses

/-! ### The Kuranishi maps -/

/-- The obstruction space of an index `β` of the thickened spaces: the space `E` of the
thickening datum `β.2`, the codomain of the Kuranishi map of `β`. -/
abbrev obsSpace (β : Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰) : Type :=
  β.2.E

variable (A) in
/-- **The Kuranishi map** of an index `α` of `A` on the thickened space: the class of a stable
thickened trajectory goes to its vector `e α` of the obstruction space of the datum of `α`.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@4`), the Kuranishi
maps. -/
def kuranishi (α : A) : thickenedModuli σ p q h 𝔰 A → obsSpace α.val :=
  lift (fun x _ ↦ x.e α) fun _ _ _ _ f ↦ congrFun (ThickenedTrajectory.e_eq_of_hom f) α

@[simp]
theorem kuranishi_mk (α : A) (x : ThickenedTrajectory σ p q h 𝔰 A) (hx : x.IsStable) :
    kuranishi A α (mk x hx) = x.e α :=
  lift_mk _ _ x hx

/-- A point of the thickened space of `B` lies in the zero set of the Kuranishi maps of the
indices of `B \ A` exactly when the vectors of a representative at those indices vanish. -/
theorem mk_mem_kuranishiZeroSet_iff {x : ThickenedTrajectory σ p q h 𝔰 B} {hx : x.IsStable} :
    mk x hx ∈ kuranishiZeroSet (fun J α ↦ kuranishi J α) A B ↔
      ∀ α : B, α.val ∉ A → x.e α = 0 := by
  simp only [mem_kuranishiZeroSet, kuranishi_mk]

/-! ### The action of the symmetric groups -/

/-- **The action of `Γ_A` on the thickened space** of `A`: a family `γ` of permutations of the
extra marks of the data of `A` sends the class of a stable thickened trajectory `x` to the class
of `γ • x` (`smul_mk`). It is well defined since the action carries arrows to arrows
(`ThickenedTrajectory.smulHom`) and keeps stability (`ThickenedTrajectory.isStable_smul_iff`). -/
instance : SMul ((α : A) → Equiv.Perm (Fin α.val.2.r)) (thickenedModuli σ p q h 𝔰 A) where
  smul γ := lift (fun x hx ↦ mk (γ • x) ((ThickenedTrajectory.isStable_smul_iff γ x).2 hx))
    fun _ _ _ _ f ↦ mk_eq_mk_of_hom _ _ (ThickenedTrajectory.smulHom γ f)

@[simp]
theorem smul_mk (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) (x : ThickenedTrajectory σ p q h 𝔰 A)
    (hx : x.IsStable) :
    γ • mk x hx = mk (γ • x) ((ThickenedTrajectory.isStable_smul_iff γ x).2 hx) :=
  lift_mk _ _ x hx

/-- The action of `Γ_A` on the thickened space is a `MulAction`: its laws hold on classes,
through the arrows `ThickenedTrajectory.oneSmulHom` and `ThickenedTrajectory.mulSmulHom`. -/
instance : MulAction ((α : A) → Equiv.Perm (Fin α.val.2.r)) (thickenedModuli σ p q h 𝔰 A) where
  one_smul c := by
    induction c using ind with | h x hx => ?_
    rw [smul_mk]
    exact mk_eq_mk_of_hom _ _ (ThickenedTrajectory.oneSmulHom x)
  mul_smul γ δ c := by
    induction c using ind with | h x hx => ?_
    rw [smul_mk, smul_mk, smul_mk]
    exact mk_eq_mk_of_hom _ _ (ThickenedTrajectory.mulSmulHom γ δ x)

/-- **The action of `Γ_A` on the thickened space** of `A`, as a homomorphism to the group of
permutations of the thickened space: `act γ c = γ • c`. This is the datum `act` of
`TauCeti.ImplicitAtlas.Core`, without the topology of the thickened spaces.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@4`), the action on
the thickened spaces. -/
def act : ((α : A) → Equiv.Perm (Fin α.val.2.r)) →* Equiv.Perm (thickenedModuli σ p q h 𝔰 A) :=
  MulAction.toPermHom _ _

theorem act_def : act (σ := σ) (p := p) (q := q) (h := h) (A := A) = MulAction.toPermHom _ _ :=
  (rfl)

@[simp]
theorem act_apply (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) (c : thickenedModuli σ p q h 𝔰 A) :
    act γ c = γ • c := by
  rw [act_def, MulAction.toPermHom_apply, MulAction.toPerm_apply]

/-- The action sends the class of a stable thickened trajectory `x` to the class of `γ • x`. -/
theorem act_mk (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) (x : ThickenedTrajectory σ p q h 𝔰 A)
    (hx : x.IsStable) :
    act γ (mk x hx) = mk (γ • x) ((ThickenedTrajectory.isStable_smul_iff γ x).2 hx) := by
  rw [act_apply, smul_mk]

/-- **The Kuranishi maps are equivariant**: the Kuranishi map of an index `α` of `A` intertwines
the action of `γ` on the thickened space with the representation of `γ α` on the obstruction
space of `α`. `kuranishi_act` states it through `act`. -/
@[simp]
theorem kuranishi_smul (α : A) (γ : (α : A) → Equiv.Perm (Fin α.val.2.r))
    (c : thickenedModuli σ p q h 𝔰 A) :
    kuranishi A α (γ • c) = α.val.2.ρ (γ α) (kuranishi A α c) := by
  induction c using ind with | h x hx => ?_
  rw [smul_mk, kuranishi_mk, kuranishi_mk, ThickenedTrajectory.smul_e]

/-- The Kuranishi map of an index `α` of `A` intertwines `act γ` with the representation of `γ α`
on the obstruction space of `α` (`kuranishi_smul`). This is the form of the field
`TauCeti.ImplicitAtlas.Core.kuranishi_act`. -/
theorem kuranishi_act (α : A) (γ : (α : A) → Equiv.Perm (Fin α.val.2.r))
    (c : thickenedModuli σ p q h 𝔰 A) :
    kuranishi A α (act γ c) = α.val.2.ρ (γ α) (kuranishi A α c) := by
  rw [act_apply, kuranishi_smul]

/-! ### The footprint maps -/

/-- **The footprint map** of finite sets `A ⊆ B` of indices ([Pardon2016], Definition 9.2.4): on
the points of the thickened space of `B` at which the Kuranishi maps of the indices of `B \ A`
vanish, the class of a stable `B`-thickened trajectory goes to the class of its restriction to `A`
(`footprintMap_mk`). Its codomain is the whole thickened space of `A`, as in
`TauCeti.ImplicitAtlas.Core`; its image is described by `range_footprintMap`.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@4`), the footprint
maps. -/
def footprintMap (hAB : A ⊆ B) :
    kuranishiZeroSet (fun J α ↦ kuranishi J α) A B → thickenedModuli σ p q h 𝔰 A :=
  liftSubtype (fun x hx hc ↦ mk (x.restrict hAB (mk_mem_kuranishiZeroSet_iff.mp hc))
      (hx.restrict hAB (mk_mem_kuranishiZeroSet_iff.mp hc)))
    fun _ _ _ _ _ _ f ↦ mk_eq_mk_of_hom _ _ (ThickenedTrajectory.restrictHom hAB _ _ f)

/-- The footprint map sends the class of a thickened trajectory to the class of its
restriction. -/
@[simp]
theorem footprintMap_mk (hAB : A ⊆ B) (x : ThickenedTrajectory σ p q h 𝔰 B) (hx : x.IsStable)
    (hc : mk x hx ∈ kuranishiZeroSet (fun J α ↦ kuranishi J α) A B) :
    footprintMap hAB ⟨mk x hx, hc⟩ =
      mk (x.restrict hAB (mk_mem_kuranishiZeroSet_iff.mp hc))
        (hx.restrict hAB (mk_mem_kuranishiZeroSet_iff.mp hc)) :=
  liftSubtype_mk _ _ x hx hc

/-- **The Kuranishi maps commute with the footprint maps**: the Kuranishi map of an index of `A`
at the image of a point under the footprint map of `A ⊆ B` is the Kuranishi map of the same index
at that point. -/
@[simp]
theorem kuranishi_footprintMap (hAB : A ⊆ B)
    (c : kuranishiZeroSet (fun J α ↦ kuranishi J α) A B) (α : A) :
    kuranishi A α (footprintMap hAB c) = kuranishi B ⟨α, hAB α.property⟩ c.val := by
  obtain ⟨c, hc⟩ := c
  induction c using ind with | h x hx => ?_
  rw [footprintMap_mk, kuranishi_mk, kuranishi_mk, ThickenedTrajectory.restrict_e]

/-- **The footprint map of `A ⊆ A` is the identity.** -/
@[simp]
theorem footprintMap_self (A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰))
    (c : thickenedModuli σ p q h 𝔰 A) :
    footprintMap (subset_refl A) ⟨c, mem_kuranishiZeroSet_self _ c⟩ = c := by
  induction c using ind with | h x hx => ?_
  rw [footprintMap_mk, mk_eq_mk_iff, ThickenedTrajectory.restrict_self]
  exact ⟨𝟙 x⟩

/-- **The cocycle condition**: for `A ⊆ B ⊆ C`, the footprint map of `A ⊆ B` after that of
`B ⊆ C` is the footprint map of `A ⊆ C`, where both are defined. -/
theorem footprintMap_footprintMap (hAB : A ⊆ B) (hBC : B ⊆ C)
    (c : kuranishiZeroSet (fun J α ↦ kuranishi J α) B C)
    (hc : footprintMap hBC c ∈ kuranishiZeroSet (fun J α ↦ kuranishi J α) A B)
    (hc' : c.val ∈ kuranishiZeroSet (fun J α ↦ kuranishi J α) A C) :
    footprintMap hAB ⟨footprintMap hBC c, hc⟩ = footprintMap (hAB.trans hBC) ⟨c, hc'⟩ := by
  obtain ⟨c, hcC⟩ := c
  induction c using ind with | h x hx => ?_
  simp only [footprintMap_mk, ThickenedTrajectory.restrict_restrict]

/-- **The footprint maps are equivariant**: for `γ` in `Γ_B`, the footprint map of `A ⊆ B` sends
the image of a point under `γ` to the image of its value under the restriction of `γ` to `A`. This
is the form of the field `TauCeti.ImplicitAtlas.Core.footprintMap_act`. -/
theorem footprintMap_act (hAB : A ⊆ B) (γ : (α : B) → Equiv.Perm (Fin α.val.2.r))
    (c : kuranishiZeroSet (fun J α ↦ kuranishi J α) A B)
    (hc : act γ c.val ∈ kuranishiZeroSet (fun J α ↦ kuranishi J α) A B) :
    footprintMap hAB ⟨act γ c.val, hc⟩ =
      act (Finset.restrict₂ (π := fun α ↦ Equiv.Perm (Fin α.2.r)) hAB γ)
        (footprintMap hAB c) := by
  obtain ⟨c, hcB⟩ := c
  induction c using ind with | h x hx => ?_
  simp only [act_mk, footprintMap_mk]
  exact mk_eq_mk_of_hom _ _ (eqToHom (ThickenedTrajectory.restrict_smul hAB γ x _))

/-- **The image of the footprint map** of `A ⊆ B`: the classes of the restrictions to `A` of the
stable `B`-thickened trajectories whose vectors vanish at the indices of `B \ A`. -/
theorem range_footprintMap (hAB : A ⊆ B) :
    range (footprintMap (σ := σ) (p := p) (q := q) (h := h) hAB) =
      {c | ∃ (y : ThickenedTrajectory σ p q h 𝔰 B) (hy : y.IsStable)
        (hz : ∀ α : B, α.val ∉ A → y.e α = 0),
        mk (y.restrict hAB hz) (hy.restrict hAB hz) = c} := by
  ext c
  constructor
  · rintro ⟨⟨c', hc'⟩, rfl⟩
    induction c' using ind with | h y hy => ?_
    exact ⟨y, hy, mk_mem_kuranishiZeroSet_iff.mp hc', (footprintMap_mk hAB y hy hc').symm⟩
  · rintro ⟨y, hy, hz, rfl⟩
    exact ⟨⟨mk y hy, mk_mem_kuranishiZeroSet_iff.mpr hz⟩, footprintMap_mk hAB y hy _⟩

/-- **The class of an `A`-thickened trajectory is in the image of the footprint map** of `A ⊆ B`
exactly when some stable `B`-thickened trajectory whose vectors vanish at the indices of `B \ A`
has a restriction to `A` with an arrow to it. -/
theorem mk_mem_range_footprintMap_iff (hAB : A ⊆ B) {x : ThickenedTrajectory σ p q h 𝔰 A}
    {hx : x.IsStable} :
    mk x hx ∈ range (footprintMap hAB) ↔
      ∃ (y : ThickenedTrajectory σ p q h 𝔰 B) (_ : y.IsStable)
        (hz : ∀ α : B, α.val ∉ A → y.e α = 0), Nonempty (y.restrict hAB hz ⟶ x) := by
  simp only [range_footprintMap, mem_ofPred_eq, mk_eq_mk_iff]

end thickenedModuli

end Floer

end SymplecticGeometry

end
