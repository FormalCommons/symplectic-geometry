/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.GromovTopology
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Restrict
public import SymplecticGeometry.Topology.Homeomorph.SMul
public import TauCeti.Topology.ImplicitAtlas.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.Basic
import SymplecticGeometry.Topology.Sets.VietorisTopology

/-!
# The Kuranishi and footprint maps of the thickened spaces of Floer trajectories

For a finite set `A` of indices of thickening data, the Kuranishi map
`SymplecticGeometry.Floer.thickenedModuli.kuranishi A α` of an index `α ∈ A` sends the class of a
stable `A`-thickened trajectory to its vector `e α` in the obstruction space
`SymplecticGeometry.Floer.thickenedModuli.obsSpace α`; an isomorphism keeps that vector
(`ThickenedTrajectory.KeepsThickening.e_eq`).

The action of `Γ_A = (α : A) → Equiv.Perm (Fin α.val.2.r)` on the `A`-thickened trajectories
(`ThickenedTrajectory.smul`) descends to a `MulAction` on the thickened space of `A`
(`SymplecticGeometry.Floer.thickenedModuli.smul_mk`). For the Gromov topology of the thickened
spaces (`SymplecticGeometry.Floer.thickenedModuli.instTopologicalSpace`) it is an action by
homeomorphisms (a `ContinuousConstSMul` instance): forgetting the marks intertwines it with the
action on the classes of marked thickened trajectories (`forgetMarks_smul`), which acts on their
graphs by relabelling the extra marks and by the representations of the data
(`SymplecticGeometry.Floer.markedThickenedModuli.graph_smul`). So `thickenedModuli.act`, this
action as a homomorphism to the homeomorphisms of the thickened space (`act_mk`), has the type of
the field `act` of `TauCeti.ImplicitAtlas.Core`. The Kuranishi maps are continuous
(`continuous_kuranishi`): on the classes of marked thickened trajectories, the Kuranishi map of
`α` reads the vector `e α` off the graph.

For `A ⊆ B`, the footprint map `SymplecticGeometry.Floer.thickenedModuli.footprintMap h`
([Pardon2016], Definition 9.2.4, in the setting of Definition 10.3.2) goes from the zero set
`TauCeti.kuranishiZeroSet` of the Kuranishi maps of the indices of `B \ A` to the thickened space
of `A`: it sends the class of a stable `B`-thickened trajectory `x` to the class of its
restriction `x.restrict h _` (`ThickenedTrajectory.restrict`), which is stable by
`ThickenedTrajectory.IsStable.restrict` (`footprintMap_mk`).

The footprint maps are continuous (`continuous_footprintMap`), with the subspace topology on the
zero set. A marked thickened trajectory of `B` whose vectors vanish at the indices of `B \ A`
restricts to one of `A` (`SymplecticGeometry.Floer.MarkedThickenedTrajectory.restrict`), with
the same marks and the labels `pos` of the data of `A`; its graph is the image of the graph of the
first under the projection of the obstruction spaces of `B` onto those of `A`
(`MarkedThickenedTrajectory.graph_restrict`). So the restriction of the classes of marked
thickened trajectories over the zero set
(`SymplecticGeometry.Floer.markedThickenedModuli.restrict`) is continuous, and forgetting the
marks takes it to the footprint map (`markedThickenedModuli.forgetMarks_restrict`). The zero set
is closed, since the Kuranishi maps are continuous (`TauCeti.isClosed_kuranishiZeroSet`), so
continuity on it can be read on its preimages in the classes of marked thickened trajectories
(`SymplecticGeometry.Floer.continuous_thickenedModuli_subtype_iff`).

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
`SymplecticGeometry.StableMap.footprintMap_act`; the continuity of the action and of the Kuranishi
maps follows `SymplecticGeometry.StableMap.thickened.instContinuousConstSMul` and
`SymplecticGeometry.StableMap.continuous_kuranishi`, through the marked thickened trajectories in
place of the graph map of a thickened space; the continuity of the footprint maps follows
`SymplecticGeometry.StableMap.continuous_footprintMap` in reading the footprint map on graphs as
a projection of the obstruction spaces, through the marked thickened trajectories too.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.4 and 10.3.2.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory HomotopyGroup TauCeti Set

namespace SymplecticGeometry

namespace Floer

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

namespace thickenedModuli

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
def kuranishi (α : A) : thickenedModuli σ p q β h 𝔰 A → obsSpace α.val :=
  lift (fun x _ ↦ x.e α) fun _ _ _ _ f ↦ congrFun (ThickenedTrajectory.e_eq_of_hom f) α

@[simp]
theorem kuranishi_mk (α : A) (x : ThickenedTrajectory σ p q β h 𝔰 A) (hx : x.IsStable) :
    kuranishi A α (mk x hx) = x.e α :=
  lift_mk _ _ x hx

/-- A point of the thickened space of `B` lies in the zero set of the Kuranishi maps of the
indices of `B \ A` exactly when the vectors of a representative at those indices vanish. -/
theorem mk_mem_kuranishiZeroSet_iff {x : ThickenedTrajectory σ p q β h 𝔰 B} {hx : x.IsStable} :
    mk x hx ∈ kuranishiZeroSet (fun J α ↦ kuranishi (β := β) J α) A B ↔
      ∀ α : B, α.val ∉ A → x.e α = 0 := by
  simp only [mem_kuranishiZeroSet, kuranishi_mk]

/-! ### The action of the symmetric groups -/

/-- **The action of `Γ_A` on the thickened space** of `A`: a family `γ` of permutations of the
extra marks of the data of `A` sends the class of a stable thickened trajectory `x` to the class
of `γ • x` (`smul_mk`). It is the action `ObjectProperty.IsoClasses.mulAction` defined by the
action on thickened trajectories, which carries arrows to arrows
(`ThickenedTrajectory.smulHom`), keeps stability (`ThickenedTrajectory.isStable_smul_iff`) and
satisfies its laws up to the arrows `ThickenedTrajectory.oneSmulHom` and
`ThickenedTrajectory.mulSmulHom`. -/
instance : MulAction ((α : A) → Equiv.Perm (Fin α.val.2.r)) (thickenedModuli σ p q β h 𝔰 A) :=
  mulAction (fun γ x hx ↦ (ThickenedTrajectory.isStable_smul_iff γ x).2 hx)
    (fun γ _ _ f ↦ ThickenedTrajectory.smulHom γ f) ThickenedTrajectory.oneSmulHom
    ThickenedTrajectory.mulSmulHom

@[simp]
theorem smul_mk (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) (x : ThickenedTrajectory σ p q β h 𝔰 A)
    (hx : x.IsStable) :
    γ • mk x hx = mk (γ • x) ((ThickenedTrajectory.isStable_smul_iff γ x).2 hx) :=
  ObjectProperty.IsoClasses.smul_mk _ _ γ x hx

/-- Forgetting the marks intertwines the actions of `Γ_A` on the classes of marked thickened
trajectories and on the thickened space. -/
theorem forgetMarks_smul {r' : ℕ} (γ : (α : A) → Equiv.Perm (Fin α.val.2.r))
    (c : markedThickenedModuli σ p q β h 𝔰 A r') :
    forgetMarks r' (γ • c) = γ • forgetMarks r' c := by
  induction c using Groupoid.IsoClasses.ind with | h x => ?_
  rw [markedThickenedModuli.smul_mk, forgetMarks_mk, forgetMarks_mk, smul_mk]
  simp only [MarkedThickenedTrajectory.smul_toThickenedTrajectory]

/-- **`Γ_A` acts by homeomorphisms** on the thickened space, with the Gromov topology: forgetting
the marks intertwines the action with the action on the classes of marked thickened trajectories
(`forgetMarks_smul`), which is by homeomorphisms. -/
instance : ContinuousConstSMul ((α : A) → Equiv.Perm (Fin α.val.2.r))
    (thickenedModuli σ p q β h 𝔰 A) where
  continuous_const_smul γ := continuous_thickenedModuli_iff.2 fun r' ↦ by
    have hγ : (γ • ·) ∘ forgetMarks r' = forgetMarks (σ := σ) (p := p) (q := q) (β := β) (h := h)
        (A := A) r' ∘ (γ • ·) :=
      funext fun c ↦ (forgetMarks_smul γ c).symm
    rw [hγ]
    exact (continuous_forgetMarks r').comp (continuous_const_smul γ)

/-- **The action of `Γ_A` on the thickened space** of `A`, as a homomorphism to the group of
homeomorphisms of the thickened space: `act γ c = γ • c`. This is the form of the datum `act` of
`TauCeti.ImplicitAtlas.Core`.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@4`), the action on
the thickened spaces; *Gromov topology on the space of Floer trajectories* (`96N76`, `4YYDM@2`),
the continuity of the action. -/
def act : ((α : A) → Equiv.Perm (Fin α.val.2.r)) →*
    (thickenedModuli σ p q β h 𝔰 A ≃ₜ thickenedModuli σ p q β h 𝔰 A) :=
  Homeomorph.smulHom _ _

theorem act_def :
    act (σ := σ) (p := p) (q := q) (β := β) (h := h) (A := A) = Homeomorph.smulHom _ _ :=
  (rfl)

@[simp]
theorem act_apply (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) (c : thickenedModuli σ p q β h 𝔰 A) :
    act γ c = γ • c := by
  rw [act_def, Homeomorph.smulHom_apply, Homeomorph.smul_apply]

/-- The action sends the class of a stable thickened trajectory `x` to the class of `γ • x`. -/
theorem act_mk (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) (x : ThickenedTrajectory σ p q β h 𝔰 A)
    (hx : x.IsStable) :
    act γ (mk x hx) = mk (γ • x) ((ThickenedTrajectory.isStable_smul_iff γ x).2 hx) := by
  rw [act_apply, smul_mk]

/-- **The Kuranishi maps are equivariant**: the Kuranishi map of an index `α` of `A` intertwines
the action of `γ` on the thickened space with the representation of `γ α` on the obstruction
space of `α`. `kuranishi_act` states it through `act`. -/
@[simp]
theorem kuranishi_smul (α : A) (γ : (α : A) → Equiv.Perm (Fin α.val.2.r))
    (c : thickenedModuli σ p q β h 𝔰 A) :
    kuranishi A α (γ • c) = α.val.2.ρ (γ α) (kuranishi A α c) := by
  induction c using ind with | h x hx => ?_
  rw [smul_mk, kuranishi_mk, kuranishi_mk, ThickenedTrajectory.smul_e]

/-- The Kuranishi map of an index `α` of `A` intertwines `act γ` with the representation of `γ α`
on the obstruction space of `α` (`kuranishi_smul`). This is the form of the field
`TauCeti.ImplicitAtlas.Core.kuranishi_act`. -/
theorem kuranishi_act (α : A) (γ : (α : A) → Equiv.Perm (Fin α.val.2.r))
    (c : thickenedModuli σ p q β h 𝔰 A) :
    kuranishi A α (act γ c) = α.val.2.ρ (γ α) (kuranishi A α c) := by
  rw [act_apply, kuranishi_smul]

/-- The Kuranishi map of an index `α` of `A` at the class obtained by forgetting the marks of a
class of marked thickened trajectories is the coordinate `α` of the vectors of the obstruction
spaces of that class. -/
@[simp]
theorem kuranishi_forgetMarks (α : A) {r' : ℕ} (c : markedThickenedModuli σ p q β h 𝔰 A r') :
    kuranishi A α (forgetMarks r' c) = markedThickenedModuli.obsVector c α := by
  induction c using Groupoid.IsoClasses.ind with | h x => ?_
  rw [forgetMarks_mk, kuranishi_mk, markedThickenedModuli.obsVector_mk]

/-- **The graph of a class of marked thickened trajectories lies over its Kuranishi values**: the
coordinate `α` of the last component of every point of its graph is the Kuranishi map of `α` at
the class obtained by forgetting the marks (`kuranishi_forgetMarks`,
`markedThickenedModuli.snd_snd_eq_obsVector_of_mem_graph`). -/
theorem snd_snd_eq_kuranishi_of_mem_graph (α : A) {r' : ℕ}
    {c : markedThickenedModuli σ p q β h 𝔰 A r'} {z} (hz : z ∈ (markedThickenedModuli.graph c).2) :
    z.2.2 α = kuranishi A α (forgetMarks r' c) := by
  rw [kuranishi_forgetMarks, markedThickenedModuli.snd_snd_eq_obsVector_of_mem_graph hz]

/-- **The Kuranishi maps are continuous** for the Gromov topology: on the classes of marked
thickened trajectories, the Kuranishi map of `α` is the coordinate `α` of the last component of
every point of the graph (`snd_snd_eq_kuranishi_of_mem_graph`), and the graph depends
continuously on the class. This is the form of the field
`TauCeti.ImplicitAtlas.Core.continuous_kuranishi`.

Milestone: *Gromov topology on the space of Floer trajectories* (`96N76`, `4YYDM@2`), the
continuity of the Kuranishi maps. -/
@[fun_prop]
theorem continuous_kuranishi (α : A) :
    Continuous (kuranishi (σ := σ) (p := p) (q := q) (β := β) (h := h) A α) :=
  continuous_thickenedModuli_iff.2 fun _ ↦
    TopologicalSpace.NonemptyCompacts.continuous_of_forall_mem_eq
      (continuous_snd.comp markedThickenedModuli.continuous_graph)
      ((continuous_apply α).comp (continuous_snd.comp continuous_snd))
      fun _ _ hz ↦ snd_snd_eq_kuranishi_of_mem_graph α hz

/-! ### The footprint maps -/

/-- **The footprint map** of finite sets `A ⊆ B` of indices ([Pardon2016], Definition 9.2.4): on
the points of the thickened space of `B` at which the Kuranishi maps of the indices of `B \ A`
vanish, the class of a stable `B`-thickened trajectory goes to the class of its restriction to `A`
(`footprintMap_mk`). Its codomain is the whole thickened space of `A`, as in
`TauCeti.ImplicitAtlas.Core`; its image is described by `range_footprintMap`.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@4`), the footprint
maps. -/
def footprintMap (hAB : A ⊆ B) :
    kuranishiZeroSet (fun J α ↦ kuranishi (β := β) J α) A B → thickenedModuli σ p q β h 𝔰 A :=
  liftSubtype (fun x hx hc ↦ mk (x.restrict hAB (mk_mem_kuranishiZeroSet_iff.mp hc))
      (hx.restrict hAB (mk_mem_kuranishiZeroSet_iff.mp hc)))
    fun _ _ _ _ _ _ f ↦ mk_eq_mk_of_hom _ _ (ThickenedTrajectory.restrictHom hAB _ _ f)

/-- The footprint map sends the class of a thickened trajectory to the class of its
restriction. -/
@[simp]
theorem footprintMap_mk (hAB : A ⊆ B) (x : ThickenedTrajectory σ p q β h 𝔰 B) (hx : x.IsStable)
    (hc : mk x hx ∈ kuranishiZeroSet (fun J α ↦ kuranishi (β := β) J α) A B) :
    footprintMap hAB ⟨mk x hx, hc⟩ =
      mk (x.restrict hAB (mk_mem_kuranishiZeroSet_iff.mp hc))
        (hx.restrict hAB (mk_mem_kuranishiZeroSet_iff.mp hc)) :=
  liftSubtype_mk _ _ x hx hc

/-- **The Kuranishi maps commute with the footprint maps**: the Kuranishi map of an index of `A`
at the image of a point under the footprint map of `A ⊆ B` is the Kuranishi map of the same index
at that point. -/
@[simp]
theorem kuranishi_footprintMap (hAB : A ⊆ B)
    (c : kuranishiZeroSet (fun J α ↦ kuranishi (β := β) J α) A B) (α : A) :
    kuranishi A α (footprintMap hAB c) = kuranishi B ⟨α, hAB α.property⟩ c.val := by
  obtain ⟨c, hc⟩ := c
  induction c using ind with | h x hx => ?_
  rw [footprintMap_mk, kuranishi_mk, kuranishi_mk, ThickenedTrajectory.restrict_e]

/-- **The footprint map of `A ⊆ A` is the identity.** -/
@[simp]
theorem footprintMap_self (A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰))
    (c : thickenedModuli σ p q β h 𝔰 A) :
    footprintMap (subset_refl A) ⟨c, mem_kuranishiZeroSet_self _ c⟩ = c := by
  induction c using ind with | h x hx => ?_
  rw [footprintMap_mk, mk_eq_mk_iff, ThickenedTrajectory.restrict_self]
  exact ⟨𝟙 x⟩

/-- **The cocycle condition**: for `A ⊆ B ⊆ C`, the footprint map of `A ⊆ B` after that of
`B ⊆ C` is the footprint map of `A ⊆ C`, where both are defined. -/
theorem footprintMap_footprintMap (hAB : A ⊆ B) (hBC : B ⊆ C)
    (c : kuranishiZeroSet (fun J α ↦ kuranishi (β := β) J α) B C)
    (hc : footprintMap hBC c ∈ kuranishiZeroSet (fun J α ↦ kuranishi (β := β) J α) A B)
    (hc' : c.val ∈ kuranishiZeroSet (fun J α ↦ kuranishi (β := β) J α) A C) :
    footprintMap hAB ⟨footprintMap hBC c, hc⟩ = footprintMap (hAB.trans hBC) ⟨c, hc'⟩ := by
  obtain ⟨c, hcC⟩ := c
  induction c using ind with | h x hx => ?_
  simp only [footprintMap_mk, ThickenedTrajectory.restrict_restrict]

/-- **The footprint maps are equivariant**: for `γ` in `Γ_B`, the footprint map of `A ⊆ B` sends
the image of a point under `γ` to the image of its value under the restriction of `γ` to `A`. This
is the form of the field `TauCeti.ImplicitAtlas.Core.footprintMap_act`. -/
theorem footprintMap_act (hAB : A ⊆ B) (γ : (α : B) → Equiv.Perm (Fin α.val.2.r))
    (c : kuranishiZeroSet (fun J α ↦ kuranishi (β := β) J α) A B)
    (hc : act γ c.val ∈ kuranishiZeroSet (fun J α ↦ kuranishi (β := β) J α) A B) :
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
    range (footprintMap (σ := σ) (p := p) (q := q) (β := β) (h := h) hAB) =
      {c | ∃ (y : ThickenedTrajectory σ p q β h 𝔰 B) (hy : y.IsStable)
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
theorem mk_mem_range_footprintMap_iff (hAB : A ⊆ B) {x : ThickenedTrajectory σ p q β h 𝔰 A}
    {hx : x.IsStable} :
    mk x hx ∈ range (footprintMap hAB) ↔
      ∃ (y : ThickenedTrajectory σ p q β h 𝔰 B) (_ : y.IsStable)
        (hz : ∀ α : B, α.val ∉ A → y.e α = 0), Nonempty (y.restrict hAB hz ⟶ x) := by
  simp only [range_footprintMap, mem_ofPred_eq, mk_eq_mk_iff]

end thickenedModuli

/-! ### Restricting marked thickened trajectories -/

namespace MarkedThickenedTrajectory

variable {r' : ℕ}

/-- **The restriction of a marked thickened trajectory** to a subset `A` of its indices `B`, when
its vectors vanish at the indices of `B \ A`: the restriction of its thickened trajectory
(`ThickenedTrajectory.restrict`), which has the same domain, with the same marks, and the labels
`pos` of the extra marks of the data of `A`. -/
-- Reducible, as `toMarkedPreTrajectory` is, so that its thickened trajectory is seen to be
-- `x.toThickenedTrajectory.restrict hAB hx` in the types of the arrows of `restrictHom`.
abbrev restrict (hAB : A ⊆ B) (x : MarkedThickenedTrajectory σ p q β h 𝔰 B r')
    (hx : ∀ α : B, α.val ∉ A → x.e α = 0) : MarkedThickenedTrajectory σ p q β h 𝔰 A r' where
  toThickenedTrajectory := x.toThickenedTrajectory.restrict hAB hx
  isStable := x.isStable.restrict hAB hx
  marks := x.marks
  marks_point_inl := x.marks_point_inl
  isStable_markedDomain := x.isStable_markedDomain
  pos l := x.pos ⟨⟨l.1, hAB l.1.property⟩, l.2⟩
  marks_point_inr_pos α k := x.marks_point_inr_pos ⟨α, hAB α.property⟩ k

variable (hAB : A ⊆ B) (x : MarkedThickenedTrajectory σ p q β h 𝔰 B r')
  (hx : ∀ α : B, α.val ∉ A → x.e α = 0)

@[simp]
theorem restrict_toThickenedTrajectory :
    (x.restrict hAB hx).toThickenedTrajectory = x.toThickenedTrajectory.restrict hAB hx :=
  (rfl)

/-- The restriction keeps the marked pre-trajectory: the domain, its marks and the map. -/
@[simp]
theorem restrict_toMarkedPreTrajectory :
    (x.restrict hAB hx).toMarkedPreTrajectory = x.toMarkedPreTrajectory :=
  (rfl)

@[simp]
theorem restrict_pos (l : Σ α : A, Fin α.val.2.r) :
    (x.restrict hAB hx).pos l = x.pos ⟨⟨l.1, hAB l.1.property⟩, l.2⟩ :=
  (rfl)

/-- **The graph of the restriction** is the image of the graph of `x` under the projection
`Finset.restrict₂ hAB` of the product of the obstruction spaces of the data of `B` onto that of
the data of `A`. -/
theorem graph_restrict :
    (x.restrict hAB hx).graph =
      x.graph.map (Prod.map id (Prod.map id (Finset.restrict₂ (π := fun α ↦ α.2.E) hAB)))
        (continuous_id.prodMap
          (continuous_id.prodMap (Finset.continuous_restrict₂ (A := fun α ↦ α.2.E) hAB))) := by
  refine TopologicalSpace.NonemptyCompacts.ext ?_
  rw [TopologicalSpace.NonemptyCompacts.coe_map, coe_graph, coe_graph,
    restrict_toMarkedPreTrajectory, Set.image_image]
  refine Set.image_congr fun z _ ↦ ?_
  simp only [Prod.map_apply, id_eq, Prod.mk.injEq, true_and, Finset.restrict₂_def]
  exact funext fun α ↦ ThickenedTrajectory.restrict_e hAB x.toThickenedTrajectory hx α

variable {x} {y : MarkedThickenedTrajectory σ p q β h 𝔰 B r'}
  {hy : ∀ α : B, α.val ∉ A → y.e α = 0}

variable (hy) in
/-- An arrow `x ⟶ y` of marked thickened trajectories gives an arrow between their restrictions,
with the same arrow of pre-trajectories (`ThickenedTrajectory.restrictHom`). -/
def restrictHom (f : x ⟶ y) : x.restrict hAB hx ⟶ y.restrict hAB hy :=
  ⟨InducedCategory.homMk (ThickenedTrajectory.restrictHom hAB hx hy f.val.hom),
    mem_isoSubgroupoid_arrows_iff.2 (by
      rw [InducedCategory.homMk_hom, ThickenedTrajectory.val_hom_restrictHom]
      exact mem_isoSubgroupoid_arrows_iff.1 f.property)⟩

end MarkedThickenedTrajectory

namespace markedThickenedModuli

variable {r' : ℕ}

open Groupoid.IsoClasses

/-- The class of a marked thickened trajectory of `B` lies over the zero set of the Kuranishi
maps of the indices of `B \ A` exactly when its vectors at those indices vanish. -/
theorem mk_mem_preimage_kuranishiZeroSet_iff {x : MarkedThickenedTrajectory σ p q β h 𝔰 B r'} :
    mk x ∈ thickenedModuli.forgetMarks r' ⁻¹'
        kuranishiZeroSet (fun J α ↦ thickenedModuli.kuranishi (β := β) J α) A B ↔
      ∀ α : B, α.val ∉ A → x.e α = 0 := by
  rw [mem_preimage, thickenedModuli.forgetMarks_mk, thickenedModuli.mk_mem_kuranishiZeroSet_iff]

/-- **The restriction of the classes of marked thickened trajectories** to a subset `A` of the
indices `B`, over the zero set of the Kuranishi maps of the indices of `B \ A`: the class of `x`
goes to the class of its restriction (`restrict_mk`). Forgetting the marks takes it to the
footprint map (`forgetMarks_restrict`). -/
def restrict (hAB : A ⊆ B) (r' : ℕ) :
    (thickenedModuli.forgetMarks r' ⁻¹'
        kuranishiZeroSet (fun J α ↦ thickenedModuli.kuranishi (β := β) J α) A B) →
      markedThickenedModuli σ p q β h 𝔰 A r' :=
  liftSubtype (fun x hx ↦ mk (x.restrict hAB (mk_mem_preimage_kuranishiZeroSet_iff.1 hx)))
    fun _ _ _ _ f ↦ mk_eq_mk_of_hom (MarkedThickenedTrajectory.restrictHom hAB _ _ f)

@[simp]
theorem restrict_mk (hAB : A ⊆ B) (x : MarkedThickenedTrajectory σ p q β h 𝔰 B r')
    (hx : mk x ∈ thickenedModuli.forgetMarks r' ⁻¹'
        kuranishiZeroSet (fun J α ↦ thickenedModuli.kuranishi (β := β) J α) A B) :
    restrict hAB r' ⟨mk x, hx⟩ = mk (x.restrict hAB (mk_mem_preimage_kuranishiZeroSet_iff.1 hx)) :=
  liftSubtype_mk ..

/-- **Forgetting the marks of a restriction** is the footprint map of the class with its marks
forgotten. -/
theorem forgetMarks_restrict (hAB : A ⊆ B)
    (c : thickenedModuli.forgetMarks r' ⁻¹'
        kuranishiZeroSet (fun J α ↦ thickenedModuli.kuranishi (β := β) J α) A B) :
    thickenedModuli.forgetMarks r' (restrict hAB r' c) =
      thickenedModuli.footprintMap hAB (Set.restrictPreimage _ _ c) := by
  obtain ⟨c, hc⟩ := c
  induction c using ind with | h x => ?_
  have hc' := hc
  rw [mem_preimage, thickenedModuli.forgetMarks_mk] at hc'
  have : Set.restrictPreimage _ (thickenedModuli.forgetMarks r') ⟨mk x, hc⟩ =
      ⟨ObjectProperty.IsoClasses.mk x.toThickenedTrajectory x.isStable, hc'⟩ :=
    Subtype.ext (thickenedModuli.forgetMarks_mk x)
  rw [restrict_mk, thickenedModuli.forgetMarks_mk, this, thickenedModuli.footprintMap_mk]

/-- **The graph of a restriction**: its labels are those of the class at the extra marks of the
data of `A`, and its compact set is the image of that of the class under the projection
`Finset.restrict₂ hAB` of the product of the obstruction spaces
(`MarkedThickenedTrajectory.graph_restrict`). -/
theorem graph_restrict (hAB : A ⊆ B)
    (c : thickenedModuli.forgetMarks r' ⁻¹'
        kuranishiZeroSet (fun J α ↦ thickenedModuli.kuranishi (β := β) J α) A B) :
    graph (restrict hAB r' c) = ((fun l ↦ (graph c.val).1 ⟨⟨l.1, hAB l.1.property⟩, l.2⟩),
      (graph c.val).2.map (Prod.map id (Prod.map id (Finset.restrict₂ (π := fun α ↦ α.2.E) hAB)))
        (continuous_id.prodMap
          (continuous_id.prodMap (Finset.continuous_restrict₂ (A := fun α ↦ α.2.E) hAB)))) := by
  obtain ⟨c, hc⟩ := c
  induction c using ind with | h x => ?_
  rw [restrict_mk, graph_mk, graph_mk, MarkedThickenedTrajectory.graph_restrict]

/-- **The restriction of the classes of marked thickened trajectories is continuous**: through
the graph, it restricts the labels and moves the compact set by a continuous projection
(`graph_restrict`). -/
theorem continuous_restrict (hAB : A ⊆ B) (r' : ℕ) :
    Continuous (restrict (σ := σ) (p := p) (q := q) (β := β) (h := h) hAB r') := by
  refine isInducing_graph.continuous_iff.2 ?_
  simp only [Function.comp_def, graph_restrict]
  have hg := continuous_graph.comp (continuous_subtypeVal (p := (· ∈
    thickenedModuli.forgetMarks (σ := σ) (p := p) (q := q) (β := β) (h := h) r' ⁻¹'
      kuranishiZeroSet (fun J α ↦ thickenedModuli.kuranishi (β := β) J α) A B)))
  exact (continuous_pi fun l ↦ (continuous_apply _).comp (continuous_fst.comp hg)).prodMk
    ((continuous_id.prodMap (continuous_id.prodMap
      (Finset.continuous_restrict₂ (A := fun α ↦ α.2.E) hAB))).nonemptyCompacts_map.comp
        (continuous_snd.comp hg))

end markedThickenedModuli

namespace thickenedModuli

/-- **The footprint maps are continuous** for the Gromov topologies, on the zero set of the
Kuranishi maps of the indices of `B \ A` with the subspace topology. The zero set is closed,
since the Kuranishi maps are continuous (`TauCeti.isClosed_kuranishiZeroSet`), so it suffices to
check this on the classes of marked thickened trajectories over it
(`continuous_thickenedModuli_subtype_iff`), where the footprint map is the
restriction of the marks forgotten (`markedThickenedModuli.forgetMarks_restrict`), which is
continuous (`markedThickenedModuli.continuous_restrict`). This is the form of the field
`TauCeti.ImplicitAtlas.Core.continuous_footprintMap`.

Milestone: *Gromov topology on the space of Floer trajectories* (`96N76`, `4YYDM@2`), the
continuity of the footprint maps. -/
theorem continuous_footprintMap (hAB : A ⊆ B) :
    Continuous (footprintMap (σ := σ) (p := p) (q := q) (β := β) (h := h) hAB) := by
  refine (continuous_thickenedModuli_subtype_iff
    (TauCeti.isClosed_kuranishiZeroSet continuous_kuranishi)).2 fun r' ↦ ?_
  have hc : footprintMap (β := β) hAB ∘ Set.restrictPreimage _ (forgetMarks r') =
      forgetMarks r' ∘ markedThickenedModuli.restrict hAB r' :=
    funext fun c ↦ (markedThickenedModuli.forgetMarks_restrict hAB c).symm
  rw [hc]
  exact (continuous_forgetMarks r').comp (markedThickenedModuli.continuous_restrict hAB r')

end thickenedModuli

end Floer

end SymplecticGeometry

end
