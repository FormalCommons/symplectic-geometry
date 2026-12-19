/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Torsor.Induced
public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.Spherical
public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit
public import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# Disc classes and capped orbits, and the action functional

The generators of the Floer complex of a closed symplectic manifold `M` are the contractible
one-periodic orbits `x` of the Hamiltonian vector field, each with a class of discs bounding it,
on which the group `π` of spherical classes of `H₂(M; ℤ)` acts freely and transitively. Tau
Ceti's `TauCeti.Floer.CappedOrbit` divides the discs by the spheres of zero area and zero first
Chern number, a quotient of these classes; this file builds the classes with the whole group `π`.

* **Disc classes.** For a contractible orbit `x`, `SymplecticGeometry.Floer.DiscClass x` is the
  torsor induced from the raw caps `TauCeti.Floer.RawCap (orbitLoop x)`, a torsor under
  `π₂(M, x 0)`, along the Hurewicz map into the spherical classes `TauCeti.sphericalClasses M 1`
  (`SymplecticGeometry.hurewiczSphericalHom`): pairs `(D, h)` of a raw cap and a spherical
  class, modulo `(a +ᵥ D, h - [a]) ∼ (D, h)` for `a ∈ π₂(M, x 0)`. The pair stands for the disc
  class `D - h`: gluing a sphere `a` at the centre of a raw cap subtracts its class, as Tau Ceti's
  `TauCeti.Floer.SphericalCapClass.action_vadd` shows for the action. A spherical class `h` acts
  by `h +ᵥ ⟦(D, h')⟧ = ⟦(D, h' + h)⟧` (`SymplecticGeometry.InducedAddTorsor.vadd_mk`), the
  recapping `x̄ ↦ x̄ - h`. No connectedness of `M` is needed.
* **Comparison with Tau Ceti's cap classes.** On a path-connected `M`,
  `SymplecticGeometry.Floer.DiscClass.toOrbitCapClass` sends `⟦(D, h)⟧` to the translate of the
  cap class of `D` by minus the class of `h` in the period group, for Tau Ceti's recapping of
  `TauCeti.Floer.OrbitCapClass`, which carries the opposite sign to that of
  `TauCeti.Floer.SphericalCapClass` (`TauCeti.Floer.OrbitCapClass.toSphericalCapClass_vadd`).
* **Capped orbits.** `SymplecticGeometry.Floer.DiscCappedOrbit ω H` is the type of pairs of a
  contractible one-periodic orbit of `X_{H_t} = ω.hamiltonianVectorField (-H_t)`
  (so that `ι(X_{H_t}) ω = -dH_t` for a nondegenerate `ω`), and a disc class of it. The spherical
  classes act on the second component, freely.
* **The action.** `SymplecticGeometry.Floer.DiscCappedOrbit.action` sends `⟨x, ⟦(D, h)⟧⟩` to
  minus Tau Ceti's action `TauCeti.Floer.RawCap.action` of `D` for the Hamiltonian `-H`, plus
  the area of `h`. Tau Ceti's recapping law `TauCeti.Floer.RawCap.action_vadd`, which needs no
  connectedness, makes this well defined, and the area term gives the recapping law
  `a(h +ᵥ p) = a(p) + area(h)`. On the class of a smooth cap the action is
  `∫₀¹ H_t(x(t)) dt - ∫ x̄^* σ` for the closed two-form `σ`, minus Tau Ceti's capped action for
  `-H`.

## Main definitions

* `SymplecticGeometry.Floer.DiscClass`: the disc classes of a contractible orbit, a torsor under
  the spherical classes.
* `SymplecticGeometry.Floer.DiscClass.mk`: the disc class of a raw cap.
* `SymplecticGeometry.Floer.DiscClass.toOrbitCapClass`: the map to Tau Ceti's cap classes.
* `SymplecticGeometry.Floer.DiscCappedOrbit`: the capped orbits with the action of the spherical
  classes.
* `SymplecticGeometry.Floer.DiscCappedOrbit.action`: the action of a capped orbit.

## Main results

* `SymplecticGeometry.Floer.sphericalCapClass_mk_vadd`: gluing a sphere to a raw cap translates its
  cap class by the class of its Hurewicz image in the period group.
* `SymplecticGeometry.Floer.DiscClass.mk_vadd`: gluing a sphere to a raw cap translates its disc
  class by the Hurewicz class of the sphere.
* `SymplecticGeometry.Floer.DiscClass.exists_vadd_mk`: every disc class is a translate of the class
  of a raw cap.
* `SymplecticGeometry.Floer.DiscClass.toOrbitCapClass_vadd`: the comparison turns the translation
  by `h` into Tau Ceti's translation by minus the class of `h`.
* `SymplecticGeometry.Floer.DiscCappedOrbit.vadd_eq_self_iff`: the action of the spherical classes
  on capped orbits is free.
* `SymplecticGeometry.Floer.DiscCappedOrbit.orbitRel_iff`: two capped orbits lie in one orbit of
  the spherical classes exactly when their orbits agree.
* `SymplecticGeometry.Floer.DiscCappedOrbit.finite_quotient`: on a compact manifold, a
  nondegenerate Hamiltonian has finitely many capped orbits up to the action of the spherical
  classes, by Tau Ceti's
  `SmoothTwoForm.IsNondegenerate.finite_contractiblePeriodicSolutions_hamiltonianVectorField`
  applied to `-H`.
* `SymplecticGeometry.Floer.DiscCappedOrbit.action_vadd`: translating the disc class of a capped
  orbit by `h` raises its action by the area of `h`.
* `SymplecticGeometry.Floer.DiscCappedOrbit.action_mk_disc`: the action on the class of a smooth
  cap.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10.1 (the abelian cover of the space of contractible
  loops, the capped orbits `𝒫_H` and their action)
-/

public section

noncomputable section

open AlgebraicTopology HomotopyGroup TauCeti TauCeti.Floer
open scoped Manifold Topology Topology.Homotopy

namespace SymplecticGeometry.Floer

variable {M : Type} [TopologicalSpace M]

/-- The class in the period group of the Hurewicz class of a sphere is the class of the sphere. -/
@[simp]
theorem coe_hurewiczSphericalHom_eq_ofHomotopyGroup
    (area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ℝ)
    (chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ℤ) (y : M) (a : Additive (π_ 2 M y)) :
    (hurewiczSphericalHom y 1 a : SphericalPeriodGroup area chern) =
      SphericalPeriodGroup.ofHomotopyGroup area chern y a :=
  PeriodGroup.ext (by simp) (by simp)

/-- Gluing a sphere `a` to a raw cap translates its cap class by the class in the period group of
the Hurewicz class of `a`. -/
theorem sphericalCapClass_mk_vadd
    (area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ℝ)
    (chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ℤ) [PathConnectedSpace M] {y : M} {γ : Ω M y}
    (a : Additive (π_ 2 M y)) (D : RawCap γ) :
    SphericalCapClass.mk area chern (a +ᵥ D) =
      ((hurewiczSphericalHom y 1 a : sphericalClasses M 1) : SphericalPeriodGroup area chern) +ᵥ
        SphericalCapClass.mk area chern D := by
  rw [coe_hurewiczSphericalHom_eq_ofHomotopyGroup, SphericalCapClass.ofHomotopyGroup_vadd_mk]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {X : ℝ → (x : M) → TangentSpace I x}

/-- The **disc classes** of a contractible `1`-periodic orbit `x`: the pairs `(D, h)` of a raw cap
`D` of the loop of `x` and a spherical class `h`, modulo `(a +ᵥ D, h - [a]) ∼ (D, h)` for
`a ∈ π₂(M, x 0)` with Hurewicz class `[a]`. The pair stands for the class `D - h` of discs bounding
`x`. It is a torsor under the spherical classes, which act on the second component
(`SymplecticGeometry.InducedAddTorsor.instAddTorsor`). -/
abbrev DiscClass (x : contractiblePeriodicSolutions X 1) : Type :=
  -- The group `A` is given as `π_ 2`: the domain of `hurewiczSphericalHom _ 1` is written with
  -- `Fin (1 + 1)`, which instance search does not identify with the `Fin 2` of the action of
  -- `π_ 2` on raw caps. The same holds in `mk` and `toOrbitCapClass`.
  InducedAddTorsor (A := Additive (π_ 2 M (x.val 0))) (hurewiczSphericalHom (x.val 0) 1)
    (RawCap (orbitLoop x))

namespace DiscClass

variable {x : contractiblePeriodicSolutions X 1}

/-- The disc class of a raw cap `D`: the class of the pair `(D, 0)`. -/
def mk (D : RawCap (orbitLoop x)) : DiscClass x :=
  InducedAddTorsor.mk (A := Additive (π_ 2 M (x.val 0))) (hurewiczSphericalHom _ 1) D 0

theorem mk_def (D : RawCap (orbitLoop x)) :
    mk D = InducedAddTorsor.mk (A := Additive (π_ 2 M (x.val 0))) (hurewiczSphericalHom _ 1)
      D 0 :=
  (rfl)

/-- **Gluing a sphere to a raw cap** translates its disc class by the Hurewicz class of the
sphere. -/
theorem mk_vadd (a : Additive (π_ 2 M (x.val 0))) (D : RawCap (orbitLoop x)) :
    mk (a +ᵥ D) = hurewiczSphericalHom (x.val 0) 1 a +ᵥ mk D :=
  InducedAddTorsor.mk_vadd _ a D 0

/-- **Every disc class is the translate of the class of a raw cap** by a spherical class. -/
theorem exists_vadd_mk (q : DiscClass x) : ∃ (h : sphericalClasses M 1) (D : RawCap (orbitLoop x)),
    q = h +ᵥ mk D := by
  induction q using InducedAddTorsor.induction_on with
  | h D h => exact ⟨h, D, (InducedAddTorsor.vadd_mk_zero _ D h).symm⟩

section toOrbitCapClass

variable (area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ)
  (chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ)

variable [PathConnectedSpace M]

/-- The **comparison with Tau Ceti's cap classes**, on a path-connected `M`: the disc class
`D - h` of the pair `(D, h)` goes to the translate of the cap class of `D` by minus the class of
`h` in the period group `TauCeti.Floer.SphericalPeriodGroup area chern`, for the recapping of
`TauCeti.Floer.OrbitCapClass`. -/
def toOrbitCapClass (q : DiscClass x) : OrbitCapClass area chern x :=
  OrbitCapClass.toSphericalCapClass.symm
    (InducedAddTorsor.lift (A := Additive (π_ 2 M (x.val 0))) (hurewiczSphericalHom _ 1)
      (QuotientAddGroup.mk' _ : sphericalClasses M 1 →+ SphericalPeriodGroup area chern)
      (SphericalCapClass.mk area chern)
      (fun a D ↦ by rw [QuotientAddGroup.mk'_apply, sphericalCapClass_mk_vadd]) q)

theorem toOrbitCapClass_def (q : DiscClass x) :
    toOrbitCapClass area chern q = OrbitCapClass.toSphericalCapClass.symm
      (InducedAddTorsor.lift (A := Additive (π_ 2 M (x.val 0))) (hurewiczSphericalHom _ 1)
        (QuotientAddGroup.mk' _ : sphericalClasses M 1 →+ SphericalPeriodGroup area chern)
        (SphericalCapClass.mk area chern)
        (fun a D ↦ by rw [QuotientAddGroup.mk'_apply, sphericalCapClass_mk_vadd]) q) :=
  (rfl)

/-- The comparison sends the disc class of a raw cap to its cap class. -/
@[simp]
theorem toOrbitCapClass_mk (D : RawCap (orbitLoop x)) :
    toOrbitCapClass area chern (mk D) =
      OrbitCapClass.toSphericalCapClass.symm (SphericalCapClass.mk area chern D) := by
  rw [toOrbitCapClass_def, mk_def]
  exact congrArg _ ((InducedAddTorsor.lift_mk _ _ _ _ D 0).trans (by rw [map_zero, zero_vadd]))

/-- **The comparison turns the plan's recapping into Tau Ceti's**: translating a disc class by a
spherical class `h` translates its image by minus the class of `h` in the period group, for the
recapping of `TauCeti.Floer.OrbitCapClass`. -/
theorem toOrbitCapClass_vadd (h : sphericalClasses M 1) (q : DiscClass x) :
    toOrbitCapClass area chern (h +ᵥ q) =
      (-(h : SphericalPeriodGroup area chern)) +ᵥ toOrbitCapClass area chern q := by
  apply OrbitCapClass.toSphericalCapClass.injective
  rw [OrbitCapClass.toSphericalCapClass_vadd, neg_neg, toOrbitCapClass_def, toOrbitCapClass_def,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (InducedAddTorsor.lift_vadd _ _ _ _ h q).trans (by rw [QuotientAddGroup.mk'_apply])

end toOrbitCapClass

end DiscClass

variable [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]

/-- The **capped orbits** of a time-dependent Hamiltonian `H`: the pairs of a contractible
`1`-periodic orbit `x` of `X_{H_t} = ω.hamiltonianVectorField (-H_t)` (so that
`ι(X_{H_t}) ω = -dH_t` for a nondegenerate `ω`), and a disc class of `x`. The spherical classes act
on the disc class. -/
abbrev DiscCappedOrbit (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ) : Type :=
  Σ x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1, DiscClass x

namespace DiscCappedOrbit

variable {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}

/-- Translating a capped orbit by a spherical class does not change its orbit. -/
@[simp]
theorem vadd_fst (h : sphericalClasses M 1) (p : DiscCappedOrbit ω H) : (h +ᵥ p).1 = p.1 :=
  (rfl)

/-- Translating a capped orbit by a spherical class translates its disc class. -/
@[simp]
theorem vadd_snd (h : sphericalClasses M 1) (p : DiscCappedOrbit ω H) : (h +ᵥ p).2 = h +ᵥ p.2 :=
  (rfl)

/-- **The action of the spherical classes on capped orbits is free.** -/
theorem vadd_eq_self_iff {h : sphericalClasses M 1} {p : DiscCappedOrbit ω H} :
    h +ᵥ p = p ↔ h = 0 := by
  obtain ⟨x, q⟩ := p
  rw [Sigma.vadd_mk, Sigma.mk.inj_iff, heq_iff_eq, ← vadd_right_cancel_iff q, zero_vadd]
  exact and_iff_right rfl

/-- **Two capped orbits lie in one orbit of the spherical classes exactly when their orbits agree**,
since the disc classes of an orbit form a torsor under the spherical classes. -/
theorem orbitRel_iff {p q : DiscCappedOrbit ω H} :
    AddAction.orbitRel (sphericalClasses M 1) (DiscCappedOrbit ω H) p q ↔ p.1 = q.1 := by
  obtain ⟨x, a⟩ := p
  obtain ⟨y, b⟩ := q
  rw [AddAction.orbitRel_apply, AddAction.mem_orbit_iff]
  refine ⟨fun ⟨h, hh⟩ ↦ by rw [← hh, vadd_fst], ?_⟩
  rintro (rfl : x = y)
  exact ⟨a -ᵥ b, by rw [Sigma.vadd_mk, vsub_vadd]⟩

/-- **Finitely many capped orbits up to the spherical classes.** Let `M` be a compact boundaryless
manifold modelled on a finite-dimensional space, `ω` a nondegenerate two-form on it and `H` a
jointly `C²` time-dependent Hamiltonian. If every contractible `1`-periodic orbit `γ` of
`X_{H_t} = ω.hamiltonianVectorField (-H_t)` is nondegenerate, in the sense that `γ 0` is a
nondegenerate fixed point of the time-one map, then the capped orbits of `H` fall into finitely
many orbits of the spherical classes. -/
theorem finite_quotient [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
    [CompactSpace M] (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 2 (Function.uncurry H))
    (hnd : ∀ γ ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (-H t)) 0 1) (γ 0)) :
    Finite (AddAction.orbitRel.Quotient (sphericalClasses M 1) (DiscCappedOrbit ω H)) := by
  have := (hω.finite_contractiblePeriodicSolutions_hamiltonianVectorField
    (H := fun t ↦ -H t) hH.neg hnd).to_subtype
  exact Finite.of_injective
    (Quotient.lift (s := AddAction.orbitRel _ _) Sigma.fst fun _ _ ↦ orbitRel_iff.1)
    (Quotient.ind₂ fun _ _ h ↦ Quotient.sound (orbitRel_iff.2 h))

section action

variable [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M]
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H p.1) p.2⟩ : TangentBundle I M)))
  {σ : RoughForm I M ℝ 2} (hσ : IsSmoothForm I 1 σ) (hdσ : mextDeriv σ = 0)
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  (harea : ∀ y a, area (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)

/-- The **action of a capped orbit** `⟨x, ⟦(D, h)⟧⟩`, for a closed `C¹` two-form `σ` whose
integral over spheres is `area` of their Hurewicz classes (`harea`): minus Tau Ceti's action
`TauCeti.Floer.RawCap.action` of the raw cap `D` for the Hamiltonian `-H`, plus the area of the
spherical class `h`. On the class of a smooth based cap it is `∫₀¹ H_t(x(t)) dt - ∫ x̄^* σ` for
the disc `x̄` that the cap sweeps from its centre to `x`
(`SymplecticGeometry.Floer.DiscCappedOrbit.action_mk_disc`).

The action functional of Floer theory is the case `σ = ω` of a closed `ω`, with
`hσ := (SmoothForm.isSmoothForm ω).of_le …`; for another closed form `σ` the function obeys
the same recapping law but takes other values.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@4`), the action of
the capped orbits. -/
def action (p : DiscCappedOrbit ω H) : ℝ :=
  InducedAddTorsor.lift (A := Additive (π_ 2 M (p.1.val 0))) (hurewiczSphericalHom _ 1)
    (area.comp (sphericalClasses M 1).subtype)
    (fun D ↦ -RawCap.action σ (-H) (exists_isSmoothBasedCap_orbitLoop hX p.1) D)
    (fun a D ↦ by
      rw [RawCap.action_vadd hσ hdσ, AddMonoidHom.comp_apply, AddSubgroup.subtype_apply,
        coe_hurewiczSphericalHom, harea, vadd_eq_add]
      ring)
    p.2

/-- The action of the capped orbit of a pair `(D, h)` of a raw cap and a spherical class: minus
the action of `D` for `-H`, plus the area of `h`. -/
@[simp]
theorem action_mk (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    (D : RawCap (orbitLoop x)) (h : sphericalClasses M 1) :
    action hX hσ hdσ harea
        ⟨x, InducedAddTorsor.mk (A := Additive (π_ 2 M (x.val 0))) (hurewiczSphericalHom _ 1) D h⟩ =
      -RawCap.action σ (-H) (exists_isSmoothBasedCap_orbitLoop hX x) D + area h := by
  rw [action, InducedAddTorsor.lift_mk, vadd_eq_add, AddMonoidHom.comp_apply,
    AddSubgroup.subtype_apply, add_comm]

/-- The action of the capped orbit of the disc class of a raw cap `D`: minus the action of `D`
for `-H`. -/
@[simp]
theorem action_discClass_mk
    (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    (D : RawCap (orbitLoop x)) :
    action hX hσ hdσ harea ⟨x, DiscClass.mk D⟩ =
      -RawCap.action σ (-H) (exists_isSmoothBasedCap_orbitLoop hX x) D := by
  rw [DiscClass.mk_def, action_mk, ZeroMemClass.coe_zero, map_zero, add_zero]

/-- **The recapping law.** Translating the disc class `q` of a capped orbit by a spherical class
`h`, that is replacing `x̄` by `x̄ - h`, raises its action by the area of `h`. -/
@[simp]
theorem action_vadd
    (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    (h : sphericalClasses M 1) (q : DiscClass x) :
    action hX hσ hdσ harea ⟨x, h +ᵥ q⟩ = action hX hσ hdσ harea ⟨x, q⟩ + area h :=
  (InducedAddTorsor.lift_vadd _ _ _ _ h q).trans (add_comm _ _)

/-- **The action of a smooth cap.** On the disc class of a smooth based cap `u` of the orbit `x`,
the action is `∫₀¹ H_t(x(t)) dt - ∫ x̄^* σ`, for the disc `x̄ = u ∘ (1 - s, t)` swept by `u` from
its centre to `x`. For `σ = ω`, with `ω` closed and `hσ := (SmoothForm.isSmoothForm ω).of_le …`,
this is the action functional `∫₀¹ H_t(x(t)) dt - ∫ x̄^* ω` of Floer theory. -/
theorem action_mk_disc
    {x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1}
    {u : ℝ × ℝ → M} (hu : IsSmoothBasedCap I (orbitLoop x) u) :
    action hX hσ hdσ harea ⟨x, DiscClass.mk hu.homotopyClass⟩ =
      (∫ t in 0..1, H t (u (0, t))) -
        rectangleIntegral σ (u ∘ Prod.map (fun s ↦ 1 - s) id) (0, 0) (1, 1) := by
  rw [action_discClass_mk, RawCap.action_homotopyClass hσ hdσ (-H) hu, cappedLoopAction_def]
  simp only [Pi.neg_apply, intervalIntegral.integral_neg]
  ring

end action

end DiscCappedOrbit

end SymplecticGeometry.Floer

end
