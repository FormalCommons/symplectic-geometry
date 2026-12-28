/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.FiberBundle.Principal.OrbitFiber

/-!
# The difference of two lifts through the orbit projection of a principal bundle

Let a commutative topological group `G` act on `X` so that, for an atlas of local
trivializations of the orbit projection `X → X ⧸ G`, the orbit fibres
(`SymplecticGeometry.OrbitFiber`) form a principal `G`-bundle (`TauCeti.PrincipalBundle`). Then
two continuous lifts `g` and `g'` of the same map to `X ⧸ G` differ by a unique continuous map
`θ` to `G`, `θ y • g y = g' y`
(`SymplecticGeometry.OrbitFiber.existsUnique_continuousMap_smul_eq`). The map `θ` is Tau Ceti's
division map `TauCeti.PrincipalBundle.division`, continuous by `Continuous.division`, and Tau
Ceti's `TauCeti.PrincipalBundle.division_eq_iff` gives both that it works and that it is the
only one.

Lifts through the orbit projection exist on standard simplices and extend from horns, since the
orbit projection with its atlas is a Serre fibration
(`SymplecticGeometry.Topology.FiberBundle.SerreFibration`). Together these are the lifting steps
of the construction of the standard simplicial circle MF-set in the proof of
[Pardon2016, Lemma 8.7.10], for `G` the circle.

## Main results

* `SymplecticGeometry.OrbitFiber.existsUnique_continuousMap_smul_eq`: two continuous lifts through
  the orbit projection of a principal bundle differ by a unique continuous map to the group.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4.
-/

public section

open Bundle MulAction MulOpposite TauCeti

namespace SymplecticGeometry.OrbitFiber

variable {G X Y : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MulAction G X] [TopologicalSpace X] [TopologicalSpace Y]

/-- If the fibres of the orbit projection `X → X ⧸ G` of an action of a commutative topological
group form a principal `G`-bundle, for some atlas of local trivializations of the orbit
projection, then two continuous maps `g g' : Y → X` that lie over the same map to `X ⧸ G` differ
by a unique continuous map `θ : Y → G`: `θ y • g y = g' y` for all `y`. -/
theorem existsUnique_continuousMap_smul_eq (A : MapFiber.Atlas G (Quotient.mk (orbitRel G X)))
    (hA : letI := A.fiberBundle; PrincipalBundle G (OrbitFiber G X)) {g g' : Y → X}
    (hg : Continuous g) (hg' : Continuous g')
    (h : ∀ y, (Quotient.mk _ (g y) : Quotient (orbitRel G X)) = Quotient.mk _ (g' y)) :
    ∃! θ : C(Y, G), ∀ y, θ y • g y = g' y := by
  let := A.fiberBundle
  -- The two lifts, as points of the orbit fibres over `y ↦ ⟦g y⟧`.
  let p (y : Y) : OrbitFiber G X (Quotient.mk _ (g y)) := ⟨g y, rfl⟩
  let q (y : Y) : OrbitFiber G X (Quotient.mk _ (g y)) := ⟨g' y, (h y).symm⟩
  have hp : Continuous fun y ↦ TotalSpace.mk' G (Quotient.mk _ (g y)) (p y) :=
    continuous_induced_rng.2 hg
  have hq : Continuous fun y ↦ TotalSpace.mk' G (Quotient.mk _ (g y)) (q y) :=
    continuous_induced_rng.2 hg'
  have iff (y : Y) (θ : G) : PrincipalBundle.division G (p y) (q y) = θ ↔ θ • g y = g' y := by
    rw [PrincipalBundle.division_eq_iff, ← Subtype.val_inj, coe_op_smul]
  exact ⟨⟨_, hp.division hq⟩, fun y ↦ (iff y _).1 rfl,
    fun θ hθ ↦ ContinuousMap.ext fun y ↦ ((iff y _).2 (hθ y)).symm⟩

end SymplecticGeometry.OrbitFiber

end
