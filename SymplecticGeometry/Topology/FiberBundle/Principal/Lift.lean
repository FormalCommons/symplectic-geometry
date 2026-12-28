/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle
public import TauCeti.Topology.Homotopy.SerreFibration.Simplex
public import SymplecticGeometry.Topology.FiberBundle.Principal.OrbitFiber
import TauCeti.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex

/-!
# Lifts through a locally trivial map and through the orbit projection of a principal bundle

Let `proj : P → B` be a continuous map with a `TauCeti.MapFiber.Atlas`, a trivialization of
`proj` around every point of `B`. Then `proj` is a Serre fibration
(`TauCeti.MapFiber.Atlas.mem_serreFibrations`, by Tau Ceti's
`TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization`). So, if `proj` is surjective, every
continuous map from a standard simplex `StdSimplex ℝ ι` to `B` lifts to `P`
(`TauCeti.MapFiber.Atlas.exists_lift_stdSimplex`), since the simplex is contractible
(`TauCeti.HasHomotopyLiftingProperty.exists_lift_of_contractibleSpace`), and a lift given on a
horn extends to the whole simplex (`TauCeti.MapFiber.Atlas.exists_lift_horn`, from Tau Ceti's
`TauCeti.TopCat.exists_lift_horn_of_mem_serreFibrations`). The space of the cell
`SymplecticGeometry.PLCell.simplex n` is such a standard simplex. All this applies to the orbit
projection `X → X ⧸ G` of a group action with such an atlas, which is continuous and surjective.

When moreover the fibres of the orbit projection of an action of a commutative topological group
`G` form a principal `G`-bundle (`TauCeti.PrincipalBundle` on `SymplecticGeometry.OrbitFiber`),
two continuous lifts `g` and `g'` of the same map differ by a unique continuous map `θ` to `G`,
`θ y • g y = g' y` (`SymplecticGeometry.OrbitFiber.existsUnique_continuousMap_smul_eq`): `θ` is
given by Tau Ceti's division map `TauCeti.PrincipalBundle.division`, continuous by
`Continuous.division`, and it is unique because the action is free
(`SymplecticGeometry.OrbitFiber.isCancelSMul`).

These are the lifting steps of the construction of the standard simplicial circle MF-set in the
proof of [Pardon2016, Lemma 8.7.10], for `G` the circle.

## Main results

* `TauCeti.HasHomotopyLiftingProperty.exists_lift_of_contractibleSpace`: a map with the homotopy
  lifting property with respect to a contractible space `A` lifts every continuous map from `A`
  that has a lift at one point.
* `TauCeti.MapFiber.Atlas.mem_serreFibrations`: a continuous map with an atlas of
  trivializations is a Serre fibration.
* `TauCeti.MapFiber.Atlas.exists_lift_stdSimplex`: through such a map, if it is surjective,
  every continuous map from a standard simplex lifts.
* `TauCeti.MapFiber.Atlas.exists_lift_horn`: a lift given on a horn of a standard simplex extends
  to a lift on the simplex.
* `SymplecticGeometry.OrbitFiber.existsUnique_continuousMap_smul_eq`: two continuous lifts through
  the orbit projection of a principal bundle differ by a unique continuous map to the group.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4.
-/

public section

open Bundle MulAction MulOpposite TauCeti Convexity

universe u

namespace TauCeti

/-- A map `p` with the homotopy lifting property with respect to a contractible space `A` lifts
every continuous map `f : A → B` that has a lift at one point (`p e = f a`): contract `A` to a
point `a₀`, lift the resulting homotopy from the constant map at `f a₀` to `f`, starting at a
constant lift, and take its end. -/
theorem HasHomotopyLiftingProperty.exists_lift_of_contractibleSpace {E B A : Type*}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace A] [ContractibleSpace A]
    {p : E → B} (hp : HasHomotopyLiftingProperty p A) (f : C(A, B)) {a : A} {e : E}
    (he : p e = f a) : ∃ g : C(A, E), p ∘ g = f := by
  obtain ⟨a₀, ⟨H⟩⟩ := id_nullhomotopic A
  -- The point `f a₀` also has a lift: lift `f` along the contraction, starting at `e` over `f a`.
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : E, p e₀ = f a₀ := by
    obtain ⟨G, hG, -⟩ := hp (.const A e) ⟨fun z ↦ f (H (z.1, a)), by fun_prop⟩
      fun _ ↦ by simpa using he.symm
    exact ⟨G (1, a), by simpa using congrFun hG (1, a)⟩
  obtain ⟨G, hG, -⟩ := hp (.const A e₀) ((f.comp H.symm.toContinuousMap))
    fun _ ↦ by simpa using he₀.symm
  exact ⟨⟨fun x ↦ G (1, x), by fun_prop⟩, funext fun x ↦ by simpa using congrFun hG (1, x)⟩

namespace MapFiber.Atlas

variable {F : Type*} [TopologicalSpace F] {P B : Type u} [TopologicalSpace P] [TopologicalSpace B]
  {proj : P → B}

/-- A continuous map with an atlas of trivializations is a Serre fibration. -/
theorem mem_serreFibrations (A : Atlas F proj) (hproj : Continuous proj) :
    TopCat.serreFibrations (TopCat.ofHom ⟨proj, hproj⟩ : TopCat.of P ⟶ TopCat.of B) :=
  TopCat.mem_serreFibrations_of_exists_trivialization fun b ↦
    ⟨A.trivAt b, A.mem_baseSet_trivAt b⟩

/-- Through a continuous surjective map with an atlas of trivializations, such as the orbit
projection of a group action with such an atlas, every continuous map from a finite standard
simplex lifts. -/
theorem exists_lift_stdSimplex (A : Atlas F proj) (hproj : Continuous proj)
    (hsurj : Function.Surjective proj) {ι : Type*} [Finite ι] (f : C(StdSimplex ℝ ι, B)) :
    ∃ g : C(StdSimplex ℝ ι, P), proj ∘ g = f := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    exact ⟨⟨fun x ↦ (not_nonempty_iff.mpr h x.nonempty).elim, continuous_of_discreteTopology⟩,
      funext fun x ↦ (not_nonempty_iff.mpr h x.nonempty).elim⟩
  | inr h =>
    obtain ⟨a⟩ := (inferInstance : Nonempty (StdSimplex ℝ ι))
    obtain ⟨e, he⟩ := hsurj (f a)
    exact (TopCat.hasHomotopyLiftingProperty_stdSimplex (A.mem_serreFibrations hproj)
      ι).exists_lift_of_contractibleSpace f he

/-- Through a continuous map with an atlas of trivializations, a lift on the horn of a finite
standard simplex opposite to the vertex `a` of a continuous map `g` on the simplex extends to a
lift of `g` on the whole simplex. -/
theorem exists_lift_horn (A : Atlas F proj) (hproj : Continuous proj) {ι : Type*} [Finite ι]
    [Nontrivial ι] (a : ι) (f : C(StdSimplex.horn a, P)) (g : C(StdSimplex ℝ ι, B))
    (h : ∀ x : StdSimplex.horn a, proj (f x) = g x) :
    ∃ G : C(StdSimplex ℝ ι, P), proj ∘ G = g ∧ ∀ x : StdSimplex.horn a, G x = f x :=
  TopCat.exists_lift_horn_of_mem_serreFibrations (A.mem_serreFibrations hproj) a f g h

end MapFiber.Atlas

end TauCeti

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
  have := isCancelSMul A hA
  -- The two lifts, as points of the orbit fibres over `y ↦ ⟦g y⟧`.
  let p (y : Y) : OrbitFiber G X (Quotient.mk _ (g y)) := ⟨g y, rfl⟩
  let q (y : Y) : OrbitFiber G X (Quotient.mk _ (g y)) := ⟨g' y, (h y).symm⟩
  have hp : Continuous fun y ↦ TotalSpace.mk' G (Quotient.mk _ (g y)) (p y) :=
    continuous_induced_rng.2 hg
  have hq : Continuous fun y ↦ TotalSpace.mk' G (Quotient.mk _ (g y)) (q y) :=
    continuous_induced_rng.2 hg'
  have key (y : Y) : PrincipalBundle.division G (p y) (q y) • g y = g' y := by
    have := congrArg Subtype.val (PrincipalBundle.smul_division (G := G) (p y) (q y))
    rw [coe_op_smul] at this
    exact this
  refine ⟨⟨fun y ↦ PrincipalBundle.division G (p y) (q y), hp.division hq⟩, key,
    fun θ hθ ↦ ContinuousMap.ext fun y ↦ ?_⟩
  exact IsCancelSMul.right_cancel _ _ (g y) ((hθ y).trans (key y).symm)

end SymplecticGeometry.OrbitFiber

end
