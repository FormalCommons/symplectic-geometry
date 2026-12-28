/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle
public import TauCeti.Topology.Homotopy.SerreFibration.Simplex
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import SymplecticGeometry.Topology.FiberBundle.Basic
import TauCeti.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex
import TauCeti.Topology.Homotopy.SerreFibration.Connected
import SymplecticGeometry.Topology.Homotopy.Lifting

/-!
# Maps with an atlas of trivializations are Serre fibrations

The projection `proj : P → B` of a `TauCeti.MapFiber.Atlas`, a trivialization of `proj` around
every point of `B`, is a Serre fibration (`TauCeti.MapFiber.Atlas.mem_serreFibrations`, by Tau
Ceti's `TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization`). When the model fibre is
contractible, so is every fibre of `proj`, and `proj` is then a weak homotopy equivalence
(`TauCeti.MapFiber.Atlas.isWeakHomotopyEquivalence`, by Tau Ceti's
`TauCeti.TopCat.isWeakHomotopyEquivalence_iff_of_mem_serreFibrations`). Hence, when `proj` is
surjective, such as when the model fibre is nonempty
(`TauCeti.MapFiber.Atlas.surjective_proj`), every continuous map from a finite standard simplex
`StdSimplex ℝ ι` to `B` lifts to `P` (`TauCeti.MapFiber.Atlas.exists_lift_stdSimplex`), since the
simplex is contractible; and a lift given on a horn extends to the whole simplex
(`TauCeti.MapFiber.Atlas.exists_lift_horn`, from Tau Ceti's
`TauCeti.TopCat.exists_lift_horn_of_mem_serreFibrations`). The space of the cell
`SymplecticGeometry.PLCell.simplex n` is such a standard simplex.

## Main results

* `TauCeti.MapFiber.Atlas.mem_serreFibrations`: the projection of an atlas is a Serre fibration.
* `TauCeti.MapFiber.Atlas.isWeakHomotopyEquivalence`: the projection of an atlas with
  contractible model fibre is a weak homotopy equivalence.
* `TauCeti.MapFiber.Atlas.exists_lift_stdSimplex`: through a surjective such projection, every
  continuous map from a standard simplex lifts.
* `TauCeti.MapFiber.Atlas.exists_lift_horn`: a lift given on a horn of a standard simplex extends
  to a lift on the simplex.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

open Convexity

universe u

namespace TauCeti.MapFiber.Atlas

variable {F : Type*} [TopologicalSpace F] {P B : Type u} [TopologicalSpace P] [TopologicalSpace B]
  {proj : P → B}

/-- The projection of an atlas of trivializations is a Serre fibration. -/
theorem mem_serreFibrations (A : Atlas F proj) :
    TopCat.serreFibrations (TopCat.ofHom ⟨proj, A.continuous_proj⟩ : TopCat.of P ⟶ TopCat.of B) :=
  TopCat.mem_serreFibrations_of_exists_trivialization fun b ↦
    ⟨A.trivAt b, A.mem_baseSet_trivAt b⟩

/-- The projection of an atlas of trivializations with contractible model fibre is a weak
homotopy equivalence. -/
theorem isWeakHomotopyEquivalence [ContractibleSpace F] (A : Atlas F proj) :
    (TopCat.ofHom ⟨proj, A.continuous_proj⟩ :
      TopCat.of P ⟶ TopCat.of B).hom.IsWeakHomotopyEquivalence := by
  refine (TopCat.isWeakHomotopyEquivalence_iff_of_mem_serreFibrations
    A.mem_serreFibrations).2 fun b ↦ ?_
  have : ContractibleSpace ((TopCat.ofHom ⟨proj, A.continuous_proj⟩ :
      TopCat.of P ⟶ TopCat.of B).fiber b) :=
    ((A.trivAt b).preimageSingletonHomeomorph (A.mem_baseSet_trivAt b)).contractibleSpace
  exact ⟨inferInstance, fun _ _ ↦ inferInstance⟩

/-- Through a surjective map with an atlas of trivializations, such as the orbit projection of a
group action with such an atlas, every continuous map from a finite standard simplex lifts. -/
theorem exists_lift_stdSimplex (A : Atlas F proj) (hsurj : Function.Surjective proj) {ι : Type*}
    [Finite ι] (f : C(StdSimplex ℝ ι, B)) : ∃ g : C(StdSimplex ℝ ι, P), proj ∘ g = f := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    exact ⟨⟨fun x ↦ (not_nonempty_iff.mpr h x.nonempty).elim, continuous_of_discreteTopology⟩,
      funext fun x ↦ (not_nonempty_iff.mpr h x.nonempty).elim⟩
  | inr h =>
    obtain ⟨a⟩ := (inferInstance : Nonempty (StdSimplex ℝ ι))
    obtain ⟨e, he⟩ := hsurj (f a)
    exact (TopCat.hasHomotopyLiftingProperty_stdSimplex A.mem_serreFibrations
      ι).exists_lift_of_contractibleSpace f he

/-- Through a map with an atlas of trivializations, a lift on the horn of a finite standard
simplex opposite to the vertex `a` of a continuous map `g` on the simplex extends to a lift of `g`
on the whole simplex. -/
theorem exists_lift_horn (A : Atlas F proj) {ι : Type*} [Finite ι] [Nontrivial ι] (a : ι)
    (f : C(StdSimplex.horn a, P)) (g : C(StdSimplex ℝ ι, B))
    (h : ∀ x : StdSimplex.horn a, proj (f x) = g x) :
    ∃ G : C(StdSimplex ℝ ι, P), proj ∘ G = g ∧ ∀ x : StdSimplex.horn a, G x = f x :=
  TopCat.exists_lift_horn_of_mem_serreFibrations A.mem_serreFibrations a f g h

end TauCeti.MapFiber.Atlas

end
