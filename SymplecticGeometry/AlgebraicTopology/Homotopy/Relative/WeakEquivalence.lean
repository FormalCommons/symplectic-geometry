/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Relative.Basic
public import TauCeti.AlgebraicTopology.Homotopy.Relative.ConnectedMap
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import SymplecticGeometry.Topology.Homeomorph.Subtype.Univ

/-!
# Trivial relative homotopy sets and weak homotopy equivalences

Tau Ceti's `TopPair.isNConnected_map_iff` derives from the long exact homotopy sequence of a
pair (Hatcher, Theorem 4.3) that the embedding `A → X` of a topological pair is `n`-connected
exactly when every path component of `X` meets the image of `A` and the relative homotopy sets
`π_{k+1}(X, A, a)`, `k < n`, `a ∈ A`, are trivial. A map is a weak homotopy equivalence exactly
when it is `n`-connected for every `n`
(`ContinuousMap.isWeakHomotopyEquivalence_iff_forall_isNConnected`), so the embedding is a weak
homotopy equivalence if and only if every path component of `X` meets the image of `A` and all
relative homotopy sets `π_{n+1}(X, A, a)`, `a ∈ A`, are trivial
(`TauCeti.TopPair.isWeakHomotopyEquivalence_map_iff`). For the inclusion
of a subset this is `ContinuousMap.isWeakHomotopyEquivalence_subtypeVal_iff`. For subsets `S ⊆ W`
of `X`, `ContinuousMap.isWeakHomotopyEquivalence_inclusion_iff_subtypeVal` reduces the inclusion
`S → W` to the inclusion of the preimage of `S` in `W`, to which that criterion applies.

`ContinuousMap.isWeakHomotopyEquivalence_inclusion_iff_subtypeVal` is derived from Tau Ceti's
`ContinuousMap.isWeakHomotopyEquivalence_inclusion_preimage_val_iff`, applied to `W` itself,
whose preimage in `W` is identified with `W` by a homeomorphism.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 4.1, Theorem 4.3.
-/

public section

open Topology

namespace TauCeti.TopPair

/-- **Trivial relative homotopy sets characterize weak equivalences.** The embedding `A → X` of a
topological pair `(X, A)` is a weak homotopy equivalence if and only if every point of `X` is
joined by a path to a point of the image of `A`, and the relative homotopy set `π_{n+1}(X, A, a)`
is trivial for every `n` and every `a ∈ A`. -/
theorem isWeakHomotopyEquivalence_map_iff (P : TopPair) :
    P.map.hom.IsWeakHomotopyEquivalence ↔
      (∀ x : P.fst, ∃ a : P.snd, Joined (P.map a) x) ∧
        ∀ (n : ℕ) (a : P.snd), Subsingleton (RelHomotopyGroup (Fin n) ⟨P, a⟩) := by
  rw [ContinuousMap.isWeakHomotopyEquivalence_iff_forall_isNConnected]
  simp only [TopPair.isNConnected_map_iff]
  exact ⟨fun h ↦ ⟨(h 0).1, fun n a ↦ (h (n + 1)).2 n n.lt_succ_self a⟩,
    fun ⟨h₀, h⟩ _ ↦ ⟨h₀, fun k _ a ↦ h k a⟩⟩

end TauCeti.TopPair

namespace ContinuousMap

open TauCeti

variable {X : Type*} [TopologicalSpace X] {A : Set X}

/-- The inclusion of a subset `A ⊆ X` is a weak homotopy equivalence if and only if every point of
`X` is joined by a path to a point of `A`, and the relative homotopy set `π_{n+1}(X, A, a)` is
trivial for every `n` and every `a ∈ A`. -/
theorem isWeakHomotopyEquivalence_subtypeVal_iff :
    (ContinuousMap.subtypeVal A).IsWeakHomotopyEquivalence ↔
      (∀ x : X, ∃ a : A, Joined (a : X) x) ∧
        ∀ (n : ℕ) (a : A),
          Subsingleton (RelHomotopyGroup (Fin n) ⟨TopPair.ofSubset (X := TopCat.of X) A, a⟩) :=
  (TopPair.ofSubset (X := TopCat.of X) A).isWeakHomotopyEquivalence_map_iff

/-- For subsets `S ⊆ W` of `X`, the inclusion `S → W` is a weak homotopy equivalence if and only if
the inclusion into `W` of the preimage of `S` in `W` is: the two are identified by the
homeomorphism between that preimage and `S`. -/
theorem isWeakHomotopyEquivalence_inclusion_iff_subtypeVal {S W : Set X} (h : S ⊆ W) :
    (inclusion h).IsWeakHomotopyEquivalence ↔
      (subtypeVal (Subtype.val ⁻¹' S : Set W)).IsWeakHomotopyEquivalence := by
  rw [← isWeakHomotopyEquivalence_inclusion_preimage_val_iff subset_rfl h]
  let e : (Subtype.val ⁻¹' W : Set W) ≃ₜ W :=
    Homeomorph.subtypeUnivEquiv fun x ↦ x.property
  rw [← e.toHomotopyEquiv.isWeakHomotopyEquivalence.postcomp_iff]
  rfl

end ContinuousMap
