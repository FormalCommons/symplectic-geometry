/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Relative.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import SymplecticGeometry.Topology.Homeomorph.Subtype.Univ
import TauCeti.AlgebraicTopology.Homotopy.Relative.Deformation
import TauCeti.AlgebraicTopology.Homotopy.Relative.Exact

/-!
# Trivial relative homotopy sets and weak homotopy equivalences

For a based pair `(X, A, a₀)`, the long exact homotopy sequence of the pair (Hatcher,
Theorem 4.3) shows that if `π_1(X, A, a₀)` is trivial, then every point of `A` joined to `a₀` by
a path in `X` is joined to it by a path in `A`
(Tau Ceti's `TauCeti.RelHomotopyGroup.joined_of_joined_map_of_subsingleton`).
Tau Ceti's `TauCeti.RelHomotopyGroup.surjective_homotopyGroupMap_of_subsingleton` and
`TauCeti.RelHomotopyGroup.injective_homotopyGroupMap_of_subsingleton` give the other two
consequences: if `π_{n+1}(X, A, a₀)` is trivial, then `π_{n+1}(A, a₀) → π_{n+1}(X, a₀)` is
surjective, and, for `n ≥ 1`, `π_n(A, a₀) → π_n(X, a₀)` is injective.

Here `π_{n+1}(X, A, a₀)` is Tau Ceti's `TauCeti.RelHomotopyGroup N` with `n = Nat.card N`.
Together they give the converse of
`TauCeti.RelHomotopyGroup.subsingleton_of_isWeakHomotopyEquivalence` for all degrees at once: the
embedding `A → X` of a topological pair is a weak homotopy equivalence if and only if every path
component of `X` meets the image of `A` and all relative homotopy sets `π_{n+1}(X, A, a)`,
`a ∈ A`, are trivial (`TauCeti.TopPair.isWeakHomotopyEquivalence_map_iff`). For the inclusion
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
  refine ⟨fun hf ↦ ⟨hf.exists_joined, fun n a ↦
      RelHomotopyGroup.subsingleton_of_isWeakHomotopyEquivalence (X := ⟨P, a⟩) hf⟩,
    fun ⟨hjoined, hrel⟩ ↦ ⟨hjoined, fun n a ↦ ⟨?_, ?_⟩⟩⟩
  · rcases n with _ | n
    · refine HomotopyGroup.map_injective_of_isEmpty_of_joined _ rfl fun b c hbc ↦ ?_
      exact RelHomotopyGroup.joined_of_joined_map_of_subsingleton (X := ⟨P, c⟩) (N := Fin 0)
        (hrel 0 c) hbc
    · have := hrel (n + 1) a
      exact RelHomotopyGroup.injective_homotopyGroupMap_of_subsingleton (X := ⟨P, a⟩) this
  · rcases n with _ | n
    · exact HomotopyGroup.map_surjective_of_isEmpty_of_exists_joined _ rfl hjoined
    · have := hrel n a
      rw [HomotopyGroup.map_eq_congrEquiv_symm_comp _ rfl (finSuccEquiv n), Equiv.comp_surjective,
        Equiv.surjective_comp]
      exact RelHomotopyGroup.surjective_homotopyGroupMap_of_subsingleton (X := ⟨P, a⟩) this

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
