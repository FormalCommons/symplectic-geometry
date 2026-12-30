/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Chains
import SymplecticGeometry.Topology.Sheaves.KSheaf.FiniteVanishing
import TauCeti.AlgebraicTopology.Singular.LocalHomology.HomotopyKSheaf

/-!
# Local chains along a finite set

For a finite subset `S` of a Hausdorff space `M`, the relative singular chains
`C_(p - •)(M, M ∖ S)` are exact in a cochain degree `i` as soon as the chains
`C_(p - •)(M, M ∖ {x})` are, for every `x ∈ S`
(`TauCeti.localChainComplex_extend_exactAt_of_finite`). No local compactness of `M` is needed:
the chains along the subsets of `S` form a homotopy K-sheaf on `S` itself, which is discrete
(Tau Ceti's `TauCeti.isHomotopyKSheaf_localChainKPresheaf`, Pardon's Lemma A.6.3), and its
cohomology on the finite compact set `S` vanishes where it vanishes at the points of `S`
(`TopCat.KPresheaf.IsHomotopyKSheaf.exactAt_of_finite`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.3 (Lemma A.6.2 in arXiv:1309.2370v4).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Set

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M : Type w} [TopologicalSpace M] [T2Space M]

/-- **Local chains along a finite set.** For a finite subset `S` of a Hausdorff space `M` and
integers `p` and `i`, if the relative chains `C_(p - •)(M, M ∖ {x})` are exact in degree `i` for
every `x ∈ S`, then so are the relative chains `C_(p - •)(M, M ∖ S)`. -/
theorem localChainComplex_extend_exactAt_of_finite {S : Set M} (hS : S.Finite) (p : ℤ) {i : ℤ}
    (h : ∀ x ∈ S,
      ((localChainComplex R ({x} : Set M)).extend (ComplexShape.embeddingUpIntLE p)).ExactAt i) :
    ((localChainComplex R S).extend (ComplexShape.embeddingUpIntLE p)).ExactAt i := by
  have : Finite S := hS.to_subtype
  -- the chains along the subsets of `S`, as a K-presheaf on the discrete space `S`
  let Z : Compacts (TopCat.of S) →o Set M :=
    ⟨fun K ↦ Subtype.val '' (K : Set S), fun _ _ hKL ↦ image_mono hKL⟩
  have hZ : ∀ K, Z K = Subtype.val '' (K : Set S) := fun _ ↦ rfl
  have hF : (localChainKPresheaf R Z p).IsHomotopyKSheaf :=
    isHomotopyKSheaf_localChainKPresheaf R Z p (by simp [hZ])
      (fun _ _ ↦ by simp [hZ, image_union])
      (fun _ _ ↦ by simp [hZ, image_inter Subtype.val_injective])
      (fun _ ↦ (hS.subset (by simp [hZ])).isClosed)
      fun K _ _ hT ↦ ⟨K, (Compacts.compactNhdsOfSubsetInterior K
        ((isOpen_discrete _).subset_interior_iff.2 subset_rfl)).property, hT⟩
  have := hF.exactAt_of_finite (K := ⊤) (toFinite _) fun x _ ↦ by
    rw [localChainKPresheaf_obj]
    simpa [hZ] using h x x.property
  rwa [localChainKPresheaf_obj, unop_op, hZ, Compacts.coe_top, image_univ,
    Subtype.range_coe] at this

end TauCeti

end
