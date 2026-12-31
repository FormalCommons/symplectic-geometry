/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Deformations of subspace pairs and relative singular homology

Let `A' ⊆ A ⊆ B` and `A' ⊆ B' ⊆ B` be subsets of a space `X`. Suppose that a homotopy of `B`
within `B` starts at the identity, ends inside `A`, keeps each of `A`, `B'` and `A'` inside itself
at all times, and at the end carries `B'` into `A'`. Then the inclusion of pairs
`(A, A') ⟶ (B, B')` induces isomorphisms on relative singular homology in every degree
(`TopPair.isIso_singularHomologyMap_ofInclusionMap_inclusion_of_deformation`). Unlike Tau Ceti's
`TopPair.isIso_singularHomologyMap_ofInclusionMap_inclusion_of_homotopyRel`, the homotopy need not
fix the points of `A`, so straight-line deformations that move the subspace are allowed.

Taking `A = A' = B'` gives the vanishing of the relative homology of `(B, B')` when such a
homotopy deforms `B` into `B'` while keeping `B'` inside itself
(`TopPair.isZero_singularHomology_ofInclusion_of_deformation`): the subspace-pair form of Tau Ceti's
`TopPair.isZero_singularHomology_ofSubset_of_homotopy`.

The proof builds homotopy equivalences `A ≃ B` and `A' ≃ B'` with Tau Ceti's
`ContinuousMap.HomotopyEquiv.ofWeakDeformationRetraction`, and applies Tau Ceti's
`TopPair.isIso_singularHomologyMap_of_homotopyEquiv`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (homotopy
  invariance of relative homology).
-/

public section

open CategoryTheory Limits Set
open scoped unitInterval

universe w v u

namespace TopPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {X : TopCat.{w}}

/-- **An inclusion of pairs that deforms back induces isomorphisms on relative homology.** Let
`A' ⊆ A ⊆ B` and `A' ⊆ B' ⊆ B` be subsets of `X`, and let `H : I × B → X` be a homotopy with values
in `B` which starts at the identity, ends inside `A`, keeps each of `A`, `B'` and `A'` inside itself
at all times, and at time `1` sends `B'` into `A'`. Then the inclusion of pairs
`(A, A') ⟶ (B, B')` induces isomorphisms on relative singular homology in every degree.

This generalizes `TopPair.isIso_singularHomologyMap_ofInclusionMap_inclusion_of_homotopyRel`, the
case `A' = B'` where `H` fixes every point of `A`. -/
theorem isIso_singularHomologyMap_ofInclusionMap_inclusion_of_deformation {A A' B B' : Set X}
    (hA : A' ⊆ A) (hB : B' ⊆ B) (hAB : A ⊆ B) (hAB' : A' ⊆ B') (H : I × B → X)
    (hH : Continuous H) (hHB : ∀ p, H p ∈ B) (h₀ : ∀ x, H (0, x) = x) (h₁ : ∀ x, H (1, x) ∈ A)
    (hHA : ∀ t (x : B), (x : X) ∈ A → H (t, x) ∈ A)
    (hHB' : ∀ t (x : B), (x : X) ∈ B' → H (t, x) ∈ B')
    (h₁' : ∀ x : B, (x : X) ∈ B' → H (1, x) ∈ A')
    (hHA' : ∀ t (x : B), (x : X) ∈ A' → H (t, x) ∈ A') (n : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (ofInclusionMap hA hB (ContinuousMap.inclusion hAB) fun _ hx ↦ hAB' hx) R n) := by
  let H' : I × B' → X := fun p ↦ H (p.1, ⟨p.2, hB p.2.property⟩)
  have hH' : Continuous H' := by fun_prop
  let e₁ : ContinuousMap.HomotopyEquiv A B := .ofWeakDeformationRetraction hAB H hH hHB h₀ h₁ hHA
  let e₂ : ContinuousMap.HomotopyEquiv A' B' := .ofWeakDeformationRetraction hAB' H' hH'
    (fun p ↦ hHB' _ _ p.2.property) (fun x ↦ h₀ _) (fun x ↦ h₁' _ x.property)
    fun _ _ hx ↦ hHA' _ _ hx
  refine isIso_singularHomologyMap_of_homotopyEquiv _ e₁ e₂ ?_ ?_ R n
  · ext x
    apply Subtype.ext
    rw [ofInclusionMap_fst_apply, TopCat.ofHom_apply]
    exact (ContinuousMap.HomotopyEquiv.coe_ofWeakDeformationRetraction_apply _ _ _ _ _ _ _ x).symm
  · ext x
    apply Subtype.ext
    rw [ofInclusionMap_snd_apply, TopCat.ofHom_apply]
    exact (ContinuousMap.HomotopyEquiv.coe_ofWeakDeformationRetraction_apply _ _ _ _ _ _ _ x).symm

/-- **A pair that deforms into its subspace has no relative homology.** Let `B' ⊆ B` be subsets of
`X`, and let `H : I × B → X` be a homotopy with values in `B` which starts at the identity, ends
inside `B'`, and keeps `B'` inside itself at all times. Then the relative singular homology of the
pair `(B, B')` vanishes in every degree. -/
theorem isZero_singularHomology_ofInclusion_of_deformation {B B' : Set X} (hB : B' ⊆ B)
    (H : I × B → X) (hH : Continuous H) (hHB : ∀ p, H p ∈ B) (h₀ : ∀ x, H (0, x) = x)
    (h₁ : ∀ x, H (1, x) ∈ B') (hHB' : ∀ t (x : B), (x : X) ∈ B' → H (t, x) ∈ B') (n : ℕ) :
    IsZero ((ofInclusion hB).singularHomology R n) :=
  have := isIso_singularHomologyMap_ofInclusionMap_inclusion_of_deformation R (subset_refl _) hB hB
    (subset_refl _) H hH hHB h₀ h₁ hHB' hHB' (fun x _ ↦ h₁ x) hHB' n
  (isZero_singularHomology_ofInclusion_self R _ n).of_iso (asIso
    (TopPair.singularHomologyMap (ofInclusionMap (subset_refl _) hB (ContinuousMap.inclusion hB)
      fun _ hx ↦ hx) R n)).symm

end TopPair
