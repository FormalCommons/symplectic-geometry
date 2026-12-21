/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.Comparison
public import TauCeti.AlgebraicTopology.Cellular.Map
import TauCeti.AlgebraicTopology.Cellular.Naturality

/-!
# Naturality of the cellular–singular comparison for pairs of given subspaces

Tau Ceti's `TauCeti.cellularSingularHomologyIso_hom_naturality` says that the cellular–singular
comparison `TauCeti.cellularSingularHomologyIso` carries the homology map of a cellular chain map
to the map of relative singular homology of `TauCeti.complexBasePairMap`, a map between the pairs
`TauCeti.complexBasePair` that a relative CW complex forms with its base. In applications the
relative CW complex `C` and its base are often given subspaces `t` and `s` of the ambient space,
such as the polyhedra of a simplicial complex and of a subcomplex, and the map of interest is a
map of pairs `(t, s) ⟶ (t', s')` written with those sets. This file restates the naturality
square in those terms: the pair of `C` and its base is identified with the pair `(t, s)` by
`TauCeti.TopPair.ofInclusion_congr`, and any map of pairs of the given subspaces that has the same
values as the cellular map replaces `TauCeti.complexBasePairMap`.

## Main results

* `TauCeti.cellularSingularHomologyIso_hom_naturality_ofInclusion`: for relative CW complexes
  whose `0`-skeleta and underlying sets are `s ⊆ t` and `s' ⊆ t'`, a cellular map `f` and a map of
  pairs `ψ : (t, s) ⟶ (t', s')` with the same values as `f`, the cellular–singular comparisons,
  followed by the identifications of the pairs with `(t, s)` and `(t', s')`, carry the homology
  map of the cellular chain map of `f` to the singular homology map of `ψ`.

The proof combines Tau Ceti's `TauCeti.cellularSingularHomologyIso_hom_naturality` with
`TauCeti.TopPair.singularHomologyMap_comp_eqToHom_of_eq`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Theorem 2.35 (cellular and
  singular homology agree) and the discussion of cellular maps after it.
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex HomologicalComplex

universe w v u

namespace TauCeti

variable {X Y : Type w} [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [T2Space Y] {D : Set X} {E : Set Y}
  (C : Set X) [instC : RelCWComplex C D] (C' : Set Y) [instC' : RelCWComplex C' E]
  {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f)
  {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  [∀ m, HasExactColimitsOfShape (Discrete (cell C m)) A]
  [∀ m, HasExactColimitsOfShape (Discrete (cell C' m)) A] (n : ℕ)
  [IsIso ((skeletonBasePair C (n + 1)).singularHomologyMap
    (skeletonBasePairToComplex C (n + 1)) R n)]
  [IsIso ((skeletonBasePair C' (n + 1)).singularHomologyMap
    (skeletonBasePairToComplex C' (n + 1)) R n)]

/-- **Naturality of the cellular–singular comparison, for pairs of given subspaces.** Let the
relative CW complexes `C` and `C'` have `0`-skeleta `s` and `s'` and underlying sets `t` and `t'`,
let `f : C → C'` be cellular, and let `ψ : (t, s) ⟶ (t', s')` be a map of pairs with the same
values as `f`. Then the homology map of the cellular chain map of `f`, followed by the comparison
`TauCeti.cellularSingularHomologyIso` for `C'` and the identification of the pair of `C'` and its
base with `(t', s')`, is the comparison for `C`, followed by the identification of the pair of `C`
and its base with `(t, s)` and the map of relative singular homology induced by `ψ`. -/
@[reassoc]
theorem cellularSingularHomologyIso_hom_naturality_ofInclusion {s t : Set X} {s' t' : Set Y}
    {hst : s ⊆ t} {hst' : s' ⊆ t'} (hs : (skeletonLT C 0 : Set X) = s) (ht : C = t)
    (hs' : (skeletonLT C' 0 : Set Y) = s') (ht' : C' = t')
    (ψ : TopPair.ofInclusion (X := TopCat.of X) hst ⟶ TopPair.ofInclusion (X := TopCat.of Y) hst')
    (hψ : ∀ x : C, (TopPair.Hom.fst ψ ⟨x, ht ▸ x.property⟩).val = (f x).val) :
    homologyMap (cellularChainComplexMap C C' hf R) n ≫
        (cellularSingularHomologyIso C' R n).hom ≫
        eqToHom (congrArg (TopPair.singularHomology · R n)
          (TopPair.ofInclusion_congr (skeletonLT C' 0).subset_complex hst' hs' ht')) =
      (cellularSingularHomologyIso C R n).hom ≫
        eqToHom (congrArg (TopPair.singularHomology · R n)
          (TopPair.ofInclusion_congr (skeletonLT C 0).subset_complex hst hs ht)) ≫
        TopPair.singularHomologyMap ψ R n := by
  rw [cellularSingularHomologyIso_hom_naturality_assoc]
  exact _ ≫= TopPair.singularHomologyMap_comp_eqToHom_of_eq (R := R) hs ht hs' ht'
    (complexBasePairMap C C' hf) ψ (fun x ↦ by rw [complexBasePairMap_fst]; exact (hψ x).symm) n

end TauCeti

end
