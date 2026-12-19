/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.NeighborhoodExcision
import SymplecticGeometry.Topology.Stratification.ManifoldBoundaryPair

/-!
# Excision of the closed stratum at a point of a top stratum

Let `M` be, as a whole, a `d`-dimensional topological manifold with boundary `B`
(`TauCeti.IsManifoldBoundaryPair univ B d`), with a cell-like stratification `σ : M → S` for the
dimension function `dim` (`TauCeti.IsCellLike σ dim`), and let `p : M` lie in a stratum of
dimension `d`. This file shows that the inclusion of pairs
`(M^{≤σ p}, M^{≤σ p} \ {p}) ⟶ (M, M \ {p})` (Tau Ceti's `TopCat.restrictPreimagePairMap`)
induces an isomorphism on homology in every degree
(`SymplecticGeometry.isIso_homologyMap_restrictPreimagePairMap_of_dim_eq`), and so does the map
`SymplecticGeometry.stratumChainsToPair` along it, for an isomorphism of coefficients
(`SymplecticGeometry.isIso_homologyMap_stratumChainsToPair_of_dim_eq`). This is the excision step
of the base case of Pardon's proof of Proposition 6.2.3, at a point of a top stratum.

The closed stratum `M^{≤σ p}` of a point of a stratum of dimension `d` is a neighbourhood of
that point (`TauCeti.IsCellLike.preimage_Iic_mem_nhds_of_dim_eq`), and a manifold with
boundary is `T₁` (`TauCeti.IsManifoldBoundaryPair.t1Space`). The inclusion of a neighbourhood
of `p` induces an isomorphism on local homology at `p`
(`TopCat.isIso_homologyMap_restrictPreimagePairMap_of_mem_nhds`). The point `p` need not be
assumed off the boundary `B`: a point of a stratum of dimension `d` never lies on it
(`TauCeti.IsCellLikeOn.notMem_of_dim_eq`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), proof of Proposition 6.2.3][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe w v u

namespace SymplecticGeometry

variable {S : Type} [PartialOrder S] {dim : S → ℤ} {C : Type u} [Category.{v} C]
  [HasCoproducts.{w} C] [Abelian C] {M : Type w} [TopologicalSpace M] {σ : M → S} {B : Set M}
  {d : ℤ} {p : M}

/-- **Excision of the closed stratum at a point of a top stratum.** If the space `M` is a
`d`-dimensional manifold with boundary with a cell-like stratification `σ`, and the stratum of `p`
has dimension `d`, then the inclusion of pairs `(M^{≤σ p}, M^{≤σ p} \ {p}) ⟶ (M, M \ {p})`
induces an isomorphism on the homology of the relative singular chains with coefficients in `X`,
in every degree. -/
theorem isIso_homologyMap_restrictPreimagePairMap_of_dim_eq (h : TauCeti.IsCellLike σ dim)
    (hM : TauCeti.IsManifoldBoundaryPair (univ : Set M) B d) (hp : dim (σ p) = d) (X : C)
    (k : ℕ) :
    IsIso (HomologicalComplex.homologyMap (((TopPair.singularChainComplexFunctor C).obj X).map
      (TopCat.restrictPreimagePairMap (X := TopCat.of M) σ ({p}ᶜ : Set M) (Iic (σ p)))) k) := by
  -- A manifold with boundary is `T₁`; `hM` says so for the subspace `univ`.
  have := hM.t1Space
  have : T1Space M := (Homeomorph.Set.univ M).symm.isEmbedding.t1Space
  exact TopCat.isIso_homologyMap_restrictPreimagePairMap_of_mem_nhds X σ
    (h.preimage_Iic_mem_nhds_of_dim_eq hM hp) k

/-- **Excision of the closed stratum at a point of a top stratum, with coefficients.** If the
space `M` is a `d`-dimensional manifold with boundary with a cell-like stratification `σ`, and the
stratum of `p` has dimension `d`, then for an isomorphism of coefficients `f : X ⟶ R`, the map
`stratumChainsToPair` from the chains of the stratum of `p` to the relative chains of
`(M, M \ {p})`, along the inclusion of pairs `(M^{≤σ p}, M^{≤σ p} \ {p}) ⟶ (M, M \ {p})` and
with `f` on the coefficients, induces an isomorphism on homology in every degree. -/
theorem isIso_homologyMap_stratumChainsToPair_of_dim_eq (h : TauCeti.IsCellLike σ dim)
    (hM : TauCeti.IsManifoldBoundaryPair (univ : Set M) B d) (hp : dim (σ p) = d) {X R : C}
    (f : X ⟶ R) [IsIso f] (k : ℕ) :
    IsIso (HomologicalComplex.homologyMap (stratumChainsToPair p
      (TopCat.restrictPreimagePairMap (X := TopCat.of M) σ ({p}ᶜ : Set M) (Iic (σ p))) f) k) := by
  have := isIso_homologyMap_restrictPreimagePairMap_of_dim_eq h hM hp R k
  rw [stratumChainsToPair_def, HomologicalComplex.homologyMap_comp]
  infer_instance

end SymplecticGeometry

end
