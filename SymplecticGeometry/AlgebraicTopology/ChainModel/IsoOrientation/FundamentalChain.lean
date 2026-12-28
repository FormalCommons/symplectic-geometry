/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.FundamentalChain
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.ChangeOfCoefficients
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedChainFinset
import SymplecticGeometry.Topology.PL.Triangulation.SingularChain

/-!
# Isomorphisms of cells carry fundamental singular chains

Let `e : X ⟶ Y` be an isomorphism of cells (`SymplecticGeometry.PLCell.Iso`) that a map of
vertices `φ` realizes through the triangulations: the barycentric coordinates of `e x` are those
of `x` pushed forward along `φ`. Let `e.idxIso s = t`, and let `φ` be strictly increasing on each
face of the subcomplex of `s`. This file shows that the map of singular chains of `e` sends the
fundamental singular chain of `z` in `X.orientation s`
(`SymplecticGeometry.PLCell.fundamentalSingularChain`) to the fundamental singular chain of its
transport `e.orientationEquiv h z` (`SymplecticGeometry.PLCell.Iso.orientationEquiv`), moved from
degree `Y.dim t` to the equal degree `X.dim s`.

The homology classes of the two chains already correspond
(`SymplecticGeometry.PLCell.Iso.orientationEquivSingularHomology_orientationEquiv`); here the
chains themselves agree. The proof has two steps.

* A continuous map realized by a map of vertices that is strictly increasing on the cells of a
  chain carries the singular chain of that chain to the singular chain of its image under the
  chain map of the vertex map
  (`OrderedTriangulation.Realizes.singularChains_map_affineSingularChainLinearMap`).
* The image of the fundamental chain of `z` under the chain map of `φ` is the fundamental chain of
  the transport of `z`. Both are determined by their functions on finite sets of vertices, and
  there the transport moves each face `σ` to `σ.map φ`
  (`SymplecticGeometry.PLCell.Iso.toFinsetFinsupp_orientationEquiv_apply`;
  `SymplecticGeometry.PLCell.Iso.map_fundamentalChain`).

## Main results

* `SymplecticGeometry.PLCell.Iso.map_fundamentalChain`: the chain map of `φ` sends the fundamental
  chain of `z` to that of `e.orientationEquiv h z`.
* `SymplecticGeometry.PLCell.Iso.singularChains_map_fundamentalSingularChain`: the map of singular
  chains of `e` sends the fundamental singular chain of `z` to that of `e.orientationEquiv h z`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], §2.1, the map from simplicial to singular
  chains
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.OrderedSimplicialChain

universe u

namespace SymplecticGeometry

namespace PLCell

namespace Iso

open PreAbstractSimplicialComplex AbstractSimplicialComplex

variable {X Y : PLCell.{u}} (e : X ⟶ Y) {φ : X.triangulation.ι ↪ Y.triangulation.ι}
  (hφ : X.triangulation.Realizes Y.triangulation φ e)

include hφ

/-- **Isomorphisms of cells carry fundamental chains.** Let a map of vertices `φ` realize the
isomorphism of cells `e`, let `e.idxIso s = t`, and let `φ` be strictly increasing on each face of
the subcomplex of `s`. Then the chain map of a simplicial map `f` whose map of vertices is `φ` sends
the fundamental chain of `z` to the fundamental chain of the transport `e.orientationEquiv h z`,
moved from degree `Y.dim t` to the equal degree `X.dim s`. -/
theorem map_fundamentalChain {s : X.Idx} {t : Y.Idx}
    (f : SimplicialMap X.triangulation.K.toPreAbstractSimplicialComplex
      Y.triangulation.K.toPreAbstractSimplicialComplex) (hf : ⇑f = φ)
    (hmono : ∀ σ ∈ X.subcomplex s, StrictMonoOn φ (↑σ : Set X.triangulation.ι))
    (h : e.idxIso s = t) (z : X.orientation s) :
    map ℤ f (X.dim s) (X.fundamentalChain s z) =
      LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain Y.triangulation.K ℤ)
        (by rw [← h, dim_idxIso]) (Y.fundamentalChain t (e.orientationEquiv h z)) := by
  refine toFinsetFinsupp_injective ?_
  rw [toFinsetFinsupp_map_of_forall_mem_support_strictMonoOn _ _ fun c hc ↦
      hf ▸ hmono _ (mem_supportedOn_iff.mp (X.fundamentalChain_mem_supportedOn s z) c hc),
    toFinsetFinsupp_fundamentalChain, toFinsetFinsupp_cast, toFinsetFinsupp_fundamentalChain,
    toFinsetFinsupp_orientationEquiv_apply e hφ hmono h, hf]
  congr 1
  funext σ
  exact (Finset.map_eq_image φ σ).symm

/-- **Isomorphisms of cells carry fundamental singular chains.** Let a map of vertices `φ` realize
the isomorphism of cells `e`, let `e.idxIso s = t`, and let `φ` be strictly increasing on each
face of the subcomplex of `s`. Then the map of singular chains of `e` sends the fundamental
singular chain of `z` to the fundamental singular chain of the transport `e.orientationEquiv h z`,
moved from degree `Y.dim t` to the equal degree `X.dim s`. -/
theorem singularChains_map_fundamentalSingularChain {s : X.Idx} {t : Y.Idx}
    (hmono : ∀ σ ∈ X.subcomplex s, StrictMonoOn φ (↑σ : Set X.triangulation.ι))
    (h : e.idxIso s = t) (z : X.orientation s) :
    (((singularChains (ULift.{u} ℤ)).map
        (TopCat.ofHom (ContinuousMap.ofClass (ConcreteCategory.hom e)))).f (X.dim s)).hom
        (X.fundamentalSingularChain s z) =
      (((singularChains (ULift.{u} ℤ)).obj (TopCat.of Y)).XIsoOfEq
          (by rw [← h, dim_idxIso])).hom.hom
        (Y.fundamentalSingularChain t (e.orientationEquiv h z)) := by
  have ht : Y.dim t = X.dim s := by rw [← h, dim_idxIso]
  -- `hφ` restated for the bundled map `ContinuousMap.ofClass (ConcreteCategory.hom e)` of the
  -- statement, so that the rewrites below match it.
  have hφ' : X.triangulation.Realizes Y.triangulation φ
      (ContinuousMap.ofClass (ConcreteCategory.hom e)) := by
    rwa [ContinuousMap.coe_ofClass]
  have hsupp : ∀ c ∈ (X.fundamentalChain s z).support,
      StrictMonoOn φ (↑c.val.val : Set X.triangulation.ι) :=
    fun c hc ↦ hmono _ (mem_supportedOn_iff.mp (X.fundamentalChain_mem_supportedOn s z) c hc)
  -- The chain map of `φ` carries the fundamental chain of `z` to that of its transport.
  have hchain : map ℤ hφ'.simplicialMap (X.dim s) (X.fundamentalChain s z) =
      LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain Y.triangulation.K ℤ) ht
        (Y.fundamentalChain t (e.orientationEquiv h z)) :=
    map_fundamentalChain e hφ _ hφ'.coe_simplicialMap hmono h z
  rw [fundamentalSingularChain_apply, fundamentalSingularChain_apply,
    XIsoOfEq_hom_singularChains_map_affineSingularChainLinearMap _ ht]
  refine (hφ'.singularChains_map_affineSingularChainLinearMap _
    fun c hc ↦ hsupp c (Finsupp.support_mapRange hc)).trans ?_
  rw [map_mapRange, hchain, ← mapRange_cast]

end Iso

end PLCell

end SymplecticGeometry

end
