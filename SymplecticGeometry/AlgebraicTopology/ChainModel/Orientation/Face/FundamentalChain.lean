/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.FundamentalChain
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Face.Basic
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.ChangeOfCoefficients
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedChainFinset
import SymplecticGeometry.Topology.PL.Triangulation.SingularChain

/-!
# The inclusion of a face carries fundamental singular chains

Let `s` be a stratum of a cell `X` (`SymplecticGeometry.PLCell`), and `t` a stratum of the face
`X.face s`. This file shows that the map of singular chains of the inclusion `X.face s → X` sends
the fundamental singular chain of `z` in the orientation module of `t` in the face
(`SymplecticGeometry.PLCell.fundamentalSingularChain`) to the fundamental singular chain of
`X.faceOrientationEquiv s t z`, the same orientation read at the stratum `t.val` of `X`
(`SymplecticGeometry.PLCell.faceOrientationEquiv`). The two chains live in the same degree, since
`(X.face s).dim t = X.dim t.val` holds by definition.

The proof follows that of `PLCell.Iso.singularChains_map_fundamentalSingularChain`,
for isomorphisms of cells, with the inclusion of vertices `X.faceVertexEmb s` in place of the
map of vertices of the isomorphism. That inclusion realizes the inclusion of the face
(`SymplecticGeometry.PLCell.realizes_faceVertexEmb`) and is strictly increasing, so the map of
singular chains of the inclusion is computed by the chain map of the inclusion of vertices
(`OrderedTriangulation.Realizes.singularChains_map_affineSingularChainLinearMap`);
on functions on finite sets of vertices that chain map moves each face `σ` to `σ.map
(X.faceVertexEmb s)`, which is what `PLCell.faceOrientationEquiv` does
(`SymplecticGeometry.PLCell.toFinsetFinsupp_faceOrientationEquiv`), so it carries the fundamental
chain of `z` to that of `X.faceOrientationEquiv s t z`
(`SymplecticGeometry.PLCell.map_fundamentalChain_face`).

## Main results

* `SymplecticGeometry.PLCell.map_fundamentalChain_face`: the chain map of the inclusion of the
  vertices of the face `X.face s` carries the fundamental chain of `z` to that of
  `X.faceOrientationEquiv s t z`.
* `SymplecticGeometry.PLCell.singularChains_map_val_fundamentalSingularChain`: the inclusion of
  the face `X.face s` carries the fundamental singular chain of `z` to that of
  `X.faceOrientationEquiv s t z`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], §2.1, the map from simplicial to singular
  chains
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.OrderedSimplicialChain PreAbstractSimplicialComplex

universe u

namespace SymplecticGeometry

namespace PLCell

variable {X : PLCell.{u}}

/-- **The inclusion of a face carries fundamental chains.** For a stratum `s` of a cell `X` and a
simplicial map `f` from the triangulating complex of the face `X.face s` to that of `X` whose map
of vertices is the inclusion `X.faceVertexEmb s`, the chain map of `f` sends the fundamental chain
of `z` in the orientation module of a stratum `t` of the face to the fundamental chain of
`X.faceOrientationEquiv s t z`. The two chains live in the same degree, since
`(X.face s).dim t = X.dim t.val` holds by definition. -/
theorem map_fundamentalChain_face (s : X.Idx)
    (f : SimplicialMap (X.face s).triangulation.K.toPreAbstractSimplicialComplex
      X.triangulation.K.toPreAbstractSimplicialComplex)
    (hf : ⇑f = X.faceVertexEmb s) (t : (X.face s).Idx) (z : (X.face s).orientation t) :
    map ℤ f ((X.face s).dim t) ((X.face s).fundamentalChain t z) =
      X.fundamentalChain t.val (X.faceOrientationEquiv s t z) := by
  refine toFinsetFinsupp_injective ((toFinsetFinsupp_map_of_strictMonoOn ℤ _
    (fun _ _ ↦ hf ▸ strictMono_faceVertexEmb.strictMonoOn _) _).trans ?_)
  -- The degree `(X.face s).dim t` is `X.dim t.val` by definition, so the lemma for `X`
  -- applies only up to unfolding.
  refine Eq.trans ?_ (toFinsetFinsupp_fundamentalChain _ _).symm
  rw [toFinsetFinsupp_fundamentalChain, toFinsetFinsupp_faceOrientationEquiv, hf]
  congr 1
  funext σ
  exact (Finset.map_eq_image _ σ).symm

/-- **The inclusion of a face carries fundamental singular chains.** For a stratum `s` of a cell
`X` and a stratum `t` of the face `X.face s`, the map of singular chains of the inclusion of the
face into `X` sends the fundamental singular chain of `z` to the fundamental singular chain of
`X.faceOrientationEquiv s t z`, moved from degree `X.dim t.val` to the equal degree
`(X.face s).dim t`. -/
theorem singularChains_map_val_fundamentalSingularChain (s : X.Idx) (t : (X.face s).Idx)
    (z : (X.face s).orientation t) :
    (((singularChains (ULift.{u} ℤ)).map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(X.face s, X)))).f
          ((X.face s).dim t)).hom
        ((X.face s).fundamentalSingularChain t z) =
      (((singularChains (ULift.{u} ℤ)).obj (TopCat.of X)).XIsoOfEq (face_dim t).symm).hom.hom
        (X.fundamentalSingularChain t.val (X.faceOrientationEquiv s t z)) := by
  -- The inclusion of the face is built on `X.face s`, here and in the statement, and not as
  -- `ContinuousMap.subtypeVal _`: that map would be typed on `↥(X.stratum ⁻¹' Iic s)`, the carrier
  -- of `X.face s` only by unfolding `PLCell.face`, and the rewrites below, like those by this
  -- theorem in `fundamentalSimplicialChain_comp_val`, then fail to match.
  have hR : (X.face s).triangulation.Realizes X.triangulation (X.faceVertexEmb s)
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(X.face s, X)) :=
    realizes_faceVertexEmb
  have hsupp : ∀ c ∈ ((X.face s).fundamentalChain t z).support,
      StrictMonoOn (X.faceVertexEmb s) (↑c.val.val : Set (X.face s).triangulation.ι) :=
    fun _ _ ↦ strictMono_faceVertexEmb.strictMonoOn _
  -- The chain map of the inclusion of vertices carries the fundamental chain of `z` to that of
  -- `X.faceOrientationEquiv s t z`.
  have hchain : map ℤ hR.simplicialMap ((X.face s).dim t)
      ((X.face s).fundamentalChain t z) =
      X.fundamentalChain t.val (X.faceOrientationEquiv s t z) :=
    map_fundamentalChain_face s _ hR.coe_simplicialMap t z
  -- The two degrees agree by definition, so the change of degree is the identity.
  have hdeg : ∀ y, (((singularChains (ULift.{u} ℤ)).obj (TopCat.of X)).XIsoOfEq
      (face_dim t).symm).hom.hom y = y := fun y ↦
    (congrArg (fun i ↦ ModuleCat.Hom.hom (Iso.hom i) y)
      (HomologicalComplex.XIsoOfEq_rfl ((singularChains (ULift.{u} ℤ)).obj (TopCat.of X))
        (X.dim t.val))).trans (ModuleCat.id_apply _ y)
  -- The inclusion `Subtype.val` is typed on the subtype that the face is by definition, and the
  -- degrees `(X.face s).dim t` and `X.dim t.val` agree only by definition, so both sides are
  -- unfolded by `Eq.trans` and `exact` rather than by rewriting.
  refine (congrArg _ (fundamentalSingularChain_apply t z)).trans <|
    (hR.singularChains_map_affineSingularChainLinearMap _
      fun c hc ↦ hsupp c (Finsupp.support_mapRange hc)).trans ?_
  rw [hdeg, map_mapRange, hchain]
  exact (fundamentalSingularChain_apply _ _).symm

end PLCell

end SymplecticGeometry

end
