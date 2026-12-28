/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StdSimplex
public import SymplecticGeometry.Topology.PL.Triangulation.Circle
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.Basic
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.PLExtension
import SymplecticGeometry.Topology.Instances.AddCircle.Extension
import TauCeti.Topology.Instances.AddCircle.Lift

/-!
# Gluing circle maps on the standard simplex, one face at a time

Let `X` be the standard simplex on `ι` (or the standard `n`-simplex), `Θ` a continuous map from
`X` to the circle `AddCircle 1`, and `θ` a continuous map from the closed face `|T|` of `X` to the
circle. Suppose that, on each face `W` of `|T|` contained in one of the faces `|V|`, `V ∈ S`, the
difference `Θ - θ` is piecewise linear for the triangulation of `W`, and that the part of `|T|`
covered by these faces `|V|` is preconnected. Then `Θ` can be changed, without moving it on the
faces `|V|`, `V ∈ S`, so that `Θ - θ` becomes piecewise linear on all of `|T|`
(`SymplecticGeometry.PLCell.exists_continuousMap_addCircle_eqOn_isPLMap_sub_stdSimplex_face`).
This is one step of the construction, face after face, of a continuous circle map on the
simplex with piecewise-linear differences to given maps on its proper faces.

The proof runs in three steps.

* `θ` extends to a continuous map `θ'` on `X`: the face `|T|` is a standard simplex, hence
  contractible, so `θ` has a real lift (`AddCircle.exists_continuousMap_lift`), which extends to `X`
  by Tietze's theorem (`AddCircle.exists_extension_eqOn_zero`, with nothing to vanish on).
* The continuous map `Θ - θ'` on `X` restricts to piecewise-linear maps on the faces `W ≤ T` that
  lie in some `|V|`, `V ∈ S`, so some piecewise-linear `H` on `X` agrees with it there
  (`SymplecticGeometry.PLCell.exists_isPLMap_addCircle_stdSimplex_eq_of_faces`).
* The map `χ = θ' + H - Θ` vanishes on `|T| ∩ ⋃ V ∈ S, |V|`, which is preconnected; its
  restriction to `|T|` therefore extends to a continuous `χ'` on `X` that vanishes on every
  `|V|`, `V ∈ S` (`AddCircle.exists_extension_eqOn_zero_of_isPreconnected`). The map
  `Θ + χ'` agrees with `Θ` there, and on `|T|` its difference with `θ` is `H`.

## Main results

* `SymplecticGeometry.PLCell.exists_continuousMap_addCircle_eqOn_isPLMap_sub_stdSimplex_face`,
  `SymplecticGeometry.PLCell.exists_continuousMap_addCircle_eqOn_isPLMap_sub_simplex_face`: one
  step of the gluing, for the standard simplex on `ι` and for the standard `n`-simplex.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

open Set Topology

namespace SymplecticGeometry

namespace PLCell

universe u

variable {ι : Type u} [LinearOrder ι] [Fintype ι] [Nonempty ι]

/-- **One step of gluing circle maps on the standard simplex.** Let `S` be a set of strata of the
standard simplex `X` on `ι`, `T` a stratum, `Θ : X → AddCircle 1` continuous, and `θ` a continuous
map from the face at `T` to the circle. Suppose that for each `V ∈ S` and each stratum `W` below
both `V` and `T`, the map `x ↦ Θ x - θ x` is piecewise linear on the face at `W` into the
triangulated circle, and that the part of the closed face `|T|` covered by the closed faces
`|V|`, `V ∈ S`, is preconnected (it may be empty). Then some continuous `Θ'` agrees with `Θ` on
each `|V|`, `V ∈ S`, and `x ↦ Θ' x - θ x` is piecewise linear on the face at `T`. -/
theorem exists_continuousMap_addCircle_eqOn_isPLMap_sub_stdSimplex_face
    (S : Set (stdSimplex ι).Idx) (T : (stdSimplex ι).Idx)
    (Θ : C(stdSimplex ι, AddCircle (1 : ℝ))) (θ : (stdSimplex ι).face T → AddCircle (1 : ℝ))
    (hθ : Continuous θ)
    (hPL : ∀ V ∈ S, ∀ W ≤ V, ∀ hWT : W ≤ T,
      ((stdSimplex ι).face W).triangulation.IsPLMap OrderedTriangulation.addCircle
        fun x => Θ x.val - θ ⟨x.val, x.property.trans hWT⟩)
    (hS : IsPreconnected ((⋃ V ∈ S, (stdSimplex ι).stratum ⁻¹' Iic V) ∩
      (stdSimplex ι).stratum ⁻¹' Iic T)) :
    ∃ Θ' : C(stdSimplex ι, AddCircle (1 : ℝ)),
      EqOn Θ' Θ (⋃ V ∈ S, (stdSimplex ι).stratum ⁻¹' Iic V) ∧
      ((stdSimplex ι).face T).triangulation.IsPLMap OrderedTriangulation.addCircle
        fun x => Θ' x.val - θ x := by
  have hT : IsClosedEmbedding (Subtype.val : (stdSimplex ι).face T → stdSimplex ι) :=
    ((stdSimplex ι).isClosed_preimage_Iic T).isClosedEmbedding_subtypeVal
  -- Extend `θ` to the simplex: the face at `T` is a standard simplex, so `θ` lifts to `ℝ`.
  have e := (stdSimplexFaceIso T).toPLHomeomorph.toHomeomorph
  have := e.contractibleSpace
  have := e.symm.locallyPathConnectedSpace
  -- The simplex is compact and Hausdorff, hence normal, as Tietze's theorem needs.
  have : NormalSpace (stdSimplex ι) := inferInstanceAs (NormalSpace (Convexity.StdSimplex ℝ ι))
  obtain ⟨g, hg⟩ := AddCircle.exists_continuousMap_lift ⟨θ, hθ⟩
  obtain ⟨θ', hθ', -⟩ :=
    AddCircle.exists_extension_eqOn_zero (p := (1 : ℝ)) hT g isClosed_empty (by simp)
  have hθ'T (x : (stdSimplex ι).face T) : θ' x.val = θ x := (congr_fun hθ' x).trans (hg x)
  -- A piecewise-linear map `H` on the simplex agreeing with `Θ - θ'` on the faces in question.
  obtain ⟨H, hH, hHS⟩ := exists_isPLMap_addCircle_stdSimplex_eq_of_faces
    {W | W ≤ T ∧ ∃ V ∈ S, W ≤ V} (fun _ x => Θ x.val - θ' x.val)
    (fun W ⟨hWT, V, hV, hWV⟩ => by
      convert hPL V hV W hWV hWT using 2 with x
      exact congrArg (Θ x.val - ·) (hθ'T ⟨x.val, x.property.trans hWT⟩))
    (Θ - θ') fun _ _ _ => rfl
  -- The correction `χ = θ' + H - Θ`, lifted to `ℝ`.
  obtain ⟨G, hG⟩ :=
    AddCircle.exists_continuousMap_lift (θ' + ⟨H, hH.continuous⟩ - Θ : C(_, AddCircle (1 : ℝ)))
  have hGx (x : stdSimplex ι) : (G x : AddCircle (1 : ℝ)) = θ' x + H x - Θ x := by
    simpa using hG x
  have hA : IsClosed (⋃ V ∈ S, (stdSimplex ι).stratum ⁻¹' Iic V) :=
    S.toFinite.isClosed_biUnion fun V _ => (stdSimplex ι).isClosed_preimage_Iic V
  obtain ⟨χ', hχ'T, hχ'A⟩ := AddCircle.exists_extension_eqOn_zero_of_isPreconnected
    (p := (1 : ℝ)) hT (G.comp ⟨Subtype.val, continuous_subtypeVal⟩) hA
    (by
      rw [← hT.isInducing.isPreconnected_image, Subtype.image_preimage_coe, inter_comm]
      exact hS)
    (fun x hx => by
      obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.mp hx
      -- `x` lies in the face at its own stratum, which is below `T` and below `V ∈ S`.
      have hHx : H x.val = Θ x.val - θ' x.val :=
        hHS ((stdSimplex ι).stratum x.val) ⟨x.property, V, hV, hxV⟩
          ⟨x.val, mem_preimage.mpr (mem_Iic.mpr le_rfl)⟩
      simp only [Function.comp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hGx, hHx,
        Pi.zero_apply]
      abel)
  refine ⟨Θ + χ', fun x hx => by simp [hχ'A hx], ?_⟩
  convert hH.comp (stdSimplex ι).isPLMap_face_val using 1
  funext x
  have hχ'x : χ' x.val = θ' x.val + H x.val - Θ x.val :=
    (congr_fun hχ'T x).trans (hGx x.val)
  simp only [FunLike.coe_add, Pi.add_apply, hχ'x, hθ'T]
  abel

/-- **One step of gluing circle maps on the standard `n`-simplex**: the case
`ι = ULift (Fin (n + 1))` of `exists_continuousMap_addCircle_eqOn_isPLMap_sub_stdSimplex_face`. -/
theorem exists_continuousMap_addCircle_eqOn_isPLMap_sub_simplex_face {n : ℕ}
    (S : Set (simplex.{u} n).Idx) (T : (simplex.{u} n).Idx)
    (Θ : C(simplex.{u} n, AddCircle (1 : ℝ))) (θ : (simplex.{u} n).face T → AddCircle (1 : ℝ))
    (hθ : Continuous θ)
    (hPL : ∀ V ∈ S, ∀ W ≤ V, ∀ hWT : W ≤ T,
      ((simplex.{u} n).face W).triangulation.IsPLMap OrderedTriangulation.addCircle
        fun x => Θ x.val - θ ⟨x.val, x.property.trans hWT⟩)
    (hS : IsPreconnected ((⋃ V ∈ S, (simplex.{u} n).stratum ⁻¹' Iic V) ∩
      (simplex.{u} n).stratum ⁻¹' Iic T)) :
    ∃ Θ' : C(simplex.{u} n, AddCircle (1 : ℝ)),
      EqOn Θ' Θ (⋃ V ∈ S, (simplex.{u} n).stratum ⁻¹' Iic V) ∧
      ((simplex.{u} n).face T).triangulation.IsPLMap OrderedTriangulation.addCircle
        fun x => Θ' x.val - θ x :=
  exists_continuousMap_addCircle_eqOn_isPLMap_sub_stdSimplex_face S T Θ θ hθ hPL hS

end PLCell

end SymplecticGeometry

end
