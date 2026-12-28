/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StdSimplex
public import TauCeti.Topology.PL.Map
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import SymplecticGeometry.Topology.PL.Triangulation.Circle
import TauCeti.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex
import TauCeti.Geometry.Convex.ConvexSpace.LocallyPathConnectedSpaceStdSimplex
import SymplecticGeometry.Topology.PL.StdSimplex

/-!
# Extending real- and circle-valued PL maps from faces of the standard simplex cell

A real-valued function `f` on a space with an ordered triangulation `s` is piecewise linear, in the
sense used here, when it is `F ∘ s.coord` for some `F : (s.ι → ℝ) → ℝ` that is `TauCeti.IsPLOn`
on the image `range s.coord` of the barycentric coordinates. This is the form in which
`OrderedTriangulation.isPLMap_addCircle_of_locally` takes lifts of maps into the circle.

For the cell `PLCell.stdSimplex ι`, and so for the standard `n`-simplex `PLCell.simplex n`,
functions piecewise linear in this sense on finitely many faces, which agree where two faces
meet, have a common extension piecewise linear on the whole simplex
(`SymplecticGeometry.PLCell.exists_isPLOn_coord_stdSimplex_eq_of_faces`). This is the extension
theorem in barycentric coordinates, `SymplecticGeometry.exists_isPLOn_stdSimplex_eqOn_faces`, read
through two identifications:

* the barycentric coordinates of a point of the simplex are its weights
  (`OrderedTriangulation.stdSimplex_coord_apply`), and the points of the face at `V` have as
  weights the points of the convex hull of the vertices of `V`
  (`SymplecticGeometry.PLCell.range_weights_stdSimplex_face`);
* the barycentric coordinates of a point of a face are its coordinates in the simplex, read on
  the vertices of the face (`SymplecticGeometry.PLCell.face_coord`), so a witness `F` on the face
  gives the witness `F` composed with the restriction of coordinates to those vertices, which is
  linear.

Maps into the triangulated circle `OrderedTriangulation.addCircle`, piecewise linear on finitely
many faces, extend in the same way as soon as the map that they define on the union of these faces
extends to a continuous map on the simplex
(`SymplecticGeometry.PLCell.exists_isPLMap_addCircle_stdSimplex_eq_of_faces`). The continuous
extension lifts to `ℝ` through the covering `ℝ → AddCircle 1`
(`IsCoveringMap.existsUnique_continuousMap_lifts`), since the standard simplex is contractible
(`Convexity.StdSimplex.contractibleSpace`) and locally path-connected; on each face the lift is a
real lift of a piecewise-linear map into the circle, hence piecewise linear
(`SymplecticGeometry.OrderedTriangulation.exists_isPLOn_coord_of_isPLMap_addCircle`). The real
extension of these restrictions, read in the circle, is the extension sought.

## Main results

* `SymplecticGeometry.PLCell.exists_isPLOn_coord_stdSimplex_eq_of_faces`,
  `SymplecticGeometry.PLCell.exists_isPLOn_coord_simplex_eq_of_faces`: extension of real-valued
  piecewise-linear functions from finitely many faces of the standard simplex.
* `SymplecticGeometry.PLCell.exists_isPLMap_addCircle_stdSimplex_eq_of_faces`,
  `SymplecticGeometry.PLCell.exists_isPLMap_addCircle_simplex_eq_of_faces`: extension of
  piecewise-linear maps into the circle from finitely many faces of the standard simplex, given a
  continuous extension.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

open Set TauCeti

namespace SymplecticGeometry

namespace PLCell

universe u

variable {ι : Type u} [LinearOrder ι] [Fintype ι] [Nonempty ι]

/-- **Extension from faces of the standard simplex.** Let `S` be a set of strata of the standard
simplex on `ι`, and for each `V ∈ S` let `h V` be a real-valued function on the face at `V` that
is piecewise linear for the triangulation of the face: `F ∘ coord` for a function `F` that is
`TauCeti.IsPLOn` on the image of the barycentric coordinates. If `h V x = h W y` whenever `x` and
`y` are the same point of the simplex, then some function `H` on the simplex, piecewise linear
in the same sense for its triangulation, agrees with `h V` on the face at `V` for each `V ∈ S`. -/
theorem exists_isPLOn_coord_stdSimplex_eq_of_faces (S : Set (stdSimplex ι).Idx)
    (h : ∀ V : (stdSimplex ι).Idx, (stdSimplex ι).face V → ℝ)
    (hPL : ∀ V ∈ S, ∃ F : (((stdSimplex ι).face V).triangulation.ι → ℝ) → ℝ,
      IsPLOn F (range ((stdSimplex ι).face V).triangulation.coord) ∧
        ∀ x, F (((stdSimplex ι).face V).triangulation.coord x) = h V x)
    (hagree : ∀ V ∈ S, ∀ W ∈ S, ∀ (x : (stdSimplex ι).face V) (y : (stdSimplex ι).face W),
      x.val = y.val → h V x = h W y) :
    ∃ H : stdSimplex ι → ℝ,
      (∃ F : ((stdSimplex ι).triangulation.ι → ℝ) → ℝ,
        IsPLOn F (range (stdSimplex ι).triangulation.coord) ∧
          ∀ x, F ((stdSimplex ι).triangulation.coord x) = H x) ∧
      ∀ V ∈ S, ∀ x : (stdSimplex ι).face V, H x.val = h V x := by
  classical
  choose! F hF hFh using hPL
  -- The barycentric coordinates of a point of the simplex are its weights.
  have hcoord : (stdSimplex ι).triangulation.coord =
      fun p : stdSimplex ι => ⇑(Convexity.StdSimplex.weights p) :=
    funext OrderedTriangulation.stdSimplex_coord_apply
  -- Restriction of coordinates to the vertices of the face at `V`.
  let r : ∀ V : (stdSimplex ι).Idx, (ι → ℝ) →L[ℝ] (((stdSimplex ι).face V).triangulation.ι → ℝ) :=
    fun V => Pi.compRightL ℝ (fun _ => ℝ) ((stdSimplex ι).faceVertexEmb V)
  have hr : ∀ V (x : (stdSimplex ι).face V),
      r V ⇑(Convexity.StdSimplex.weights x.val) =
        ((stdSimplex ι).face V).triangulation.coord x := by
    intro V x
    rw [face_coord, hcoord]
    ext v
    simp [r]
  let G : Finset ι → (ι → ℝ) → ℝ := fun U =>
    if hU : U.Nonempty then F ⟨U, hU⟩ ∘ r ⟨U, hU⟩ else 0
  have hG : ∀ V : (stdSimplex ι).Idx, G V.val = F V ∘ r V := fun V => dite_eq_left V.property
  have hGx : ∀ V ∈ S, ∀ x : (stdSimplex ι).face V,
      G V.val ⇑(Convexity.StdSimplex.weights x.val) = h V x := fun V hV x => by
    rw [hG, Function.comp_apply, hr, hFh V hV]
  have hSmem : ∀ {U}, U ∈ S.toFinite.toFinset.image Subtype.val → ∃ V ∈ S, V.val = U := by
    intro U hU
    obtain ⟨hne, hmem⟩ := by simpa using hU
    exact ⟨_, hmem, rfl⟩
  have hGPL : ∀ U ∈ S.toFinite.toFinset.image Subtype.val,
      IsPLOn (G U) (convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' (U : Set ι))) := by
    intro U hU
    obtain ⟨V, hV, rfl⟩ := hSmem hU
    rw [hG]
    refine (hF V hV).comp (isPLOn_continuousAffineMap (r V).toContinuousAffineMap _)
      fun y hy => ?_
    rw [← range_weights_stdSimplex_face V] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, (hr V x).symm⟩
  have hGagree : ∀ U ∈ S.toFinite.toFinset.image Subtype.val,
      ∀ U' ∈ S.toFinite.toFinset.image Subtype.val, EqOn (G U) (G U')
        (convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' (U : Set ι)) ∩
          convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' (U' : Set ι))) := by
    intro U hU U' hU' z hz
    obtain ⟨V, hV, rfl⟩ := hSmem hU
    obtain ⟨W, hW, rfl⟩ := hSmem hU'
    rw [← range_weights_stdSimplex_face V, ← range_weights_stdSimplex_face W] at hz
    obtain ⟨⟨x, rfl⟩, ⟨y, hxy⟩⟩ := hz
    rw [hGx V hV, ← hxy, hGx W hW]
    exact hagree V hV W hW x y (Convexity.StdSimplex.toFun_comp_weights_injective hxy.symm)
  obtain ⟨H, hH, hHS⟩ :=
    exists_isPLOn_stdSimplex_eqOn_faces (S.toFinite.toFinset.image Subtype.val) G hGPL hGagree
  refine ⟨fun x => H ((stdSimplex ι).triangulation.coord x), ⟨H, ?_, fun x => rfl⟩,
    fun V hV x => ?_⟩
  · rw [hcoord]
    exact hH
  · have hx : ⇑(Convexity.StdSimplex.weights x.val) ∈
        convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' (V.val : Set ι)) :=
      range_weights_stdSimplex_face V ▸ mem_range_self x
    simp only [hcoord]
    rw [hHS V.val (Finset.mem_image_of_mem _ ((S.toFinite.mem_toFinset).mpr hV)) hx, hGx V hV]

/-- **Extension from faces of the standard `n`-simplex**: the case `ι = ULift (Fin (n + 1))` of
`exists_isPLOn_coord_stdSimplex_eq_of_faces`. -/
theorem exists_isPLOn_coord_simplex_eq_of_faces {n : ℕ} (S : Set (simplex.{u} n).Idx)
    (h : ∀ V : (simplex.{u} n).Idx, (simplex.{u} n).face V → ℝ)
    (hPL : ∀ V ∈ S, ∃ F : (((simplex.{u} n).face V).triangulation.ι → ℝ) → ℝ,
      IsPLOn F (range ((simplex.{u} n).face V).triangulation.coord) ∧
        ∀ x, F (((simplex.{u} n).face V).triangulation.coord x) = h V x)
    (hagree : ∀ V ∈ S, ∀ W ∈ S, ∀ (x : (simplex.{u} n).face V) (y : (simplex.{u} n).face W),
      x.val = y.val → h V x = h W y) :
    ∃ H : simplex.{u} n → ℝ,
      (∃ F : ((simplex.{u} n).triangulation.ι → ℝ) → ℝ,
        IsPLOn F (range (simplex.{u} n).triangulation.coord) ∧
          ∀ x, F ((simplex.{u} n).triangulation.coord x) = H x) ∧
      ∀ V ∈ S, ∀ x : (simplex.{u} n).face V, H x.val = h V x :=
  exists_isPLOn_coord_stdSimplex_eq_of_faces S h hPL hagree

/-- **Extension of circle-valued PL maps from faces of the standard simplex.** Let `S` be a set
of strata of the standard simplex on `ι`, and for each `V ∈ S` let `h V` be a piecewise-linear
map from the face at `V` into the triangulated circle `OrderedTriangulation.addCircle`. If some
continuous map `g` from the simplex to the circle restricts to `h V` on the face at `V` for each
`V ∈ S`, then some piecewise-linear map from the simplex to the circle restricts to `h V` on each
of these faces.

The proof lifts `g` to `ℝ` through the covering `ℝ → AddCircle 1`, the simplex being simply
connected; the restriction of the lift to each face is a real lift of `h V`, so it is piecewise
linear (`OrderedTriangulation.exists_isPLOn_coord_of_isPLMap_addCircle`); these restrictions
extend to a piecewise-linear function on the simplex
(`exists_isPLOn_coord_stdSimplex_eq_of_faces`), whose image in the circle is the map sought. -/
theorem exists_isPLMap_addCircle_stdSimplex_eq_of_faces (S : Set (stdSimplex ι).Idx)
    (h : ∀ V : (stdSimplex ι).Idx, (stdSimplex ι).face V → AddCircle (1 : ℝ))
    (hPL : ∀ V ∈ S, ((stdSimplex ι).face V).triangulation.IsPLMap OrderedTriangulation.addCircle
      (h V))
    (g : C(stdSimplex ι, AddCircle (1 : ℝ)))
    (hg : ∀ V ∈ S, ∀ x : (stdSimplex ι).face V, g x.val = h V x) :
    ∃ H : stdSimplex ι → AddCircle (1 : ℝ),
      (stdSimplex ι).triangulation.IsPLMap OrderedTriangulation.addCircle H ∧
      ∀ V ∈ S, ∀ x : (stdSimplex ι).face V, H x.val = h V x := by
  -- The points of `stdSimplex ι` are those of Mathlib's standard simplex.
  have : SimplyConnectedSpace (stdSimplex ι) :=
    inferInstanceAs (SimplyConnectedSpace (Convexity.StdSimplex ℝ ι))
  have : LocallyPathConnectedSpace (stdSimplex ι) :=
    inferInstanceAs (LocallyPathConnectedSpace (Convexity.StdSimplex ℝ ι))
  obtain ⟨x₀⟩ : Nonempty (stdSimplex ι) :=
    inferInstanceAs (Nonempty (Convexity.StdSimplex ℝ ι))
  obtain ⟨G, -, hG⟩ := ((AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts g
    x₀ (Quotient.out (g x₀) : ℝ) (Quotient.out_eq _)).exists
  have hGg (x : stdSimplex ι) : (G x : AddCircle (1 : ℝ)) = g x := congrFun hG x
  have hPL' : ∀ V ∈ S, ∃ F : (((stdSimplex ι).face V).triangulation.ι → ℝ) → ℝ,
      IsPLOn F (range ((stdSimplex ι).face V).triangulation.coord) ∧
        ∀ x, F (((stdSimplex ι).face V).triangulation.coord x) = G x.val := by
    intro V hV
    refine OrderedTriangulation.exists_isPLOn_coord_of_isPLMap_addCircle
      (G.continuous.comp continuous_subtypeVal) ?_
    convert hPL V hV using 2 with x
    rw [hGg, hg V hV]
  obtain ⟨H, ⟨F, hF, hFH⟩, hHS⟩ := exists_isPLOn_coord_stdSimplex_eq_of_faces S
    (fun V x => G x.val) hPL' fun _ _ _ _ x y hxy => by rw [hxy]
  refine ⟨fun x => (H x : AddCircle (1 : ℝ)), ?_, fun V hV x => ?_⟩
  · convert OrderedTriangulation.isPLMap_addCircle_of_isPLOn hF using 2 with x
    rw [hFH]
  · exact (congrArg _ (hHS V hV x)).trans ((hGg _).trans (hg V hV x))

/-- **Extension of circle-valued PL maps from faces of the standard `n`-simplex**: the case
`ι = ULift (Fin (n + 1))` of `exists_isPLMap_addCircle_stdSimplex_eq_of_faces`. -/
theorem exists_isPLMap_addCircle_simplex_eq_of_faces {n : ℕ} (S : Set (simplex.{u} n).Idx)
    (h : ∀ V : (simplex.{u} n).Idx, (simplex.{u} n).face V → AddCircle (1 : ℝ))
    (hPL : ∀ V ∈ S, ((simplex.{u} n).face V).triangulation.IsPLMap
      OrderedTriangulation.addCircle (h V))
    (g : C(simplex.{u} n, AddCircle (1 : ℝ)))
    (hg : ∀ V ∈ S, ∀ x : (simplex.{u} n).face V, g x.val = h V x) :
    ∃ H : simplex.{u} n → AddCircle (1 : ℝ),
      (simplex.{u} n).triangulation.IsPLMap OrderedTriangulation.addCircle H ∧
      ∀ V ∈ S, ∀ x : (simplex.{u} n).face V, H x.val = h V x :=
  exists_isPLMap_addCircle_stdSimplex_eq_of_faces S h hPL g hg

end PLCell

end SymplecticGeometry

end
