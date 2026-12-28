/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StdSimplex
public import Mathlib.Analysis.Convex.Hull
public import TauCeti.Topology.PL.Map
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.StdSimplex.Faces
import SymplecticGeometry.Topology.PL.StdSimplex

/-!
# Extending real-valued PL functions from faces of the standard simplex cell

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

## Main results

* `SymplecticGeometry.PLCell.range_weights_stdSimplex_face`: the weights of the points of the
  face of the standard simplex at `V` form the convex hull of the coordinate vertices of `V`.
* `SymplecticGeometry.PLCell.exists_isPLOn_coord_stdSimplex_eq_of_faces`,
  `SymplecticGeometry.PLCell.exists_isPLOn_coord_simplex_eq_of_faces`: extension of real-valued
  piecewise-linear functions from finitely many faces of the standard simplex.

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

/-- The weights of the points of the face of the standard simplex at a nonempty set of vertices
`V` are the points of the convex hull of the coordinate vertices `Pi.single i 1`, `i ∈ V`. -/
theorem range_weights_stdSimplex_face (V : (stdSimplex ι).Idx) :
    (range fun x : (stdSimplex ι).face V => ⇑(Convexity.StdSimplex.weights x.val)) =
      convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' (V.val : Set ι)) := by
  classical
  ext y
  rw [mem_convexHull_pi_single_iff]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨mem_range_self _, fun i hi => ?_⟩
    by_contra h
    exact hi (stdSimplex_stratum_le_iff.mp x.property (Finsupp.mem_support_iff.mpr h))
  · rintro ⟨⟨p, rfl⟩, hp⟩
    refine ⟨⟨p, stdSimplex_stratum_le_iff.mpr fun i hi => ?_⟩, rfl⟩
    by_contra h
    exact Finsupp.mem_support_iff.mp hi (hp i h)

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
    fun V => (LinearMap.funLeft ℝ ℝ ((stdSimplex ι).faceVertexEmb V)).toContinuousLinearMap
  have hr : ∀ V (x : (stdSimplex ι).face V),
      r V ⇑(Convexity.StdSimplex.weights x.val) =
        ((stdSimplex ι).face V).triangulation.coord x := by
    intro V x
    rw [face_coord, hcoord]
    ext v
    simp [r, LinearMap.funLeft_apply]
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

end PLCell

end SymplecticGeometry

end
