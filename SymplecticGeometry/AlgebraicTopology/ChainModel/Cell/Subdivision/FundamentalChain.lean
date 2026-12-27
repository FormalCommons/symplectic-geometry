/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.Simplex
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.RetriangulationFundamentalChain
public import SymplecticGeometry.LinearAlgebra.AffineSpace.SimplexSign
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.FundamentalChainSubdivision
import SymplecticGeometry.AlgebraicTopology.Singular.Subdivision.SimplexSign
import TauCeti.Analysis.Convex.StdSimplex.Faces

/-!
# The fundamental chain of the subdivided standard simplex

This file computes the fundamental chain of the top stratum of the barycentric subdivision
`(PLCell.simplex n).subdivision` of the standard `n`-simplex, for the standard orientation
`PLCell.stdSimplexOrientation ⊤` carried along `PLCell.subdivisionIso`. As a function on finite
sets of vertices, it is the sum over the permutations `π` of `Fin (n + 1)` of `sign π` at the top
simplex `PLCell.flag (simplexCell n) π` of the subdivision, the simplex of the flag of faces
`π '' {k, …, n}`.

The subdivision is the cell triangulated by the retriangulation
`(simplex n).subdivisionRetriangulation`, so its fundamental chain is the fundamental chain for
that retriangulation (`OrderedTriangulation.Retriangulation.fundamentalChain`). At a top simplex,
which is `flag (simplexCell n) π` for some `π` (`PLCell.exists_flag_simplexCell_eq`), that chain
has the coefficient `1` of the standard orientation at the whole simplex times the sign
`simplexSign` comparing the vertices of `flag (simplexCell n) π` with the standard basis vectors,
by
`OrderedTriangulation.Retriangulation.toFinsetFinsupp_fundamentalChain_apply_of_convexHull_subset`.
The vertices of `flag (simplexCell n) π`, in increasing order, have the weights of Tau Ceti's
`TauCeti.BarycentricSubdivision.vertex π k` as coordinates (`PLCell.orderEmbOfFin_flag`,
`PLCell.flagVertex_simplexCell_val`), so the sign is `sign π`
(`TauCeti.BarycentricSubdivision.simplexSign_weights_vertex_single`), read along
`ULift.down` with `SymplecticGeometry.simplexSign_map`. Elsewhere the chain vanishes.

## Main results

* `SymplecticGeometry.PLCell.simplexSign_flag_simplexCell`: the sign comparing the vertices of
  `flag (simplexCell n) π`, in increasing order, with the standard basis vectors is `sign π`.
* `SymplecticGeometry.PLCell.toFinsetFinsupp_subdivisionRetriangulation_fundamentalChain`: the
  fundamental chain of the standard orientation of the top stratum for the retriangulation of the
  standard simplex by its barycentric subdivision is
  `∑ π, Finsupp.single (flag (simplexCell n) π) (sign π)`.
* `SymplecticGeometry.PLCell.subdivision_fundamentalChain_orientationEquiv`: for any cell `X`, the
  fundamental chain of `X.subdivision` at an orientation carried along `subdivisionIso` is the
  fundamental chain of that orientation for `X.subdivisionRetriangulation`.
* `SymplecticGeometry.PLCell.toFinsetFinsupp_subdivision_fundamentalChain`: the same for the
  fundamental chain of `(simplex n).subdivision`, with the standard orientation carried along
  `subdivisionIso`.
* `SymplecticGeometry.PLCell.toFinsetFinsupp_subdivision_fundamentalChain_flag_simplexCell`: its
  coefficient at `flag (simplexCell n) π` is `sign π`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.7][Pardon2016]
  (numbered as in arXiv:1309.2370v6)
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], §2.1, the barycentric subdivision in the proof
  of Proposition 2.21.
-/

public section

noncomputable section

open AbstractSimplicialComplex TauCeti OrderedSimplicialChain

namespace SymplecticGeometry

namespace PLCell

universe u

variable {n : ℕ}

/-- The vertex `flagVertex (simplexCell n) π k` of the subdivided standard simplex is the image of
Tau Ceti's vertex `TauCeti.BarycentricSubdivision.vertex π k`, as a weight vector in
`Fin (n + 1) → ℝ`, under the affine map that reads a vector along `ULift.down`. -/
private theorem val_flagVertex_simplexCell_eq (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    Geometry.SimplicialComplex.Vertex.val (flagVertex (simplexCell.{u} n) π k) =
      (LinearMap.funLeft ℝ ℝ
        (ULift.down : (simplex.{u} n).triangulation.ι → Fin (n + 1))).toAffineMap
        (BarycentricSubdivision.vertex π k).weights := by
  rw [flagVertex_simplexCell_val, LinearMap.coe_toAffineMap]
  exact funext fun i => (LinearMap.funLeft_apply _ _ _ _ _).symm

/-- The standard basis vectors of the coordinate space of the standard simplex are the images of
those of `Fin (n + 1) → ℝ` under the affine map that reads a vector along `ULift.down`. -/
private theorem single_up_eq (n : ℕ) :
    (fun i : Fin (n + 1) => (Pi.single (ULift.up.{u} i : (simplex.{u} n).triangulation.ι) 1 :
        (simplex.{u} n).triangulation.ι → ℝ)) =
      (LinearMap.funLeft ℝ ℝ
        (ULift.down : (simplex.{u} n).triangulation.ι → Fin (n + 1))).toAffineMap ∘
        fun i => (Pi.single i 1 : Fin (n + 1) → ℝ) :=
  funext fun i => funext fun j => by
    simp only [Function.comp_apply, LinearMap.coe_toAffineMap, LinearMap.funLeft_apply,
      Pi.single_apply]
    exact if_congr ULift.ext_iff rfl rfl

/-- **The sign of a top simplex of the subdivided standard simplex.** The sign comparing the
vertices of `flag (simplexCell n) π`, in increasing order, with the standard basis vectors
`Pi.single (ULift.up i) 1` of the coordinate space of the standard simplex is the sign of
`π`. -/
theorem simplexSign_flag_simplexCell (π : Equiv.Perm (Fin (n + 1))) :
    simplexSign ℝ (fun k => ((flag (simplexCell.{u} n) π).orderEmbOfFin (card_flag _ π) k).val)
      (fun i => (Pi.single (ULift.up.{u} i : (simplex.{u} n).triangulation.ι) 1 :
        (simplex.{u} n).triangulation.ι → ℝ)) = Equiv.Perm.sign π := by
  have hv : (fun k => ((flag (simplexCell.{u} n) π).orderEmbOfFin (card_flag _ π) k).val) =
      (LinearMap.funLeft ℝ ℝ
        (ULift.down : (simplex.{u} n).triangulation.ι → Fin (n + 1))).toAffineMap ∘
        fun k => ⇑(BarycentricSubdivision.vertex π k).weights :=
    funext fun k => by rw [orderEmbOfFin_flag, val_flagVertex_simplexCell_eq, Function.comp_apply]
  rw [hv, single_up_eq,
    simplexSign_map _ (LinearMap.funLeft_injective_of_surjective ℝ ℝ _ ULift.down_surjective),
    BarycentricSubdivision.simplexSign_weights_vertex_single]

/-- The vertices of a top simplex of the subdivided standard simplex lie in the standard
simplex. -/
private theorem convexHull_flag_simplexCell_subset (π : Equiv.Perm (Fin (n + 1))) :
    convexHull ℝ (((flag (simplexCell.{u} n) π).map ⟨Geometry.SimplicialComplex.Vertex.val,
        Geometry.SimplicialComplex.Vertex.val_injective⟩ : Finset _) :
        Set ((simplex.{u} n).triangulation.ι → ℝ)) ⊆
      convexHull ℝ (((Finset.univ : Finset (ULift.{u} (Fin (n + 1)))).map
        ⟨fun v => (Pi.single (v : (simplex.{u} n).triangulation.ι) 1 :
          (simplex.{u} n).triangulation.ι → ℝ), Pi.single_left_injective one_ne_zero⟩ :
            Finset _) : Set ((simplex.{u} n).triangulation.ι → ℝ)) := by
  let f := (LinearMap.funLeft ℝ ℝ
    (ULift.down : (simplex.{u} n).triangulation.ι → Fin (n + 1))).toAffineMap
  have hs : (((Finset.univ : Finset (ULift.{u} (Fin (n + 1)))).map
      ⟨fun v => (Pi.single (v : (simplex.{u} n).triangulation.ι) 1 :
        (simplex.{u} n).triangulation.ι → ℝ), Pi.single_left_injective one_ne_zero⟩ :
          Finset _) : Set ((simplex.{u} n).triangulation.ι → ℝ)) =
      Set.range (f ∘ fun i : Fin (n + 1) => (Pi.single i 1 : Fin (n + 1) → ℝ)) := by
    rw [← single_up_eq]
    ext y
    simp only [Finset.coe_map, Finset.coe_univ, Set.image_univ, Function.Embedding.coeFn_mk,
      Set.mem_range]
    exact ⟨fun ⟨v, hv⟩ => ⟨v.down, hv⟩, fun ⟨i, hi⟩ => ⟨ULift.up i, hi⟩⟩
  rw [hs, Set.range_comp]
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  intro x hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
  obtain ⟨k, rfl⟩ := mem_flag_iff.mp hv
  rw [← f.image_convexHull, convexHull_range_pi_single, Function.Embedding.coeFn_mk,
    val_flagVertex_simplexCell_eq]
  exact Set.mem_image_of_mem f ⟨_, rfl⟩

/-- Distinct permutations give distinct top simplices, so the sum over `π'` of `sign π'` at
`flag (simplexCell n) π'` takes the value `sign π` at `flag (simplexCell n) π`. -/
private theorem sum_single_flag_simplexCell_apply (π : Equiv.Perm (Fin (n + 1))) :
    (∑ π' : Equiv.Perm (Fin (n + 1)),
        Finsupp.single (flag (simplexCell.{u} n) π') (Equiv.Perm.sign π' : ℤ))
        (flag (simplexCell n) π) =
      Equiv.Perm.sign π := by
  rw [sum_apply, Finset.sum_eq_single π
      (fun π' _ h => Finsupp.single_eq_of_ne ((flag_injective _).ne h).symm)
      (fun h => absurd (Finset.mem_univ π) h),
    Finsupp.single_eq_same]

open OrderedTriangulation.Retriangulation in
/-- **The fundamental chain of the subdivided standard simplex.** For the retriangulation of the
standard `n`-simplex by its barycentric subdivision, the fundamental chain of the standard
orientation of the top stratum is, as a function on finite sets of vertices, the sum over the
permutations `π` of `Fin (n + 1)` of `sign π` at the top simplex `flag (simplexCell n) π`. -/
theorem toFinsetFinsupp_subdivisionRetriangulation_fundamentalChain (n : ℕ) :
    toFinsetFinsupp ℤ ((simplex.{u} n).dim ⊤)
        ((simplex.{u} n).subdivisionRetriangulation.fundamentalChain ⊤
          (stdSimplexOrientation ⊤)) =
      ∑ π : Equiv.Perm (Fin (n + 1)),
        Finsupp.single (flag (simplexCell.{u} n) π) (Equiv.Perm.sign π : ℤ) := by
  let r := (simplex.{u} n).subdivisionRetriangulation
  cases n with
  | zero =>
    -- The standard `0`-simplex is a point, and its subdivision is the single vertex at it.
    have hv : ({ULift.up 0} : Finset (ULift.{u} (Fin 1))) ∈ (simplex.{u} 0).subcomplex ⊤ := by
      rw [simplex_subcomplex, PreAbstractSimplicialComplex.mem_simplex, coe_top_simplex]
      exact ⟨Finset.singleton_nonempty _, Finset.subset_univ _⟩
    have hw : Geometry.SimplicialComplex.Vertex.val (flagVertex (simplexCell.{u} 0) 1 0) =
        (Pi.single (ULift.up 0 : (simplex.{u} 0).triangulation.ι) 1 :
          (simplex.{u} 0).triangulation.ι → ℝ) := by
      funext i
      rw [flagVertex_simplexCell_val, Subsingleton.elim (α := ULift.{u} (Fin 1)) i (ULift.up 0),
        Pi.single_eq_same]
      simp
    have hflag : flag (simplexCell.{u} 0) (1 : Equiv.Perm (Fin 1)) =
        {flagVertex (simplexCell 0) 1 0} :=
      Finset.ext fun v => by
        rw [mem_flag_iff, Finset.mem_singleton]
        exact ⟨fun ⟨k, hk⟩ => by rw [← hk, Fin.eq_zero k], fun h => ⟨0, h.symm⟩⟩
    rw [toFinsetFinsupp_fundamentalChain_of_dim_eq_zero r simplex_dim_top hv hw,
      toFinsetFinsupp_stdSimplexOrientation_simplex, coe_top_simplex,
      Finset.eq_univ_of_card ({ULift.up 0} : Finset (ULift.{u} (Fin 1))) (by simp),
      Finsupp.single_eq_same,
      Fintype.sum_eq_single 1 fun π h =>
        absurd (Subsingleton.elim (α := Equiv.Perm (Fin 1)) π 1) h,
      hflag, Equiv.Perm.sign_one, Units.val_one]
  | succ m =>
    ext t
    by_cases ht : t ∈ (simplex.{u} (m + 1)).subdivision.subcomplex ⊤ ∧ t.card = m + 2
    · obtain ⟨π, rfl⟩ := exists_flag_simplexCell_eq ht.1 ht.2
      rw [sum_single_flag_simplexCell_apply]
      have hσ : (Finset.univ : Finset (ULift.{u} (Fin (m + 2)))) ∈
          (simplex.{u} (m + 1)).subcomplex ⊤ := by
        simp
      have hσc : (Finset.univ : Finset (ULift.{u} (Fin (m + 2)))).card = m + 2 := by simp
      rw [toFinsetFinsupp_fundamentalChain_apply_of_convexHull_subset r simplex_dim_top _ ht.1
        ht.2 hσ hσc (convexHull_flag_simplexCell_subset π)]
      have hu : ⇑((Finset.univ : Finset (ULift.{u} (Fin (m + 2)))).orderEmbOfFin hσc) =
          ULift.up := (Finset.orderEmbOfFin_unique hσc (fun _ => Finset.mem_univ _)
            fun _ _ h => ULift.down_lt.mp h).symm
      rw [toFinsetFinsupp_stdSimplexOrientation_simplex, coe_top_simplex, Finsupp.single_eq_same,
        one_mul, hu, simplexSign_flag_simplexCell]
    · rw [sum_apply, Finset.sum_eq_zero fun π _ =>
        Finsupp.single_eq_of_ne fun (h : t = flag (simplexCell _) π) =>
          ht (h ▸ ⟨flag_simplexCell_mem_subcomplex π, card_flag _ π⟩)]
      by_cases h1 : t ∈ (simplex.{u} (m + 1)).subdivision.subcomplex ⊤
      · refine Finsupp.notMem_support_iff.mp fun hs => ht ⟨h1, ?_⟩
        have := card_of_mem_support_toFinsetFinsupp _ hs
        rwa [simplex_dim_top] at this
      · exact toFinsetFinsupp_fundamentalChain_apply_of_notMem r ⊤ _ h1

/-- The fundamental chain of a stratum `s` of the subdivided cell `X.subdivision`, at an orientation
`z` of `s` in `X` carried along `subdivisionIso`, is the fundamental chain of `z` for the
retriangulation `X.subdivisionRetriangulation` of `X` by its barycentric subdivision. -/
theorem subdivision_fundamentalChain_orientationEquiv (X : PLCell.{u}) (s : X.Idx)
    (z : X.orientation s) :
    X.subdivision.fundamentalChain s
        (X.subdivisionIso.orientationEquiv (subdivisionIso_idxIso_apply _ s) z) =
      X.subdivisionRetriangulation.fundamentalChain s z := by
  rw [OrderedTriangulation.Retriangulation.fundamentalChain_apply]
  simp only [subdivisionIso_def]
  -- `X.subdivision` is the cell triangulated by the retriangulation by definition
  -- (`PLCell.subdivision_def`); a rewrite with it would change the types of the chains.
  rfl

/-- **The fundamental chain of the subdivided standard simplex.** The fundamental chain of the top
stratum of the barycentric subdivision `(simplex n).subdivision` of the standard `n`-simplex, at
the standard orientation carried along `subdivisionIso`, is, as a function on finite sets of
vertices, the sum over the permutations `π` of `Fin (n + 1)` of `sign π` at the top simplex
`flag (simplexCell n) π`. -/
theorem toFinsetFinsupp_subdivision_fundamentalChain (n : ℕ) :
    toFinsetFinsupp ℤ ((simplex.{u} n).subdivision.dim ⊤)
        ((simplex.{u} n).subdivision.fundamentalChain ⊤
          ((simplex.{u} n).subdivisionIso.orientationEquiv (subdivisionIso_idxIso_apply _ ⊤)
            (stdSimplexOrientation ⊤))) =
      ∑ π : Equiv.Perm (Fin (n + 1)),
        Finsupp.single (flag (simplexCell.{u} n) π) (Equiv.Perm.sign π : ℤ) := by
  rw [subdivision_fundamentalChain_orientationEquiv]
  -- The degree `(simplex n).subdivision.dim ⊤` is `(simplex n).dim ⊤` by `subdivision_dim`; a
  -- rewrite with it would change the type of the chain, so the degrees are matched by `exact`.
  exact toFinsetFinsupp_subdivisionRetriangulation_fundamentalChain n

/-- The coefficient of the top simplex `flag (simplexCell n) π` in the fundamental chain of the top
stratum of the subdivided standard simplex, at the standard orientation, is the sign of `π`. -/
theorem toFinsetFinsupp_subdivision_fundamentalChain_flag_simplexCell
    (π : Equiv.Perm (Fin (n + 1))) :
    toFinsetFinsupp ℤ ((simplex.{u} n).subdivision.dim ⊤)
        ((simplex.{u} n).subdivision.fundamentalChain ⊤
          ((simplex.{u} n).subdivisionIso.orientationEquiv (subdivisionIso_idxIso_apply _ ⊤)
            (stdSimplexOrientation ⊤))) (flag (simplexCell n) π) = Equiv.Perm.sign π := by
  rw [toFinsetFinsupp_subdivision_fundamentalChain, sum_single_flag_simplexCell_apply]

end PLCell

end SymplecticGeometry

end
