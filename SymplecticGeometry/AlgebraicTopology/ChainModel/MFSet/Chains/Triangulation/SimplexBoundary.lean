/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.Family
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.CodimOne
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.FaceCoeff
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic

/-!
# The boundary of the summand of one simplex along a map of families

Let `τ` be a triangulation of an MF-set `Y`, `a : τ.SimplexAssignment S` an assignment of its
simplices to an MF-set `S`, and `φ : F.HomAlong a G` a map of families along `a`. The map of chains
along `φ` (`SymplecticGeometry.MFSet.Family.intChainsAlong`) sends a generator `(i, x)` of `F` to a
combination of the summands of the generators of `G` along `φ` at the simplices `c` of the
triangulation of `τ.cell i` (`SymplecticGeometry.MFSet.Family.HomAlong.generator`), each on the
standard orientation of the standard simplex on the vertices of `c` carried along `a.iso i c`.

This file computes the differential of `G` on one such summand
(`SymplecticGeometry.MFSet.Family.HomAlong.intDifferential_intChainsLof_generator`): for a simplex
`c` with `m + 2` vertices, it is `∑ j, (-1) ^ j` times the summand of the face `c.face j` of `c`
without its `j`-th vertex in increasing order, the same combination as the simplicial boundary of
`c`. The strata of codimension one of `S.cell (a.idx i c)` correspond to the vertices of `c`
(`SymplecticGeometry.MFSet.Triangulation.SimplexAssignment.codimOneEquiv`); the face of the
generator at the stratum of a vertex `v` is the generator of the face of `c` without `v`, by the
compatibility `SymplecticGeometry.MFSet.Family.HomAlong.cast_res_app` of `φ` with the faces of
simplices, once the two cells are identified along `a.faceIdx_idx`; and the face coefficient
there, read along that identification, is the sign `(-1) ^ #{w ∈ c | w < v}`
(`MFSet.Triangulation.SimplexAssignment.orientationEquiv_faceCoeff_stdSimplexOrientation`).
This is the step of a map of chains along `φ` commuting with the differentials that concerns one
simplex.

For the faces of the cells of `Y`, it also compares the summand of the generator along `φ` at a
simplex `ρ` in the face of `τ.cell i` at `s`, for the generator `(i, x)` of `F`, with the summand of
the generator along `φ` at its image under `τ.faceIso i s`, for the face
`(Y.faceIdx i s, F.res i s x)` of that generator
(`SymplecticGeometry.MFSet.Family.HomAlong.intChainsLof_generator_faceOrderIso`): they agree when
`τ.vertexEquiv i s` is increasing on the simplex, by the compatibility
`SymplecticGeometry.MFSet.Family.HomAlong.cast_app_res` of `φ` and the comparison of standard
orientations
`MFSet.Triangulation.SimplexAssignment.orientationEquiv_iso_faceOrderIso_stdSimplexOrientation`.

The reindexing of the faces by the positions of the vertices follows that of
`SymplecticGeometry.MFSet.Family.CylinderData.finsum_intChainsLof_face_cylinderGenerator_atOne`,
where the faces of a cylinder generator at the end `1` are summed.

For fixed `i` and `x`, these summands are the values on simplices of the map on ordered
simplicial chains `SymplecticGeometry.MFSet.Family.HomAlong.simplicialToIntChains`, through which
the map of chains along `φ` is defined, and by linearity the computation above says that this
map commutes with the differential of `G` and the simplicial boundary.

## Main results

* `SymplecticGeometry.MFSet.Family.HomAlong.intChainsLof_face_generator`: the term of the
  differential of the summand of the generator along `φ` at `c` at the stratum of a vertex `v` of
  `c`; `SymplecticGeometry.MFSet.Family.HomAlong.intChainsLof_face_mk_app` is its form at any face
  `σ`, for the generator `(a.idx i σ, φ.app i σ x)`.
* `SymplecticGeometry.MFSet.Family.HomAlong.intDifferential_intChainsLof_generator`: the
  differential of the summand of one simplex is the alternating sum of the summands of its faces.
* `SymplecticGeometry.MFSet.Family.HomAlong.intChainsLof_generator_faceOrderIso`: the summand of a
  simplex in the face of a cell, read in the cell of that face;
  `SymplecticGeometry.MFSet.Family.HomAlong.intChainsLof_mk_app_faceOrderIso` is its form at any
  face.
* `SymplecticGeometry.MFSet.Family.HomAlong.intDifferential_comp_simplicialToIntChains`: the map
  on simplicial chains along `φ` commutes with the differential of `G` and the simplicial
  boundary.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory TauCeti.SetLike Finset

namespace SymplecticGeometry

universe u v v'

namespace MFSet

open PLCell PLCell.CylinderIdx AbstractSimplicialComplex
open TauCeti (OrderedSimplicialChain)

variable {Y S : MFSet.{u}} {τ : Y.Triangulation}

namespace Family.HomAlong

variable {a : τ.SimplexAssignment S} {F : Family.{u, v} Y} {G : Family.{u, v'} S}

/-- The term of the differential of `G` on the summand of the generator `(a.idx i σ, φ.app i σ x)`,
on the standard orientation carried along `a.iso i σ`, at a stratum `s` of codimension one of
`S.cell (a.idx i σ)`: if `s` is the image of a stratum `t = ρ × {1}` of the face of the cylinder
on `τ.cell i` at `σ × {1}`, and `ρ` has the vertices of `σ` other than `v`, it is
`(-1) ^ #{w ∈ σ | w < v}` times the summand of the generator `(a.idx i ρ, φ.app i ρ x)` on the
standard orientation carried along `a.iso i ρ`. -/
theorem intChainsLof_face_mk_app (φ : F.HomAlong a G) {n : ℕ} (i : Y.ι)
    (σ : Face (τ.cell i).triangulation.K) (hσ : (S.cell (a.idx i σ)).dim ⊤ = n + 1)
    (x : F.obj i)
    (s : {s : (S.cell (a.idx i σ)).Idx //
      (S.cell (a.idx i σ)).dim ⊤ = (S.cell (a.idx i σ)).dim s + 1})
    (t : ((τ.cell i).cylinder.face (atOne σ : (τ.cell i).CylinderIdx)).Idx)
    {ρ : Face (τ.cell i).triangulation.K} (ht : t.val = atOne ρ)
    (hts : (cylinderFaceAtOneIso σ ≫ a.iso i σ).idxIso t = s.val)
    {v : (τ.cell i).triangulation.ι} (hρ : ρ.val = σ.val.erase v)
    (hρn : (S.cell (a.idx i ρ)).dim ⊤ = n) :
    G.intChainsLof ((Generator.mk (a.idx i σ) hσ (φ.app i σ x)).face s.val s.property)
        (S.faceCoeff (a.idx i σ) s.val s.property
          ((a.iso i σ).orientationEquiv (OrderIso.map_top _) (stdSimplexOrientation ⊤))) =
      (-1 : ℤ) ^ #{w ∈ σ.val | w < v} •
        G.intChainsLof (Generator.mk (a.idx i ρ) hρn (φ.app i ρ x))
          ((a.iso i ρ).orientationEquiv (OrderIso.map_top _) (stdSimplexOrientation ⊤)) := by
  obtain ⟨s, hs⟩ := s
  subst hts
  rw [Family.intChainsLof_eq_of_idx_eq (g' := Generator.mk (a.idx i ρ) hρn (φ.app i ρ x))
    (a.faceIdx_idx i σ t ht) (φ.cast_res_app i σ t ht x),
    ← map_zsmul]
  exact congrArg _
    (a.orientationEquiv_faceCoeff_stdSimplexOrientation i σ t ht hρ hs)

/-- The term of the differential of `G` on the summand of the generator along `φ` at a simplex `c`
with `n + 2` vertices, on the standard orientation carried along `a.iso i c`, at a stratum `s` of
codimension one of the cell of that generator: if `s` is the image of a stratum `t = ρ × {1}` of
the face of the cylinder on `τ.cell i` at `c × {1}`, and `ρ` has the vertices of `c` other than
`v`, it is `(-1) ^ #{w ∈ c | w < v}` times the summand of the generator along `φ` at `ρ` on the
standard orientation carried along `a.iso i ρ`. -/
theorem intChainsLof_face_generator (φ : F.HomAlong a G) {n : ℕ} (i : Y.ι)
    (c : RealizationCell (τ.cell i).triangulation.K (n + 1)) (x : F.obj i)
    (s : {s : (S.cell (φ.generator i x c).idx).Idx //
      (S.cell (φ.generator i x c).idx).dim ⊤ = (S.cell (φ.generator i x c).idx).dim s + 1})
    (t : ((τ.cell i).cylinder.face (atOne c.val : (τ.cell i).CylinderIdx)).Idx)
    {ρ : RealizationCell (τ.cell i).triangulation.K n} (ht : t.val = atOne ρ.val)
    (hts : (cylinderFaceAtOneIso c.val ≫ a.iso i c.val).idxIso t = s.val)
    {v : (τ.cell i).triangulation.ι} (hρ : ρ.val.val = c.val.val.erase v) :
    G.intChainsLof ((φ.generator i x c).face s.val s.property)
        (S.faceCoeff (φ.generator i x c).idx s.val s.property
          ((a.iso i c.val).orientationEquiv (OrderIso.map_top _) (stdSimplexOrientation ⊤))) =
      (-1 : ℤ) ^ #{w ∈ c.val.val | w < v} •
        G.intChainsLof (φ.generator i x ρ)
          ((a.iso i ρ.val).orientationEquiv (OrderIso.map_top _) (stdSimplexOrientation ⊤)) :=
  -- The body of `φ.generator` is exposed, so the form at any face applies to it by definition
  -- (`HomAlong.generator_def`).
  intChainsLof_face_mk_app φ i c.val _ x s t ht hts hρ _

/-- **The boundary of the summand of one simplex along a map of families.** For a simplex `c` of
the triangulation of `τ.cell i` with `m + 2` vertices and `x : F.obj i`, the differential of `G`
on the summand of the generator along `φ` at `c`, on the standard orientation of the standard
simplex on the vertices of `c` carried along `a.iso i c`, is the sum over `j` of `(-1) ^ j` times
the summand of the generator along `φ` at `c.face j` on the standard orientation carried along
`a.iso i (c.face j)`, where `c.face j` is the face of `c` without its `j`-th vertex in increasing
order. -/
theorem intDifferential_intChainsLof_generator (φ : F.HomAlong a G) {m : ℕ} (i : Y.ι)
    (c : RealizationCell (τ.cell i).triangulation.K (m + 1)) (x : F.obj i) :
    G.intDifferential m
        (G.intChainsLof (φ.generator i x c)
          ((a.iso i c.val).orientationEquiv (OrderIso.map_top _) (stdSimplexOrientation ⊤))) =
      ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) •
        G.intChainsLof (φ.generator i x (c.face j))
          ((a.iso i (c.face j).val).orientationEquiv (OrderIso.map_top _)
            (stdSimplexOrientation ⊤)) := by
  have : Nontrivial c.val.val :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe, c.prop]; omega)
  -- The strata of codimension one, indexed as the sum in `Family.intDifferential_intChainsLof`
  -- indexes them, through the index `a.idx i c` of the generator along `φ` at `c`.
  let e : Fin (m + 1 + 1) ≃ {s // (S.cell (φ.generator i x c).idx).dim ⊤ =
      (S.cell (φ.generator i x c).idx).dim s + 1} :=
    (c.val.val.orderIsoOfFin c.prop).toEquiv.trans (a.codimOneEquiv i c.val)
  rw [Family.intDifferential_intChainsLof, ← finsum_comp_equiv e, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : c.vertexEmbedding j = (c.val.val.orderIsoOfFin c.prop j).val := by
    simpa using c.vertexEmbedding_orderIsoOfFin_symm (c.val.val.orderIsoOfFin c.prop j)
  obtain ⟨t, ρ, ht, hρ, hts⟩ :=
    Triangulation.SimplexAssignment.exists_coe_codimOneEquiv_apply (a := a)
      (c.val.val.orderIsoOfFin c.prop j)
  obtain rfl : ρ = (c.face j).val := Subtype.ext (by rw [hρ, RealizationCell.face_val, hj])
  rw [intChainsLof_face_generator φ i c x (e j) t ht hts (RealizationCell.face_val c j),
    RealizationCell.card_filter_lt_vertexEmbedding]

/-- The summand of a simplex `ρ` in the face of `τ.cell i` at `s`, compared with that of its image
`ρ'` in `τ.cell (Y.faceIdx i s)` under `τ.faceIso i s`: if `τ.vertexEquiv i s` is increasing on
`facePreimage ρ`, the simplex of the triangulation of the face at `s` that `ρ` comes from, then the
summand of the generator `(a.idx (Y.faceIdx i s) ρ', φ.app (Y.faceIdx i s) ρ' (F.res i s x))` on
the standard orientation carried along `a.iso (Y.faceIdx i s) ρ'` is the summand of the generator
`(a.idx i ρ, φ.app i ρ x)` on the standard orientation carried along `a.iso i ρ`. -/
theorem intChainsLof_mk_app_faceOrderIso (φ : F.HomAlong a G) {n : ℕ} (i : Y.ι)
    (s : (τ.cell i).Idx) {ρ : Face (τ.cell i).triangulation.K}
    (hc : (atOne ρ : (τ.cell i).CylinderIdx) ≤ interval s)
    (hmono : StrictMonoOn (τ.vertexEquiv i s)
      ((facePreimage ρ.val (atOne_le_interval_iff.mp hc)).val : Set _))
    (hn : (S.cell (a.idx (Y.faceIdx i s) (Iso.faceOrderIso (τ.faceIso i s) (τ.vertexEquiv i s)
      (τ.realizes_faceIso i s) (facePreimage ρ.val (atOne_le_interval_iff.mp hc))))).dim ⊤ = n)
    (hρn : (S.cell (a.idx i ρ)).dim ⊤ = n) (x : F.obj i) :
    G.intChainsLof
        (Generator.mk _ hn (φ.app (Y.faceIdx i s) (Iso.faceOrderIso (τ.faceIso i s)
          (τ.vertexEquiv i s) (τ.realizes_faceIso i s)
          (facePreimage ρ.val (atOne_le_interval_iff.mp hc))) (F.res i s x)))
        ((a.iso (Y.faceIdx i s) _).orientationEquiv (OrderIso.map_top _)
          (stdSimplexOrientation ⊤)) =
      G.intChainsLof (Generator.mk (a.idx i ρ) hρn (φ.app i ρ x))
        ((a.iso i ρ).orientationEquiv (OrderIso.map_top _) (stdSimplexOrientation ⊤)) := by
  rw [Family.intChainsLof_eq_of_idx_eq (g' := Generator.mk (a.idx i ρ) hρn (φ.app i ρ x))
    (a.idx_faceOrderIso i s ρ hc) (φ.cast_app_res i s ρ hc x)]
  exact congrArg _ (a.orientationEquiv_iso_faceOrderIso_stdSimplexOrientation i s hc hmono)

/-- The summand of a simplex `ρ` in the face of `τ.cell i` at `s`, compared with that of its image
`ρ'` in `τ.cell (Y.faceIdx i s)` under `τ.faceIso i s`: if `τ.vertexEquiv i s` is increasing on
`facePreimage ρ`, the simplex of the triangulation of the face at `s` that `ρ` comes from, then the
summand of the generator along `φ` at `ρ'` for `F.res i s x`, on the standard orientation carried
along `a.iso (Y.faceIdx i s) ρ'`, is the summand of the generator along `φ` at `ρ` for `x`, on the
standard orientation carried along `a.iso i ρ`. -/
theorem intChainsLof_generator_faceOrderIso (φ : F.HomAlong a G) {n : ℕ} (i : Y.ι)
    (s : (τ.cell i).Idx) {ρ : RealizationCell (τ.cell i).triangulation.K n}
    (hc : (atOne ρ.val : (τ.cell i).CylinderIdx) ≤ interval s)
    (hmono : StrictMonoOn (τ.vertexEquiv i s)
      ((facePreimage ρ.val.val (atOne_le_interval_iff.mp hc)).val : Set _))
    {ρ' : RealizationCell (τ.cell (Y.faceIdx i s)).triangulation.K n}
    (hρ' : Iso.faceOrderIso (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)
      (facePreimage ρ.val.val (atOne_le_interval_iff.mp hc)) = ρ'.val) (x : F.obj i) :
    G.intChainsLof (φ.generator (Y.faceIdx i s) (F.res i s x) ρ')
        ((a.iso (Y.faceIdx i s) ρ'.val).orientationEquiv (OrderIso.map_top _)
          (stdSimplexOrientation ⊤)) =
      G.intChainsLof (φ.generator i x ρ)
        ((a.iso i ρ.val).orientationEquiv (OrderIso.map_top _) (stdSimplexOrientation ⊤)) := by
  obtain ⟨ρ', hρ'n⟩ := ρ'
  obtain rfl : _ = ρ' := hρ'
  -- As above, the body of `φ.generator` is exposed, so the general form applies by definition.
  exact intChainsLof_mk_app_faceOrderIso φ i s hc hmono _ _ x

/-! ### The boundary of the map on simplicial chains -/

/-- **The boundary of the summands of one generator along a map of families.** The differential
of `G` after the map on simplicial chains along `φ` in degree `m + 1` is the map in degree `m`
after the simplicial boundary. -/
theorem intDifferential_comp_simplicialToIntChains (φ : F.HomAlong a G) (i : Y.ι) (x : F.obj i)
    (m : ℕ) :
    G.intDifferential m ∘ₗ φ.simplicialToIntChains i x (m + 1) =
      φ.simplicialToIntChains i x m ∘ₗ OrderedSimplicialChain.boundary ℤ m := by
  refine Finsupp.lhom_ext fun c r => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, simplicialToIntChains_single, map_zsmul,
    intDifferential_intChainsLof_generator, OrderedSimplicialChain.boundary_single, map_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, simplicialToIntChains_single, smul_comm]

end Family.HomAlong

end MFSet

end SymplecticGeometry

end
