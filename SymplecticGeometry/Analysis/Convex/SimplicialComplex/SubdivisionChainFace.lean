/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic
public import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Orientation
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap
public import TauCeti.AlgebraicTopology.SimplicialComplex.VertexScheme
public import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.InducedChainMap
import TauCeti.Analysis.Convex.SimplicialComplex.Relative

/-!
# The boundary of the chain induced on a subdivision by a top simplex

Let `L` be a finite subdivision of a geometric simplicial complex `K` that is pure of dimension
`n + 1`, both with linear orders on their vertices, and `σ` an `(n + 1)`-simplex of the vertex
scheme of `K`. This file writes the boundary of the induced chain
`Geometry.SimplicialComplex.subdivisionChain K L hL (single σ 1)` through the faces of `σ`: each
`n`-simplex `ρ` of `K` contributes the coefficient of `ρ` in the boundary of `σ` times the chain
that `ρ` induces on the part of `L` over the closed simplex of `ρ`.

That chain is `Geometry.SimplicialComplex.faceSubdivisionChain K L hL ρ`. With
`Kρ = K.restrictConvexHull (convexHull ℝ ρ)`, the faces of `K` inside the closed simplex of `ρ`,
and `Lρ = L.restrictConvexHull Kρ.space`, a finite subdivision of `Kρ` (Tau Ceti's
`Geometry.SimplicialComplex.IsSubdivision.restrictConvexHull`), it is the image under the chain
map of the vertex inclusion of `Lρ` into `L` of `subdivisionChain Kρ Lρ _ (single ρ' 1)`, where `ρ'`
is `ρ` as a simplex of the vertex scheme of `Kρ`. The vertices of `Kρ` and `Lρ` are ordered as
those of `K` and `L` (`Geometry.SimplicialComplex.restrictConvexHullLinearOrder`), so that the
inclusions are strictly monotone; then the chain map of an inclusion keeps each simplex with its
sign (Tau Ceti's `TauCeti.OrderedSimplicialChain.map_single_of_strictMonoOn`), and
`SymplecticGeometry.simplexSign`, which only sees points, is the same in `Kρ` as in `K`. So the
coefficient of the chain at an `n`-simplex `τ` of `L` is the sign comparing `τ` with `ρ` when the
convex hull of `τ` lies in that of `ρ`, and `0` otherwise.

The identity is proved coefficientwise. At an `n`-simplex `τ` of `L` inside an `n`-simplex `ρ` of
`K`, the boundary of the induced chain is given by
`Geometry.SimplicialComplex.boundary_subdivisionChain_apply_of_convexHull_subset`, and only the
term of `ρ` survives on the other side. At any other `τ` both sides vanish, by
`Geometry.SimplicialComplex.boundary_subdivisionChain_apply_eq_zero`. In dimension `1`, where
`subdivisionChain` is not defined for the faces, the vertices of `K` are vertices of `L` (Tau Ceti's
`Geometry.SimplicialComplex.IsSubdivision.vertices_subset`), and the identity says that the
boundary of the induced chain is the boundary of `σ` read in `L`.

This is the step of the oriented Sperner lemma (algebraic subdivision, [Munkres1984], §17) that
lets one induct over the faces of a simplex, as in the proof of [Pardon2016], Lemma 8.7.4.

## Main definitions

* `Geometry.SimplicialComplex.realizationCellOfMemFaces`: a face of a complex as a cell of its
  vertex scheme.
* `Geometry.SimplicialComplex.restrictConvexHullLinearOrder`: the order on the vertices of
  `L.restrictConvexHull B` induced by that of `L`.
* `Geometry.SimplicialComplex.faceSubdivisionChain`: the chain induced by a simplex `ρ` of `K` on
  the part of `L` over it, read in `L`.

## Main results

* `Geometry.SimplicialComplex.map_addSingletonsMap_vertexSchemeInclusion_apply_of_map_subtype_eq`,
  `Geometry.SimplicialComplex.map_addSingletonsMap_vertexSchemeInclusion_apply_eq_zero`: the chain
  map of the inclusion of a subcomplex with a compatible order, coefficientwise.
* `Geometry.SimplicialComplex.faceSubdivisionChain_apply_of_convexHull_subset`,
  `Geometry.SimplicialComplex.faceSubdivisionChain_apply_of_not_subset`: the coefficients of
  `faceSubdivisionChain`.
* `Geometry.SimplicialComplex.boundary_subdivisionChain_single`: the boundary of the chain induced
  by a top simplex of dimension at least `2`, through the faces of that simplex.
* `Geometry.SimplicialComplex.boundary_subdivisionChain_single_zero`: the same for a top simplex
  of dimension `1`, whose faces are vertices of `L`.

## References

* [J. R. Munkres, *Elements of Algebraic Topology*][Munkres1984], §17.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.4.
-/

public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex SymplecticGeometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K L : SimplicialComplex ℝ E}
  [LinearOrder K.vertices] [LinearOrder L.vertices] {n : ℕ}

omit [LinearOrder K.vertices] [LinearOrder L.vertices] in
/-- A face `ρ` of `L` with `k + 1` vertices, as a `k`-cell of the vertex scheme of `L`. -/
noncomputable def realizationCellOfMemFaces {k : ℕ} {ρ : Finset E} (hρ : ρ ∈ L.faces)
    (hρk : ρ.card = k + 1) :
    RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex) k :=
  (exists_realizationCell_map_subtype_eq hρ hρk).choose

omit [LinearOrder K.vertices] [LinearOrder L.vertices] in
@[simp]
theorem map_subtype_realizationCellOfMemFaces {k : ℕ} {ρ : Finset E} (hρ : ρ ∈ L.faces)
    (hρk : ρ.card = k + 1) :
    (realizationCellOfMemFaces hρ hρk).val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) =
      ρ :=
  (exists_realizationCell_map_subtype_eq hρ hρk).choose_spec

omit [LinearOrder K.vertices] in
/-- Let `M ≤ L` be a subcomplex whose vertex order makes the inclusion of vertices strictly
monotone. A cell `s` of the vertex scheme of `M` and a cell `t` of that of `L` with the same points
have the same vertices, read as points, in the same order. -/
theorem coe_vertexEmbedding_eq_of_strictMono {M : SimplicialComplex ℝ E} [LinearOrder M.vertices]
    (hML : M ≤ L) (hmono : StrictMono (Set.inclusion (vertices_mono hML))) {k : ℕ}
    (s : RealizationCell (addSingletons M.vertices M.vertexScheme.toPreAbstractSimplicialComplex)
      k)
    (t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      k)
    (hst : s.val.val.map (Function.Embedding.subtype (· ∈ M.vertices)) =
      t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices))) (i : Fin (k + 1)) :
    (s.vertexEmbedding i : E) = (t.vertexEmbedding i : E) := by
  have hg : (fun j => Set.inclusion (vertices_mono hML) (s.vertexEmbedding j)) =
      t.val.val.orderEmbOfFin t.property := by
    refine Finset.orderEmbOfFin_unique _ (fun j => ?_)
      (hmono.comp s.strictMono_vertexEmbedding)
    have hm : ((s.vertexEmbedding j : M.vertices) : E) ∈
        t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) :=
      hst ▸ Finset.mem_map_of_mem _ (s.vertexEmbedding_mem j)
    obtain ⟨a, ha, hae⟩ := Finset.mem_map.1 hm
    rwa [show Set.inclusion (vertices_mono hML) (s.vertexEmbedding j) = a from
      Subtype.ext hae.symm]
  rw [RealizationCell.coe_vertexEmbedding t, ← hg]

omit [LinearOrder K.vertices] in
/-- The vertex map of the inclusion of vertex schemes of a subcomplex `M ≤ L` is strictly monotone
when the inclusion of vertices is. -/
theorem strictMono_addSingletonsMap_vertexSchemeInclusion {M : SimplicialComplex ℝ E}
    [LinearOrder M.vertices] (hML : M ≤ L)
    (hmono : StrictMono (Set.inclusion (vertices_mono hML))) :
    StrictMono (addSingletonsMap (vertexSchemeInclusion hML)
      (vertexSchemeInclusion hML).map_le) := by
  rwa [coe_addSingletonsMap, coe_vertexSchemeInclusion]

omit [LinearOrder L.vertices] in
/-- The image of a cell under the inclusion of vertex schemes of a subcomplex `M ≤ L` has the same
points. -/
theorem map_subtype_map_addSingletonsMap_vertexSchemeInclusion
    {M : SimplicialComplex ℝ E} [DecidableEq L.vertices] (hML : M ≤ L) {k : ℕ}
    (s : RealizationCell (addSingletons M.vertices M.vertexScheme.toPreAbstractSimplicialComplex)
      k)
    (hs : Set.InjOn (addSingletonsMap (vertexSchemeInclusion hML)
      (vertexSchemeInclusion hML).map_le) (s.val.val : Set M.vertices)) :
    (s.map (addSingletonsMap (vertexSchemeInclusion hML) (vertexSchemeInclusion hML).map_le)
      hs).val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) =
        s.val.val.map (Function.Embedding.subtype (· ∈ M.vertices)) := by
  ext x
  simp only [Finset.mem_map, RealizationCell.val_val_map, Finset.mem_image, coe_addSingletonsMap,
    coe_vertexSchemeInclusion, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩

omit [LinearOrder K.vertices] in
/-- Let `M ≤ L` be a subcomplex whose vertex order makes the inclusion of vertices strictly
monotone. The chain map of the inclusion sends a chain `c` of the vertex scheme of `M` to a chain
whose coefficient at a cell `t` is that of `c` at the cell `s` with the same points. -/
theorem map_addSingletonsMap_vertexSchemeInclusion_apply_of_map_subtype_eq
    {M : SimplicialComplex ℝ E} [LinearOrder M.vertices] (hML : M ≤ L)
    (hmono : StrictMono (Set.inclusion (vertices_mono hML))) {k : ℕ}
    (c : TauCeti.OrderedSimplicialChain
      (addSingletons M.vertices M.vertexScheme.toPreAbstractSimplicialComplex) ℤ k)
    {s : RealizationCell (addSingletons M.vertices M.vertexScheme.toPreAbstractSimplicialComplex)
      k}
    {t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      k}
    (hst : s.val.val.map (Function.Embedding.subtype (· ∈ M.vertices)) =
      t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices))) :
    TauCeti.OrderedSimplicialChain.map ℤ (addSingletonsMap (vertexSchemeInclusion hML)
      (vertexSchemeInclusion hML).map_le) k c t = c s := by
  have hf := strictMono_addSingletonsMap_vertexSchemeInclusion hML hmono
  have ht : t = s.map _ hf.injective.injOn := RealizationCell.ext
    (Finset.map_injective (Function.Embedding.subtype _)
      (by rw [map_subtype_map_addSingletonsMap_vertexSchemeInclusion, hst]))
  rw [TauCeti.OrderedSimplicialChain.map_eq_lmapDomain_of_strictMonoOn ℤ _
    (fun _ _ => hf.strictMonoOn _), Finsupp.lmapDomain_apply, ht]
  exact Finsupp.mapDomain_apply_of_injective (RealizationCell.map_injective hf.injective) _ s

omit [LinearOrder K.vertices] in
/-- The chain map of the inclusion of vertex schemes of a subcomplex `M ≤ L`, whose vertex order
makes the inclusion of vertices strictly monotone, has coefficient `0` at a cell of the vertex
scheme of `L` whose points do not form a face of `M`. -/
theorem map_addSingletonsMap_vertexSchemeInclusion_apply_eq_zero
    {M : SimplicialComplex ℝ E} [LinearOrder M.vertices] (hML : M ≤ L)
    (hmono : StrictMono (Set.inclusion (vertices_mono hML))) {k : ℕ}
    (c : TauCeti.OrderedSimplicialChain
      (addSingletons M.vertices M.vertexScheme.toPreAbstractSimplicialComplex) ℤ k)
    {t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      k}
    (ht : t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) ∉ M.faces) :
    TauCeti.OrderedSimplicialChain.map ℤ (addSingletonsMap (vertexSchemeInclusion hML)
      (vertexSchemeInclusion hML).map_le) k c t = 0 := by
  have hf := strictMono_addSingletonsMap_vertexSchemeInclusion hML hmono
  rw [TauCeti.OrderedSimplicialChain.map_eq_lmapDomain_of_strictMonoOn ℤ _
    (fun _ _ => hf.strictMonoOn _), Finsupp.lmapDomain_apply]
  refine Finsupp.mapDomain_of_notMem_range _ _ fun ⟨s, hs⟩ => ht ?_
  rw [← hs, map_subtype_map_addSingletonsMap_vertexSchemeInclusion]
  exact map_subtype_mem_faces_of_realizationCell s

/-- Let `M ≤ L` be a finite subcomplex whose vertex order makes the inclusion of vertices strictly
monotone, and `ρ` an `(n + 1)`-simplex of the vertex scheme of a complex `A`. The image in `L` of
the chain that `ρ` induces on `M` has, at an `(n + 1)`-simplex `τ` of `L` that lies in `M` and
whose convex hull lies in that of `ρ`, the coefficient given by the sign comparing `τ` with `ρ`. -/
theorem map_subdivisionChain_single_apply_of_convexHull_subset {A M : SimplicialComplex ℝ E}
    [LinearOrder A.vertices] [LinearOrder M.vertices] (hML : M ≤ L)
    (hmono : StrictMono (Set.inclusion (vertices_mono hML))) (hM : M.faces.Finite)
    (ρ : RealizationCell (addSingletons A.vertices A.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1))
    (τ : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1))
    (hτM : τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) ∈ M.faces)
    (hτρ : convexHull ℝ (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ A.vertices)) : Set E)) :
    TauCeti.OrderedSimplicialChain.map ℤ (addSingletonsMap (vertexSchemeInclusion hML)
      (vertexSchemeInclusion hML).map_le) (n + 1)
        (subdivisionChain A M hM (Finsupp.single ρ 1)) τ =
      simplexSign ℝ (fun i => (τ.vertexEmbedding i : E)) (fun i => (ρ.vertexEmbedding i : E)) := by
  have hs := map_subtype_realizationCellOfMemFaces hτM (by rw [Finset.card_map, τ.property])
  rw [map_addSingletonsMap_vertexSchemeInclusion_apply_of_map_subtype_eq hML hmono _ hs,
    subdivisionChain_apply_of_convexHull_subset hM _ _ ρ (by rwa [hs]), Finsupp.single_eq_same,
    one_mul, funext (coe_vertexEmbedding_eq_of_strictMono hML hmono _ τ hs)]

/-- Let `M ≤ L` be a finite subcomplex whose vertex order makes the inclusion of vertices strictly
monotone, and `ρ` an `(n + 1)`-simplex of the vertex scheme of a complex `A`. The image in `L` of
the chain that `ρ` induces on `M` vanishes at the `(n + 1)`-simplices of `L` whose convex hull does
not lie in that of `ρ`. -/
theorem map_subdivisionChain_single_apply_of_not_subset {A M : SimplicialComplex ℝ E}
    [LinearOrder A.vertices] [LinearOrder M.vertices] (hML : M ≤ L)
    (hmono : StrictMono (Set.inclusion (vertices_mono hML))) (hM : M.faces.Finite)
    (ρ : RealizationCell (addSingletons A.vertices A.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1))
    (τ : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1))
    (hτρ : ¬convexHull ℝ (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ A.vertices)) : Set E)) :
    TauCeti.OrderedSimplicialChain.map ℤ (addSingletonsMap (vertexSchemeInclusion hML)
      (vertexSchemeInclusion hML).map_le) (n + 1)
        (subdivisionChain A M hM (Finsupp.single ρ 1)) τ = 0 := by
  by_cases hτM : τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) ∈ M.faces
  · have hs := map_subtype_realizationCellOfMemFaces hτM (by rw [Finset.card_map, τ.property])
    rw [map_addSingletonsMap_vertexSchemeInclusion_apply_of_map_subtype_eq hML hmono _ hs]
    by_cases hσ : ∃ σ : RealizationCell
        (addSingletons A.vertices A.vertexScheme.toPreAbstractSimplicialComplex) (n + 1),
        convexHull ℝ (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
          convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ A.vertices)) : Set E)
    · obtain ⟨σ, hσ⟩ := hσ
      rw [subdivisionChain_apply_of_convexHull_subset hM _ _ σ (by rwa [hs]),
        Finsupp.single_eq_of_ne (by rintro rfl; exact hτρ hσ), zero_mul]
    · push Not at hσ
      exact subdivisionChain_apply_of_forall_not_subset hM _ _ (by rwa [hs])
  · exact map_addSingletonsMap_vertexSchemeInclusion_apply_eq_zero hML hmono _ hτM

variable (L) in
/-- The linear order on the vertices of `L.restrictConvexHull B` pulled back from that of `L`, so
that the inclusion of vertices is strictly monotone. -/
noncomputable abbrev restrictConvexHullLinearOrder (B : Set E) :
    LinearOrder (L.restrictConvexHull B).vertices :=
  LinearOrder.lift' (Set.inclusion (vertices_mono restrictConvexHull_le))
    (Set.inclusion_injective _)

variable (K L) in
/-- For a `(k + 1)`-simplex `ρ` of the vertex scheme of `K`, the chain induced by `ρ` on the
part of `L` over the closed simplex of `ρ`, read in `L`. With
`Kρ = K.restrictConvexHull (convexHull ℝ ρ)` and `Lρ = L.restrictConvexHull Kρ.space`, ordered as
subcomplexes of `K` and `L` (`restrictConvexHullLinearOrder`), it is the image under the chain map
of the inclusion of `Lρ` into `L` of `subdivisionChain Kρ Lρ _ (single ρ' 1)`, where `ρ'` is `ρ`
as a simplex of the vertex scheme of `Kρ`. -/
noncomputable def faceSubdivisionChain (hL : L.faces.Finite) {k : ℕ}
    (ρ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      (k + 1)) :
    TauCeti.OrderedSimplicialChain
      (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex) ℤ (k + 1) :=
  letI := restrictConvexHullLinearOrder K
    (convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E))
  letI := restrictConvexHullLinearOrder L (K.restrictConvexHull
    (convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E))).space
  TauCeti.OrderedSimplicialChain.map ℤ (addSingletonsMap
      (vertexSchemeInclusion (restrictConvexHull_le (K := L) (B := (K.restrictConvexHull
        (convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) :
          Set E))).space)))
      (vertexSchemeInclusion restrictConvexHull_le).map_le) (k + 1)
    (subdivisionChain _ _ (hL.subset fun _ hs => restrictConvexHull_le hs)
      (Finsupp.single (realizationCellOfMemFaces (mem_restrictConvexHull_faces.2
        ⟨map_subtype_mem_faces_of_realizationCell ρ, subset_rfl⟩)
        (by rw [Finset.card_map, ρ.property])) 1))

variable (K L) in
/-- The chain `faceSubdivisionChain K L hL ρ`, as the definition gives it. -/
theorem faceSubdivisionChain_def (hL : L.faces.Finite) {k : ℕ}
    (ρ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      (k + 1)) :
    faceSubdivisionChain K L hL ρ =
      letI := restrictConvexHullLinearOrder K
        (convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E))
      letI := restrictConvexHullLinearOrder L (K.restrictConvexHull
        (convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E))).space
      TauCeti.OrderedSimplicialChain.map ℤ (addSingletonsMap
          (vertexSchemeInclusion (restrictConvexHull_le (K := L) (B := (K.restrictConvexHull
            (convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) :
              Set E))).space)))
          (vertexSchemeInclusion restrictConvexHull_le).map_le) (k + 1)
        (subdivisionChain _ _ (hL.subset fun _ hs => restrictConvexHull_le hs)
          (Finsupp.single (realizationCellOfMemFaces (mem_restrictConvexHull_faces.2
            ⟨map_subtype_mem_faces_of_realizationCell ρ, subset_rfl⟩)
            (by rw [Finset.card_map, ρ.property])) 1)) := (rfl)

/-- The coefficient of `faceSubdivisionChain K L hL ρ` at a simplex `τ` of `L` whose convex hull
lies in that of `ρ` is the sign comparing the vertices of `τ` with those of `ρ`. -/
theorem faceSubdivisionChain_apply_of_convexHull_subset (hL : L.faces.Finite) {k : ℕ}
    (ρ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      (k + 1))
    (τ : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      (k + 1))
    (hτρ : convexHull ℝ (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)) :
    faceSubdivisionChain K L hL ρ τ =
      simplexSign ℝ (fun i => (τ.vertexEmbedding i : E)) (fun i => (ρ.vertexEmbedding i : E)) := by
  -- The vertex orders of `faceSubdivisionChain`, for the lemmas on its restrictions.
  let := restrictConvexHullLinearOrder K
    (convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E))
  let := restrictConvexHullLinearOrder L (K.restrictConvexHull
    (convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E))).space
  have hρ' := map_subtype_realizationCellOfMemFaces (L := K.restrictConvexHull
    (convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)))
    (mem_restrictConvexHull_faces.2 ⟨map_subtype_mem_faces_of_realizationCell ρ, subset_rfl⟩)
    (by rw [Finset.card_map, ρ.property])
  rw [faceSubdivisionChain_def, map_subdivisionChain_single_apply_of_convexHull_subset
    restrictConvexHull_le (fun _ _ h => h) _ _ τ
    (mem_restrictConvexHull_faces.2 ⟨map_subtype_mem_faces_of_realizationCell τ,
      hτρ.trans (convexHull_subset_space (mem_restrictConvexHull_faces.2
        ⟨map_subtype_mem_faces_of_realizationCell ρ, subset_rfl⟩))⟩) (by rwa [hρ']),
    funext (coe_vertexEmbedding_eq_of_strictMono restrictConvexHull_le (fun _ _ h => h) _ ρ hρ')]

/-- The coefficient of `faceSubdivisionChain K L hL ρ` at a simplex of `L` whose convex hull does
not lie in that of `ρ` is `0`. -/
theorem faceSubdivisionChain_apply_of_not_subset (hL : L.faces.Finite) {k : ℕ}
    (ρ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      (k + 1))
    (τ : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      (k + 1))
    (hτρ : ¬convexHull ℝ (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)) :
    faceSubdivisionChain K L hL ρ τ = 0 := by
  -- The vertex orders of `faceSubdivisionChain`, for the lemmas on its restrictions.
  let := restrictConvexHullLinearOrder K
    (convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E))
  let := restrictConvexHullLinearOrder L (K.restrictConvexHull
    (convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E))).space
  have hρ' := map_subtype_realizationCellOfMemFaces (L := K.restrictConvexHull
    (convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)))
    (mem_restrictConvexHull_faces.2 ⟨map_subtype_mem_faces_of_realizationCell ρ, subset_rfl⟩)
    (by rw [Finset.card_map, ρ.property])
  rw [faceSubdivisionChain_def]
  exact map_subdivisionChain_single_apply_of_not_subset restrictConvexHull_le (fun _ _ h => h) _ _ τ
    (by rwa [hρ'])

open TauCeti.OrderedSimplicialChain in
/-- **The boundary of the induced chain of a top simplex.** Let `L` be a finite subdivision of a
geometric complex `K` that is pure of dimension `n + 2`, and `σ` an `(n + 2)`-simplex of the vertex
scheme of `K`. The boundary of the chain that `σ` induces on `L` is the sum, over the
`(n + 1)`-simplices `ρ` of the vertex scheme of `K`, of the coefficient of `ρ` in the boundary of
`σ` times the chain that `ρ` induces on the part of `L` over `ρ`. -/
theorem boundary_subdivisionChain_single (h : L.IsSubdivision K) (hK : K.IsPure (n + 2))
    (hL : L.faces.Finite)
    (σ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 2)) :
    boundary ℤ (n + 1) (subdivisionChain K L hL (Finsupp.single σ 1)) =
      (boundary ℤ (n + 1) (Finsupp.single σ 1)).sum fun ρ a =>
        a • faceSubdivisionChain K L hL ρ := by
  classical
  ext τ
  rw [Finsupp.sum, _root_.sum_apply]
  simp only [smul_apply, smul_eq_mul]
  by_cases hρ : ∃ ρ ∈ K.faces, ρ.card = n + 2 ∧
      convexHull ℝ (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
        convexHull ℝ (ρ : Set E)
  · obtain ⟨ρ, hρK, hρk, hτρ⟩ := hρ
    obtain ⟨ρ, rfl⟩ := exists_realizationCell_map_subtype_eq hρK hρk
    rw [boundary_subdivisionChain_apply_of_convexHull_subset h hK hL _ τ ρ hτρ,
      Finset.sum_eq_single ρ (fun ρ' _ hne => ?_) (fun hρ => ?_),
      faceSubdivisionChain_apply_of_convexHull_subset hL ρ τ hτρ]
    · rw [faceSubdivisionChain_apply_of_not_subset hL ρ' τ
        (fun hτρ' => hne (realizationCell_eq_of_convexHull_subset τ hτρ' hτρ)), mul_zero]
    · rw [Finsupp.notMem_support_iff.1 hρ, zero_mul]
  · push Not at hρ
    rw [boundary_subdivisionChain_apply_eq_zero h hK hL _ τ hρ]
    refine (Finset.sum_eq_zero fun ρ _ => ?_).symm
    rw [faceSubdivisionChain_apply_of_not_subset hL ρ τ
      (hρ _ (map_subtype_mem_faces_of_realizationCell ρ) (by rw [Finset.card_map, ρ.property])),
      mul_zero]

omit [LinearOrder K.vertices] [LinearOrder L.vertices] in
/-- A cell with one vertex of the vertex scheme of `L` whose convex hull lies in that of a cell with
one vertex of the vertex scheme of `K` has the same point. -/
theorem map_subtype_eq_of_convexHull_subset_zero
    {τ : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      0}
    {ρ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      0}
    (hτρ : convexHull ℝ (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)) :
    τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) =
      ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1
    (show (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices))).card = 1 by
      rw [Finset.card_map, ρ.property])
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1
    (show (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices))).card = 1 by
      rw [Finset.card_map, τ.property])
  rw [hv, hw, Finset.coe_singleton, Finset.coe_singleton, convexHull_singleton,
    convexHull_singleton, Set.singleton_subset_singleton] at hτρ
  rw [hv, hw, hτρ]

omit [LinearOrder K.vertices] [LinearOrder L.vertices] in
/-- A face of `K` with one vertex is a face of every subdivision of `K`. -/
theorem IsSubdivision.mem_faces_of_card_eq_one (h : L.IsSubdivision K) {s : Finset E}
    (hs : s ∈ K.faces) (hs1 : s.card = 1) : s ∈ L.faces := by
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hs1
  exact mem_vertices.1 (h.vertices_subset (mem_vertices.2 hs))

open TauCeti.OrderedSimplicialChain in
/-- **The boundary of the induced chain of an edge.** Let `L` be a finite subdivision of a
geometric complex `K` that is pure of dimension `1`, and `σ` a `1`-simplex of the vertex scheme of
`K`. The boundary of the chain that `σ` induces on `L` is the boundary of `σ`, each vertex of `K`
read as a vertex of `L`. -/
theorem boundary_subdivisionChain_single_zero (h : L.IsSubdivision K) (hK : K.IsPure 1)
    (hL : L.faces.Finite)
    (σ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      1) :
    boundary ℤ 0 (subdivisionChain K L hL (Finsupp.single σ 1)) =
      (boundary ℤ 0 (Finsupp.single σ 1)).sum fun ρ a =>
        Finsupp.single (realizationCellOfMemFaces (h.mem_faces_of_card_eq_one
          (map_subtype_mem_faces_of_realizationCell ρ) (by rw [Finset.card_map, ρ.property]))
          (by rw [Finset.card_map, ρ.property])) a := by
  classical
  ext τ
  rw [Finsupp.sum, _root_.sum_apply]
  -- A cell of `L` is the image of a vertex `ρ` of `K` exactly when its convex hull lies in that of
  -- `ρ`.
  have hiff : ∀ ρ : RealizationCell
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) 0,
      realizationCellOfMemFaces (h.mem_faces_of_card_eq_one
          (map_subtype_mem_faces_of_realizationCell ρ) (by rw [Finset.card_map, ρ.property]))
          (by rw [Finset.card_map, ρ.property]) = τ ↔
        convexHull ℝ (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
          convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) := by
    intro ρ
    have hc := map_subtype_realizationCellOfMemFaces (h.mem_faces_of_card_eq_one
      (map_subtype_mem_faces_of_realizationCell ρ) (by rw [Finset.card_map, ρ.property]))
      (by rw [Finset.card_map, ρ.property])
    refine ⟨fun he => by rw [← he, hc], fun hτρ => RealizationCell.ext
      (Finset.map_injective (Function.Embedding.subtype _) ?_)⟩
    rw [hc]
    exact (map_subtype_eq_of_convexHull_subset_zero hτρ).symm
  by_cases hρ : ∃ ρ ∈ K.faces, ρ.card = 0 + 1 ∧
      convexHull ℝ (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
        convexHull ℝ (ρ : Set E)
  · obtain ⟨ρ, hρK, hρk, hτρ⟩ := hρ
    obtain ⟨ρ, rfl⟩ := exists_realizationCell_map_subtype_eq hρK hρk
    rw [boundary_subdivisionChain_apply_of_convexHull_subset h hK hL _ τ ρ hτρ,
      Finset.sum_eq_single ρ (fun ρ' _ hne => ?_) (fun hρ => ?_)]
    · conv_rhs => rw [← (hiff ρ).2 hτρ, Finsupp.single_eq_same]
      -- Both cells have one vertex, the same point.
      have hpt : (fun i => (τ.vertexEmbedding i : E)) = fun i => (ρ.vertexEmbedding i : E) := by
        funext i
        obtain ⟨v, hv⟩ := Finset.card_eq_one.1
          (show (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices))).card = 1 by
            rw [Finset.card_map, ρ.property])
        have h1 : (τ.vertexEmbedding i : E) ∈
            ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) :=
          map_subtype_eq_of_convexHull_subset_zero hτρ ▸
            Finset.mem_map_of_mem _ (τ.vertexEmbedding_mem i)
        have h2 : (ρ.vertexEmbedding i : E) ∈
            ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) :=
          Finset.mem_map_of_mem _ (ρ.vertexEmbedding_mem i)
        rw [hv, Finset.mem_singleton] at h1 h2
        rw [h1, h2]
      rw [hpt, simplexSign_self, Units.val_one, mul_one]
    · rw [Finsupp.single_eq_of_ne' (fun he => hne
        (realizationCell_eq_of_convexHull_subset τ ((hiff ρ').1 he) hτρ))]
    · rw [Finsupp.notMem_support_iff.1 hρ, Finsupp.single_zero, FunLike.coe_zero, Pi.zero_apply]
  · push Not at hρ
    rw [boundary_subdivisionChain_apply_eq_zero h hK hL _ τ hρ]
    refine (Finset.sum_eq_zero fun ρ _ => ?_).symm
    rw [Finsupp.single_eq_of_ne' (fun he => hρ _ (map_subtype_mem_faces_of_realizationCell ρ)
      (by rw [Finset.card_map, ρ.property]) ((hiff ρ).1 he))]

end Geometry.SimplicialComplex

end
