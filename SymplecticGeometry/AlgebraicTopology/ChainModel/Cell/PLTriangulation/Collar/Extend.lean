/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoFace
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.Collar.Glue
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.GlueStep
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoVertex

/-!
# Extending a PL triangulation of the boundary over a collared cell

Let `X` be a cell with a collar `c` of its boundary and `T` a PL triangulation of the boundary.
The triangulation of `X` glued from the collar's prism and the rest of the cell
(`SymplecticGeometry.PLCell.BoundaryCollar.glueData`, in `Collar/Glue.lean`) has level `0` of the
prism as a subcomplex whose polyhedron is the boundary, and an order isomorphism of its vertices
with those of `T.triangulation` carries its faces onto those of `T` and induces the identity of
the boundary. So `SymplecticGeometry.PLCell.PLTriangulation.ofBoundaryEquiv` (in
`Cell/PLTriangulation/Boundary.lean`) makes it a PL triangulation of `X` whose restriction to
the boundary is `T`, up to that isomorphism.

Since every collared cell has a collar of its boundary, and data for the gluing always exist
(`SymplecticGeometry.PLCell.BoundaryCollar.exists_isPLMap_id_glueData_triangulation`), every PL
triangulation of the boundary of a collared cell extends to a PL triangulation of the cell
(`SymplecticGeometry.PLCell.IsCollared.exists_triangulation_extending`). The two have different
vertex types, so "extends" says that an order isomorphism of the vertices of the boundary
subcomplex with those of `T` carries the faces and the stratum subcomplexes of the restriction to
the boundary onto those of `T`, and induces the identity of the boundary. The boundary subcomplex
of the extension is moreover full in its complex, since level `0` of the glued triangulation is
(`SymplecticGeometry.PLCell.BoundaryCollar.isFull_glueDataLevelZero`). The proof needs
no separate case for an empty boundary: then level `0` of the glued triangulation is empty.

This is the extension of triangulations in Pardon's proof of [Pardon2016, Lemma 8.7.7]: the
collar is triangulated as a product, with the given triangulation of the boundary at one end, and
glued to a triangulation of the rest of the cell.

When the triangulation `B` of the boundary is chain-stratified and restricts to PL triangulations
`T t` of the faces of `X` (`SymplecticGeometry.PLCell.LowerSetPLTriangulation.RestrictsTo`), the
extension is chain-stratified, since its boundary subcomplex is full and its restriction to the
boundary is chain-stratified like `B` (`IsChainStratified.of_vertexEquiv`, in the namespace
`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation`),
and its face at each stratum `s < ⊤` is identified with `T s` by an equivalence of vertices that
realizes the identity of points
(`SymplecticGeometry.PLCell.IsCollared.exists_isChainStratified_realizes_face`). That
equivalence sends a vertex of the face to the vertex of `T s` whose image under the equivalence
of the restriction property is its image under the order isomorphism of the extension; that it
is onto follows from `SymplecticGeometry.PLCell.Iso.vertexMap_surjective`.

## Main results

* `SymplecticGeometry.PLCell.IsCollared.exists_triangulation_extending`: a PL triangulation of the
  boundary of a collared cell extends over the cell, with a full boundary subcomplex.
* `IsChainStratified.of_vertexEquiv`, in the namespace
  `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation`: chain-stratification passes
  back along an equivalence of vertices that matches the complexes and the subcomplexes of the
  strata.
* `SymplecticGeometry.PLCell.IsCollared.exists_isChainStratified_realizes_face`: a collared cell
  has a chain-stratified PL triangulation whose faces at the proper strata are identified, by
  equivalences of vertices, with given triangulations of the faces to which a chain-stratified
  triangulation of the boundary restricts.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7
* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
-/

public section

noncomputable section

namespace SymplecticGeometry

open CategoryTheory Set AbstractSimplicialComplex OrderedTriangulation

namespace OrderedTriangulation.StratifiedPLTriangulation

/-- **Chain-stratification passes back along an equivalence of vertices.** Let `T` and `T'` be
stratified PL triangulations whose strata are indexed by the same preorder, and `g` an
equivalence of their vertices that carries the faces of the triangulating complex of `T` onto
those of `T'` and the subcomplex of each stratum in `T` onto that in `T'`. If `T'` is
chain-stratified, so is `T`. -/
theorem IsChainStratified.of_vertexEquiv
    {M N I : Type*} [TopologicalSpace M] [TopologicalSpace N] [Preorder I]
    {t : OrderedTriangulation M} {t' : OrderedTriangulation N} {stratum : M → I}
    {stratum' : N → I} {T : t.StratifiedPLTriangulation stratum}
    {T' : t'.StratifiedPLTriangulation stratum'} (hT' : T'.IsChainStratified)
    (g : T.triangulation.ι ≃ T'.triangulation.ι)
    (hK : T.triangulation.K.toPreAbstractSimplicialComplex.map g.toEmbedding =
      T'.triangulation.K.toPreAbstractSimplicialComplex)
    (hS : ∀ s, (T.subcomplex s).map g.toEmbedding = T'.subcomplex s) :
    T.IsChainStratified := by
  classical
  rw [isChainStratified_iff_exists_mem_subcomplex] at hT' ⊢
  have hmap : ∀ (P : PreAbstractSimplicialComplex T.triangulation.ι) (σ : Finset _),
      σ.map g.toEmbedding ∈ P.map g.toEmbedding ↔ σ ∈ P := fun P σ => by
    rw [Equiv.coe_toEmbedding, PreAbstractSimplicialComplex.mem_map_equiv_iff, Finset.map_map]
    simp
  intro σ hσ
  obtain ⟨w, hw, hmem⟩ := hT' (σ.map g.toEmbedding) (hK ▸ (hmap _ σ).mpr hσ)
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
  refine ⟨v, hv, ?_⟩
  have hvs : T'.vertexStratum (g.toEmbedding v) ≤ T.vertexStratum v := by
    rw [T'.vertexStratum_le_iff, ← hS, ← Finset.map_singleton, hmap]
    exact T.vertexStratum_le_iff.mp le_rfl
  exact T.subcomplex_mono hvs ((hmap _ σ).mp (hS _ ▸ hmem))

end OrderedTriangulation.StratifiedPLTriangulation

namespace PLCell

universe u

/-- **Extension of a PL triangulation of the boundary over a collared cell.** For a collared cell
`X` and a PL triangulation `T` of its boundary there is a PL triangulation `T'` of `X` that
restricts to `T` on the boundary: an order isomorphism `F` from the vertices of the subcomplex
of `T'` over the strata below the greatest one to those of `T` carries the faces of the
restriction of `T'` to the boundary onto those of `T`, the piecewise-linear homeomorphism it
induces is the identity of the boundary, and it carries the subcomplex of each stratum in the
restriction onto that in `T`. Moreover that boundary subcomplex is full in the complex of `T'`:
a simplex of `T'` all of whose vertices lie on the boundary is a simplex of it. -/
theorem IsCollared.exists_triangulation_extending {X : PLCell.{u}} (hX : X.IsCollared)
    (T : X.BoundaryPLTriangulation) :
    ∃ (T' : X.PLTriangulation)
      (F : (T'.lowerSetSubcomplex (LowerSet.Iio ⊤)).vertices ≃o T.triangulation.ι)
      (hK : PreAbstractSimplicialComplex.map
          ((T'.restrictBoundary (T'.lowerSetSubcomplex_le _)
            T'.boundary_eq_image_lowerSetSubcomplex).triangulation.K.toPreAbstractSimplicialComplex)
          F.toEquiv.toEmbedding = T.triangulation.K.toPreAbstractSimplicialComplex),
      ⇑(PLHomeomorph.ofVertexEquiv (s := (T'.restrictBoundary (T'.lowerSetSubcomplex_le _)
        T'.boundary_eq_image_lowerSetSubcomplex).triangulation)
        (t := T.triangulation) F.toEquiv hK) = id ∧
      (∀ s, ((T'.restrictBoundary (T'.lowerSetSubcomplex_le _)
        T'.boundary_eq_image_lowerSetSubcomplex).subcomplex s).map
          F.toEquiv.toEmbedding = T.subcomplex s) ∧
      (T'.lowerSetSubcomplex (LowerSet.Iio ⊤)).IsFull
        T'.triangulation.K.toPreAbstractSimplicialComplex := by
  classical
  obtain ⟨c⟩ := hX.nonempty_boundaryCollar
  obtain ⟨r, G, hG, haffG, N, R, hGN, hGc, hRf, hRQ, hRN, -⟩ :=
    c.exists_isPLMap_id_glueData_triangulation T
  -- The glued triangulation, with level `0` as a full subcomplex whose polyhedron is the
  -- boundary.
  obtain ⟨T', P, hP, hA, F, hK, hF, hS, hfull⟩ : ∃ (T' : X.PLTriangulation)
      (P : PreAbstractSimplicialComplex T'.triangulation.ι)
      (hP : P ≤ T'.triangulation.K.toPreAbstractSimplicialComplex)
      (hA : X.boundary = T'.triangulation.e '' realizationPolyhedron T'.triangulation.K P)
      (F : P.vertices ≃o T.triangulation.ι)
      (hK : (T'.restrictBoundary hP hA).triangulation.K.toPreAbstractSimplicialComplex.map
          F.toEquiv.toEmbedding = T.triangulation.K.toPreAbstractSimplicialComplex),
      ⇑(PLHomeomorph.ofVertexEquiv (s := (T'.restrictBoundary hP hA).triangulation)
        (t := T.triangulation) F.toEquiv hK) = id ∧
      (∀ s, ((T'.restrictBoundary hP hA).subcomplex s).map F.toEquiv.toEmbedding =
        T.subcomplex s) ∧
      P.IsFull T'.triangulation.K.toPreAbstractSimplicialComplex :=
    ⟨PLTriangulation.ofBoundaryEquiv
      (c.isPLMap_id_glueData_triangulation_symm r hGN hGc hRf hRQ hRN)
      (c.glueDataLevelZero_le r hGN hGc hRf hRQ hRN)
      (c.boundary_eq_image_e_realizationPolyhedron_glueDataLevelZero r hGN hGc hRf hRQ hRN)
      (c.glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN).toEquiv
      (c.map_glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN)
      (c.coe_ofVertexEquiv_glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN), _,
      c.glueDataLevelZero_le r hGN hGc hRf hRQ hRN,
      c.boundary_eq_image_e_realizationPolyhedron_glueDataLevelZero r hGN hGc hRf hRQ hRN,
      c.glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN,
      c.map_glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN,
      c.coe_ofVertexEquiv_glueDataLevelZeroOrderIso r hGN hGc hRf hRQ hRN, fun s => by
        rw [Equiv.coe_toEmbedding]
        exact PLTriangulation.map_restrictBoundary_ofBoundaryEquiv_subcomplex _ _ _ _ _ _ s,
      c.isFull_glueDataLevelZero r hGN hGc hRf hRQ hRN⟩
  obtain rfl :=
    T'.eq_lowerSetSubcomplex _ hP (X.boundary_eq_preimage_lowerSet_Iio.symm.trans hA)
  exact ⟨T', F, hK, hF, hS, hfull⟩

/-- **A collared cell has a chain-stratified triangulation that restricts to given triangulations
of its proper faces.** Let `X` be a collared cell, `T t` a PL triangulation of the face of `X`
at each stratum `t`, and `B` a chain-stratified PL triangulation of the boundary of `X` that
restricts to the `T t` (`LowerSetPLTriangulation.RestrictsTo`, read through
`BoundaryPLTriangulation.equivLowerSetIio`). Then some chain-stratified PL triangulation `Q` of
`X` agrees with `T s` on the face at every stratum `s < ⊤`: an equivalence of the vertices of the
face of `Q` at `s` with those of `T s` realizes (`OrderedTriangulation.Realizes`) the
isomorphism from that face to `(T s).toPLCell` whose map of points is the identity. That
isomorphism is the inverse of the face of `Q.isoToPLCell` at `s`, after the identification of
the faces at `s` and at its image under the identity of the strata, followed by
`(T s).isoToPLCell`, as in `MFSet.triangulatedFaceIso`. -/
theorem IsCollared.exists_isChainStratified_realizes_face {X : PLCell.{u}} (hX : X.IsCollared)
    (T : (t : X.Idx) → (X.face t).PLTriangulation) (B : X.BoundaryPLTriangulation)
    (hB : B.IsChainStratified)
    (hBT : (BoundaryPLTriangulation.equivLowerSetIio B).RestrictsTo T) :
    ∃ Q : X.PLTriangulation, Q.IsChainStratified ∧ ∀ s < ⊤,
      ∃ e : (Q.toPLCell.face s).triangulation.ι ≃ (T s).toPLCell.triangulation.ι,
        (Q.toPLCell.face s).triangulation.Realizes (T s).toPLCell.triangulation e
          (eqToHom (congrArg Q.toPLCell.face
              (by rw [PLTriangulation.isoToPLCell_idxIso, OrderIso.refl_apply])) ≫
            inv (Iso.face Q.isoToPLCell s) ≫ (T s).isoToPLCell) := by
  classical
  obtain ⟨Q, F, hK, hF, hS, hfull⟩ := hX.exists_triangulation_extending B
  -- `hS` is stated with `F.toEmbedding`, which is `F.toEquiv.toEmbedding` by definition.
  have hR := hB.of_vertexEquiv F.toEquiv hK fun s => by exact hS s
  refine ⟨Q, Q.isChainStratified_of_restrictBoundary _ _ hfull hR, fun s hs => ?_⟩
  set φ : Q.toPLCell.face s ⟶ (T s).toPLCell := eqToHom (congrArg Q.toPLCell.face
      (by rw [PLTriangulation.isoToPLCell_idxIso, OrderIso.refl_apply])) ≫
    inv (Iso.face Q.isoToPLCell s) ≫ (T s).isoToPLCell with hφdef
  have hφ : ∀ x, (φ x).val = x.val := fun x => by
    rw [hφdef, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      PLTriangulation.isoToPLCell_apply, Iso.inv_face_apply_coe,
      eqToHom_face_apply_coe (by rw [PLTriangulation.isoToPLCell_idxIso]; rfl),
      PLTriangulation.inv_isoToPLCell_apply]
  -- Read the restriction property in `B` itself: the transport `equivLowerSetIio` keeps the
  -- vertices and carries the triangulation along the identity of points.
  rw [BoundaryPLTriangulation.equivLowerSetIio_apply] at hBT
  obtain ⟨ρ, -, hρ⟩ :=
    hBT.exists_e_symm_val_eq_mapDomain (t := s) (LowerSet.mem_Iio_iff.mpr hs)
  set R := Q.restrictBoundary (Q.lowerSetSubcomplex_le _) Q.boundary_eq_image_lowerSetSubcomplex
  -- The vertices of the face of `Q` at `s` are vertices of the boundary subcomplex.
  have hsub : ∀ v : (Q.toPLCell.face s).triangulation.ι,
      Q.toPLCell.faceVertexEmb s v ∈ (Q.lowerSetSubcomplex (LowerSet.Iio ⊤)).vertices :=
    fun v => by
      rw [faceVertexEmb_apply]
      exact PreAbstractSimplicialComplex.vertices_mono
        (Q.subcomplex_le_lowerSetSubcomplex (LowerSet.mem_Iio_iff.mpr hs)) v.property
  let j :
      (Q.toPLCell.face s).triangulation.ι → (Q.lowerSetSubcomplex (LowerSet.Iio ⊤)).vertices :=
    fun v => ⟨Q.toPLCell.faceVertexEmb s v, hsub v⟩
  have hj : Function.Injective j := fun v w h =>
    (Q.toPLCell.faceVertexEmb s).injective (by
      have h' := congrArg Subtype.val h
      exact h')
  have hbd : ∀ x : Q.toPLCell.face s, x.val ∈ X.boundary := fun x => by
    rw [X.boundary_eq_preimage_lowerSet_Iio]
    exact lt_of_le_of_lt x.property hs
  let ρ' : (T s).triangulation.ι → B.triangulation.ι := fun v => (ρ v).val
  -- The coordinates of a point of the face in `T s`, pushed into `B` along `ρ`, are its
  -- coordinates in the face of `Q`, pushed into `B` along the inclusion and `F`.
  have key : ∀ x : Q.toPLCell.face s,
      Finsupp.mapDomain ρ' ((T s).triangulation.e.symm (φ x)).val =
        Finsupp.mapDomain (F ∘ j) ((Q.toPLCell.face s).triangulation.e.symm x).val := by
    intro x
    set b : X.boundary := ⟨x.val, hbd x⟩
    have h1 := hρ (φ x) (X.boundaryPLHomeomorphLowerSetIio b) (by
      rw [coe_boundaryPLHomeomorphLowerSetIio_apply, hφ])
    have h2 := congrArg (fun z => (B.triangulation.e.symm z).val)
      (X.boundaryPLHomeomorphLowerSetIio.toHomeomorph.symm_apply_apply b)
    have h3 : (B.triangulation.e.symm b).val =
        Finsupp.mapDomain F (R.triangulation.e.symm b).val := by
      have := OrderedTriangulation.PLHomeomorph.e_symm_ofVertexEquiv_apply_val
        (s := R.triangulation) (t := B.triangulation) F.toEquiv hK b
      rwa [hF, id] at this
    have h4 : Finsupp.mapDomain j ((Q.toPLCell.face s).triangulation.e.symm x).val =
        (R.triangulation.e.symm b).val := by
      refine Finsupp.mapDomain_injective Subtype.val_injective ?_
      refine (Finsupp.mapDomain_comp (f := j) (g := Subtype.val)).symm.trans ?_
      exact (PLCell.face_e_symm_val x).trans
        (Q.triangulation.restrict_e_symm_val _ Q.boundary_eq_image_lowerSetSubcomplex b).symm
    -- The left side of `h1` is that of `h2` by the definitions of the transports
    -- `StratifiedPLTriangulation.map` and `OrderedTriangulation.map`, which state no lemma for
    -- the inverse of the transported homeomorphism.
    refine h1.symm.trans (h2.trans (h3.trans ?_))
    rw [← h4]
    exact (Finsupp.mapDomain_comp (f := j) (g := F)).symm
  -- Each vertex of the face of `Q` goes, along the inclusion and `F`, to a vertex in the image
  -- of `ρ`: compare the supports of the two sides of `key` at the point of the vertex.
  have hmem : ∀ v, ∃ u, ρ' u = F (j v) := fun v => by
    obtain ⟨x, hx, -⟩ := (Q.toPLCell.face s).exists_support_eq
      ((Q.toPLCell.face s).triangulation.K.singleton_mem v)
    have h := congrArg Finsupp.support (key x)
    rw [Finsupp.mapDomain_support_of_injective (F.injective.comp hj), hx,
      Finset.image_singleton] at h
    obtain ⟨u, -, hu⟩ :=
      Finset.mem_image.mp (Finsupp.mapDomain_support (h ▸ Finset.mem_singleton_self _))
    exact ⟨u, hu⟩
  let g : (Q.toPLCell.face s).triangulation.ι → (T s).triangulation.ι :=
    fun v => (hmem v).choose
  have hg : ∀ v, ρ' (g v) = F (j v) := fun v => (hmem v).choose_spec
  have hρ' : Function.Injective ρ' := Subtype.val_injective.comp ρ.injective
  have hgr : (Q.toPLCell.face s).triangulation.Realizes (T s).toPLCell.triangulation g φ :=
    OrderedTriangulation.realizes_iff.mpr fun x => by
      refine Finsupp.mapDomain_injective hρ' ?_
      refine (key x).trans ((congrArg (Finsupp.mapDomain · _) (funext hg).symm).trans ?_)
      exact Finsupp.mapDomain_comp (f := g) (g := ρ')
  have hginj : Function.Injective g := fun v w h => hj (F.injective (by
    have h' := congrArg ρ' h
    rwa [hg, hg] at h'))
  exact ⟨Equiv.ofBijective g ⟨hginj, Iso.vertexMap_surjective φ (φ := ⟨g, hginj⟩) hgr⟩,
    hgr⟩

end PLCell

end SymplecticGeometry

end
