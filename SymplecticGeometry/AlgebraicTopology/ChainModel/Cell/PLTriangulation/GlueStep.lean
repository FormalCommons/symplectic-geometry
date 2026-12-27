/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.Face
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.GlueStratum
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.GlueVertexEquiv
import SymplecticGeometry.Order.UpperLower.Closure

/-!
# The induction over lower sets of strata

Let `X` be a cell and `T t` a PL triangulation of the face of `X` at `t`, for each stratum `t`.
A PL triangulation `S` of the union of the closed strata over a lower set `D` *restricts to `T`*
(`SymplecticGeometry.PLCell.LowerSetPLTriangulation.RestrictsTo`) when, for each `t ∈ D`, an
equivalence from the vertices of `T t` to those of the subcomplex of `t` in `S` carries the
faces of `T t` onto exactly the faces of that subcomplex and keeps points: barycentric
coordinates pushed forward along it give the same point of `X`.

This file proves the step of Pardon's induction that adds one closed stratum
(`SymplecticGeometry.PLCell.LowerSetPLTriangulation.exists_restrictsTo_Iic_sup`): if `s ∉ D` has
all its strict lower bounds in `D`, `T s` is chain-stratified, and `T s` agrees on each proper
face with the `T t` through `PLCell.faceFaceIso` by an equivalence of vertices that realizes it
(`SymplecticGeometry.PLCell.PLTriangulation.CompatibleOnFace`, in the form of the field
`MFSet.Triangulation.realizes_faceIso`), then a chain-stratified
`S` that restricts to `T` over `D` gives one over `LowerSet.Iic s ⊔ D`. It is
`SymplecticGeometry.PLCell.PLTriangulation.glue` along
`SymplecticGeometry.PLCell.PLTriangulation.glueVertexEquiv`, for the equivalences of the proper
strata of the face that compose each compatibility equivalence with the equivalence of `S`.

Iterating the step gives the whole induction
(`SymplecticGeometry.PLCell.LowerSetPLTriangulation.exists_isChainStratified_restrictsTo`): for
any lower set `D` over which the `T s` are chain-stratified and compatible on proper faces, some
chain-stratified `S` over `D` restricts to `T`. Over the empty lower set this is
`SymplecticGeometry.PLCell.LowerSetPLTriangulation.bot`, and the induction is
`LowerSet.induction_on_Iic_sup` over the finitely many lower sets of strata, which adds one
stratum `s ∉ D` with all its strict lower bounds in `D` at a time.

For `D = LowerSet.Iio ⊤` this gives a chain-stratified PL triangulation of the boundary of `X`
that restricts to `T` on every proper stratum
(`SymplecticGeometry.PLCell.BoundaryPLTriangulation.exists_isChainStratified_restrictsTo`),
through `SymplecticGeometry.PLCell.BoundaryPLTriangulation.equivLowerSetIio`.

## Main definitions

* `SymplecticGeometry.PLCell.LowerSetPLTriangulation.RestrictsTo`: `S` restricts to `T t` on the
  closed stratum of each `t ∈ D`, up to an equivalence of vertices that keeps faces and points;
  `SymplecticGeometry.PLCell.LowerSetPLTriangulation.restrictsTo_iff` unfolds it.

## Main results

* `SymplecticGeometry.PLCell.LowerSetPLTriangulation.RestrictsTo.exists_e_symm_val_eq_mapDomain`:
  when `S` restricts to `T`, the barycentric coordinates in `S` of a point of the face at `t ∈ D`
  are its coordinates in `T t` pushed forward along the equivalence of vertices.
* `SymplecticGeometry.PLCell.LowerSetPLTriangulation.map_trans_le`,
  `SymplecticGeometry.PLCell.LowerSetPLTriangulation.e_eq_e_trans`: a compatibility equivalence
  `ψ` followed by an equivalence `ρ` of `S` carries faces to faces and keeps points; these are the
  hypotheses of `glueVertexEquiv` and `map_glueVertexEquiv_le`. The first uses
  `SymplecticGeometry.OrderedTriangulation.Realizes.map_le`.
* `SymplecticGeometry.PLCell.LowerSetPLTriangulation.restrictsTo_glue`: gluing `T s` to `S` along
  any identification of vertices keeps the property of restricting to `T`.
* `SymplecticGeometry.PLCell.LowerSetPLTriangulation.exists_restrictsTo_Iic_sup`: the inductive
  step.
* `SymplecticGeometry.PLCell.LowerSetPLTriangulation.exists_isChainStratified_restrictsTo`: the
  induction, for every lower set of strata over which the face triangulations are
  chain-stratified and compatible.
* `SymplecticGeometry.PLCell.BoundaryPLTriangulation.exists_isChainStratified_restrictsTo`: the
  case of the boundary, for face triangulations that are chain-stratified and compatible over
  the proper strata.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.7, proof of Lemma 8.7.7][Pardon2016]
  (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open Set AbstractSimplicialComplex

namespace SymplecticGeometry

namespace PLCell

namespace LowerSetPLTriangulation

universe u

variable {X : PLCell.{u}} {D : LowerSet X.Idx}

/-- A PL triangulation `S` of the union of the closed strata over `D` **restricts to** the PL
triangulations `T t` of the faces of `X` when, for each stratum `t ∈ D`, some equivalence `ρ`
from the vertices of `T t` to those of the subcomplex of `t` in `S` carries the faces of `T t`
onto exactly the faces of that subcomplex, and keeps points: a point of the realization of `S`
whose barycentric coordinates are those of a point `x` of the realization of `T t`, pushed forward
along `ρ`, is the point of `X` that `T t` gives for `x`. -/
def RestrictsTo (S : X.LowerSetPLTriangulation D)
    (T : (t : X.Idx) → (X.face t).PLTriangulation) : Prop :=
  ∀ t ∈ D, ∃ ρ : (T t).triangulation.ι ≃ (S.subcomplex t).vertices,
    (T t).triangulation.K.toPreAbstractSimplicialComplex.map
        (fun v => (ρ v : S.triangulation.ι)) = S.subcomplex t ∧
      ∀ (x : Realization (T t).triangulation.K) (y : Realization S.triangulation.K),
        y.val = Finsupp.mapDomain (fun v => (ρ v : S.triangulation.ι)) x.val →
          ((T t).triangulation.e x).val = (S.triangulation.e y).val

/-- `S` restricts to `T` when, for each `t ∈ D`, some equivalence `ρ` from the vertices of `T t`
to those of the subcomplex of `t` in `S` carries the faces of `T t` onto those of the subcomplex
and keeps points. -/
theorem restrictsTo_iff {S : X.LowerSetPLTriangulation D}
    {T : (t : X.Idx) → (X.face t).PLTriangulation} :
    S.RestrictsTo T ↔ ∀ t ∈ D, ∃ ρ : (T t).triangulation.ι ≃ (S.subcomplex t).vertices,
      (T t).triangulation.K.toPreAbstractSimplicialComplex.map
          (fun v => (ρ v : S.triangulation.ι)) = S.subcomplex t ∧
        ∀ (x : Realization (T t).triangulation.K) (y : Realization S.triangulation.K),
          y.val = Finsupp.mapDomain (fun v => (ρ v : S.triangulation.ι)) x.val →
            ((T t).triangulation.e x).val = (S.triangulation.e y).val :=
  Iff.rfl

/-- **Barycentric coordinates of a face point in a triangulation that restricts to `T`.** If `S`
restricts to `T` and `t ∈ D`, then some equivalence `ρ` from the vertices of `T t` to those of the
subcomplex of `t` in `S` carries the faces of `T t` onto exactly those of the subcomplex, and
gives the coordinates in `S` of every point `x` of the face at `t`, seen as a point `y` of the
union of the closed strata over `D`: they are the coordinates of `x` in `T t`, pushed forward
along `ρ` followed by the inclusion of the vertices of the subcomplex. This is the point
condition of `RestrictsTo` read through the inverses of the homeomorphisms of the two
triangulations. -/
theorem RestrictsTo.exists_e_symm_val_eq_mapDomain {S : X.LowerSetPLTriangulation D}
    {T : (t : X.Idx) → (X.face t).PLTriangulation} (hST : S.RestrictsTo T) {t : X.Idx}
    (ht : t ∈ D) :
    ∃ ρ : (T t).triangulation.ι ≃ (S.subcomplex t).vertices,
      (T t).triangulation.K.toPreAbstractSimplicialComplex.map
          (fun v => (ρ v : S.triangulation.ι)) = S.subcomplex t ∧
        ∀ (x : X.face t) (y : unionClosedStrata X.stratum D), y.val = x.val →
          (S.triangulation.e.symm y).val =
            Finsupp.mapDomain (fun v => (ρ v : S.triangulation.ι))
              ((T t).triangulation.e.symm x).val := by
  obtain ⟨ρ, hρK, hρe⟩ := restrictsTo_iff.mp hST t ht
  refine ⟨ρ, hρK, fun x y hxy => ?_⟩
  -- The simplicial map `ρ` realizes the inclusion of the face into the union of the closed strata
  -- over `D`, so it gives the coordinates of the images of the points of the face.
  have h := OrderedTriangulation.realizes_iff.mp (OrderedTriangulation.realizes_of_realizationMap
    (f := fun p : X.face t => (⟨p.val, D.lower p.property ht⟩ : unionClosedStrata X.stratum D))
    (PreAbstractSimplicialComplex.SimplicialMap.ofMapLE (fun v => (ρ v : S.triangulation.ι))
      (hρK.le.trans (S.subcomplex_le t)))
    (fun z => Subtype.ext (hρe z _ (by
      rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
        PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE])))) x
  rw [PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE] at h
  exact (congrArg (fun y => (S.triangulation.e.symm y).val) (Subtype.ext hxy)).trans h

/-! ### The vertex equivalences of the proper strata of the face -/

variable {s : X.Idx} {T : (t : X.Idx) → (X.face t).PLTriangulation}
  {S : X.LowerSetPLTriangulation D} {t : (X.face s).Idx}
  {ψ : ((T s).face t).triangulation.ι ≃ (T t.val).triangulation.ι}
  {ρ : (T t.val).triangulation.ι ≃ (S.subcomplex t.val).vertices}

/-- **A compatibility equivalence followed by one of `S` carries faces to faces**: if `ψ`
realizes the identification `X.faceFaceIso s t` in barycentric coordinates and `ρ` carries faces
of `T t` to faces of the subcomplex of `t` in `S`, then `ψ.trans ρ` carries faces of the
subcomplex of `t` in `T s` to faces of the subcomplex of `t` in `S`. This is the hypothesis `hρs` of
`map_glueVertexEquiv_le`. -/
theorem map_trans_le
    (hψ : ((T s).face t).triangulation.Realizes (T t.val).triangulation ψ (X.faceFaceIso s t))
    (hρ : (T t.val).triangulation.K.toPreAbstractSimplicialComplex.map
        (fun v => (ρ v : S.triangulation.ι)) ≤ S.subcomplex t.val) :
    ((T s).subcomplex t).toComplexOnVertices.toPreAbstractSimplicialComplex.map
        (ψ.trans ρ) ≤
      (S.subcomplex t.val).toComplexOnVertices.toPreAbstractSimplicialComplex := by
  have hψK := hψ.map_le
  rintro _ ⟨σ, hσ, rfl⟩
  beta_reduce
  rw [PreAbstractSimplicialComplex.mem_faces, mem_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.mem_toComplexOnVertices_iff_image_mem]
  -- The complex of the restriction of `T s` to the face at `t` is the subcomplex of `t` on its
  -- vertices by definition (`PLTriangulation.face_triangulation`).
  have h := hρ ⟨σ.image ψ, hψK ⟨σ, hσ, rfl⟩, rfl⟩
  -- `rw [Finset.image_image]` fails here: the domain of `ψ` is that of the subcomplex only up to
  -- unfolding, so the rewritten goal is not type-correct at implicit transparency.
  have e : (σ.image (ψ.trans ρ)).image Subtype.val =
      (σ.image ψ).image (fun v => (ρ v : S.triangulation.ι)) :=
    Finset.image_image.trans ((congrArg (fun g => σ.image (Subtype.val ∘ g))
      (Equiv.coe_trans ψ ρ)).trans
      (Finset.image_image (f := ⇑ψ) (g := fun v => (ρ v : S.triangulation.ι)) (s := σ)).symm)
  exact e ▸ h

/-- **A compatibility equivalence followed by one of `S` keeps points**, when `T s` is
chain-stratified: if `ψ` realizes the identification `X.faceFaceIso s t` in barycentric
coordinates and `ρ` keeps points, then barycentric coordinates `w` on the vertices of the
subcomplex of `t` in `T s`, pushed forward into `T s` by the inclusion and into `S` along
`ψ.trans ρ`, give the same point of `X`. This is the hypothesis `hρ` of `glueVertexEquiv`. -/
theorem e_eq_e_trans (hTs : (T s).IsChainStratified)
    (hψ : ((T s).face t).triangulation.Realizes (T t.val).triangulation ψ (X.faceFaceIso s t))
    (hρ : ∀ (x : Realization (T t.val).triangulation.K) (y : Realization S.triangulation.K),
      y.val = Finsupp.mapDomain (fun v => (ρ v : S.triangulation.ι)) x.val →
        ((T t.val).triangulation.e x).val = (S.triangulation.e y).val)
    (w : ((T s).subcomplex t).vertices →₀ ℝ) (x : Realization (T s).triangulation.K)
    (y : Realization S.triangulation.K) (hx : x.val = Finsupp.mapDomain Subtype.val w)
    (hy : y.val = Finsupp.mapDomain (fun v => ((ψ.trans ρ) v : S.triangulation.ι)) w) :
    ((T s).triangulation.e x).val = (S.triangulation.e y).val := by
  -- The point `p` of the face at `s` that `x` gives lies in the closed stratum of `t`, since the
  -- support of `x` lies on the vertices of the subcomplex of `t`, which is full.
  have hsupp : (x.val.support : Set (T s).triangulation.ι) ⊆ ((T s).subcomplex t).vertices := by
    intro v hv
    rw [Finset.mem_coe, hx] at hv
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
    exact u.property
  have hmem := (hTs.isFull_subcomplex t).mem (support_mem _ x) hsupp
  set p := (T s).triangulation.e x
  have hp : (X.face s).stratum p ≤ t := by
    rw [(T s).stratum_le_iff_support_mem, Homeomorph.symm_apply_apply]
    exact hmem
  let q : (X.face s).face t := ⟨p, hp⟩
  -- Its barycentric coordinates in the restriction of `T s` to the face at `t` are `w`.
  have hw : (((T s).face t).triangulation.e.symm q).val = w := by
    refine Finsupp.mapDomain_injective Subtype.val_injective ?_
    -- The restriction of `T s` to the face at `t` is the restriction of its triangulation to the
    -- subcomplex of `t` by definition (`PLTriangulation.face_triangulation`).
    have h : Finsupp.mapDomain Subtype.val (((T s).face t).triangulation.e.symm q).val =
        ((T s).triangulation.e.symm p).val :=
      (T s).triangulation.restrict_e_symm_val ((T s).subcomplex_le t) ((T s).preimage_Iic t) q
    rw [h, ← hx]
    exact congrArg Subtype.val ((T s).triangulation.e.symm_apply_apply x)
  -- So `X.faceFaceIso s t` sends it to the point of `T t` with coordinates `w` pushed along `ψ`,
  -- which `ρ` identifies with the point of `S` that `y` gives.
  have h := hρ ((T t.val).triangulation.e.symm (X.faceFaceIso s t q)) y (by
    rw [hy, OrderedTriangulation.realizes_iff.mp hψ q, hw]
    -- `⇑(ψ.trans ρ)` is `ρ ∘ ψ`.
    rw [Equiv.coe_trans]
    exact Finsupp.mapDomain_comp (v := w) (f := ⇑ψ)
      (g := fun v => ((ρ v : (S.subcomplex t.val).vertices) : S.triangulation.ι)))
  rw [Homeomorph.apply_symm_apply, faceFaceIso_apply_coe] at h
  exact h

/-! ### The inductive step -/

/-- **The glued triangulation restricts to `T`** when `S` does. Let `s ∉ D` be a stratum all of
whose strict lower bounds lie in `D`. Gluing `T s` to `S` along any `φ`
(`PLCell.PLTriangulation.glue`) gives a PL triangulation of the union of the closed strata over
`LowerSet.Iic s ⊔ D` that restricts to `T` if `S` restricts to `T` over `D`: at `s` by
`glueSubcomplexEquivSelf`, and at `t ∈ D` by the equivalence of `S` followed by
`glueSubcomplexEquivOfMem`. -/
theorem restrictsTo_glue {φ : ((T s).lowerSetSubcomplex (LowerSet.Iio ⊤)).vertices ≃
      (S.lowerSetSubcomplex (LowerSet.Iio s)).vertices}
    (hs : s ∉ D) (hD : ∀ t < s, t ∈ D) (hTs : (T s).IsChainStratified)
    (hφ : (((T s).lowerSetSubcomplex (LowerSet.Iio ⊤)).toComplexOnVertices
        |>.toPreAbstractSimplicialComplex |>.map φ) ≤
      (S.lowerSetSubcomplex (LowerSet.Iio s)).toComplexOnVertices.toPreAbstractSimplicialComplex)
    (he : ∀ (w : ((T s).lowerSetSubcomplex (LowerSet.Iio ⊤)).vertices →₀ ℝ)
      (x : Realization (T s).triangulation.K) (y : Realization S.triangulation.K),
      x.val = Finsupp.mapDomain Subtype.val w →
        y.val = Finsupp.mapDomain (fun v => (φ v : S.triangulation.ι)) w →
          ((T s).triangulation.e x).val = (S.triangulation.e y).val)
    (hST : S.RestrictsTo T) : (PLTriangulation.glue hs hD hTs hφ he).RestrictsTo T := by
  refine restrictsTo_iff.mpr fun t ht => ?_
  by_cases hts : t = s
  · subst hts
    refine ⟨PLTriangulation.glueSubcomplexEquivSelf hs hD hTs hφ he, ?_,
      fun x z hz => (PLTriangulation.glue_e_eq_e_self hs hD hTs hφ he x z hz).symm⟩
    refine Eq.trans ?_ (PLTriangulation.glue_subcomplex_self hs hD hTs hφ he).symm
    exact PreAbstractSimplicialComplex.map_congr fun v _ =>
      PLTriangulation.coe_glueSubcomplexEquivSelf_apply hs hD hTs hφ he v
  have htD : t ∈ D := by
    rcases LowerSet.mem_sup_iff.mp ht with ht | ht
    · exact hD t (lt_of_le_of_ne (LowerSet.mem_Iic_iff.mp ht) hts)
    · exact ht
  obtain ⟨ρ, hρK, hρe⟩ := restrictsTo_iff.mp hST t htD
  refine ⟨ρ.trans (PLTriangulation.glueSubcomplexEquivOfMem hs hD hTs hφ he htD), ?_,
    fun x z hz => ?_⟩
  · -- The faces of `T t` go to faces of the subcomplex of `t` in `S`, whose image under the
    -- injection of the vertices of `S` is the subcomplex of `t` in the glued triangulation.
    refine Eq.trans ?_ (PLTriangulation.glue_subcomplex_of_mem hs hD hTs hφ he htD).symm
    conv_rhs => rw [← hρK]
    refine Eq.trans ?_ (PreAbstractSimplicialComplex.map_map _ _).symm
    exact PreAbstractSimplicialComplex.map_congr fun v _ =>
      PLTriangulation.coe_glueSubcomplexEquivOfMem_apply hs hD hTs hφ he htD (ρ v)
  · -- The coordinates of `x` pushed along `ρ` are those of a point `y` of the realization of
    -- `S`, since `ρ` carries faces to faces; `y` gives the point of `x`, and that of `z`.
    let f := PreAbstractSimplicialComplex.SimplicialMap.ofMapLE
      (fun v => (ρ v : S.triangulation.ι)) (hρK.le.trans (S.subcomplex_le t))
    have hy : (f.realizationMap x).val =
        Finsupp.mapDomain (fun v => (ρ v : S.triangulation.ι)) x.val := by
      rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
        PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE]
    refine (hρe x _ hy).trans (PLTriangulation.glue_e_eq_e_of_mem hs hD hTs hφ he htD
      (Finsupp.mapDomain ρ x.val) _ z ?_ ?_).symm
    · -- The coercion of `ρ` to the vertices of `S` is `Subtype.val` after `ρ` by definition.
      rw [hy, ← Finsupp.mapDomain_comp]
      rfl
    · -- The coercion of `ρ.trans g` is that of `g` after `ρ` by definition.
      rw [hz, ← Finsupp.mapDomain_comp]
      rfl

/-- **One step of the induction over lower sets of strata.** Let `s ∉ D` be a stratum all of
whose strict lower bounds lie in `D`, let `T s` be chain-stratified, and suppose that for each
proper stratum `t` of the face at `s`, an equivalence of vertices `ψ` realizes the identification
`X.faceFaceIso s t` of the restriction of `T s` to the face at `t` with `T t`. Then a
chain-stratified PL triangulation `S` of the union of the closed strata over `D` that restricts
to `T` gives one over `LowerSet.Iic s ⊔ D`: the triangulation `PLCell.PLTriangulation.glue` of
`T s` and `S` along `glueVertexEquiv`, for the composites `ψ.trans ρ` of the `ψ` with the
equivalences `ρ` of `S`. -/
theorem exists_restrictsTo_Iic_sup (hs : s ∉ D) (hD : ∀ t < s, t ∈ D)
    (hTs : (T s).IsChainStratified)
    (hcompat : ∀ t : (X.face s).Idx, t < ⊤ → (T s).CompatibleOnFace t (T t.val))
    (hS : S.IsChainStratified) (hST : S.RestrictsTo T) :
    ∃ S' : X.LowerSetPLTriangulation (LowerSet.Iic s ⊔ D), S'.IsChainStratified ∧
      S'.RestrictsTo T := by
  have hD' : ∀ t : (X.face s).Idx, t < ⊤ → t.val ∈ D := fun t ht =>
    hD _ (lt_of_le_of_ne t.property fun h => ht.ne (Subtype.ext h))
  choose ψ hψ using fun t ht =>
    OrderedTriangulation.isVertexRealized_def.mp
      (PLTriangulation.compatibleOnFace_iff.mp (hcompat t ht))
  choose ρ hρK hρe using restrictsTo_iff.mp hST
  let ρ' : ∀ t : (X.face s).Idx, t < ⊤ →
      (((T s).subcomplex t).vertices ≃ (S.subcomplex t.val).vertices) := fun t ht =>
    (ψ t ht).trans (ρ t.val (hD' t ht))
  have hρ' := fun t ht => e_eq_e_trans hTs (hψ t ht) (hρe t.val (hD' t ht))
  have hφ := PLTriangulation.map_glueVertexEquiv_le ρ' hρ' fun t ht =>
    map_trans_le (hψ t ht) (hρK t.val (hD' t ht)).le
  have he := PLTriangulation.e_eq_e_glueVertexEquiv ρ' hρ' hTs
  exact ⟨PLTriangulation.glue hs hD hTs hφ he,
    PLTriangulation.isChainStratified_glue _ _ _ _ _ hS, restrictsTo_glue hs hD hTs hφ he hST⟩

/-! ### The induction over lower sets -/

/-- **Chain-stratified PL triangulations of every union of closed strata that restrict to given
face triangulations.** Let `T t` be a PL triangulation of the face of `X` at each stratum `t`, and
let `D` be a lower set of strata such that each `T s` with `s ∈ D` is chain-stratified and agrees
on each proper face of the face at `s` with the `T t` through `X.faceFaceIso` by an equivalence of
vertices that realizes it. Then some chain-stratified PL triangulation of the union of the closed
strata over `D` restricts to `T`. The proof is an induction over the finitely many lower sets of
strata (`LowerSet.induction_on_Iic_sup`): over `⊥` it is `LowerSetPLTriangulation.bot`, and
`exists_restrictsTo_Iic_sup` adds the closed stratum of an `s ∉ D` whose strict lower bounds lie
in `D`. For `D ≤ LowerSet.Iio ⊤` the hypotheses concern only the proper faces. -/
theorem exists_isChainStratified_restrictsTo (D : LowerSet X.Idx)
    (hT : ∀ s ∈ D, (T s).IsChainStratified)
    (hcompat : ∀ s ∈ D, ∀ t : (X.face s).Idx, t < ⊤ → (T s).CompatibleOnFace t (T t.val)) :
    ∃ S : X.LowerSetPLTriangulation D, S.IsChainStratified ∧ S.RestrictsTo T := by
  induction D using LowerSet.induction_on_Iic_sup with
  | bot =>
    exact ⟨bot X, isChainStratified_bot X,
      restrictsTo_iff.mpr fun t ht => (LowerSet.notMem_bot ht).elim⟩
  | step D s hs hD ih =>
    have hle : D ≤ LowerSet.Iic s ⊔ D := le_sup_right
    have hsD : s ∈ LowerSet.Iic s ⊔ D := by simp
    obtain ⟨S, hS, hST⟩ := ih (fun t ht => hT t (hle ht)) fun t ht => hcompat t (hle ht)
    exact exists_restrictsTo_Iic_sup hs hD (hT s hsD) (hcompat s hsD) hS hST

end LowerSetPLTriangulation

namespace BoundaryPLTriangulation

universe u

variable {X : PLCell.{u}}

/-- **A chain-stratified PL triangulation of the boundary that restricts to given face
triangulations.** Let `T t` be a PL triangulation of the face of `X` at each stratum `t`, such
that each `T s` with `s < ⊤` is chain-stratified and agrees on each proper face of the face at
`s` with the `T t` through `X.faceFaceIso` by an equivalence of vertices that realizes it. Then
some chain-stratified PL triangulation `B` of the boundary of `X` restricts to `T`: for each
`s < ⊤`, an equivalence from the vertices of `T s` to those of the subcomplex of `s` in `B`
carries the complex of `T s` onto that subcomplex and keeps points. It is
`LowerSetPLTriangulation.exists_isChainStratified_restrictsTo` for `LowerSet.Iio ⊤`, carried back
along `equivLowerSetIio`. -/
theorem exists_isChainStratified_restrictsTo {T : (t : X.Idx) → (X.face t).PLTriangulation}
    (hT : ∀ s < ⊤, (T s).IsChainStratified)
    (hcompat : ∀ s < ⊤, ∀ t : (X.face s).Idx, t < ⊤ → (T s).CompatibleOnFace t (T t.val)) :
    ∃ B : X.BoundaryPLTriangulation, B.IsChainStratified ∧ (equivLowerSetIio B).RestrictsTo T := by
  obtain ⟨S, hS, hST⟩ := LowerSetPLTriangulation.exists_isChainStratified_restrictsTo
    (LowerSet.Iio ⊤) (fun s hs => hT s (LowerSet.mem_Iio_iff.mp hs))
    fun s hs => hcompat s (LowerSet.mem_Iio_iff.mp hs)
  exact ⟨equivLowerSetIio.symm S, isChainStratified_equivLowerSetIio_symm_iff.mpr hS,
    by rwa [Equiv.apply_symm_apply]⟩

end BoundaryPLTriangulation

end PLCell

end SymplecticGeometry

end
