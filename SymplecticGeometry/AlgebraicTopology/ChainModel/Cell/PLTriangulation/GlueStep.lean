/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.Face
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.GlueStratum
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.GlueVertexEquiv

/-!
# One step of the induction over lower sets of strata

Let `X` be a cell and `T t` a PL triangulation of the face of `X` at `t`, for each stratum `t`.
A PL triangulation `S` of the union of the closed strata over a lower set `D` *restricts to `T`*
(`SymplecticGeometry.PLCell.LowerSetPLTriangulation.RestrictsTo`) when, for each `t ∈ D`, an
equivalence from the vertices of `T t` to those of the subcomplex of `t` in `S` carries faces to
faces and keeps points: barycentric coordinates pushed forward along it give the same point of `X`.

This file proves the step of Pardon's induction that adds one closed stratum
(`SymplecticGeometry.PLCell.LowerSetPLTriangulation.exists_restrictsTo_Iic_sup`): if `s ∉ D` has
all its strict lower bounds in `D`, `T s` is chain-stratified, and `T s` agrees on each proper
face with the `T t` through `PLCell.faceFaceIso` by an equivalence of vertices that realizes it
(in the form of the field `MFSet.Triangulation.e_symm_faceIso_apply_val`), then a chain-stratified
`S` that restricts to `T` over `D` gives one over `LowerSet.Iic s ⊔ D`. It is
`SymplecticGeometry.PLCell.PLTriangulation.glue` along
`SymplecticGeometry.PLCell.PLTriangulation.glueVertexEquiv`, for the equivalences of the proper
strata of the face assembled from the compatibility equivalences and those of `S`
(`SymplecticGeometry.PLCell.LowerSetPLTriangulation.faceVertexEquiv`).

## Main definitions

* `SymplecticGeometry.PLCell.LowerSetPLTriangulation.RestrictsTo`: `S` restricts to `T t` on the
  closed stratum of each `t ∈ D`, up to an equivalence of vertices that keeps faces and points.
* `SymplecticGeometry.PLCell.LowerSetPLTriangulation.faceVertexEquiv`: for a stratum `t` of the
  face at `s`, the equivalence from the vertices of the subcomplex of `t` in `T s` to those
  of the subcomplex of `t` in `S`, a compatibility equivalence followed by one of `S`.

## Main results

* `SymplecticGeometry.OrderedTriangulation.map_le_of_e_symm_apply_val`:
  a map of vertices that realizes a map of spaces in barycentric coordinates carries faces to
  faces.
* `SymplecticGeometry.PLCell.LowerSetPLTriangulation.map_faceVertexEquiv_le`,
  `SymplecticGeometry.PLCell.LowerSetPLTriangulation.e_eq_e_faceVertexEquiv`: `faceVertexEquiv`
  carries faces to faces and keeps points; these are the hypotheses of `glueVertexEquiv` and
  `map_glueVertexEquiv_le`.
* `SymplecticGeometry.PLCell.LowerSetPLTriangulation.restrictsTo_glue`: gluing `T s` to `S` along
  any identification of vertices keeps the property of restricting to `T`.
* `SymplecticGeometry.PLCell.LowerSetPLTriangulation.exists_restrictsTo_Iic_sup`: the inductive
  step.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.7, proof of Lemma 8.7.7][Pardon2016]
  (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open Set AbstractSimplicialComplex

namespace SymplecticGeometry

namespace OrderedTriangulation

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {s : OrderedTriangulation M}
  {t : OrderedTriangulation N}

/-- **A map of vertices that realizes a map of spaces carries faces to faces.** If the barycentric
coordinates of `f x` are those of `x` pushed forward along an injective map of vertices `g`, then
`g` maps each face of the triangulating complex of `s` to a face of that of `t`. -/
theorem map_le_of_e_symm_apply_val {f : M → N} {g : s.ι → t.ι} (hg : Function.Injective g)
    (hf : ∀ x, (t.e.symm (f x)).val = Finsupp.mapDomain g (s.e.symm x).val) :
    s.K.toPreAbstractSimplicialComplex.map g ≤ t.K.toPreAbstractSimplicialComplex := by
  rintro _ ⟨σ, hσ, rfl⟩
  obtain ⟨y, hy⟩ := exists_support_eq hσ
  have h := support_mem _ (t.e.symm (f (s.e y)))
  rwa [hf, Homeomorph.symm_apply_apply, Finsupp.mapDomain_support_of_injective hg, hy] at h

end OrderedTriangulation

namespace PLCell

namespace LowerSetPLTriangulation

universe u

variable {X : PLCell.{u}} {D : LowerSet X.Idx}

/-- A PL triangulation `S` of the union of the closed strata over `D` **restricts to** the PL
triangulations `T t` of the faces of `X` when, for each stratum `t ∈ D`, some equivalence `ρ`
from the vertices of `T t` to those of the subcomplex of `t` in `S` carries the faces of `T t` to
faces of that subcomplex, and keeps points: a point of the realization of `S` whose barycentric
coordinates are those of a point `x` of the realization of `T t`, pushed forward along `ρ`, is
the point of `X` that `T t` gives for `x`. -/
def RestrictsTo (S : X.LowerSetPLTriangulation D)
    (T : (t : X.Idx) → (X.face t).PLTriangulation) : Prop :=
  ∀ t ∈ D, ∃ ρ : (T t).triangulation.ι ≃ (S.subcomplex t).vertices,
    (T t).triangulation.K.toPreAbstractSimplicialComplex.map
        (fun v => (ρ v : S.triangulation.ι)) ≤ S.subcomplex t ∧
      ∀ (x : Realization (T t).triangulation.K) (y : Realization S.triangulation.K),
        y.val = Finsupp.mapDomain (fun v => (ρ v : S.triangulation.ι)) x.val →
          ((T t).triangulation.e x).val = (S.triangulation.e y).val

/-! ### The vertex equivalences of the proper strata of the face -/

variable {s : X.Idx} {T : (t : X.Idx) → (X.face t).PLTriangulation}
  {S : X.LowerSetPLTriangulation D} {t : (X.face s).Idx}
  (ψ : ((T s).face t).triangulation.ι ≃ (T t.val).triangulation.ι)
  (ρ : (T t.val).triangulation.ι ≃ (S.subcomplex t.val).vertices)

/-- For a stratum `t` of the face of `X` at `s`, the equivalence from the vertices of the
subcomplex of `t` in `T s` to those of the subcomplex of `t` in `S`: an equivalence `ψ` from the
vertices of the restriction of `T s` to the face at `t`, which are those of the subcomplex of
`t` (`PLCell.PLTriangulation.face_triangulation`), to the vertices of `T t`, followed by an
equivalence `ρ` from those to the vertices of the subcomplex of `t` in `S`. -/
def faceVertexEquiv : ((T s).subcomplex t).vertices ≃ (S.subcomplex t.val).vertices :=
  -- The vertices of the restriction of `T s` to the face at `t` are those of the subcomplex of
  -- `t` in `T s` by definition (`PLTriangulation.face_triangulation`).
  ψ.trans ρ

/-- `faceVertexEquiv ψ ρ` sends a vertex `v` to `ρ (ψ v)`. -/
@[simp]
theorem faceVertexEquiv_apply (v : ((T s).subcomplex t).vertices) :
    faceVertexEquiv ψ ρ v = ρ (ψ v) :=
  (rfl)

variable {ψ ρ}

/-- **`faceVertexEquiv` carries faces to faces**: if `ψ` realizes the identification
`X.faceFaceIso s t` in barycentric coordinates and `ρ` carries faces of `T t` to faces of the
subcomplex of `t` in `S`, then `faceVertexEquiv ψ ρ` carries faces of the subcomplex of `t` in
`T s` to faces of the subcomplex of `t` in `S`. This is the hypothesis `hρs` of
`map_glueVertexEquiv_le`. -/
theorem map_faceVertexEquiv_le
    (hψ : ∀ x, ((T t.val).triangulation.e.symm (X.faceFaceIso s t x)).val =
      Finsupp.mapDomain ψ (((T s).face t).triangulation.e.symm x).val)
    (hρ : (T t.val).triangulation.K.toPreAbstractSimplicialComplex.map
        (fun v => (ρ v : S.triangulation.ι)) ≤ S.subcomplex t.val) :
    ((T s).subcomplex t).toComplexOnVertices.toPreAbstractSimplicialComplex.map
        (faceVertexEquiv ψ ρ) ≤
      (S.subcomplex t.val).toComplexOnVertices.toPreAbstractSimplicialComplex := by
  have hψK := OrderedTriangulation.map_le_of_e_symm_apply_val ψ.injective hψ
  rintro _ ⟨σ, hσ, rfl⟩
  beta_reduce
  rw [PreAbstractSimplicialComplex.mem_faces, mem_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.mem_toComplexOnVertices_iff_image_mem, Finset.image_image]
  -- The complex of the restriction of `T s` to the face at `t` is the subcomplex of `t` on its
  -- vertices by definition (`PLTriangulation.face_triangulation`).
  exact hρ ⟨σ.image ψ, hψK ⟨σ, hσ, rfl⟩, Finset.image_image⟩

/-- **`faceVertexEquiv` keeps points**, when `T s` is chain-stratified: if `ψ` realizes the
identification `X.faceFaceIso s t` in barycentric coordinates and `ρ` keeps points, then
barycentric coordinates `w` on the vertices of the subcomplex of `t` in `T s`, pushed forward into
`T s` by the inclusion and into `S` along `faceVertexEquiv ψ ρ`, give the same point of `X`. This
is the hypothesis `hρ` of `glueVertexEquiv`. -/
theorem e_eq_e_faceVertexEquiv (hTs : (T s).IsChainStratified)
    (hψ : ∀ x, ((T t.val).triangulation.e.symm (X.faceFaceIso s t x)).val =
      Finsupp.mapDomain ψ (((T s).face t).triangulation.e.symm x).val)
    (hρ : ∀ (x : Realization (T t.val).triangulation.K) (y : Realization S.triangulation.K),
      y.val = Finsupp.mapDomain (fun v => (ρ v : S.triangulation.ι)) x.val →
        ((T t.val).triangulation.e x).val = (S.triangulation.e y).val)
    (w : ((T s).subcomplex t).vertices →₀ ℝ) (x : Realization (T s).triangulation.K)
    (y : Realization S.triangulation.K) (hx : x.val = Finsupp.mapDomain Subtype.val w)
    (hy : y.val = Finsupp.mapDomain (fun v => (faceVertexEquiv ψ ρ v : S.triangulation.ι)) w) :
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
    rw [hy, hψ q, hw]
    -- `faceVertexEquiv ψ ρ` is `ψ` followed by `ρ` by definition.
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
  intro t ht
  by_cases hts : t = s
  · subst hts
    refine ⟨PLTriangulation.glueSubcomplexEquivSelf hs hD hTs hφ he, le_of_eq ?_,
      fun x z hz => (PLTriangulation.glue_e_eq_e_self hs hD hTs hφ he x z hz).symm⟩
    refine Eq.trans ?_ (PLTriangulation.glue_subcomplex_self hs hD hTs hφ he).symm
    exact PreAbstractSimplicialComplex.map_congr fun v _ =>
      PLTriangulation.coe_glueSubcomplexEquivSelf_apply hs hD hTs hφ he v
  have htD : t ∈ D := by
    rcases LowerSet.mem_sup_iff.mp ht with ht | ht
    · exact hD t (lt_of_le_of_ne (LowerSet.mem_Iic_iff.mp ht) hts)
    · exact ht
  obtain ⟨ρ, hρK, hρe⟩ := hST t htD
  refine ⟨ρ.trans (PLTriangulation.glueSubcomplexEquivOfMem hs hD hTs hφ he htD), ?_,
    fun x z hz => ?_⟩
  · -- The faces of `T t` go to faces of the subcomplex of `t` in `S`, whose image under the
    -- injection of the vertices of `S` is the subcomplex of `t` in the glued triangulation.
    refine (le_of_eq ?_).trans ((PreAbstractSimplicialComplex.map_mono _ hρK).trans
      (le_of_eq (PLTriangulation.glue_subcomplex_of_mem hs hD hTs hφ he htD).symm))
    refine Eq.trans ?_ (PreAbstractSimplicialComplex.map_map _ _).symm
    exact PreAbstractSimplicialComplex.map_congr fun v _ =>
      PLTriangulation.coe_glueSubcomplexEquivOfMem_apply hs hD hTs hφ he htD (ρ v)
  · -- The coordinates of `x` pushed along `ρ` are those of a point `y` of the realization of
    -- `S`, since `ρ` carries faces to faces; `y` gives the point of `x`, and that of `z`.
    let f := PreAbstractSimplicialComplex.SimplicialMap.ofMapLE
      (fun v => (ρ v : S.triangulation.ι)) (hρK.trans (S.subcomplex_le t))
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
`T s` and `S` along `glueVertexEquiv`, for the equivalences `faceVertexEquiv` built from the `ψ`
and those of `S`. -/
theorem exists_restrictsTo_Iic_sup (hs : s ∉ D) (hD : ∀ t < s, t ∈ D)
    (hTs : (T s).IsChainStratified)
    (hcompat : ∀ t : (X.face s).Idx, t < ⊤ →
      ∃ ψ : ((T s).face t).triangulation.ι ≃ (T t.val).triangulation.ι,
        ∀ x, ((T t.val).triangulation.e.symm (X.faceFaceIso s t x)).val =
          Finsupp.mapDomain ψ (((T s).face t).triangulation.e.symm x).val)
    (hS : S.IsChainStratified) (hST : S.RestrictsTo T) :
    ∃ S' : X.LowerSetPLTriangulation (LowerSet.Iic s ⊔ D), S'.IsChainStratified ∧
      S'.RestrictsTo T := by
  have hD' : ∀ t : (X.face s).Idx, t < ⊤ → t.val ∈ D := fun t ht =>
    hD _ (lt_of_le_of_ne t.property fun h => ht.ne (Subtype.ext h))
  choose ψ hψ using hcompat
  choose ρ hρK hρe using id hST
  let ρ' : ∀ t : (X.face s).Idx, t < ⊤ →
      (((T s).subcomplex t).vertices ≃ (S.subcomplex t.val).vertices) := fun t ht =>
    faceVertexEquiv (ψ t ht) (ρ t.val (hD' t ht))
  have hρ' := fun t ht => e_eq_e_faceVertexEquiv hTs (hψ t ht) (hρe t.val (hD' t ht))
  have hφ := PLTriangulation.map_glueVertexEquiv_le ρ' hρ' fun t ht =>
    map_faceVertexEquiv_le (hψ t ht) (hρK t.val (hD' t ht))
  have he := PLTriangulation.e_eq_e_glueVertexEquiv ρ' hρ' hTs
  exact ⟨PLTriangulation.glue hs hD hTs hφ he,
    PLTriangulation.isChainStratified_glue _ _ _ _ _ hS, restrictsTo_glue hs hD hTs hφ he hST⟩

end LowerSetPLTriangulation

end PLCell

end SymplecticGeometry

end
