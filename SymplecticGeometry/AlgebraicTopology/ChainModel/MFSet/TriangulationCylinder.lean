/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.FaceAtOne.Simplex
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Triangulation

/-!
# The cylinder MF-set of an ordered triangulation

For an MF-set `Y` and a triangulation `τ : Y.Triangulation` that is ordered
(`SymplecticGeometry.MFSet.Triangulation.IsOrdered`), this file defines the MF-set
`SymplecticGeometry.MFSet.triangulationCylinder τ hτ`. It has three kinds of indices
(`SymplecticGeometry.MFSet.TriangulationCylinderIdx`): a copy `zero i` of each index of `Y`, with
the cell `Y.cell i`, at the end `0`; the cylinder `cyl i` on the triangulated cell `τ.cell i`,
which is isomorphic to `Y.cell i` through `τ.cellIso i`; and the standard simplex `one n` of each
dimension `n`, at the end `1`. The faces are as follows.

* On the copy of `Y`, the faces are those of `Y`.
* On the standard simplices, the faces are those of the standard simplicial MF-set
  `SymplecticGeometry.MFSet.simplicial`, through `PLCell.simplexFaceIso`.
* On the cylinder of `i`, the face at `s × {0}` is the copy of `Y.faceIdx i s`, through
  `PLCell.cylinderFaceAtZeroIso s`, the face identification `τ.faceIso i s` of the triangulated
  cells and the inverse of `τ.cellIso`; the face at `s × Δ¹` is the cylinder of `Y.faceIdx i s`,
  through `PLCell.cylinderFaceIntervalIso` and the cylinder (`PLCell.Iso.cylinder`) of
  `τ.faceIso i s`, realized by `τ.vertexEquiv i s`; and the face at `σ × {1}` is the standard
  simplex of dimension `σ.card - 1`, through `PLCell.cylinderFaceAtOneIso σ` and the increasing
  identification `PLCell.stdSimplexIsoSimplex` of the standard simplex on the vertices of `σ`.

The axioms of an MF-set follow from those of `Y` and of `MFSet.simplicial`, and on the cylinders
from the face axioms of the face identifications of `τ` and of their cylinders
(`SymplecticGeometry.MFSet.Triangulation.faceIso_faceIso`,
`SymplecticGeometry.MFSet.Triangulation.cylinder_face_comp_cylinder_faceIso`,
`SymplecticGeometry.MFSet.Triangulation.cylinderFaceIntervalIso_top_comp_cylinder_faceIso`),
together with the compatibilities of the identifications of the faces of a cylinder with faces of
faces (`SymplecticGeometry.PLCell.cylinderFaceAtZeroIso_face`,
`SymplecticGeometry.PLCell.faceFaceIso_comp_cylinderFaceIntervalIso`,
`SymplecticGeometry.PLCell.Iso.cylinder_face_interval_comp_cylinderFaceIntervalIso` and the
statements of `SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.FaceAtOne.Simplex`). At a
stratum `ρ × {1}` of the face at `s × Δ¹`, the cylinder of `τ.faceIso i s` maps the vertices of
`ρ` by `τ.vertexEquiv i s`, and the standard simplices at the two sides agree because this
equivalence is increasing on `ρ`: this is where the hypothesis that `τ` is ordered is used.

The construction follows `SymplecticGeometry.MFSet.simplicialCylinder` (in
`SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.SimplicialCylinder`), with the cells of
`Y`, triangulated by `τ`, in place of the standard simplices at the end `0`. Such cylinders
between an MF-set and the standard simplices appear in Pardon's proof of
[Pardon2016, Lemma 8.7.7].

## Main definitions

* `SymplecticGeometry.MFSet.TriangulationCylinderIdx`: the indices.
* `SymplecticGeometry.MFSet.triangulationCylinder`: the cylinder MF-set of an ordered
  triangulation.

## Main results

* `SymplecticGeometry.MFSet.triangulationCylinder_cell_zero`, …,
  `SymplecticGeometry.MFSet.triangulationCylinder_faceIso_one`: the cells, face indices and face
  identifications of each kind of index.
* `SymplecticGeometry.MFSet.faceIso_faceIso_apply_of_eq`: the strict transitivity of the face
  identifications of an MF-set, on points, with the indices of the faces given up to equality.
* `AbstractSimplicialComplex.fintypeCard_face_eq_card_sub_one_add_one`: a face of an abstract
  simplicial complex has `σ.card - 1 + 1` vertices.
* `SymplecticGeometry.PLCell.Iso.face_eq_eqToHom_comp_face`: the face of an isomorphism of cells
  at a stratum, read at an equal stratum.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory TauCeti.SetLike

namespace SymplecticGeometry

universe u

/-- A face of an abstract simplicial complex, which is nonempty, has `σ.card - 1 + 1` vertices,
as a standard simplex of dimension `σ.card - 1` does. -/
theorem _root_.AbstractSimplicialComplex.fintypeCard_face_eq_card_sub_one_add_one {ι : Type*}
    {K : AbstractSimplicialComplex ι} (σ : Face K) : Fintype.card σ.val = σ.val.card - 1 + 1 := by
  rw [Fintype.card_coe, Nat.sub_one_add_one (Finset.card_ne_zero.mpr
    (K.isRelLowerSet_faces σ.property).1)]

open AbstractSimplicialComplex (fintypeCard_face_eq_card_sub_one_add_one)

namespace PLCell.Iso

/-- For equal strata `p = q` of a cell `A`, the face at `p` of an isomorphism of cells
`f : A ⟶ B` is its face at `q`, after the isomorphism `eqToHom` between the faces of `A` at `p`
and at `q`, and before the isomorphism `eqToHom` between the faces of `B` at the images of `q`
and of `p`. -/
theorem face_eq_eqToHom_comp_face {A B : PLCell.{u}} (f : A ⟶ B) {p q : A.Idx} (h : p = q) :
    face f p = eqToHom (congrArg A.face h) ≫ face f q ≫
      eqToHom (congrArg B.face (congrArg f.idxIso h).symm) := by
  subst h
  simp

end PLCell.Iso

namespace MFSet

open PLCell PLCell.CylinderIdx

variable {Y : MFSet.{u}}

/-- The strict transitivity of the face identifications of an MF-set, on points, with the indices
of the faces given up to equality: let `x` be a point of the face at `t` of the face at `s` of
`Y.cell i`, `y` the point `Y.faceIso i s x` of the face at `u`, the image of `t`, and `z` the point
`x` of the face at `w = t`. Then the identification at `u` maps `y` to the image of `z` under the
identification at `w`, after the cast along the equality of indices. -/
theorem faceIso_faceIso_apply_of_eq (Y : MFSet.{u}) {i : Y.ι} {s : (Y.cell i).Idx}
    {t : ((Y.cell i).face s).Idx} (x : ((Y.cell i).face s).face t)
    {u : (Y.cell (Y.faceIdx i s)).Idx} (hu : (Y.faceIso i s).idxIso t = u) {w : (Y.cell i).Idx}
    (hw : t.val = w) (h : Y.faceIdx (Y.faceIdx i s) u = Y.faceIdx i w)
    (y : (Y.cell (Y.faceIdx i s)).face u) (hy : y.val = Y.faceIso i s x.val)
    (z : (Y.cell i).face w) (hz : z.val = x.val.val) :
    eqToHom (congrArg Y.cell h) (Y.faceIso _ u y) = Y.faceIso i w z := by
  subst hu hw
  have hY := ConcreteCategory.congr_hom (Y.faceIso_faceIso i s t) x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hY
  obtain rfl : y = PLCell.Iso.face (Y.faceIso i s) t x :=
    Subtype.ext (hy.trans (PLCell.Iso.face_apply_coe _ _ x).symm)
  obtain rfl : z = (Y.cell i).faceFaceIso s t x :=
    Subtype.ext (hz.trans ((Y.cell i).faceFaceIso_apply_coe s t x).symm)
  exact hY

/-- The indices of the cylinder MF-set `SymplecticGeometry.MFSet.triangulationCylinder` of a
triangulation of `Y`: a copy of each index of `Y` at the end `0`, the cylinder on the cell of each
index of `Y`, and a standard `n`-simplex at the end `1` for each `n`. -/
inductive TriangulationCylinderIdx (Y : MFSet.{u}) : Type u
  /-- The cell of an index of `Y`, at the end `0`. -/
  | zero (i : Y.ι)
  /-- The cylinder on the triangulated cell of an index of `Y`. -/
  | cyl (i : Y.ι)
  /-- The standard `n`-simplex, at the end `1`. -/
  | one (n : ℕ)

namespace TriangulationCylinderIdx

variable (τ : Y.Triangulation)

/-- The cell of an index of `triangulationCylinder τ hτ`: the cell `Y.cell i` for `zero i`, the
cylinder on the triangulated cell `τ.cell i` for `cyl i`, and the standard `n`-simplex for
`one n`.

The body is exposed and `implicit_reducible`, so that `(cell τ (cyl i)).Idx` unfolds to the strata
`(τ.cell i).CylinderIdx` of the cylinder when implicit arguments are unified. -/
@[expose, implicit_reducible]
def cell : TriangulationCylinderIdx Y → PLCell.{u}
  | zero i => Y.cell i
  | cyl i => (τ.cell i).cylinder
  | one n => simplex.{u} n

/-- The index of the face of the cell of an index of `triangulationCylinder τ hτ` at a stratum:
on the copy of `Y`, the copy of the face index of `Y`; on the cylinder of `i`, the copy of
`Y.faceIdx i s` for `s × {0}`, the cylinder of `Y.faceIdx i s` for `s × Δ¹`, and the standard
simplex of dimension `σ.card - 1` for `σ × {1}`; on a standard simplex, the standard simplex of
dimension `V.card - 1` for the stratum `V`. -/
@[expose, implicit_reducible]
def faceIdx : (i : TriangulationCylinderIdx Y) → (cell τ i).Idx → TriangulationCylinderIdx Y
  | zero i, s => zero (Y.faceIdx i s)
  | cyl i, interval s => cyl (Y.faceIdx i s)
  | cyl i, atZero s => zero (Y.faceIdx i s)
  | cyl _, atOne σ => one (σ.val.card - 1)
  | one _, V => one (V.val.card - 1)

/-- The identification of the face of the cell of an index of `triangulationCylinder τ hτ` with
the cell of its face index: on the copy of `Y`, the face identification of `Y`; on the cylinder
of `i`, `PLCell.cylinderFaceAtZeroIso` followed by `τ.faceIso i s` and the inverse of `τ.cellIso`
at `s × {0}`, `PLCell.cylinderFaceIntervalIso` followed by the cylinder of `τ.faceIso i s` at
`s × Δ¹`, and `PLCell.cylinderFaceAtOneIso σ` followed by `PLCell.stdSimplexIsoSimplex` at
`σ × {1}`; on a standard simplex, `PLCell.simplexFaceIso`. -/
@[expose]
def faceIso : (i : TriangulationCylinderIdx Y) → (s : (cell τ i).Idx) →
    (cell τ i).face s ⟶ cell τ (faceIdx τ i s)
  | zero i, s => Y.faceIso i s
  | cyl i, interval s => cylinderFaceIntervalIso (τ.cell i) s ≫
      Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)
  | cyl i, atZero s => (τ.cell i).cylinderFaceAtZeroIso s ≫ τ.faceIso i s ≫
      inv (τ.cellIso (Y.faceIdx i s))
  | cyl _, atOne σ => cylinderFaceAtOneIso σ ≫
      stdSimplexIsoSimplex (fintypeCard_face_eq_card_sub_one_add_one σ)
  | one n, V => simplexFaceIso n V

/-- The face of the cell of an index at its greatest stratum has that index. -/
private theorem faceIdx_top (i : TriangulationCylinderIdx Y) : faceIdx τ i ⊤ = i := by
  rcases i with i | i | n
  · exact congrArg zero (Y.faceIdx_top i)
  · exact congrArg cyl (Y.faceIdx_top i)
  · exact congrArg one ((simplex_dim ⊤).symm.trans simplex_dim_top)

/-- At the greatest stratum, the face identification is `PLCell.faceTopIso`, followed by the cast
along `faceIdx_top`. -/
private theorem faceIso_top (i : TriangulationCylinderIdx Y) :
    faceIso τ i ⊤ = (cell τ i).faceTopIso ≫ eqToHom (congrArg (cell τ) (faceIdx_top τ i).symm) := by
  rcases i with i | i | n
  · exact Y.faceIso_top i
  · exact τ.cylinderFaceIntervalIso_top_comp_cylinder_faceIso i
  · exact (comp_eqToHom_iff _ _ _).mp (simplexFaceIso_top_comp_eqToHom n)

/-- The map of strata of the face identification at `s × {0}` of the cylinder of `i` is that of
`τ.faceIso i s`, after the map of strata of `PLCell.cylinderFaceAtZeroIso`. -/
private theorem faceIso_cyl_atZero_idxIso (i : Y.ι) (s : (τ.cell i).Idx)
    (t : ((τ.cell i).cylinder.face (atZero s : (τ.cell i).CylinderIdx)).Idx) :
    (faceIso τ (cyl i) (atZero s)).idxIso t =
      (τ.faceIso i s).idxIso (((τ.cell i).cylinderFaceAtZeroIso s).idxIso t) := by
  rw [faceIso, comp_idxIso, comp_idxIso, OrderIso.trans_apply, OrderIso.trans_apply, inv_idxIso,
    PLTriangulation.isoToPLCell_idxIso, OrderIso.symm_refl]
  rfl

/-- The map of strata of the face identification at `s × Δ¹` of the cylinder of `i` is that of
the cylinder of `τ.faceIso i s`, after the map of strata of `PLCell.cylinderFaceIntervalIso`. -/
private theorem faceIso_cyl_interval_idxIso (i : Y.ι) (s : (τ.cell i).Idx)
    (t : ((τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)).Idx) :
    (faceIso τ (cyl i) (interval s)).idxIso t =
      (Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)).idxIso
        ((cylinderFaceIntervalIso (τ.cell i) s).idxIso t) := by
  rw [faceIso, comp_idxIso, OrderIso.trans_apply]

/-- The map of strata of the face identification at `s × Δ¹` of the cylinder of `i` sends
`w × Δ¹` to the cylinder on the image of `w` under `τ.faceIso i s`. -/
private theorem faceIso_cyl_interval_idxIso_interval (i : Y.ι) {s : (τ.cell i).Idx}
    (t : ((τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)).Idx)
    {w : ((τ.cell i).face s).Idx} (ht : t.val = interval w.val) :
    (faceIso τ (cyl i) (interval s)).idxIso t = interval ((τ.faceIso i s).idxIso w) := by
  rw [faceIso_cyl_interval_idxIso]
  obtain ⟨c, hc⟩ := t
  subst ht
  exact (congrArg _ (cylinderFaceIntervalIso_idxIso_apply_interval hc)).trans
    (Iso.cylinder_idxIso_interval _ _ _ _)

/-- The map of strata of the face identification at `s × Δ¹` of the cylinder of `i` sends
`w × {0}` to the end `0` at the image of `w` under `τ.faceIso i s`. -/
private theorem faceIso_cyl_interval_idxIso_atZero (i : Y.ι) {s : (τ.cell i).Idx}
    (t : ((τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)).Idx)
    {w : ((τ.cell i).face s).Idx} (ht : t.val = atZero w.val) :
    (faceIso τ (cyl i) (interval s)).idxIso t = atZero ((τ.faceIso i s).idxIso w) := by
  rw [faceIso_cyl_interval_idxIso]
  obtain ⟨c, hc⟩ := t
  subst ht
  exact (congrArg _ (cylinderFaceIntervalIso_idxIso_apply_atZero hc)).trans
    (Iso.cylinder_idxIso_atZero _ _ _ _)

/-- The map of strata of the face identification at `s × Δ¹` of the cylinder of `i` sends
`ρ × {1}` to the end `1` at the image under `τ.faceIso i s` of the face `ρ` read in the face
at `s`. -/
private theorem faceIso_cyl_interval_idxIso_atOne (i : Y.ι) {s : (τ.cell i).Idx}
    (t : ((τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)).Idx)
    {ρ : Face (τ.cell i).triangulation.K} (hc : (atOne ρ : (τ.cell i).CylinderIdx) ≤ interval s)
    (ht : t.val = atOne ρ) :
    (faceIso τ (cyl i) (interval s)).idxIso t =
      atOne (Iso.faceOrderIso (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)
        (facePreimage ρ.val (atOne_le_interval_iff.mp hc))) := by
  rw [faceIso_cyl_interval_idxIso]
  obtain ⟨c, hc'⟩ := t
  subst ht
  exact (congrArg _ (cylinderFaceIntervalIso_idxIso_apply_atOne hc)).trans
    (Iso.cylinder_idxIso_atOne _ _ _ _)

/-- The face index, at the image of a stratum `t` of the face at `s`, of the face index at `s` is
the face index at `t`. -/
private theorem faceIdx_faceIdx (i : TriangulationCylinderIdx Y) (s : (cell τ i).Idx)
    (t : ((cell τ i).face s).Idx) :
    faceIdx τ (faceIdx τ i s) ((faceIso τ i s).idxIso t) = faceIdx τ i t.val := by
  rcases i with i | i | n
  · exact congrArg zero (Y.faceIdx_faceIdx i s t)
  · obtain ⟨c, hc⟩ := t
    rcases s with s | s | σ <;> rcases c with w | w | ρ
    · refine (congrArg (faceIdx τ (cyl (Y.faceIdx i s)))
        (faceIso_cyl_interval_idxIso_interval τ i ⟨interval w, hc⟩
          (w := ⟨w, interval_le_interval_iff.mp hc⟩) rfl)).trans ?_
      exact congrArg cyl (τ.faceIdx_faceIdx i s ⟨w, interval_le_interval_iff.mp hc⟩)
    · refine (congrArg (faceIdx τ (cyl (Y.faceIdx i s)))
        (faceIso_cyl_interval_idxIso_atZero τ i ⟨atZero w, hc⟩
          (w := ⟨w, atZero_le_interval_iff.mp hc⟩) rfl)).trans ?_
      exact congrArg zero (τ.faceIdx_faceIdx i s ⟨w, atZero_le_interval_iff.mp hc⟩)
    · refine (congrArg (faceIdx τ (cyl (Y.faceIdx i s)))
        (faceIso_cyl_interval_idxIso_atOne τ i ⟨atOne ρ, hc⟩ hc rfl)).trans ?_
      refine congrArg (fun k => one (k - 1)) ?_
      rw [Iso.faceOrderIso_apply_val, Finset.card_map,
        ← Finset.card_map ((τ.cell i).faceVertexEmb s), map_coe_facePreimage]
    · exact absurd hc not_interval_le_atZero
    · refine (congrArg (faceIdx τ (zero (Y.faceIdx i s)))
        (faceIso_cyl_atZero_idxIso τ i s ⟨atZero w, hc⟩)).trans ?_
      refine congrArg zero ((τ.faceIdx_faceIdx i s _).trans ?_)
      exact congrArg (Y.faceIdx i) (cylinderFaceAtZeroIso_idxIso_apply_mk_coe hc)
    · exact absurd hc not_atOne_le_atZero
    · exact absurd hc not_interval_le_atOne
    · exact absurd hc not_atZero_le_atOne
    · exact congrArg (fun k => one (k - 1))
        (card_coe_cylinderFaceAtOneIso_comp_stdSimplexIsoSimplex_idxIso_apply _
          (t := ⟨atOne ρ, hc⟩) rfl)
  · exact congrArg (fun k => one (k - 1)) (card_coe_simplexFaceIso_idxIso_apply s t)

/-- The face identification of the cylinder of `i` at `s × Δ¹`. -/
private theorem faceIso_cyl_interval (i : Y.ι) (s : (τ.cell i).Idx) :
    faceIso τ (cyl i) (interval s) = cylinderFaceIntervalIso (τ.cell i) s ≫
      Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s) :=
  (rfl)

/-- The axiom `faceIso_faceIso` on the cylinder of `i`, at a stratum `t = w × Δ¹` of the face at
`s × Δ¹`. -/
private theorem faceIso_faceIso_cyl_interval_interval (i : Y.ι) (s : (τ.cell i).Idx)
    (t : ((τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)).Idx)
    {w : ((τ.cell i).face s).Idx} (ht : t.val = interval w.val) :
    (cylinderFaceIntervalIso (τ.cell i) s ≫
        Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)).face t ≫
        eqToHom (congrArg (τ.cell (Y.faceIdx i s)).cylinder.face
          (faceIso_cyl_interval_idxIso_interval τ i t ht)) ≫
        faceIso τ (cyl (Y.faceIdx i s)) (interval ((τ.faceIso i s).idxIso w)) ≫
        eqToHom (congrArg (fun k => (τ.cell k).cylinder) (τ.faceIdx_faceIdx i s w)) =
      (τ.cell i).cylinder.faceFaceIso (interval s : (τ.cell i).CylinderIdx) t ≫
        eqToHom (congrArg (τ.cell i).cylinder.face ht) ≫ faceIso τ (cyl i) (interval w.val) := by
  have h2 : (cylinderFaceIntervalIso (τ.cell i) s).idxIso t = interval w := by
    obtain ⟨c, hc⟩ := t
    subst ht
    exact cylinderFaceIntervalIso_idxIso_apply_interval hc
  have L : (τ.cell i).cylinder.faceFaceIso (interval s : (τ.cell i).CylinderIdx) t ≫
      eqToHom (congrArg (τ.cell i).cylinder.face ht) ≫ cylinderFaceIntervalIso (τ.cell i) w.val =
      (cylinderFaceIntervalIso (τ.cell i) s).face t ≫
        eqToHom (congrArg ((τ.cell i).face s).cylinder.face h2) ≫
        cylinderFaceIntervalIso ((τ.cell i).face s) w ≫ (τ.cell i).cylinderFaceFaceIso s w := by
    refine ConcreteCategory.hom_ext _ _ fun x => Prod.ext (Subtype.ext ?_) ?_ <;>
      simp only [ConcreteCategory.comp_apply, eqToHom_face_apply_coe ht, eqToHom_face_apply_coe h2,
        Iso.face_apply_coe,
        faceFaceIso_apply_coe, cylinderFaceIntervalIso_apply_fst_coe,
        cylinderFaceIntervalIso_apply_snd, fst_cylinderFaceFaceIso_apply_coe,
        snd_cylinderFaceFaceIso_apply]
  simp only [faceIso_cyl_interval]
  rw [Iso.face_comp, Iso.face_eq_eqToHom_comp_face _ h2, reassoc_of% L]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [Iso.cylinder_face_interval_comp_cylinderFaceIntervalIso_assoc]
  exact congrArg (fun g => _ ≫ _ ≫ _ ≫ g) (τ.cylinder_face_comp_cylinder_faceIso i s w)

/-- The axiom `faceIso_faceIso` on the cylinder of `i`, at a stratum `t = ρ × {1}` of the face at
`s × Δ¹`, where the triangulation is ordered. -/
private theorem faceIso_faceIso_cyl_interval_atOne (hτ : τ.IsOrdered) (i : Y.ι)
    (s : (τ.cell i).Idx)
    (t : ((τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)).Idx)
    {ρ : Face (τ.cell i).triangulation.K} (hc : (atOne ρ : (τ.cell i).CylinderIdx) ≤ interval s)
    (ht : t.val = atOne ρ) {m : ℕ}
    (hm : (Iso.faceOrderIso (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)
      (facePreimage ρ.val (atOne_le_interval_iff.mp hc))).val.card - 1 = m)
    (hρ : Fintype.card ρ.val = m + 1) :
    (cylinderFaceIntervalIso (τ.cell i) s ≫
        Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)).face t ≫
        eqToHom (congrArg (τ.cell (Y.faceIdx i s)).cylinder.face
          (faceIso_cyl_interval_idxIso_atOne τ i t hc ht)) ≫
        (cylinderFaceAtOneIso _ ≫
          stdSimplexIsoSimplex (fintypeCard_face_eq_card_sub_one_add_one _)) ≫
        eqToHom (congrArg simplex hm) =
      (τ.cell i).cylinder.faceFaceIso (interval s : (τ.cell i).CylinderIdx) t ≫
        eqToHom (congrArg (τ.cell i).cylinder.face ht) ≫ cylinderFaceAtOneIso ρ ≫
        stdSimplexIsoSimplex hρ := by
  set ρ' := facePreimage ρ.val (atOne_le_interval_iff.mp hc)
  have hρ' : Fintype.card ρ'.val = m + 1 := by
    rw [Fintype.card_coe, ← Finset.card_map ((τ.cell i).faceVertexEmb s), map_coe_facePreimage,
      ← Fintype.card_coe, hρ]
  have h2 : (cylinderFaceIntervalIso (τ.cell i) s).idxIso t = atOne ρ' := by
    obtain ⟨c, hc'⟩ := t
    subst ht
    exact cylinderFaceIntervalIso_idxIso_apply_atOne hc
  have L : (τ.cell i).cylinder.faceFaceIso (interval s : (τ.cell i).CylinderIdx) t ≫
      eqToHom (congrArg (τ.cell i).cylinder.face ht) ≫ cylinderFaceAtOneIso ρ ≫
        stdSimplexIsoSimplex hρ =
      (cylinderFaceIntervalIso (τ.cell i) s).face t ≫
        eqToHom (congrArg ((τ.cell i).face s).cylinder.face h2) ≫ cylinderFaceAtOneIso ρ' ≫
        stdSimplexIsoSimplex hρ' := by
    obtain ⟨c, hc'⟩ := t
    change c = atOne ρ at ht
    subst ht
    simpa using faceFaceIso_comp_cylinderFaceAtOneIso_comp_stdSimplexIsoSimplex hc hρ hρ'
  rw [Iso.face_comp, Iso.face_eq_eqToHom_comp_face _ h2, L]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [stdSimplexIsoSimplex_comp_eqToHom _ hm
      (by rw [← hm]; exact fintypeCard_face_eq_card_sub_one_add_one _),
    Iso.cylinder_face_atOne_comp_cylinderFaceAtOneIso_comp_stdSimplexIsoSimplex _ _ _
      (τ.isOrdered_def.mp hτ i s ρ'.property) hρ']

/-- The face identification of the cylinder of `i` at `s × {0}`. -/
private theorem faceIso_cyl_atZero (i : Y.ι) (s : (τ.cell i).Idx) :
    faceIso τ (cyl i) (atZero s) = (τ.cell i).cylinderFaceAtZeroIso s ≫ τ.faceIso i s ≫
      inv (τ.cellIso (Y.faceIdx i s)) :=
  (rfl)

/-- The face identification at `s × {0}` of the cylinder of `i` maps a point `(x, 0)` to the image
of `x` under the face identification of `Y` at `s`. -/
private theorem faceIso_cyl_atZero_apply (i : Y.ι) (s : (τ.cell i).Idx)
    (p : (τ.cell i).cylinder.face (atZero s : (τ.cell i).CylinderIdx)) :
    faceIso τ (cyl i) (atZero s) p = Y.faceIso i s
      ⟨((τ.cell i).cylinderFaceAtZeroIso s p).val,
        ((τ.cell i).cylinderFaceAtZeroIso s p).property⟩ := by
  rw [faceIso_cyl_atZero, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    PLTriangulation.inv_isoToPLCell_apply]
  exact τ.faceIso_apply_coe i s _

/-- The axiom `faceIso_faceIso` on the cylinder of `i`, at a stratum `t = w × {0}` of the face at
`s × {0}`. -/
private theorem faceIso_faceIso_cyl_atZero_atZero (i : Y.ι) (s : (τ.cell i).Idx)
    (t : ((τ.cell i).cylinder.face (atZero s : (τ.cell i).CylinderIdx)).Idx)
    {w : (τ.cell i).Idx} (ht : t.val = atZero w)
    (h : Y.faceIdx (Y.faceIdx i s) ((faceIso τ (cyl i) (atZero s)).idxIso t) = Y.faceIdx i w) :
    (faceIso τ (cyl i) (atZero s)).face t ≫
        Y.faceIso (Y.faceIdx i s) ((faceIso τ (cyl i) (atZero s)).idxIso t) ≫
        eqToHom (congrArg Y.cell h) =
      (τ.cell i).cylinder.faceFaceIso (atZero s : (τ.cell i).CylinderIdx) t ≫
        eqToHom (congrArg (τ.cell i).cylinder.face ht) ≫ faceIso τ (cyl i) (atZero w) := by
  set A := (τ.cell i).cylinderFaceAtZeroIso s ≫ (τ.plTriangulation i).toPLCellFaceIso s
  have hu : (Y.faceIso i s).idxIso (A.idxIso t) = (faceIso τ (cyl i) (atZero s)).idxIso t := by
    rw [faceIso_cyl_atZero_idxIso, τ.faceIso_idxIso_apply, comp_idxIso, OrderIso.trans_apply]
  have hw : (A.idxIso t).val = w := by
    rw [comp_idxIso, OrderIso.trans_apply, PLTriangulation.toPLCellFaceIso_idxIso_apply_coe]
    exact CylinderIdx.atZero.inj ((atZero_cylinderFaceAtZeroIso_idxIso_apply_coe t).trans ht)
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  simp only [ConcreteCategory.comp_apply]
  rw [faceIso_cyl_atZero_apply]
  refine Y.faceIso_faceIso_apply_of_eq (Iso.face A t x) hu hw h _ ?_ _ ?_
  · rw [Iso.face_apply_coe, Iso.face_apply_coe, faceIso_cyl_atZero_apply]
    exact congrArg _ (Subtype.ext (by simp [A]))
  · simp [A, eqToHom_face_apply_coe ht]

/-- The axiom `faceIso_faceIso` on the cylinder of `i`, at a stratum `t = w × {0}` of the face at
`s × Δ¹`. -/
private theorem faceIso_faceIso_cyl_interval_atZero (i : Y.ι) (s : (τ.cell i).Idx)
    (t : ((τ.cell i).cylinder.face (interval s : (τ.cell i).CylinderIdx)).Idx)
    {w : ((τ.cell i).face s).Idx} (ht : t.val = atZero w.val) :
    (cylinderFaceIntervalIso (τ.cell i) s ≫
        Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)).face t ≫
        eqToHom (congrArg (τ.cell (Y.faceIdx i s)).cylinder.face
          (faceIso_cyl_interval_idxIso_atZero τ i t ht)) ≫
        faceIso τ (cyl (Y.faceIdx i s)) (atZero ((τ.faceIso i s).idxIso w)) ≫
        eqToHom (congrArg Y.cell (τ.faceIdx_faceIdx i s w)) =
      (τ.cell i).cylinder.faceFaceIso (interval s : (τ.cell i).CylinderIdx) t ≫
        eqToHom (congrArg (τ.cell i).cylinder.face ht) ≫ faceIso τ (cyl i) (atZero w.val) := by
  have h2 : (cylinderFaceIntervalIso (τ.cell i) s).idxIso t = atZero w := by
    obtain ⟨c, hc⟩ := t
    change c = atZero w.val at ht
    subst ht
    exact cylinderFaceIntervalIso_idxIso_apply_atZero hc
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  simp only [ConcreteCategory.comp_apply]
  rw [faceIso_cyl_atZero_apply, faceIso_cyl_atZero_apply]
  refine Y.faceIso_faceIso_apply_of_eq
    (Iso.face ((τ.plTriangulation i).toPLCellFaceIso s) w
      (((τ.cell i).face s).cylinderFaceAtZeroIso w
        (eqToHom (congrArg ((τ.cell i).face s).cylinder.face h2)
          (Iso.face (cylinderFaceIntervalIso (τ.cell i) s) t x))))
    (τ.faceIso_idxIso_apply i s w).symm
    (PLTriangulation.toPLCellFaceIso_idxIso_apply_coe _ _ w) (τ.faceIdx_faceIdx i s w) _ ?_ _ ?_
  · have h3 : (cylinderFaceIntervalIso (τ.cell i) s ≫
        Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)).idxIso t =
        atZero ((τ.faceIso i s).idxIso w) := faceIso_cyl_interval_idxIso_atZero τ i t ht
    simp only [eqToHom_face_apply_coe h3,
      Iso.face_apply_coe, ConcreteCategory.comp_apply, Iso.fst_cylinder_apply,
      eqToHom_face_apply_coe h2,
      cylinderFaceAtZeroIso_apply_coe]
    rw [τ.faceIso_apply_coe]
    exact congrArg _ (Subtype.ext (by simp))
  · simp [eqToHom_face_apply_coe ht, eqToHom_face_apply_coe h2, Iso.face_apply_coe]

/-- The face identifications are strictly transitive: the face at `t` of the identification at
`s`, followed by the identification at the image of `t` and the cast along `faceIdx_faceIdx`, is
`PLCell.faceFaceIso` followed by the identification at `t`. -/
private theorem faceIso_faceIso (hτ : τ.IsOrdered) (i : TriangulationCylinderIdx Y)
    (s : (cell τ i).Idx) (t : ((cell τ i).face s).Idx) :
    (faceIso τ i s).face t ≫ faceIso τ (faceIdx τ i s) ((faceIso τ i s).idxIso t) ≫
        eqToHom (congrArg (cell τ) (faceIdx_faceIdx τ i s t)) =
      (cell τ i).faceFaceIso s t ≫ faceIso τ i t.val := by
  rcases i with i | i | n
  · exact Y.faceIso_faceIso i s t
  · obtain ⟨c, hc⟩ := t
    rcases s with s | s | σ <;> rcases c with w | w | ρ
    · have h := faceIso_cyl_interval_idxIso_interval τ i ⟨interval w, hc⟩
        (w := ⟨w, interval_le_interval_iff.mp hc⟩) rfl
      have L := faceIso_faceIso_cyl_interval_interval τ i s ⟨interval w, hc⟩
        (w := ⟨w, interval_le_interval_iff.mp hc⟩) rfl
      rw [eqToHom_refl, Category.id_comp] at L
      refine (congrArg (fun g => _ ≫ g ≫ _)
        ((comp_eqToHom_iff _ _ _).mp (eqToHom_naturality (faceIso τ _) h))).trans ?_
      simp only [Category.assoc, eqToHom_trans]
      exact L
    · have h := faceIso_cyl_interval_idxIso_atZero τ i ⟨atZero w, hc⟩
        (w := ⟨w, atZero_le_interval_iff.mp hc⟩) rfl
      have L := faceIso_faceIso_cyl_interval_atZero τ i s ⟨atZero w, hc⟩
        (w := ⟨w, atZero_le_interval_iff.mp hc⟩) rfl
      rw [eqToHom_refl, Category.id_comp] at L
      refine (congrArg (fun g => _ ≫ g ≫ _)
        ((comp_eqToHom_iff _ _ _).mp (eqToHom_naturality (faceIso τ _) h))).trans ?_
      simp only [Category.assoc, eqToHom_trans]
      exact L
    · have h := faceIso_cyl_interval_idxIso_atOne τ i ⟨atOne ρ, hc⟩ hc rfl
      have L := faceIso_faceIso_cyl_interval_atOne τ hτ i s ⟨atOne ρ, hc⟩ hc rfl
        (m := ρ.val.card - 1) (by
          rw [Iso.faceOrderIso_apply_val, Finset.card_map,
            ← Finset.card_map ((τ.cell i).faceVertexEmb s), map_coe_facePreimage])
        (fintypeCard_face_eq_card_sub_one_add_one ρ)
      rw [eqToHom_refl, Category.id_comp] at L
      refine (congrArg (fun g => _ ≫ g ≫ _)
        ((comp_eqToHom_iff _ _ _).mp (eqToHom_naturality (faceIso τ _) h))).trans ?_
      simp only [Category.assoc, eqToHom_trans]
      exact L
    · exact absurd hc not_interval_le_atZero
    · have L := faceIso_faceIso_cyl_atZero_atZero τ i s ⟨atZero w, hc⟩ (w := w) rfl
        (zero.inj (faceIdx_faceIdx τ (cyl i) (atZero s) ⟨atZero w, hc⟩))
      rw [eqToHom_refl, Category.id_comp] at L
      exact L
    · exact absurd hc not_atOne_le_atZero
    · exact absurd hc not_interval_le_atOne
    · exact absurd hc not_atZero_le_atOne
    · have L := cylinderFaceAtOneIso_comp_stdSimplexIsoSimplex_face_comp_simplexFaceIso
        (fintypeCard_face_eq_card_sub_one_add_one σ) ⟨atOne ρ, hc⟩ rfl
        (fintypeCard_face_eq_card_sub_one_add_one ρ)
      rw [eqToHom_refl, Category.id_comp] at L
      exact L
  · exact simplexFaceIso_face_comp_simplexFaceIso s t

end TriangulationCylinderIdx

open TriangulationCylinderIdx

/-- The **cylinder MF-set of an ordered triangulation** `τ` of an MF-set `Y`. Its indices are a
copy `zero i` of each index of `Y`, with the cell `Y.cell i`; the cylinder `cyl i` on the
triangulated cell `τ.cell i`; and the standard `n`-simplex `one n` for each `n`. The faces of the
copy of `Y` are those of `Y`, and those of the standard simplices are those of
`SymplecticGeometry.MFSet.simplicial`. The face of the cylinder of `i` at `s × {0}` is the copy of
`Y.faceIdx i s`, through `PLCell.cylinderFaceAtZeroIso s`, `τ.faceIso i s` and the inverse of
`τ.cellIso`; its face at `s × Δ¹` is the cylinder of `Y.faceIdx i s`, through
`PLCell.cylinderFaceIntervalIso` and the cylinder of `τ.faceIso i s`; and its face at `σ × {1}` is
the standard simplex of dimension `σ.card - 1`, through `PLCell.cylinderFaceAtOneIso σ` and the
increasing identification `PLCell.stdSimplexIsoSimplex`. That `τ` is ordered makes the last two
kinds of faces compatible where they meet. -/
@[expose, implicit_reducible]
def triangulationCylinder (τ : Y.Triangulation) (hτ : τ.IsOrdered) : MFSet.{u} where
  ι := TriangulationCylinderIdx Y
  cell := TriangulationCylinderIdx.cell τ
  faceIdx := TriangulationCylinderIdx.faceIdx τ
  faceIso := TriangulationCylinderIdx.faceIso τ
  faceIdx_top := by exact TriangulationCylinderIdx.faceIdx_top τ
  faceIso_top := by exact TriangulationCylinderIdx.faceIso_top τ
  faceIdx_faceIdx := by exact TriangulationCylinderIdx.faceIdx_faceIdx τ
  faceIso_faceIso := by exact TriangulationCylinderIdx.faceIso_faceIso τ hτ

variable (τ : Y.Triangulation) (hτ : τ.IsOrdered)

/-- The indices of `triangulationCylinder τ hτ` are `TriangulationCylinderIdx Y`. -/
@[simp]
theorem triangulationCylinder_ι : (triangulationCylinder τ hτ).ι = TriangulationCylinderIdx Y :=
  (rfl)

/-- The cell of `zero i` in `triangulationCylinder τ hτ` is the cell of `i` in `Y`. -/
@[simp]
theorem triangulationCylinder_cell_zero (i : Y.ι) :
    (triangulationCylinder τ hτ).cell (zero i) = Y.cell i :=
  (rfl)

/-- The cell of `cyl i` in `triangulationCylinder τ hτ` is the cylinder on the triangulated cell
`τ.cell i`. -/
@[simp]
theorem triangulationCylinder_cell_cyl (i : Y.ι) :
    (triangulationCylinder τ hτ).cell (cyl i) = (τ.cell i).cylinder :=
  (rfl)

/-- The cell of `one n` in `triangulationCylinder τ hτ` is the standard `n`-simplex. -/
@[simp]
theorem triangulationCylinder_cell_one (n : ℕ) :
    (triangulationCylinder τ hτ).cell (one n) = simplex.{u} n :=
  (rfl)

/-- In `triangulationCylinder τ hτ`, the face of the copy of `Y.cell i` at `s` has the index
`zero (Y.faceIdx i s)`. -/
@[simp]
theorem triangulationCylinder_faceIdx_zero (i : Y.ι) (s : (Y.cell i).Idx) :
    (triangulationCylinder τ hτ).faceIdx (zero i) s = zero (Y.faceIdx i s) :=
  (rfl)

/-- In `triangulationCylinder τ hτ`, the face of the cylinder of `i` at `s × Δ¹` has the index
`cyl (Y.faceIdx i s)`. -/
@[simp]
theorem triangulationCylinder_faceIdx_cyl_interval (i : Y.ι) (s : (τ.cell i).Idx) :
    (triangulationCylinder τ hτ).faceIdx (cyl i) (interval s : (τ.cell i).CylinderIdx) =
      cyl (Y.faceIdx i s) :=
  (rfl)

/-- In `triangulationCylinder τ hτ`, the face of the cylinder of `i` at `s × {0}` has the index
`zero (Y.faceIdx i s)`. -/
@[simp]
theorem triangulationCylinder_faceIdx_cyl_atZero (i : Y.ι) (s : (τ.cell i).Idx) :
    (triangulationCylinder τ hτ).faceIdx (cyl i) (atZero s : (τ.cell i).CylinderIdx) =
      zero (Y.faceIdx i s) :=
  (rfl)

/-- In `triangulationCylinder τ hτ`, the face of the cylinder of `i` at `σ × {1}` has the index
`one (σ.card - 1)`. -/
@[simp]
theorem triangulationCylinder_faceIdx_cyl_atOne (i : Y.ι) (σ : Face (τ.cell i).triangulation.K) :
    (triangulationCylinder τ hτ).faceIdx (cyl i) (atOne σ : (τ.cell i).CylinderIdx) =
      one (σ.val.card - 1) :=
  (rfl)

/-- In `triangulationCylinder τ hτ`, the face of the standard `n`-simplex at `V` has the index
`one (V.card - 1)`. -/
@[simp]
theorem triangulationCylinder_faceIdx_one (n : ℕ) (V : (simplex.{u} n).Idx) :
    (triangulationCylinder τ hτ).faceIdx (one n) V = one (V.val.card - 1) :=
  (rfl)

/-- In `triangulationCylinder τ hτ`, the face of the copy of `Y.cell i` at `s` is identified with
the copy of the cell of its index by the face identification `Y.faceIso i s` of `Y`. -/
@[simp]
theorem triangulationCylinder_faceIso_zero (i : Y.ι) (s : (Y.cell i).Idx) :
    (triangulationCylinder τ hτ).faceIso (zero i) s = Y.faceIso i s :=
  (rfl)

/-- In `triangulationCylinder τ hτ`, the face of the cylinder of `i` at `s × Δ¹` is identified
with the cylinder of `Y.faceIdx i s` by `PLCell.cylinderFaceIntervalIso`, followed by the cylinder
of the face identification `τ.faceIso i s`. -/
@[simp]
theorem triangulationCylinder_faceIso_cyl_interval (i : Y.ι) (s : (τ.cell i).Idx) :
    (triangulationCylinder τ hτ).faceIso (cyl i) (interval s : (τ.cell i).CylinderIdx) =
      cylinderFaceIntervalIso (τ.cell i) s ≫
        Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s) :=
  (rfl)

/-- In `triangulationCylinder τ hτ`, the face of the cylinder of `i` at `s × {0}` is identified
with the copy of `Y.cell (Y.faceIdx i s)` by `PLCell.cylinderFaceAtZeroIso`, followed by the face
identification `τ.faceIso i s` and the inverse of `τ.cellIso`. -/
@[simp]
theorem triangulationCylinder_faceIso_cyl_atZero (i : Y.ι) (s : (τ.cell i).Idx) :
    (triangulationCylinder τ hτ).faceIso (cyl i) (atZero s : (τ.cell i).CylinderIdx) =
      (τ.cell i).cylinderFaceAtZeroIso s ≫ τ.faceIso i s ≫ inv (τ.cellIso (Y.faceIdx i s)) :=
  (rfl)

/-- In `triangulationCylinder τ hτ`, the face of the cylinder of `i` at `σ × {1}` is identified
with the standard simplex of dimension `σ.card - 1` by `PLCell.cylinderFaceAtOneIso σ`, followed
by the increasing identification `PLCell.stdSimplexIsoSimplex`. -/
@[simp]
theorem triangulationCylinder_faceIso_cyl_atOne (i : Y.ι) (σ : Face (τ.cell i).triangulation.K) :
    (triangulationCylinder τ hτ).faceIso (cyl i) (atOne σ : (τ.cell i).CylinderIdx) =
      cylinderFaceAtOneIso σ ≫
        stdSimplexIsoSimplex (fintypeCard_face_eq_card_sub_one_add_one σ) :=
  (rfl)

/-- In `triangulationCylinder τ hτ`, the face of the standard `n`-simplex at `V` is identified
with the standard simplex of dimension `V.card - 1` by `PLCell.simplexFaceIso n V`. -/
@[simp]
theorem triangulationCylinder_faceIso_one (n : ℕ) (V : (simplex.{u} n).Idx) :
    (triangulationCylinder τ hτ).faceIso (one n) V = simplexFaceIso n V :=
  (rfl)

end MFSet

end SymplecticGeometry

end
