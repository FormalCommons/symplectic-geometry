/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.SimplexFace
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet

/-!
# The MF-set of standard simplices and their cylinders

This file defines the MF-set `SymplecticGeometry.MFSet.simplicialCylinder`. In each dimension `n`
it has three indices (`SymplecticGeometry.MFSet.SimplicialCylinderIdx`): a standard `n`-simplex
at the end `0`, a standard `n`-simplex at the end `1`, and the cylinder
`(PLCell.simplex n).cylinder` between them. The faces are as follows.

* On the two copies of the standard simplices, the faces are those of the standard simplicial
  MF-set `SymplecticGeometry.MFSet.simplicial`: the face at `V` has the index `V.card - 1` of the
  same copy, through `PLCell.simplexFaceIso n V`.
* On the cylinder of dimension `n`, the face at `V × {0}` has the index `V.card - 1` at the end
  `0`, through `PLCell.cylinderFaceAtZeroSimplexIso V`; the face at `σ × {1}` has the index
  `σ.card - 1` at the end `1`, through `PLCell.cylinderFaceAtOneSimplexIso σ`; and the face at
  `V × Δ¹` has the cylinder index `V.card - 1`, through
  `PLCell.cylinderFaceIntervalSimplexIso V`.

The axioms on faces of faces are the compatibilities proved in
`SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Simplex` and
`SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.SimplexFace`, and, on the copies of the
simplices, `PLCell.simplexFaceIso_face_comp_simplexFaceIso`. At the greatest stratum, the face
identifications are `PLCell.faceTopIso`, by `PLCell.simplexFaceIso_top_comp_eqToHom` and
`PLCell.cylinderFaceIntervalSimplexIso_top_comp_eqToHom`. The two copies of the standard
simplices are the images of two morphisms `simplicial ⟶ simplicialCylinder`
(`SymplecticGeometry.MFSet.simplicialCylinderι₀`, `SymplecticGeometry.MFSet.simplicialCylinderι₁`),
both injective on indices. A morphism from `simplicialCylinder` to an MF-set `Y` gives, by
composition with them, two morphisms `simplicial ⟶ Y`, and at each `n` a cell of `Y` that is a
cylinder on the standard `n`-simplex, whose faces are those of these two morphisms and of the
cylinders of lower dimension. Such cylinders between the simplices at the two ends appear in
Pardon's proof of [Pardon2016, Lemma 8.7.7].

## Main definitions

* `SymplecticGeometry.MFSet.SimplicialCylinderIdx`: the indices, three copies of `ℕ`.
* `SymplecticGeometry.MFSet.simplicialCylinder`: the MF-set of standard simplices and their
  cylinders.
* `SymplecticGeometry.MFSet.simplicialCylinderι₀`, `SymplecticGeometry.MFSet.simplicialCylinderι₁`:
  the inclusions of the standard simplicial MF-set at the two ends.

## Main results

* `SymplecticGeometry.MFSet.simplicialCylinder_cell_zero`, …,
  `SymplecticGeometry.MFSet.simplicialCylinder_faceIso_cyl_interval`: the cells, face indices and
  face identifications of each kind of index.
* `SymplecticGeometry.MFSet.simplicialCylinderι₀_map_injective`,
  `SymplecticGeometry.MFSet.simplicialCylinderι₁_map_injective`: the two inclusions are injective
  on indices.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory TauCeti.SetLike

namespace SymplecticGeometry

namespace MFSet

universe u

open PLCell PLCell.CylinderIdx

/-- The indices of the MF-set `SymplecticGeometry.MFSet.simplicialCylinder`: in each dimension
`n`, a standard simplex at the end `0`, a standard simplex at the end `1`, and the cylinder on the
standard simplex. -/
inductive SimplicialCylinderIdx : Type u
  /-- The standard `n`-simplex at the end `0`. -/
  | zero (n : ℕ)
  /-- The standard `n`-simplex at the end `1`. -/
  | one (n : ℕ)
  /-- The cylinder on the standard `n`-simplex. -/
  | cyl (n : ℕ)

namespace SimplicialCylinderIdx

/-- The cell of an index of `simplicialCylinder`: the standard `n`-simplex for `zero n` and
`one n`, and the cylinder on it for `cyl n`.

The body is exposed and `implicit_reducible`, so that `(cell (cyl n)).Idx` unfolds to the strata
`(PLCell.simplex n).CylinderIdx` of the cylinder when implicit arguments are unified. -/
@[expose, implicit_reducible]
def cell : SimplicialCylinderIdx.{u} → PLCell.{u}
  | zero n => simplex.{u} n
  | one n => simplex.{u} n
  | cyl n => (simplex.{u} n).cylinder

/-- The index of the face of the cell of an index of `simplicialCylinder` at a stratum: of the
same end and of dimension `V.card - 1` for the stratum `V` of a standard simplex; and, for the
cylinder, at the end `0` for `V × {0}`, at the end `1` for `σ × {1}`, and the cylinder for
`V × Δ¹`, of dimension `V.card - 1` or `σ.card - 1`. -/
@[expose, implicit_reducible]
def faceIdx : (i : SimplicialCylinderIdx.{u}) → i.cell.Idx → SimplicialCylinderIdx.{u}
  | zero _, V => zero (V.val.card - 1)
  | one _, V => one (V.val.card - 1)
  | cyl _, atZero V => zero (V.val.card - 1)
  | cyl _, atOne σ => one (σ.val.card - 1)
  | cyl _, interval V => cyl (V.val.card - 1)

/-- The identification of the face of the cell of an index of `simplicialCylinder` with the cell
of its face index: `PLCell.simplexFaceIso` on the standard simplices, and on the cylinder
`PLCell.cylinderFaceAtZeroSimplexIso`, `PLCell.cylinderFaceAtOneSimplexIso` and
`PLCell.cylinderFaceIntervalSimplexIso` at the three kinds of strata. -/
@[expose]
def faceIso : (i : SimplicialCylinderIdx.{u}) → (s : i.cell.Idx) →
    i.cell.face s ⟶ (i.faceIdx s).cell
  | zero n, V => simplexFaceIso n V
  | one n, V => simplexFaceIso n V
  | cyl _, atZero V => cylinderFaceAtZeroSimplexIso V
  | cyl _, atOne σ => cylinderFaceAtOneSimplexIso σ
  | cyl _, interval V => cylinderFaceIntervalSimplexIso V

/-- The face identification at a stratum, moved along an equality of strata. -/
private theorem faceIso_eq_of_eq {i : SimplicialCylinderIdx.{u}} {s s' : i.cell.Idx}
    (h : s = s') :
    faceIso i s = eqToHom (congrArg i.cell.face h) ≫ faceIso i s' ≫
      eqToHom (congrArg (fun s => (faceIdx i s).cell) h.symm) := by
  subst h
  simp

/-- The face of the cell of an index at its greatest stratum has that index. -/
theorem faceIdx_top (i : SimplicialCylinderIdx.{u}) : faceIdx i ⊤ = i := by
  rcases i with n | n | n <;>
    exact congrArg _ ((simplex_dim ⊤).symm.trans simplex_dim_top)

/-- At the greatest stratum, the face identification is `PLCell.faceTopIso`, followed by the cast
along `faceIdx_top`. -/
theorem faceIso_top (i : SimplicialCylinderIdx.{u}) :
    faceIso i ⊤ = i.cell.faceTopIso ≫ eqToHom (congrArg cell (faceIdx_top i).symm) := by
  rcases i with n | n | n
  · exact (comp_eqToHom_iff _ _ _).mp (simplexFaceIso_top_comp_eqToHom n)
  · exact (comp_eqToHom_iff _ _ _).mp (simplexFaceIso_top_comp_eqToHom n)
  · exact (comp_eqToHom_iff _ _ _).mp (cylinderFaceIntervalSimplexIso_top_comp_eqToHom n)

/-- The face index, at the image of a stratum `t` of the face at `s`, of the face index at `s` is
the face index at `t`. -/
theorem faceIdx_faceIdx (i : SimplicialCylinderIdx.{u}) (s : i.cell.Idx)
    (t : (i.cell.face s).Idx) :
    faceIdx (faceIdx i s) ((faceIso i s).idxIso t) = faceIdx i t.val := by
  rcases i with n | n | n
  · exact congrArg (fun k => zero (k - 1)) (card_coe_simplexFaceIso_idxIso_apply s t)
  · exact congrArg (fun k => one (k - 1)) (card_coe_simplexFaceIso_idxIso_apply s t)
  obtain ⟨c, hc⟩ := t
  rcases s with V | V | σ <;> rcases c with W | W | τ
  · exact (congrArg (faceIdx (cyl (V.val.card - 1)))
      (cylinderFaceIntervalSimplexIso_idxIso_interval
        (t := ⟨interval W, hc⟩) (W := ⟨W, interval_le_interval_iff.mp hc⟩) rfl)).trans
      (congrArg (fun k => cyl (k - 1)) (card_coe_simplexFaceIso_idxIso_apply V _))
  · exact (congrArg (faceIdx (cyl (V.val.card - 1)))
      (cylinderFaceIntervalSimplexIso_idxIso_atZero
        (W := ⟨W, atZero_le_interval_iff.mp hc⟩) rfl)).trans
      (congrArg (fun k => zero (k - 1)) (card_coe_simplexFaceIso_idxIso_apply V _))
  · have hρ := cylinderFaceIntervalSimplexIso_idxIso_atOne (V := V) (t := ⟨atOne τ, hc⟩) rfl
    exact (congrArg (faceIdx (cyl (V.val.card - 1))) hρ).trans
      (congrArg (fun k => one (k - 1)) (card_of_cylinderFaceIntervalSimplexIso_idxIso_eq_atOne
        rfl hρ))
  · exact absurd hc not_interval_le_atZero
  · exact congrArg (fun k => zero (k - 1)) (card_coe_cylinderFaceAtZeroSimplexIso_idxIso_apply
      (W := ⟨W, atZero_le_atZero_iff.mp hc⟩) rfl)
  · exact absurd hc not_atOne_le_atZero
  · exact absurd hc not_interval_le_atOne
  · exact absurd hc not_atZero_le_atOne
  · exact congrArg (fun k => one (k - 1)) (card_coe_cylinderFaceAtOneSimplexIso_idxIso_apply
      (t := ⟨atOne τ, hc⟩) rfl)

/-- The face identifications are strictly transitive: the face at `t` of the identification at
`s`, followed by the identification at the image of `t` and the cast along `faceIdx_faceIdx`, is
`PLCell.faceFaceIso` followed by the identification at `t`. -/
theorem faceIso_faceIso (i : SimplicialCylinderIdx.{u}) (s : i.cell.Idx)
    (t : (i.cell.face s).Idx) :
    (faceIso i s).face t ≫ faceIso (faceIdx i s) ((faceIso i s).idxIso t) ≫
        eqToHom (congrArg cell (faceIdx_faceIdx i s t)) =
      i.cell.faceFaceIso s t ≫ faceIso i t.val := by
  rcases i with n | n | n
  · exact simplexFaceIso_face_comp_simplexFaceIso s t
  · exact simplexFaceIso_face_comp_simplexFaceIso s t
  obtain ⟨c, hc⟩ := t
  rcases s with V | V | σ <;> rcases c with W | W | τ
  · have h := cylinderFaceIntervalSimplexIso_idxIso_interval
      (t := ⟨interval W, hc⟩) (W := ⟨W, interval_le_interval_iff.mp hc⟩) rfl
    have L := cylinderFaceIntervalSimplexIso_face_comp_interval ⟨interval W, hc⟩
      (W := ⟨W, interval_le_interval_iff.mp hc⟩) rfl
    rw [eqToHom_refl, Category.id_comp] at L
    refine (congrArg (fun g => _ ≫ g ≫ _) (faceIso_eq_of_eq h)).trans ?_
    simp only [Category.assoc, eqToHom_trans]
    exact L
  · have h := cylinderFaceIntervalSimplexIso_idxIso_atZero
      (t := ⟨atZero W, hc⟩) (W := ⟨W, atZero_le_interval_iff.mp hc⟩) rfl
    have L := cylinderFaceIntervalSimplexIso_face_comp_atZero ⟨atZero W, hc⟩
      (W := ⟨W, atZero_le_interval_iff.mp hc⟩) rfl
    rw [eqToHom_refl, Category.id_comp] at L
    refine (congrArg (fun g => _ ≫ g ≫ _) (faceIso_eq_of_eq h)).trans ?_
    simp only [Category.assoc, eqToHom_trans]
    exact L
  · have h := cylinderFaceIntervalSimplexIso_idxIso_atOne (V := V) (t := ⟨atOne τ, hc⟩) rfl
    have L := cylinderFaceIntervalSimplexIso_face_comp_atOne _ rfl h
    rw [eqToHom_refl, Category.id_comp] at L
    refine (congrArg (fun g => _ ≫ g ≫ _) (faceIso_eq_of_eq h)).trans ?_
    simp only [Category.assoc, eqToHom_trans]
    exact L
  · exact absurd hc not_interval_le_atZero
  · have L := cylinderFaceAtZeroSimplexIso_face_comp_simplexFaceIso ⟨atZero W, hc⟩
      (W := ⟨W, atZero_le_atZero_iff.mp hc⟩) rfl
    rw [eqToHom_refl, Category.id_comp] at L
    exact L
  · exact absurd hc not_atOne_le_atZero
  · exact absurd hc not_interval_le_atOne
  · exact absurd hc not_atZero_le_atOne
  · have L := cylinderFaceAtOneSimplexIso_face_comp_simplexFaceIso (t := ⟨atOne τ, hc⟩) rfl
    rw [eqToHom_refl, Category.id_comp] at L
    exact L

end SimplicialCylinderIdx

open SimplicialCylinderIdx

/-- The **MF-set of standard simplices and their cylinders**: in each dimension `n`, the standard
`n`-simplex at the end `0` (`SimplicialCylinderIdx.zero n`), the standard `n`-simplex at the end
`1` (`SimplicialCylinderIdx.one n`) and the cylinder `(PLCell.simplex n).cylinder` between them
(`SimplicialCylinderIdx.cyl n`). The faces of the simplices at the two ends are those of
`SymplecticGeometry.MFSet.simplicial`, at the same end. The face of the cylinder at `V × {0}` is
the simplex of dimension `V.card - 1` at the end `0`, through
`PLCell.cylinderFaceAtZeroSimplexIso V`; its face at `σ × {1}` is the simplex of dimension
`σ.card - 1` at the end `1`, through `PLCell.cylinderFaceAtOneSimplexIso σ`; and its face at
`V × Δ¹` is the cylinder of dimension `V.card - 1`, through
`PLCell.cylinderFaceIntervalSimplexIso V`. -/
@[expose, implicit_reducible]
def simplicialCylinder : MFSet.{u} where
  ι := SimplicialCylinderIdx.{u}
  cell := SimplicialCylinderIdx.cell
  faceIdx := SimplicialCylinderIdx.faceIdx
  faceIso := SimplicialCylinderIdx.faceIso
  faceIdx_top := SimplicialCylinderIdx.faceIdx_top
  faceIso_top := SimplicialCylinderIdx.faceIso_top
  faceIdx_faceIdx := SimplicialCylinderIdx.faceIdx_faceIdx
  faceIso_faceIso := SimplicialCylinderIdx.faceIso_faceIso

/-- The indices of `simplicialCylinder` are `SimplicialCylinderIdx`. -/
@[simp]
theorem simplicialCylinder_ι : simplicialCylinder.{u}.ι = SimplicialCylinderIdx.{u} :=
  (rfl)

/-- The cell of `zero n` in `simplicialCylinder` is the standard `n`-simplex. -/
@[simp]
theorem simplicialCylinder_cell_zero (n : ℕ) :
    simplicialCylinder.cell (zero n) = simplex.{u} n :=
  (rfl)

/-- The cell of `one n` in `simplicialCylinder` is the standard `n`-simplex. -/
@[simp]
theorem simplicialCylinder_cell_one (n : ℕ) :
    simplicialCylinder.cell (one n) = simplex.{u} n :=
  (rfl)

/-- The cell of `cyl n` in `simplicialCylinder` is the cylinder on the standard `n`-simplex. -/
@[simp]
theorem simplicialCylinder_cell_cyl (n : ℕ) :
    simplicialCylinder.cell (cyl n) = (simplex.{u} n).cylinder :=
  (rfl)

/-- In `simplicialCylinder`, the face of the standard `n`-simplex at the end `0` at a stratum `V`
has the index `zero (V.card - 1)`. -/
@[simp]
theorem simplicialCylinder_faceIdx_zero (n : ℕ) (V : (simplex.{u} n).Idx) :
    simplicialCylinder.faceIdx (zero n) V = zero (V.val.card - 1) :=
  (rfl)

/-- In `simplicialCylinder`, the face of the standard `n`-simplex at the end `1` at a stratum `V`
has the index `one (V.card - 1)`. -/
@[simp]
theorem simplicialCylinder_faceIdx_one (n : ℕ) (V : (simplex.{u} n).Idx) :
    simplicialCylinder.faceIdx (one n) V = one (V.val.card - 1) :=
  (rfl)

/-- In `simplicialCylinder`, the face of the cylinder on the standard `n`-simplex at `V × {0}` has
the index `zero (V.card - 1)`. -/
@[simp]
theorem simplicialCylinder_faceIdx_cyl_atZero (n : ℕ) (V : (simplex.{u} n).Idx) :
    simplicialCylinder.faceIdx (cyl n) (atZero V : (simplex.{u} n).CylinderIdx) =
      zero (V.val.card - 1) :=
  (rfl)

/-- In `simplicialCylinder`, the face of the cylinder on the standard `n`-simplex at `σ × {1}` has
the index `one (σ.card - 1)`. -/
@[simp]
theorem simplicialCylinder_faceIdx_cyl_atOne (n : ℕ) (σ : Face (simplex.{u} n).triangulation.K) :
    simplicialCylinder.faceIdx (cyl n) (atOne σ : (simplex.{u} n).CylinderIdx) =
      one (σ.val.card - 1) :=
  (rfl)

/-- In `simplicialCylinder`, the face of the cylinder on the standard `n`-simplex at `V × Δ¹` has
the index `cyl (V.card - 1)`. -/
@[simp]
theorem simplicialCylinder_faceIdx_cyl_interval (n : ℕ) (V : (simplex.{u} n).Idx) :
    simplicialCylinder.faceIdx (cyl n) (interval V : (simplex.{u} n).CylinderIdx) =
      cyl (V.val.card - 1) :=
  (rfl)

/-- In `simplicialCylinder`, the face of the standard `n`-simplex at the end `0` at `V` is
identified with the standard simplex of dimension `V.card - 1` by `PLCell.simplexFaceIso n V`. -/
@[simp]
theorem simplicialCylinder_faceIso_zero (n : ℕ) (V : (simplex.{u} n).Idx) :
    simplicialCylinder.faceIso (zero n) V = simplexFaceIso n V :=
  (rfl)

/-- In `simplicialCylinder`, the face of the standard `n`-simplex at the end `1` at `V` is
identified with the standard simplex of dimension `V.card - 1` by `PLCell.simplexFaceIso n V`. -/
@[simp]
theorem simplicialCylinder_faceIso_one (n : ℕ) (V : (simplex.{u} n).Idx) :
    simplicialCylinder.faceIso (one n) V = simplexFaceIso n V :=
  (rfl)

/-- In `simplicialCylinder`, the face of the cylinder on the standard `n`-simplex at `V × {0}` is
identified with the standard simplex of dimension `V.card - 1` by
`PLCell.cylinderFaceAtZeroSimplexIso V`. -/
@[simp]
theorem simplicialCylinder_faceIso_cyl_atZero (n : ℕ) (V : (simplex.{u} n).Idx) :
    simplicialCylinder.faceIso (cyl n) (atZero V : (simplex.{u} n).CylinderIdx) =
      cylinderFaceAtZeroSimplexIso V :=
  (rfl)

/-- In `simplicialCylinder`, the face of the cylinder on the standard `n`-simplex at `σ × {1}` is
identified with the standard simplex of dimension `σ.card - 1` by
`PLCell.cylinderFaceAtOneSimplexIso σ`. -/
@[simp]
theorem simplicialCylinder_faceIso_cyl_atOne (n : ℕ) (σ : Face (simplex.{u} n).triangulation.K) :
    simplicialCylinder.faceIso (cyl n) (atOne σ : (simplex.{u} n).CylinderIdx) =
      cylinderFaceAtOneSimplexIso σ :=
  (rfl)

/-- In `simplicialCylinder`, the face of the cylinder on the standard `n`-simplex at `V × Δ¹` is
identified with the cylinder on the standard simplex of dimension `V.card - 1` by
`PLCell.cylinderFaceIntervalSimplexIso V`. -/
@[simp]
theorem simplicialCylinder_faceIso_cyl_interval (n : ℕ) (V : (simplex.{u} n).Idx) :
    simplicialCylinder.faceIso (cyl n) (interval V : (simplex.{u} n).CylinderIdx) =
      cylinderFaceIntervalSimplexIso V :=
  (rfl)

/-! ### The two ends -/

/-- The inclusion of the standard simplicial MF-set into `simplicialCylinder` at the end `0`: it
sends `n` to `zero n`, with the identity of the standard `n`-simplex. -/
@[expose]
def simplicialCylinderι₀ : simplicial.{u} ⟶ simplicialCylinder.{u} where
  map n := zero n.down
  iso n := 𝟙 (simplex.{u} n.down)
  map_faceIdx _ _ := rfl
  -- The cells and face identifications at these indices are those of `simplicial`.
  faceIso_comp_iso := Hom.faceIso_comp_iso (𝟙 simplicial.{u})

/-- The inclusion of the standard simplicial MF-set into `simplicialCylinder` at the end `1`: it
sends `n` to `one n`, with the identity of the standard `n`-simplex. -/
@[expose]
def simplicialCylinderι₁ : simplicial.{u} ⟶ simplicialCylinder.{u} where
  map n := one n.down
  iso n := 𝟙 (simplex.{u} n.down)
  map_faceIdx _ _ := rfl
  -- The cells and face identifications at these indices are those of `simplicial`.
  faceIso_comp_iso := Hom.faceIso_comp_iso (𝟙 simplicial.{u})

/-- The inclusion at the end `0` sends `n` to `zero n`. -/
@[simp]
theorem simplicialCylinderι₀_map (n : ULift.{u} ℕ) : simplicialCylinderι₀.map n = zero n.down :=
  (rfl)

/-- The isomorphisms of cells of the inclusion at the end `0` are identities. -/
@[simp]
theorem simplicialCylinderι₀_iso (n : ULift.{u} ℕ) :
    simplicialCylinderι₀.iso n = 𝟙 (simplex.{u} n.down) :=
  (rfl)

/-- The inclusion at the end `1` sends `n` to `one n`. -/
@[simp]
theorem simplicialCylinderι₁_map (n : ULift.{u} ℕ) : simplicialCylinderι₁.map n = one n.down :=
  (rfl)

/-- The isomorphisms of cells of the inclusion at the end `1` are identities. -/
@[simp]
theorem simplicialCylinderι₁_iso (n : ULift.{u} ℕ) :
    simplicialCylinderι₁.iso n = 𝟙 (simplex.{u} n.down) :=
  (rfl)

/-- The inclusion of the standard simplicial MF-set at the end `0` is injective on indices. -/
theorem simplicialCylinderι₀_map_injective :
    Function.Injective (simplicialCylinderι₀.{u}.map) := fun _ _ h =>
  ULift.ext (zero.inj h)

/-- The inclusion of the standard simplicial MF-set at the end `1` is injective on indices. -/
theorem simplicialCylinderι₁_map_injective :
    Function.Injective (simplicialCylinderι₁.{u}.map) := fun _ _ h =>
  ULift.ext (one.inj h)

/-- The two ends of `simplicialCylinder` have disjoint images. -/
theorem simplicialCylinderι₀_map_ne_simplicialCylinderι₁_map (m n : ULift.{u} ℕ) :
    simplicialCylinderι₀.map m ≠ simplicialCylinderι₁.map n :=
  SimplicialCylinderIdx.noConfusion

end MFSet

end SymplecticGeometry

end
