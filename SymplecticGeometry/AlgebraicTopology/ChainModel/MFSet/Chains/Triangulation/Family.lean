/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.FundamentalChain
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.TriangulationCylinder

/-!
# Maps of families along an assignment of simplices

Let `τ` be a triangulation of an MF-set `Y` and `a : τ.SimplexAssignment S` an assignment of its
simplices to an MF-set `S`. For a family `F` over `Y` and a family `G` over `S`, a **map of
families along `a`** (`SymplecticGeometry.MFSet.Family.HomAlong a F G`) is a map
`app i σ : F.obj i → G.obj (a.idx i σ)` for each index `i` of `Y` and each simplex `σ` of the
triangulation of `τ.cell i`, compatible with faces in two ways:

* with the faces of simplices: for a face `ρ` of `σ`, restricting in `G` at the stratum of
  `S.cell (a.idx i σ)` that `a.iso i σ` makes of `ρ` turns the map of `σ` into the map of `ρ`,
  through the equality of indices `a.faceIdx_idx`;
* with the faces of cells: for a simplex `ρ` in the face of `τ.cell i` at `s`, restricting in `F`
  at `s` and then taking the map of the image of `ρ` under `τ.faceIso i s` is the map of `ρ`,
  through the equality of indices `a.idx_faceOrderIso`.

These are what a map of chains from `F` to `G`, which sends a generator `(i, x)` to a sum over the
simplices `σ` of the top dimension of `τ.cell i` of the generators `(a.idx i σ, app i σ x)`, needs
to commute with the differentials. It plays for `a` the part that a morphism of families over a
morphism of MF-sets, `SymplecticGeometry.MFSet.Family.HomOver`, plays for that morphism, and its
API follows that of `HomOver`.

In each degree `n`, a map `φ` along `a` gives a linear map of chains over `ℤ`
(`SymplecticGeometry.MFSet.Family.intChainsAlong`), built out of the direct sum like
`SymplecticGeometry.MFSet.Triangulation.intChainsToSimplicial`: the summand of a generator
`(i, x)` goes to the sum over the `n`-simplices `σ` of the triangulation of `τ.cell i`, weighted
by the coefficients of the fundamental chain of the transported orientation, of the summands of
the generators `(a.idx i σ, φ.app i σ x)` on the standard orientation carried by `a.iso i σ`.

The families of continuous maps from the cells to a space `X` have such a map along every
assignment (`SymplecticGeometry.MFSet.cellMapFamilyHomAlong`): a continuous map on
`Y.cell i` goes, at `σ`, to its restriction to the closed simplex `σ` of `τ.cell i`, read on
`S.cell (a.idx i σ)` through `a.iso i σ`. It is the restriction to the face at `σ × {1}`, in the
family of continuous maps from the cells of the cylinder MF-set
`SymplecticGeometry.MFSet.triangulationCylinder a`, of the map after the first projection of the
cylinder on `τ.cell i`, so its two compatibilities are those of that family's restrictions to
faces of faces. For an ordered triangulation, its case of the assignment by dimension,
`cellMapFamilyHomAlong X (τ.simplicialAssignment hτ)`, is the data of the family form of the chain
map `SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial` of [Pardon2016, Lemma 8.7.7].

## Main definitions

* `SymplecticGeometry.MFSet.Family.HomAlong`: a map of families along an assignment of the
  simplices of a triangulation.
* `SymplecticGeometry.MFSet.cylinderLift`: a continuous map on a cell of `Y` after the first
  projection of the cylinder on the triangulated cell, as an element of the family of continuous
  maps from the cells of the cylinder MF-set.
* `SymplecticGeometry.MFSet.cellMapFamilyHomAlong`: the map along an assignment of the
  families of continuous maps from the cells to a space.
* `SymplecticGeometry.MFSet.Family.intChainsAlong`: the map of chains over `ℤ` in each
  degree along a map of families along `a`.

## Main results

* `SymplecticGeometry.MFSet.Family.HomAlong.ext`: maps along `a` are equal when their maps agree.
* `SymplecticGeometry.MFSet.Family.HomAlong.res_app_heq`,
  `SymplecticGeometry.MFSet.Family.HomAlong.app_res_heq`: the two compatibilities as
  heterogeneous equalities, at any form of the stratum and of the simplex.
* `SymplecticGeometry.MFSet.Family.HomAlong.faceAt_mk_app`: the face of the generator
  `(a.idx i σ, app i σ x)` at the stratum of a face `ρ` of `σ` is the generator
  `(a.idx i ρ, app i ρ x)`.
* `SymplecticGeometry.MFSet.cylinderLift_res`: the cylinder lift of the restriction of a map to
  the face of a cell at `s` is the restriction of its cylinder lift to the face at `s × Δ¹`.
* `SymplecticGeometry.MFSet.Family.intChainsAlong_intChainsLof`: the map of chains along
  `φ` on the summand of a generator.
* `SymplecticGeometry.MFSet.cellMapFamilyHomAlong_app_apply`: the map along `a` of the
  families of continuous maps on points.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory TauCeti.SetLike

namespace SymplecticGeometry

universe u v v'

namespace MFSet

open PLCell PLCell.CylinderIdx

variable {Y S : MFSet.{u}} {τ : Y.Triangulation}

namespace Family

/-- A **map of families along an assignment of simplices** `a : τ.SimplexAssignment S`, from a
family `F` over `Y` to a family `G` over `S`: a map `app i σ : F.obj i → G.obj (a.idx i σ)` for each
index `i` of `Y` and each simplex `σ` of the triangulation of `τ.cell i`, such that

* for a face `ρ` of `σ`, given by a stratum `t` of the face at `σ × {1}` of the cylinder on
  `τ.cell i` with `t.val = ρ × {1}`, restricting the map of `σ` in `G` at the image of `t` under
  `PLCell.cylinderFaceAtOneIso σ ≫ a.iso i σ` is the map of `ρ`, up to the cast along
  `a.faceIdx_idx`;
* for a simplex `ρ` in the face of `τ.cell i` at `s`, the map at `Y.faceIdx i s` of the image of
  `ρ` under `τ.faceIso i s`, after the restriction of `F` at `s`, is the map of `ρ`, up to the cast
  along `a.idx_faceOrderIso`.

The types of `F` and `G` may live in different universes. -/
structure HomAlong (a : τ.SimplexAssignment S) (F : Family.{u, v} Y) (G : Family.{u, v'} S) where
  /-- The map at an index and a simplex of the triangulation of its cell. -/
  app : ∀ (i : Y.ι) (σ : Face (τ.cell i).triangulation.K), F.obj i → G.obj (a.idx i σ)
  /-- Restricting the map of a simplex to a face of the simplex gives the map of the face, up to
  the cast along `a.faceIdx_idx`. -/
  cast_res_app : ∀ (i : Y.ι) (σ : Face (τ.cell i).triangulation.K)
    (t : ((τ.cell i).cylinder.face (atOne σ : (τ.cell i).CylinderIdx)).Idx)
    {ρ : Face (τ.cell i).triangulation.K} (ht : t.val = atOne ρ) (x : F.obj i),
    cast (congrArg G.obj (a.faceIdx_idx i σ t ht))
      (G.res (a.idx i σ) ((cylinderFaceAtOneIso σ ≫ a.iso i σ).idxIso t) (app i σ x)) =
        app i ρ x
  /-- The map of the image under `τ.faceIso i s` of a simplex in the face at `s`, after the
  restriction at `s`, is the map of the simplex, up to the cast along `a.idx_faceOrderIso`. -/
  cast_app_res : ∀ (i : Y.ι) (s : (τ.cell i).Idx) (ρ : Face (τ.cell i).triangulation.K)
    (hc : (atOne ρ : (τ.cell i).CylinderIdx) ≤ interval s) (x : F.obj i),
    cast (congrArg G.obj (a.idx_faceOrderIso i s ρ hc))
      (app (Y.faceIdx i s) (Iso.faceOrderIso (τ.faceIso i s) (τ.vertexEquiv i s)
        (τ.realizes_faceIso i s) (facePreimage ρ.val (atOne_le_interval_iff.mp hc)))
        (F.res i s x)) = app i ρ x

namespace HomAlong

variable {a : τ.SimplexAssignment S} {F : Family.{u, v} Y} {G : Family.{u, v'} S}

/-- Two maps of families along `a` are equal when their maps agree at every element. -/
@[ext]
theorem ext {φ ψ : F.HomAlong a G}
    (h : ∀ (i : Y.ι) (σ : Face (τ.cell i).triangulation.K) (x : F.obj i),
      φ.app i σ x = ψ.app i σ x) : φ = ψ := by
  obtain ⟨φ, _, _⟩ := φ
  obtain ⟨ψ, _, _⟩ := ψ
  obtain rfl : φ = ψ := funext fun i => funext fun σ => funext (h i σ)
  rfl

/-- The compatibility of a map along `a` with the faces of simplices, as a heterogeneous equality
and at a stratum `t'` of `S.cell (a.idx i σ)` given with a proof that it is the image of `t`:
restricting the map of `σ` at `t'` gives the map of the face `ρ` of `σ` with `t.val = ρ × {1}`. -/
theorem res_app_heq (φ : F.HomAlong a G) (i : Y.ι) (σ : Face (τ.cell i).triangulation.K)
    (t : ((τ.cell i).cylinder.face (atOne σ : (τ.cell i).CylinderIdx)).Idx)
    {ρ : Face (τ.cell i).triangulation.K} (ht : t.val = atOne ρ)
    {t' : (S.cell (a.idx i σ)).Idx} (htt' : (cylinderFaceAtOneIso σ ≫ a.iso i σ).idxIso t = t')
    (x : F.obj i) :
    G.res (a.idx i σ) t' (φ.app i σ x) ≍ φ.app i ρ x := by
  subst htt'
  exact (cast_heq _ _).symm.trans (heq_of_eq (φ.cast_res_app i σ t ht x))

/-- The compatibility of a map along `a` with the faces of cells, as a heterogeneous equality and
at a simplex `ρ'` given with a proof that it is the image under `τ.faceIso i s` of the simplex `ρ`
in the face at `s`: the map of `ρ'` after the restriction at `s` is the map of `ρ`. -/
theorem app_res_heq (φ : F.HomAlong a G) (i : Y.ι) (s : (τ.cell i).Idx)
    {ρ : Face (τ.cell i).triangulation.K} (hc : (atOne ρ : (τ.cell i).CylinderIdx) ≤ interval s)
    {ρ' : Face (τ.cell (Y.faceIdx i s)).triangulation.K}
    (hρ' : Iso.faceOrderIso (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)
      (facePreimage ρ.val (atOne_le_interval_iff.mp hc)) = ρ') (x : F.obj i) :
    φ.app (Y.faceIdx i s) ρ' (F.res i s x) ≍ φ.app i ρ x := by
  subst hρ'
  exact (cast_heq _ _).symm.trans (heq_of_eq (φ.cast_app_res i s ρ hc x))

/-- The face of the generator `(a.idx i σ, φ.app i σ x)` at a stratum `t'` of `S.cell (a.idx i σ)`
that is the image under `PLCell.cylinderFaceAtOneIso σ ≫ a.iso i σ` of a stratum `t` with
`t.val = ρ × {1}` is the generator `(a.idx i ρ, φ.app i ρ x)`. -/
theorem faceAt_mk_app (φ : F.HomAlong a G) {m n : ℕ} (i : Y.ι)
    (σ : Face (τ.cell i).triangulation.K) (hσ : (S.cell (a.idx i σ)).dim ⊤ = m) (x : F.obj i)
    (t : ((τ.cell i).cylinder.face (atOne σ : (τ.cell i).CylinderIdx)).Idx)
    {ρ : Face (τ.cell i).triangulation.K} (ht : t.val = atOne ρ)
    {t' : (S.cell (a.idx i σ)).Idx} (htt' : (cylinderFaceAtOneIso σ ≫ a.iso i σ).idxIso t = t')
    (ht' : (S.cell (a.idx i σ)).dim t' = n) (hρ : (S.cell (a.idx i ρ)).dim ⊤ = n) :
    (Generator.mk (a.idx i σ) hσ (φ.app i σ x)).faceAt t' ht' =
      Generator.mk (a.idx i ρ) hρ (φ.app i ρ x) := by
  subst htt'
  exact Generator.ext (a.faceIdx_idx i σ t ht) (φ.cast_res_app i σ t ht x)

end HomAlong

/-! ### The map of chains in each degree -/

variable {a : τ.SimplexAssignment S} {F : Family.{u, v} Y} {G : Family.{u, v'} S}

open AbstractSimplicialComplex (RealizationCell)
open TauCeti (OrderedSimplicialChain)

open scoped Classical in
/-- The **map of chains over `ℤ` in degree `n` along `φ`**. The summand of a generator `g` of `F`,
on an orientation `z` of the top stratum of `Y.cell g.idx`, goes to the sum over the simplices `c`
of dimension `n` of the triangulation of `τ.cell g.idx` of the coefficient of `c` in the
fundamental chain of the transport of `z` along `τ.cellIso g.idx`, times the summand of the
generator `(a.idx g.idx c, φ.app g.idx c g.val)` of `G` on the transport along `a.iso g.idx c` of
the standard orientation of the standard simplex on the vertices of `c`
(`SymplecticGeometry.MFSet.Family.intChainsAlong_intChainsLof`). -/
def intChainsAlong (φ : F.HomAlong a G) (n : ℕ) : F.intChains n →ₗ[ℤ] G.intChains n :=
  DirectSum.toModule ℤ (F.Generator n) _ fun g =>
    ∑ᶠ c : RealizationCell (τ.cell g.idx).triangulation.K n,
      (FunLike.evalLinearMap ℤ _ c.val.val ∘ₗ
          OrderedSimplicialChain.toFinsetFinsupp ℤ ((τ.cell g.idx).dim ⊤) ∘ₗ
          (τ.cell g.idx).fundamentalChain ⊤ ∘ₗ
          ((τ.cellIso g.idx).orientationEquiv (Iso.idxIso _).map_top).toLinearMap).smulRight
        (G.intChainsLof ⟨a.idx g.idx c.val,
            (a.dim_top_cell_idx g.idx c.val).trans (Nat.sub_eq_of_eq_add c.prop),
            φ.app g.idx c.val g.val⟩
          ((a.iso g.idx c.val).orientationEquiv (Iso.idxIso _).map_top
            (stdSimplexOrientation ⊤)))

open scoped Classical in
/-- The map of chains along `φ` is the map out of the direct sum that sends the summand of each
generator `g` to the sum over the simplices `c` of dimension `n` of the triangulation of
`τ.cell g.idx` of the coefficient of `c` in the transported fundamental chain, times the summand
of the generator `(a.idx g.idx c, φ.app g.idx c g.val)` on the transported standard orientation. -/
theorem intChainsAlong_def (φ : F.HomAlong a G) (n : ℕ) :
    intChainsAlong φ n = DirectSum.toModule ℤ (F.Generator n) _ fun g =>
      ∑ᶠ c : RealizationCell (τ.cell g.idx).triangulation.K n,
        (FunLike.evalLinearMap ℤ _ c.val.val ∘ₗ
            OrderedSimplicialChain.toFinsetFinsupp ℤ ((τ.cell g.idx).dim ⊤) ∘ₗ
            (τ.cell g.idx).fundamentalChain ⊤ ∘ₗ
            ((τ.cellIso g.idx).orientationEquiv (Iso.idxIso _).map_top).toLinearMap).smulRight
          (G.intChainsLof ⟨a.idx g.idx c.val,
              (a.dim_top_cell_idx g.idx c.val).trans (Nat.sub_eq_of_eq_add c.prop),
              φ.app g.idx c.val g.val⟩
            ((a.iso g.idx c.val).orientationEquiv (Iso.idxIso _).map_top
              (stdSimplexOrientation ⊤))) :=
  (rfl)

/-- The map of chains along `φ` on the summand of a generator `g`, at an orientation `z`: the sum,
over the simplices `c` of dimension `n` of the triangulation of `τ.cell g.idx`, of the coefficient
of `c` in the fundamental chain of the transport of `z` along `τ.cellIso g.idx`, times the summand
of the generator `(a.idx g.idx c, φ.app g.idx c g.val)` on the transport along `a.iso g.idx c` of
the standard orientation of the standard simplex on the vertices of `c`. -/
@[simp]
theorem intChainsAlong_intChainsLof (φ : F.HomAlong a G) {n : ℕ} (g : F.Generator n)
    (z : (Y.cell g.idx).orientation ⊤) :
    intChainsAlong φ n (F.intChainsLof g z) =
      ∑ᶠ c : RealizationCell (τ.cell g.idx).triangulation.K n,
        OrderedSimplicialChain.toFinsetFinsupp ℤ ((τ.cell g.idx).dim ⊤)
            ((τ.cell g.idx).fundamentalChain ⊤
              ((τ.cellIso g.idx).orientationEquiv (Iso.idxIso _).map_top z)) c.val.val •
          G.intChainsLof ⟨a.idx g.idx c.val,
              (a.dim_top_cell_idx g.idx c.val).trans (Nat.sub_eq_of_eq_add c.prop),
              φ.app g.idx c.val g.val⟩
            ((a.iso g.idx c.val).orientationEquiv (Iso.idxIso _).map_top
              (stdSimplexOrientation ⊤)) := by
  classical
  rw [intChainsAlong_def, Family.intChainsLof_def, DirectSum.toModule_lof,
    ← LinearMap.applyₗ_apply_apply (R := ℤ), map_finsum _ (Set.toFinite _)]
  simp only [LinearMap.applyₗ_apply_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply]

end Family

/-! ### The families of continuous maps from the cells -/

section CellMapFamily

open TriangulationCylinderIdx (cyl)

variable (X : Type v) [TopologicalSpace X] (a : τ.SimplexAssignment S)

/-- The **cylinder lift** of a continuous map `x` on `Y.cell i` along an assignment `a`: the
element at the cylinder `cyl i` on `τ.cell i` of the family of continuous maps from the cells of
the cylinder MF-set `triangulationCylinder a` that takes a point of the cylinder to the value of
`x`, read on `τ.cell i` by `Triangulation.cellMap`, at its first coordinate
(`cylinderLift_apply`). -/
def cylinderLift (i : Y.ι) (x : C(Y.cell i, X)) :
    ((triangulationCylinder a).cellMapFamily X).obj (cyl i) :=
  (τ.cellMap i x).comp ⟨fun p : (τ.cell i).cylinder => p.1, continuous_fst⟩

/-- The cylinder lift of `x` takes a point of the cylinder on `τ.cell i` to the value of `x` at
its first coordinate. -/
@[simp↓]
theorem cylinderLift_apply (i : Y.ι) (x : C(Y.cell i, X)) (p : (τ.cell i).cylinder) :
    cylinderLift X a i x p = x p.1 :=
  τ.cellMap_apply i x p.1

/-- The cylinder lift of the restriction of `x` to the face of `Y.cell i` at `s` is the
restriction of the cylinder lift of `x` to the face of the cylinder at `s × Δ¹`. -/
theorem cylinderLift_res (i : Y.ι) (s : (τ.cell i).Idx) (x : C(Y.cell i, X)) :
    cylinderLift X a (Y.faceIdx i s) ((Y.cellMapFamily X).res i s x) =
      ((triangulationCylinder a).cellMapFamily X).res (cyl i) (interval s) (cylinderLift X a i x) :=
  ContinuousMap.ext fun p => by
    rw [cylinderLift_apply, cellMapFamily_res_apply, cellMapFamily_res_apply, cylinderLift_apply,
      fst_inv_triangulationCylinder_faceIso_cyl_interval_apply, τ.inv_faceIso_apply_coe]

/-- The **map along an assignment `a` of the families of continuous maps** from the cells of `Y`
and of `S` to a space `X`: at an index `i` and a simplex `σ` of `τ.cell i`, a continuous map
`x` on `Y.cell i` goes to the map on `S.cell (a.idx i σ)` that takes a point `y` to the value of
`x` at the first coordinate of the point of the face `σ × {1}` of the cylinder on `τ.cell i` given
by the inverses of `a.iso i σ` and of `PLCell.cylinderFaceAtOneIso σ`
(`cellMapFamilyHomAlong_app_apply`). -/
def cellMapFamilyHomAlong : (Y.cellMapFamily X).HomAlong a (S.cellMapFamily X) where
  app i σ x := ((triangulationCylinder a).cellMapFamily X).res (cyl i) (atOne σ)
    (cylinderLift X a i x)
  cast_res_app i σ t ρ ht x := by
    refine cast_eq_iff_heq.mpr ?_
    -- In `triangulationCylinder a`, the face of `one k` at `V` is that of `S`, and the face
    -- identification of the cylinder of `i` at `σ × {1}` is `cylinderFaceAtOneIso σ ≫ a.iso i σ`,
    -- both by definition, so the left side is a restriction of the family of the cylinder MF-set.
    refine (heq_of_cast_eq _ ((((triangulationCylinder a).cellMapFamily X).cast_res_res (cyl i)
      (atOne σ) t (cylinderLift X a i x)))).trans ?_
    exact ((triangulationCylinder a).cellMapFamily X).res_hcongr rfl (heq_of_eq ht) .rfl
  cast_app_res i s ρ hc x := by
    refine cast_eq_iff_heq.mpr ?_
    have h := ((triangulationCylinder a).cellMapFamily X).cast_res_res (cyl i) (interval s)
      ⟨atOne ρ, hc⟩ (cylinderLift X a i x)
    refine HEq.trans ?_ (heq_of_cast_eq _ h)
    rw [← cylinderLift_res]
    exact ((triangulationCylinder a).cellMapFamily X).res_hcongr rfl
      (heq_of_eq (τ.cylinderFaceIntervalIso_comp_cylinder_faceIso_idxIso_atOne i
        ⟨atOne ρ, hc⟩ hc rfl).symm) .rfl

/-- The map along `a` of the families of continuous maps at a simplex `σ` of `τ.cell i` is the
restriction of the cylinder lift to the face of the cylinder at `σ × {1}`. -/
theorem cellMapFamilyHomAlong_app (i : Y.ι) (σ : Face (τ.cell i).triangulation.K)
    (x : C(Y.cell i, X)) :
    (cellMapFamilyHomAlong X a).app i σ x =
      ((triangulationCylinder a).cellMapFamily X).res (cyl i) (atOne σ) (cylinderLift X a i x) :=
  (rfl)

/-- The map along `a` of the families of continuous maps sends a continuous map `x` on `Y.cell i`,
at a simplex `σ` of `τ.cell i`, to the map that takes a point `y` of `S.cell (a.idx i σ)` to the
value of `x` at the first coordinate of the point of the cylinder on `τ.cell i` given by the
inverses of `a.iso i σ` and of `PLCell.cylinderFaceAtOneIso σ`.

Its left side states the coercion at the type `C(S.cell (a.idx i σ), X)`, the form in which `simp`
finds it (see `SymplecticGeometry.MFSet.cellMapFamily`). -/
@[simp]
theorem cellMapFamilyHomAlong_app_apply (i : Y.ι) (σ : Face (τ.cell i).triangulation.K)
    (x : C(Y.cell i, X)) (y : S.cell (a.idx i σ)) :
    DFunLike.coe (F := C(S.cell (a.idx i σ), X)) ((cellMapFamilyHomAlong X a).app i σ x) y =
      x (inv (cylinderFaceAtOneIso σ) (inv (a.iso i σ) y)).val.1 :=
  -- By definition, the left side is the lift of `x` at the image of `y` under the inverse of the
  -- face identification of the cylinder of `i` at `σ × {1}`.
  (cylinderLift_apply X a i x _).trans
    (congrArg (fun p : (τ.cell i).cylinder => x p.1)
      (inv_triangulationCylinder_faceIso_cyl_atOne_apply_coe a i σ y))

example (i : Y.ι) (σ : Face (τ.cell i).triangulation.K) (x : C(Y.cell i, X))
    (y : S.cell (a.idx i σ)) :
    (cellMapFamilyHomAlong X a).app i σ x y =
      x (inv (cylinderFaceAtOneIso σ) (inv (a.iso i σ) y)).val.1 := by
  simp only [cellMapFamilyHomAlong_app_apply]

example (i : Y.ι) (σ : Face (τ.cell i).triangulation.K) (x : C(Y.cell i, X))
    (y : S.cell (a.idx i σ)) :
    (cellMapFamilyHomAlong X a).app i σ x y =
      x (inv (cylinderFaceAtOneIso σ) (inv (a.iso i σ) y)).val.1 := by
  simp

end CellMapFamily

end MFSet

end SymplecticGeometry

end
