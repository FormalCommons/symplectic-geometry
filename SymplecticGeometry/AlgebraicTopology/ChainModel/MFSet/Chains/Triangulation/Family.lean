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

For `i : Y.ι` and `x : F.obj i`, the summands of the generators of `G` along `φ` at the simplices
`σ` (`SymplecticGeometry.MFSet.Family.HomAlong.generator`), with index `a.idx i σ`, on the standard
orientation carried by `a.iso i σ`, extend linearly to a map from the ordered
simplicial `n`-chains of the triangulating complex of `τ.cell i` to the chains of `G`
(`SymplecticGeometry.MFSet.Family.HomAlong.simplicialToIntChains`). In each degree `n`, a map
`φ` along `a` gives a linear map of chains over `ℤ`
(`SymplecticGeometry.MFSet.Family.intChainsAlong`), built out of the direct sum: the summand of a
generator `(i, x)` goes to the image under that map of the fundamental chain of the transported
orientation.

The families of continuous maps from the cells to a space `X` have such a map along every
assignment (`SymplecticGeometry.MFSet.cellMapFamilyHomAlong`): a continuous map on
`Y.cell i` goes, at `σ`, to its restriction to the closed simplex `σ` of `τ.cell i`, read on
`S.cell (a.idx i σ)` through `a.iso i σ`. It is the restriction to the face at `σ × {1}`, in the
family of continuous maps from the cells of the cylinder MF-set
`SymplecticGeometry.MFSet.triangulationCylinder a`, of the map after the first projection of the
cylinder on `τ.cell i`, so its two compatibilities are those of that family's restrictions to
faces of faces. For an ordered triangulation, its case of the assignment by dimension,
`cellMapFamilyHomAlong X (τ.simplicialAssignment hτ)`, is the map along which the chain map
`SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial` of [Pardon2016, Lemma 8.7.7] is taken.

## Main definitions

* `SymplecticGeometry.MFSet.Family.HomAlong`: a map of families along an assignment of the
  simplices of a triangulation.
* `SymplecticGeometry.MFSet.cylinderLift`: a continuous map on a cell of `Y` after the first
  projection of the cylinder on the triangulated cell, as an element of the family of continuous
  maps from the cells of the cylinder MF-set.
* `SymplecticGeometry.MFSet.cellMapFamilyHomAlong`: the map along an assignment of the
  families of continuous maps from the cells to a space.
* `SymplecticGeometry.MFSet.Family.HomAlong.generator`: the generator of `G` along `φ` at a
  simplex of the triangulation of a cell.
* `SymplecticGeometry.MFSet.Family.HomAlong.simplicialToIntChains`: the summands of one generator
  along `φ`, as a linear map on simplicial chains.
* `SymplecticGeometry.MFSet.Family.intChainsAlong`: the map of chains over `ℤ` in each
  degree along a map of families along `a`.

## Main results

* `SymplecticGeometry.MFSet.Family.HomAlong.ext`: maps along `a` are equal when their maps agree.
* `SymplecticGeometry.MFSet.Family.HomAlong.app_res_heq`: the compatibility with the faces of
  cells as a heterogeneous equality, at any form of the simplex.
* `SymplecticGeometry.MFSet.cylinderLift_res`: the cylinder lift of the restriction of a map to
  the face of a cell at `s` is the restriction of its cylinder lift to the face at `s × Δ¹`.
* `SymplecticGeometry.MFSet.Family.HomAlong.simplicialToIntChains_apply`: the map on simplicial
  chains along `φ` as a sum over the simplices of the summands of the generators along `φ`.
* `SymplecticGeometry.MFSet.Family.intChainsAlong_intChainsLof`: the map of chains along
  `φ` on the summand of a generator, through the map on simplicial chains.
* `SymplecticGeometry.MFSet.cellMapFamilyHomAlong_app_apply`: the map along `a` of the
  families of continuous maps on points.
* `SymplecticGeometry.MFSet.cellMapFamilyHomAlong_app_apply_cylinderFaceAtOneIso_comp`: the same
  at the image of a point of the face `σ × {1}` of the cylinder.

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

/-- The greatest stratum of the triangulated cell `τ.cell g.idx` of a generator `g` of degree `n`
of a family has dimension `n`, for any triangulation `τ` of the MF-set. -/
theorem Generator.dim_top_triangulation {F : Family.{u, v} Y} {n : ℕ} (τ : Y.Triangulation)
    (g : F.Generator n) : (τ.cell g.idx).dim ⊤ = n :=
  (PLCell.PLTriangulation.toPLCell_dim _ ⊤).trans g.dim_top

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

end HomAlong

/-! ### The map of chains in each degree -/

variable {a : τ.SimplexAssignment S} {F : Family.{u, v} Y} {G : Family.{u, v'} S}

open AbstractSimplicialComplex (RealizationCell)
open TauCeti (OrderedSimplicialChain)

/-- The **generator along `φ` at a simplex**: for `i : Y.ι`, `x : F.obj i` and a simplex `c` of
dimension `n` of the triangulating complex of `τ.cell i`, the generator of degree `n` of the
chains of `G` with index `a.idx i c` and element `φ.app i c x`.

It is `implicit_reducible`, so that its summand, the orientation module of the cell of
`a.idx i c`, is seen as such wherever it is the type of an argument. -/
@[expose, implicit_reducible]
def HomAlong.generator (φ : F.HomAlong a G) (i : Y.ι) (x : F.obj i) {n : ℕ}
    (c : RealizationCell (τ.cell i).triangulation.K n) : G.Generator n where
  idx := a.idx i c.val
  dim_top := a.dim_top_cell_idx_of_card_eq i c.prop
  val := φ.app i c.val x

/-- The generator along `φ` at `c` is the generator with index `a.idx i c` and element
`φ.app i c x`. -/
theorem HomAlong.generator_def (φ : F.HomAlong a G) (i : Y.ι) (x : F.obj i) {n : ℕ}
    (c : RealizationCell (τ.cell i).triangulation.K n) :
    φ.generator i x c =
      ⟨a.idx i c.val, a.dim_top_cell_idx_of_card_eq i c.prop, φ.app i c.val x⟩ :=
  (rfl)

/-- The index of the generator along `φ` at `c` is the index `a.idx i c` of the assignment. -/
@[simp]
theorem HomAlong.generator_idx (φ : F.HomAlong a G) (i : Y.ι) (x : F.obj i) {n : ℕ}
    (c : RealizationCell (τ.cell i).triangulation.K n) :
    (φ.generator i x c).idx = a.idx i c.val :=
  (rfl)

/-- The element of the generator along `φ` at `c` is the map of `φ` at `c`. -/
@[simp]
theorem HomAlong.generator_val (φ : F.HomAlong a G) (i : Y.ι) (x : F.obj i) {n : ℕ}
    (c : RealizationCell (τ.cell i).triangulation.K n) :
    (φ.generator i x c).val = φ.app i c.val x :=
  (rfl)

/-- The **summands of one generator along `φ`, as a map on simplicial chains**: for `i : Y.ι` and
`x : F.obj i`, the linear map from the ordered simplicial `n`-chains of the triangulating complex
of `τ.cell i` to the chains of `G` that sends a simplex `c` to the summand of the generator along
`φ` at `c` (`SymplecticGeometry.MFSet.Family.HomAlong.generator`) on the standard orientation of
the standard simplex on the vertices of `c` carried along `a.iso i c`. The map of chains along `φ`
(`SymplecticGeometry.MFSet.Family.intChainsAlong`) is built out of these maps. -/
def HomAlong.simplicialToIntChains (φ : F.HomAlong a G) (i : Y.ι) (x : F.obj i) (n : ℕ) :
    OrderedSimplicialChain (τ.cell i).triangulation.K ℤ n →ₗ[ℤ] G.intChains n :=
  Finsupp.linearCombination ℤ fun c =>
    G.intChainsLof (φ.generator i x c)
      ((a.iso i c.val).orientationEquiv (OrderIso.map_top _) (stdSimplexOrientation ⊤))

/-- The map on simplicial chains along `φ` is the linear combination of the summands of the
generators along `φ` at the simplices `c` on the transported standard orientations. -/
theorem HomAlong.simplicialToIntChains_def (φ : F.HomAlong a G) (i : Y.ι) (x : F.obj i) (n : ℕ) :
    φ.simplicialToIntChains i x n = Finsupp.linearCombination ℤ fun c =>
      G.intChainsLof (φ.generator i x c)
        ((a.iso i c.val).orientationEquiv (OrderIso.map_top _) (stdSimplexOrientation ⊤)) :=
  (rfl)

/-- The map on simplicial chains along `φ` sends `r` times a simplex `c` to `r` times the summand
of the generator along `φ` at `c` on the standard orientation carried along `a.iso i c`. -/
@[simp]
theorem HomAlong.simplicialToIntChains_single (φ : F.HomAlong a G) (i : Y.ι) (x : F.obj i)
    {n : ℕ} (c : RealizationCell (τ.cell i).triangulation.K n) (r : ℤ) :
    φ.simplicialToIntChains i x n (Finsupp.single c r) =
      r • G.intChainsLof (φ.generator i x c)
        ((a.iso i c.val).orientationEquiv (OrderIso.map_top _) (stdSimplexOrientation ⊤)) := by
  rw [simplicialToIntChains_def, Finsupp.linearCombination_single]

/-- The map on simplicial chains along `φ` sends a chain `l` to the sum over the simplices `c` of
dimension `n` of the coefficient of `c` in `l` times the summand of the generator along `φ` at `c`
on the standard orientation carried along `a.iso i c`. -/
theorem HomAlong.simplicialToIntChains_apply (φ : F.HomAlong a G) (i : Y.ι) (x : F.obj i)
    {n : ℕ} (l : OrderedSimplicialChain (τ.cell i).triangulation.K ℤ n) :
    φ.simplicialToIntChains i x n l =
      ∑ᶠ c : RealizationCell (τ.cell i).triangulation.K n,
        l c • G.intChainsLof (φ.generator i x c)
          ((a.iso i c.val).orientationEquiv (OrderIso.map_top _) (stdSimplexOrientation ⊤)) := by
  rw [finsum_eq_sum_of_support_subset _ (s := l.support) fun c hc => Finsupp.mem_support_iff.mpr
    fun h0 => hc (by simp only [h0, zero_smul]), simplicialToIntChains_def,
    Finsupp.linearCombination_apply, Finsupp.sum]

/-- The **map of chains over `ℤ` in degree `n` along `φ`**. The summand of a generator `g` of `F`,
on an orientation `z` of the top stratum of `Y.cell g.idx`, goes to the image under the map on
simplicial chains along `φ` at `g.idx` and `g.val` of the fundamental chain of the transport of
`z` along `τ.cellIso g.idx`, moved to the degree `n` of `g`
(`SymplecticGeometry.MFSet.Family.intChainsAlong_intChainsLof`): the sum over the simplices `c`
of dimension `n` of the triangulation of `τ.cell g.idx` of the coefficient of `c` in that chain,
times the summand of the generator of `G` along `φ` at `c` on the transport
along `a.iso g.idx c` of the standard orientation of the standard simplex on the vertices of
`c`. -/
def intChainsAlong (φ : F.HomAlong a G) (n : ℕ) : F.intChains n →ₗ[ℤ] G.intChains n :=
  F.intChainsLift fun g =>
    φ.simplicialToIntChains g.idx g.val n ∘ₗ
      (LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain (τ.cell g.idx).triangulation.K ℤ)
        (by rw [g.dim_top_triangulation τ])).toLinearMap
      ∘ₗ (τ.cell g.idx).fundamentalChain ⊤ ∘ₗ
      ((τ.cellIso g.idx).orientationEquiv (Iso.idxIso _).map_top).toLinearMap

/-- The map of chains along `φ` is the map out of the chains that sends the summand of each
generator `g` to the map on simplicial chains along `φ` at `g.idx` and `g.val`, after the
transported fundamental chain moved to the degree `n` of `g`. -/
theorem intChainsAlong_def (φ : F.HomAlong a G) (n : ℕ) :
    intChainsAlong φ n = F.intChainsLift fun g =>
      φ.simplicialToIntChains g.idx g.val n ∘ₗ
        (LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain (τ.cell g.idx).triangulation.K ℤ)
          (by rw [g.dim_top_triangulation τ])).toLinearMap
        ∘ₗ (τ.cell g.idx).fundamentalChain ⊤ ∘ₗ
        ((τ.cellIso g.idx).orientationEquiv (Iso.idxIso _).map_top).toLinearMap :=
  (rfl)

/-- The map of chains along `φ` on the summand of a generator `g`, at an orientation `z`, is the
map on simplicial chains along `φ` at `g.idx` and `g.val` applied to the fundamental chain of the
transport of `z` along `τ.cellIso g.idx`, moved to the degree `n` of `g`. -/
@[simp]
theorem intChainsAlong_intChainsLof (φ : F.HomAlong a G) {n : ℕ} (g : F.Generator n)
    (z : (Y.cell g.idx).orientation ⊤) :
    intChainsAlong φ n (F.intChainsLof g z) =
      φ.simplicialToIntChains g.idx g.val n
        (LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain (τ.cell g.idx).triangulation.K ℤ)
          (by rw [g.dim_top_triangulation τ])
          ((τ.cell g.idx).fundamentalChain ⊤
            ((τ.cellIso g.idx).orientationEquiv (Iso.idxIso _).map_top z))) := by
  rw [intChainsAlong_def, Family.intChainsLift_intChainsLof, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap]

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
    refine (heq_of_eq (ContinuousMap.ext fun y => ?_)).trans ((heq_of_cast_eq _
      ((((triangulationCylinder a).cellMapFamily X).cast_res_res (cyl i)
      (atOne σ) t (cylinderLift X a i x)))).trans ?_)
    · exact congrArg (((triangulationCylinder a).cellMapFamily X).res (cyl i) (atOne σ)
        (cylinderLift X a i x)) ((S.cellFaceMap_apply _ _ y).trans
          ((triangulationCylinder a).cellFaceMap_apply ((triangulationCylinder a).faceIdx (cyl i)
            (atOne σ)) (((triangulationCylinder a).faceIso (cyl i) (atOne σ)).idxIso t) y).symm)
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
      (((triangulationCylinder a).cellFaceMap_apply (cyl i) (atOne σ) y).trans
        (inv_triangulationCylinder_faceIso_cyl_atOne_apply_coe a i σ y)))

/-- The map along `a` of the families of continuous maps takes, at a simplex `σ` of `τ.cell i`
and at the image of a point `z` of the face `σ × {1}` of the cylinder on `τ.cell i` under
`PLCell.cylinderFaceAtOneIso σ ≫ a.iso i σ`, the value of `x` at the first coordinate of `z`. -/
theorem cellMapFamilyHomAlong_app_apply_cylinderFaceAtOneIso_comp (i : Y.ι)
    (σ : Face (τ.cell i).triangulation.K) (x : C(Y.cell i, X))
    (z : (τ.cell i).cylinder.face (atOne σ : (τ.cell i).CylinderIdx)) :
    DFunLike.coe (F := C(S.cell (a.idx i σ), X)) ((cellMapFamilyHomAlong X a).app i σ x)
        ((cylinderFaceAtOneIso σ ≫ a.iso i σ) z) =
      x z.val.1 := by
  rw [cellMapFamilyHomAlong_app_apply, ConcreteCategory.comp_apply, IsIso.hom_inv_id_apply,
    IsIso.hom_inv_id_apply]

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
