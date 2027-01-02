/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Pushforward
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Map
import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Orientation
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.CircleShear

/-!
# Families over a sheared product with the circle, and their chains over the base

Let `B` be an MF-set and `B.circleShear c hc hc_top hc_add` its sheared product with the circle
(`SymplecticGeometry.MFSet.circleShear`): it has the indices of `B`, the cell of `i` is
`(B.cell i) × S¹`, and its face index at `(s, ⊤)` is `B.faceIdx i s`. A family `G` over the sheared
product (`SymplecticGeometry.MFSet.Family`) gives a family `G.circleShearBase` over `B`, with the
same types and the restrictions of `G` at the strata `(s, ⊤)`.

A generator `(i, x)` of degree `n` of the chains of `G.circleShearBase` gives the generator
`(i, x)` of degree `n + 1` of the chains of `G`
(`SymplecticGeometry.MFSet.Family.Generator.circleShearShift`), and for an element `w` of the
orientation module of the model circle, the summand `z` of `(i, x)` goes to the product
orientation `z ⊗ w` (`SymplecticGeometry.PLCell.orientationProdCircle`) [Pardon2016, §8.7]. This
is a linear map of degree one, `SymplecticGeometry.MFSet.Family.intChainsCircleShear w n`, which
commutes with the differentials with no sign, since the base comes first in the product
orientation: the strata of codimension one of `(B.cell i) × S¹` are the `(s, ⊤)` with `s` of
codimension one in `B.cell i` (`SymplecticGeometry.PLCell.finsum_codimOne_prod_of_isEmpty`, as the
circle has none), the face of the shifted generator at `(s, ⊤)` is the shift of its face at `s`,
and the face coefficient of the sheared product at `(s, ⊤)` on `z ⊗ w` is that of `B` at `s` on
`z`, tensored with `w` (`SymplecticGeometry.MFSet.faceCoeff_circleShear_orientationProd_tmul`).
Over a commutative ring `R`, the map of degree one is its base change
`SymplecticGeometry.MFSet.Family.chainsCircleShear R w n`, which commutes with the differentials
of the chains over `R` in the same way
(`SymplecticGeometry.MFSet.Family.chains_d_comp_chainsCircleShear`). It sends the summand over
`R` of a generator to that of its shift
(`SymplecticGeometry.MFSet.Family.chainsCircleShear_comp_chainsLof`), and it is natural as the
map over `ℤ` is, through the maps of chains over `R`.

A morphism of families `φ` over the sheared product gives a morphism `φ.circleShearBase` of the
families over `B`, with the same maps, and the map of degree one is natural in `φ`
(`SymplecticGeometry.MFSet.Family.intChainsMap_comp_intChainsCircleShear`). Likewise, a morphism
of MF-sets `f : B ⟶ B'` with maps `k i` to the circle compatible with the face shears gives the
morphism of sheared products `SymplecticGeometry.MFSet.circleShearMap f k`, and a morphism `φ` of
families over it (`SymplecticGeometry.MFSet.Family.HomOver`) gives a morphism
`φ.circleShearBase` of the families over `B` and `B'`, over `f`, with the same maps. The map of
degree one is natural in `φ`, through the maps of chains
`SymplecticGeometry.MFSet.Family.intChainsPushforward`
(`SymplecticGeometry.MFSet.Family.intChainsPushforward_comp_intChainsCircleShear`), since the
isomorphisms of cells `(n, u) ↦ (f.iso i n, k i n + u)` transport `z ⊗ w` to the product of the
transport of `z` along `f.iso i` and of `w`
(`SymplecticGeometry.PLCell.orientationEquiv_circleShearProd_orientationProd_tmul`).

For a space `Z`, precomposition with the first projection `(B.cell i) × S¹ → B.cell i` is a
morphism of families over `B` (`SymplecticGeometry.MFSet.cellMapFamilyHomCircleShearBase`) from
the family of continuous maps from the cells of `B` to `Z` to the family over `B` of the family of
continuous maps from the cells of the sheared product to `Z`. It commutes with the restrictions
since the face identifications of the sheared product act on the first coordinate as those of `B`
(`SymplecticGeometry.MFSet.inv_circleShearFaceIso_apply_fst`), and it is natural in `Z`.

The transfer from the equivariant chains of a circle MF-set to the chains of its MF-set of total
cells (`SymplecticGeometry.CircleMFSet.intTransfer`) is this map for the family of continuous maps
from the total cells, after a morphism of families.

## Main definitions

* `SymplecticGeometry.MFSet.Family.circleShearBase`: the family over `B` of a family over the
  sheared product.
* `SymplecticGeometry.MFSet.Family.Hom.circleShearBase`: the morphism of families over `B` of a
  morphism of families over the sheared product.
* `SymplecticGeometry.MFSet.Family.HomOver.circleShearBase`: the morphism of families over a
  morphism of MF-sets `f` of a morphism of families over the morphism of sheared products of `f`.
* `SymplecticGeometry.MFSet.Family.Generator.circleShearShift`: the generator of degree `n + 1` of
  `G` of a generator of degree `n` of `G.circleShearBase`.
* `SymplecticGeometry.MFSet.Family.intChainsCircleShear`: the linear map of degree one from the
  chains of `G.circleShearBase` to those of `G`, for an orientation `w` of the circle.
* `SymplecticGeometry.MFSet.Family.chainsCircleShear`: its base change to a commutative ring `R`.
* `SymplecticGeometry.MFSet.cellMapFamilyHomCircleShearBase`: the morphism of families over `B`
  given by precomposition with the first projection of `(B.cell i) × S¹`.

## Main results

* `SymplecticGeometry.MFSet.Family.Generator.face_circleShearShift`: the face of a shifted
  generator at `(s, ⊤)` is the shift of its face at `s`.
* `SymplecticGeometry.MFSet.Family.intDifferential_comp_intChainsCircleShear`: the map commutes
  with the differentials, and
  `SymplecticGeometry.MFSet.Family.intDifferential_comp_intChainsCircleShear_zero`: the
  differential vanishes on the image of the chains of degree zero.
* `SymplecticGeometry.MFSet.Family.chains_d_comp_chainsCircleShear`: the map over `R` commutes
  with the differentials, and
  `SymplecticGeometry.MFSet.Family.chains_d_comp_chainsCircleShear_zero`: the differential
  vanishes on the image of the chains of degree zero.
* `SymplecticGeometry.MFSet.Family.intChainsMap_comp_intChainsCircleShear`: the map is natural in
  morphisms of families, and
  `SymplecticGeometry.MFSet.Family.intChainsPushforward_comp_intChainsCircleShear`: in morphisms
  of families over morphisms of sheared products.
* `SymplecticGeometry.MFSet.Family.chainsMap_f_comp_chainsCircleShear`,
  `SymplecticGeometry.MFSet.Family.chainsPushforward_f_comp_chainsCircleShear`: the same two
  naturalities over `R`.
* `SymplecticGeometry.MFSet.cellMapFamilyMap_comp_cellMapFamilyHomCircleShearBase`: the
  morphism given by the first projection is natural in the space.
* `SymplecticGeometry.MFSet.chainsMap_comp_chainsMap_cellMapFamilyHomCircleShearBase`: so is its
  map of chains.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory TensorProduct

namespace SymplecticGeometry

universe v

namespace MFSet

namespace Family

variable {B : MFSet.{0}}
  {c : (i : B.ι) → (s : (B.cell i).Idx) → (B.cell i).face s → AddCircle (1 : ℝ)}
  {hc : ∀ i s, ((B.cell i).face s).triangulation.IsPLMap OrderedTriangulation.addCircle (c i s)}
  {hc_top : ∀ i x, c i ⊤ x = 0}
  {hc_add : ∀ {i : B.ι} {s : (B.cell i).Idx} {t : ((B.cell i).face s).Idx}
      (x : ((B.cell i).face s).face t) {u : (B.cell (B.faceIdx i s)).Idx}
      (_ : (B.faceIso i s).idxIso t = u) {w : (B.cell i).Idx} (_ : t.val = w)
      (y : (B.cell (B.faceIdx i s)).face u) (_ : y.val = B.faceIso i s x.val)
      (z : (B.cell i).face w) (_ : z.val = x.val.val),
      c i s x.val + c (B.faceIdx i s) u y = c i w z}
  (G : Family.{0, v} (B.circleShear c hc hc_top hc_add))

/-- The **family over `B` of a family `G` over the sheared product** `B.circleShear` of `B` with
the circle: the type over `i` is that of `G`, and the restriction at a stratum `s` of `B.cell i`
is the restriction of `G` at the stratum `(s, ⊤)` of `(B.cell i) × S¹`, whose face index is
`B.faceIdx i s`.

It is exposed and `implicit_reducible`, so that its types are seen as those of `G` when implicit
arguments are unified, and the elements of its generators as elements of `G`. -/
@[expose, implicit_reducible]
def circleShearBase : Family.{0, v} B where
  obj i := G.obj i
  res i s := G.res i ((s, ⊤) : ((B.cell i).prod PLCell.circle).Idx)
  cast_res_top i x := G.cast_res_top i x
  cast_res_res i s t x := by
    -- The stratum `(t, ⊤)` of the face of `(B.cell i) × S¹` at `(s, ⊤)`; its image under the
    -- face identification of the sheared product is `(faceIso i s t, ⊤)`, as the circle has a
    -- single stratum.
    let t' : (((B.cell i).prod PLCell.circle).face
        ((s, ⊤) : ((B.cell i).prod PLCell.circle).Idx)).Idx :=
      ⟨((t.val, ⊤) : (B.cell i).Idx × PLCell.circle.Idx), ⟨t.property, le_rfl⟩⟩
    exact eq_of_heq ((cast_heq _ _).trans ((G.res_hcongr rfl
      (heq_of_eq (circleShearFaceIso_idxIso_apply_mk_top i s t).symm) HEq.rfl).trans
      ((cast_heq _ _).symm.trans (heq_of_eq (G.cast_res_res i _ t' x)))))

/-- The type over an index of `G.circleShearBase` is that of `G`. -/
@[simp]
theorem circleShearBase_obj (i : B.ι) : G.circleShearBase.obj i = G.obj i :=
  (rfl)

/-- The restriction of `G.circleShearBase` at `s` is that of `G` at `(s, ⊤)`. -/
@[simp]
theorem circleShearBase_res (i : B.ι) (s : (B.cell i).Idx) (x : G.circleShearBase.obj i) :
    G.circleShearBase.res i s x = G.res i ((s, ⊤) : ((B.cell i).prod PLCell.circle).Idx) x :=
  (rfl)

variable {G}

namespace Generator

/-- The **shift** of a generator `(i, x)` of degree `n` of the chains of `G.circleShearBase`: the
generator `(i, x)` of degree `n + 1` of the chains of `G`, whose cell `(B.cell i) × S¹` has one
dimension more.

It is `implicit_reducible`, so that its index is seen as that of the generator, as for the
summand of its chains. -/
@[expose, implicit_reducible]
def circleShearShift {n : ℕ} (g : G.circleShearBase.Generator n) : G.Generator (n + 1) where
  idx := g.idx
  dim_top := by
    rw [circleShear_cell, PLCell.prod_dim, PLCell.fst_top_prod, PLCell.circle_dim, g.dim_top]
  val := g.val

/-- The index of the shift of a generator is its index. -/
@[simp]
theorem circleShearShift_idx {n : ℕ} (g : G.circleShearBase.Generator n) :
    g.circleShearShift.idx = g.idx :=
  (rfl)

/-- The element of the shift of a generator is its element. -/
@[simp]
theorem circleShearShift_val {n : ℕ} (g : G.circleShearBase.Generator n) :
    g.circleShearShift.val = g.val :=
  (rfl)

/-- The face of the shift of a generator `g` at the stratum `(s, ⊤)` of its cell, with `s` of
codimension one in `B.cell g.idx`, is the shift of the face of `g` at `s`. -/
theorem face_circleShearShift {n : ℕ} (g : G.circleShearBase.Generator (n + 1))
    (s : (B.cell g.idx).Idx) (hs : (B.cell g.idx).dim ⊤ = (B.cell g.idx).dim s + 1)
    (hs' : ((B.circleShear c hc hc_top hc_add).cell g.circleShearShift.idx).dim ⊤ =
      ((B.circleShear c hc hc_top hc_add).cell g.circleShearShift.idx).dim
        ((s, ⊤) : (B.cell g.idx).Idx × PLCell.circle.Idx) + 1) :
    g.circleShearShift.face ((s, ⊤) : (B.cell g.idx).Idx × PLCell.circle.Idx) hs' =
      (g.face s hs).circleShearShift :=
  -- Both have the index `B.faceIdx g.idx s` and the element `G.res g.idx (s, ⊤) g.val`.
  Generator.ext rfl rfl

end Generator

variable (G) in
/-- The linear map of degree one from the chains of degree `n` of `G.circleShearBase` to the
chains of degree `n + 1` of a family `G` over the sheared product, for an orientation `w` of the
model circle: it sends the summand of a generator `g` to the summand of its shift
`SymplecticGeometry.MFSet.Family.Generator.circleShearShift g` by `z ↦ z ⊗ w`. -/
def intChainsCircleShear (w : PLCell.circle.orientation ⊤) (n : ℕ) :
    G.circleShearBase.intChains n →ₗ[ℤ] G.intChains (n + 1) :=
  G.circleShearBase.intChainsLift fun g =>
    G.intChainsLof g.circleShearShift ∘ₗ (B.cell g.idx).orientationProdCircle w

/-- `SymplecticGeometry.MFSet.Family.intChainsCircleShear` is the map out of the chains given on
the summand of each generator `g` by the inclusion of the summand of its shift after
`z ↦ z ⊗ w`. -/
theorem intChainsCircleShear_def (w : PLCell.circle.orientation ⊤) (n : ℕ) :
    G.intChainsCircleShear w n =
      G.circleShearBase.intChainsLift (M := G.intChains (n + 1)) fun g =>
        G.intChainsLof g.circleShearShift ∘ₗ (B.cell g.idx).orientationProdCircle w :=
  (rfl)

/-- `SymplecticGeometry.MFSet.Family.intChainsCircleShear` sends the summand of a generator `g`
to the summand of its shift, by `z ↦ z ⊗ w`. -/
@[simp]
theorem intChainsCircleShear_intChainsLof (w : PLCell.circle.orientation ⊤) {n : ℕ}
    (g : G.circleShearBase.Generator n) (z : (B.cell g.idx).orientation ⊤) :
    G.intChainsCircleShear w n (G.circleShearBase.intChainsLof g z) =
      G.intChainsLof g.circleShearShift ((B.cell g.idx).orientationProdCircle w z) := by
  rw [intChainsCircleShear_def, intChainsLift_intChainsLof, LinearMap.comp_apply]

-- The differential sums over the strata of codimension one of a cell; this makes them a
-- `Fintype`.
attribute [local instance] PLCell.fintypeCodimOne

/-- `SymplecticGeometry.MFSet.Family.intChainsCircleShear` commutes with the differentials: the
differential of the chains of `G` after the map from degree `n + 1` is the map from degree `n`
after the differential of the chains of `G.circleShearBase`. There is no sign, since the base
comes first in the product orientation. -/
theorem intDifferential_comp_intChainsCircleShear (w : PLCell.circle.orientation ⊤) (n : ℕ) :
    G.intDifferential (n + 1) ∘ₗ G.intChainsCircleShear w (n + 1) =
      G.intChainsCircleShear w n ∘ₗ G.circleShearBase.intDifferential n := by
  refine intChains_hom_ext (M := G.intChains (n + 1)) fun g => LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    intChainsCircleShear_intChainsLof, intDifferential_intChainsLof, intDifferential_intChainsLof,
    map_finsum _ (Set.toFinite _)]
  -- The strata of codimension one of `(B.cell i) × S¹` are the `(s, ⊤)` with `s` of codimension
  -- one in `B.cell i`, since the model circle has a single stratum.
  refine (PLCell.finsum_codimOne_prod_of_isEmpty (B.cell g.idx) PLCell.circle _).trans
    (finsum_congr fun s => ?_)
  rw [intChainsCircleShear_intChainsLof]
  -- The face coefficient of the sheared product at `(s, ⊤)` is that of `B` tensored with `w`.
  refine intChainsLof_congr (Generator.face_circleShearShift g s.val s.property _)
    (heq_of_eq ?_)
  rw [PLCell.orientationProdCircle_apply, PLCell.orientationProdCircle_apply]
  exact MFSet.faceCoeff_circleShear_orientationProd_tmul g.idx s.val s.property z w

/-- The differential of the chains of `G` vanishes on the image of the chains of degree zero of
`G.circleShearBase` under `SymplecticGeometry.MFSet.Family.intChainsCircleShear`: the cell
`(B.cell i) × S¹` of a shifted generator of degree one has no stratum of codimension one, since
neither the cell `B.cell i` of dimension zero nor the model circle has one. -/
theorem intDifferential_comp_intChainsCircleShear_zero (w : PLCell.circle.orientation ⊤) :
    G.intDifferential 0 ∘ₗ G.intChainsCircleShear w 0 = 0 := by
  refine intChains_hom_ext (M := G.intChains 0) fun g => LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_comp, LinearMap.zero_apply,
    intChainsCircleShear_intChainsLof, intDifferential_intChainsLof]
  exact (PLCell.finsum_codimOne_prod_of_isEmpty (B.cell g.idx) PLCell.circle _).trans
    (g.finsum_codimOne_eq_zero _)

/-! ### The map of degree one over a commutative ring -/

section Ring

universe t

variable {R : Type t} [CommRing R]

variable (G R) in
/-- The linear map of degree one over a commutative ring `R`, from the chains over `R` of degree
`n` of `G.circleShearBase` to those of degree `n + 1` of `G`: the base change of
`SymplecticGeometry.MFSet.Family.intChainsCircleShear w n`. -/
def chainsCircleShear (w : PLCell.circle.orientation ⊤) (n : ℕ) :
    (G.circleShearBase.chains R).X n →ₗ[R] (G.chains R).X (n + 1) :=
  (G.intChainsCircleShear w n).baseChange R

variable (G R) in
/-- `SymplecticGeometry.MFSet.Family.chainsCircleShear` is the base change of
`SymplecticGeometry.MFSet.Family.intChainsCircleShear`. -/
theorem chainsCircleShear_def (w : PLCell.circle.orientation ⊤) (n : ℕ) :
    G.chainsCircleShear R w n = (G.intChainsCircleShear w n).baseChange R :=
  (rfl)

/-- `SymplecticGeometry.MFSet.Family.chainsCircleShear` sends `r ⊗ x` to
`r ⊗ SymplecticGeometry.MFSet.Family.intChainsCircleShear w n x`. -/
-- The types of the coercion are given as `simp` reduces them before it tries post-lemmas: at
-- the types with `ModuleCat.of` objects that elaboration gives, the lemma would never fire.
@[simp]
theorem chainsCircleShear_tmul (w : PLCell.circle.orientation ⊤) {n : ℕ} (r : R)
    (x : G.circleShearBase.intChains n) :
    DFunLike.coe (F := R ⊗[ℤ] G.circleShearBase.intChains n →ₗ[R] R ⊗[ℤ] G.intChains (n + 1))
      (G.chainsCircleShear R w n) (r ⊗ₜ x) = r ⊗ₜ G.intChainsCircleShear w n x := by
  rw [chainsCircleShear_def, LinearMap.baseChange_tmul]

/-- `SymplecticGeometry.MFSet.Family.chainsCircleShear` commutes with the differentials of the
chains over `R`, with no sign: the base change of
`SymplecticGeometry.MFSet.Family.intDifferential_comp_intChainsCircleShear`. -/
theorem chains_d_comp_chainsCircleShear (w : PLCell.circle.orientation ⊤) (n : ℕ) :
    ((G.chains R).d (n + 1 + 1) (n + 1)).hom ∘ₗ G.chainsCircleShear R w (n + 1) =
      G.chainsCircleShear R w n ∘ₗ ((G.circleShearBase.chains R).d (n + 1) n).hom := by
  rw [chains_d, chains_d, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, chainsCircleShear_def,
    chainsCircleShear_def, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
    intDifferential_comp_intChainsCircleShear]

/-- `SymplecticGeometry.MFSet.Family.chainsCircleShear` sends the summand over `R` of a generator
`g` to the summand over `R` of its shift, by the base change of `z ↦ z ⊗ w`. -/
theorem chainsCircleShear_comp_chainsLof (w : PLCell.circle.orientation ⊤) {n : ℕ}
    (g : G.circleShearBase.Generator n) :
    G.chainsCircleShear R w n ∘ₗ chainsLof R g =
      chainsLof R g.circleShearShift ∘ₗ ((B.cell g.idx).orientationProdCircle w).baseChange R :=
  baseChange_comp_chainsLof _ (LinearMap.ext (intChainsCircleShear_intChainsLof w g))

/-- `SymplecticGeometry.MFSet.Family.chainsCircleShear` sends an element `x` of the summand over
`R` of a generator `g` to the base change of `z ↦ z ⊗ w` at `x`, in the summand over `R` of the
shift of `g`. -/
-- The types of the coercion are given as `simp` reduces them before it tries post-lemmas: at
-- the types with `ModuleCat.of` objects that elaboration gives, the lemma would never fire.
@[simp]
theorem chainsCircleShear_chainsLof (w : PLCell.circle.orientation ⊤) {n : ℕ}
    (g : G.circleShearBase.Generator n) (x : R ⊗[ℤ] (B.cell g.idx).orientation ⊤) :
    DFunLike.coe (F := R ⊗[ℤ] G.circleShearBase.intChains n →ₗ[R] R ⊗[ℤ] G.intChains (n + 1))
        (G.chainsCircleShear R w n) (chainsLof R g x) =
      chainsLof R g.circleShearShift (((B.cell g.idx).orientationProdCircle w).baseChange R x) :=
  LinearMap.congr_fun (chainsCircleShear_comp_chainsLof w g) x

/-- The differential of the chains over `R` of `G` vanishes on the image of the chains over `R`
of degree zero of `G.circleShearBase` under `SymplecticGeometry.MFSet.Family.chainsCircleShear`:
the base change of `SymplecticGeometry.MFSet.Family.intDifferential_comp_intChainsCircleShear_zero`.
-/
theorem chains_d_comp_chainsCircleShear_zero (w : PLCell.circle.orientation ⊤) :
    ((G.chains R).d 1 0).hom ∘ₗ G.chainsCircleShear R w 0 = 0 := by
  rw [chains_d G R 0, ModuleCat.hom_ofHom, chainsCircleShear_def, ← LinearMap.baseChange_comp,
    intDifferential_comp_intChainsCircleShear_zero, LinearMap.baseChange_zero]

end Ring

/-! ### Naturality in morphisms of families -/

universe v' v''

variable {G' : Family.{0, v'} (B.circleShear c hc hc_top hc_add)}

/-- The **morphism of families over `B`** of a morphism `φ : G.Hom G'` of families over the
sheared product: the maps of `φ`, which commute with the restrictions of `G.circleShearBase` and
`G'.circleShearBase`, since these are restrictions of `G` and `G'`. -/
def Hom.circleShearBase (φ : G.Hom G') : G.circleShearBase.Hom G'.circleShearBase where
  app := φ.app
  app_res i s x := φ.app_res i ((s, ⊤) : ((B.cell i).prod PLCell.circle).Idx) x

/-- The morphism of families over `B` of `φ` has the maps of `φ`. -/
@[simp]
theorem Hom.circleShearBase_app (φ : G.Hom G') (i : B.ι) (x : G.circleShearBase.obj i) :
    φ.circleShearBase.app i x = φ.app i x :=
  (rfl)

variable (G) in
/-- The morphism of families over `B` of the identity of `G` is the identity of
`G.circleShearBase`. -/
@[simp]
theorem Hom.circleShearBase_id : (Hom.id G).circleShearBase = Hom.id G.circleShearBase :=
  Hom.ext fun i x => by rw [Hom.circleShearBase_app, Hom.id_app, Hom.id_app]

/-- The morphism of families over `B` of a composite `φ.comp ψ` is the composite of the morphisms
of families over `B` of `φ` and of `ψ`. -/
@[simp]
theorem Hom.circleShearBase_comp {G'' : Family.{0, v''} (B.circleShear c hc hc_top hc_add)}
    (φ : G.Hom G') (ψ : G'.Hom G'') :
    (φ.comp ψ).circleShearBase = φ.circleShearBase.comp ψ.circleShearBase :=
  Hom.ext fun i x => by
    rw [Hom.circleShearBase_app, Hom.comp_app, Hom.comp_app, Hom.circleShearBase_app,
      Hom.circleShearBase_app]

/-- The shift of the image of a generator under `φ.circleShearBase` is the image of its shift
under `φ`. -/
theorem Generator.circleShearShift_map (φ : G.Hom G') {n : ℕ}
    (g : G.circleShearBase.Generator n) :
    (g.map φ.circleShearBase).circleShearShift = g.circleShearShift.map φ :=
  Generator.ext rfl rfl

/-- `SymplecticGeometry.MFSet.Family.intChainsCircleShear` is natural in morphisms of families
`φ : G.Hom G'` over the sheared product: the map of chains of `φ` after the map of degree one of
`G` is the map of degree one of `G'` after the map of chains of `φ.circleShearBase`. -/
theorem intChainsMap_comp_intChainsCircleShear (φ : G.Hom G') (w : PLCell.circle.orientation ⊤)
    (n : ℕ) :
    intChainsMap φ (n + 1) ∘ₗ G.intChainsCircleShear w n =
      G'.intChainsCircleShear w n ∘ₗ intChainsMap φ.circleShearBase n := by
  refine intChains_hom_ext (M := G'.intChains (n + 1)) fun g => LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    intChainsCircleShear_intChainsLof, intChainsMap_intChainsLof, intChainsMap_intChainsLof,
    intChainsCircleShear_intChainsLof]
  exact intChainsLof_congr (Generator.circleShearShift_map φ g).symm HEq.rfl

/-- `SymplecticGeometry.MFSet.Family.chainsCircleShear` is natural in morphisms of families
`φ : G.Hom G'` over the sheared product: the map of chains over `R` of `φ` after the map of
degree one of `G` is the map of degree one of `G'` after the map of chains over `R` of
`φ.circleShearBase`. The base change of
`SymplecticGeometry.MFSet.Family.intChainsMap_comp_intChainsCircleShear`. -/
theorem chainsMap_f_comp_chainsCircleShear (R : Type*) [CommRing R]
    {G' : Family.{0, v} (B.circleShear c hc hc_top hc_add)} (φ : G.Hom G')
    (w : PLCell.circle.orientation ⊤) (n : ℕ) :
    ((chainsMap R φ).f (n + 1)).hom ∘ₗ G.chainsCircleShear R w n =
      G'.chainsCircleShear R w n ∘ₗ ((chainsMap R φ.circleShearBase).f n).hom := by
  rw [chainsMap_f, chainsMap_f, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, chainsCircleShear_def,
    chainsCircleShear_def, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
    intChainsMap_comp_intChainsCircleShear]

/-! ### Naturality in morphisms over morphisms of sheared products -/

section HomOver

variable {B' : MFSet.{0}}
  {c' : (i : B'.ι) → (s : (B'.cell i).Idx) → (B'.cell i).face s → AddCircle (1 : ℝ)}
  {hc' : ∀ i s, ((B'.cell i).face s).triangulation.IsPLMap OrderedTriangulation.addCircle
    (c' i s)}
  {hc'_top : ∀ i x, c' i ⊤ x = 0}
  {hc'_add : ∀ {i : B'.ι} {s : (B'.cell i).Idx} {t : ((B'.cell i).face s).Idx}
      (x : ((B'.cell i).face s).face t) {u : (B'.cell (B'.faceIdx i s)).Idx}
      (_ : (B'.faceIso i s).idxIso t = u) {w : (B'.cell i).Idx} (_ : t.val = w)
      (y : (B'.cell (B'.faceIdx i s)).face u) (_ : y.val = B'.faceIso i s x.val)
      (z : (B'.cell i).face w) (_ : z.val = x.val.val),
      c' i s x.val + c' (B'.faceIdx i s) u y = c' i w z}
  {f : B ⟶ B'} {k : (i : B.ι) → B.cell i → AddCircle (1 : ℝ)}
  {hk : ∀ i, (B.cell i).triangulation.IsPLMap OrderedTriangulation.addCircle (k i)}
  {hk_face : ∀ {i : B.ι} {s : (B.cell i).Idx} (x : (B.cell i).face s)
      {u : (B'.cell (f.map i)).Idx} (_ : (f.iso i).idxIso s = u)
      (y : (B'.cell (f.map i)).face u) (_ : y.val = f.iso i x.val),
      c i s x + k (B.faceIdx i s) (B.faceIso i s x) = k i x.val + c' (f.map i) u y}
  {H : Family.{0, v'} (B'.circleShear c' hc' hc'_top hc'_add)}

/-- The **morphism of families over `f : B ⟶ B'`** of a morphism `φ` of families over the
morphism of sheared products `MFSet.circleShearMap f k`: the maps of `φ`. They commute with the
restrictions of `G.circleShearBase` and `H.circleShearBase`, since the isomorphism of cells of
`MFSet.circleShearMap f k` at `i` sends a stratum `(s, ⊤)` to `((f.iso i).idxIso s, ⊤)`. -/
def HomOver.circleShearBase
    (φ : G.HomOver (circleShearMap (hc := hc) (hc_top := hc_top) (hc_add := hc_add)
      (hc' := hc') (hc'_top := hc'_top) (hc'_add := hc'_add) f k hk hk_face) H) :
    G.circleShearBase.HomOver f H.circleShearBase where
  app := φ.app
  app_res i s x := by
    have hs : (PLCell.circleShearProd (hk i) (f.iso i)).idxIso
        ((s, ⊤) : ((B.cell i).prod PLCell.circle).Idx) =
        (((f.iso i).idxIso s, ⊤) : (B'.cell (f.map i)).Idx × PLCell.circle.Idx) :=
      Prod.ext (PLCell.circleShearProd_idxIso_apply_fst (hk i) (f.iso i) _)
        (Subsingleton.elim _ _)
    exact eq_of_heq ((cast_heq _ _).trans
      ((φ.app_res_heq i ((s, ⊤) : ((B.cell i).prod PLCell.circle).Idx) x).trans
        (H.res_hcongr rfl (heq_of_eq hs) HEq.rfl)))

/-- The morphism of families over `f` of `φ` has the maps of `φ`. -/
@[simp]
theorem HomOver.circleShearBase_app
    (φ : G.HomOver (circleShearMap (hc := hc) (hc_top := hc_top) (hc_add := hc_add)
      (hc' := hc') (hc'_top := hc'_top) (hc'_add := hc'_add) f k hk hk_face) H)
    (i : B.ι) (x : G.circleShearBase.obj i) :
    φ.circleShearBase.app i x = φ.app i x :=
  (rfl)

/-- The shift of the image of a generator under `φ.circleShearBase` is the image of its shift
under `φ`. -/
theorem Generator.circleShearShift_pushforward
    (φ : G.HomOver (circleShearMap (hc := hc) (hc_top := hc_top) (hc_add := hc_add)
      (hc' := hc') (hc'_top := hc'_top) (hc'_add := hc'_add) f k hk hk_face) H) {n : ℕ}
    (g : G.circleShearBase.Generator n) :
    (g.pushforward φ.circleShearBase).circleShearShift = g.circleShearShift.pushforward φ :=
  Generator.ext rfl rfl

/-- `SymplecticGeometry.MFSet.Family.intChainsCircleShear` is natural in morphisms `φ` of families
over a morphism of sheared products `MFSet.circleShearMap f k`: the map of chains of `φ` after the
map of degree one of `G` is the map of degree one of `H` after the map of chains of
`φ.circleShearBase`, a morphism over `f`. The isomorphism of cells `(n, u) ↦ (f.iso i n, k i n + u)`
of `MFSet.circleShearMap f k` sends the product orientation `z ⊗ w` to the product of the
transport of `z` along `f.iso i` and of `w`
(`SymplecticGeometry.PLCell.orientationEquiv_circleShearProd_orientationProd_tmul`). -/
theorem intChainsPushforward_comp_intChainsCircleShear
    (φ : G.HomOver (circleShearMap (hc := hc) (hc_top := hc_top) (hc_add := hc_add)
      (hc' := hc') (hc'_top := hc'_top) (hc'_add := hc'_add) f k hk hk_face) H)
    (w : PLCell.circle.orientation ⊤) (n : ℕ) :
    intChainsPushforward φ (n + 1) ∘ₗ G.intChainsCircleShear w n =
      H.intChainsCircleShear w n ∘ₗ intChainsPushforward φ.circleShearBase n := by
  refine intChains_hom_ext (M := H.intChains (n + 1)) fun g => LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    intChainsCircleShear_intChainsLof, intChainsPushforward_intChainsLof,
    intChainsPushforward_intChainsLof, intChainsCircleShear_intChainsLof]
  refine intChainsLof_congr (Generator.circleShearShift_pushforward φ g).symm (heq_of_eq ?_)
  rw [PLCell.orientationProdCircle_apply, PLCell.orientationProdCircle_apply]
  exact PLCell.orientationEquiv_circleShearProd_orientationProd_tmul _ _ _
    (PLCell.Iso.idxIso _).map_top _ z w

/-- `SymplecticGeometry.MFSet.Family.chainsCircleShear` is natural in morphisms `φ` of families
over a morphism of sheared products `MFSet.circleShearMap f k`: the map of chains over `R` of `φ`
after the map of degree one of `G` is the map of degree one of `H` after the map of chains over
`R` of `φ.circleShearBase`, a morphism over `f`. The base change of
`SymplecticGeometry.MFSet.Family.intChainsPushforward_comp_intChainsCircleShear`. -/
theorem chainsPushforward_f_comp_chainsCircleShear (R : Type*) [CommRing R]
    {H : Family.{0, v} (B'.circleShear c' hc' hc'_top hc'_add)}
    (φ : G.HomOver (circleShearMap (hc := hc) (hc_top := hc_top) (hc_add := hc_add)
      (hc' := hc') (hc'_top := hc'_top) (hc'_add := hc'_add) f k hk hk_face) H)
    (w : PLCell.circle.orientation ⊤) (n : ℕ) :
    ((chainsPushforward R φ).f (n + 1)).hom ∘ₗ G.chainsCircleShear R w n =
      H.chainsCircleShear R w n ∘ₗ ((chainsPushforward R φ.circleShearBase).f n).hom := by
  rw [chainsPushforward_f, chainsPushforward_f, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
    chainsCircleShear_def, chainsCircleShear_def, ← LinearMap.baseChange_comp,
    ← LinearMap.baseChange_comp, intChainsPushforward_comp_intChainsCircleShear]

end HomOver

/-! ### Maps from the cells of `B`, read on the cells of the sheared product -/

section FstHom

variable (Z : Type) [TopologicalSpace Z] {Z' : Type} [TopologicalSpace Z']

/-- The **morphism of families over `B` given by the first projection**: precomposition with the
first projection `(B.cell i) × S¹ → B.cell i`, from the family of continuous maps from the cells
of `B` to `Z` to the family over `B` of the family of continuous maps from the cells of the
sheared product `B.circleShear` to `Z`. It commutes with the restrictions since the inverse of the
face identification of the sheared product at `(s, ⊤)` acts on the first coordinate as the
inverse of the face identification of `B` at `s`
(`SymplecticGeometry.MFSet.inv_circleShearFaceIso_apply_fst`). -/
def _root_.SymplecticGeometry.MFSet.cellMapFamilyHomCircleShearBase :
    (B.cellMapFamily Z).Hom ((B.circleShear c hc hc_top hc_add).cellMapFamily Z).circleShearBase
    where
  app _ σ := σ.comp ContinuousMap.fst
  app_res i s σ := ContinuousMap.ext fun q =>
    congrArg σ ((B.cellFaceMap_apply i s q.1).trans
      ((inv_circleShearFaceIso_apply_fst (c := c) (hc := hc) i
        ((s, ⊤) : ((B.cell i).prod PLCell.circle).Idx) q).symm.trans
          (congrArg Prod.fst ((B.circleShear c hc hc_top hc_add).cellFaceMap_apply i
            ((s, ⊤) : ((B.cell i).prod PLCell.circle).Idx) q).symm)))

/-- The morphism of families given by the first projection sends a map `σ` from the cell of `i`
to `σ ∘ Prod.fst`. -/
@[simp]
theorem _root_.SymplecticGeometry.MFSet.cellMapFamilyHomCircleShearBase_app (i : B.ι)
    (σ : (B.cellMapFamily Z).obj i) :
    (cellMapFamilyHomCircleShearBase (c := c) (hc := hc) (hc_top := hc_top) (hc_add := hc_add)
      Z).app i σ = σ.comp ContinuousMap.fst :=
  (rfl)

variable {Z} in
/-- The morphism of families given by the first projection is natural in the space: for
`f : C(Z, Z')`, composing with `f` and then precomposing with the first projection is
precomposing first and then composing with `f`. -/
theorem _root_.SymplecticGeometry.MFSet.cellMapFamilyMap_comp_cellMapFamilyHomCircleShearBase
    (f : C(Z, Z')) :
    (B.cellMapFamilyMap f).comp
        (cellMapFamilyHomCircleShearBase (c := c) (hc := hc) (hc_top := hc_top)
          (hc_add := hc_add) Z') =
      (cellMapFamilyHomCircleShearBase Z).comp
        ((B.circleShear c hc hc_top hc_add).cellMapFamilyMap f).circleShearBase :=
  Hom.ext fun i σ => by
    rw [Hom.comp_app, Hom.comp_app, cellMapFamilyMap_app, cellMapFamilyHomCircleShearBase_app,
      cellMapFamilyHomCircleShearBase_app, Hom.circleShearBase_app, cellMapFamilyMap_app,
      ContinuousMap.comp_assoc]

variable {Z} in
/-- The **map of chains of the morphism given by the first projection is natural in the space**:
for `f : C(Z, Z')`, the map of chains of `f` followed by that of
`MFSet.cellMapFamilyHomCircleShearBase Z'` is the map of chains of
`MFSet.cellMapFamilyHomCircleShearBase Z` followed by that of the morphism of families over `B`
induced by `f` on the sheared product. -/
theorem _root_.SymplecticGeometry.MFSet.chainsMap_comp_chainsMap_cellMapFamilyHomCircleShearBase
    (R : Type*) [CommRing R] (f : C(Z, Z')) :
    MFSet.chainsMap R f ≫
        chainsMap R (cellMapFamilyHomCircleShearBase (c := c) (hc := hc) (hc_top := hc_top)
          (hc_add := hc_add) Z') =
      chainsMap R (cellMapFamilyHomCircleShearBase Z) ≫
        chainsMap R ((B.circleShear c hc hc_top hc_add).cellMapFamilyMap f).circleShearBase := by
  rw [MFSet.chainsMap_def, ← chainsMap_comp, ← chainsMap_comp]
  exact congrArg _ (cellMapFamilyMap_comp_cellMapFamilyHomCircleShearBase f)

end FstHom

end Family

end MFSet

end SymplecticGeometry

end
