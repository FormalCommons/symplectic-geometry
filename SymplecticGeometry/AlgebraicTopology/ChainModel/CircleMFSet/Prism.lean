/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.Staircase
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Saturated
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Simplicial.PL
public import SymplecticGeometry.Topology.FiberBundle.Principal.OrbitComap
public import SymplecticGeometry.Topology.Algebra.MulAction
import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Extension
import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Simplicial.PLLift
import SymplecticGeometry.CategoryTheory.ConcreteCategory.EqToHom
import SymplecticGeometry.GroupTheory.GroupAction.Quotient
import TauCeti.Data.Fin.SuccAbove

/-!
# The prism over the circle MF-set of lifted simplices up to piecewise-linear shifts

Let `E : Type` carry a jointly continuous action of `Circle` whose orbit projection is a
principal `Circle`-bundle (`hE : HasPrincipalOrbitBundle Circle E`). The **prism**
`SymplecticGeometry.CircleMFSet.prism hE` is the circle MF-set
`SymplecticGeometry.CircleMFSet.simplicialPL` of `E × unitInterval`, where `Circle` acts on `E`
and trivially on `unitInterval`; its orbit projection is a principal bundle by
`SymplecticGeometry.HasPrincipalOrbitBundle.prod`. Its two ends
`SymplecticGeometry.CircleMFSet.prismι₀ hE` and `SymplecticGeometry.CircleMFSet.prismι₁ hE`, from
`simplicialPL hE`, send the class of `g` to the class of `p ↦ (g p, 0)`, resp. `(g p, 1)`: they
are the morphisms `SymplecticGeometry.CircleMFSet.simplicialPLMap` induced by the inclusions of
`E` at the two ends.

For a saturated circle MF-set `Y` and a morphism `G : simplicialPL hE ⟶ Y`,
`SymplecticGeometry.CircleMFSet.IsSaturated.exists_prism_extension` gives a morphism
`K : prism hE ⟶ Y` with `prismι₀ hE ≫ K = G` and `prismι₁ hE ≫ K = G`,
whose map of spaces is the map of spaces of `G` after the projection `E × [0,1] → E`. It comes
from the extension property of saturated circle MF-sets,
`SymplecticGeometry.CircleMFSet.IsSaturated.exists_comp_eq_of_injective`, applied to both ends at
once: to the morphism `SymplecticGeometry.CircleMFSet.prismEnds hE` from the circle MF-set
`simplicialPL` of `E × Bool`, induced by `(x, b) ↦ (x, 0)` for `b = false` and `(x, 1)` for
`b = true`, which is injective on indices since that map is injective
(`SymplecticGeometry.CircleMFSet.injective_simplicialPLMap_base_map`), and to the morphism from
it to `Y` induced by the projection to `E`, followed by `G`.

The trivial actions of `Circle` on `unitInterval` and on `Bool`, `MulAction.trivial`, are local
instances of this file: neither type has a preferred action of `Circle`.

Over an index `i = (k, q)` of `simplicialPL hE`, the prism over the standard `k`-simplex is cut
into staircase simplices, separated by the faces `PLCell.staircaseFace k a` for
`a : Fin (k + 2)`. For each of them, `SymplecticGeometry.CircleMFSet.prismFace hE i a` is an
index of the prism of dimension `k` lying over that face, followed by `(x, t) ↦ [(g x, t)]` for
the chosen representative `g` of `q`. At the bottom and at the top it is the image of `i` under
the ends, through `simplicialToSimplicialPL hE` at the top, and its faces of codimension one are
the indices chosen over the faces of `i`. The indices strictly between are chosen by strong
induction on `k`, with `SymplecticGeometry.CircleMFSet.exists_plShiftFace_stdSimplexFacet_eq`:
its hypothesis at the faces of codimension two holds by the face property one dimension down,
`SymplecticGeometry.CircleMFSet.plShiftFace_plShiftFace`, and the simplicial identities between
`Fin.predAbove` and `Fin.succAbove`. The choice by `Classical.epsilon` along a strong induction on
the dimension follows that of `SymplecticGeometry.CircleMFSet.simplicialLift`.

This is the circle MF-set of step 7 of the route to `CircleMFSet.homologyIso` in
`design/circle-implicit-atlases.md`, following the proof of [Pardon2016, Lemma 8.7.10].

## Main definitions

* `SymplecticGeometry.CircleMFSet.prism`: the circle MF-set `simplicialPL` of `E × unitInterval`.
* `SymplecticGeometry.CircleMFSet.prismι₀`, `SymplecticGeometry.CircleMFSet.prismι₁`: its ends.
* `SymplecticGeometry.CircleMFSet.prismEnds`: the morphism from `simplicialPL` of `E × Bool`
  that restricts to both ends.
* `SymplecticGeometry.CircleMFSet.prismFace`: the indices of the prism over the faces between
  the staircase simplices over an index of `simplicialPL hE`.

## Main results

* `SymplecticGeometry.CircleMFSet.prismι₀_spaceMap_apply`,
  `SymplecticGeometry.CircleMFSet.prismι₁_spaceMap_apply`,
  `SymplecticGeometry.CircleMFSet.prismι₀_base_map`,
  `SymplecticGeometry.CircleMFSet.prismι₁_base_map`: the maps of spaces and of indices of the
  ends.
* `SymplecticGeometry.CircleMFSet.IsSaturated.exists_prism_extension`: a morphism from
  `simplicialPL hE` to a saturated circle MF-set extends over the prism, equal to it at both
  ends.
* `SymplecticGeometry.CircleMFSet.mk_prismFace_out_apply`: `prismFace` lies over the faces
  between the staircase simplices.
* `SymplecticGeometry.CircleMFSet.sigma_mk_prismFace_last`,
  `SymplecticGeometry.CircleMFSet.sigma_mk_prismFace_zero`: at the bottom and the top, it is the
  image under the ends.
* `SymplecticGeometry.CircleMFSet.sigma_mk_plShiftFace_prismFace`: its faces of codimension one.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

namespace SymplecticGeometry.CircleMFSet

open CategoryTheory

local instance : MulAction Circle unitInterval := .trivial _ _

local instance : ContinuousSMul Circle unitInterval := MulAction.continuousSMul_trivial

local instance : MulAction Circle Bool := .trivial _ _

local instance : ContinuousSMul Circle Bool := MulAction.continuousSMul_trivial

variable {E : Type} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
  (hE : HasPrincipalOrbitBundle Circle E)

/-- The **prism** over the circle MF-set of lifted simplices up to piecewise-linear shifts of
`E`: the circle MF-set `CircleMFSet.simplicialPL` of `E × unitInterval`, with `Circle` acting on
`E` and trivially on `unitInterval`. -/
@[expose, implicit_reducible]
def prism : CircleMFSet.{0} :=
  simplicialPL (hE.prod unitInterval)

/-- The prism is `CircleMFSet.simplicialPL` of `E × unitInterval`. -/
theorem prism_def : prism hE = simplicialPL (hE.prod unitInterval) :=
  (rfl)

/-- The space of the prism is `E × unitInterval`. -/
@[simp]
theorem prism_space : (prism hE).space = (E × unitInterval) :=
  (rfl)

/-- The cells of the bases of the prism are collared
(`CircleMFSet.hasCollaredCells_simplicialPL_base`). -/
theorem hasCollaredCells_prism_base : (prism hE).base.HasCollaredCells :=
  hasCollaredCells_simplicialPL_base _

/-- The **end** of the prism at `0`: the morphism `CircleMFSet.simplicialPLMap` induced by
`x ↦ (x, 0)`, which sends the class of `g` to the class of `p ↦ (g p, 0)`. -/
@[expose]
def prismι₀ : simplicialPL hE ⟶ prism hE :=
  simplicialPLMap hE (hE.prod unitInterval)
    (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 0))
      (fun _ _ => Prod.ext rfl rfl)

/-- The **end** of the prism at `1`: the morphism `CircleMFSet.simplicialPLMap` induced by
`x ↦ (x, 1)`, which sends the class of `g` to the class of `p ↦ (g p, 1)`. -/
@[expose]
def prismι₁ : simplicialPL hE ⟶ prism hE :=
  simplicialPLMap hE (hE.prod unitInterval)
    (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 1))
      (fun _ _ => Prod.ext rfl rfl)

/-- The end of the prism at `0` is induced by `x ↦ (x, 0)`. -/
theorem prismι₀_def :
    prismι₀ hE = simplicialPLMap hE (hE.prod unitInterval)
      (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 0))
      (fun _ _ => Prod.ext rfl rfl) :=
  (rfl)

/-- The end of the prism at `1` is induced by `x ↦ (x, 1)`. -/
theorem prismι₁_def :
    prismι₁ hE = simplicialPLMap hE (hE.prod unitInterval)
      (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 1))
      (fun _ _ => Prod.ext rfl rfl) :=
  (rfl)

/-- The map of spaces of the end of the prism at `0` is `x ↦ (x, 0)`. -/
@[simp]
theorem prismι₀_spaceMap_apply (x : E) : Hom.spaceMap (prismι₀ hE) x = (x, 0) :=
  (rfl)

/-- The map of spaces of the end of the prism at `1` is `x ↦ (x, 1)`. -/
@[simp]
theorem prismι₁_spaceMap_apply (x : E) : Hom.spaceMap (prismι₁ hE) x = (x, 1) :=
  (rfl)

/-- The end of the prism at `0` sends `(n, q)` to the pair of `n` and the class of
`p ↦ (g p, 0)` for `g` in `q`. -/
theorem prismι₀_base_map (i : (simplicialPL hE).base.ι) :
    (Hom.base (prismι₀ hE)).map i =
      ⟨i.1, plShiftMap (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 0))
        (fun _ _ => Prod.ext rfl rfl) i.2⟩ :=
  (rfl)

/-- The end of the prism at `1` sends `(n, q)` to the pair of `n` and the class of
`p ↦ (g p, 1)` for `g` in `q`. -/
theorem prismι₁_base_map (i : (simplicialPL hE).base.ι) :
    (Hom.base (prismι₁ hE)).map i =
      ⟨i.1, plShiftMap (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 1))
        (fun _ _ => Prod.ext rfl rfl) i.2⟩ :=
  (rfl)

/-- The isomorphisms of cells of the end of the prism at `0` are identities. -/
@[simp]
theorem prismι₀_base_iso (i : (simplicialPL hE).base.ι) :
    (Hom.base (prismι₀ hE)).iso i = 𝟙 (PLCell.simplex.{0} i.1.down) :=
  (rfl)

/-- The isomorphisms of cells of the end of the prism at `1` are identities. -/
@[simp]
theorem prismι₁_base_iso (i : (simplicialPL hE).base.ι) :
    (Hom.base (prismι₁ hE)).iso i = 𝟙 (PLCell.simplex.{0} i.1.down) :=
  (rfl)

/-! ### Both ends at once -/

/-- The map `E × Bool → E × unitInterval` that sends `(x, false)` to `(x, 0)` and `(x, true)` to
`(x, 1)`. -/
def prismEndsMap : C(E × Bool, E × unitInterval) :=
  ContinuousMap.prodMk ContinuousMap.fst
    ⟨fun x => if x.2 then 1 else 0,
      (continuous_of_discreteTopology
        (f := fun b : Bool => if b then (1 : unitInterval) else 0)).comp continuous_snd⟩

omit [MulAction Circle E] [ContinuousSMul Circle E] in
/-- `CircleMFSet.prismEndsMap` sends `(x, b)` to `(x, 1)` if `b` holds and to `(x, 0)`
otherwise. -/
@[simp]
theorem prismEndsMap_apply (x : E × Bool) :
    prismEndsMap x = (x.1, if x.2 then 1 else 0) :=
  (rfl)

omit [ContinuousSMul Circle E] in
/-- `CircleMFSet.prismEndsMap` commutes with the actions of `Circle`. -/
theorem prismEndsMap_smul (c : Circle) (x : E × Bool) :
    prismEndsMap (c • x) = c • prismEndsMap x :=
  (rfl)

omit [MulAction Circle E] [ContinuousSMul Circle E] in
/-- `CircleMFSet.prismEndsMap` is injective: `0 ≠ 1` in `unitInterval`. -/
theorem prismEndsMap_injective : Function.Injective (prismEndsMap (E := E)) := by
  rintro ⟨x, b⟩ ⟨x', b'⟩ h
  simp only [prismEndsMap_apply, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  cases b <;> cases b' <;> simp_all

/-- The morphism from `CircleMFSet.simplicialPL` of `E × Bool` to the prism induced by
`CircleMFSet.prismEndsMap`; it restricts to the two ends of the prism
(`CircleMFSet.prismι₀_eq_comp_prismEnds`, `CircleMFSet.prismι₁_eq_comp_prismEnds`). -/
@[expose]
def prismEnds : simplicialPL (hE.prod Bool) ⟶ prism hE :=
  simplicialPLMap (hE.prod Bool) (hE.prod unitInterval) prismEndsMap prismEndsMap_smul

/-- `CircleMFSet.prismEnds` is induced by `CircleMFSet.prismEndsMap`. -/
theorem prismEnds_def :
    prismEnds hE =
      simplicialPLMap (hE.prod Bool) (hE.prod unitInterval) prismEndsMap prismEndsMap_smul :=
  (rfl)

/-- `CircleMFSet.prismEnds` is injective on indices. -/
theorem injective_prismEnds_base_map : Function.Injective (Hom.base (prismEnds hE)).map :=
  injective_simplicialPLMap_base_map _ _ _ _ prismEndsMap_injective

/-- The end of the prism at `0` factors through `CircleMFSet.prismEnds`, by the inclusion of `E`
at `false`. -/
theorem prismι₀_eq_comp_prismEnds :
    prismι₀ hE = simplicialPLMap hE (hE.prod Bool)
      (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E false))
      (fun _ _ => Prod.ext rfl rfl) ≫
        prismEnds hE := by
  rw [prismι₀_def, prismEnds_def, simplicialPLMap_comp]
  -- The two maps `E → E × unitInterval` agree pointwise by the definition of `prismEndsMap`.
  congr 1

/-- The end of the prism at `1` factors through `CircleMFSet.prismEnds`, by the inclusion of `E`
at `true`. -/
theorem prismι₁_eq_comp_prismEnds :
    prismι₁ hE = simplicialPLMap hE (hE.prod Bool)
      (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E true))
      (fun _ _ => Prod.ext rfl rfl) ≫
        prismEnds hE := by
  rw [prismι₁_def, prismEnds_def, simplicialPLMap_comp]
  -- As in `prismι₀_eq_comp_prismEnds`.
  congr 1

/-! ### Extension over the prism -/

/-- **A morphism from the lifted simplices up to piecewise-linear shifts extends over the
prism.** For a saturated circle MF-set `Y` and a morphism `G : simplicialPL hE ⟶ Y`, there is a
morphism `K : prism hE ⟶ Y` equal to `G` at both ends, whose map of spaces is the map of spaces of
`G` after the projection `E × unitInterval → E`. -/
theorem IsSaturated.exists_prism_extension {Y : CircleMFSet.{0}} (hY : Y.IsSaturated)
    (G : simplicialPL hE ⟶ Y) :
    ∃ K : prism hE ⟶ Y,
      prismι₀ hE ≫ K = G ∧ prismι₁ hE ≫ K = G ∧
        Hom.spaceMap K = (Hom.spaceMap G).comp ContinuousMap.fst := by
  obtain ⟨K, hK, hKφ⟩ := hY.exists_comp_eq_of_injective (hasCollaredCells_prism_base hE)
    (prismEnds hE) (injective_prismEnds_base_map hE)
    (simplicialPLMap (hE.prod Bool) hE ContinuousMap.fst (fun _ _ => by simp) ≫ G)
    ((Hom.spaceMap G).comp ContinuousMap.fst)
    (fun c x => (Hom.spaceMap_smul G c x.1 :))
    -- Both sides send `(x, b)` to the image of `x` under the map of spaces of `G`.
    (ContinuousMap.ext fun _ => rfl)
  refine ⟨K, ?_, ?_, hKφ⟩
  · rw [prismι₀_eq_comp_prismEnds, Category.assoc, hK, simplicialPLMap_comp_assoc]
    exact (congrArg (· ≫ G) (simplicialPLMap_id hE)).trans (Category.id_comp G)
  · rw [prismι₁_eq_comp_prismEnds, Category.assoc, hK, simplicialPLMap_comp_assoc]
    exact (congrArg (· ≫ G) (simplicialPLMap_id hE)).trans (Category.id_comp G)

/-! ### The faces between the staircase simplices of the prism -/

section StaircaseFace

open MulAction PLCell

/-- The property of a class `c` that defines `prismFace` at an index `(n, q)` and at `a`, given
the classes `f V _ b` already chosen at the proper faces `V` of `q`: `c` lies over the `a`-th face
between the staircase simplices over `q`, it is the image of `q` under the ends of the prism at
`a = n + 1` and at `a = 0`, and its face opposite to a vertex `j` is the class that `f` gives
there at `Fin.predAbove j a`. -/
private abbrev IsPrismFace (n : ℕ) (q : Quotient (plShiftSetoid E n)) (a : Fin (n + 2))
    (f : ∀ V : (simplex.{0} n).Idx, V ≠ ⊤ → Fin (V.val.card - 1 + 2) →
      Quotient (plShiftSetoid (E × unitInterval) (V.val.card - 1)))
    (c : Quotient (plShiftSetoid (E × unitInterval) n)) : Prop :=
  (∀ x, (Quotient.mk _ (c.out x) : orbitRel.Quotient Circle (E × unitInterval)) =
      Quotient.mk _ (Prod.map q.out id (staircaseFace n a x))) ∧
    (a = Fin.last _ →
      c = plShiftMap (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 0))
        (fun _ _ => Prod.ext rfl rfl) q) ∧
    (a = 0 →
      c = plShiftMap (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 1))
        (fun _ _ => Prod.ext rfl rfl)
        (Quotient.mk _
          (simplicialLift hE n ((orbitRel.Quotient.mkContinuousMap Circle E).comp q.out)))) ∧
    ∀ (V : (simplex.{0} n).Idx) (hV : V ≠ ⊤) (j : Fin (n + 1)),
      V.val = Finset.univ.erase ⟨j⟩ → ∀ b : Fin (V.val.card - 1 + 2),
        (b : ℕ) = (if (j : ℕ) < a then (a : ℕ) - 1 else a) →
          (⟨⟨_⟩, plShiftFace c V⟩ :
              Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) =
            ⟨⟨_⟩, f V hV b⟩

/-- The **class of the `a`-th face between the staircase simplices of the prism over an index
`i = (k, q)` of `CircleMFSet.simplicialPL hE`**, for `a : Fin (k + 2)`: a class of continuous
maps from the standard `k`-simplex to `E × unitInterval` up to piecewise-linear shifts, that is
an index of `CircleMFSet.prism hE` of dimension `k`, whose chosen representative lies over the
composite of `PLCell.staircaseFace k a` with `(x, t) ↦ [(g x, t)]`, `g` the chosen representative
of `q` (`CircleMFSet.mk_prismFace_out_apply`). At the bottom `a = k + 1` it is the image of `q`
under the end `CircleMFSet.prismι₀ hE` (`CircleMFSet.prismFace_last`); at the top `a = 0` it is
the image under `CircleMFSet.prismι₁ hE` of the class of the lift
`CircleMFSet.simplicialLift` of the orbit map of `g` (`CircleMFSet.prismFace_zero`). Its face
opposite to a vertex `j` is the class of the `Fin.predAbove j a`-th face between the staircase
simplices over the face of `q` opposite to `j` (`CircleMFSet.sigma_mk_plShiftFace_prismFace`), as
for the faces of `PLCell.staircaseFace` (`PLCell.singularFace_staircaseFace_simplexFacet`).

The classes for `0 < a < k + 1` are chosen by strong induction on `k`, with
`CircleMFSet.exists_plShiftFace_stdSimplexFacet_eq`, given the classes already chosen on the faces
of `q`. They are chosen with `Classical.epsilon`, which needs some class: here the image of `q`
under `prismι₀ hE`. -/
def prismFace (i : (simplicialPL hE).base.ι) (a : Fin (i.1.down + 2)) :
    Quotient (plShiftSetoid (E × unitInterval) i.1.down) :=
  haveI : Nonempty (Quotient (plShiftSetoid (E × unitInterval) i.1.down)) :=
    ⟨plShiftMap (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 0))
      (fun _ _ => Prod.ext rfl rfl) i.2⟩
  Classical.epsilon <| IsPrismFace hE i.1.down i.2 a fun V _ b =>
    prismFace ⟨⟨V.val.card - 1⟩, plShiftFace i.2 V⟩ b
termination_by i.1.down
decreasing_by exact simplex_card_sub_one_lt ‹_›

/-- Classes `prismFace hE i a` at equal indices and at indices `a` with equal values are equal, as
pairs with their dimension. -/
private theorem sigma_mk_prismFace_congr {i i' : (simplicialPL hE).base.ι} (h : i = i')
    (a : Fin (i.1.down + 2)) (a' : Fin (i'.1.down + 2)) (ha : (a : ℕ) = a') :
    (⟨i.1, prismFace hE i a⟩ :
        Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) =
      ⟨i'.1, prismFace hE i' a'⟩ := by
  subst h
  obtain rfl := Fin.ext ha
  rfl

omit [ContinuousSMul Circle E] in
/-- The first property of `prismFace` at a face: if a class `c` at the face `V` of the standard
`(m + 1)`-simplex opposite to `j` lies over the `b`-th face between the staircase simplices over
the face of `q` at `V`, with `b = Fin.predAbove j a`, then it lies over the face at `V` of the map
of the `a`-th face between the staircase simplices over `q`. -/
private theorem mk_out_eq_singularFace {m : ℕ} (q : Quotient (plShiftSetoid E (m + 1)))
    (a : Fin (m + 3)) {V : (simplex.{0} (m + 1)).Idx} {j : Fin (m + 2)}
    (hV : V.val = Finset.univ.erase ⟨j⟩) (b : Fin (V.val.card - 1 + 2))
    (hb : (b : ℕ) = (if (j : ℕ) < a then (a : ℕ) - 1 else a))
    (c : Quotient (plShiftSetoid (E × unitInterval) (V.val.card - 1)))
    (hc : ∀ x, (Quotient.mk _ (c.out x) : orbitRel.Quotient Circle (E × unitInterval)) =
      Quotient.mk _ (Prod.map (plShiftFace q V).out id (staircaseFace _ b x)))
    (y : simplex.{0} (V.val.card - 1)) :
    (Quotient.mk _ (c.out y) : orbitRel.Quotient Circle (E × unitInterval)) =
      MFSet.singularFace ((orbitRel.Quotient.mkContinuousMap Circle (E × unitInterval)).comp
        ((q.out.prodMap (ContinuousMap.id unitInterval)).comp (staircaseFace (m + 1) a))) V y := by
  obtain rfl : V = simplexFacet j := Subtype.ext (hV.trans (coe_simplexFacet j).symm)
  obtain ⟨x, rfl⟩ : ∃ x : simplex.{0} m,
      eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one j).symm) x = y :=
    ⟨eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one j)) y,
      eqToHom_symm_eqToHom_apply (congrArg simplex.{0} (card_simplexFacet_sub_one _)) y⟩
  rw [hc, MFSet.singularFace_comp, MFSet.singularFace_comp, ContinuousMap.comp_apply,
    ContinuousMap.comp_apply, singularFace_staircaseFace_simplexFacet,
    orbitRel.Quotient.mkContinuousMap_apply]
  refine (orbitRel.Quotient.mk_prodMk_eq_of_mk_eq (fun _ => rfl) ?_).trans
    (congrArg (Quotient.mk _) (Prod.ext rfl
      (snd_staircaseFace_eqToHom_apply (card_simplexFacet_sub_one j).symm b _
        (by rw [hb, Fin.val_predAbove]) x)))
  rw [mk_apply_eq_of_plShiftSetoid_mk_eq_mk
    ((Quotient.out_eq _).trans (plShiftFace_eq_mk_out q _)), MFSet.singularFace_apply]
  simp only [ContinuousMap.toFun_eq_coe, fst_staircaseFace_apply, ContinuousMap.prodMap_apply,
    Prod.map_fst, MFSet.singularFace_apply, ContinuousMap.id_apply]

/-- The hypothesis of `CircleMFSet.exists_plShiftFace_stdSimplexFacet_eq` for the classes of
`prismFace` on the faces: the classes at the faces opposite to `i` and `j` of the standard
`(m + 2)`-simplex have the same face at the common face `V` of codimension two. -/
private theorem sigma_mk_plShiftFace_prismFace_eq {m : ℕ}
    (ih : ∀ k < m + 2, ∀ (q' : Quotient (plShiftSetoid E k)) (a' : Fin (k + 2)),
      IsPrismFace hE k q' a' (fun V _ b => prismFace hE ⟨⟨_⟩, plShiftFace q' V⟩ b)
        (prismFace hE ⟨⟨k⟩, q'⟩ a'))
    (q : Quotient (plShiftSetoid E (m + 2))) (a : Fin (m + 4)) {i j : Fin (m + 3)} (hij : i ≠ j)
    {Vi Vj : (simplex.{0} (m + 2)).Idx} (hVi : Vi.val = Finset.univ.erase ⟨i⟩)
    (hVj : Vj.val = Finset.univ.erase ⟨j⟩) (bi : Fin (Vi.val.card - 1 + 2))
    (hbi : (bi : ℕ) = (if (i : ℕ) < a then (a : ℕ) - 1 else a)) (bj : Fin (Vj.val.card - 1 + 2))
    (hbj : (bj : ℕ) = (if (j : ℕ) < a then (a : ℕ) - 1 else a)) (V : (simplex.{0} (m + 2)).Idx)
    (hi : V ≤ Vi) (hj : V ≤ Vj) (hV : V.val.card = m + 1) :
    (⟨⟨_⟩, plShiftFace (prismFace hE ⟨⟨_⟩, plShiftFace q Vi⟩ bi)
        ((simplexFaceIso (m + 2) Vi).idxIso ⟨V, hi⟩)⟩ :
        Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) =
      ⟨⟨_⟩, plShiftFace (prismFace hE ⟨⟨_⟩, plShiftFace q Vj⟩ bj)
        ((simplexFaceIso (m + 2) Vj).idxIso ⟨V, hj⟩)⟩ := by
  obtain rfl : Vi = simplexFacet i := Subtype.ext (hVi.trans (coe_simplexFacet i).symm)
  obtain rfl : Vj = simplexFacet j := Subtype.ext (hVj.trans (coe_simplexFacet j).symm)
  -- The vertex `j` is the vertex `j'` of the face opposite to `i`, and `i` the vertex `i'` of the
  -- face opposite to `j`.
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij.symm
  obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hij
  -- The vertices of `V` are all but `i` and `j`, so its images in the faces opposite to `i` and
  -- to `j` are the faces opposite to `j'` and to `i'` there.
  have hVij : V.val = (Finset.univ.erase ⟨i⟩).erase ⟨j⟩ :=
    coe_eq_erase_erase_of_le_stdSimplexFacet (fun h => hij (congrArg ULift.down h))
      (by rwa [simplexFacet_def] at hi) (by rwa [simplexFacet_def] at hj)
      (by rw [hV]; simp)
  have hWi : ((simplexFaceIso (m + 2) (simplexFacet i)).idxIso ⟨V, hi⟩).val = _ :=
    coe_simplexFaceIso_simplexFacet_idxIso_apply_of_coe_eq i j' ⟨V, hi⟩
    (hVij.trans (by rw [hj']))
  have hWj : ((simplexFaceIso (m + 2) (simplexFacet j)).idxIso ⟨V, hj⟩).val = _ :=
    coe_simplexFaceIso_simplexFacet_idxIso_apply_of_coe_eq j i' ⟨V, hj⟩
    (hVij.trans ((Finset.erase_right_comm).trans (by rw [hi'])))
  have hWt {n : ℕ} {W : (simplex.{0} n).Idx} {v} (hW : W.val = Finset.univ.erase v) :
      W ≠ ⊤ := by
    rintro rfl
    rw [coe_top_simplex] at hW
    exact Finset.notMem_erase v _ (hW ▸ Finset.mem_univ v)
  have hWc {i : Fin (m + 3)} (hi : V ≤ simplexFacet i) :
      ((simplexFaceIso (m + 2) (simplexFacet i)).idxIso ⟨V, hi⟩).val.card = m + 1 :=
    (card_coe_simplexFaceIso_idxIso_apply _ ⟨V, hi⟩).trans hV
  have hdi : (simplexFacet i).val.card - 1 < m + 2 := by rw [card_simplexFacet_sub_one]; omega
  have hdj : (simplexFacet j).val.card - 1 < m + 2 := by rw [card_simplexFacet_sub_one]; omega
  refine ((ih _ hdi (plShiftFace q (simplexFacet i)) bi).2.2.2 _ (hWt hWi) _ hWi
    ⟨if ((Fin.cast (congrArg (· + 1) (card_simplexFacet_sub_one i).symm) j' : Fin _) : ℕ) < bi
      then (bi : ℕ) - 1 else bi, by
        have h1 := hWc hi; have := j'.isLt; simp only [Fin.val_cast]; split_ifs <;> omega⟩
    rfl).trans (Eq.trans ?_
    ((ih _ hdj (plShiftFace q (simplexFacet j)) bj).2.2.2 _ (hWt hWj) _ hWj
    ⟨if ((Fin.cast (congrArg (· + 1) (card_simplexFacet_sub_one j).symm) i' : Fin _) : ℕ) < bj
      then (bj : ℕ) - 1 else bj, by
        have h1 := hWc hj; have := i'.isLt; simp only [Fin.val_cast]; split_ifs <;> omega⟩
    rfl).symm)
  refine sigma_mk_prismFace_congr hE
    (((plShiftFace_plShiftFace ⟨m + 2⟩ q (simplexFacet i) ⟨V, hi⟩ :)).trans
      (plShiftFace_plShiftFace ⟨m + 2⟩ q (simplexFacet j) ⟨V, hj⟩).symm) _ _ ?_
  have h1 := congrArg Fin.val hj'
  have h2 := congrArg Fin.val hi'
  simp only [Fin.val_succAbove] at h1 h2
  simp only [Fin.val_cast, hbi, hbj]
  have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  split_ifs at * <;> omega

/-- The bottom case of the construction of `prismFace`: at `a = n + 1`, the image of `q` under
the end `x ↦ (x, 0)` has the property that defines `prismFace`. -/
private theorem isPrismFace_last {n : ℕ} (q : Quotient (plShiftSetoid E n))
    (ih : ∀ k < n, ∀ (q' : Quotient (plShiftSetoid E k)) (a' : Fin (k + 2)),
      IsPrismFace hE k q' a' (fun V _ b => prismFace hE ⟨⟨_⟩, plShiftFace q' V⟩ b)
        (prismFace hE ⟨⟨k⟩, q'⟩ a')) :
    IsPrismFace hE n q (Fin.last _) (fun V _ b => prismFace hE ⟨⟨_⟩, plShiftFace q V⟩ b)
      (plShiftMap (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 0))
        (fun _ _ => Prod.ext rfl rfl) q) := by
  refine ⟨fun x => ?_, fun _ => rfl, fun h => absurd h Fin.last_pos.ne', ?_⟩
  · obtain ⟨p, -, hp⟩ := exists_isPLMap_smul_out_plShiftMap
      (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E (0 : unitInterval)))
      (fun _ _ => Prod.ext rfl rfl) q
    rw [staircaseFace_last]
    exact orbitRel.Quotient.quotient_smul_eq.symm.trans (congrArg _ (hp x))
  · intro V hV j hVj b hb
    dsimp only
    -- A face `V` opposite to a vertex `j` has `n` vertices, one at least.
    have hb' : b = Fin.last _ := by
      refine Fin.ext ?_
      have : V.val.card = n := by rw [hVj]; simp
      have := V.prop.card_pos
      have := j.isLt
      rw [hb, Fin.val_last, Fin.val_last]
      split_ifs; omega
    rw [plShiftFace_plShiftMap,
      (ih _ (simplex_card_sub_one_lt hV) (plShiftFace q V) b).2.1 hb']

/-- The top case of the construction of `prismFace`: at `a = 0`, the image under the end
`x ↦ (x, 1)` of the class of the lift of the orbit map of `q` has the property that defines
`prismFace`. -/
private theorem isPrismFace_zero {n : ℕ} (q : Quotient (plShiftSetoid E n))
    (ih : ∀ k < n, ∀ (q' : Quotient (plShiftSetoid E k)) (a' : Fin (k + 2)),
      IsPrismFace hE k q' a' (fun V _ b => prismFace hE ⟨⟨_⟩, plShiftFace q' V⟩ b)
        (prismFace hE ⟨⟨k⟩, q'⟩ a')) :
    IsPrismFace hE n q 0 (fun V _ b => prismFace hE ⟨⟨_⟩, plShiftFace q V⟩ b)
      (plShiftMap (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 1))
        (fun _ _ => Prod.ext rfl rfl)
        (Quotient.mk _
          (simplicialLift hE n ((orbitRel.Quotient.mkContinuousMap Circle E).comp q.out)))) := by
  refine ⟨fun x => ?_, fun h => absurd h.symm Fin.last_pos.ne', fun _ => rfl, ?_⟩
  · obtain ⟨p, -, hp⟩ := exists_isPLMap_smul_out_plShiftMap
      (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E (1 : unitInterval)))
      (fun _ _ => Prod.ext rfl rfl)
      (Quotient.mk _
        (simplicialLift hE n ((orbitRel.Quotient.mkContinuousMap Circle E).comp q.out)))
    rw [staircaseFace_zero]
    refine orbitRel.Quotient.quotient_smul_eq.symm.trans ((congrArg _ (hp x)).trans ?_)
    exact orbitRel.Quotient.mk_prodMk_eq_of_mk_eq (fun _ => rfl)
      ((mk_apply_eq_of_plShiftSetoid_mk_eq_mk (Quotient.out_eq _) x).trans
        ((mk_simplicialLift_apply hE n _ x).trans
          (orbitRel.Quotient.mkContinuousMap_apply (q.out x))))
  · intro V hV j _ b hb
    dsimp only
    have hb' : b = 0 := Fin.ext (by rw [hb]; simp)
    rw [plShiftFace_plShiftMap, ← mk_simplicialLift_singularFace,
      (ih _ (simplex_card_sub_one_lt hV) (plShiftFace q V) b).2.2.1 hb', MFSet.singularFace_comp]
    -- The orbit maps of the face of `q.out` and of the representative of its class agree.
    congr 4
    refine ContinuousMap.ext fun y => ?_
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, orbitRel.Quotient.mkContinuousMap_apply,
      orbitRel.Quotient.mkContinuousMap_apply]
    exact (mk_apply_eq_of_plShiftSetoid_mk_eq_mk
      ((Quotient.out_eq _).trans (plShiftFace_eq_mk_out q V)) y).symm

/-- The interior case of the construction of `prismFace`: for `0 < a < n + 1`, some class has the
property that defines `prismFace`, a lift with the classes already chosen on the faces of `q`. -/
private theorem exists_isPrismFace_of_ne {n : ℕ} (q : Quotient (plShiftSetoid E n))
    (a : Fin (n + 2)) (hl : a ≠ Fin.last _) (ha0 : a ≠ 0)
    (ih : ∀ k < n, ∀ (q' : Quotient (plShiftSetoid E k)) (a' : Fin (k + 2)),
      IsPrismFace hE k q' a' (fun V _ b => prismFace hE ⟨⟨_⟩, plShiftFace q' V⟩ b)
        (prismFace hE ⟨⟨k⟩, q'⟩ a')) :
    ∃ c, IsPrismFace hE n q a (fun V _ b => prismFace hE ⟨⟨_⟩, plShiftFace q V⟩ b) c := by
  classical
  obtain _ | m := n
  · have := a.isLt
    have h0 : (a : ℕ) ≠ 0 := fun h => ha0 (Fin.ext h)
    have h1 : (a : ℕ) ≠ 1 := fun h => hl (Fin.ext h)
    omega
  have hcard (i : ULift.{0} (Fin (m + 2))) : (stdSimplexFacet i).val.card = m + 1 := by
    rw [coe_stdSimplexFacet]
    simp
  obtain ⟨G, hGf, hG⟩ := exists_plShiftFace_stdSimplexFacet_eq (hE.prod unitInterval)
    ((orbitRel.Quotient.mkContinuousMap Circle (E × unitInterval)).comp
      ((q.out.prodMap (ContinuousMap.id unitInterval)).comp (staircaseFace (m + 1) a)))
    (fun i => prismFace hE ⟨⟨_⟩, plShiftFace q (stdSimplexFacet i)⟩
      ⟨if (i.down : ℕ) < a then (a : ℕ) - 1 else a, by
        -- The dimension of the index is a projection of a pair, reduced here for `omega`.
        change _ < (stdSimplexFacet i).val.card - 1 + 2
        have := hcard i; have := a.isLt; have := i.down.isLt; split_ifs <;> omega⟩)
    (fun i y => mk_out_eq_singularFace q a (coe_stdSimplexFacet i) _ (by rfl) _
      (ih _ (simplex_card_sub_one_lt (stdSimplexFacet_ne_top i)) _ _).1 y)
    (fun ⟨i⟩ ⟨j⟩ hij V hi hj hV => by
      obtain _ | m := m
      · exact absurd hV V.prop.card_pos.ne'
      exact sigma_mk_plShiftFace_prismFace_eq hE ih q a (fun h => hij (congrArg _ h))
        (coe_stdSimplexFacet _) (coe_stdSimplexFacet _) _ (by rfl) _ (by rfl) V hi hj hV)
  refine ⟨Quotient.mk _ G, fun x => ?_, fun h => absurd h hl, fun h => absurd h ha0, ?_⟩
  · rw [mk_apply_eq_of_plShiftSetoid_mk_eq_mk (Quotient.out_eq _) x, hGf x,
      ContinuousMap.comp_apply, orbitRel.Quotient.mkContinuousMap_apply]
    rfl
  · intro V _ j hVj b hb
    obtain rfl : V = stdSimplexFacet ⟨j⟩ := Subtype.ext (hVj.trans (coe_stdSimplexFacet _).symm)
    rw [hG ⟨j⟩]
    refine sigma_mk_prismFace_congr hE (i := ⟨⟨_⟩, plShiftFace q (stdSimplexFacet ⟨j⟩)⟩) rfl _ _ ?_
    exact hb.symm

/-- The classes `prismFace hE i a` have the property that defines them: they lie over the faces
between the staircase simplices, are the images of the index under the ends of the prism at
`a = k + 1` and `a = 0`, and their faces of codimension one are the classes chosen at the faces
of the index. -/
private theorem isPrismFace_prismFace (n : ℕ) (q : Quotient (plShiftSetoid E n))
    (a : Fin (n + 2)) :
    IsPrismFace hE n q a (fun V _ b => prismFace hE ⟨⟨_⟩, plShiftFace q V⟩ b)
      (prismFace hE ⟨⟨n⟩, q⟩ a) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rw [prismFace]
  refine Classical.epsilon_spec (p := IsPrismFace hE n q a fun V _ b =>
    prismFace hE ⟨⟨_⟩, plShiftFace q V⟩ b) ?_
  by_cases hl : a = Fin.last _
  · subst hl
    exact ⟨_, isPrismFace_last hE q ih⟩
  by_cases ha0 : a = 0
  · subst ha0
    exact ⟨_, isPrismFace_zero hE q ih⟩
  exact exists_isPrismFace_of_ne hE q a hl ha0 ih

/-- **The classes `prismFace` lie over the faces between the staircase simplices.** The chosen
representative of `prismFace hE i a` lies, in the orbit space of `E × unitInterval`, over the
composite of `PLCell.staircaseFace k a` with `(x, t) ↦ [(g x, t)]`, where `g` is the chosen
representative of the class of `i = (k, q)`. -/
theorem mk_prismFace_out_apply (i : (simplicialPL hE).base.ι) (a : Fin (i.1.down + 2))
    (x : simplex.{0} i.1.down) :
    (Quotient.mk _ ((prismFace hE i a).out x) : orbitRel.Quotient Circle (E × unitInterval)) =
      Quotient.mk _ (Prod.map i.2.out id (staircaseFace i.1.down a x)) :=
  (isPrismFace_prismFace hE i.1.down i.2 a).1 x

/-- **The bottom of the prism.** The class of the last face between the staircase simplices over
`i = (k, q)` is the class of `x ↦ (g x, 0)` for `g` in `q`. -/
theorem prismFace_last (i : (simplicialPL hE).base.ι) :
    prismFace hE i (Fin.last _) =
      plShiftMap (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 0))
        (fun _ _ => Prod.ext rfl rfl) i.2 :=
  (isPrismFace_prismFace hE i.1.down i.2 _).2.1 rfl

/-- **The top of the prism.** The class of the `0`-th face between the staircase simplices over
`i = (k, q)` is the class of `x ↦ (G x, 1)`, where `G` is the lift `CircleMFSet.simplicialLift`
of the orbit map of the chosen representative of `q`. -/
theorem prismFace_zero (i : (simplicialPL hE).base.ι) :
    prismFace hE i 0 =
      plShiftMap (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 1))
        (fun _ _ => Prod.ext rfl rfl)
        (Quotient.mk _ (simplicialLift hE i.1.down
          ((orbitRel.Quotient.mkContinuousMap Circle E).comp i.2.out))) :=
  (isPrismFace_prismFace hE i.1.down i.2 _).2.2.1 rfl

/-- The class of the last face between the staircase simplices over an index `i` of
`CircleMFSet.simplicialPL hE`, as an index of the prism, is the image of `i` under the end
`CircleMFSet.prismι₀ hE`. -/
theorem sigma_mk_prismFace_last (i : (simplicialPL hE).base.ι) :
    (⟨i.1, prismFace hE i (Fin.last _)⟩ : (prism hE).base.ι) = (Hom.base (prismι₀ hE)).map i := by
  rw [prismFace_last, prismι₀_base_map]

/-- The class of the `0`-th face between the staircase simplices over an index `i = (k, q)` of
`CircleMFSet.simplicialPL hE`, as an index of the prism, is the image under the end
`CircleMFSet.prismι₁ hE` of the image under `CircleMFSet.simplicialToSimplicialPL hE` of the
orbit map of the chosen representative of `q`, a singular simplex of `E ⧸ Circle`. -/
theorem sigma_mk_prismFace_zero (i : (simplicialPL hE).base.ι) :
    (⟨i.1, prismFace hE i 0⟩ : (prism hE).base.ι) =
      (Hom.base (prismι₁ hE)).map ((Hom.base (simplicialToSimplicialPL hE)).map
        ⟨i.1, (orbitRel.Quotient.mkContinuousMap Circle E).comp i.2.out⟩) := by
  rw [prismFace_zero, simplicialToSimplicialPL_base, simplicialToSimplicialPLBase_map,
    prismι₁_base_map]

/-- **The faces of the classes `prismFace`.** For an index `(k + 1, q)` of
`CircleMFSet.simplicialPL hE` and a vertex `j`, the face opposite to `j` of the class of the
`a`-th face between the staircase simplices over `(k + 1, q)` is, as a pair with its dimension,
the class of the `Fin.predAbove j a`-th face between the staircase simplices over the face of
`(k + 1, q)` opposite to `j` (read through the cast along `card_simplexFacet_sub_one`), as for
the faces of `PLCell.staircaseFace` (`PLCell.singularFace_staircaseFace_simplexFacet`). -/
theorem sigma_mk_plShiftFace_prismFace {k : ℕ} (q : Quotient (plShiftSetoid E (k + 1)))
    (a : Fin (k + 3)) (j : Fin (k + 2)) :
    (⟨⟨_⟩, plShiftFace (prismFace hE ⟨⟨k + 1⟩, q⟩ a) (simplexFacet j)⟩ : (prism hE).base.ι) =
      ⟨⟨_⟩, prismFace hE ⟨⟨(simplexFacet j).val.card - 1⟩, plShiftFace q (simplexFacet j)⟩
        (Fin.cast (congrArg (· + 2) (card_simplexFacet_sub_one j).symm) (j.predAbove a))⟩ :=
  (isPrismFace_prismFace hE (k + 1) q a).2.2.2 _
    (by rw [simplexFacet_def]; exact stdSimplexFacet_ne_top _) j (coe_simplexFacet j) _
    (by rw [Fin.val_cast, Fin.val_predAbove])

end StaircaseFace

/-! ### The staircase simplices of the prism -/

section StaircaseSimplex

open MulAction PLCell

omit [ContinuousSMul Circle E] in
/-- A class whose dimension is `d` as a pair with its dimension is a class of dimension `d`. -/
private theorem exists_sigma_mk_eq {d : ℕ}
    (s : Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down))
    (h : s.1.down = d) :
    ∃ c : Quotient (plShiftSetoid (E × unitInterval) d),
      (⟨⟨d⟩, c⟩ : Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) = s := by
  obtain ⟨⟨m⟩, c⟩ := s
  subst h
  exact ⟨c, rfl⟩

/-- Equal classes, as pairs with their dimension, have equal faces opposite to vertices of equal
values. -/
private theorem sigma_mk_plShiftFace_eq_of_sigma_mk_eq {F : Type} [TopologicalSpace F]
    [MulAction Circle F] {d d' : ℕ} {c : Quotient (plShiftSetoid F d)}
    {c' : Quotient (plShiftSetoid F d')}
    (h : (⟨⟨d⟩, c⟩ : Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid F m.down)) = ⟨⟨d'⟩, c'⟩)
    {W : (simplex.{0} d).Idx} {W' : (simplex.{0} d').Idx} {w : Fin (d + 1)} {w' : Fin (d' + 1)}
    (hW : W.val = Finset.univ.erase ⟨w⟩) (hW' : W'.val = Finset.univ.erase ⟨w'⟩)
    (hw : (w : ℕ) = w') :
    (⟨⟨_⟩, plShiftFace c W⟩ : Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid F m.down)) =
      ⟨⟨_⟩, plShiftFace c' W'⟩ := by
  obtain rfl : d = d' := congrArg (fun s => s.1.down) h
  obtain rfl := eq_of_heq (Sigma.mk.inj h).2
  obtain rfl := Fin.ext hw
  obtain rfl := Subtype.ext (hW.trans hW'.symm)
  rfl

omit [ContinuousSMul Circle E] in
/-- The faces of the faces of a class `q` of dimension `m + 2` opposite to two distinct vertices
`a` and `a'` agree at the face opposite to both, as pairs with their dimension. -/
private theorem sigma_mk_plShiftFace_plShiftFace_simplexFacet_eq {m : ℕ}
    (q : Quotient (plShiftSetoid E (m + 2))) {a a' : Fin (m + 3)} {b b' : Fin (m + 2)}
    (hb : a.succAbove b = a') (hb' : a'.succAbove b' = a)
    {W : (simplex.{0} ((simplexFacet a).val.card - 1)).Idx}
    {W' : (simplex.{0} ((simplexFacet a').val.card - 1)).Idx}
    (hW : W.val = Finset.univ.erase ⟨Fin.cast (congrArg (· + 1)
      (card_simplexFacet_sub_one a).symm) b⟩)
    (hW' : W'.val = Finset.univ.erase ⟨Fin.cast (congrArg (· + 1)
      (card_simplexFacet_sub_one a').symm) b'⟩) :
    (⟨⟨_⟩, plShiftFace (plShiftFace q (simplexFacet a)) W⟩ : (simplicialPL hE).base.ι) =
      ⟨⟨_⟩, plShiftFace (plShiftFace q (simplexFacet a')) W'⟩ := by
  have hab : a ≠ a' := fun h => (Fin.succAbove_ne a b) (hb.trans h.symm)
  have hne : ((Finset.univ.erase (⟨a⟩ : ULift.{0} (Fin (m + 3)))).erase ⟨a'⟩).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.2
      ⟨fun h => hab (congrArg ULift.down h).symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  let V : (simplex.{0} (m + 2)).Idx := ⟨_, hne⟩
  have hi : V ≤ simplexFacet a := by
    rw [simplexFacet_def, le_stdSimplexFacet_iff]
    exact fun h => Finset.notMem_erase _ _ (Finset.mem_of_mem_erase h)
  have hi' : V ≤ simplexFacet a' := by
    rw [simplexFacet_def, le_stdSimplexFacet_iff]
    exact Finset.notMem_erase _ _
  obtain rfl : W = (simplexFaceIso (m + 2) (simplexFacet a)).idxIso ⟨V, hi⟩ :=
    Subtype.ext (hW.trans (coe_simplexFaceIso_simplexFacet_idxIso_apply_of_coe_eq a b ⟨V, hi⟩
      (by rw [hb])).symm)
  obtain rfl : W' = (simplexFaceIso (m + 2) (simplexFacet a')).idxIso ⟨V, hi'⟩ :=
    Subtype.ext (hW'.trans (coe_simplexFaceIso_simplexFacet_idxIso_apply_of_coe_eq a' b'
      ⟨V, hi'⟩ (by rw [hb']; exact Finset.erase_right_comm)).symm)
  exact (plShiftFace_plShiftFace ⟨m + 2⟩ q (simplexFacet a) ⟨V, hi⟩ :).trans
    (plShiftFace_plShiftFace ⟨m + 2⟩ q (simplexFacet a') ⟨V, hi'⟩).symm

/-- The property of a class `c` that defines `prismSimplex` at an index `(n, q)` and at `j`,
given the classes `f V _ b` already chosen at the proper faces `V` of `q`: `c` lies over the
`j`-th staircase simplex over `q`; its faces opposite to the vertices `j` and `j + 1` are the
classes `prismFace` of the faces between the staircase simplices there; and its face opposite to
any other vertex `v` is the class that `f` gives at the face of `q` opposite to `v` (for `v < j`)
or to `v - 1` (for `v > j + 1`), and at `j - 1` (for `v < j`) or `j` (for `v > j + 1`). -/
private abbrev IsPrismSimplex (n : ℕ) (q : Quotient (plShiftSetoid E n)) (j : Fin (n + 1))
    (f : ∀ V : (simplex.{0} n).Idx, V ≠ ⊤ → Fin (V.val.card - 1 + 1) →
      Quotient (plShiftSetoid (E × unitInterval) (V.val.card - 1 + 1)))
    (c : Quotient (plShiftSetoid (E × unitInterval) (n + 1))) : Prop :=
  (∀ x, (Quotient.mk _ (c.out x) : orbitRel.Quotient Circle (E × unitInterval)) =
      Quotient.mk _ (Prod.map q.out id (staircaseSimplex n j x))) ∧
    (∀ (V : (simplex.{0} (n + 1)).Idx) (v : Fin (n + 2)), V.val = Finset.univ.erase ⟨v⟩ →
      (v = j.castSucc ∨ v = j.succ) →
        (⟨⟨_⟩, plShiftFace c V⟩ :
            Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) =
          ⟨⟨n⟩, prismFace hE ⟨⟨n⟩, q⟩ v⟩) ∧
    ∀ (V : (simplex.{0} (n + 1)).Idx) (v : Fin (n + 2)), V.val = Finset.univ.erase ⟨v⟩ →
      v ≠ j.castSucc → v ≠ j.succ →
      ∀ (W : (simplex.{0} n).Idx) (hW : W ≠ ⊤) (w : Fin (n + 1)),
        W.val = Finset.univ.erase ⟨w⟩ →
        (w : ℕ) = (if (v : ℕ) < j then (v : ℕ) else (v : ℕ) - 1) →
        ∀ b : Fin (W.val.card - 1 + 1), (b : ℕ) = (if (v : ℕ) < j then (j : ℕ) - 1 else j) →
          (⟨⟨_⟩, plShiftFace c V⟩ :
              Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) =
            ⟨⟨_⟩, f W hW b⟩

/-- The **class of the `j`-th staircase simplex of the prism over an index `i = (k, q)` of
`CircleMFSet.simplicialPL hE`**, for `j : Fin (k + 1)`: a class of continuous maps from the
standard `(k + 1)`-simplex to `E × unitInterval` up to piecewise-linear shifts, that is an index
of `CircleMFSet.prism hE` of dimension `k + 1`, whose chosen representative lies over the
composite of `PLCell.staircaseSimplex k j` with `(x, t) ↦ [(g x, t)]`, `g` the chosen
representative of `q` (`CircleMFSet.mk_prismSimplex_out_apply`). Its faces opposite to the
vertices `j` and `j + 1` are the classes `CircleMFSet.prismFace hE i j` and
`CircleMFSet.prismFace hE i (j + 1)` (`CircleMFSet.sigma_mk_plShiftFace_prismSimplex_castSucc`,
`CircleMFSet.sigma_mk_plShiftFace_prismSimplex_succ`), and its other faces are the classes of
staircase simplices over the faces of `q`
(`CircleMFSet.sigma_mk_plShiftFace_prismSimplex_castSucc_of_lt`,
`CircleMFSet.sigma_mk_plShiftFace_prismSimplex_succ_of_lt`), as for the faces of
`PLCell.staircaseSimplex`.

The classes are chosen by strong induction on `k`, each with one application of
`CircleMFSet.exists_plShiftFace_stdSimplexFacet_eq`, given the classes already chosen on the
faces of `q`. They are chosen with `Classical.epsilon`, which needs some class: here that of the
composite of the staircase simplex with `g × id`. -/
def prismSimplex (i : (simplicialPL hE).base.ι) (j : Fin (i.1.down + 1)) :
    Quotient (plShiftSetoid (E × unitInterval) (i.1.down + 1)) :=
  haveI : Nonempty (Quotient (plShiftSetoid (E × unitInterval) (i.1.down + 1))) :=
    ⟨Quotient.mk _ ((i.2.out.prodMap (ContinuousMap.id unitInterval)).comp
      (staircaseSimplex i.1.down j))⟩
  Classical.epsilon <| IsPrismSimplex hE i.1.down i.2 j fun V _ b =>
    prismSimplex ⟨⟨V.val.card - 1⟩, plShiftFace i.2 V⟩ b
termination_by i.1.down
decreasing_by exact simplex_card_sub_one_lt ‹_›

/-- Classes `prismSimplex hE i j` at equal indices and at indices `j` with equal values are
equal, as pairs with their dimension. -/
private theorem sigma_mk_prismSimplex_congr {i i' : (simplicialPL hE).base.ι} (h : i = i')
    (j : Fin (i.1.down + 1)) (j' : Fin (i'.1.down + 1)) (hj : (j : ℕ) = j') :
    (⟨⟨_⟩, prismSimplex hE i j⟩ :
        Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) =
      ⟨⟨_⟩, prismSimplex hE i' j'⟩ := by
  subst h
  obtain rfl := Fin.ext hj
  rfl

/-- The classes at the facets of the `j`-th staircase simplex over a class `q` of dimension
`m + 1`, from which `prismSimplex` is built: at the vertices `j` and `j + 1`, the classes
`prismFace` there; at another vertex `v`, the class `prismSimplex` over the face of `q` opposite
to `v` or `v - 1`, at `j - 1` or `j`. -/
private def prismSimplexFacet {m : ℕ} (q : Quotient (plShiftSetoid E (m + 1))) (j : Fin (m + 2))
    (v : Fin (m + 3)) : Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down) :=
  if h : v = j.castSucc ∨ v = j.succ then ⟨⟨m + 1⟩, prismFace hE ⟨⟨m + 1⟩, q⟩ v⟩
  else ⟨⟨_⟩, prismSimplex hE
    ⟨⟨_⟩, plShiftFace q (simplexFacet (⟨if (v : ℕ) < j then v else v - 1, by
      have := v.isLt; split_ifs <;> omega⟩ : Fin (m + 2)))⟩
    ⟨if (v : ℕ) < j then j - 1 else j, by
      have := j.isLt; have := v.isLt
      -- The face has dimension `m`.
      change _ < (simplexFacet _).val.card - 1 + 1
      rw [card_simplexFacet_sub_one]
      have h1 : (v : ℕ) ≠ j := fun h' => h (.inl (Fin.ext h'))
      have h2 : (v : ℕ) ≠ j + 1 := fun h' => h (.inr (Fin.ext h'))
      split_ifs <;> omega⟩⟩

/-- The staircase simplices over standard simplices of equal dimensions `m = D`, at indices of
equal values, agree through the casts `eqToHom`. -/
private theorem staircaseSimplex_eqToHom_apply {m D : ℕ} (h : m = D) (b : Fin (D + 1))
    (b' : Fin (m + 1)) (hb : (b : ℕ) = b') (y : simplex.{0} (m + 1)) :
    staircaseSimplex D b (eqToHom (congrArg (fun d => simplex.{0} (d + 1)) h) y) =
      Prod.map (eqToHom (congrArg simplex.{0} h)) id (staircaseSimplex m b' y) := by
  subst h
  obtain rfl := Fin.ext hb
  rw [eqToHom_refl, eqToHom_refl]
  exact Prod.ext (by simp) (by simp)

/-- The first property of `prismSimplex` at the facets opposite to `j` and `j + 1`: the classes
`prismFace` there lie over the faces of the map of the `j`-th staircase simplex. -/
private theorem mk_prismFace_out_eq_singularFace {n : ℕ} (q : Quotient (plShiftSetoid E n))
    (j : Fin (n + 1)) (v : Fin (n + 2)) (hv : v = j.castSucc ∨ v = j.succ) (x : simplex.{0} n) :
    (Quotient.mk _ ((prismFace hE ⟨⟨n⟩, q⟩ v).out x) :
        orbitRel.Quotient Circle (E × unitInterval)) =
      MFSet.singularFace ((orbitRel.Quotient.mkContinuousMap Circle (E × unitInterval)).comp
        ((q.out.prodMap (ContinuousMap.id unitInterval)).comp (staircaseSimplex n j)))
        (simplexFacet v) (eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one v).symm) x) := by
  have h : MFSet.singularFace (staircaseSimplex n j) (simplexFacet v)
      (eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one v).symm) x) =
        staircaseFace n v x := by
    rcases hv with rfl | rfl
    · exact singularFace_staircaseSimplex_simplexFacet_castSucc_self j x
    · exact singularFace_staircaseSimplex_simplexFacet_succ_self j x
  rw [mk_prismFace_out_apply, MFSet.singularFace_comp, MFSet.singularFace_comp,
    ContinuousMap.comp_apply, ContinuousMap.comp_apply, h,
    orbitRel.Quotient.mkContinuousMap_apply]
  rfl

omit [ContinuousSMul Circle E] in
/-- The first property of `prismSimplex` at the other facets: a class over the staircase simplex
at `b` over the face of `q` opposite to `w` lies over the face opposite to `v` of the map of the
`j`-th staircase simplex over `q`, where `w = v` and `b = j - 1` for `v < j`, and `w = v - 1` and
`b = j` for `v > j + 1`. -/
private theorem mk_out_eq_singularFace_staircaseSimplex {m : ℕ}
    (q : Quotient (plShiftSetoid E (m + 1))) (j : Fin (m + 2)) (v : Fin (m + 3))
    (hvj : (v : ℕ) ≠ j) (hvj' : (v : ℕ) ≠ j + 1) (w : Fin (m + 2))
    (hw : (w : ℕ) = if (v : ℕ) < j then (v : ℕ) else (v : ℕ) - 1)
    (b : Fin ((simplexFacet w).val.card - 1 + 1))
    (hb : (b : ℕ) = if (v : ℕ) < j then (j : ℕ) - 1 else j)
    (c : Quotient (plShiftSetoid (E × unitInterval) ((simplexFacet w).val.card - 1 + 1)))
    (hc : ∀ x, (Quotient.mk _ (c.out x) : orbitRel.Quotient Circle (E × unitInterval)) =
      Quotient.mk _ (Prod.map (plShiftFace q (simplexFacet w)).out id
        (staircaseSimplex _ b x)))
    (y : simplex.{0} (m + 1)) :
    (Quotient.mk _ (c.out (eqToHom (congrArg (fun d => simplex.{0} (d + 1))
        (card_simplexFacet_sub_one w).symm) y)) : orbitRel.Quotient Circle (E × unitInterval)) =
      MFSet.singularFace ((orbitRel.Quotient.mkContinuousMap Circle (E × unitInterval)).comp
        ((q.out.prodMap (ContinuousMap.id unitInterval)).comp (staircaseSimplex (m + 1) j)))
        (simplexFacet v)
        (eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one v).symm) y) := by
  -- The face of the staircase simplex, by the two face identities of `Cell/Simplex/Staircase`.
  have h : ∃ b' : Fin (m + 1), (b' : ℕ) = b ∧
      MFSet.singularFace (staircaseSimplex (m + 1) j) (simplexFacet v)
        (eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one v).symm) y) =
      Prod.map (fun y => MFSet.singularFace (ContinuousMap.id (simplex.{0} (m + 1)))
          (simplexFacet w) (eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one w).symm) y))
        id (staircaseSimplex m b' y) := by
    by_cases hlt : (v : ℕ) < j
    · obtain rfl : v = w.castSucc := Fin.ext (by rw [Fin.val_castSucc, hw, ite_eq_left hlt])
      have hwj : w < j := by rw [Fin.lt_def]; simpa using hlt
      refine ⟨j.pred (Fin.ne_zero_of_lt hwj), ?_,
        singularFace_staircaseSimplex_simplexFacet_castSucc_of_lt hwj y⟩
      rw [hb, ite_eq_left hlt, Fin.val_pred]
    · have hjv : (j : ℕ) + 1 < v := by omega
      obtain rfl : v = w.succ := Fin.ext (by rw [Fin.val_succ, hw, ite_eq_right hlt]; omega)
      obtain ⟨j', rfl⟩ : ∃ j' : Fin (m + 1), j'.castSucc = j :=
        ⟨⟨j, by have := w.isLt; simp only [Fin.val_succ] at hjv; omega⟩, rfl⟩
      refine ⟨j', by rw [hb, ite_eq_right hlt]; rfl,
        singularFace_staircaseSimplex_castSucc_simplexFacet_succ_of_castSucc_lt ?_ y⟩
      rw [Fin.lt_def]
      simp only [Fin.val_succ, Fin.val_castSucc] at hjv ⊢
      omega
  obtain ⟨b', hb', h⟩ := h
  rw [hc, staircaseSimplex_eqToHom_apply (card_simplexFacet_sub_one w).symm b b' hb'.symm,
    MFSet.singularFace_comp,
    MFSet.singularFace_comp, ContinuousMap.comp_apply, ContinuousMap.comp_apply, h,
    orbitRel.Quotient.mkContinuousMap_apply]
  refine orbitRel.Quotient.mk_prodMk_eq_of_mk_eq (fun _ => rfl) ?_
  rw [mk_apply_eq_of_plShiftSetoid_mk_eq_mk
    ((Quotient.out_eq _).trans (plShiftFace_eq_mk_out q _))]
  simp only [MFSet.singularFace_apply, ContinuousMap.id_apply]

/-- At the vertices `j` and `j + 1`, `prismSimplexFacet` is the class `prismFace` there. -/
private theorem prismSimplexFacet_of_mem {m : ℕ} (q : Quotient (plShiftSetoid E (m + 1)))
    (j : Fin (m + 2)) {v : Fin (m + 3)} (h : v = j.castSucc ∨ v = j.succ) :
    prismSimplexFacet hE q j v = ⟨⟨m + 1⟩, prismFace hE ⟨⟨m + 1⟩, q⟩ v⟩ :=
  dite_eq_left h

/-- At a vertex `v` other than `j` and `j + 1`, `prismSimplexFacet` is a class `prismSimplex`
over a face of `q`, at any face `W` of `q` opposite to `v` (for `v < j`) or `v - 1`, and at any
index of value `j - 1` (for `v < j`) or `j`. -/
private theorem prismSimplexFacet_of_not_mem {m : ℕ} (q : Quotient (plShiftSetoid E (m + 1)))
    (j : Fin (m + 2)) {v : Fin (m + 3)} (h : ¬(v = j.castSucc ∨ v = j.succ))
    {W : (simplex.{0} (m + 1)).Idx} {w : Fin (m + 2)} (hW : W.val = Finset.univ.erase ⟨w⟩)
    (hw : (w : ℕ) = if (v : ℕ) < j then (v : ℕ) else (v : ℕ) - 1)
    (b : Fin (W.val.card - 1 + 1)) (hb : (b : ℕ) = if (v : ℕ) < j then (j : ℕ) - 1 else j) :
    prismSimplexFacet hE q j v = ⟨⟨_⟩, prismSimplex hE ⟨⟨_⟩, plShiftFace q W⟩ b⟩ := by
  rw [prismSimplexFacet, dite_eq_right h]
  obtain rfl : W = simplexFacet w := Subtype.ext (hW.trans (coe_simplexFacet w).symm)
  refine sigma_mk_prismSimplex_congr hE ?_ _ _ ?_
  · exact congrArg (fun w : Fin (m + 2) =>
      (⟨⟨_⟩, plShiftFace q (simplexFacet w)⟩ : (simplicialPL hE).base.ι))
      (Fin.ext (by exact hw.symm))
  · exact hb.symm

/-- The dimension of `prismSimplexFacet` is that of the facets of the standard
`(m + 2)`-simplex. -/
private theorem prismSimplexFacet_fst {m : ℕ} (q : Quotient (plShiftSetoid E (m + 1)))
    (j : Fin (m + 2)) (v : Fin (m + 3)) :
    (prismSimplexFacet hE q j v).1.down = (simplexFacet v).val.card - 1 := by
  rw [card_simplexFacet_sub_one, prismSimplexFacet]
  by_cases h : v = j.castSucc ∨ v = j.succ
  · rw [dite_eq_left h]
  · rw [dite_eq_right h]
    exact congrArg (· + 1) (card_simplexFacet_sub_one _)
/-- The first property of `prismSimplex` at the facets opposite to `j` and `j + 1`, for a class
`c'` at the face `V` opposite to `v` of the standard `(n + 1)`-simplex that is
`prismFace hE (n, q) v` as a pair with its dimension. -/
private theorem mk_out_eq_singularFace_of_sigma_mk_eq_prismFace {n : ℕ}
    (q : Quotient (plShiftSetoid E n)) (j : Fin (n + 1)) (v : Fin (n + 2))
    (hv : v = j.castSucc ∨ v = j.succ) {V : (simplex.{0} (n + 1)).Idx} (hV : V = simplexFacet v)
    (c' : Quotient (plShiftSetoid (E × unitInterval) (V.val.card - 1)))
    (hc' : (⟨⟨_⟩, c'⟩ : Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) =
      ⟨⟨n⟩, prismFace hE ⟨⟨n⟩, q⟩ v⟩)
    (y : simplex.{0} (V.val.card - 1)) :
    (Quotient.mk _ (c'.out y) : orbitRel.Quotient Circle (E × unitInterval)) =
      MFSet.singularFace ((orbitRel.Quotient.mkContinuousMap Circle (E × unitInterval)).comp
        ((q.out.prodMap (ContinuousMap.id unitInterval)).comp (staircaseSimplex n j))) V y := by
  subst hV
  rw [← out_eqToHom_of_sigma_mk_eq hc' (card_simplexFacet_sub_one v) y]
  have := mk_prismFace_out_eq_singularFace hE q j v hv
    (eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one v)) y)
  simp only [eqToHom_eqToHom_apply, eqToHom_refl, CategoryTheory.id_apply] at this
  exact this

/-- The first property of `prismSimplex` at its facets: a class `c'` at the face `V` opposite to
`v` of the standard `(m + 2)`-simplex that is `prismSimplexFacet hE q j v`, as a pair with its
dimension, lies over the face at `V` of the map of the `j`-th staircase simplex over `q`. -/
private theorem mk_out_eq_singularFace_of_sigma_mk_eq {m : ℕ}
    (q : Quotient (plShiftSetoid E (m + 1))) (j : Fin (m + 2))
    (ih : ∀ k < m + 1, ∀ (q' : Quotient (plShiftSetoid E k)) (j' : Fin (k + 1)),
      IsPrismSimplex hE k q' j' (fun V _ b => prismSimplex hE ⟨⟨_⟩, plShiftFace q' V⟩ b)
        (prismSimplex hE ⟨⟨k⟩, q'⟩ j'))
    (v : Fin (m + 3)) {V : (simplex.{0} (m + 2)).Idx} (hV : V = simplexFacet v)
    (c' : Quotient (plShiftSetoid (E × unitInterval) (V.val.card - 1)))
    (hc' : (⟨⟨_⟩, c'⟩ : Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) =
      prismSimplexFacet hE q j v)
    (y : simplex.{0} (V.val.card - 1)) :
    (Quotient.mk _ (c'.out y) : orbitRel.Quotient Circle (E × unitInterval)) =
      MFSet.singularFace ((orbitRel.Quotient.mkContinuousMap Circle (E × unitInterval)).comp
        ((q.out.prodMap (ContinuousMap.id unitInterval)).comp (staircaseSimplex (m + 1) j)))
        V y := by
  subst hV
  by_cases hv : v = j.castSucc ∨ v = j.succ
  · exact mk_out_eq_singularFace_of_sigma_mk_eq_prismFace hE q j v hv rfl c'
      (hc'.trans (prismSimplexFacet_of_mem hE q j hv)) y
  · have hvj : (v : ℕ) ≠ j := fun h => hv (.inl (Fin.ext h))
    have hvj' : (v : ℕ) ≠ j + 1 := fun h => hv (.inr (Fin.ext h))
    let w : Fin (m + 2) := ⟨if (v : ℕ) < j then v else v - 1, by
      have := v.isLt; split_ifs <;> omega⟩
    let b : Fin ((simplexFacet w).val.card - 1 + 1) :=
      ⟨if (v : ℕ) < j then (j : ℕ) - 1 else j, by
        rw [card_simplexFacet_sub_one]; have := j.isLt; have := v.isLt
        split_ifs <;> omega⟩
    have h := hc'.trans (prismSimplexFacet_of_not_mem hE q j hv (coe_simplexFacet w) rfl b rfl)
    have hd : (simplexFacet v).val.card - 1 = (simplexFacet w).val.card - 1 + 1 := by
      rw [card_simplexFacet_sub_one, card_simplexFacet_sub_one]
    rw [← out_eqToHom_of_sigma_mk_eq h hd y]
    have := mk_out_eq_singularFace_staircaseSimplex q j v hvj hvj' w rfl b rfl _
      (ih _ (by rw [card_simplexFacet_sub_one]; omega) _ b).1
      (eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one v)) y)
    simp only [eqToHom_eqToHom_apply, eqToHom_refl, CategoryTheory.id_apply] at this
    exact this

/-- The hypothesis of `CircleMFSet.exists_plShiftFace_stdSimplexFacet_eq` for the facets
`prismSimplexFacet` opposite to `v` and to `u`, at the common face, when `v` and `u` are both
among `j` and `j + 1`. Here `u` is the vertex `u'` of the facet opposite to `v`, and `v` the
vertex `v'` of the facet opposite to `u`. -/
private theorem sigma_mk_plShiftFace_prismSimplexFacet_eq_of_mem_of_mem {m : ℕ}
    (q : Quotient (plShiftSetoid E (m + 1))) (j : Fin (m + 2)) {v u : Fin (m + 3)}
    (hv : v = j.castSucc ∨ v = j.succ) (hu : u = j.castSucc ∨ u = j.succ)
    {u' v' : Fin (m + 2)} (hu' : v.succAbove u' = u) (hv' : u.succAbove v' = v) {dv du : ℕ}
    {cv : Quotient (plShiftSetoid (E × unitInterval) dv)}
    {cu : Quotient (plShiftSetoid (E × unitInterval) du)}
    (hcv : (⟨⟨dv⟩, cv⟩ : Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) =
      prismSimplexFacet hE q j v)
    (hcu : (⟨⟨du⟩, cu⟩ : Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) =
      prismSimplexFacet hE q j u)
    {Wv : (simplex.{0} dv).Idx} {Wu : (simplex.{0} du).Idx} {wv : Fin (dv + 1)}
    {wu : Fin (du + 1)} (hWv : Wv.val = Finset.univ.erase ⟨wv⟩) (hwv : (wv : ℕ) = u')
    (hWu : Wu.val = Finset.univ.erase ⟨wu⟩) (hwu : (wu : ℕ) = v') :
    (⟨⟨_⟩, plShiftFace cv Wv⟩ :
        Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) =
      ⟨⟨_⟩, plShiftFace cu Wu⟩ := by
  have h1 := congrArg Fin.val hu'
  have h2 := congrArg Fin.val hv'
  have hvu : (v : ℕ) ≠ u := fun h => Fin.succAbove_ne v u' (hu'.trans (Fin.ext h).symm)
  have hv0 : (v : ℕ) = j ∨ (v : ℕ) = j + 1 := by rcases hv with rfl | rfl <;> simp
  have hu0 : (u : ℕ) = j ∨ (u : ℕ) = j + 1 := by rcases hu with rfl | rfl <;> simp
  simp only [Fin.val_succAbove] at h1 h2
  have huv : u' = v' := Fin.ext (by split_ifs at h1 h2 <;> omega)
  refine ((sigma_mk_plShiftFace_eq_of_sigma_mk_eq (hcv.trans (prismSimplexFacet_of_mem hE q j hv))
    hWv (coe_simplexFacet u') hwv).trans (sigma_mk_plShiftFace_prismFace hE q v u')).trans
    (Eq.trans ?_ ((sigma_mk_plShiftFace_eq_of_sigma_mk_eq
      (hcu.trans (prismSimplexFacet_of_mem hE q j hu))
      hWu (coe_simplexFacet v') hwu).trans (sigma_mk_plShiftFace_prismFace hE q u v')).symm)
  subst huv
  refine sigma_mk_prismFace_congr hE (i := ⟨⟨_⟩, plShiftFace q (simplexFacet u')⟩) rfl _ _ ?_
  simp only [Fin.val_cast, Fin.val_predAbove]
  split_ifs at * <;> omega

/-- The hypothesis of `CircleMFSet.exists_plShiftFace_stdSimplexFacet_eq` for the facets
`prismSimplexFacet` opposite to `v` and to `u`, at the common face, when `v` is `j` or `j + 1`
and `u` is not. -/
private theorem sigma_mk_plShiftFace_prismSimplexFacet_eq_of_mem_of_not_mem {m : ℕ}
    (q : Quotient (plShiftSetoid E (m + 1))) (j : Fin (m + 2))
    (ih : ∀ k < m + 1, ∀ (q' : Quotient (plShiftSetoid E k)) (j' : Fin (k + 1)),
      IsPrismSimplex hE k q' j' (fun V _ b => prismSimplex hE ⟨⟨_⟩, plShiftFace q' V⟩ b)
        (prismSimplex hE ⟨⟨k⟩, q'⟩ j'))
    {v u : Fin (m + 3)}
    (hv : v = j.castSucc ∨ v = j.succ) (hu : ¬(u = j.castSucc ∨ u = j.succ))
    {u' v' : Fin (m + 2)} (hu' : v.succAbove u' = u) (hv' : u.succAbove v' = v) {dv du : ℕ}
    {cv : Quotient (plShiftSetoid (E × unitInterval) dv)}
    {cu : Quotient (plShiftSetoid (E × unitInterval) du)}
    (hcv : (⟨⟨dv⟩, cv⟩ : Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) =
      prismSimplexFacet hE q j v)
    (hcu : (⟨⟨du⟩, cu⟩ : Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) =
      prismSimplexFacet hE q j u)
    {Wv : (simplex.{0} dv).Idx} {Wu : (simplex.{0} du).Idx} {wv : Fin (dv + 1)}
    {wu : Fin (du + 1)} (hWv : Wv.val = Finset.univ.erase ⟨wv⟩) (hwv : (wv : ℕ) = u')
    (hWu : Wu.val = Finset.univ.erase ⟨wu⟩) (hwu : (wu : ℕ) = v') :
    (⟨⟨_⟩, plShiftFace cv Wv⟩ :
        Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) =
      ⟨⟨_⟩, plShiftFace cu Wu⟩ := by
  have h1 := congrArg Fin.val hu'
  have h2 := congrArg Fin.val hv'
  have hvu : (v : ℕ) ≠ u := fun h => Fin.succAbove_ne v u' (hu'.trans (Fin.ext h).symm)
  have hu1 : (u : ℕ) ≠ j := fun h => hu (.inl (Fin.ext h))
  have hu2 : (u : ℕ) ≠ j + 1 := fun h => hu (.inr (Fin.ext h))
  simp only [Fin.val_succAbove] at h1 h2
  have hv0 : (v : ℕ) = j ∨ (v : ℕ) = j + 1 := by
    rcases hv with rfl | rfl <;> simp
  -- The facet opposite to `u` is the staircase simplex at `b` over the face of `q` opposite to
  -- `w`.
  let w : Fin (m + 2) := ⟨if (u : ℕ) < j then u else u - 1, by
    have := u.isLt; split_ifs <;> omega⟩
  let b : Fin ((simplexFacet w).val.card - 1 + 1) :=
    ⟨if (u : ℕ) < j then (j : ℕ) - 1 else j, by
      rw [card_simplexFacet_sub_one]; have := j.isLt; have := u.isLt
      split_ifs <;> omega⟩
  have hk : (simplexFacet w).val.card - 1 < m + 1 := by rw [card_simplexFacet_sub_one]; omega
  let v'' : Fin ((simplexFacet w).val.card - 1 + 2) := ⟨v', by
    rw [card_simplexFacet_sub_one]; exact v'.isLt⟩
  have hv'' : v'' = b.castSucc ∨ v'' = b.succ := by
    clear hv hcv hcu
    simp only [v'', b, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs at h1 h2 ⊢ <;> omega
  have huw : u' = w := Fin.ext (by simp only [w]; split_ifs at h1 h2 ⊢ <;> omega)
  refine ((sigma_mk_plShiftFace_eq_of_sigma_mk_eq (hcv.trans (prismSimplexFacet_of_mem hE q j hv))
    hWv (coe_simplexFacet u') hwv).trans (sigma_mk_plShiftFace_prismFace hE q v u')).trans
    (Eq.trans ?_ ((sigma_mk_plShiftFace_eq_of_sigma_mk_eq
      (hcu.trans (prismSimplexFacet_of_not_mem hE q j hu (coe_simplexFacet w) rfl b rfl))
      hWu (coe_simplexFacet v'') hwu).trans
      ((ih _ hk _ b).2.1 _ v'' (coe_simplexFacet v'') hv'')).symm)
  clear_value w
  subst huw
  refine sigma_mk_prismFace_congr hE (i := ⟨⟨_⟩, plShiftFace q (simplexFacet u')⟩) rfl _ _ ?_
  simp only [Fin.val_cast, Fin.val_predAbove, v'']
  split_ifs at h1 h2 ⊢ <;> omega

omit [ContinuousSMul Circle E] in
/-- A standard simplex of positive dimension has a proper face opposite to each vertex. -/
private theorem exists_ne_top_coe_eq_erase {D : ℕ} (hD : 1 ≤ D) (i : Fin (D + 1)) :
    ∃ W : (simplex.{0} D).Idx, W ≠ ⊤ ∧ W.val = Finset.univ.erase ⟨i⟩ := by
  obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
  exact ⟨simplexFacet i, by rw [simplexFacet_def]; exact stdSimplexFacet_ne_top _,
    coe_simplexFacet i⟩

/-- The hypothesis of `CircleMFSet.exists_plShiftFace_stdSimplexFacet_eq` for the facets
`prismSimplexFacet` opposite to `v` and to `u`, at the common face, when neither `v` nor `u` is
`j` or `j + 1`: both faces are classes `prismSimplex` over the face of `q` opposite to two
vertices. -/
private theorem sigma_mk_plShiftFace_prismSimplexFacet_eq_of_not_mem_of_not_mem {m : ℕ}
    (q : Quotient (plShiftSetoid E (m + 1))) (j : Fin (m + 2))
    (ih : ∀ k < m + 1, ∀ (q' : Quotient (plShiftSetoid E k)) (j' : Fin (k + 1)),
      IsPrismSimplex hE k q' j' (fun V _ b => prismSimplex hE ⟨⟨_⟩, plShiftFace q' V⟩ b)
        (prismSimplex hE ⟨⟨k⟩, q'⟩ j'))
    {v u : Fin (m + 3)}
    (hv : ¬(v = j.castSucc ∨ v = j.succ)) (hu : ¬(u = j.castSucc ∨ u = j.succ))
    {u' v' : Fin (m + 2)} (hu' : v.succAbove u' = u) (hv' : u.succAbove v' = v) {dv du : ℕ}
    {cv : Quotient (plShiftSetoid (E × unitInterval) dv)}
    {cu : Quotient (plShiftSetoid (E × unitInterval) du)}
    (hcv : (⟨⟨dv⟩, cv⟩ : Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) =
      prismSimplexFacet hE q j v)
    (hcu : (⟨⟨du⟩, cu⟩ : Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) =
      prismSimplexFacet hE q j u)
    {Wv : (simplex.{0} dv).Idx} {Wu : (simplex.{0} du).Idx} {wv : Fin (dv + 1)}
    {wu : Fin (du + 1)} (hWv : Wv.val = Finset.univ.erase ⟨wv⟩) (hwv : (wv : ℕ) = u')
    (hWu : Wu.val = Finset.univ.erase ⟨wu⟩) (hwu : (wu : ℕ) = v') :
    (⟨⟨_⟩, plShiftFace cv Wv⟩ :
        Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) =
      ⟨⟨_⟩, plShiftFace cu Wu⟩ := by
  have h1 := congrArg Fin.val hu'
  have h2 := congrArg Fin.val hv'
  have hvu : (v : ℕ) ≠ u := fun h => Fin.succAbove_ne v u' (hu'.trans (Fin.ext h).symm)
  have hv1 : (v : ℕ) ≠ j := fun h => hv (.inl (Fin.ext h))
  have hv2 : (v : ℕ) ≠ j + 1 := fun h => hv (.inr (Fin.ext h))
  have hu1 : (u : ℕ) ≠ j := fun h => hu (.inl (Fin.ext h))
  have hu2 : (u : ℕ) ≠ j + 1 := fun h => hu (.inr (Fin.ext h))
  simp only [Fin.val_succAbove] at h1 h2
  -- Two vertices other than `j` and `j + 1` need a base of dimension two at least.
  obtain _ | m := m
  · have := v.isLt; have := u.isLt; have := j.isLt; omega
  -- The facets opposite to `v` and `u` are staircase simplices over faces of `q`.
  let av : Fin (m + 3) := ⟨if (v : ℕ) < j then v else v - 1, by
    have := v.isLt; split_ifs <;> omega⟩
  let au : Fin (m + 3) := ⟨if (u : ℕ) < j then u else u - 1, by
    have := u.isLt; split_ifs <;> omega⟩
  let bv : Fin ((simplexFacet av).val.card - 1 + 1) :=
    ⟨if (v : ℕ) < j then (j : ℕ) - 1 else j, by
      rw [card_simplexFacet_sub_one]; have := j.isLt; have := v.isLt
      split_ifs <;> omega⟩
  let bu : Fin ((simplexFacet au).val.card - 1 + 1) :=
    ⟨if (u : ℕ) < j then (j : ℕ) - 1 else j, by
      rw [card_simplexFacet_sub_one]; have := j.isLt; have := u.isLt
      split_ifs <;> omega⟩
  have hkv : (simplexFacet av).val.card - 1 < m + 2 := by rw [card_simplexFacet_sub_one]; omega
  have hku : (simplexFacet au).val.card - 1 < m + 2 := by rw [card_simplexFacet_sub_one]; omega
  -- The vertices `u` and `v` in the facets opposite to `v` and `u`.
  let u'' : Fin ((simplexFacet av).val.card - 1 + 2) := ⟨u', by
    rw [card_simplexFacet_sub_one]; exact u'.isLt⟩
  let v'' : Fin ((simplexFacet au).val.card - 1 + 2) := ⟨v', by
    rw [card_simplexFacet_sub_one]; exact v'.isLt⟩
  have hu''1 : u'' ≠ bv.castSucc := by
    simp only [u'', bv, ne_eq, Fin.ext_iff, Fin.val_castSucc]
    clear * - h1 h2 hv1 hv2 hu1 hu2
    split_ifs at h1 h2 ⊢ <;> omega
  have hu''2 : u'' ≠ bv.succ := by
    simp only [u'', bv, ne_eq, Fin.ext_iff, Fin.val_succ]
    clear * - h1 h2 hv1 hv2 hu1 hu2
    split_ifs at h1 h2 ⊢ <;> omega
  have hv''1 : v'' ≠ bu.castSucc := by
    simp only [v'', bu, ne_eq, Fin.ext_iff, Fin.val_castSucc]
    clear * - h1 h2 hv1 hv2 hu1 hu2
    split_ifs at h1 h2 ⊢ <;> omega
  have hv''2 : v'' ≠ bu.succ := by
    simp only [v'', bu, ne_eq, Fin.ext_iff, Fin.val_succ]
    clear * - h1 h2 hv1 hv2 hu1 hu2
    split_ifs at h1 h2 ⊢ <;> omega
  -- The vertices of the faces of `q` opposite to `av` and `au` that the common face omits.
  let iv : Fin (m + 2) := ⟨if (u' : ℕ) < bv then u' else u' - 1, by
    have := u'.isLt; split_ifs <;> omega⟩
  let iu : Fin (m + 2) := ⟨if (v' : ℕ) < bu then v' else v' - 1, by
    have := v'.isLt; split_ifs <;> omega⟩
  obtain ⟨Wv', hWv't, hWv'⟩ := exists_ne_top_coe_eq_erase
    (by rw [card_simplexFacet_sub_one]; omega)
    (Fin.cast (congrArg (· + 1) (card_simplexFacet_sub_one av).symm) iv)
  obtain ⟨Wu', hWu't, hWu'⟩ := exists_ne_top_coe_eq_erase
    (by rw [card_simplexFacet_sub_one]; omega)
    (Fin.cast (congrArg (· + 1) (card_simplexFacet_sub_one au).symm) iu)
  have hcardv : Wv'.val.card - 1 = m := by
    rw [hWv', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_ulift,
      Fintype.card_fin, card_simplexFacet_sub_one]
    omega
  have hcardu : Wu'.val.card - 1 = m := by
    rw [hWu', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_ulift,
      Fintype.card_fin, card_simplexFacet_sub_one]
    omega
  let bv' : Fin (Wv'.val.card - 1 + 1) := ⟨if (u' : ℕ) < bv then (bv : ℕ) - 1 else bv, by
    rw [hcardv]; have hjl := j.isLt; have hvl := v.isLt; have hul := u'.isLt
    simp only [u'', bv, ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hu''1 hu''2 ⊢
    clear * - hu''1 hu''2 hjl hvl hul hv1 hv2
    split_ifs at hu''1 hu''2 ⊢ <;> omega⟩
  let bu' : Fin (Wu'.val.card - 1 + 1) := ⟨if (v' : ℕ) < bu then (bu : ℕ) - 1 else bu, by
    rw [hcardu]; have hjl := j.isLt; have hul := u.isLt; have hvl := v'.isLt
    simp only [v'', bu, ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hv''1 hv''2 ⊢
    clear * - hv''1 hv''2 hjl hvl hul hu1 hu2
    split_ifs at hv''1 hv''2 ⊢ <;> omega⟩
  refine ((sigma_mk_plShiftFace_eq_of_sigma_mk_eq
      (hcv.trans (prismSimplexFacet_of_not_mem hE q j hv (coe_simplexFacet av) rfl bv rfl))
      hWv (coe_simplexFacet u'') hwv).trans
      ((ih _ hkv _ bv).2.2 _ u'' (coe_simplexFacet u'') hu''1 hu''2 Wv' hWv't _ hWv' rfl bv'
        rfl)).trans
    (Eq.trans ?_ ((sigma_mk_plShiftFace_eq_of_sigma_mk_eq
      (hcu.trans (prismSimplexFacet_of_not_mem hE q j hu (coe_simplexFacet au) rfl bu rfl))
      hWu (coe_simplexFacet v'') hwu).trans
      ((ih _ hku _ bu).2.2 _ v'' (coe_simplexFacet v'') hv''1 hv''2 Wu' hWu't _ hWu' rfl bu'
        rfl)).symm)
  refine sigma_mk_prismSimplex_congr hE
    (sigma_mk_plShiftFace_plShiftFace_simplexFacet_eq q (b := iv) (b' := iu) ?_ ?_ hWv' hWu')
    _ _ ?_
  · refine Fin.ext ?_
    simp only [Fin.val_succAbove, av, au, iv, bv]
    clear * - h1 h2 hv1 hv2 hu1 hu2
    split_ifs at h1 h2 ⊢ <;> omega
  · refine Fin.ext ?_
    simp only [Fin.val_succAbove, av, au, iu, bu]
    clear * - h1 h2 hv1 hv2 hu1 hu2
    split_ifs at h1 h2 ⊢ <;> omega
  · simp only [bv', bu', bv, bu]
    clear * - h1 h2 hv1 hv2 hu1 hu2
    split_ifs at h1 h2 ⊢ <;> omega

/-- The hypothesis of `CircleMFSet.exists_plShiftFace_stdSimplexFacet_eq` for the classes
`prismSimplexFacet` on the facets: the classes at the facets opposite to `v` and `u` of the
standard `(m + 2)`-simplex have the same face at the common face `V` of codimension two. -/
private theorem sigma_mk_plShiftFace_prismSimplexFacet_eq {m : ℕ}
    (q : Quotient (plShiftSetoid E (m + 1))) (j : Fin (m + 2))
    (ih : ∀ k < m + 1, ∀ (q' : Quotient (plShiftSetoid E k)) (j' : Fin (k + 1)),
      IsPrismSimplex hE k q' j' (fun V _ b => prismSimplex hE ⟨⟨_⟩, plShiftFace q' V⟩ b)
        (prismSimplex hE ⟨⟨k⟩, q'⟩ j'))
    {v u : Fin (m + 3)} (hvu : v ≠ u) {Vv Vu : (simplex.{0} (m + 2)).Idx}
    (hVv : Vv.val = Finset.univ.erase ⟨v⟩) (hVu : Vu.val = Finset.univ.erase ⟨u⟩)
    (cv : Quotient (plShiftSetoid (E × unitInterval) (Vv.val.card - 1)))
    (cu : Quotient (plShiftSetoid (E × unitInterval) (Vu.val.card - 1)))
    (hcv : (⟨⟨_⟩, cv⟩ : Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) =
      prismSimplexFacet hE q j v)
    (hcu : (⟨⟨_⟩, cu⟩ : Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) =
      prismSimplexFacet hE q j u)
    (V : (simplex.{0} (m + 2)).Idx) (hv : V ≤ Vv) (hu : V ≤ Vu) (hV : V.val.card = m + 1) :
    (⟨⟨_⟩, plShiftFace cv ((simplexFaceIso (m + 2) Vv).idxIso ⟨V, hv⟩)⟩ :
        Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) =
      ⟨⟨_⟩, plShiftFace cu ((simplexFaceIso (m + 2) Vu).idxIso ⟨V, hu⟩)⟩ := by
  obtain rfl : Vv = simplexFacet v := Subtype.ext (hVv.trans (coe_simplexFacet v).symm)
  obtain rfl : Vu = simplexFacet u := Subtype.ext (hVu.trans (coe_simplexFacet u).symm)
  -- The vertex `u` is the vertex `u'` of the facet opposite to `v`, and `v` the vertex `v'` of
  -- the facet opposite to `u`.
  obtain ⟨u', hu'⟩ := Fin.exists_succAbove_eq hvu.symm
  obtain ⟨v', hv'⟩ := Fin.exists_succAbove_eq hvu
  have hVvu : V.val = (Finset.univ.erase ⟨v⟩).erase ⟨u⟩ :=
    coe_eq_erase_erase_of_le_stdSimplexFacet (fun h => hvu (congrArg ULift.down h))
      (by rwa [simplexFacet_def] at hv) (by rwa [simplexFacet_def] at hu)
      (by rw [hV]; simp)
  have hWv := coe_simplexFaceIso_simplexFacet_idxIso_apply_of_coe_eq v u' ⟨V, hv⟩
    (hVvu.trans (by rw [hu']))
  have hWu := coe_simplexFaceIso_simplexFacet_idxIso_apply_of_coe_eq u v' ⟨V, hu⟩
    (hVvu.trans ((Finset.erase_right_comm).trans (by rw [hv'])))
  by_cases hvm : v = j.castSucc ∨ v = j.succ <;> by_cases hum : u = j.castSucc ∨ u = j.succ
  · exact sigma_mk_plShiftFace_prismSimplexFacet_eq_of_mem_of_mem hE q j hvm hum hu' hv' hcv hcu
      hWv rfl hWu rfl
  · exact sigma_mk_plShiftFace_prismSimplexFacet_eq_of_mem_of_not_mem hE q j ih hvm hum hu' hv'
      hcv hcu hWv rfl hWu rfl
  · exact (sigma_mk_plShiftFace_prismSimplexFacet_eq_of_mem_of_not_mem hE q j ih hum hvm hv' hu'
      hcu hcv hWu rfl hWv rfl).symm
  · exact sigma_mk_plShiftFace_prismSimplexFacet_eq_of_not_mem_of_not_mem hE q j ih hvm hum hu'
      hv' hcv hcu hWv rfl hWu rfl

/-- The interior case of the construction of `prismSimplex`, in dimension `m + 1`: some class
has the property that defines `prismSimplex`, a lift with the classes `prismSimplexFacet` as
facets. -/
private theorem exists_isPrismSimplex_succ {m : ℕ} (q : Quotient (plShiftSetoid E (m + 1)))
    (j : Fin (m + 2))
    (ih : ∀ k < m + 1, ∀ (q' : Quotient (plShiftSetoid E k)) (j' : Fin (k + 1)),
      IsPrismSimplex hE k q' j' (fun V _ b => prismSimplex hE ⟨⟨_⟩, plShiftFace q' V⟩ b)
        (prismSimplex hE ⟨⟨k⟩, q'⟩ j')) :
    ∃ c, IsPrismSimplex hE (m + 1) q j
      (fun V _ b => prismSimplex hE ⟨⟨_⟩, plShiftFace q V⟩ b) c := by
  classical
  choose c hc using fun v : ULift.{0} (Fin (m + 3)) =>
    exists_sigma_mk_eq (prismSimplexFacet hE q j v.down)
      ((prismSimplexFacet_fst hE q j v.down).trans
        (congrArg (fun V => V.val.card - 1) (simplexFacet_def v.down)))
  obtain ⟨G, hGf, hG⟩ := exists_plShiftFace_stdSimplexFacet_eq (hE.prod unitInterval)
    ((orbitRel.Quotient.mkContinuousMap Circle (E × unitInterval)).comp
      ((q.out.prodMap (ContinuousMap.id unitInterval)).comp (staircaseSimplex (m + 1) j))) c
    (fun v y => mk_out_eq_singularFace_of_sigma_mk_eq hE q j ih v.down
      (simplexFacet_def v.down).symm _ (hc v) y)
    (fun ⟨v⟩ ⟨u⟩ hvu V hv hu hV => sigma_mk_plShiftFace_prismSimplexFacet_eq hE q j ih
      (fun h => hvu (congrArg _ h)) (coe_stdSimplexFacet _) (coe_stdSimplexFacet _) _ _ (hc ⟨v⟩)
      (hc ⟨u⟩) V hv hu hV)
  refine ⟨Quotient.mk _ G, fun x => ?_, ?_, ?_⟩
  · rw [mk_apply_eq_of_plShiftSetoid_mk_eq_mk (Quotient.out_eq _) x, hGf x,
      ContinuousMap.comp_apply, orbitRel.Quotient.mkContinuousMap_apply]
    rfl
  · intro V v hVv hv
    obtain rfl : V = stdSimplexFacet ⟨v⟩ := Subtype.ext (hVv.trans (coe_stdSimplexFacet _).symm)
    rw [hG ⟨v⟩]
    exact (hc ⟨v⟩).trans (prismSimplexFacet_of_mem hE q j hv)
  · intro V v hVv hv hv' W hW w hWw hw b hb
    obtain rfl : V = stdSimplexFacet ⟨v⟩ := Subtype.ext (hVv.trans (coe_stdSimplexFacet _).symm)
    rw [hG ⟨v⟩]
    exact (hc ⟨v⟩).trans (prismSimplexFacet_of_not_mem hE q j (by tauto) hWw hw b hb)

/-- The construction of `prismSimplex` in dimension `0`: the faces of the staircase simplex are
the two classes `prismFace` at its ends, and there are no faces of codimension two. -/
private theorem exists_isPrismSimplex_zero (q : Quotient (plShiftSetoid E 0)) (j : Fin 1) :
    ∃ c, IsPrismSimplex hE 0 q j (fun V _ b => prismSimplex hE ⟨⟨_⟩, plShiftFace q V⟩ b) c := by
  classical
  have hv (v : Fin 2) : v = j.castSucc ∨ v = j.succ := by
    obtain rfl := Subsingleton.elim j 0
    fin_cases v <;> simp
  choose c hc using fun v : ULift.{0} (Fin 2) =>
    exists_sigma_mk_eq (⟨⟨0⟩, prismFace hE ⟨⟨0⟩, q⟩ v.down⟩ :
        Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down))
      ((card_simplexFacet_sub_one v.down).symm.trans
        (congrArg (fun V => V.val.card - 1) (simplexFacet_def v.down)))
  obtain ⟨G, hGf, hG⟩ := exists_plShiftFace_stdSimplexFacet_eq (hE.prod unitInterval)
    ((orbitRel.Quotient.mkContinuousMap Circle (E × unitInterval)).comp
      ((q.out.prodMap (ContinuousMap.id unitInterval)).comp (staircaseSimplex 0 j))) c
    (fun v y => mk_out_eq_singularFace_of_sigma_mk_eq_prismFace hE q j v.down (hv v.down)
      (simplexFacet_def v.down).symm _ (hc v) y)
    (fun _ _ _ V _ _ hV => absurd hV V.prop.card_pos.ne')
  refine ⟨Quotient.mk _ G, fun x => ?_, ?_, fun _ v _ h h' => absurd (hv v) (by tauto)⟩
  · rw [mk_apply_eq_of_plShiftSetoid_mk_eq_mk (Quotient.out_eq _) x, hGf x,
      ContinuousMap.comp_apply, orbitRel.Quotient.mkContinuousMap_apply]
    rfl
  · intro V v hVv _
    obtain rfl : V = stdSimplexFacet ⟨v⟩ := Subtype.ext (hVv.trans (coe_stdSimplexFacet _).symm)
    rw [hG ⟨v⟩]
    exact hc ⟨v⟩

/-- The classes `prismSimplex hE i j` have the property that defines them. -/
private theorem isPrismSimplex_prismSimplex (n : ℕ) (q : Quotient (plShiftSetoid E n))
    (j : Fin (n + 1)) :
    IsPrismSimplex hE n q j (fun V _ b => prismSimplex hE ⟨⟨_⟩, plShiftFace q V⟩ b)
      (prismSimplex hE ⟨⟨n⟩, q⟩ j) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rw [prismSimplex]
  refine Classical.epsilon_spec (p := IsPrismSimplex hE n q j fun V _ b =>
    prismSimplex hE ⟨⟨_⟩, plShiftFace q V⟩ b) ?_
  obtain _ | m := n
  · exact exists_isPrismSimplex_zero hE q j
  · exact exists_isPrismSimplex_succ hE q j ih

/-- **The classes `prismSimplex` lie over the staircase simplices.** The chosen representative
of `prismSimplex hE i j` lies, in the orbit space of `E × unitInterval`, over the composite of
`PLCell.staircaseSimplex k j` with `(x, t) ↦ [(g x, t)]`, where `g` is the chosen representative
of the class of `i = (k, q)`. -/
theorem mk_prismSimplex_out_apply (i : (simplicialPL hE).base.ι) (j : Fin (i.1.down + 1))
    (x : simplex.{0} (i.1.down + 1)) :
    (Quotient.mk _ ((prismSimplex hE i j).out x) :
        orbitRel.Quotient Circle (E × unitInterval)) =
      Quotient.mk _ (Prod.map i.2.out id (staircaseSimplex i.1.down j x)) :=
  (isPrismSimplex_prismSimplex hE i.1.down i.2 j).1 x

/-- **The face of `prismSimplex` opposite to `j`.** The face of the class of the `j`-th
staircase simplex over `i` opposite to its vertex `j` is the class `prismFace hE i j` of the
`j`-th face between the staircase simplices, as an index of the prism. -/
theorem sigma_mk_plShiftFace_prismSimplex_castSucc (i : (simplicialPL hE).base.ι)
    (j : Fin (i.1.down + 1)) :
    (⟨⟨_⟩, plShiftFace (prismSimplex hE i j) (simplexFacet j.castSucc)⟩ : (prism hE).base.ι) =
      ⟨i.1, prismFace hE i j.castSucc⟩ :=
  (isPrismSimplex_prismSimplex hE i.1.down i.2 j).2.1 _ _ (coe_simplexFacet _) (.inl rfl)

/-- **The face of `prismSimplex` opposite to `j + 1`.** The face of the class of the `j`-th
staircase simplex over `i` opposite to its vertex `j + 1` is the class `prismFace hE i (j + 1)`
of the `(j + 1)`-th face between the staircase simplices, as an index of the prism. -/
theorem sigma_mk_plShiftFace_prismSimplex_succ (i : (simplicialPL hE).base.ι)
    (j : Fin (i.1.down + 1)) :
    (⟨⟨_⟩, plShiftFace (prismSimplex hE i j) (simplexFacet j.succ)⟩ : (prism hE).base.ι) =
      ⟨i.1, prismFace hE i j.succ⟩ :=
  (isPrismSimplex_prismSimplex hE i.1.down i.2 j).2.1 _ _ (coe_simplexFacet _) (.inr rfl)

/-- **The faces of `prismSimplex` below `j`.** For an index `(k + 1, q)` of
`CircleMFSet.simplicialPL hE` and vertices `i < j`, the face opposite to `i` of the class of the
`j`-th staircase simplex over `(k + 1, q)` is the class of the `(j - 1)`-th staircase simplex over
the face of `q` opposite to `i` (read through the cast along `card_simplexFacet_sub_one`), as for
`PLCell.singularFace_staircaseSimplex_simplexFacet_castSucc_of_lt`. -/
theorem sigma_mk_plShiftFace_prismSimplex_castSucc_of_lt {k : ℕ}
    (q : Quotient (plShiftSetoid E (k + 1))) {i j : Fin (k + 2)} (h : i < j) :
    (⟨⟨_⟩, plShiftFace (prismSimplex hE ⟨⟨k + 1⟩, q⟩ j) (simplexFacet i.castSucc)⟩ :
        (prism hE).base.ι) =
      ⟨⟨_⟩, prismSimplex hE ⟨⟨(simplexFacet i).val.card - 1⟩, plShiftFace q (simplexFacet i)⟩
        (Fin.cast (congrArg (· + 1) (card_simplexFacet_sub_one i).symm)
          (j.pred (Fin.ne_zero_of_lt h)))⟩ := by
  have hij : (i : ℕ) < j := h
  refine (isPrismSimplex_prismSimplex hE (k + 1) q j).2.2 _ _ (coe_simplexFacet _)
    (fun h' => by simp [Fin.ext_iff] at h'; omega) (fun h' => by simp [Fin.ext_iff] at h'; omega)
    _ (by rw [simplexFacet_def]; exact stdSimplexFacet_ne_top _) i (coe_simplexFacet i) ?_ _ ?_
  · simp [hij]
  · simp [hij]

/-- **The faces of `prismSimplex` above `j + 1`.** For an index `(k + 1, q)` of
`CircleMFSet.simplicialPL hE` and vertices `j < i`, the face opposite to `i + 1` of the class of
the `j`-th staircase simplex over `(k + 1, q)` is the class of the `j`-th staircase simplex over
the face of `q` opposite to `i` (read through the cast along `card_simplexFacet_sub_one`), as for
`PLCell.singularFace_staircaseSimplex_castSucc_simplexFacet_succ_of_castSucc_lt`. -/
theorem sigma_mk_plShiftFace_prismSimplex_succ_of_castSucc_lt {k : ℕ}
    (q : Quotient (plShiftSetoid E (k + 1))) {j : Fin (k + 1)} {i : Fin (k + 2)}
    (h : j.castSucc < i) :
    (⟨⟨_⟩, plShiftFace (prismSimplex hE ⟨⟨k + 1⟩, q⟩ j.castSucc) (simplexFacet i.succ)⟩ :
        (prism hE).base.ι) =
      ⟨⟨_⟩, prismSimplex hE ⟨⟨(simplexFacet i).val.card - 1⟩, plShiftFace q (simplexFacet i)⟩
        (Fin.cast (congrArg (· + 1) (card_simplexFacet_sub_one i).symm) j)⟩ := by
  have hij : (j : ℕ) < i := h
  refine (isPrismSimplex_prismSimplex hE (k + 1) q j.castSucc).2.2 _ _ (coe_simplexFacet _)
    (fun h' => by simp [Fin.ext_iff] at h'; omega) (fun h' => by simp [Fin.ext_iff] at h'; omega)
    _ (by rw [simplexFacet_def]; exact stdSimplexFacet_ne_top _) i (coe_simplexFacet i) ?_ _ ?_
  · simp; omega
  · simp; omega

end StaircaseSimplex

end SymplecticGeometry.CircleMFSet

end
