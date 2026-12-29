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

/-- The second components of faces between the staircase simplices over standard simplices of
equal dimensions `m = d` agree, at indices with equal values, through the cast `eqToHom`. -/
private theorem snd_staircaseFace_eqToHom {m d : ℕ} (h : m = d) (b : Fin (d + 2))
    (b' : Fin (m + 2)) (hb : (b : ℕ) = b') (x : simplex.{0} m) :
    (staircaseFace d b (eqToHom (congrArg simplex.{0} h) x)).2 = (staircaseFace m b' x).2 := by
  subst h
  obtain rfl := Fin.ext hb
  rw [eqToHom_refl, id_apply]

/-- The orbit projection of `E`, as a continuous map. -/
private def orbitMap : C(E, orbitRel.Quotient Circle E) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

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
  Classical.epsilon fun c =>
    (∀ x, (Quotient.mk _ (c.out x) : orbitRel.Quotient Circle (E × unitInterval)) =
      Quotient.mk _ (Prod.map i.2.out id (staircaseFace i.1.down a x))) ∧
    (a = Fin.last _ →
      c = plShiftMap (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 0))
        (fun _ _ => Prod.ext rfl rfl) i.2) ∧
    (a = 0 →
      c = plShiftMap (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 1))
        (fun _ _ => Prod.ext rfl rfl)
        (Quotient.mk _ (simplicialLift hE i.1.down (orbitMap.comp i.2.out)))) ∧
    ∀ (V : (simplex.{0} i.1.down).Idx) (_ : V ≠ ⊤) (j : Fin (i.1.down + 1)),
      V.val = Finset.univ.erase ⟨j⟩ → ∀ b : Fin (V.val.card - 1 + 2),
        (b : ℕ) = (if (j : ℕ) < a then (a : ℕ) - 1 else a) →
          (⟨⟨_⟩, plShiftFace c V⟩ :
              Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) =
            ⟨⟨_⟩, prismFace ⟨⟨V.val.card - 1⟩, plShiftFace i.2 V⟩ b⟩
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
      MFSet.singularFace (orbitMap.comp ((q.out.prodMap (ContinuousMap.id unitInterval)).comp
        (staircaseFace (m + 1) a))) V y := by
  obtain rfl : V = simplexFacet j := Subtype.ext (hV.trans (coe_simplexFacet j).symm)
  obtain ⟨x, rfl⟩ : ∃ x : simplex.{0} m,
      eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one j).symm) x = y :=
    ⟨eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one j)) y,
      eqToHom_symm_eqToHom_apply (congrArg simplex.{0} (card_simplexFacet_sub_one _)) y⟩
  rw [hc, MFSet.singularFace_comp, MFSet.singularFace_comp, ContinuousMap.comp_apply,
    ContinuousMap.comp_apply, singularFace_staircaseFace_simplexFacet]
  refine (orbitRel.Quotient.mk_prodMk_eq_of_mk_eq (fun _ => rfl) ?_).trans
    (congrArg (Quotient.mk _) (Prod.ext rfl
      (snd_staircaseFace_eqToHom (card_simplexFacet_sub_one j).symm b _
        (by rw [hb, Fin.val_predAbove]) x)))
  rw [mk_apply_eq_of_plShiftSetoid_mk_eq_mk
    ((Quotient.out_eq _).trans (plShiftFace_eq_mk_out q _)), MFSet.singularFace_apply]
  simp only [ContinuousMap.toFun_eq_coe, fst_staircaseFace_apply, ContinuousMap.prodMap_apply,
    Prod.map_fst, MFSet.singularFace_apply, ContinuousMap.id_apply]

/-- The hypothesis of `CircleMFSet.exists_plShiftFace_stdSimplexFacet_eq` for the classes of
`prismFace` on the faces: the classes at the faces opposite to `i` and `j` of the standard
`(m + 2)`-simplex have the same face at the common face `V` of codimension two. -/
private theorem sigma_mk_plShiftFace_prismFace_eq {m : ℕ}
    (ih : ∀ (i : (simplicialPL hE).base.ι) (a : Fin (i.1.down + 2)), i.1.down < m + 2 →
      ∀ (V : (simplex.{0} i.1.down).Idx) (_ : V ≠ ⊤) (j : Fin (i.1.down + 1)),
        V.val = Finset.univ.erase ⟨j⟩ → ∀ b : Fin (V.val.card - 1 + 2),
          (b : ℕ) = (if (j : ℕ) < a then (a : ℕ) - 1 else a) →
            (⟨⟨_⟩, plShiftFace (prismFace hE i a) V⟩ :
                Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) =
              ⟨⟨_⟩, prismFace hE ⟨⟨V.val.card - 1⟩, plShiftFace i.2 V⟩ b⟩)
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
  have hjV : (⟨j⟩ : ULift.{0} (Fin (m + 3))) ∉ V.val :=
    fun h => notMem_simplexFacet j ((Subtype.coe_le_coe.mpr hj) h)
  have hiV : (⟨i⟩ : ULift.{0} (Fin (m + 3))) ∉ V.val :=
    fun h => notMem_simplexFacet i ((Subtype.coe_le_coe.mpr hi) h)
  -- The vertices other than `i` and `j` are those of `V`, by counting.
  have hmem (v : ULift.{0} (Fin (m + 3))) (hvi : v ≠ ⟨i⟩) (hvj : v ≠ ⟨j⟩) : v ∈ V.val := by
    by_contra hv
    have hsub : V.val ⊆
        ((Finset.univ.erase (⟨i⟩ : ULift.{0} (Fin (m + 3)))).erase ⟨j⟩).erase v :=
      fun w hw => Finset.mem_erase.mpr ⟨fun h => hv (h ▸ hw), Finset.mem_erase.mpr
        ⟨fun h => hjV (h ▸ hw), Finset.mem_erase.mpr ⟨fun h => hiV (h ▸ hw), Finset.mem_univ _⟩⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvj, Finset.mem_erase.mpr
        ⟨hvi, Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => hij (congrArg ULift.down h).symm,
        Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_ulift, Fintype.card_fin, hV] at hc
    omega
  -- The image of `V` in the face opposite to `i` is the face opposite to `j'` there.
  have hW {i j : Fin (m + 3)} (j' : Fin (m + 2)) (hj' : i.succAbove j' = j)
      (hmem : ∀ v : ULift.{0} (Fin (m + 3)), v ≠ ⟨i⟩ → v ≠ ⟨j⟩ → v ∈ V.val)
      (hi : V ≤ simplexFacet i) :
      ((simplexFaceIso (m + 2) (simplexFacet i)).idxIso ⟨V, hi⟩).val =
        Finset.univ.erase ⟨Fin.cast (congrArg (· + 1) (card_simplexFacet_sub_one i).symm) j'⟩ := by
    refine (Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_).symm
    · refine (Finset.ext_iff.mp (coe_simplexFaceIso_idxIso_apply (simplexFacet i) ⟨V, hi⟩)
        t).mpr (Finset.mem_preimage.mpr ?_)
      rw [simplexEnum_simplexFacet]
      refine hmem _ (fun h => Fin.succAbove_ne i _ (congrArg ULift.down h)) fun h => ?_
      refine Finset.ne_of_mem_erase ht (ULift.ext (Fin.ext ?_))
      have := congrArg Fin.val (Fin.succAbove_right_injective
        ((congrArg ULift.down h).trans hj'.symm))
      simpa using this
    · exact ((card_coe_simplexFaceIso_idxIso_apply _ ⟨V, hi⟩).trans
        (hV.trans (by simp))).le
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
  have hbi' : (bi : ℕ) < m + 3 := bi.isLt.trans_le (by rw [card_simplexFacet_sub_one])
  have hbj' : (bj : ℕ) < m + 3 := bj.isLt.trans_le (by rw [card_simplexFacet_sub_one])
  have hWi := hW j' hj' hmem hi
  have hWj := hW i' hi' (fun v h1 h2 => hmem v h2 h1) hj
  refine (ih ⟨⟨_⟩, plShiftFace q (simplexFacet i)⟩ bi hdi _ (hWt hWi) _ hWi
    ⟨if ((Fin.cast (congrArg (· + 1) (card_simplexFacet_sub_one i).symm) j' : Fin _) : ℕ) < bi
      then (bi : ℕ) - 1 else bi, by
        have h1 := hWc hi; have := j'.isLt; simp only [Fin.val_cast]; split_ifs <;> omega⟩
    rfl).trans (Eq.trans ?_
    (ih ⟨⟨_⟩, plShiftFace q (simplexFacet j)⟩ bj hdj _ (hWt hWj) _ hWj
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


/-- The classes `prismFace hE i a` lie over the faces between the staircase simplices, are the
images of the index under the ends of the prism at `a = k + 1` and `a = 0`, and their faces of
codimension one are the classes chosen at the faces of the index. -/
private theorem prismFace_spec (n : ℕ) (q : Quotient (plShiftSetoid E n)) (a : Fin (n + 2)) :
    (∀ x, (Quotient.mk _ ((prismFace hE ⟨⟨n⟩, q⟩ a).out x) :
        orbitRel.Quotient Circle (E × unitInterval)) =
      Quotient.mk _ (Prod.map q.out id (staircaseFace n a x))) ∧
    (a = Fin.last _ →
      prismFace hE ⟨⟨n⟩, q⟩ a =
        plShiftMap (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 0))
          (fun _ _ => Prod.ext rfl rfl) q) ∧
    (a = 0 →
      prismFace hE ⟨⟨n⟩, q⟩ a =
        plShiftMap (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 1))
          (fun _ _ => Prod.ext rfl rfl)
          (Quotient.mk _ (simplicialLift hE n (orbitMap.comp q.out)))) ∧
    ∀ (V : (simplex.{0} n).Idx) (_ : V ≠ ⊤) (j : Fin (n + 1)),
      V.val = Finset.univ.erase ⟨j⟩ → ∀ b : Fin (V.val.card - 1 + 2),
        (b : ℕ) = (if (j : ℕ) < a then (a : ℕ) - 1 else a) →
          (⟨⟨_⟩, plShiftFace (prismFace hE ⟨⟨n⟩, q⟩ a) V⟩ :
              Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) =
            ⟨⟨_⟩, prismFace hE ⟨⟨V.val.card - 1⟩, plShiftFace q V⟩ b⟩ := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rw [prismFace]
  refine Classical.epsilon_spec (p := fun c =>
    (∀ x, (Quotient.mk _ (c.out x) : orbitRel.Quotient Circle (E × unitInterval)) =
      Quotient.mk _ (Prod.map q.out id (staircaseFace n a x))) ∧
    (a = Fin.last _ →
      c = plShiftMap (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 0))
        (fun _ _ => Prod.ext rfl rfl) q) ∧
    (a = 0 →
      c = plShiftMap (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 1))
        (fun _ _ => Prod.ext rfl rfl)
        (Quotient.mk _ (simplicialLift hE n (orbitMap.comp q.out)))) ∧
    ∀ (V : (simplex.{0} n).Idx) (_ : V ≠ ⊤) (j : Fin (n + 1)),
      V.val = Finset.univ.erase ⟨j⟩ → ∀ b : Fin (V.val.card - 1 + 2),
        (b : ℕ) = (if (j : ℕ) < a then (a : ℕ) - 1 else a) →
          (⟨⟨_⟩, plShiftFace c V⟩ :
              Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid (E × unitInterval) m.down)) =
            ⟨⟨_⟩, prismFace hE ⟨⟨V.val.card - 1⟩, plShiftFace q V⟩ b⟩) ?_
  -- A face `V` opposite to a vertex `j` has `n` vertices, one at least.
  have hVc (V : (simplex.{0} n).Idx) (j : Fin (n + 1)) (hVj : V.val = Finset.univ.erase ⟨j⟩) :
      V.val.card = n ∧ 0 < V.val.card :=
    ⟨by rw [hVj]; simp, V.prop.card_pos⟩
  by_cases hl : a = Fin.last _
  · -- The bottom: the image of `q` under `x ↦ (x, 0)`.
    subst hl
    refine ⟨_, fun x => ?_, fun _ => rfl, fun h => absurd h Fin.last_pos.ne', ?_⟩
    · obtain ⟨p, -, hp⟩ := exists_isPLMap_smul_out_plShiftMap
        (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E (0 : unitInterval)))
        (fun _ _ => Prod.ext rfl rfl) q
      rw [staircaseFace_last]
      exact orbitRel.Quotient.quotient_smul_eq.symm.trans (congrArg _ (hp x))
    · intro V hV j hVj b hb
      have hb' : b = Fin.last _ := by
        refine Fin.ext ?_
        have := hVc V j hVj
        have := j.isLt
        rw [hb, Fin.val_last, Fin.val_last]
        split_ifs; omega
      rw [plShiftFace_plShiftMap,
        (ih _ (simplex_card_sub_one_lt hV) (plShiftFace q V) b).2.1 hb']
  by_cases ha0 : a = 0
  · -- The top: the image under `x ↦ (x, 1)` of the class of the lift of the orbit map of `q`.
    subst ha0
    refine ⟨_, fun x => ?_, fun h => absurd h hl, fun _ => rfl, ?_⟩
    · obtain ⟨p, -, hp⟩ := exists_isPLMap_smul_out_plShiftMap
        (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E (1 : unitInterval)))
        (fun _ _ => Prod.ext rfl rfl) (Quotient.mk _ (simplicialLift hE n (orbitMap.comp q.out)))
      rw [staircaseFace_zero]
      refine orbitRel.Quotient.quotient_smul_eq.symm.trans ((congrArg _ (hp x)).trans ?_)
      exact orbitRel.Quotient.mk_prodMk_eq_of_mk_eq (fun _ => rfl)
        ((mk_apply_eq_of_plShiftSetoid_mk_eq_mk (Quotient.out_eq _) x).trans
          (mk_simplicialLift_apply hE n _ x))
    · intro V hV j _ b hb
      have hb' : b = 0 := Fin.ext (by rw [hb]; simp)
      rw [plShiftFace_plShiftMap, ← mk_simplicialLift_singularFace,
        (ih _ (simplex_card_sub_one_lt hV) (plShiftFace q V) b).2.2.1 hb', MFSet.singularFace_comp]
      -- The orbit maps of the face of `q.out` and of the representative of its class agree.
      congr 4
      exact ContinuousMap.ext fun y => (mk_apply_eq_of_plShiftSetoid_mk_eq_mk
        ((Quotient.out_eq _).trans (plShiftFace_eq_mk_out q V)) y).symm
  -- An interior face: a lift with the classes already chosen on the faces of `q`.
  obtain _ | m := n
  · have := a.isLt
    have h0 : (a : ℕ) ≠ 0 := fun h => ha0 (Fin.ext h)
    have h1 : (a : ℕ) ≠ 1 := fun h => hl (Fin.ext h)
    omega
  have hcard (i : ULift.{0} (Fin (m + 2))) : (stdSimplexFacet i).val.card = m + 1 := by
    rw [coe_stdSimplexFacet]
    simp
  obtain ⟨G, hGf, hG⟩ := exists_plShiftFace_stdSimplexFacet_eq (hE.prod unitInterval)
    (orbitMap.comp ((q.out.prodMap (ContinuousMap.id unitInterval)).comp
      (staircaseFace (m + 1) a)))
    (fun i => prismFace hE ⟨⟨_⟩, plShiftFace q (stdSimplexFacet i)⟩
      ⟨if (i.down : ℕ) < a then (a : ℕ) - 1 else a, by
        -- The dimension of the index is a projection of a pair, reduced here for `omega`.
        change _ < (stdSimplexFacet i).val.card - 1 + 2
        have := hcard i; have := a.isLt; have := i.down.isLt; split_ifs <;> omega⟩)
    (fun i y => mk_out_eq_singularFace q a (coe_stdSimplexFacet i) _ (by rfl) _
      (ih _ (simplex_card_sub_one_lt (stdSimplexFacet_ne_top i)) _ _).1 y)
    (fun i j hij V hi hj hV => by
      obtain _ | m := m
      · exact absurd hV V.prop.card_pos.ne'
      exact sigma_mk_plShiftFace_prismFace_eq hE (fun ⟨⟨k⟩, q'⟩ a hk => (ih k hk q' a).2.2.2) q a
        (fun h => hij (ULift.ext h)) (coe_stdSimplexFacet i) (coe_stdSimplexFacet j) _ (by rfl) _
        (by rfl) V hi hj hV)
  refine ⟨Quotient.mk _ G, fun x => ?_, fun h => absurd h hl, fun h => absurd h ha0, ?_⟩
  · rw [mk_apply_eq_of_plShiftSetoid_mk_eq_mk (Quotient.out_eq _) x, hGf x]
    rfl
  · intro V _ j hVj b hb
    obtain rfl : V = stdSimplexFacet ⟨j⟩ := Subtype.ext (hVj.trans (coe_stdSimplexFacet _).symm)
    rw [hG ⟨j⟩]
    refine sigma_mk_prismFace_congr hE (i := ⟨⟨_⟩, plShiftFace q (stdSimplexFacet ⟨j⟩)⟩) rfl _ _ ?_
    exact hb.symm


/-- **The classes `prismFace` lie over the faces between the staircase simplices.** The chosen
representative of `prismFace hE i a` lies, in the orbit space of `E × unitInterval`, over the
composite of `PLCell.staircaseFace k a` with `(x, t) ↦ [(g x, t)]`, where `g` is the chosen
representative of the class of `i = (k, q)`. -/
theorem mk_prismFace_out_apply (i : (simplicialPL hE).base.ι) (a : Fin (i.1.down + 2))
    (x : simplex.{0} i.1.down) :
    (Quotient.mk _ ((prismFace hE i a).out x) : orbitRel.Quotient Circle (E × unitInterval)) =
      Quotient.mk _ (Prod.map i.2.out id (staircaseFace i.1.down a x)) :=
  (prismFace_spec hE i.1.down i.2 a).1 x

/-- **The bottom of the prism.** The class of the last face between the staircase simplices over
`i = (k, q)` is the class of `x ↦ (g x, 0)` for `g` in `q`. -/
theorem prismFace_last (i : (simplicialPL hE).base.ι) :
    prismFace hE i (Fin.last _) =
      plShiftMap (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 0))
        (fun _ _ => Prod.ext rfl rfl) i.2 :=
  (prismFace_spec hE i.1.down i.2 _).2.1 rfl

/-- **The top of the prism.** The class of the `0`-th face between the staircase simplices over
`i = (k, q)` is the class of `x ↦ (G x, 1)`, where `G` is the lift `CircleMFSet.simplicialLift`
of the orbit map of the chosen representative of `q`. -/
theorem prismFace_zero (i : (simplicialPL hE).base.ι) :
    prismFace hE i 0 =
      plShiftMap (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 1))
        (fun _ _ => Prod.ext rfl rfl)
        (Quotient.mk _ (simplicialLift hE i.1.down
          ⟨fun x => Quotient.mk _ (i.2.out x), continuous_quotient_mk'.comp i.2.out.continuous⟩)) :=
  (prismFace_spec hE i.1.down i.2 _).2.2.1 rfl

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
        ⟨i.1, ⟨fun x => Quotient.mk _ (i.2.out x),
          continuous_quotient_mk'.comp i.2.out.continuous⟩⟩) := by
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
  (prismFace_spec hE (k + 1) q a).2.2.2 _
    (by rw [simplexFacet_def]; exact stdSimplexFacet_ne_top _) j (coe_simplexFacet j) _
    (by rw [Fin.val_cast, Fin.val_predAbove])
end StaircaseFace

end SymplecticGeometry.CircleMFSet

end
