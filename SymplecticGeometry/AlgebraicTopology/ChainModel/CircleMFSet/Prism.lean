/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Saturated
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Simplicial.PL
public import SymplecticGeometry.Topology.FiberBundle.Principal.OrbitComap
import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Extension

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

For a saturated circle MF-set `Y` and a morphism `G : simplicialPL Y.hasPrincipalOrbitBundle ⟶ Y`,
`SymplecticGeometry.CircleMFSet.IsSaturated.exists_prism_extension` gives a morphism
`K : prism Y.hasPrincipalOrbitBundle ⟶ Y` with `prismι₀ _ ≫ K = G` and `prismι₁ _ ≫ K = G`,
whose map of spaces is the map of spaces of `G` after the projection `E × [0,1] → E`. It comes
from the extension property of saturated circle MF-sets,
`SymplecticGeometry.CircleMFSet.IsSaturated.exists_comp_eq_of_injective`, applied to both ends at
once: to the morphism `SymplecticGeometry.CircleMFSet.prismEnds hE` from the circle MF-set
`simplicialPL` of `E × Bool`, induced by `(x, b) ↦ (x, 0)` for `b = false` and `(x, 1)` for
`b = true`, which is injective on indices since that map is injective
(`SymplecticGeometry.CircleMFSet.injective_simplicialPLMap_base_map`), and to the morphism from
it to `Y` induced by the projection to `E`, followed by `G`.

The trivial actions of `Circle` on `unitInterval` and on `Bool` are local instances of this file:
neither type has a preferred action of `Circle`.

This is the circle MF-set of step 7 of the route to `CircleMFSet.homologyIso` in
`design/circle-implicit-atlases.md`, following the proof of [Pardon2016, Lemma 8.7.10].

## Main definitions

* `SymplecticGeometry.CircleMFSet.prism`: the circle MF-set `simplicialPL` of `E × unitInterval`.
* `SymplecticGeometry.CircleMFSet.prismι₀`, `SymplecticGeometry.CircleMFSet.prismι₁`: its ends.
* `SymplecticGeometry.CircleMFSet.prismEnds`: the morphism from `simplicialPL` of `E × Bool`
  that restricts to both ends.

## Main results

* `SymplecticGeometry.CircleMFSet.prismι₀_spaceMap_apply`,
  `SymplecticGeometry.CircleMFSet.prismι₁_spaceMap_apply`,
  `SymplecticGeometry.CircleMFSet.prismι₀_base_map`,
  `SymplecticGeometry.CircleMFSet.prismι₁_base_map`: the maps of spaces and of indices of the
  ends.
* `SymplecticGeometry.CircleMFSet.IsSaturated.exists_prism_extension`: a morphism from
  `simplicialPL` of the space of a saturated circle MF-set `Y` to `Y` extends over the prism,
  equal to it at both ends.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

/-- The inclusion `x ↦ (x, t)` of `E` into `E × X` at a point `t` fixed by `M` commutes
with the actions of `M`. -/
theorem ContinuousMap.prodMk_id_const_smul {M E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [SMul M E] [SMul M X] {t : X} (ht : ∀ c : M, c • t = t) (c : M) (x : E) :
    (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E t)) (c • x) =
      c • (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E t)) x :=
  Prod.ext rfl (ht c).symm

namespace SymplecticGeometry.CircleMFSet

open CategoryTheory

/-- The trivial action of `Circle` on `unitInterval`. -/
local instance : MulAction Circle unitInterval where
  smul _ t := t
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

local instance : ContinuousSMul Circle unitInterval := ⟨continuous_snd⟩

/-- The trivial action of `Circle` on `Bool`. -/
local instance : MulAction Circle Bool where
  smul _ b := b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

local instance : ContinuousSMul Circle Bool := ⟨continuous_snd⟩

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
      (ContinuousMap.prodMk_id_const_smul fun _ => rfl)

/-- The **end** of the prism at `1`: the morphism `CircleMFSet.simplicialPLMap` induced by
`x ↦ (x, 1)`, which sends the class of `g` to the class of `p ↦ (g p, 1)`. -/
@[expose]
def prismι₁ : simplicialPL hE ⟶ prism hE :=
  simplicialPLMap hE (hE.prod unitInterval)
    (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 1))
      (ContinuousMap.prodMk_id_const_smul fun _ => rfl)

/-- The end of the prism at `0` is induced by `x ↦ (x, 0)`. -/
theorem prismι₀_def :
    prismι₀ hE = simplicialPLMap hE (hE.prod unitInterval)
      (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 0))
      (ContinuousMap.prodMk_id_const_smul fun _ => rfl) :=
  (rfl)

/-- The end of the prism at `1` is induced by `x ↦ (x, 1)`. -/
theorem prismι₁_def :
    prismι₁ hE = simplicialPLMap hE (hE.prod unitInterval)
      (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 1))
      (ContinuousMap.prodMk_id_const_smul fun _ => rfl) :=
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
        (ContinuousMap.prodMk_id_const_smul fun _ => rfl) i.2⟩ :=
  (rfl)

/-- The end of the prism at `1` sends `(n, q)` to the pair of `n` and the class of
`p ↦ (g p, 1)` for `g` in `q`. -/
theorem prismι₁_base_map (i : (simplicialPL hE).base.ι) :
    (Hom.base (prismι₁ hE)).map i =
      ⟨i.1, plShiftMap (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E 1))
        (ContinuousMap.prodMk_id_const_smul fun _ => rfl) i.2⟩ :=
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
      (ContinuousMap.prodMk_id_const_smul fun _ => rfl) ≫
        prismEnds hE := by
  rw [prismι₀_def, prismEnds_def, simplicialPLMap_comp]
  -- The two maps `E → E × unitInterval` agree pointwise by the definition of `prismEndsMap`.
  congr 1

/-- The end of the prism at `1` factors through `CircleMFSet.prismEnds`, by the inclusion of `E`
at `true`. -/
theorem prismι₁_eq_comp_prismEnds :
    prismι₁ hE = simplicialPLMap hE (hE.prod Bool)
      (ContinuousMap.prodMk (ContinuousMap.id E) (ContinuousMap.const E true))
      (ContinuousMap.prodMk_id_const_smul fun _ => rfl) ≫
        prismEnds hE := by
  rw [prismι₁_def, prismEnds_def, simplicialPLMap_comp]
  -- As in `prismι₀_eq_comp_prismEnds`.
  congr 1

/-! ### Extension over the prism -/

/-- **A morphism from the lifted simplices of a saturated circle MF-set extends over the
prism.** For a saturated circle MF-set `Y` and a morphism
`G : simplicialPL Y.hasPrincipalOrbitBundle ⟶ Y`, there is a morphism
`K : prism Y.hasPrincipalOrbitBundle ⟶ Y` equal to `G` at both ends, whose map of spaces is the
map of spaces of `G` after the projection `Y.space × unitInterval → Y.space`. In particular, `K`
agrees with `G` after `CircleMFSet.simplicialToSimplicialPL` at the end `1`. -/
theorem IsSaturated.exists_prism_extension {Y : CircleMFSet.{0}} (hY : Y.IsSaturated)
    (G : simplicialPL Y.hasPrincipalOrbitBundle ⟶ Y) :
    ∃ K : prism Y.hasPrincipalOrbitBundle ⟶ Y,
      prismι₀ _ ≫ K = G ∧ prismι₁ _ ≫ K = G ∧
        Hom.spaceMap K = (Hom.spaceMap G).comp ContinuousMap.fst := by
  let hP := Y.hasPrincipalOrbitBundle
  obtain ⟨K, hK, hKφ⟩ := hY.exists_comp_eq_of_injective (hasCollaredCells_prism_base hP)
    (prismEnds hP) (injective_prismEnds_base_map hP)
    (simplicialPLMap (hP.prod Bool) hP ContinuousMap.fst (fun _ _ => by simp) ≫ G)
    ((Hom.spaceMap G).comp ContinuousMap.fst)
    (fun c x => (Hom.spaceMap_smul G c x.1 :))
    -- Both sides send `(x, b)` to the image of `x` under the map of spaces of `G`.
    (ContinuousMap.ext fun _ => rfl)
  refine ⟨K, ?_, ?_, hKφ⟩
  · rw [prismι₀_eq_comp_prismEnds, Category.assoc, hK, ← Category.assoc, simplicialPLMap_comp]
    exact (congrArg (· ≫ G) (simplicialPLMap_id hP)).trans (Category.id_comp G)
  · rw [prismι₁_eq_comp_prismEnds, Category.assoc, hK, ← Category.assoc, simplicialPLMap_comp]
    exact (congrArg (· ≫ G) (simplicialPLMap_id hP)).trans (Category.id_comp G)

end SymplecticGeometry.CircleMFSet

end
