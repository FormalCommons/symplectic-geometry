/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Pushforward
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Map
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.ChainMap
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic

/-!
# Naturality of the chain map along a map of families

Let `τ` be an ordered triangulation of an MF-set `Y`, `a : τ.SimplexAssignment S` an assignment of
its simplices to an MF-set `S`, and `φ : F.HomAlong a G` a map of families along `a`. This file
shows that the chain map along `φ` (`SymplecticGeometry.MFSet.Family.chainsAlong`), and the maps
of chains over `ℤ` that it is built from, are natural in two ways:

* **in the families**: for maps `φ` along `a` from `F` to `G` and `φ'` along `a` from `F'` to
  `G'`, and morphisms of families `α : F ⟶ F'` over `Y` and `β : G ⟶ G'` over `S` with
  `β ∘ φ = φ' ∘ α`, the chain maps along `φ` and `φ'` commute with the maps of chains of `α` and
  `β` (`SymplecticGeometry.MFSet.Family.chainsMap_comp_chainsAlong`);
* **under a pushforward**: for a morphism of MF-sets `f : S ⟶ S'`, a morphism `ψ` of families
  over `f` from `G` to `G'`, and an assignment `a'` to `S'` whose indices are the images under `f`
  of those of `a` and whose identifications are those of `a` followed by the isomorphisms of cells
  of `f`, the chain map along `φ` followed by the pushforward along `ψ` is the chain map along the
  composite map `φ'` along `a'`
  (`SymplecticGeometry.MFSet.Family.chainsAlong_comp_chainsPushforward`).

Both are checked on the summand of a generator, where the map along `φ` is the map on simplicial
chains `φ.simplicialToIntChains` applied to a fundamental chain, so they reduce to the same
statements for these maps on simplicial chains, which hold on each simplex. The first gives the
naturality in the space of the map along the restrictions to simplices of the families of
continuous maps from the cells
(`SymplecticGeometry.MFSet.Triangulation.intChainsMap_comp_intChainsAlong_cellMapFamilyHomAlong`).

## Main results

* `SymplecticGeometry.MFSet.Family.intChainsMap_comp_intChainsAlong`,
  `SymplecticGeometry.MFSet.Family.chainsMap_comp_chainsAlong`: naturality in the families, over
  `ℤ` and over a commutative ring.
* `SymplecticGeometry.MFSet.Family.intChainsPushforward_comp_intChainsAlong`,
  `SymplecticGeometry.MFSet.Family.chainsAlong_comp_chainsPushforward`: the map along `φ` followed
  by a pushforward is the map along the composite, over `ℤ` and over a commutative ring.
* `SymplecticGeometry.MFSet.cellMapFamilyMap_app_cellMapFamilyHomAlong_app`: the map along an
  assignment of the families of continuous maps from the cells commutes with composing with a
  continuous map.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory TauCeti.SetLike

namespace SymplecticGeometry

universe u v v' v'' v'''

namespace MFSet

open PLCell
open AbstractSimplicialComplex (RealizationCell)

variable {Y S : MFSet.{u}} {τ : Y.Triangulation} {a : τ.SimplexAssignment S}

namespace Family

/-! ### Naturality in the families -/

section Families

variable {F : Family.{u, v} Y} {G : Family.{u, v'} S} {F' : Family.{u, v''} Y}
  {G' : Family.{u, v'''} S}

/-- The generator along `φ'` at `c` of the image `α.app i x` is the image under `β` of the
generator along `φ` at `c` of `x`, when `β ∘ φ = φ' ∘ α`. -/
theorem HomAlong.map_generator (φ : F.HomAlong a G) (φ' : F'.HomAlong a G') (α : F.Hom F')
    (β : G.Hom G')
    (h : ∀ (i : Y.ι) (σ : Face (τ.cell i).triangulation.K) (x : F.obj i),
      β.app (a.idx i σ) (φ.app i σ x) = φ'.app i σ (α.app i x))
    (i : Y.ι) (x : F.obj i) {n : ℕ} (c : RealizationCell (τ.cell i).triangulation.K n) :
    (φ.generator i x c).map β = φ'.generator i (α.app i x) c :=
  Generator.ext rfl (h i c.val x)

/-- **The maps on simplicial chains along maps of families are natural in the families**: for
`β ∘ φ = φ' ∘ α`, the map of chains of `β` after the map on simplicial chains along `φ` at `x` is
the map on simplicial chains along `φ'` at `α.app i x`. -/
theorem HomAlong.intChainsMap_comp_simplicialToIntChains (φ : F.HomAlong a G)
    (φ' : F'.HomAlong a G') (α : F.Hom F') (β : G.Hom G')
    (h : ∀ (i : Y.ι) (σ : Face (τ.cell i).triangulation.K) (x : F.obj i),
      β.app (a.idx i σ) (φ.app i σ x) = φ'.app i σ (α.app i x))
    (i : Y.ι) (x : F.obj i) (n : ℕ) :
    intChainsMap β n ∘ₗ φ.simplicialToIntChains i x n =
      φ'.simplicialToIntChains i (α.app i x) n := by
  refine Finsupp.lhom_ext fun c r => ?_
  rw [LinearMap.comp_apply, simplicialToIntChains_single, simplicialToIntChains_single,
    map_zsmul, intChainsMap_intChainsLof]
  exact congrArg (r • ·) (intChainsLof_congr (map_generator φ φ' α β h i x c) HEq.rfl)

/-- **The maps of chains over `ℤ` along maps of families are natural in the families**: for maps
`φ` along `a` from `F` to `G` and `φ'` along `a` from `F'` to `G'`, and morphisms of families
`α : F.Hom F'` over `Y` and `β : G.Hom G'` over `S` with `β ∘ φ = φ' ∘ α` at every index and
simplex, the map along `φ'` after the map of chains of `α` is the map of chains of `β` after the
map along `φ`. -/
theorem intChainsMap_comp_intChainsAlong (φ : F.HomAlong a G) (φ' : F'.HomAlong a G')
    (α : F.Hom F') (β : G.Hom G')
    (h : ∀ (i : Y.ι) (σ : Face (τ.cell i).triangulation.K) (x : F.obj i),
      β.app (a.idx i σ) (φ.app i σ x) = φ'.app i σ (α.app i x))
    (n : ℕ) :
    intChainsAlong φ' n ∘ₗ intChainsMap α n = intChainsMap β n ∘ₗ intChainsAlong φ n := by
  refine intChains_hom_ext fun g => LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    intChainsMap_intChainsLof, intChainsAlong_intChainsLof, intChainsAlong_intChainsLof,
    ← LinearMap.comp_apply (intChainsMap β n),
    HomAlong.intChainsMap_comp_simplicialToIntChains φ φ' α β h]
  -- The generator `g.map α` has the index of `g`, by definition (`Generator.map_idx`).
  rfl

end Families

section FamiliesChains

variable {F F' : Family.{u, v} Y} {G G' : Family.{u, v} S} {R : Type*} [CommRing R]

variable (R) in
/-- **The chain map along a map of families is natural in the families**: for maps `φ` along `a`
from `F` to `G` and `φ'` along `a` from `F'` to `G'`, and morphisms of families `α : F ⟶ F'`
over `Y` and `β : G ⟶ G'` over `S` with `β ∘ φ = φ' ∘ α` at every index and simplex, the chain
maps over `R` along `φ` and `φ'` commute with the maps of chains of `α` and `β`. -/
@[reassoc]
theorem chainsMap_comp_chainsAlong (hτ : τ.IsOrdered) (φ : F.HomAlong a G)
    (φ' : F'.HomAlong a G') (α : F ⟶ F') (β : G ⟶ G')
    (h : ∀ (i : Y.ι) (σ : Face (τ.cell i).triangulation.K) (x : F.obj i),
      β.app (a.idx i σ) (φ.app i σ x) = φ'.app i σ (α.app i x)) :
    chainsMap R α ≫ chainsAlong R hτ φ' = chainsAlong R hτ φ ≫ chainsMap R β := by
  rw [chainsMap_def, chainsMap_def, chainsAlong_def, chainsAlong_def, chainsHom_comp,
    chainsHom_comp]
  congr 1
  exact funext (intChainsMap_comp_intChainsAlong φ φ' α β h)

end FamiliesChains

/-! ### The map along an assignment followed by a pushforward -/

section Pushforward

variable {S' : MFSet.{u}} {a' : τ.SimplexAssignment S'} {f : S ⟶ S'}
  {F : Family.{u, v} Y} {G : Family.{u, v'} S} {G' : Family.{u, v''} S'}

/-- The image under `ψ` of the generator along `φ` at `c` is the generator along `φ'` at `c`,
when the indices of `a'` are the images under `f` of those of `a` and `ψ ∘ φ` is `φ'` through
the cast along that equality. -/
theorem HomAlong.pushforward_generator (φ : F.HomAlong a G) (ψ : G.HomOver f G')
    (φ' : F.HomAlong a' G')
    (hidx : ∀ (i : Y.ι) (σ : Face (τ.cell i).triangulation.K), f.map (a.idx i σ) = a'.idx i σ)
    (happ : ∀ (i : Y.ι) (σ : Face (τ.cell i).triangulation.K) (x : F.obj i),
      cast (congrArg G'.obj (hidx i σ)) (ψ.app (a.idx i σ) (φ.app i σ x)) = φ'.app i σ x)
    (i : Y.ι) (x : F.obj i) {n : ℕ} (c : RealizationCell (τ.cell i).triangulation.K n) :
    (φ.generator i x c).pushforward ψ = φ'.generator i x c :=
  Generator.ext (hidx i c.val) (happ i c.val x)

/-- **The maps on simplicial chains along an assignment followed by a pushforward**: for a
morphism of MF-sets `f : S ⟶ S'`, a morphism `ψ` of families over `f`, and an assignment `a'` to
`S'` whose indices are the images under `f` of those of `a` and whose identifications are those of
`a` followed by the isomorphisms of cells of `f`, the map of chains of `ψ` after the map on
simplicial chains along `φ` is the map on simplicial chains along `φ'`, when `ψ ∘ φ` is `φ'`
through the cast along the equality of indices. -/
theorem HomAlong.intChainsPushforward_comp_simplicialToIntChains (φ : F.HomAlong a G)
    (ψ : G.HomOver f G') (φ' : F.HomAlong a' G')
    (hidx : ∀ (i : Y.ι) (σ : Face (τ.cell i).triangulation.K), f.map (a.idx i σ) = a'.idx i σ)
    (hiso : ∀ (i : Y.ι) (σ : Face (τ.cell i).triangulation.K),
      a.iso i σ ≫ f.iso (a.idx i σ) ≍ a'.iso i σ)
    (happ : ∀ (i : Y.ι) (σ : Face (τ.cell i).triangulation.K) (x : F.obj i),
      cast (congrArg G'.obj (hidx i σ)) (ψ.app (a.idx i σ) (φ.app i σ x)) = φ'.app i σ x)
    (i : Y.ι) (x : F.obj i) (n : ℕ) :
    intChainsPushforward ψ n ∘ₗ φ.simplicialToIntChains i x n =
      φ'.simplicialToIntChains i x n := by
  refine Finsupp.lhom_ext fun c r => ?_
  rw [LinearMap.comp_apply, simplicialToIntChains_single, simplicialToIntChains_single,
    map_zsmul, intChainsPushforward_intChainsLof]
  refine congrArg (r • ·) (intChainsLof_congr (pushforward_generator φ ψ φ' hidx happ i x c) ?_)
  -- The transport along `a.iso i c` and then `f.iso` is the transport along their composite,
  -- which is `a'.iso i c` up to the equality of the indices of their targets.
  rw [Iso.orientationEquiv_comp_apply]
  have key : ∀ {j j' : S'.ι} (_ : j = j') (e : PLCell.stdSimplex.{u} c.val.val ⟶ S'.cell j)
      (e' : PLCell.stdSimplex.{u} c.val.val ⟶ S'.cell j') (_ : e ≍ e') (h : e.idxIso ⊤ = ⊤)
      (h' : e'.idxIso ⊤ = ⊤),
      e.orientationEquiv h (stdSimplexOrientation ⊤) ≍
        e'.orientationEquiv h' (stdSimplexOrientation ⊤) := by
    rintro j _ rfl e _ he h h'
    obtain rfl := eq_of_heq he
    rfl
  exact key (hidx i c.val) _ _ (hiso i c.val) _ _

/-- **The map of chains over `ℤ` along an assignment followed by a pushforward**: for a morphism
of MF-sets `f : S ⟶ S'`, a morphism `ψ` of families over `f` from `G` to `G'`, an assignment `a'`
to `S'` whose indices are the images under `f` of those of `a` and whose identifications are
those of `a` followed by the isomorphisms of cells of `f`, and a map `φ'` along `a'` that is
`ψ ∘ φ` through the cast along the equality of indices, the map of chains of `ψ` after the map
along `φ` is the map along `φ'`. -/
theorem intChainsPushforward_comp_intChainsAlong (φ : F.HomAlong a G) (ψ : G.HomOver f G')
    (φ' : F.HomAlong a' G')
    (hidx : ∀ (i : Y.ι) (σ : Face (τ.cell i).triangulation.K), f.map (a.idx i σ) = a'.idx i σ)
    (hiso : ∀ (i : Y.ι) (σ : Face (τ.cell i).triangulation.K),
      a.iso i σ ≫ f.iso (a.idx i σ) ≍ a'.iso i σ)
    (happ : ∀ (i : Y.ι) (σ : Face (τ.cell i).triangulation.K) (x : F.obj i),
      cast (congrArg G'.obj (hidx i σ)) (ψ.app (a.idx i σ) (φ.app i σ x)) = φ'.app i σ x)
    (n : ℕ) :
    intChainsPushforward ψ n ∘ₗ intChainsAlong φ n = intChainsAlong φ' n := by
  refine intChains_hom_ext fun g => LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    intChainsAlong_intChainsLof, intChainsAlong_intChainsLof,
    ← LinearMap.comp_apply (intChainsPushforward ψ n),
    HomAlong.intChainsPushforward_comp_simplicialToIntChains φ ψ φ' hidx hiso happ]

end Pushforward

section PushforwardChains

variable {S' : MFSet.{u}} {a' : τ.SimplexAssignment S'} {f : S ⟶ S'}
  {F : Family.{u, v} Y} {G : Family.{u, v} S} {G' : Family.{u, v} S'} {R : Type*} [CommRing R]

variable (R) in
/-- **The chain map along an assignment followed by a pushforward**: for a morphism of MF-sets
`f : S ⟶ S'`, a morphism `ψ` of families over `f` from `G` to `G'`, an assignment `a'` to `S'`
whose indices are the images under `f` of those of `a` and whose identifications are those of `a`
followed by the isomorphisms of cells of `f`, and a map `φ'` along `a'` that is `ψ ∘ φ` through
the cast along the equality of indices, the chain map over `R` along `φ` followed by the map of
chains of `ψ` is the chain map along `φ'`. -/
@[reassoc]
theorem chainsAlong_comp_chainsPushforward (hτ : τ.IsOrdered) (φ : F.HomAlong a G)
    (ψ : G.HomOver f G') (φ' : F.HomAlong a' G')
    (hidx : ∀ (i : Y.ι) (σ : Face (τ.cell i).triangulation.K), f.map (a.idx i σ) = a'.idx i σ)
    (hiso : ∀ (i : Y.ι) (σ : Face (τ.cell i).triangulation.K),
      a.iso i σ ≫ f.iso (a.idx i σ) ≍ a'.iso i σ)
    (happ : ∀ (i : Y.ι) (σ : Face (τ.cell i).triangulation.K) (x : F.obj i),
      cast (congrArg G'.obj (hidx i σ)) (ψ.app (a.idx i σ) (φ.app i σ x)) = φ'.app i σ x) :
    chainsAlong R hτ φ ≫ chainsPushforward R ψ = chainsAlong R hτ φ' := by
  rw [chainsAlong_def, chainsAlong_def, chainsPushforward_def, chainsHom_comp]
  congr 1
  exact funext (intChainsPushforward_comp_intChainsAlong φ ψ φ' hidx hiso happ)

end PushforwardChains

end Family

/-! ### The families of continuous maps from the cells -/

section CellMapFamily

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']

/-- **The maps along an assignment of the families of continuous maps are natural in the
space**: for a continuous map `f : X → X'`, the map along `a` at `σ` of the composite of `x`
with `f` is the composite with `f` of the map along `a` at `σ` of `x`. -/
theorem cellMapFamilyMap_app_cellMapFamilyHomAlong_app (a : τ.SimplexAssignment S) (f : C(X, X'))
    (i : Y.ι) (σ : Face (τ.cell i).triangulation.K) (x : C(Y.cell i, X)) :
    (S.cellMapFamilyMap f).app (a.idx i σ) ((cellMapFamilyHomAlong X a).app i σ x) =
      (cellMapFamilyHomAlong X' a).app i σ ((Y.cellMapFamilyMap f).app i x) :=
  ContinuousMap.ext fun y => by
    rw [cellMapFamilyMap_app, ContinuousMap.comp_apply, cellMapFamilyHomAlong_app_apply,
      cellMapFamilyHomAlong_app_apply, cellMapFamilyMap_app, ContinuousMap.comp_apply]

end CellMapFamily

end MFSet

end SymplecticGeometry

end
