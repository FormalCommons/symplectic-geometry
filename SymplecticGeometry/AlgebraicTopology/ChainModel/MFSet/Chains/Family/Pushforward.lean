/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.HomOver

/-!
# Pushforward of chains along a morphism of families over a morphism of MF-sets

A morphism `φ` of families over a morphism of MF-sets `f : Y ⟶ Z`, from a family `F` over `Y` to
a family `G` over `Z` (`SymplecticGeometry.MFSet.Family.HomOver`), induces maps of the chains
over `ℤ` (`SymplecticGeometry.MFSet.Family.intChainsPushforward`): the summand of a generator `g`
goes to the summand of its image `g.pushforward φ`, through the transport of orientations
`PLCell.Iso.orientationEquiv` along the isomorphism of cells `f.iso g.idx`. This is how the
chains of an MF-set on a space are functorial in morphisms of MF-sets [Pardon2016, §8.7.1], here
for any families.

Since the faces of the image of a generator are the images of its faces, with the transported
coefficients (`SymplecticGeometry.MFSet.Family.intChainsLof_face_pushforward`), these maps commute
with the differential, and give a map of complexes over `ℤ`
(`SymplecticGeometry.MFSet.Family.intChainComplexPushforward`). They send the identity over
`𝟙 Y` to the identity and composites over `f ≫ f'` to composites, and on a morphism of families
over `Y`, read over `𝟙 Y`, they are the maps `SymplecticGeometry.MFSet.Family.intChainsMap`.
Their base change to a commutative ring `R` is the map of complexes of chains over `R`
(`SymplecticGeometry.MFSet.Family.chainsPushforward`), as
`SymplecticGeometry.MFSet.Family.chainsMap` is the base change of
`SymplecticGeometry.MFSet.Family.intChainComplexMap`.

For morphisms `Φ` over `f` from `F` to `G` and `Φ'` over `f` from `F'` to `G'`, and
morphisms of families `φ` from `F` to `F'` over `Y` and `ψ` from `G` to `G'` over `Z`
with `Φ' ∘ φ = ψ ∘ Φ` at every index, the maps induced by `Φ` and `Φ'` commute with those
induced by `φ` and `ψ`, over `ℤ` and over `R`.

When `φ` is bijective on the generators of every degree, the maps of chains that it induces are
isomorphisms: in each degree, the map over `ℤ` is the direct sum of the transports of
orientations, which are isomorphisms, reindexed along the bijection of generators
(`DirectSum.lmap` followed by `DirectSum.lequivCongrLeft`), and the map over `R` is its base
change.

The definitions and proofs follow those that the library first gave for the families of
continuous maps from the cells, with the image of generators
`SymplecticGeometry.MFSet.Family.Generator.pushforward` in place of
`SymplecticGeometry.MFSet.CellMapFamily.pushforward`. The maps of chains of an MF-set on a space
along a morphism of MF-sets, `SymplecticGeometry.MFSet.intChainsPushforward` and
`SymplecticGeometry.MFSet.chainsPushforward`, are now those of this file for the morphism of
families `SymplecticGeometry.MFSet.cellMapFamilyHomOver`.

## Main definitions

* `SymplecticGeometry.MFSet.Family.intChainsPushforward`: the maps of chains over `ℤ` induced by
  a morphism of families over a morphism of MF-sets.
* `SymplecticGeometry.MFSet.Family.intChainComplexPushforward`: the map of complexes over `ℤ`
  that they give.
* `SymplecticGeometry.MFSet.Family.chainsPushforward`: its base change, the map of complexes
  over a commutative ring `R`.

## Main results

* `SymplecticGeometry.MFSet.Family.intChainsPushforward_intChainsLof`: the value on the summand of
  a generator.
* `SymplecticGeometry.MFSet.Family.intDifferential_comp_intChainsPushforward`: the maps commute
  with the differential.
* `SymplecticGeometry.MFSet.Family.intChainsPushforward_id`,
  `SymplecticGeometry.MFSet.Family.intChainsPushforward_comp`,
  `SymplecticGeometry.MFSet.Family.intChainComplexPushforward_id`,
  `SymplecticGeometry.MFSet.Family.intChainComplexPushforward_comp`: functoriality.
* `SymplecticGeometry.MFSet.Family.intChainsPushforward_toHomOver`,
  `SymplecticGeometry.MFSet.Family.intChainComplexPushforward_toHomOver`: over `𝟙 Y`, the maps
  induced by morphisms of families over `Y`.
* `SymplecticGeometry.MFSet.Family.chainsPushforward_f_chainsLof`,
  `SymplecticGeometry.MFSet.Family.baseChange_intChainsPushforward_chainsLof`,
  `SymplecticGeometry.MFSet.Family.chainsPushforward_id`,
  `SymplecticGeometry.MFSet.Family.chainsPushforward_comp`,
  `SymplecticGeometry.MFSet.Family.chainsPushforward_toHomOver`: the same over `R`.
* `SymplecticGeometry.MFSet.Family.intChainsPushforward_comp_intChainsMap`,
  `SymplecticGeometry.MFSet.Family.intChainComplexMap_comp_intChainComplexPushforward`,
  `SymplecticGeometry.MFSet.Family.chainsMap_comp_chainsPushforward`: naturality in the
  families.
* `SymplecticGeometry.MFSet.Family.intChainsPushforward_bijective`,
  `SymplecticGeometry.MFSet.Family.isIso_intChainComplexPushforward`,
  `SymplecticGeometry.MFSet.Family.isIso_chainsPushforward`: a morphism of families that is
  bijective on generators induces isomorphisms of chains.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

universe u v v' v'' v'''

namespace MFSet

namespace Family

variable {Y Z W : MFSet.{u}}

section Chains

variable {f : Y ⟶ Z} {f' : Z ⟶ W} {F : Family.{u, v} Y} {G : Family.{u, v'} Z}
  {H : Family.{u, v''} W}

open scoped Classical in
/-- The map of chains over `ℤ` of degree `n` induced by a morphism `φ` of families over a morphism
of MF-sets `f`: it sends the summand of a generator `g` to the summand of its image under `φ`,
through the transport of orientations `PLCell.Iso.orientationEquiv` along the isomorphism of
cells `f.iso g.idx`. -/
def intChainsPushforward (φ : F.HomOver f G) (n : ℕ) : F.intChains n →ₗ[ℤ] G.intChains n :=
  DirectSum.toModule ℤ (F.Generator n) (G.intChains n) fun g =>
    G.intChainsLof (g.pushforward φ) ∘ₗ
      (PLCell.Iso.orientationEquiv (f.iso g.idx) (PLCell.Iso.idxIso _).map_top).toLinearMap

/-- The map of chains induced by a morphism `φ` over `f` sends the summand of a generator `g` to
the summand of its image under `φ`, through the transport of orientations along `f.iso g.idx`. -/
@[simp]
theorem intChainsPushforward_intChainsLof (φ : F.HomOver f G) {n : ℕ} (g : F.Generator n)
    (z : (Y.cell g.idx).orientation ⊤) :
    intChainsPushforward φ n (F.intChainsLof g z) =
      G.intChainsLof (g.pushforward φ)
        (PLCell.Iso.orientationEquiv (f.iso g.idx) (PLCell.Iso.idxIso _).map_top z) := by
  classical
  rw [intChainsPushforward, intChainsLof_def, DirectSum.toModule_lof, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]

variable (F) in
/-- The map of chains induced by the identity morphism of a family over `𝟙 Y` is the identity. -/
@[simp]
theorem intChainsPushforward_id (n : ℕ) :
    intChainsPushforward (HomOver.id F) n = LinearMap.id :=
  intChains_hom_ext (M := F.intChains n) fun g => LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, intChainsPushforward_intChainsLof, LinearMap.id_comp]
    -- The isomorphism of cells of `𝟙 Y` at `g.idx` is the identity.
    exact F.intChainsLof_congr (Generator.pushforward_id g)
      (heq_of_eq (LinearEquiv.congr_fun
        (PLCell.Iso.orientationEquiv_of_eq_id (id_iso Y g.idx) _) z))

/-- The map of chains induced by a composite of morphisms of families over `f` and `f'` is the
composite of the maps of chains. -/
@[simp]
theorem intChainsPushforward_comp (φ : F.HomOver f G) (ψ : G.HomOver f' H) (n : ℕ) :
    intChainsPushforward (φ.comp ψ) n = intChainsPushforward ψ n ∘ₗ intChainsPushforward φ n :=
  intChains_hom_ext (M := H.intChains n) fun g => LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      intChainsPushforward_intChainsLof, intChainsPushforward_intChainsLof,
      intChainsPushforward_intChainsLof, PLCell.Iso.orientationEquiv_comp_apply]
    -- The isomorphism of cells of `f ≫ f'` at `g.idx` is the composite of those of `f` and `f'`.
    exact H.intChainsLof_congr (Generator.pushforward_pushforward φ ψ g).symm
      (heq_of_eq (LinearEquiv.congr_fun
        (PLCell.Iso.orientationEquiv_congr (comp_iso f f' g.idx) _ _) z))

/-- The map of chains induced by a morphism of families over `Y`, read over `𝟙 Y`, is the map
of chains `SymplecticGeometry.MFSet.Family.intChainsMap` that it induces. -/
@[simp]
theorem intChainsPushforward_toHomOver {G : Family.{u, v'} Y} (φ : F.Hom G) (n : ℕ) :
    intChainsPushforward φ.toHomOver n = intChainsMap φ n :=
  intChains_hom_ext (M := G.intChains n) fun g => LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, intChainsPushforward_intChainsLof,
      intChainsMap_intChainsLof]
    -- The isomorphism of cells of `𝟙 Y` at `g.idx` is the identity.
    exact G.intChainsLof_congr (Generator.pushforward_toHomOver φ g)
      (heq_of_eq (LinearEquiv.congr_fun
        (PLCell.Iso.orientationEquiv_of_eq_id (id_iso Y g.idx) _) z))

-- The differential sums over the strata of codimension one of a cell; this makes them a
-- `Fintype`.
attribute [local instance] PLCell.fintypeCodimOne in
/-- The maps of chains induced by a morphism of families over a morphism of MF-sets commute with
the differential, since the faces of the image of a generator are the images of its faces, with
the transported coefficients
(`SymplecticGeometry.MFSet.Family.intChainsLof_face_pushforward`). -/
theorem intDifferential_comp_intChainsPushforward (φ : F.HomOver f G) (n : ℕ) :
    G.intDifferential n ∘ₗ intChainsPushforward φ (n + 1) =
      intChainsPushforward φ n ∘ₗ F.intDifferential n := by
  refine intChains_hom_ext (M := G.intChains n) fun g => LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    intChainsPushforward_intChainsLof, intDifferential_intChainsLof, intDifferential_intChainsLof,
    map_finsum _ (Set.toFinite _)]
  -- The strata of codimension one of the cell of `f.map g.idx` are the images of those of the
  -- cell of `g.idx`.
  have htop : (Z.cell (f.map g.idx)).dim ⊤ = (Y.cell g.idx).dim ⊤ := by
    rw [← (f.iso g.idx).idxIso.map_top, PLCell.Iso.dim_idxIso]
  let e : {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1} ≃
      {s : (Z.cell (f.map g.idx)).Idx //
        (Z.cell (f.map g.idx)).dim ⊤ = (Z.cell (f.map g.idx)).dim s + 1} :=
    (f.iso g.idx).idxIso.toEquiv.subtypeEquiv fun s => by
      rw [OrderIso.coe_toEquiv, htop, PLCell.Iso.dim_idxIso]
  refine (finsum_comp_equiv e).symm.trans (finsum_congr fun s => ?_)
  rw [intChainsPushforward_intChainsLof]
  exact intChainsLof_face_pushforward φ g s.val s.property rfl (e s).property z

/-- **Naturality in the families**: for morphisms `Φ` over `f` from `F` to `G` and `Φ'` over `f`
from `F'` to `G'`, and morphisms of families `φ : F.Hom F'` over `Y` and `ψ : G.Hom G'` over `Z`
with `Φ' ∘ φ = ψ ∘ Φ` at every index, the maps of chains over `ℤ` induced by `Φ` and `Φ'` commute
with those induced by `φ` and `ψ`. -/
theorem intChainsPushforward_comp_intChainsMap {F' : Family.{u, v''} Y}
    {G' : Family.{u, v'''} Z} (Φ : F.HomOver f G) (Φ' : F'.HomOver f G') (φ : F.Hom F')
    (ψ : G.Hom G')
    (h : ∀ (i : Y.ι) (x : F.obj i), Φ'.app i (φ.app i x) = ψ.app (f.map i) (Φ.app i x))
    (n : ℕ) :
    intChainsPushforward Φ' n ∘ₗ intChainsMap φ n = intChainsMap ψ n ∘ₗ intChainsPushforward Φ n :=
  intChains_hom_ext (M := G'.intChains n) fun g => LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      intChainsMap_intChainsLof, intChainsPushforward_intChainsLof,
      intChainsPushforward_intChainsLof, intChainsMap_intChainsLof]
    -- The image of `g` under `φ` has the index of `g`, so both orientations are transported
    -- along `f.iso g.idx`.
    exact G'.intChainsLof_congr (Generator.pushforward_map Φ Φ' φ ψ h g) HEq.rfl

open scoped Classical in
/-- If a morphism `φ` of families over a morphism of MF-sets `f` is bijective on the generators
of degree `n`, the map of chains over `ℤ` of degree `n` that it induces is bijective: it is the
direct sum of the transports of orientations along the isomorphisms of cells `f.iso g.idx`,
reindexed along the bijection of generators. -/
theorem intChainsPushforward_bijective (φ : F.HomOver f G) {n : ℕ}
    (hφ : Function.Bijective (Generator.pushforward (n := n) φ)) :
    Function.Bijective (intChainsPushforward φ n) := by
  let σ := Equiv.ofBijective _ hφ
  -- The direct sum of the transports of orientations, whose summands are those of `G` at the
  -- images `σ g` of the generators of `F`.
  let E : F.intChains n →ₗ[ℤ]
      DirectSum (F.Generator n) fun g => (Z.cell (f.map g.idx)).orientation ⊤ :=
    DirectSum.lmap fun g => (PLCell.Iso.orientationEquiv (f.iso g.idx)
      (PLCell.Iso.idxIso _).map_top).toLinearMap
  have hE : Function.Bijective E :=
    ⟨(DirectSum.lmap_injective _).2 fun g => LinearEquiv.injective _,
      (DirectSum.lmap_surjective _).2 fun g => LinearEquiv.surjective _⟩
  -- The reindexing along `σ`.
  let e := (DirectSum.lequivCongrLeft ℤ (M := fun k : G.Generator n => (Z.cell k.idx).orientation ⊤)
    σ.symm).symm
  suffices h : e.toLinearMap ∘ₗ E = intChainsPushforward φ n by
    rw [← h, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
    exact e.bijective.comp hE
  refine intChains_hom_ext fun g => LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    intChainsPushforward_intChainsLof, LinearEquiv.coe_toLinearMap, intChainsLof_def,
    intChainsLof_def, DirectSum.lmap_lof, LinearEquiv.coe_toLinearMap]
  exact DirectSum.lequivCongrLeft_symm_lof ℤ (h := σ.symm) (k := g)

end Chains

/-! ### The map of complexes over `ℤ` -/

section Complex

variable {f : Y ⟶ Z} {f' : Z ⟶ W} {F : Family.{u, v} Y} {G : Family.{u, v} Z}
  {H : Family.{u, v} W}

/-- The map of complexes of chains over `ℤ` induced by a morphism `φ` of families over a morphism
of MF-sets, given in degree `n` by `SymplecticGeometry.MFSet.Family.intChainsPushforward`. -/
def intChainComplexPushforward (φ : F.HomOver f G) : F.intChainComplex ⟶ G.intChainComplex :=
  intChainComplexHom (intChainsPushforward φ) (intDifferential_comp_intChainsPushforward φ)

/-- `SymplecticGeometry.MFSet.Family.intChainComplexPushforward` unfolded. -/
theorem intChainComplexPushforward_def (φ : F.HomOver f G) :
    intChainComplexPushforward φ =
      intChainComplexHom (intChainsPushforward φ) (intDifferential_comp_intChainsPushforward φ) :=
  (rfl)

/-- The map of complexes of chains over `ℤ` induced by `φ` is, in degree `n`,
`SymplecticGeometry.MFSet.Family.intChainsPushforward`. -/
@[simp]
theorem intChainComplexPushforward_f (φ : F.HomOver f G) (n : ℕ) :
    (intChainComplexPushforward φ).f n = ModuleCat.ofHom (intChainsPushforward φ n) :=
  intChainComplexHom_f _ _ n

variable (F) in
/-- The map of complexes of chains over `ℤ` induced by the identity morphism of a family over
`𝟙 Y` is the identity. -/
@[simp]
theorem intChainComplexPushforward_id :
    intChainComplexPushforward (HomOver.id F) = 𝟙 F.intChainComplex := by
  rw [intChainComplexPushforward_def, ← intChainComplexHom_id]
  congr 1
  exact funext (intChainsPushforward_id F)

/-- The map of complexes of chains over `ℤ` induced by a composite of morphisms of families over
`f` and `f'` is the composite of the maps of complexes. -/
@[simp, reassoc]
theorem intChainComplexPushforward_comp (φ : F.HomOver f G) (ψ : G.HomOver f' H) :
    intChainComplexPushforward (φ.comp ψ) =
      intChainComplexPushforward φ ≫ intChainComplexPushforward ψ := by
  rw [intChainComplexPushforward_def, intChainComplexPushforward_def,
    intChainComplexPushforward_def, intChainComplexHom_comp]
  congr 1
  exact funext (intChainsPushforward_comp φ ψ)

/-- The map of complexes of chains over `ℤ` induced by a morphism of families over `Y`, read over
`𝟙 Y`, is the map of complexes `SymplecticGeometry.MFSet.Family.intChainComplexMap` that it
induces. -/
@[simp]
theorem intChainComplexPushforward_toHomOver {G : Family.{u, v} Y} (φ : F ⟶ G) :
    intChainComplexPushforward (Hom.toHomOver φ) = intChainComplexMap φ := by
  rw [intChainComplexPushforward_def, intChainComplexMap_def]
  congr 1
  exact funext (intChainsPushforward_toHomOver φ)

/-- **Naturality in the families**: for morphisms `Φ` over `f` from `F` to `G` and `Φ'` over `f`
from `F'` to `G'`, and morphisms of families `φ : F ⟶ F'` over `Y` and `ψ : G ⟶ G'` over `Z`
with `Φ' ∘ φ = ψ ∘ Φ` at every index, the maps of complexes over `ℤ` induced by `Φ` and `Φ'`
commute with those induced by `φ` and `ψ`. -/
@[reassoc]
theorem intChainComplexMap_comp_intChainComplexPushforward {F' : Family.{u, v} Y}
    {G' : Family.{u, v} Z} (Φ : F.HomOver f G) (Φ' : F'.HomOver f G') (φ : F ⟶ F') (ψ : G ⟶ G')
    (h : ∀ (i : Y.ι) (x : F.obj i), Φ'.app i (φ.app i x) = ψ.app (f.map i) (Φ.app i x)) :
    intChainComplexMap φ ≫ intChainComplexPushforward Φ' =
      intChainComplexPushforward Φ ≫ intChainComplexMap ψ := by
  rw [intChainComplexMap_def, intChainComplexMap_def, intChainComplexPushforward_def,
    intChainComplexPushforward_def, intChainComplexHom_comp, intChainComplexHom_comp]
  congr 1
  exact funext (intChainsPushforward_comp_intChainsMap Φ Φ' φ ψ h)

/-- If a morphism `φ` of families over a morphism of MF-sets is bijective on the generators of
every degree, the map of complexes of chains over `ℤ` that it induces is an isomorphism
(`SymplecticGeometry.MFSet.Family.intChainsPushforward_bijective`). -/
theorem isIso_intChainComplexPushforward (φ : F.HomOver f G)
    (hφ : ∀ n, Function.Bijective (Generator.pushforward (n := n) φ)) :
    IsIso (intChainComplexPushforward φ) := by
  have (n : ℕ) : IsIso ((intChainComplexPushforward φ).f n) := by
    rw [intChainComplexPushforward_f]
    exact (LinearEquiv.ofBijective _
      (intChainsPushforward_bijective φ (hφ n))).toModuleIso.isIso_hom
  exact HomologicalComplex.Hom.isIso_of_components _

/-! ### The map of complexes over a commutative ring -/

section Chains

open scoped TensorProduct

universe w

variable {R : Type w} [CommRing R]

variable (R) in
/-- The map of complexes of chains over a commutative ring `R` induced by a morphism `φ` of
families over a morphism of MF-sets: the base change to `R` of
`SymplecticGeometry.MFSet.Family.intChainComplexPushforward`, its image under
`ModuleCat.baseChange`. -/
@[expose]
def chainsPushforward (φ : F.HomOver f G) : F.chains R ⟶ G.chains R :=
  ((ModuleCat.baseChange ℤ R).mapHomologicalComplex _).map (intChainComplexPushforward φ)

variable (R) in
/-- `SymplecticGeometry.MFSet.Family.chainsPushforward` unfolded. -/
theorem chainsPushforward_def (φ : F.HomOver f G) :
    chainsPushforward R φ =
      ((ModuleCat.baseChange ℤ R).mapHomologicalComplex _).map (intChainComplexPushforward φ) :=
  (rfl)

variable (R) in
/-- The map of chains over `R` induced by `φ`, in degree `n`, is the base change of
`SymplecticGeometry.MFSet.Family.intChainsPushforward`. -/
@[simp]
theorem chainsPushforward_f (φ : F.HomOver f G) (n : ℕ) :
    (chainsPushforward R φ).f n = ModuleCat.ofHom ((intChainsPushforward φ n).baseChange R) := by
  rw [chainsPushforward_def, Functor.mapHomologicalComplex_map_f, intChainComplexPushforward_f,
    ModuleCat.baseChange_map_ofHom]

/-- The map of chains over `R` induced by a morphism `φ` over `f` on an element `x` is the base
change of the map of chains over `ℤ` at `x`. -/
theorem chainsPushforward_f_apply (φ : F.HomOver f G) (n : ℕ) (x : R ⊗[ℤ] F.intChains n) :
    ((chainsPushforward R φ).f n).hom x = (intChainsPushforward φ n).baseChange R x := by
  rw [chainsPushforward_f, ModuleCat.hom_ofHom]

variable (R) in
/-- The map of chains over `R` induced by a morphism `φ` over `f` sends the summand of a
generator `g` to the summand of its image under `φ`, through the base change of the transport of
orientations along `f.iso g.idx`. -/
theorem chainsPushforward_f_chainsLof (φ : F.HomOver f G) {n : ℕ} (g : F.Generator n) :
    ((chainsPushforward R φ).f n).hom ∘ₗ chainsLof R g =
      chainsLof R (g.pushforward φ) ∘ₗ
        (PLCell.Iso.orientationEquiv (f.iso g.idx)
          (PLCell.Iso.idxIso _).map_top).toLinearMap.baseChange R := by
  rw [chainsPushforward_f, ModuleCat.hom_ofHom]
  exact baseChange_comp_chainsLof _ (LinearMap.ext (intChainsPushforward_intChainsLof φ g))

variable (R) in
/-- The base change of the map of chains over `ℤ` induced by a morphism `φ` over `f`, which is
the map of chains over `R` (`SymplecticGeometry.MFSet.Family.chainsPushforward_f`), sends an
element of the summand of a generator `g` to its image under the base change of the transport of
orientations along `f.iso g.idx`, in the summand of the image of `g` under `φ`. -/
@[simp]
theorem baseChange_intChainsPushforward_chainsLof (φ : F.HomOver f G) {n : ℕ}
    (g : F.Generator n) (x : R ⊗[ℤ] (Y.cell g.idx).orientation ⊤) :
    (intChainsPushforward φ n).baseChange R (chainsLof R g x) =
      chainsLof R (g.pushforward φ)
        ((PLCell.Iso.orientationEquiv (f.iso g.idx)
          (PLCell.Iso.idxIso _).map_top).toLinearMap.baseChange R x) :=
  baseChange_chainsLof _ (LinearMap.ext (intChainsPushforward_intChainsLof φ g)) x

/-- The base change of the map of chains over `ℤ` induced by a morphism `φ` over `f` sends
`r ⊗ z` in the summand of a generator `g` to `r ⊗` the transport of `z` along `f.iso g.idx`, in
the summand of the image of `g` under `φ`. -/
theorem baseChange_intChainsPushforward_chainsLof_tmul (φ : F.HomOver f G) {n : ℕ}
    (g : F.Generator n) (r : R) (z : (Y.cell g.idx).orientation ⊤) :
    (intChainsPushforward φ n).baseChange R (chainsLof R g (r ⊗ₜ z)) =
      chainsLof R (g.pushforward φ)
        (r ⊗ₜ PLCell.Iso.orientationEquiv (f.iso g.idx) (PLCell.Iso.idxIso _).map_top z) := by
  rw [baseChange_intChainsPushforward_chainsLof, LinearMap.baseChange_tmul,
    LinearEquiv.coe_toLinearMap]

variable (F R) in
/-- The map of chains over `R` induced by the identity morphism of a family over `𝟙 Y` is the
identity. -/
@[simp]
theorem chainsPushforward_id : chainsPushforward R (HomOver.id F) = 𝟙 (F.chains R) := by
  rw [chainsPushforward_def, intChainComplexPushforward_id, CategoryTheory.Functor.map_id]
  -- The chains over `R` are the image of the chains over `ℤ`
  -- (`chains_eq_mapHomologicalComplex`), by definition.
  rfl

variable (R) in
/-- The map of chains over `R` induced by a composite of morphisms of families over `f` and `f'`
is the composite of the maps of chains. -/
@[simp, reassoc]
theorem chainsPushforward_comp (φ : F.HomOver f G) (ψ : G.HomOver f' H) :
    chainsPushforward R (φ.comp ψ) = chainsPushforward R φ ≫ chainsPushforward R ψ := by
  rw [chainsPushforward_def, intChainComplexPushforward_comp, CategoryTheory.Functor.map_comp]
  -- The chains over `R` are the image of the chains over `ℤ`
  -- (`chains_eq_mapHomologicalComplex`), by definition.
  rfl

variable (R) in
/-- Morphisms of families `φ` over `f` and `ψ` over `f'` with `f = f'`, whose maps agree at every
element up to the types of their targets, induce the same map of chains over `R`. -/
theorem chainsPushforward_congr {f₁ : Y ⟶ Z} (hf : f = f₁) (φ : F.HomOver f G)
    (ψ : F.HomOver f₁ G) (h : ∀ (i : Y.ι) (x : F.obj i), φ.app i x ≍ ψ.app i x) :
    chainsPushforward R φ = chainsPushforward R ψ := by
  subst hf
  rw [HomOver.ext fun i x => eq_of_heq (h i x)]

variable (R) in
/-- The map of chains over `R` induced by a morphism of families over `Y`, read over `𝟙 Y`, is the
map of chains `SymplecticGeometry.MFSet.Family.chainsMap` that it induces. -/
@[simp]
theorem chainsPushforward_toHomOver {G : Family.{u, v} Y} (φ : F ⟶ G) :
    chainsPushforward R (Hom.toHomOver φ) = chainsMap R φ := by
  rw [chainsPushforward_def, intChainComplexPushforward_toHomOver, chainsMap_def]

variable (R) in
/-- **Naturality in the families**: for morphisms `Φ` over `f` from `F` to `G` and `Φ'` over `f`
from `F'` to `G'`, and morphisms of families `φ : F ⟶ F'` over `Y` and `ψ : G ⟶ G'` over `Z`
with `Φ' ∘ φ = ψ ∘ Φ` at every index, the maps of chains over `R` induced by `Φ` and `Φ'` commute
with those induced by `φ` and `ψ`. -/
@[reassoc]
theorem chainsMap_comp_chainsPushforward {F' : Family.{u, v} Y} {G' : Family.{u, v} Z}
    (Φ : F.HomOver f G) (Φ' : F'.HomOver f G') (φ : F ⟶ F') (ψ : G ⟶ G')
    (h : ∀ (i : Y.ι) (x : F.obj i), Φ'.app i (φ.app i x) = ψ.app (f.map i) (Φ.app i x)) :
    chainsMap R φ ≫ chainsPushforward R Φ' = chainsPushforward R Φ ≫ chainsMap R ψ := by
  rw [chainsMap_def, chainsMap_def, chainsPushforward_def, chainsPushforward_def]
  -- The composites are taken in `F.chains R ⟶ G'.chains R`, which is the image of the complexes
  -- over `ℤ` only by definition (`chains_eq_mapHomologicalComplex`), so `rw` cannot fold them
  -- with `Functor.map_comp`; `exact` unifies up to that unfolding.
  exact (CategoryTheory.Functor.map_comp _ _ _).symm.trans <|
    (congrArg _ (intChainComplexMap_comp_intChainComplexPushforward Φ Φ' φ ψ h)).trans
      (CategoryTheory.Functor.map_comp _ _ _)

variable (R) in
/-- The map of chains over `R` induced by the composite of a morphism of families `φ` over `Y`
with a morphism `ψ` over `f` is the map of chains of `φ` followed by that of `ψ`. -/
@[simp, reassoc]
theorem chainsPushforward_compHomOver {F' : Family.{u, v} Y} (φ : F ⟶ F') (ψ : F'.HomOver f G) :
    chainsPushforward R (Hom.compHomOver φ ψ) = chainsMap R φ ≫ chainsPushforward R ψ := by
  rw [chainsMap_comp_chainsPushforward R (Hom.compHomOver φ ψ) ψ φ (𝟙 G) fun i x => by simp,
    chainsMap_id, CategoryTheory.Category.comp_id]

variable (R) in
/-- If a morphism `φ` of families over a morphism of MF-sets is bijective on the generators of
every degree, the map of complexes of chains over a commutative ring `R` that it induces is an
isomorphism, as the base change of the isomorphism over `ℤ`
(`SymplecticGeometry.MFSet.Family.isIso_intChainComplexPushforward`). -/
theorem isIso_chainsPushforward (φ : F.HomOver f G)
    (hφ : ∀ n, Function.Bijective (Generator.pushforward (n := n) φ)) :
    IsIso (chainsPushforward R φ) := by
  have := isIso_intChainComplexPushforward φ hφ
  rw [chainsPushforward_def]
  exact Functor.map_isIso _ _

end Chains

end Complex

end Family

end MFSet

end SymplecticGeometry

end
