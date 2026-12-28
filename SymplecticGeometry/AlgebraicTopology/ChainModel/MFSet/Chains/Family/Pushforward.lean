/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.HomOver

/-!
# Pushforward of chains over `ℤ` along a morphism of families over a morphism of MF-sets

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

The definitions and proofs follow those of `SymplecticGeometry.MFSet.intChainsPushforward`,
`SymplecticGeometry.MFSet.intDifferential_comp_intChainsPushforward` and
`SymplecticGeometry.MFSet.intChainComplexPushforward`, for the families of continuous maps from
the cells, with the image of generators `SymplecticGeometry.MFSet.Family.Generator.pushforward`
in place of `SymplecticGeometry.MFSet.CellMapFamily.pushforward`.

## Main definitions

* `SymplecticGeometry.MFSet.Family.intChainsPushforward`: the maps of chains over `ℤ` induced by
  a morphism of families over a morphism of MF-sets.
* `SymplecticGeometry.MFSet.Family.intChainComplexPushforward`: the map of complexes over `ℤ`
  that they give.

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

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

universe u v v' v''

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

end Complex

end Family

end MFSet

end SymplecticGeometry

end
