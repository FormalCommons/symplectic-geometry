/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.ImplicitAtlas.PullbackFace
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.ImplicitAtlas.PullbackIsoLE

/-!
# The pullback of an implicit atlas on a flow category diagram

For a map `f : Y ⟶ Z` of semisimplicial sets and an implicit atlas `𝒜` on a flow category
diagram `D` over `Z` [Pardon2016, Definition 7.2.4], this file assembles the implicit atlas
`𝒜.pullback f` on the pullback diagram `D.pullback f` from the pieces built in
`FlowCategory/ImplicitAtlas/Pullback.lean`, `PullbackIsoLE.lean` and `PullbackFace.lean`.

## Main definitions and results

* `FlowCategoryDiagram.ImplicitAtlas.pullback 𝒜 f`: the implicit atlas on `D.pullback f` whose
  index set at a triple `t` is `𝒜.Abar (t.map f)`, and whose atlas over a stratum `s` is that of
  `𝒜` over the image of `s` under `FlowModule.strataPullbackOrderIso`, relabelled along
  `FlowModule.strataPullbackAtlasIndexEquiv`, with its poset changed along
  `FlowModule.iicPullbackOrderIso s` and moved onto the closed stratum of `s` along
  `pullbackHomeomorph s` (`pullbackAtlas`, `pullbackStrat`, `pullbackOrientation`). Its three
  compatibilities are `pullbackIsoLE`, `pullbackIsoFace` and `pullbackIsoProd`.
* `Abar_pullback`, `Γ_pullback`, `E_pullback`, `ρ_pullback`, `T_pullback`, `act_pullback`,
  `atlas_pullback`, `strat_pullback`, `orientation_pullback`, `isoLE_pullback`,
  `isoFace_pullback` and `isoProd_pullback`: the fields of `𝒜.pullback f`.

`FlowCategoryDiagram.pullback` has no laws along the identity or a composite of maps, so none is
stated for `ImplicitAtlas.pullback` either.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory Set TauCeti TauCeti.ImplicitAtlasWithBoundary

universe w

namespace SymplecticGeometry

namespace FlowCategoryDiagram

namespace ImplicitAtlas

open FlowModule (strataPullbackAtlasIndexEquiv)

variable {Z Y : SemiSSet.{w}} {D : FlowCategoryDiagram.{w, w, w} Z} {k : Type w} [CommRing k]
  (𝒜 : D.ImplicitAtlas k) (f : Y ⟶ Z)

open Classical in
/-- The **pullback** of an implicit atlas `𝒜` on `D` along a map `f : Y ⟶ Z` of semisimplicial
sets: the implicit atlas on `D.pullback f` with index set `𝒜.Abar (t.map f)` at a triple `t`,
whose atlas over a stratum `s` is that of `𝒜` over the image of `s`
(`FlowModule.strataPullbackOrderIso`), relabelled along the identification
`FlowModule.strataPullbackAtlasIndexEquiv` of index sets, with its poset of strata changed along
`FlowModule.iicPullbackOrderIso s` and moved onto the closed stratum of `s`, with its
stratification, local model and orientation data carried along (`pullbackAtlas`,
`pullbackStrat`, `pullbackOrientation`). Its three compatibilities are those of `𝒜` along the
images under `f` of the strata, face maps and product maps (`pullbackIsoLE`, `pullbackIsoFace`,
`pullbackIsoProd`). -/
@[reducible, expose]
noncomputable def pullback : (D.pullback f).ImplicitAtlas k where
  Abar t := 𝒜.Abar (t.map f)
  Γ t s a := 𝒜.Γ (t.map f) (D.X.strataPullbackOrderIso f _ t s)
    (strataPullbackAtlasIndexEquiv s 𝒜.Abar a)
  group _ _ _ := 𝒜.group _ _ _
  finite _ _ _ := 𝒜.finite _ _ _
  E t s a := 𝒜.E (t.map f) (D.X.strataPullbackOrderIso f _ t s)
    (strataPullbackAtlasIndexEquiv s 𝒜.Abar a)
  normedAddCommGroup _ _ _ := 𝒜.normedAddCommGroup _ _ _
  normedSpace _ _ _ := 𝒜.normedSpace _ _ _
  finiteDimensional _ _ _ := 𝒜.finiteDimensional _ _ _
  ρ t s a := 𝒜.ρ (t.map f) (D.X.strataPullbackOrderIso f _ t s)
    (strataPullbackAtlasIndexEquiv s 𝒜.Abar a)
  T t s I := 𝒜.T (t.map f) (D.X.strataPullbackOrderIso f _ t s)
    (I.map (strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding)
  topologicalSpace _ _ _ := 𝒜.topologicalSpace _ _ _
  t2Space _ _ _ := 𝒜.t2Space _ _ _
  act t s := TauCeti.ImplicitAtlas.relabelAct (strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding
    (𝒜.act (t.map f) (D.X.strataPullbackOrderIso f _ t s))
  atlas _ s := 𝒜.pullbackAtlas f s
  strat _ s := 𝒜.pullbackStrat f s
  baseStratum_strat _ s := 𝒜.baseStratum_pullbackStrat f s
  isCornerChartedOn_regLocus _ s I := 𝒜.isCornerChartedOn_regLocus_pullback f s I
  orientation _ s := 𝒜.pullbackOrientation f s
  orientation_model _ s := 𝒜.pullbackOrientation_model f s
  iUnion_footprint_inclusion h := 𝒜.iUnion_footprint_pullbackAtlas_inclusion f h
  isoLE h := 𝒜.pullbackIsoLE f h
  iUnion_footprint_faceInclusion h s := 𝒜.iUnion_footprint_pullback_faceInclusion f h s
  isoFace h s := 𝒜.pullbackIsoFace f h s
  iUnion_footprint_prodInclusion h s₁ s₂ := 𝒜.iUnion_footprint_pullback_prodInclusion f h s₁ s₂
  isoProd h s₁ s₂ := 𝒜.pullbackIsoProd f h s₁ s₂

variable {t : Triple (D.pullback f).P} (s : (D.pullback f).strata t)

lemma Abar_pullback (t : Triple (D.pullback f).P) : (𝒜.pullback f).Abar t = 𝒜.Abar (t.map f) :=
  (rfl)

lemma Γ_pullback (a : Stratum.atlasIndex (fun u ↦ 𝒜.Abar (u.map f)) s.val) :
    (𝒜.pullback f).Γ t s a = 𝒜.Γ (t.map f) (D.X.strataPullbackOrderIso f _ t s)
      (strataPullbackAtlasIndexEquiv s 𝒜.Abar a) :=
  (rfl)

lemma E_pullback (a : Stratum.atlasIndex (fun u ↦ 𝒜.Abar (u.map f)) s.val) :
    (𝒜.pullback f).E t s a = 𝒜.E (t.map f) (D.X.strataPullbackOrderIso f _ t s)
      (strataPullbackAtlasIndexEquiv s 𝒜.Abar a) :=
  (rfl)

lemma ρ_pullback (a : Stratum.atlasIndex (fun u ↦ 𝒜.Abar (u.map f)) s.val) :
    (𝒜.pullback f).ρ t s a = 𝒜.ρ (t.map f) (D.X.strataPullbackOrderIso f _ t s)
      (strataPullbackAtlasIndexEquiv s 𝒜.Abar a) :=
  (rfl)

lemma T_pullback (I : Finset (Stratum.atlasIndex (fun u ↦ 𝒜.Abar (u.map f)) s.val)) :
    (𝒜.pullback f).T t s I = 𝒜.T (t.map f) (D.X.strataPullbackOrderIso f _ t s)
      (I.map (strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding) :=
  (rfl)

lemma act_pullback :
    (𝒜.pullback f).act t s =
      TauCeti.ImplicitAtlas.relabelAct (strataPullbackAtlasIndexEquiv s 𝒜.Abar).toEmbedding
        (𝒜.act (t.map f) (D.X.strataPullbackOrderIso f _ t s)) :=
  (rfl)

/-- The atlas of the pullback over a stratum `s` is `pullbackAtlas f s`: that of `𝒜` over the
image of `s`, relabelled and moved onto the closed stratum of `s` (`pullbackAtlas_def`). -/
lemma atlas_pullback : (𝒜.pullback f).atlas t s = 𝒜.pullbackAtlas f s :=
  (rfl)

/-- The stratification of the atlas of the pullback over a stratum `s` is `pullbackStrat f s`
(`pullbackStrat_def`). -/
lemma strat_pullback : (𝒜.pullback f).strat t s = 𝒜.pullbackStrat f s :=
  (rfl)

/-- The orientation data of the atlas of the pullback over a stratum `s` are
`pullbackOrientation f s` (`pullbackOrientation_def`). -/
lemma orientation_pullback : (𝒜.pullback f).orientation t s = 𝒜.pullbackOrientation f s :=
  (rfl)

/-- The first compatibility of the pullback, for strata `s ≤ s'`, is `pullbackIsoLE f h`, whose
order isomorphism `iicPullbackOrderIso_pullbackIsoLE_orderIso_apply` describes. -/
lemma isoLE_pullback {s s' : (D.pullback f).strata t} (h : s ≤ s') :
    (𝒜.pullback f).isoLE h = 𝒜.pullbackIsoLE f h :=
  (rfl)

/-- The second compatibility of the pullback, for a face map `h`, is `pullbackIsoFace f h s`,
whose order isomorphism `pullbackIsoFace_orderIso` gives. -/
lemma isoFace_pullback {t t' : Triple (D.pullback f).P} {n : ℕ} (h : t.IsFace n t')
    (s : (D.pullback f).strata t') :
    (𝒜.pullback f).isoFace h s = 𝒜.pullbackIsoFace f h s :=
  (rfl)

/-- The third compatibility of the pullback, for a product map `h`, is
`pullbackIsoProd f h s₁ s₂`, whose order isomorphism `pullbackIsoProd_orderIso` gives. -/
lemma isoProd_pullback {t t₁ t₂ : Triple (D.pullback f).P} (h : t.IsProd t₁ t₂)
    (s₁ : (D.pullback f).strata t₁) (s₂ : (D.pullback f).strata t₂) :
    (𝒜.pullback f).isoProd h s₁ s₂ = 𝒜.pullbackIsoProd f h s₁ s₂ :=
  (rfl)

end ImplicitAtlas

end FlowCategoryDiagram

end SymplecticGeometry

end
