/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import SymplecticGeometry.Topology.Sheaves.Restrict
public import SymplecticGeometry.Geometry.Manifold.IsManifold.InteriorBoundary
import SymplecticGeometry.Topology.LocallyConstant.DenseExtend
import SymplecticGeometry.Topology.Sheaves.LocallyConstant.ConstantSheaf
import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Pushforward
import TauCeti.Geometry.Manifold.Boundary.Invariance

/-!
# Pushing a sheaf forward from the interior of a manifold with corners

Let `M` be a space charted with corners `I` on a finite-dimensional real normed space `E`, and
let `G` be a sheaf of `k`-modules on its interior `M°`, and `A` a `k`-module. Suppose that every
point of `M` has an open neighbourhood `U` such that `G` is constant with value `A` on `U ∩ M°`.
Then the pushforward of `G` along the inclusion `M° → M` is locally constant with value `A`
(`ModelWithCorners.isLocallyConstantIn_pushforward_interior`).

The point is that `M°` is dense in `M`, and that in a chart every point of `M` has arbitrarily
small neighbourhoods whose interior points form a preconnected set
(`ModelWithCorners.exists_isOpen_isPreconnected_inter_interior_of_chart`): a locally constant
function on `V ∩ M°`, for an open `V ⊆ U`, then extends uniquely to a locally constant function on
`V` (`TopCat.Hom.isIso_locallyConstantModuleCatComap`). So on `U`, the pushforward of the
constant sheaf of `U ∩ M°` is the constant sheaf of `U`.

The proof is that of `SymplecticGeometry.orientationSheaf_isLocallyConstant`, with the
constancy of the sheaf on the traces of neighbourhoods on `M°` taken as a hypothesis.
-/

public section

open CategoryTheory Limits TopologicalSpace Topology

universe w

namespace ModelWithCorners

variable {k : Type w} [Ring k] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] {A : Type w} [AddCommGroup A]
  [Module k A]

/-- **The pushforward from the interior of a sheaf that is constant near each point.** Let `M`
have charts on `H`, modelled with corners by `I` on a real normed space `E` of finite dimension,
and let `G` be a sheaf of `k`-modules on the interior `M°` and `A` a `k`-module. If every point of
`M` has an open neighbourhood `U` such that the restriction of `G` to `U ∩ M°` is isomorphic to
the constant sheaf `A`, then the pushforward of `G` along the inclusion `M° → M` is locally
constant with value `A`. -/
theorem isLocallyConstantIn_pushforward_interior
    (G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of (I.interior M)))
    (hG : ∀ x : M, ∃ U : Opens (TopCat.of M), x ∈ U ∧
      Nonempty (((Opens.map (Opens.inclusion' (X := TopCat.of M) (I.interiorOpens M))).obj
          U).sheafRestrict.obj G ≅
        (constantSheaf (Opens.grothendieckTopology (TopCat.of ((Opens.map
          (Opens.inclusion' (X := TopCat.of M) (I.interiorOpens M))).obj U)))
          (ModuleCat.{w} k)).obj
          (ModuleCat.of k A))) :
    ((TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (Opens.inclusion' (X := TopCat.of M) (I.interiorOpens M))).obj G).IsLocallyConstantIn
      (Opens.grothendieckTopology (TopCat.of M))
      (ObjectProperty.singleton (ModuleCat.of k A)).isoClosure := by
  rw [Sheaf.isLocallyConstantIn_opensGrothendieckTopology_iff']
  intro x
  obtain ⟨U, hxU, ⟨e⟩⟩ := hG x
  let ι : TopCat.of (I.interior M) ⟶ TopCat.of M :=
    Opens.inclusion' (X := TopCat.of M) (I.interiorOpens M)
  let g : TopCat.of ((Opens.map ι).obj U) ⟶ TopCat.of U :=
    TopCat.ofHom (ι.hom.restrictPreimage U)
  have hι : IsOpenEmbedding ι := Opens.isOpenEmbedding (X := TopCat.of M) (I.interiorOpens M)
  have hrange : Set.range ι = I.interior M := Subtype.range_val
  -- `U ∩ M°` is dense in `U`, and the points of `U` have arbitrarily small neighbourhoods whose
  -- interior points form a preconnected set, so locally constant functions extend from `U ∩ M°`
  have hg : IsIso (g.locallyConstantModuleCatComap k A) := by
    refine TopCat.Hom.isIso_locallyConstantModuleCatComap k A g
      (hι.restrictPreimage (U : Set M)).isInducing ?_ ?_
    · -- Mathlib has no lemma for the coercion of `ContinuousMap.restrictPreimage`, so this
      -- unfolds `g` to `Set.restrictPreimage`
      change Dense (Set.range ((U : Set M).restrictPreimage ι))
      rw [Set.range_restrictPreimage, hrange]
      exact I.dense_interior_of_finiteDimensional.preimage U.isOpen.isOpenMap_subtypeVal
    · refine U.isOpen.exists_isPreconnected_inter_range_restrictPreimage fun y s hs ↦ ?_
      obtain ⟨V, hVs, hV, hyV, hVc⟩ := I.exists_isOpen_isPreconnected_inter_interior_of_chart y
        (fun _ hz ↦ I.mem_interior_iff_extChartAt_mem_interior_range_of_finiteDimensional hz) hs
      exact ⟨V, hV.mem_nhds hyV, hVs, by rw [hrange]; exact hVc⟩
  exact ⟨U, hxU, ModuleCat.of k A,
    ObjectProperty.le_isoClosure _ _ (ObjectProperty.ofObj_apply _ ()),
    ⟨(Opens.pushforwardCompSheafRestrictIsoRestrictPreimage ι U _).app _ ≪≫
      (TopCat.Sheaf.pushforward _ g).mapIso
        (e ≪≫ TopCat.constantSheafIsoLocallyConstantModuleCat _ k A) ≪≫
      (asIso (g.locallyConstantModuleCatComap k A)).symm ≪≫
      (TopCat.constantSheafIsoLocallyConstantModuleCat _ k A).symm⟩⟩

end ModelWithCorners

end
