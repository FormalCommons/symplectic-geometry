/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Category.TopCat.Proper
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Comparison
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Restrict.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.TopInclusion
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.RestrictPushforward
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.Transport
public import SymplecticGeometry.Topology.Sheaves.KPresheaf.Pushforward
import all TauCeti.Topology.ImplicitAtlas.Boundary.Basic
import all TauCeti.Topology.ImplicitAtlas.CellLike.Basic
import all TauCeti.Topology.ImplicitAtlas.Shrinking

/-!
# The closed stratum of a boundary face in the boundary partial complexes

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` of virtual dimension
`d` by a finite preorder `S` with boundary faces `∂S`, and `s ∈ ∂S` a boundary face with
`d = dim s + 1`. The closed stratum `X^≤s` lies in `∂X`, and the boundary stratification
`τ = σ.boundaryStratification` of the boundary atlas `𝒜.boundaryAtlas`
(`CellLike/Boundary/Basic.lean`) cuts it out of the boundary atlas as Tau Ceti's restriction
`τ.restrictAtlas ⟨s, hs⟩`, which is isomorphic to the transport of `σ.restrictAtlas s`
(`boundaryRestrictAtlasIso`, `CellLike/Boundary/Restrict/Basic.lean`). Following Pardon (§6.2),
this file maps the virtual complex of `σ.restrictAtlas s` into the flag total of the boundary
partial complexes of `𝒜`, the source of the boundary chain map of the cone in
`TauCeti.ImplicitAtlasWithBoundary.absoluteVirtualComplexIsoMappingCone`
(`VirtualComplex/Cone.lean`).

## Main definitions

* `pushforwardBoundaryFaceIso hs`: pushing a K-presheaf on `X^≤s` forward to `X` is pulling it back
  along the inverse of `boundaryRestrictBaseHomeomorph hs`, pushing it forward to `∂X`, and pushing
  that forward to `X`. It is `TopCat.KPresheaf.pushforwardIsoPullbackSymmComp` for these maps.
* `partialVirtualDiagramBoundaryFaceCutInclusion hs k hΓ n B`: the map from the pushforward to `∂X`
  of the interval diagram of partial virtual complexes of the cut `τ.restrictAtlas ⟨s, hs⟩` to that
  of the boundary atlas, `TauCeti.ImplicitAtlas.Core.partialVirtualDiagramPushforwardInclusion`
  for that subthickening.
* `partialVirtualDiagramBoundaryFaceInclusion hs k hΓ n B`: the map from the pushforward along
  `X^≤s → X` of the interval diagram of partial virtual complexes of `σ.restrictAtlas s` to the
  pushforward along `∂X → X` of that of the boundary atlas, both in the virtual dimension `n`. It is
  the composite of `pushforwardBoundaryFaceIso hs`, the map of diagrams of the isomorphism from a
  transport `TauCeti.ImplicitAtlas.Core.Iso.transportPartialVirtualDiagramHom` of
  `boundaryRestrictAtlasIso hs`, and `partialVirtualDiagramBoundaryFaceCutInclusion hs`
  (`partialVirtualDiagramBoundaryFaceInclusion_def`, and at each interval
  `partialVirtualDiagramBoundaryFaceInclusion_app`). In the virtual dimension `d - 1` its target is
  Tau Ceti's `boundaryPartialVirtualDiagram`.
* `virtualComplexBoundaryFaceInclusion hs k hΓ B hdim`: the map of K-presheaves on `X` from the
  pushforward along `X^≤s → X` of the virtual complex `C_vir(−; B)` of `σ.restrictAtlas s`, in its
  virtual dimension `dim s`, to the shift by `1` of the flag total, formed at `d + m_B`, of the
  boundary partial complexes `boundaryPartialComplexDiagram`. It reads the virtual complex in the
  virtual dimension `d - 1`, writes the pushforward of its flag total as the flag total of the
  pushed-forward diagram (`TopCat.KPresheaf.intervalDiagramTotalPushforwardIso`), applies the map
  of flag totals of `partialVirtualDiagramBoundaryFaceInclusion`, and ends with
  `boundaryPartialVirtualDiagramTotalIso` (`Boundary/Comparison.lean`), the identification of the
  flag total of Tau Ceti's boundary diagram with the shift by `1` of the flag total of the boundary
  partial complexes.

## Main results

* `partialVirtualDiagramBoundaryFaceInclusion_comp_boundaryPartialVirtualDiagramι`: in the
  virtual dimension `d - 1`, `partialVirtualDiagramBoundaryFaceInclusion hs` followed by Tau Ceti's
  boundary chain maps `boundaryPartialVirtualDiagramι` is the map of interval diagrams
  `partialVirtualDiagramTopInclusion s` of the closed stratum into `𝒜`
  (`CellLike/TopInclusion.lean`). It holds interval by interval
  (`partialVirtualDiagramBoundaryFaceInclusion_app_comp_boundaryPartialVirtualComplexι`), where
  both sides are induced on invariant chains by maps of deformation spaces that keep each point.
  The proof adapts that of
  `partialVirtualComplexBoundaryIicInclusion_comp_pushforward_map_boundaryPartialVirtualComplexι`
  and `partialVirtualDiagramBoundaryIicInclusion_comp_whiskerRight_boundaryPartialVirtualDiagramι`
  (`CellLike/StratumInclusion.lean`), with `∂X` in place of the boundary of a larger closed
  stratum.
* `virtualComplexBoundaryFaceInclusion_comp_whiskerRight_intervalDiagramTotalMap`: the boundary
  inclusion followed by the shift by `1` of the boundary chain map of the cone (the map of flag
  totals of `boundaryPartialComplexDiagramInclusion`) is `(-1)^d` times the map of flag totals of
  `partialVirtualDiagramBoundaryFaceInclusion` followed by Tau Ceti's boundary chain maps
  `boundaryPartialVirtualDiagramι`, into the virtual complex of `𝒜` in the virtual dimension
  `d - 1`, reindexed to the shift by `1` of that in dimension `d`
  (`TauCeti.ImplicitAtlas.Core.virtualComplexReindexIso`). It follows from the same statement for
  `boundaryPartialVirtualDiagramTotalIso`,
  `boundaryPartialVirtualDiagramTotalIso_hom_comp_whiskerRight_intervalDiagramTotalMap`, where the
  sign `(-1)^d` is the one that `virtualComplexReindexIso_hom_eq` puts between Tau Ceti's
  reindexing of the virtual complex and the flag total of the reindexing of the partial virtual
  diagram.

The cut `τ.restrictAtlas ⟨s, hs⟩` is Tau Ceti's restriction of the boundary atlas to a
subthickening, with the same regular loci, only by definition, so this file imports with
`import all` the modules of Tau Ceti that define `restrictAtlas`, `boundaryAtlas` and
`ImplicitAtlas.Core.restrictRegLocus`, as `CellLike/StratumInclusion.lean` does. For the same
reason the inclusion of the cut is a definition of its own,
`partialVirtualDiagramBoundaryFaceCutInclusion`: the statements of the `_def` and `_app` lemmas of
`partialVirtualDiagramBoundaryFaceInclusion` name it, and only its body unfolds the cut. The
construction follows `partialVirtualDiagramBoundaryIicInclusion` and `pushforwardBoundaryIicIso`
of that file, with `∂X` in place of the boundary of a larger closed stratum.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.2.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Module

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S] [Finite S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS) {s : S}
  (hs : s ∈ bdS) {C : Type*} [Category C] (k : Type u) [CommRing k]
  (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (n : ℤ) (B : Finset A)

/-- **Pushforward from the closed stratum of a boundary face through `∂X`.** For a boundary face
`s`, pushing a K-presheaf on `X^≤s` forward to `X` is, naturally, pulling it back along the
inverse of `boundaryRestrictBaseHomeomorph hs`, pushing it forward to `∂X`, and pushing that
forward along `∂X → X`: the inclusion `X^≤s → X` is the composite of the base homeomorphism and
these inclusions (`TopCat.KPresheaf.pushforwardIsoPullbackSymmComp`). -/
def pushforwardBoundaryFaceIso :
    TopCat.KPresheaf.pushforward (A := C)
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
        (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal ≅
      TopCat.KPresheaf.pullback (X := TopCat.of _) (Y := TopCat.of _)
          (TopCat.ofHom (σ.boundaryRestrictBaseHomeomorph hs).symm.toContinuousMap) ⋙
        TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal
            (σ.boundaryStratification.baseStratum ⁻¹' Iic ⟨s, hs⟩)))
          (isStratification_iff.1 σ.boundaryStratification.isStratification_baseStratum
            _).isProperMap_ofHom_subtypeVal ⋙
        TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal bd))
          𝒜.isClosed_baseBoundary.isProperMap_subtypeVal :=
  TopCat.KPresheaf.pushforwardIsoPullbackSymmComp (X := TopCat.of _) (Y := TopCat.of _)
    (σ.boundaryRestrictBaseHomeomorph hs) _ _ _ (by ext x; simp)

omit [Finite S] in
/-- `pushforwardBoundaryFaceIso` is `TopCat.KPresheaf.pushforwardIsoPullbackSymmComp` for the base
homeomorphism `boundaryRestrictBaseHomeomorph hs` and the inclusions of the base of the cut in
`∂X` and of `∂X` in `X`. -/
theorem pushforwardBoundaryFaceIso_def :
    σ.pushforwardBoundaryFaceIso hs (C := C) =
      TopCat.KPresheaf.pushforwardIsoPullbackSymmComp (X := TopCat.of _) (Y := TopCat.of _)
        (σ.boundaryRestrictBaseHomeomorph hs) _ _ _ (by ext x; simp) :=
  (rfl)

/-- **The cut of a boundary face in the boundary atlas.** For a boundary face `s`, the map from the
pushforward along the inclusion of its base in `∂X` of the interval diagram of partial virtual
complexes of the cut `σ.boundaryStratification.restrictAtlas ⟨s, hs⟩` to that of the boundary atlas
`𝒜.boundaryAtlas`, both in the virtual dimension `n`. It is
`TauCeti.ImplicitAtlas.Core.partialVirtualDiagramPushforwardInclusion` for that subthickening of
the boundary atlas. -/
def partialVirtualDiagramBoundaryFaceCutInclusion :
    (σ.boundaryStratification.restrictAtlas ⟨s, hs⟩).partialVirtualDiagram k hΓ n B ⋙
        TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal
            (σ.boundaryStratification.baseStratum ⁻¹' Iic ⟨s, hs⟩)))
          (isStratification_iff.1 σ.boundaryStratification.isStratification_baseStratum
            _).isProperMap_ofHom_subtypeVal ⟶
      𝒜.boundaryAtlas.partialVirtualDiagram k hΓ n B :=
  -- `σ.boundaryStratification.restrictAtlas ⟨s, hs⟩` is, by definition, Tau Ceti's restriction of
  -- the boundary atlas to a subthickening, and shrinking it to its own regular loci gives it back
  ImplicitAtlas.Core.partialVirtualDiagramPushforwardInclusion
    (𝒜 := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.toCore)
    (hC := σ.boundaryStratification.isSubthickening_preimage_Iic _)
    (hY := σ.boundaryStratification.preimage_stratum_empty_Iic _)
    (σ.boundaryStratification.restrictAtlas ⟨s, hs⟩).toCore.isRegLocusShrinking_regLocus
    (isStratification_iff.1 σ.boundaryStratification.isStratification_baseStratum _) k hΓ n B

/-- **The map of interval diagrams of partial virtual complexes from the closed stratum of a
boundary face to the boundary atlas.** For a boundary face `s`, a finite set `B` of indices and a
virtual dimension `n`, a map from the pushforward along `X^≤s → X` of the interval diagram of
partial virtual complexes of `σ.restrictAtlas s` to the pushforward along `∂X → X` of that of the
boundary atlas `𝒜.boundaryAtlas`. It is the composite of whiskered natural transformations
`pushforwardBoundaryFaceIso hs`, the map of diagrams of the isomorphism of atlases
`boundaryRestrictAtlasIso hs` from a transport
(`TauCeti.ImplicitAtlas.Core.Iso.transportPartialVirtualDiagramHom`), and the inclusion of the cut
in the boundary atlas, `partialVirtualDiagramBoundaryFaceCutInclusion hs`. -/
def partialVirtualDiagramBoundaryFaceInclusion :
    (σ.restrictAtlas s).partialVirtualDiagram k hΓ n B ⋙
        TopCat.KPresheaf.pushforward
          (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
          (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal ⟶
      𝒜.boundaryAtlas.partialVirtualDiagram k hΓ n B ⋙
        TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal bd))
          𝒜.isClosed_baseBoundary.isProperMap_subtypeVal :=
  Functor.whiskerLeft _ (σ.pushforwardBoundaryFaceIso hs).hom ≫
    Functor.whiskerRight
      (Functor.whiskerRight
          ((σ.boundaryRestrictAtlasIso hs).transportPartialVirtualDiagramHom
              (σ.boundaryRestrictAtlasIso_groupEquiv hs)
              (σ.boundaryRestrictAtlasIso_obstructionEquiv hs) k hΓ n B) _ ≫
        σ.partialVirtualDiagramBoundaryFaceCutInclusion hs k hΓ n B)
      (TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal bd))
        𝒜.isClosed_baseBoundary.isProperMap_subtypeVal)

/-- `partialVirtualDiagramBoundaryFaceInclusion` is the composite of `pushforwardBoundaryFaceIso`,
the map of diagrams `transportPartialVirtualDiagramHom` of `boundaryRestrictAtlasIso hs`, and the
inclusion `partialVirtualDiagramBoundaryFaceCutInclusion` of the cut in the boundary atlas. -/
theorem partialVirtualDiagramBoundaryFaceInclusion_def :
    σ.partialVirtualDiagramBoundaryFaceInclusion hs k hΓ n B =
      Functor.whiskerLeft _ (σ.pushforwardBoundaryFaceIso hs).hom ≫
        Functor.whiskerRight
          (Functor.whiskerRight
              ((σ.boundaryRestrictAtlasIso hs).transportPartialVirtualDiagramHom
                  (σ.boundaryRestrictAtlasIso_groupEquiv hs)
                  (σ.boundaryRestrictAtlasIso_obstructionEquiv hs) k hΓ n B) _ ≫
            σ.partialVirtualDiagramBoundaryFaceCutInclusion hs k hΓ n B)
          (TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal bd))
            𝒜.isClosed_baseBoundary.isProperMap_subtypeVal) :=
  (rfl)

/-- The component at an interval of `partialVirtualDiagramBoundaryFaceInclusion` is the component
of `pushforwardBoundaryFaceIso` at the partial virtual complex of `σ.restrictAtlas s`, followed by
the pushforward along `∂X → X` of the pushforward to `∂X` of the component of
`transportPartialVirtualDiagramHom` of `boundaryRestrictAtlasIso hs`, composed with the component
of `partialVirtualDiagramBoundaryFaceCutInclusion hs`. -/
theorem partialVirtualDiagramBoundaryFaceInclusion_app (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    (σ.partialVirtualDiagramBoundaryFaceInclusion hs k hΓ n B).app x =
      (σ.pushforwardBoundaryFaceIso hs).hom.app
          (((σ.restrictAtlas s).partialVirtualDiagram k hΓ n B).obj x) ≫
        (TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal bd))
            𝒜.isClosed_baseBoundary.isProperMap_subtypeVal).map
          ((TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal
              (σ.boundaryStratification.baseStratum ⁻¹' Iic ⟨s, hs⟩)))
              (isStratification_iff.1 σ.boundaryStratification.isStratification_baseStratum
                _).isProperMap_ofHom_subtypeVal).map
            (((σ.boundaryRestrictAtlasIso hs).transportPartialVirtualDiagramHom
              (σ.boundaryRestrictAtlasIso_groupEquiv hs)
              (σ.boundaryRestrictAtlasIso_obstructionEquiv hs) k hΓ n B).app x) ≫
          (σ.partialVirtualDiagramBoundaryFaceCutInclusion hs k hΓ n B).app x) := by
  rw [partialVirtualDiagramBoundaryFaceInclusion_def, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, NatTrans.comp_app,
    Functor.whiskerRight_app]

/-- **The boundary-face inclusion followed by the boundary chain map is the top inclusion.** For a
boundary face `s` and an interval `I ⊆ J ⊆ B`, the component of
`partialVirtualDiagramBoundaryFaceInclusion hs`, in the virtual dimension `d - 1` of the boundary
atlas, followed by Tau Ceti's boundary chain map `boundaryPartialVirtualComplexι`, is the map
`partialVirtualComplexTopInclusion s` of partial virtual complexes of `σ.restrictAtlas s` into those
of `𝒜`, in the same virtual dimension. On each compact set both sides are the invariant chains of
maps of deformation pairs, and on points all the maps of deformation spaces are
`(e, t, x) ↦ (e, t, x)`. -/
theorem partialVirtualDiagramBoundaryFaceInclusion_app_comp_boundaryPartialVirtualComplexι
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    (σ.partialVirtualDiagramBoundaryFaceInclusion hs k hΓ (d - 1) B).app x ≫
        𝒜.boundaryPartialVirtualComplexι k x.unop.fst.val x.unop.snd.property =
      σ.partialVirtualComplexTopInclusion s k (d - 1) x.unop.fst.val x.unop.snd.property := by
  -- the components of the maps of diagrams are typed through the values of the diagrams, which
  -- are the partial virtual complexes only by definition, so they are rewritten up to unfolding;
  -- `partialVirtualDiagramBoundaryFaceCutInclusion` has no public `_def` lemma (see the module
  -- docstring), so it is unfolded here
  rw [partialVirtualDiagramBoundaryFaceInclusion_app]
  erw [ImplicitAtlas.Core.Iso.transportPartialVirtualDiagramHom_app]
  unfold partialVirtualDiagramBoundaryFaceCutInclusion
  erw [ImplicitAtlas.Core.partialVirtualDiagramPushforwardInclusion_app]
  refine NatTrans.ext (funext fun K ↦ ?_)
  -- the source of the boundary chain map is the pushforward of the boundary atlas only after
  -- unfolding `boundaryPartialVirtualComplex`, so its component is put in by unification
  refine (NatTrans.comp_app _ _ _).trans (Eq.trans (congrArg (_ ≫ ·)
    (𝒜.boundaryPartialVirtualComplexι_app k _ _ K)) ?_)
  rw [partialVirtualComplexTopInclusion_app, NatTrans.comp_app, pushforwardBoundaryFaceIso_def]
  -- the pushforward along `∂X → X` is typed with the proof of properness of `Subtype.val`, which
  -- `rw` does not see as that of the map of `TopCat`, so the components are rewritten up to
  -- unfolding
  erw [TopCat.KPresheaf.pushforwardIsoPullbackSymmComp_hom_app_app,
    TopCat.KPresheaf.pushforward_map_app, NatTrans.comp_app,
    TopCat.KPresheaf.pushforward_map_app,
    ImplicitAtlas.Core.Iso.transportPartialVirtualComplexHom_app,
    ImplicitAtlas.Core.partialVirtualComplexPushforwardInclusion_app,
    ImplicitAtlas.Core.partialVirtualComplex_map, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp]
  -- both sides are the invariant chains of a map of deformation pairs; on points all the maps are
  -- `(e, t, x) ↦ (e, t, x)`
  refine congrArg (ImplicitAtlas.invariantChainsFunctor ρ k _ _).map ?_
  refine NatTrans.ext (funext fun W ↦ TopPair.hom_ext_of_fst _
    (ConcreteCategory.ext_apply fun p ↦ ?_))
  erw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app]
  simp only [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
  erw [ImplicitAtlasWithBoundary.deformationBoundaryPairInclusion_app_fst_apply,
    ImplicitAtlas.Core.deformationPairInclusion_app_fst_apply,
    ImplicitAtlas.Core.Iso.transportDeformationPairHom_app_fst_apply,
    ImplicitAtlas.Core.deformationPairRestriction_app_fst_apply,
    ImplicitAtlas.Core.deformationPairPresheafHom_app_app_fst_apply]
  refine Subtype.ext ((ImplicitAtlasWithBoundary.val_deformationBoundaryInclusion _).trans
    (Eq.trans ?_ (σ.val_deformationTopInclusion_apply s _ _ p).symm))
  erw [ImplicitAtlas.Core.val_deformationInclusion_apply,
    ImplicitAtlas.Core.Iso.val_transportDeformationMap_apply]
  simp only [boundaryRestrictAtlasIso_thickeningHomeomorph]
  ext <;> simp

/-- `partialVirtualDiagramBoundaryFaceInclusion_app_comp_boundaryPartialVirtualComplexι` followed
by a further map `h`. It is stated by hand: the two maps meet only after unfolding
`boundaryPartialVirtualComplex`, so `@[reassoc]` would give a left-associated statement. -/
theorem partialVirtualDiagramBoundaryFaceInclusion_app_comp_boundaryPartialVirtualComplexι_assoc
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) {Z}
    (h : 𝒜.partialVirtualComplex k (d - 1) x.unop.fst.val x.unop.snd.property ⟶ Z) :
    (σ.partialVirtualDiagramBoundaryFaceInclusion hs k hΓ (d - 1) B).app x ≫
        𝒜.boundaryPartialVirtualComplexι k x.unop.fst.val x.unop.snd.property ≫ h =
      σ.partialVirtualComplexTopInclusion s k (d - 1) x.unop.fst.val x.unop.snd.property ≫ h :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ h)
    (σ.partialVirtualDiagramBoundaryFaceInclusion_app_comp_boundaryPartialVirtualComplexι hs k hΓ
      B x))

/-- **The boundary-face inclusion followed by the boundary chain maps, as maps of interval
diagrams.** For a boundary face `s` and a finite set `B` of indices, the map of interval diagrams
`partialVirtualDiagramBoundaryFaceInclusion hs`, in the virtual dimension `d - 1`, followed by Tau
Ceti's boundary chain maps `boundaryPartialVirtualDiagramι`, is the map of interval diagrams
`partialVirtualDiagramTopInclusion s` of `σ.restrictAtlas s` into `𝒜`, in the same virtual
dimension. -/
theorem partialVirtualDiagramBoundaryFaceInclusion_comp_boundaryPartialVirtualDiagramι :
    σ.partialVirtualDiagramBoundaryFaceInclusion hs k hΓ (d - 1) B ≫
        𝒜.boundaryPartialVirtualDiagramι k hΓ B =
      σ.partialVirtualDiagramTopInclusion s k hΓ (d - 1) B := by
  -- the target of `partialVirtualDiagramBoundaryFaceInclusion` is the source of the boundary chain
  -- maps only after unfolding `boundaryPartialVirtualDiagram`, so the components are taken apart
  -- by unification
  refine NatTrans.ext (funext fun x ↦ (NatTrans.comp_app _ _ _).trans ?_)
  rw [ImplicitAtlasWithBoundary.boundaryPartialVirtualDiagramι_app,
    partialVirtualDiagramTopInclusion_app]
  exact σ.partialVirtualDiagramBoundaryFaceInclusion_app_comp_boundaryPartialVirtualComplexι hs k hΓ
    B x

/-- `partialVirtualDiagramBoundaryFaceInclusion_comp_boundaryPartialVirtualDiagramι` followed by a
further map `h`. It is stated by hand: the two maps meet only after unfolding
`boundaryPartialVirtualDiagram`, so `@[reassoc]` would give a left-associated statement. -/
theorem partialVirtualDiagramBoundaryFaceInclusion_comp_boundaryPartialVirtualDiagramι_assoc {Z}
    (h : 𝒜.partialVirtualDiagram k hΓ (d - 1) B ⟶ Z) :
    σ.partialVirtualDiagramBoundaryFaceInclusion hs k hΓ (d - 1) B ≫
        𝒜.boundaryPartialVirtualDiagramι k hΓ B ≫ h =
      σ.partialVirtualDiagramTopInclusion s k hΓ (d - 1) B ≫ h :=
  (Category.assoc _ _ _).symm.trans (by
    rw [partialVirtualDiagramBoundaryFaceInclusion_comp_boundaryPartialVirtualDiagramι])

variable {n}

/-- **The virtual complex of the closed stratum of a boundary face in the boundary partial
complexes.** For a boundary face `s` with `d = dim s + 1` and a finite set `B` of indices, the map
of K-presheaves on `X` from the pushforward along `X^≤s → X` of the virtual complex `C_vir(−; B)`
of `σ.restrictAtlas s`, in its virtual dimension `dim s`, to the shift by `1` of the flag total,
formed at `d + m_B`, of the interval diagram of boundary partial complexes of `𝒜`, the source of
the boundary chain map of the cone in `absoluteVirtualComplexIsoMappingCone`. It reads the virtual
complex of `σ.restrictAtlas s` in the virtual dimension `d - 1`, writes the pushforward of its
flag total as the flag total of the pushed-forward diagram, applies the map of flag totals of
`partialVirtualDiagramBoundaryFaceInclusion`, and ends with
`boundaryPartialVirtualDiagramTotalIso`. -/
def virtualComplexBoundaryFaceInclusion (hdim : d = dim s + 1) :
    (TopCat.KPresheaf.pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
        (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal).obj
      ((σ.restrictAtlas s).virtualComplex k hΓ (dim s) B) ⟶
    TopCat.KPresheaf.intervalDiagramTotal (𝒜.boundaryPartialComplexDiagram k hΓ B)
        (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) ⋙
      shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ) :=
  (TopCat.KPresheaf.pushforward _ _).map
      (eqToHom (congrArg (fun n ↦ (σ.restrictAtlas s).virtualComplex k hΓ n B)
        (by rw [hdim]; ring))) ≫
    (TopCat.KPresheaf.intervalDiagramTotalPushforwardIso _ _
        ((σ.restrictAtlas s).partialVirtualDiagram k hΓ (d - 1) B) _).inv ≫
    TopCat.KPresheaf.intervalDiagramTotalMap _
      (σ.partialVirtualDiagramBoundaryFaceInclusion hs k hΓ (d - 1) B) ≫
    (𝒜.boundaryPartialVirtualDiagramTotalIso k hΓ B).hom

/-- `virtualComplexBoundaryFaceInclusion` reads the virtual complex of `σ.restrictAtlas s` in the
virtual dimension `d - 1`, identifies the pushforward of its flag total with the flag total of the
pushed-forward diagram, applies the map of flag totals of
`partialVirtualDiagramBoundaryFaceInclusion`, and ends with
`boundaryPartialVirtualDiagramTotalIso`. -/
theorem virtualComplexBoundaryFaceInclusion_def (hdim : d = dim s + 1) :
    σ.virtualComplexBoundaryFaceInclusion hs k hΓ B hdim =
      (TopCat.KPresheaf.pushforward _ _).map
          (eqToHom (congrArg (fun n ↦ (σ.restrictAtlas s).virtualComplex k hΓ n B)
            (by rw [hdim]; ring))) ≫
        (TopCat.KPresheaf.intervalDiagramTotalPushforwardIso _ _
            ((σ.restrictAtlas s).partialVirtualDiagram k hΓ (d - 1) B) _).inv ≫
        TopCat.KPresheaf.intervalDiagramTotalMap _
          (σ.partialVirtualDiagramBoundaryFaceInclusion hs k hΓ (d - 1) B) ≫
        (𝒜.boundaryPartialVirtualDiagramTotalIso k hΓ B).hom :=
  (rfl)

/-- **The boundary inclusion against the boundary chain map of the cone.** For a boundary face `s`
with `d = dim s + 1`, the map `virtualComplexBoundaryFaceInclusion` followed by the shift by `1` of
the boundary chain map of the cone in `absoluteVirtualComplexIsoMappingCone` (the map of flag
totals of `boundaryPartialComplexDiagramInclusion`) is `(-1)^d` times the following map: read the
virtual complex of `σ.restrictAtlas s` in the virtual dimension `d - 1`, identify the pushforward of
its flag total with the flag total of the pushed-forward diagram, apply the map of flag totals of
`partialVirtualDiagramBoundaryFaceInclusion` followed by Tau Ceti's boundary chain maps
`boundaryPartialVirtualDiagramι`, into the virtual complex of `𝒜` of virtual dimension `d - 1`,
and reindex this to the shift by `1` of the virtual complex of dimension `d` (Tau Ceti's
`virtualComplexReindexIso`). The sign comes from
`boundaryPartialVirtualDiagramTotalIso_hom_comp_whiskerRight_intervalDiagramTotalMap`. -/
@[reassoc]
theorem virtualComplexBoundaryFaceInclusion_comp_whiskerRight_intervalDiagramTotalMap
    (hdim : d = dim s + 1) :
    σ.virtualComplexBoundaryFaceInclusion hs k hΓ B hdim ≫
        Functor.whiskerRight (TopCat.KPresheaf.intervalDiagramTotalMap
            (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) (𝒜.boundaryPartialComplexDiagramInclusion k hΓ B))
          (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ)) =
      d.negOnePow • ((TopCat.KPresheaf.pushforward _ _).map
          (eqToHom (congrArg (fun n ↦ (σ.restrictAtlas s).virtualComplex k hΓ n B)
            (by rw [hdim]; ring))) ≫
        (TopCat.KPresheaf.intervalDiagramTotalPushforwardIso _ _
            ((σ.restrictAtlas s).partialVirtualDiagram k hΓ (d - 1) B) _).inv ≫
        TopCat.KPresheaf.intervalDiagramTotalMap _
          (σ.partialVirtualDiagramBoundaryFaceInclusion hs k hΓ (d - 1) B ≫
            𝒜.boundaryPartialVirtualDiagramι k hΓ B) ≫
        (𝒜.virtualComplexReindexIso k hΓ B (-1) (sub_eq_add_neg d 1).symm).hom) := by
  -- stated for arbitrary morphisms, so that the virtual complexes are matched with flag totals by
  -- unification
  have gen : ∀ {P Q R U V W Z : TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X)}
      (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ U) (i : U ⟶ V) (w : V ⟶ Z) (j : U ⟶ W) (r : W ⟶ Z)
      (cj : R ⟶ W) (ε : ℤˣ), cj = c ≫ j → i ≫ w = ε • (j ≫ r) →
        (a ≫ b ≫ c ≫ i) ≫ w = ε • (a ≫ b ≫ cj ≫ r) := by
    intro P Q R U V W Z a b c i w j r cj ε hc h
    simp only [Category.assoc, hc, h, Units.smul_def, Preadditive.comp_zsmul]
  rw [virtualComplexBoundaryFaceInclusion_def]
  exact gen _ _ _ _ _ _ _ _ _ (TopCat.KPresheaf.intervalDiagramTotalMap_comp _ _ _)
    (𝒜.boundaryPartialVirtualDiagramTotalIso_hom_comp_whiskerRight_intervalDiagramTotalMap k hΓ B)

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
