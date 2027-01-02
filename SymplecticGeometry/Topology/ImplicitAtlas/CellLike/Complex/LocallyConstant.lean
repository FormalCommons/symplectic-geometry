/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Complex.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.LocallyConstant

/-!
# Inclusions of closed strata and multiplication by locally constant functions

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a finite preorder
`S`, and `B` a finite set of indices. The endomorphism
`TauCeti.ImplicitAtlas.Core.virtualComplexLocallyConstantSmul` multiplies the virtual complex of an
atlas by a family of invariant locally constant functions on its deformation spaces that is
compatible with the comparison maps. This file shows that the inclusions of closed strata commute
with these multiplications.

* `comap_deformationIicInclusion_comap_deformationAction_of_invariant` and
  `comap_deformationIicInclusion_deformationMap`: for `s ≤ t`, the pullback along the inclusions
  of deformation spaces `deformationIicInclusion` of a family of locally constant functions on the
  deformation spaces of `σ.restrictAtlas t` that is invariant and compatible with the comparison
  maps is again invariant and compatible, by `comap_deformationIicInclusion_comap_deformationAction`
  and `deformationIicInclusion_deformationMap`.
* `virtualComplexIicInclusion_comp_pushforward_map_virtualComplexLocallyConstantSmul`: for
  `s ≤ t` and such a family `f`, the inclusion of closed strata `virtualComplexIicInclusion`
  intertwines the multiplication by the pullback of `f` with the multiplication by `f`. It rests on
  the same statement for the partial virtual complexes
  (`partialVirtualComplexIicInclusion_comp_pushforward_map_
  partialVirtualComplexLocallyConstantSmul`)
  and for their interval diagrams
  (`partialVirtualDiagramIicInclusion_comp_whiskerRight_partialVirtualDiagramLocallyConstantSmul`).

The specialization to the signs of the top strata is in
`SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Complex.Sign`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 6.2.2 and
  the proof of Proposition 6.2.3.
-/

public section

noncomputable section

open CategoryTheory Set TopCat

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S] [Finite S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS) {s t : S}
  (h : s ≤ t) (k : Type u) [CommRing k] (n : ℤ)

open KPresheaf in
/-- **The inclusion of partial virtual complexes of nested closed strata commutes with the
multiplications by invariant locally constant functions.** For `s ≤ t`, `I ⊆ J ⊆ B` and a
locally constant `f : D^t_(I,J,B) → k` invariant under `Γ_B`, the inclusion
`partialVirtualComplexIicInclusion h` intertwines the multiplication by the pullback of `f` along
`deformationIicInclusion h` with the multiplication by `f`, both pushed forward to `X`. -/
@[reassoc]
theorem
    partialVirtualComplexIicInclusion_comp_pushforward_map_partialVirtualComplexLocallyConstantSmul
    (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (f : LocallyConstant ((σ.restrictAtlas t).deformationSpace I hJB) k)
    (hf : ∀ g : (α : B) → Γ α,
      f.comap ((σ.restrictAtlas t).deformationAction I hJB g).toContinuousMap = f) :
    σ.partialVirtualComplexIicInclusion h k n I hJB ≫
        (pushforward (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
          (isStratification_iff.1 σ.isStratification_baseStratum t
            |>.isProperMap_ofHom_subtypeVal)).map
          ((σ.restrictAtlas t).partialVirtualComplexLocallyConstantSmul k n I hJB f hf) =
      (pushforward (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
          (isStratification_iff.1 σ.isStratification_baseStratum s
            |>.isProperMap_ofHom_subtypeVal)).map
          ((σ.restrictAtlas s).partialVirtualComplexLocallyConstantSmul k n I hJB
            (f.comap (σ.deformationIicInclusion h I hJB))
            fun g ↦ by rw [comap_deformationIicInclusion_comap_deformationAction, hf]) ≫
        σ.partialVirtualComplexIicInclusion h k n I hJB := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, pushforward_map_app, pushforward_map_app,
    partialVirtualComplexIicInclusion_app,
    ImplicitAtlas.Core.partialVirtualComplexLocallyConstantSmul_app,
    ImplicitAtlas.Core.partialVirtualComplexLocallyConstantSmul_app]
  refine ImplicitAtlas.invariantChainsFunctor_map_comp_invariantChainsLocallyConstantSmul ρ k B _
    _ _ _ _ _ ?_
  ext p
  -- `exact`: the ambient spaces of the deformation pairs are the deformation spaces only by
  -- definition, so the value lemma of the map of pairs is applied to `f` through `congrArg`.
  exact congrArg f (ImplicitAtlas.Core.deformationPairPresheafHom_app_app_fst_apply I hJB
    (σ.deformationIicInclusion h I hJB) _ _ K _ p)

variable {B : Finset A}
  (f : ∀ (I : Finset A) {J : Finset A} (hJB : J ⊆ B),
    LocallyConstant ((σ.restrictAtlas t).deformationSpace I hJB) k)
  (hf : ∀ (I : Finset A) {J : Finset A} (hJB : J ⊆ B) (g : (α : B) → Γ α),
    (f I hJB).comap ((σ.restrictAtlas t).deformationAction I hJB g).toContinuousMap = f I hJB)
  (hff : ∀ {I I' J J' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J)
    (hJB : J ⊆ B) p,
    f I' (hJ'J.trans hJB)
        ((σ.restrictAtlas t).deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0) =
      f I hJB p)

include hf in
omit [CommRing k] in
/-- For `s ≤ t`, the pullback along `deformationIicInclusion h` of a family of locally constant
functions on the deformation spaces of `σ.restrictAtlas t` that is invariant under `Γ_B` is
invariant under `Γ_B`, as the inclusions are equivariant. -/
theorem comap_deformationIicInclusion_comap_deformationAction_of_invariant (I : Finset A)
    {J : Finset A} (hJB : J ⊆ B) (g : (α : B) → Γ α) :
    ((f I hJB).comap (σ.deformationIicInclusion h I hJB)).comap
        ((σ.restrictAtlas s).deformationAction I hJB g).toContinuousMap =
      (f I hJB).comap (σ.deformationIicInclusion h I hJB) := by
  rw [comap_deformationIicInclusion_comap_deformationAction, hf]

include hff in
omit [CommRing k] in
/-- For `s ≤ t`, the pullback along `deformationIicInclusion h` of a family of locally constant
functions on the deformation spaces of `σ.restrictAtlas t` that is compatible with the comparison
maps is compatible with the comparison maps, as the inclusions commute with them. -/
theorem comap_deformationIicInclusion_deformationMap {I I' J J' : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (p) :
    (f I' (hJ'J.trans hJB)).comap (σ.deformationIicInclusion h I' (hJ'J.trans hJB))
        ((σ.restrictAtlas s).deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0) =
      (f I hJB).comap (σ.deformationIicInclusion h I hJB) p := by
  rw [LocallyConstant.coe_comap_apply, LocallyConstant.coe_comap_apply,
    σ.deformationIicInclusion_deformationMap h hII' (hII'.trans hI'J') hJ'J
      hJB subset_rfl p 0]
  exact hff hII' hI'J' hJ'J hJB _

open KPresheaf in
/-- **The map of interval diagrams of nested closed strata commutes with the multiplications by
invariant locally constant functions.** For `s ≤ t` and a family `f` of invariant locally constant
functions on the deformation spaces of `σ.restrictAtlas t`, compatible with the comparison maps,
the map `partialVirtualDiagramIicInclusion h` intertwines the multiplication by the pullback of
`f` along `deformationIicInclusion h` with the multiplication by `f`, both pushed forward to
`X`. -/
@[reassoc]
theorem partialVirtualDiagramIicInclusion_comp_whiskerRight_partialVirtualDiagramLocallyConstantSmul
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) :
    σ.partialVirtualDiagramIicInclusion h k hΓ n B ≫
        Functor.whiskerRight
          ((σ.restrictAtlas t).partialVirtualDiagramLocallyConstantSmul k f hf hff hΓ n)
          (pushforward (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
            (isStratification_iff.1 σ.isStratification_baseStratum t
              |>.isProperMap_ofHom_subtypeVal)) =
      Functor.whiskerRight
          ((σ.restrictAtlas s).partialVirtualDiagramLocallyConstantSmul k
            (fun I _ hJB ↦ (f I hJB).comap (σ.deformationIicInclusion h I hJB))
            (σ.comap_deformationIicInclusion_comap_deformationAction_of_invariant h k f hf)
            (σ.comap_deformationIicInclusion_deformationMap h k f hff) hΓ n)
          (pushforward (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
            (isStratification_iff.1 σ.isStratification_baseStratum s
              |>.isProperMap_ofHom_subtypeVal)) ≫
        σ.partialVirtualDiagramIicInclusion h k hΓ n B := by
  refine NatTrans.ext (funext fun x ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerRight_app,
    partialVirtualDiagramIicInclusion_app,
    ImplicitAtlas.Core.partialVirtualDiagramLocallyConstantSmul_app,
    ImplicitAtlas.Core.partialVirtualDiagramLocallyConstantSmul_app]
  exact
    partialVirtualComplexIicInclusion_comp_pushforward_map_partialVirtualComplexLocallyConstantSmul
    σ h k n _ _ _ _

open KPresheaf in
/-- **The inclusion of closed strata commutes with the multiplications by invariant locally
constant functions.** For `s ≤ t` and a family `f` of invariant locally constant functions on the
deformation spaces of `σ.restrictAtlas t`, compatible with the comparison maps, the inclusion
`virtualComplexIicInclusion h` of the pushed-forward virtual complexes intertwines the
multiplication of the virtual complex of `σ.restrictAtlas s` by the pullback of `f` along
`deformationIicInclusion h` with the multiplication of that of `σ.restrictAtlas t` by `f`. -/
@[reassoc]
theorem virtualComplexIicInclusion_comp_pushforward_map_virtualComplexLocallyConstantSmul
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) :
    σ.virtualComplexIicInclusion h k hΓ n B ≫
        (pushforward (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
          (isStratification_iff.1 σ.isStratification_baseStratum t
            |>.isProperMap_ofHom_subtypeVal)).map
          ((σ.restrictAtlas t).virtualComplexLocallyConstantSmul k f hf hff hΓ n) =
      (pushforward (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
          (isStratification_iff.1 σ.isStratification_baseStratum s
            |>.isProperMap_ofHom_subtypeVal)).map
          ((σ.restrictAtlas s).virtualComplexLocallyConstantSmul k
            (fun I _ hJB ↦ (f I hJB).comap (σ.deformationIicInclusion h I hJB))
            (σ.comap_deformationIicInclusion_comap_deformationAction_of_invariant h k f hf)
            (σ.comap_deformationIicInclusion_deformationMap h k f hff) hΓ n) ≫
        σ.virtualComplexIicInclusion h k hΓ n B := by
  rw [virtualComplexIicInclusion_def, ImplicitAtlas.Core.virtualComplexLocallyConstantSmul_def,
    ImplicitAtlas.Core.virtualComplexLocallyConstantSmul_def]
  -- The virtual complexes are flag totals only by definition, so `rw` cannot see the pushforwards
  -- of the maps of flag totals; the lemmas are chained as terms.
  refine ((congrArg (_ ≫ ·) (pushforward_map_intervalDiagramTotalMap _ _)).trans ?_).trans
    (congrArg (· ≫ _) (pushforward_map_intervalDiagramTotalMap _ _)).symm
  exact (intervalDiagramTotalPushforwardMap_comp _ _ _).trans
    ((congrArg (intervalDiagramTotalPushforwardMap _)
      (partialVirtualDiagramIicInclusion_comp_whiskerRight_partialVirtualDiagramLocallyConstantSmul
        σ h k n f hf hff hΓ)).trans (intervalDiagramTotalPushforwardMap_comp _ _ _).symm)

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
