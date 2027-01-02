/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Complex.Basic
import all TauCeti.Topology.ImplicitAtlas.CellLike.Basic
import all TauCeti.Topology.ImplicitAtlas.Shrinking

/-!
# The virtual complex of a closed stratum mapped into the relative virtual complex

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` on `(X, ∂X)` by a
finite preorder `S`, and `t : S` a stratum. Tau Ceti's `σ.restrictAtlas t` is, by definition, the
restriction of `𝒜` to the subthickening of the closed strata `X_I^≤t`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.isSubthickening_preimage_Iic`), over the
closed stratum `X^≤t` of the base, with the same regular loci. Following Pardon [Pardon2016], §6.2,
this file maps the virtual complex of `σ.restrictAtlas t` into the relative virtual complex of
`𝒜`, and shows that these maps are compatible with the inclusions of closed strata.

* `partialVirtualDiagramTopInclusion t k hΓ n B`: the map from the pushforward along
  `X^≤t → X` of the interval diagram of partial virtual complexes of `σ.restrictAtlas t` to that
  of `𝒜`. It is the library's `TauCeti.ImplicitAtlas.Core.partialVirtualDiagramPushforwardInclusion`
  for that subthickening.
* `virtualComplexTopInclusion t k hΓ n B`: the map of K-presheaves on `X` from the pushforward
  along `X^≤t → X` of the virtual complex `C_vir(−; B)` of `σ.restrictAtlas t` to the relative
  virtual complex `C_vir(− rel ∂; B)` of `𝒜`, both formed with the virtual dimension `n`. It is
  `TauCeti.ImplicitAtlas.Core.virtualComplexPushforwardInclusion` for that subthickening, and it
  is the map of flag totals of `partialVirtualDiagramTopInclusion`
  (`virtualComplexTopInclusion_eq_intervalDiagramTotalMap`). For a stratum `t` with `dim t = d`,
  the virtual dimension `n = d` is that of both `σ.restrictAtlas t` and `𝒜`.
* For `s ≤ t`, the inclusion of closed strata `virtualComplexIicInclusion`
  (`CellLike/Complex/Basic.lean`) followed by the map of `t` is the map of `s`
  (`virtualComplexIicInclusion_comp_virtualComplexTopInclusion`, and in each degree
  `virtualComplexIicInclusion_app_f_comp_virtualComplexTopInclusion_app_f`). It holds already for
  the maps of interval diagrams
  (`partialVirtualDiagramIicInclusion_comp_partialVirtualDiagramTopInclusion`), as both sides are
  induced by the inclusions of deformation spaces, which send a point to itself.

As in `CellLike/StratumInclusion.lean`, `σ.restrictAtlas t` is Tau Ceti's restriction of `𝒜` to a
subthickening, and shrinking it to its own regular loci gives it back, only by definition. This
file therefore imports with `import all` the modules of Tau Ceti that define `restrictAtlas` and
`ImplicitAtlas.Core.restrictRegLocus`, and the two definitions have no public `_def` lemma; the
flag total form and the compatibility with `virtualComplexIicInclusion` are how other files use
them.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.2.
-/

public section

noncomputable section

open CategoryTheory Set Topology Module TopCat

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S] [Finite S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)

section TopInclusion

variable (t : S) (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (n : ℤ)
  (B : Finset A)

/-- **The map of interval diagrams from a closed stratum to the atlas.** For a stratum `t`, a
finite set `B` of indices and a virtual dimension `n`, the map from the pushforward along
`X^≤t → X` of the interval diagram of partial virtual complexes of `σ.restrictAtlas t` to that of
`𝒜`: on each interval `I ⊆ J ⊆ B`, the map of invariant relative chains induced by the inclusion
of the deformation spaces of `σ.restrictAtlas t` in those of `𝒜`. It is
`TauCeti.ImplicitAtlas.Core.partialVirtualDiagramPushforwardInclusion` for the subthickening of the
closed strata `X_I^≤t`. -/
def partialVirtualDiagramTopInclusion :
    (σ.restrictAtlas t).partialVirtualDiagram k hΓ n B ⋙
        KPresheaf.pushforward
          (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
          (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal ⟶
      𝒜.partialVirtualDiagram k hΓ n B :=
  -- `σ.restrictAtlas t` is, by definition, Tau Ceti's restriction of `𝒜` to a subthickening, and
  -- shrinking it to its own regular loci gives it back
  ImplicitAtlas.Core.partialVirtualDiagramPushforwardInclusion (𝒜 := 𝒜.toCore)
    (hC := σ.isSubthickening_preimage_Iic t) (hY := σ.preimage_stratum_empty_Iic t)
    (σ.restrictAtlas t).toCore.isRegLocusShrinking_regLocus
    (isStratification_iff.1 σ.isStratification_baseStratum t) k hΓ n B

/-- **The map from the virtual complex of a closed stratum to the relative virtual complex.** For
a stratum `t`, a finite set `B` of indices and a virtual dimension `n`, the map of K-presheaves of
cochain complexes on `X` from the pushforward along `X^≤t → X` of the virtual complex
`C_vir(−; B)` of `σ.restrictAtlas t` to the relative virtual complex `C_vir(− rel ∂; B)` of `𝒜`,
both formed with the virtual dimension `n`. It is
`TauCeti.ImplicitAtlas.Core.virtualComplexPushforwardInclusion` for the subthickening of the
closed strata `X_I^≤t`: the identification of the pushforward of the flag total with the flag
total of the pushed-forward diagram, followed by the map of flag totals of
`partialVirtualDiagramTopInclusion` (`virtualComplexTopInclusion_eq_intervalDiagramTotalMap`). -/
def virtualComplexTopInclusion :
    (KPresheaf.pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
        (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal).obj
      ((σ.restrictAtlas t).virtualComplex k hΓ n B) ⟶
    𝒜.virtualComplex k hΓ n B :=
  -- as in `partialVirtualDiagramTopInclusion`
  ImplicitAtlas.Core.virtualComplexPushforwardInclusion (𝒜 := 𝒜.toCore)
    (hC := σ.isSubthickening_preimage_Iic t) (hY := σ.preimage_stratum_empty_Iic t)
    (σ.restrictAtlas t).toCore.isRegLocusShrinking_regLocus
    (isStratification_iff.1 σ.isStratification_baseStratum t) k hΓ n B

/-- **The map from a closed stratum to the atlas as a map of flag totals.** The map
`virtualComplexTopInclusion t k hΓ n B` is the inverse of the identification of the flag total of
the pushed-forward interval diagram of `σ.restrictAtlas t` with the pushforward of its flag total
(`TopCat.KPresheaf.intervalDiagramTotalPushforwardIso`), followed by the map of flag totals of
`partialVirtualDiagramTopInclusion t k hΓ n B`. -/
theorem virtualComplexTopInclusion_eq_intervalDiagramTotalMap :
    σ.virtualComplexTopInclusion t k hΓ n B =
      (KPresheaf.intervalDiagramTotalPushforwardIso
          (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
          (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal
          ((σ.restrictAtlas t).partialVirtualDiagram k hΓ n B)
          (n + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).inv ≫
        KPresheaf.intervalDiagramTotalMap _ (σ.partialVirtualDiagramTopInclusion t k hΓ n B) :=
  ImplicitAtlas.Core.virtualComplexPushforwardInclusion_def _ B

end TopInclusion

section IicInclusion

variable {s t : S} (h : s ≤ t) (k : Type u) [CommRing k]
  (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (n : ℤ) (B : Finset A)

/-- **The maps of interval diagrams from closed strata to the atlas are compatible with the
inclusions of closed strata.** For `s ≤ t`, the map of pushed-forward interval diagrams
`partialVirtualDiagramIicInclusion h` followed by `partialVirtualDiagramTopInclusion t` is
`partialVirtualDiagramTopInclusion s`. -/
@[reassoc (attr := simp)]
theorem partialVirtualDiagramIicInclusion_comp_partialVirtualDiagramTopInclusion :
    σ.partialVirtualDiagramIicInclusion h k hΓ n B ≫
        σ.partialVirtualDiagramTopInclusion t k hΓ n B =
      σ.partialVirtualDiagramTopInclusion s k hΓ n B := by
  refine NatTrans.ext (funext fun x ↦ ?_)
  rw [NatTrans.comp_app, partialVirtualDiagramIicInclusion_app]
  unfold partialVirtualDiagramTopInclusion
  erw [ImplicitAtlas.Core.partialVirtualDiagramPushforwardInclusion_app,
    ImplicitAtlas.Core.partialVirtualDiagramPushforwardInclusion_app]
  erw [ImplicitAtlas.Core.partialVirtualComplexPushforwardInclusion_def,
    ImplicitAtlas.Core.partialVirtualComplexPushforwardInclusion_def]
  -- both sides are the invariant chains of maps of deformation pairs, and on points all the
  -- inclusions of deformation spaces are `(e, t, x) ↦ (e, t, x)`
  refine NatTrans.ext (funext fun K ↦ ?_)
  erw [NatTrans.comp_app, partialVirtualComplexIicInclusion_app, Functor.whiskerRight_app,
    Functor.whiskerRight_app, ← Functor.map_comp, ← NatTrans.comp_app]
  refine congrArg (fun φ ↦ (ImplicitAtlas.invariantChainsFunctor ρ k B _).map (NatTrans.app φ K)) ?_
  refine ImplicitAtlas.Core.deformationPairPresheafHom_comp_deformationPairPresheafHom_of_comp_eq ?_
  refine ContinuousMap.ext fun p ↦ Subtype.ext ?_
  erw [ContinuousMap.comp_apply, ImplicitAtlas.Core.val_deformationInclusion_apply,
    ImplicitAtlas.Core.val_deformationInclusion_apply, val_deformationIicInclusion_apply]

/-- **The maps from closed strata to the atlas are compatible with the inclusions of closed
strata.** For `s ≤ t`, the inclusion of closed strata `virtualComplexIicInclusion h` followed by
the map `virtualComplexTopInclusion t` of the virtual complex of `σ.restrictAtlas t` to the relative
virtual complex of `𝒜` is the map `virtualComplexTopInclusion s`. -/
@[reassoc (attr := simp)]
theorem virtualComplexIicInclusion_comp_virtualComplexTopInclusion :
    σ.virtualComplexIicInclusion h k hΓ n B ≫ σ.virtualComplexTopInclusion t k hΓ n B =
      σ.virtualComplexTopInclusion s k hΓ n B := by
  rw [virtualComplexIicInclusion_def, virtualComplexTopInclusion_eq_intervalDiagramTotalMap,
    virtualComplexTopInclusion_eq_intervalDiagramTotalMap,
    KPresheaf.intervalDiagramTotalPushforwardMap_def,
    ← σ.partialVirtualDiagramIicInclusion_comp_partialVirtualDiagramTopInclusion h k hΓ n B,
    KPresheaf.intervalDiagramTotalMap_comp]
  -- the source of the map of `t` is the pushforward of the flag total only by definition, so
  -- `rw` cannot reassociate the composite, and it is done by unification
  have key : ∀ {a b c c' e : KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X)}
      (x : a ⟶ b) (y : b ⟶ c) (j : c ≅ c') (w : c ⟶ e), (x ≫ y ≫ j.hom) ≫ j.inv ≫ w = x ≫ y ≫ w :=
    fun _ _ _ _ ↦ by simp
  exact key _ _ _ _

/-- **The compatibility of the maps from closed strata to the atlas, in each degree.** For
`s ≤ t`, a compact set `K ⊆ X` and a degree `q`, the component of the inclusion of closed strata
`virtualComplexIicInclusion h` followed by that of `virtualComplexTopInclusion t` is the component
of `virtualComplexTopInclusion s`. -/
@[reassoc (attr := simp)]
theorem virtualComplexIicInclusion_app_f_comp_virtualComplexTopInclusion_app_f
    (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ) (q : ℤ) :
    ((σ.virtualComplexIicInclusion h k hΓ n B).app K).f q ≫
        ((σ.virtualComplexTopInclusion t k hΓ n B).app K).f q =
      ((σ.virtualComplexTopInclusion s k hΓ n B).app K).f q := by
  rw [← HomologicalComplex.comp_f, ← NatTrans.comp_app,
    virtualComplexIicInclusion_comp_virtualComplexTopInclusion]

end IicInclusion

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
