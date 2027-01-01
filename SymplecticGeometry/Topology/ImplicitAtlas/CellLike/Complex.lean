/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.StratumInclusion
public import SymplecticGeometry.Topology.Sheaves.KSheaf.IntervalDiagram.Total
public import TauCeti.Topology.ImplicitAtlas.Boundary.PartialComplex
public import TauCeti.Topology.ImplicitAtlas.VirtualComplex.Reindex
import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.VirtualComplex

/-!
# The pieces of the stratified virtual complex and the stratum maps

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a finite preorder
`S` with dimension function `dim`, with orientation data `o` over a commutative ring `k`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Orientation`), and let `B` be a finite
set of indices. Following Pardon [Pardon2016], Definition 6.2.2, the stratified virtual complex is
built from one piece for each stratum and one map for each pair of adjacent strata. This file
defines both, and the inclusion of closed strata between the virtual complexes that the
stratum maps are built from.

* `stratumVirtualComplex o hΓ B s`: the piece `C_vir(− ∩ X^≤s rel ∂; B) ⊗ o_s` of the stratum `s`,
  as a K-presheaf of cochain complexes on `X`. It is the pushforward along the closed inclusion
  `X^≤s → X` (`TopCat.KPresheaf.pushforward`) of the virtual complex of Tau Ceti's restricted
  atlas `σ.restrictAtlas s`, formed in its own virtual dimension `dim s`, followed by the
  degreewise tensor product with `k ⊗[ℤ] o_s` (`stratumVirtualComplex_obj`).
* `virtualComplexIicInclusion h k hΓ n B`: for `s ≤ t`, the map from the pushforward of the virtual
  complex of `σ.restrictAtlas s` to that of `σ.restrictAtlas t`, in the same virtual dimension
  `n`, given by the inclusion of closed strata `partialVirtualDiagramIicInclusion` on flag totals.
  For `s ≤ t ≤ w` these maps compose
  (`virtualComplexIicInclusion_comp_virtualComplexIicInclusion`).
* `virtualComplexStratumMap hst hdim k hΓ B`: for `s < t` with `dim t = dim s + 1`, the map of
  degree one of the untwisted pieces, from the pushforward of the virtual complex of
  `σ.restrictAtlas s` to the shift by `1` of that of `σ.restrictAtlas t`. It is the composite of
  - the inclusion of the closed stratum of `s` in the boundary atlas of `σ.restrictAtlas t`,
    `virtualComplexBoundaryIicInclusion`, in the virtual dimension `dim t - 1 = dim s`;
  - Tau Ceti's boundary chain maps
    `TauCeti.ImplicitAtlasWithBoundary.boundaryPartialVirtualDiagramι` on flag totals, after the
    flag total of the boundary partial complexes is read as the pushforward of the virtual
    complex of the boundary atlas
    (`TopCat.KPresheaf.intervalDiagramTotalPushforwardIso`);
  - Tau Ceti's reindexing `TauCeti.ImplicitAtlas.Core.virtualComplexReindexIso` from the virtual
    dimension `dim t - 1` to `dim t`, which reads the former as the shift by `1` of the latter.
* `stratumVirtualComplexMap o hΓ B hst hdim`: the stratum map, `virtualComplexStratumMap` tensored
  with the base change to `k` of the coboundary `o.coboundary hst hdim : o_s ≅ o_t`, from the piece
  of `s` to the shift by `1` of the piece of `t`.

The lemmas `virtualComplexStratumMap_def` and `stratumVirtualComplexMap_def` state the composites,
and `stratumVirtualComplexMap_app_f` gives the stratum map in each degree as the tensor product of
`virtualComplexStratumMap` with the coboundary. After the change of virtual dimension,
`virtualComplexStratumMap_eq_intervalDiagramTotalMap` writes `virtualComplexStratumMap` as one map
of flag totals, of `partialVirtualDiagramBoundaryIicInclusion` followed by the pushed-forward
boundary chain maps, between the identifications of flag totals with pushforwards
(`TopCat.KPresheaf.intervalDiagramTotalPushforwardIso`), followed by the reindexing; it follows
from `virtualComplexBoundaryIicInclusion_eq_intervalDiagramTotalMap`. Since that map of interval
diagrams is the inclusion of closed strata `partialVirtualDiagramIicInclusion` for `s ≤ t`
(`partialVirtualDiagramBoundaryIicInclusion_comp_whiskerRight_boundaryPartialVirtualDiagramι`),
`virtualComplexStratumMap_eq_virtualComplexIicInclusion` writes `virtualComplexStratumMap` without
the boundary atlas, as `virtualComplexIicInclusion hst.le k hΓ (dim t - 1) B`, the map of flag
totals of that inclusion between the identifications with pushforwards, followed by the
reindexing. For any `s ≤ t`, `virtualComplexIicInclusion` commutes with the reindexing for any
change of virtual dimension, with no sign
(`virtualComplexIicInclusion_comp_virtualComplexReindexIso_hom`):
Tau Ceti's reindexing is, up to one constant sign, the map of flag totals of the library's
reindexing of partial virtual diagrams (`virtualComplexReindexIso_hom_eq`), which commutes with the
inclusion of closed strata, and the signs of `σ.restrictAtlas s` and `σ.restrictAtlas t` agree.
For `s < t < u` with `dim t = dim s + 1` and `dim u = dim t + 1`, these two facts and the
composition law `partialVirtualDiagramIicInclusion_comp_partialVirtualDiagramIicInclusion`
give the composite of the stratum map `s → t` with the shift of the stratum map `t → u`
(`virtualComplexStratumMap_comp_whiskerRight_virtualComplexStratumMap`): the map of flag totals
of the inclusion of closed strata for `s ≤ u`, followed by two reindexings of
`σ.restrictAtlas u`, one after the other. The stratum `t` does not appear, and there is no sign
beyond those of the two reindexings. So the composite through `t` equals the composite through
any other stratum `t'` with the same dimensions
(`virtualComplexStratumMap_comp_whiskerRight_virtualComplexStratumMap_congr`, and in each degree
`virtualComplexStratumMap_app_f_comp_virtualComplexStratumMap_app_f_congr`).
On the top summand `R_BB`
of the virtual complex of `σ.restrictAtlas s`,
`pushforward_map_virtualComplexTopι_comp_virtualComplexStratumMap` writes
`virtualComplexStratumMap` as the map of top partial complexes
`partialVirtualComplexBoundaryIicInclusion`, Tau Ceti's boundary chain map of the top partial
complexes and the reindexing. It rests on the statement that, on the top summand, the boundary
chain maps on flag totals are the boundary chain map of the top partial complexes
(`Topology/ImplicitAtlas/Boundary/VirtualComplex.lean`).

A stratum `s` whose closed stratum `X^≤s` in the base is empty contributes nothing: its piece
vanishes on every compact set (`isZero_stratumVirtualComplex_obj`). This is the case when no
regular locus `X_I^reg` meets the closed stratum `X_I^≤s`, by
`preimage_baseStratum_Iic_eq_empty` (`Topology/ImplicitAtlas/CellLike/ClosedStratum/Basic.lean`).

## Conventions

The pieces are not shifted: the piece of `s` has in degree `q` the term of degree `q` of the
virtual complex of `σ.restrictAtlas s` in its virtual dimension `dim s`, tensored with `o_s`. The
stratum map is a morphism of K-presheaves of cochain complexes into Mathlib's shift by `1`, so it
anticommutes with the differentials of the two pieces (the shift negates the differential). It
carries no sign of its own: its only sign is that of `virtualComplexReindexIso`, which in degree
`q` of the piece of `s` is `(-1)^(q - dim s)` (`virtualComplexReindexIso_hom_app_f` with `n = -1`
and `d' = dim t - 1 = dim s`). For `s < t < u` with `dim u = dim s + 2` the two such signs of the
composite `s → t → u` are `(-1)^(q - dim s)` and `(-1)^(q + 1 - dim t)`, whose product is `1`.
Apart from them, both composites are induced by the inclusion of the chains of the closed stratum
of `s` in those of `u`, which does not depend on the stratum `t` between `s` and `u`, tensored
with the composite of the coboundaries through `t`. So the square vanishes when the two composites
of coboundaries have opposite signs on the nonempty closed strata, which is what condition 3
(`normalIso_coboundary`) gives, as the two boundary maps of a corner of codimension two induce
opposite orientations. This is checked on paper here; the vanishing itself is not proved in this
file.

With columns `P_s[dim s]` (Mathlib's shift, whose differential is `(-1)^(dim s)` times that of
`P_s`), the shifts of the stratum maps commute with the differentials, so they form a double
complex whose total complex has in degree `q` the sum of the degree-`q` terms of the pieces. The
lines carry no parity (see `CellLike/Orientation/Basic.lean`), so Pardon's Koszul signs do not
appear.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 6.2.2.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology Module TensorProduct TopCat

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

/-! ### The inclusion of closed strata between the virtual complexes -/

section IicInclusion

variable {s t : S} (h : s ≤ t) (k : Type u) [CommRing k]
  (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (n : ℤ) (B : Finset A)

open KPresheaf in
/-- **The inclusion of closed strata between the pushed-forward virtual complexes.** For `s ≤ t`,
a virtual dimension `n` and a finite set `B` of indices, the map of K-presheaves of cochain
complexes on `X` from the pushforward along `X^≤s → X` of the virtual complex `C_vir(−; B)` of
`σ.restrictAtlas s` to the pushforward along `X^≤t → X` of that of `σ.restrictAtlas t`, both in
the virtual dimension `n`. It is the map of flag totals of the inclusion of closed strata
`partialVirtualDiagramIicInclusion h k hΓ n B`, read between the pushforwards of the flag totals
(`TopCat.KPresheaf.intervalDiagramTotalPushforwardIso`). -/
def virtualComplexIicInclusion :
    (pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
        (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal).obj
      ((σ.restrictAtlas s).virtualComplex k hΓ n B) ⟶
    (pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
        (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal).obj
      ((σ.restrictAtlas t).virtualComplex k hΓ n B) :=
  (intervalDiagramTotalPushforwardIso _ _
      ((σ.restrictAtlas s).partialVirtualDiagram k hΓ n B) _).inv ≫
    intervalDiagramTotalMap _ (σ.partialVirtualDiagramIicInclusion h k hΓ n B) ≫
    (intervalDiagramTotalPushforwardIso _ _
      ((σ.restrictAtlas t).partialVirtualDiagram k hΓ n B) _).hom

open KPresheaf in
/-- `virtualComplexIicInclusion` is the map of flag totals of `partialVirtualDiagramIicInclusion`
between the identifications of flag totals with pushforwards. -/
theorem virtualComplexIicInclusion_def :
    σ.virtualComplexIicInclusion h k hΓ n B =
      (intervalDiagramTotalPushforwardIso _ _
          ((σ.restrictAtlas s).partialVirtualDiagram k hΓ n B) _).inv ≫
        intervalDiagramTotalMap _ (σ.partialVirtualDiagramIicInclusion h k hΓ n B) ≫
        (intervalDiagramTotalPushforwardIso _ _
          ((σ.restrictAtlas t).partialVirtualDiagram k hΓ n B) _).hom :=
  (rfl)

open KPresheaf in
/-- **The inclusions of closed strata compose.** For `s ≤ t ≤ w`, the inclusion of closed strata
`virtualComplexIicInclusion` for `s ≤ t` followed by the one for `t ≤ w` is the one for `s ≤ w`. -/
@[reassoc (attr := simp)]
theorem virtualComplexIicInclusion_comp_virtualComplexIicInclusion {w : S} (htw : t ≤ w) :
    σ.virtualComplexIicInclusion h k hΓ n B ≫ σ.virtualComplexIicInclusion htw k hΓ n B =
      σ.virtualComplexIicInclusion (h.trans htw) k hΓ n B := by
  -- the composite of two maps of flag totals read between pushforwards, for arbitrary spaces and
  -- diagrams: the virtual complexes are flag totals only by definition, so the step is stated
  -- with the goal's bracketing and applied by unification
  have key : ∀ {Y₁ Y₂ Y₃ Z : TopCat.{u}} (f₁ : Y₁ ⟶ Z) (p₁ : IsProperMap f₁) (f₂ : Y₂ ⟶ Z)
      (p₂ : IsProperMap f₂) (f₃ : Y₃ ⟶ Z) (p₃ : IsProperMap f₃) (N : ℤ)
      {D₁ : IntervalDiagram (Iic B) (KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) Y₁)}
      {D₂ : IntervalDiagram (Iic B) (KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) Y₂)}
      {D₃ : IntervalDiagram (Iic B) (KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) Y₃)}
      (φ : D₁ ⋙ pushforward f₁ p₁ ⟶ D₂ ⋙ pushforward f₂ p₂)
      (ψ : D₂ ⋙ pushforward f₂ p₂ ⟶ D₃ ⋙ pushforward f₃ p₃),
      ((intervalDiagramTotalPushforwardIso f₁ p₁ D₁ N).inv ≫ intervalDiagramTotalMap N φ ≫
          (intervalDiagramTotalPushforwardIso f₂ p₂ D₂ N).hom) ≫
        ((intervalDiagramTotalPushforwardIso f₂ p₂ D₂ N).inv ≫ intervalDiagramTotalMap N ψ ≫
          (intervalDiagramTotalPushforwardIso f₃ p₃ D₃ N).hom) =
      (intervalDiagramTotalPushforwardIso f₁ p₁ D₁ N).inv ≫ intervalDiagramTotalMap N (φ ≫ ψ) ≫
        (intervalDiagramTotalPushforwardIso f₃ p₃ D₃ N).hom := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ ψ
    simp [intervalDiagramTotalMap_comp]
  rw [virtualComplexIicInclusion_def, virtualComplexIicInclusion_def,
    virtualComplexIicInclusion_def,
    ← σ.partialVirtualDiagramIicInclusion_comp_partialVirtualDiagramIicInclusion h htw]
  exact key ..

end IicInclusion

/-! ### The untwisted stratum maps -/

section Untwisted

variable {s t : S} (hst : s < t) (hdim : dim t = dim s + 1) (k : Type u) [CommRing k]
  (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (B : Finset A)

/-- **The untwisted stratum map.** For `s < t` with `dim t = dim s + 1`, the map of K-presheaves
of cochain complexes on `X` from the pushforward along `X^≤s → X` of the virtual complex
`C_vir(−; B)` of `σ.restrictAtlas s`, in its virtual dimension `dim s`, to the shift by `1` of the
pushforward along `X^≤t → X` of that of `σ.restrictAtlas t`, in its virtual dimension `dim t`. It
reads the first in the virtual dimension `dim t - 1`, includes it in the boundary atlas of
`σ.restrictAtlas t` (`virtualComplexBoundaryIicInclusion`), applies Tau Ceti's boundary chain maps
`boundaryPartialVirtualDiagramι` on flag totals, and reindexes the virtual complex of
`σ.restrictAtlas t` from the virtual dimension `dim t - 1` to `dim t`
(`TauCeti.ImplicitAtlas.Core.virtualComplexReindexIso` with `n = -1`). -/
def virtualComplexStratumMap :
    (KPresheaf.pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
        (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal).obj
      ((σ.restrictAtlas s).virtualComplex k hΓ (dim s) B) ⟶
    (KPresheaf.pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
        (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal).obj
      ((σ.restrictAtlas t).virtualComplex k hΓ (dim t) B) ⋙
      shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ) :=
  (KPresheaf.pushforward _ _).map
      (eqToHom (congrArg (fun n ↦ (σ.restrictAtlas s).virtualComplex k hΓ n B)
        (by rw [hdim]; ring))) ≫
    σ.virtualComplexBoundaryIicInclusion hst k hΓ (dim t - 1) B ≫
    (KPresheaf.pushforward _ _).map
      ((KPresheaf.intervalDiagramTotalPushforwardIso _ _
          ((σ.restrictAtlas t).boundaryAtlas.partialVirtualDiagram k hΓ (dim t - 1) B) _).inv ≫
        KPresheaf.intervalDiagramTotalMap _
          ((σ.restrictAtlas t).boundaryPartialVirtualDiagramι k hΓ B) ≫
        ((σ.restrictAtlas t).virtualComplexReindexIso k hΓ B (-1) (by ring)).hom)


/-- `virtualComplexStratumMap` reads the virtual complex of `σ.restrictAtlas s` in the virtual
dimension `dim t - 1`, includes it in the boundary atlas of `σ.restrictAtlas t`
(`virtualComplexBoundaryIicInclusion`), applies the boundary chain maps on flag totals, and
reindexes from the virtual dimension `dim t - 1` to `dim t`. -/
theorem virtualComplexStratumMap_def :
    σ.virtualComplexStratumMap hst hdim k hΓ B =
      (KPresheaf.pushforward _ _).map
          (eqToHom (congrArg (fun n ↦ (σ.restrictAtlas s).virtualComplex k hΓ n B)
            (by rw [hdim]; ring))) ≫
        σ.virtualComplexBoundaryIicInclusion hst k hΓ (dim t - 1) B ≫
        (KPresheaf.pushforward _ _).map
          ((KPresheaf.intervalDiagramTotalPushforwardIso _ _
              ((σ.restrictAtlas t).boundaryAtlas.partialVirtualDiagram k hΓ (dim t - 1) B) _).inv ≫
            KPresheaf.intervalDiagramTotalMap _
              ((σ.restrictAtlas t).boundaryPartialVirtualDiagramι k hΓ B) ≫
            ((σ.restrictAtlas t).virtualComplexReindexIso k hΓ B (-1) (by ring)).hom) :=
  (rfl)


open KPresheaf in
/-- **The untwisted stratum map as a map of flag totals.** After the virtual complex of
`σ.restrictAtlas s` is read in the virtual dimension `dim t - 1`, the untwisted stratum map is the
inverse of the identification of the flag total of the diagram of partial virtual complexes of
`σ.restrictAtlas s` pushed forward along `X^≤s → X` with the pushforward of its flag total
(`TopCat.KPresheaf.intervalDiagramTotalPushforwardIso`), then the map of flag totals of one map of
interval diagrams, `partialVirtualDiagramBoundaryIicInclusion` followed by Tau Ceti's boundary
chain maps `boundaryPartialVirtualDiagramι` of `σ.restrictAtlas t` pushed forward along
`X^≤t → X`, then the identification for `X^≤t → X`, and the pushforward of the reindexing from the
virtual dimension `dim t - 1` to `dim t`. -/
theorem virtualComplexStratumMap_eq_intervalDiagramTotalMap :
    σ.virtualComplexStratumMap hst hdim k hΓ B =
      (pushforward _ _).map
          (eqToHom (congrArg (fun n ↦ (σ.restrictAtlas s).virtualComplex k hΓ n B)
            (by rw [hdim]; ring))) ≫
        (intervalDiagramTotalPushforwardIso _
          (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal
          ((σ.restrictAtlas s).partialVirtualDiagram k hΓ (dim t - 1) B) _).inv ≫
        intervalDiagramTotalMap _
          (σ.partialVirtualDiagramBoundaryIicInclusion hst k hΓ (dim t - 1) B ≫
            Functor.whiskerRight ((σ.restrictAtlas t).boundaryPartialVirtualDiagramι k hΓ B)
              (pushforward
                (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
                (isStratification_iff.1 σ.isStratification_baseStratum t
                  |>.isProperMap_ofHom_subtypeVal))) ≫
        (intervalDiagramTotalPushforwardIso _
          (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal
          ((σ.restrictAtlas t).partialVirtualDiagram k hΓ (dim t - 1) B) _).hom ≫
        (pushforward _ _).map
          ((σ.restrictAtlas t).virtualComplexReindexIso k hΓ B (-1) (by ring)).hom := by
  -- the boundary chain maps on flag totals, moved inside the map of flag totals, for arbitrary
  -- spaces and diagrams: the composites are typed through the virtual complexes, which are flag
  -- totals only by definition, so the step is stated with the goal's bracketing and applied by
  -- unification
  have key : ∀ {Yₛ Y Yₜ Z : TopCat.{u}} (fₛ : Yₛ ⟶ Z) (pₛ : IsProperMap fₛ) (g : Y ⟶ Yₜ)
      (pg : IsProperMap g) (fₜ : Yₜ ⟶ Z) (pₜ : IsProperMap fₜ) (N : ℤ)
      {Dₛ : IntervalDiagram (Iic B) (KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) Yₛ)}
      {D : IntervalDiagram (Iic B) (KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) Y)}
      {Dₜ : IntervalDiagram (Iic B) (KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) Yₜ)}
      {W : KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) Yₜ}
      (φ : Dₛ ⋙ pushforward fₛ pₛ ⟶ D ⋙ pushforward g pg ⋙ pushforward fₜ pₜ)
      (ι : D ⋙ pushforward g pg ⟶ Dₜ) (R : intervalDiagramTotal Dₜ N ⟶ W),
      ((intervalDiagramTotalPushforwardIso fₛ pₛ Dₛ N).inv ≫
          intervalDiagramTotalMap N φ ≫
          (intervalDiagramTotalPushforwardIso fₜ pₜ (D ⋙ pushforward g pg) N).hom ≫
          (pushforward fₜ pₜ).map (intervalDiagramTotalPushforwardIso g pg D N).hom) ≫
        (pushforward fₜ pₜ).map
          ((intervalDiagramTotalPushforwardIso g pg D N).inv ≫ intervalDiagramTotalMap N ι ≫ R) =
      (intervalDiagramTotalPushforwardIso fₛ pₛ Dₛ N).inv ≫
        intervalDiagramTotalMap N (φ ≫ Functor.whiskerRight ι (pushforward fₜ pₜ)) ≫
        (intervalDiagramTotalPushforwardIso fₜ pₜ Dₜ N).hom ≫ (pushforward fₜ pₜ).map R := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ ι R
    simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc,
      intervalDiagramTotalMap_comp]
    rw [Functor.map_comp, pushforward_map_intervalDiagramTotalMap_assoc, Iso.hom_inv_id_assoc]
  rw [virtualComplexStratumMap_def]
  exact congrArg (_ ≫ ·) ((congrArg (· ≫ _)
    (σ.virtualComplexBoundaryIicInclusion_eq_intervalDiagramTotalMap hst k hΓ (dim t - 1) B)).trans
      (key _ _ _ _ _ _ _ _ _ _))

/-- **The untwisted stratum map through the inclusion of closed strata.** After the virtual complex
of `σ.restrictAtlas s` is read in the virtual dimension `dim t - 1`, the untwisted stratum map is
the inclusion of closed strata `virtualComplexIicInclusion` for `s ≤ t`, in the virtual dimension
`dim t - 1`, followed by the pushforward of the reindexing from the virtual dimension `dim t - 1`
to `dim t`. The boundary atlas of `σ.restrictAtlas t` no longer appears. -/
theorem virtualComplexStratumMap_eq_virtualComplexIicInclusion :
    σ.virtualComplexStratumMap hst hdim k hΓ B =
      (KPresheaf.pushforward _ _).map
          (eqToHom (congrArg (fun n ↦ (σ.restrictAtlas s).virtualComplex k hΓ n B)
            (by rw [hdim]; ring))) ≫
        σ.virtualComplexIicInclusion hst.le k hΓ (dim t - 1) B ≫
        (KPresheaf.pushforward _ _).map
          ((σ.restrictAtlas t).virtualComplexReindexIso k hΓ B (-1) (by ring)).hom := by
  rw [virtualComplexStratumMap_eq_intervalDiagramTotalMap,
    partialVirtualDiagramBoundaryIicInclusion_comp_whiskerRight_boundaryPartialVirtualDiagramι,
    virtualComplexIicInclusion_def]
  -- the virtual complexes are flag totals only by definition, so `simp` cannot reassociate the
  -- composite of `virtualComplexIicInclusion_def` with the reindexing
  exact congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

/-- **The untwisted stratum map on the top summand.** On the pushforward of the summand `R_BB`
of the virtual complex of `σ.restrictAtlas s` (`TauCeti.ImplicitAtlas.Core.virtualComplexTopι`),
read in the virtual dimension `dim t - 1`, the untwisted stratum map is the map of top partial
complexes `partialVirtualComplexBoundaryIicInclusion`, followed by the pushforward of Tau Ceti's
boundary chain map `N_BB ⟶ R_BB^(dim t - 1)` of `σ.restrictAtlas t`, the summand `R_BB` of its
virtual complex in the virtual dimension `dim t - 1`, and the reindexing to the virtual dimension
`dim t`. -/
@[reassoc]
theorem pushforward_map_virtualComplexTopι_comp_virtualComplexStratumMap :
    (KPresheaf.pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
        (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal).map
      ((σ.restrictAtlas s).virtualComplexTopι k hΓ (dim s) B) ≫
      σ.virtualComplexStratumMap hst hdim k hΓ B =
    (KPresheaf.pushforward _ _).map
        (eqToHom (congrArg (fun n ↦ (σ.restrictAtlas s).partialVirtualComplex k n B (subset_refl B))
          (by rw [hdim]; ring))) ≫
      σ.partialVirtualComplexBoundaryIicInclusion hst k (dim t - 1) B B (subset_refl B) ≫
      (KPresheaf.pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
        (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal).map
        ((σ.restrictAtlas t).boundaryPartialVirtualComplexι k B (subset_refl B) ≫
          (σ.restrictAtlas t).virtualComplexTopι k hΓ (dim t - 1) B ≫
          ((σ.restrictAtlas t).virtualComplexReindexIso k hΓ B (-1) (by ring)).hom) := by
  rw [virtualComplexStratumMap_def, ← Functor.map_comp_assoc,
    eqToHom_naturality (fun n ↦ (σ.restrictAtlas s).virtualComplexTopι k hΓ n B)
      (show dim s = dim t - 1 by rw [hdim]; ring),
    Functor.map_comp_assoc,
    pushforward_map_virtualComplexTopι_comp_virtualComplexBoundaryIicInclusion_assoc,
    ← Functor.map_comp]
  refine congrArg (_ ≫ _ ≫ ·) (congrArg (KPresheaf.pushforward _ _).map ?_)
  -- the virtual complexes are flag totals only by definition, so the composites are
  -- reassociated by hand around the top-summand lemma of the boundary chain maps
  have h :=
    pushforward_map_virtualComplexTopι_comp_intervalDiagramTotalMap_boundaryPartialVirtualDiagramι
      (σ.restrictAtlas t) k hΓ B
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _)))

open KPresheaf in
/-- **The inclusion of closed strata commutes with the reindexing.** For `s ≤ t` and
`n + m = n'`, the inclusion of closed strata `virtualComplexIicInclusion` in the virtual dimension
`n'`, followed by the pushforward of Tau Ceti's reindexing `virtualComplexReindexIso` of
`σ.restrictAtlas t` from `n'` to `n`, is the pushforward of the reindexing of `σ.restrictAtlas s`
followed by the shift by `-m` of the inclusion of closed strata in the virtual dimension `n`. There
is no sign: both reindexings carry the same sign `(-1)^(m n)`
(`TauCeti.ImplicitAtlas.Core.virtualComplexReindexIso_hom_eq`). -/
@[reassoc]
theorem virtualComplexIicInclusion_comp_virtualComplexReindexIso_hom
    (h : s ≤ t) {n n' : ℤ} (m : ℤ) (hn : n + m = n') :
    σ.virtualComplexIicInclusion h k hΓ n' B ≫
      (pushforward _ _).map ((σ.restrictAtlas t).virtualComplexReindexIso k hΓ B m hn).hom =
    (pushforward _ _).map ((σ.restrictAtlas s).virtualComplexReindexIso k hΓ B m hn).hom ≫
      Functor.whiskerRight (σ.virtualComplexIicInclusion h k hΓ n B)
        (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-m)) := by
  -- the sign `(-1)^(m n)` of both reindexings, moved out of the pushforwards; stated for arbitrary
  -- K-presheaves, so that the virtual complexes are matched with flag totals by unification
  have key : ∀ {Y₁ Y₂ Z : TopCat.{u}} (f₁ : Y₁ ⟶ Z) (p₁ : IsProperMap f₁) (f₂ : Y₂ ⟶ Z)
      (p₂ : IsProperMap f₂) {P P' : KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) Y₁}
      {Q Q' : KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) Y₂}
      (a : (pushforward f₁ p₁).obj P ⟶ (pushforward f₂ p₂).obj Q) (x : Q ⟶ Q') (y : P ⟶ P')
      (b : (pushforward f₁ p₁).obj P' ⟶ (pushforward f₂ p₂).obj Q') (c : ℤˣ),
      a ≫ (pushforward f₂ p₂).map x = (pushforward f₁ p₁).map y ≫ b →
        a ≫ (pushforward f₂ p₂).map (c • x) = (pushforward f₁ p₁).map (c • y) ≫ b := by
    intro _ _ _ _ _ _ _ _ _ _ _ a x y b c H
    rw [Units.smul_def, Units.smul_def, pushforward_map_smul, pushforward_map_smul,
      Preadditive.comp_zsmul, Preadditive.zsmul_comp, H]
  rw [virtualComplexIicInclusion_def, virtualComplexIicInclusion_def,
    ImplicitAtlas.Core.virtualComplexReindexIso_hom_eq,
    ImplicitAtlas.Core.virtualComplexReindexIso_hom_eq]
  exact key _ _ _ _ _ _ _ _ _
    (intervalDiagramTotalMap_pushforward_comp_map_intervalDiagramTotalShiftIso_hom m _
      (σ.partialVirtualDiagramIicInclusion_comp_whiskerRight_partialVirtualDiagramReindexIso_hom
        h hΓ B m hn))

open KPresheaf in
/-- **The composite of two untwisted stratum maps does not depend on the stratum in between.**
For `s < t < u` with `dim t = dim s + 1` and `dim u = dim t + 1`, the untwisted stratum map from
`s` to `t` followed by the shift by `1` of the one from `t` to `u` is the following map, in which
`t` does not appear: read the virtual complex of `σ.restrictAtlas s` in the virtual dimension
`dim u - 2`, apply the map of flag totals of the inclusion of closed strata
`partialVirtualDiagramIicInclusion` for `s ≤ u` between the pushforwards along `X^≤s → X` and
`X^≤u → X` (`TopCat.KPresheaf.intervalDiagramTotalPushforwardIso`), then reindex the virtual
complex of `σ.restrictAtlas u` from `dim u - 2` to `dim u - 1`, and then, under the shift by `1`,
from `dim u - 1` to `dim u`. There is no sign besides those of the two reindexings of
`σ.restrictAtlas u`; in particular the composite through `t` equals the composite through any
other such stratum (`virtualComplexStratumMap_comp_whiskerRight_virtualComplexStratumMap_congr`).
-/
@[reassoc]
theorem virtualComplexStratumMap_comp_whiskerRight_virtualComplexStratumMap {s t u : S}
    (hst : s < t) (htu : t < u) (hdim : dim t = dim s + 1) (hdim' : dim u = dim t + 1) :
    σ.virtualComplexStratumMap hst hdim k hΓ B ≫
        Functor.whiskerRight (σ.virtualComplexStratumMap htu hdim' k hΓ B)
          (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ)) =
      (pushforward _ _).map
          (eqToHom (congrArg (fun n ↦ (σ.restrictAtlas s).virtualComplex k hΓ n B)
            (by rw [hdim', hdim]; ring))) ≫
        (intervalDiagramTotalPushforwardIso _
          (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal
          ((σ.restrictAtlas s).partialVirtualDiagram k hΓ (dim u - 2) B) _).inv ≫
        intervalDiagramTotalMap _
          (σ.partialVirtualDiagramIicInclusion (hst.trans htu).le k hΓ (dim u - 2) B) ≫
        (intervalDiagramTotalPushforwardIso _
          (isStratification_iff.1 σ.isStratification_baseStratum u).isProperMap_ofHom_subtypeVal
          ((σ.restrictAtlas u).partialVirtualDiagram k hΓ (dim u - 2) B) _).hom ≫
        (pushforward _ _).map
          ((σ.restrictAtlas u).virtualComplexReindexIso k hΓ B (d := dim u - 1) (-1)
            (by ring)).hom ≫
        Functor.whiskerRight
          ((pushforward _ _).map
            ((σ.restrictAtlas u).virtualComplexReindexIso k hΓ B (d := dim u) (-1)
              (by ring)).hom)
          (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ)) := by
  -- a change of virtual dimension commutes with the map of flag totals of the inclusion
  have hI : ∀ {a b : S} (hab : a ≤ b) {n n' : ℤ} (h : n = n'),
      (pushforward _ _).map
          (eqToHom (congrArg (fun n ↦ (σ.restrictAtlas a).virtualComplex k hΓ n B) h)) ≫
        (intervalDiagramTotalPushforwardIso _
          (isStratification_iff.1 σ.isStratification_baseStratum a).isProperMap_ofHom_subtypeVal
          ((σ.restrictAtlas a).partialVirtualDiagram k hΓ n' B) _).inv ≫
        intervalDiagramTotalMap _ (σ.partialVirtualDiagramIicInclusion hab k hΓ n' B) ≫
        (intervalDiagramTotalPushforwardIso _
          (isStratification_iff.1 σ.isStratification_baseStratum b).isProperMap_ofHom_subtypeVal
          ((σ.restrictAtlas b).partialVirtualDiagram k hΓ n' B) _).hom =
      ((intervalDiagramTotalPushforwardIso _
          (isStratification_iff.1 σ.isStratification_baseStratum a).isProperMap_ofHom_subtypeVal
          ((σ.restrictAtlas a).partialVirtualDiagram k hΓ n B) _).inv ≫
        intervalDiagramTotalMap _ (σ.partialVirtualDiagramIicInclusion hab k hΓ n B) ≫
        (intervalDiagramTotalPushforwardIso _
          (isStratification_iff.1 σ.isStratification_baseStratum b).isProperMap_ofHom_subtypeVal
          ((σ.restrictAtlas b).partialVirtualDiagram k hΓ n B) _).hom) ≫
        (pushforward _ _).map
          (eqToHom (congrArg (fun n ↦ (σ.restrictAtlas b).virtualComplex k hΓ n B) h)) := by
    intro _ _ _ _ _ h
    subst h
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
    exact (Category.comp_id _).symm
  -- a change of virtual dimension commutes with the reindexing
  have hR : ∀ {n₁ n₁' n₂ n₂' : ℤ} (h₁ : n₁ = n₁') (h₂ : n₂ = n₂') (hn : n₂ + -1 = n₁)
      (hn' : n₂' + -1 = n₁'),
      (pushforward _ _).map
          (eqToHom (congrArg (fun n ↦ (σ.restrictAtlas t).virtualComplex k hΓ n B) h₁)) ≫
        (pushforward _ _).map
          ((σ.restrictAtlas t).virtualComplexReindexIso k hΓ B (-1) hn').hom =
      (pushforward _ _).map
          ((σ.restrictAtlas t).virtualComplexReindexIso k hΓ B (-1) hn).hom ≫
        Functor.whiskerRight
          ((pushforward
            (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
            (isStratification_iff.1 σ.isStratification_baseStratum t
              |>.isProperMap_ofHom_subtypeVal)).map
            (eqToHom (congrArg (fun n ↦ (σ.restrictAtlas t).virtualComplex k hΓ n B) h₂)))
          (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ)) := by
    intro _ _ _ _ h₁ h₂ _ _
    subst h₁ h₂
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Functor.whiskerRight_id',
      Category.id_comp]
    exact (Category.comp_id _).symm
  -- the bookkeeping of the composites, for arbitrary morphisms of functors: the virtual complexes
  -- are flag totals only by definition, so the goal is not rewritten directly but matched with
  -- this statement by unification
  have key : ∀ {F : CochainComplex (ModuleCat.{u} k) ℤ ⥤ CochainComplex (ModuleCat.{u} k) ℤ}
      {Yₜ Yᵤ : TopCat.{u}} {fₜ : Yₜ ⟶ TopCat.of X} {pₜ : IsProperMap fₜ} {fᵤ : Yᵤ ⟶ TopCat.of X}
      {pᵤ : IsProperMap fᵤ} {T T₂ : KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) Yₜ}
      {U₃ : KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) Yᵤ}
      {P₀ P₁ Q₁ Q₂ Q₃ U₁ U₂ W P₁' Q₁' Q₂' Q₃' V₂ V₃ :
        KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X)}
      {e₁ : P₀ ⟶ P₁} {a₁ : P₁ ⟶ Q₁} {b₁ : Q₁ ⟶ Q₂} {c₁ : Q₂ ⟶ Q₃}
      {R₁ : Q₃ ⟶ (pushforward fₜ pₜ).obj (T ⋙ F)}
      {e₂ : (pushforward fₜ pₜ).obj T ⟶ (pushforward fₜ pₜ).obj T₂}
      {a₂ : (pushforward fₜ pₜ).obj T₂ ⟶ U₁} {b₂ : U₁ ⟶ U₂} {c₂ : U₂ ⟶ (pushforward fᵤ pᵤ).obj U₃}
      {R₂ : (pushforward fᵤ pᵤ).obj U₃ ⟶ W}
      {eₛ : P₁ ⟶ P₁'} {a₁' : P₁' ⟶ Q₁'} {b₁' : Q₁' ⟶ Q₂'} {c₁' : Q₂' ⟶ Q₃'} {eₜ : Q₃ ⟶ Q₃'}
      {Rₜ : Q₃' ⟶ (pushforward fₜ pₜ).obj (T₂ ⋙ F)} {a₂' : Q₃' ⟶ Q₂'} {b₂' : Q₂' ⟶ V₂}
      {c₂' : V₂ ⟶ V₃} {R' : V₃ ⟶ (pushforward fᵤ pᵤ).obj (U₃ ⋙ F)}
      {e : P₀ ⟶ P₁'} {b : Q₁' ⟶ V₂},
      eₜ ≫ Rₜ = R₁ ≫ Functor.whiskerRight e₂ F →
      eₛ ≫ a₁' ≫ b₁' ≫ c₁' = (a₁ ≫ b₁ ≫ c₁) ≫ eₜ →
      e₁ ≫ eₛ = e →
      (a₂' ≫ b₂' ≫ c₂') ≫ R' = Rₜ ≫ Functor.whiskerRight (a₂ ≫ b₂ ≫ c₂) F →
      c₁' ≫ a₂' = 𝟙 _ →
      b₁' ≫ b₂' = b →
      (e₁ ≫ a₁ ≫ b₁ ≫ c₁ ≫ R₁) ≫ Functor.whiskerRight (e₂ ≫ a₂ ≫ b₂ ≫ c₂ ≫ R₂) F =
        e ≫ a₁' ≫ b ≫ c₂' ≫ R' ≫ Functor.whiskerRight R₂ F := by
    introv ha hb hc hd hiso he
    subst hc he
    simp only [Functor.whiskerRight_comp, Category.assoc] at hd ⊢
    simp only [Category.assoc] at hb hd ⊢
    rw [← reassoc_of% ha, ← reassoc_of% hb, ← reassoc_of% hd, reassoc_of% hiso]
  rw [virtualComplexStratumMap_eq_intervalDiagramTotalMap_partialVirtualDiagramIicInclusion,
    virtualComplexStratumMap_eq_intervalDiagramTotalMap_partialVirtualDiagramIicInclusion]
  have h₁ : dim t - 1 = dim u - 2 := by rw [hdim']; ring
  have h₂ : dim t = dim u - 1 := by rw [hdim']; ring
  have ha := hR h₁ h₂ (by ring) (by ring : dim u - 1 + -1 = dim u - 2)
  have hb := hI hst.le h₁
  have hd :=
    σ.intervalDiagramTotalMap_partialVirtualDiagramIicInclusion_comp_virtualComplexReindexIso_hom
      k hΓ B htu.le (n := dim u - 1) (n' := dim u - 2) (-1) (by ring)
  have he : intervalDiagramTotalMap (dim u - 2 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
        (σ.partialVirtualDiagramIicInclusion hst.le k hΓ (dim u - 2) B) ≫
      intervalDiagramTotalMap (dim u - 2 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
        (σ.partialVirtualDiagramIicInclusion htu.le k hΓ (dim u - 2) B) =
      intervalDiagramTotalMap (dim u - 2 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
        (σ.partialVirtualDiagramIicInclusion (hst.trans htu).le k hΓ (dim u - 2) B) := by
    rw [← intervalDiagramTotalMap_comp,
      partialVirtualDiagramIicInclusion_comp_partialVirtualDiagramIicInclusion]
  exact key ha hb (by rw [← Functor.map_comp, eqToHom_trans]) hd (Iso.hom_inv_id _) he

/-- **The composite of two untwisted stratum maps through two middle strata.** For `s < t < u` and
`s < t' < u` with `dim t = dim t' = dim s + 1` and `dim u = dim t + 1 = dim t' + 1`, the composite
of the untwisted stratum maps through `t` equals the composite through `t'`: both are the map of
`virtualComplexStratumMap_comp_whiskerRight_virtualComplexStratumMap`, which does not involve the
stratum in between. -/
@[reassoc]
theorem virtualComplexStratumMap_comp_whiskerRight_virtualComplexStratumMap_congr {s t t' u : S}
    (hst : s < t) (htu : t < u) (hdim : dim t = dim s + 1) (hdim' : dim u = dim t + 1)
    (hst' : s < t') (htu' : t' < u) (hdim₂ : dim t' = dim s + 1) (hdim₂' : dim u = dim t' + 1) :
    σ.virtualComplexStratumMap hst hdim k hΓ B ≫
        Functor.whiskerRight (σ.virtualComplexStratumMap htu hdim' k hΓ B)
          (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ)) =
      σ.virtualComplexStratumMap hst' hdim₂ k hΓ B ≫
        Functor.whiskerRight (σ.virtualComplexStratumMap htu' hdim₂' k hΓ B)
          (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ)) := by
  rw [virtualComplexStratumMap_comp_whiskerRight_virtualComplexStratumMap,
    virtualComplexStratumMap_comp_whiskerRight_virtualComplexStratumMap]

/-- **The composite of two untwisted stratum maps through two middle strata, in each degree.** On
a compact set `K` and in degree `q`, the component of degree `q` of the untwisted stratum map from
`s` to `t` followed by the component of degree `q + 1` of the one from `t` to `u` equals the same
composite through `t'`. This is
`virtualComplexStratumMap_comp_whiskerRight_virtualComplexStratumMap_congr` in each degree. -/
@[reassoc]
theorem virtualComplexStratumMap_app_f_comp_virtualComplexStratumMap_app_f_congr {s t t' u : S}
    (hst : s < t) (htu : t < u) (hdim : dim t = dim s + 1) (hdim' : dim u = dim t + 1)
    (hst' : s < t') (htu' : t' < u) (hdim₂ : dim t' = dim s + 1) (hdim₂' : dim u = dim t' + 1)
    (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ) (q : ℤ) :
    ((σ.virtualComplexStratumMap hst hdim k hΓ B).app K).f q ≫
        ((σ.virtualComplexStratumMap htu hdim' k hΓ B).app K).f (q + 1) =
      ((σ.virtualComplexStratumMap hst' hdim₂ k hΓ B).app K).f q ≫
        ((σ.virtualComplexStratumMap htu' hdim₂' k hΓ B).app K).f (q + 1) := by
  have h := congrArg (fun φ ↦ (φ.app K).f q)
    (σ.virtualComplexStratumMap_comp_whiskerRight_virtualComplexStratumMap_congr k hΓ B hst htu
      hdim hdim' hst' htu' hdim₂ hdim₂')
  simpa using h
end Untwisted

/-! ### The pieces and the stratum maps -/

section Twisted

variable {σ} {k : Type u} [CommRing k] (o : σ.Orientation k)
  (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (B : Finset A)

/-- **The piece of a stratum of the stratified virtual complex.** For a stratum `s`, the
K-presheaf of cochain complexes `C_vir(− ∩ X^≤s rel ∂; B) ⊗ o_s` on `X`: the pushforward along the
closed inclusion `X^≤s → X` of the virtual complex `C_vir(−; B)` of `σ.restrictAtlas s`, in its
virtual dimension `dim s`, tensored in each degree with `k ⊗[ℤ] o_s`. It is not shifted: its
term of degree `q` is that of the virtual complex, tensored with the line. -/
-- Exposed so that the stratum maps, which are typed through the piece, can be written with its
-- body.
@[expose]
def stratumVirtualComplex (s : S) :
    TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X) :=
  (KPresheaf.pushforward
      (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
      (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal).obj
    ((σ.restrictAtlas s).virtualComplex k hΓ (dim s) B) ⋙
  (tensorRight (ModuleCat.of k (k ⊗[ℤ] o.line s))).mapHomologicalComplex _

/-- The piece of `s` is the pushforward of the virtual complex of `σ.restrictAtlas s`, followed
by the tensor product with `k ⊗[ℤ] o_s` in each degree. -/
theorem stratumVirtualComplex_def (s : S) :
    stratumVirtualComplex o hΓ B s =
      (KPresheaf.pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
        (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal).obj
          ((σ.restrictAtlas s).virtualComplex k hΓ (dim s) B) ⋙
        (tensorRight (ModuleCat.of k (k ⊗[ℤ] o.line s))).mapHomologicalComplex _ :=
  (rfl)

/-- On a compact set `K ⊆ X`, the piece of `s` is the virtual complex of `σ.restrictAtlas s` at
the compact set `K ∩ X^≤s`, tensored in each degree with `k ⊗[ℤ] o_s`. -/
@[simp]
theorem stratumVirtualComplex_obj (s : S) (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ) :
    (stratumVirtualComplex o hΓ B s).obj K =
      ((tensorRight (ModuleCat.of k (k ⊗[ℤ] o.line s))).mapHomologicalComplex _).obj
        (((σ.restrictAtlas s).virtualComplex k hΓ (dim s) B).obj
          (Opposite.op (TopologicalSpace.Compacts.properPreimage
            (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal
            K.unop))) :=
  (rfl)

/-- For compact sets `L ⊆ K` of `X`, the restriction map of the piece of `s` from `K` to `L` is
the restriction map of the virtual complex of `σ.restrictAtlas s` from `K ∩ X^≤s` to `L ∩ X^≤s`,
tensored in each degree with `k ⊗[ℤ] o_s`. -/
@[simp]
theorem stratumVirtualComplex_map (s : S)
    {K L : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ} (f : K ⟶ L) :
    (stratumVirtualComplex o hΓ B s).map f =
      ((tensorRight (ModuleCat.of k (k ⊗[ℤ] o.line s))).mapHomologicalComplex _).map
        (((σ.restrictAtlas s).virtualComplex k hΓ (dim s) B).map
          ((TopologicalSpace.Compacts.properPreimage_mono
            (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal
            ).functor.op.map f)) :=
  (rfl)

/-- **The piece of a stratum with empty closed stratum vanishes.** If the closed stratum `X^≤s`
of the base is empty, then the piece of `s` is zero on every compact set: the virtual complex of
`σ.restrictAtlas s` vanishes (`TauCeti.ImplicitAtlas.Core.isZero_virtualComplex_obj_of_isEmpty`),
and so does its tensor product with `k ⊗[ℤ] o_s`. By `preimage_baseStratum_Iic_eq_empty`, the
hypothesis holds when no regular locus `X_I^reg` meets the closed stratum `X_I^≤s`. -/
theorem isZero_stratumVirtualComplex_obj {s : S} (hs : σ.baseStratum ⁻¹' Iic s = ∅)
    (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ) :
    Limits.IsZero ((stratumVirtualComplex o hΓ B s).obj K) := by
  have : IsEmpty (σ.baseStratum ⁻¹' Iic s) := by
    rw [hs]
    infer_instance
  rw [stratumVirtualComplex_obj]
  exact Functor.map_isZero _
    ((σ.restrictAtlas s).isZero_virtualComplex_obj_of_isEmpty k hΓ _ B _)

/-- **The stratum map.** For `s < t` with `dim t = dim s + 1`, the map of degree one from the
piece of `s` to the shift by `1` of the piece of `t`: the untwisted stratum map
`virtualComplexStratumMap` tensored with the base change to `k` of the coboundary
`o.coboundary hst hdim : o_s ≅ o_t`, followed by the commutation of the tensor product with the
shift (`CategoryTheory.Functor.mapCochainComplexShiftIso`, the identity in each degree). It has no
sign besides that of `virtualComplexStratumMap`, which in degree `q` is `(-1)^(q - dim s)`; see
the module docstring for this convention. -/
def stratumVirtualComplexMap {s t : S} (hst : s < t) (hdim : dim t = dim s + 1) :
    stratumVirtualComplex o hΓ B s ⟶
      stratumVirtualComplex o hΓ B t ⋙ shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ) :=
  Functor.whiskerRight (σ.virtualComplexStratumMap hst hdim k hΓ B)
      ((tensorRight (ModuleCat.of k (k ⊗[ℤ] o.line s))).mapHomologicalComplex _) ≫
    Functor.whiskerLeft _ (NatTrans.mapHomologicalComplex
      ((tensoringRight (ModuleCat.{u} k)).map
        (ModuleCat.ofHom ((o.coboundary hst hdim).hom.hom.baseChange k))) _) ≫
    Functor.whiskerLeft
      ((KPresheaf.pushforward _ _).obj ((σ.restrictAtlas t).virtualComplex k hΓ (dim t) B))
      ((tensorRight (ModuleCat.of k (k ⊗[ℤ] o.line t))).mapCochainComplexShiftIso 1).hom

/-- The stratum map is `virtualComplexStratumMap` tensored with the base change of the
coboundary, followed by the commutation of the tensor product with the shift. -/
theorem stratumVirtualComplexMap_def {s t : S} (hst : s < t) (hdim : dim t = dim s + 1) :
    stratumVirtualComplexMap o hΓ B hst hdim =
      Functor.whiskerRight (σ.virtualComplexStratumMap hst hdim k hΓ B)
          ((tensorRight (ModuleCat.of k (k ⊗[ℤ] o.line s))).mapHomologicalComplex _) ≫
        Functor.whiskerLeft _ (NatTrans.mapHomologicalComplex
          ((tensoringRight (ModuleCat.{u} k)).map
            (ModuleCat.ofHom ((o.coboundary hst hdim).hom.hom.baseChange k))) _) ≫
        Functor.whiskerLeft
          ((KPresheaf.pushforward _ _).obj ((σ.restrictAtlas t).virtualComplex k hΓ (dim t) B))
          ((tensorRight (ModuleCat.of k (k ⊗[ℤ] o.line t))).mapCochainComplexShiftIso 1).hom :=
  (rfl)

/-- **The stratum map in each degree.** On a compact set `K` and in degree `q`, the stratum map is
the degree-`q` component of `virtualComplexStratumMap` tensored with the base change to `k` of the
coboundary `o_s ≅ o_t`. -/
@[simp]
theorem stratumVirtualComplexMap_app_f {s t : S} (hst : s < t) (hdim : dim t = dim s + 1)
    (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ) (q : ℤ) :
    ((stratumVirtualComplexMap o hΓ B hst hdim).app K).f q =
      ((σ.virtualComplexStratumMap hst hdim k hΓ B).app K).f q ⊗ₘ
        ModuleCat.ofHom ((o.coboundary hst hdim).hom.hom.baseChange k) := by
  rw [stratumVirtualComplexMap_def, tensorHom_def]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    NatTrans.mapHomologicalComplex_app_f, Functor.mapCochainComplexShiftIso_hom_app_f,
    Functor.flip_obj_map, Functor.flip_map_app, curriedTensor_map_app, curriedTensor_obj_map]
  -- the identity is typed with the term of degree `q + 1` of the piece of `t`, which is the term of
  -- degree `q` of its shift only by definition
  exact congrArg (_ ≫ ·) (Category.comp_id _)

end Twisted

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
