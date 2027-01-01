/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.StratumInclusion
public import SymplecticGeometry.Topology.Sheaves.KSheaf.IntervalDiagram.Total
public import TauCeti.Topology.ImplicitAtlas.Boundary.PartialComplex
public import TauCeti.Topology.ImplicitAtlas.VirtualComplex.Reindex
import SymplecticGeometry.Algebra.Category.ModuleCat.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.VirtualComplex
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Diamond
import SymplecticGeometry.Topology.Stratification.CellLike
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import TauCeti.Topology.Stratification.Dimension

/-!
# The pieces of the stratified virtual complex, the stratum maps and the double complex

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a finite preorder
`S` with dimension function `dim`, with orientation data `o` over a commutative ring `k`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Orientation`), and let `B` be a finite
set of indices. Following Pardon [Pardon2016], Definition 6.2.2, the stratified virtual complex is
built from one piece for each stratum and one map for each pair of adjacent strata. This file
defines both, and the inclusion of closed strata between the virtual complexes that the
stratum maps are built from, shows that the square of the stratum maps vanishes, and assembles
them into a double complex.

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
* `stratifiedVirtualDoubleComplex o hΓ B`: for a poset `S`, the K-presheaf on `X` of double
  complexes whose column of index `p` is `stratifiedVirtualColumn o hΓ B p`, the biproduct of the
  pieces of the strata of dimension `p`, each shifted by `p`, and whose horizontal differential
  `stratifiedVirtualColumnD` has the shifts of the stratum maps as components
  (`ι_stratifiedVirtualColumnD_π`). It is built with `CochainComplex.of` in the category of
  K-presheaves of cochain complexes and `HomologicalComplex.asFunctor`.

The lemmas `virtualComplexStratumMap_def` and `stratumVirtualComplexMap_def` state the composites,
and `stratumVirtualComplexMap_app_f` gives the stratum map in each degree as the tensor product of
`virtualComplexStratumMap` with the coboundary. After the change of virtual dimension,
`virtualComplexStratumMap_eq_intervalDiagramTotalMap` writes `virtualComplexStratumMap` as one map
of flag totals, of `partialVirtualDiagramBoundaryIicInclusion` followed by the pushed-forward
boundary chain maps, between pushforwards (`TopCat.KPresheaf.intervalDiagramTotalPushforwardMap`),
followed by the reindexing; it follows from
`virtualComplexBoundaryIicInclusion_eq_intervalDiagramTotalMap`. Since that map of interval
diagrams is the inclusion of closed strata `partialVirtualDiagramIicInclusion` for `s ≤ t`
(`partialVirtualDiagramBoundaryIicInclusion_comp_whiskerRight_boundaryPartialVirtualDiagramι`),
`virtualComplexStratumMap_eq_virtualComplexIicInclusion` writes `virtualComplexStratumMap` without
the boundary atlas, as `virtualComplexIicInclusion hst.le k hΓ (dim t - 1) B`, the map of flag
totals between pushforwards of that inclusion, followed by the reindexing. For any `s ≤ t`,
`virtualComplexIicInclusion` commutes with the reindexing for any change of virtual dimension,
with no sign
(`virtualComplexIicInclusion_comp_virtualComplexReindexIso_hom`):
Tau Ceti's reindexing is, up to one constant sign, the map of flag totals of the library's
reindexing of partial virtual diagrams (`virtualComplexReindexIso_hom_eq`), which commutes with the
inclusion of closed strata, and the signs of `σ.restrictAtlas s` and `σ.restrictAtlas t` agree.
For `s < t < u` with `dim t = dim s + 1` and `dim u = dim t + 1`, these two facts and the
composition law `virtualComplexIicInclusion_comp_virtualComplexIicInclusion`
give the composite of the stratum map `s → t` with the shift of the stratum map `t → u`
(`virtualComplexStratumMap_comp_whiskerRight_virtualComplexStratumMap`): the inclusion of
closed strata `virtualComplexIicInclusion` for `s ≤ u`, followed by two reindexings of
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

**The square of the stratum maps vanishes.** In each degree, the composite of the stratum map
from `s` to `t` with the shift of the one from `t` to `u` is the tensor product of the composite
of the untwisted stratum maps with that of the coboundaries
(`stratumVirtualComplexMap_comp_whiskerRight_stratumVirtualComplexMap_app_f`). For a finite poset
`S` and `dim u = dim s + 2`, the sum of these composites over the strata `t` between `s` and `u`
of dimension `dim s + 1` is zero (`stratumVirtualComplexMap_comp`), following Pardon
[Pardon2016], Lemma 6.1.5 and Definition 6.2.2. If a regular locus `X_I^reg` meets the closed
stratum `X_I^≤s`, then some regular point lies in the stratum `s` itself
(`TauCeti.IsCellLikeOn.inter_preimage_singleton_nonempty_iff`), so exactly two strata lie
between `s` and `u`, incomparable since both have dimension `dim s + 1`
(`TauCeti.IsCellLikeOn.exists_Ioo_eq_pair`). The untwisted composites
through them agree, as above, and condition 3 makes the two composites of coboundaries opposite
(`Orientation.baseChange_coboundary_comp_coboundary_eq_neg`,
`CellLike/Orientation/Diamond.lean`), so the two terms cancel. Otherwise the piece of `s`
vanishes, as above. The proof has the structure of
`SymplecticGeometry.stratifiedChainsAlongColumnD_comp_stratifiedChainsAlongColumnD`
(`AlgebraicTopology/Singular/StratifiedChains/Along.lean`), its analogue for the stratified
chains of a manifold. It uses that `S` is a poset: in a preorder, several equivalent strata may
lie between `s` and `u`, and only their equivalence classes are two.

**The stratified double complex.** The square of `stratifiedVirtualColumnD` vanishes
(`stratifiedVirtualColumnD_comp_stratifiedVirtualColumnD`): its component from the piece of `s`
to that of `u` is the shift by `p` of the sum of `stratumVirtualComplexMap_comp`, followed by
identifications of shifts (`shiftFunctorAdd'`) that do not depend on the stratum in between. On a
compact set, the column of index `p` is the biproduct of the shifted pieces at that set
(`stratifiedVirtualDoubleComplexXIso`), and it vanishes when no stratum has dimension `p`
(`isZero_stratifiedVirtualDoubleComplex_obj_X`).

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
opposite orientations (`stratumVirtualComplexMap_comp`, above).

With columns `P_s[dim s]` (Mathlib's shift, whose differential is `(-1)^(dim s)` times that of
`P_s`), the shifts of the stratum maps commute with the differentials, so they form a double
complex whose total complex has in degree `q` the sum of the degree-`q` terms of the pieces. The
lines carry no parity (see `CellLike/Orientation/Basic.lean`), so Pardon's Koszul signs do not
appear.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Lemma 6.1.5
  and Definition 6.2.2.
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
the virtual dimension `n`. It is the map of flag totals between pushforwards
(`TopCat.KPresheaf.intervalDiagramTotalPushforwardMap`) of the inclusion of closed strata
`partialVirtualDiagramIicInclusion h k hΓ n B`. -/
def virtualComplexIicInclusion :
    (pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
        (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal).obj
      ((σ.restrictAtlas s).virtualComplex k hΓ n B) ⟶
    (pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
        (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal).obj
      ((σ.restrictAtlas t).virtualComplex k hΓ n B) :=
  intervalDiagramTotalPushforwardMap _ (σ.partialVirtualDiagramIicInclusion h k hΓ n B)

open KPresheaf in
/-- `virtualComplexIicInclusion` is the map of flag totals between pushforwards of
`partialVirtualDiagramIicInclusion`. -/
theorem virtualComplexIicInclusion_def :
    σ.virtualComplexIicInclusion h k hΓ n B =
      intervalDiagramTotalPushforwardMap _ (σ.partialVirtualDiagramIicInclusion h k hΓ n B) :=
  (rfl)

open KPresheaf in
/-- **The inclusions of closed strata compose.** For `s ≤ t ≤ w`, the inclusion of closed strata
`virtualComplexIicInclusion` for `s ≤ t` followed by the one for `t ≤ w` is the one for `s ≤ w`. -/
@[reassoc (attr := simp)]
theorem virtualComplexIicInclusion_comp_virtualComplexIicInclusion {w : S} (htw : t ≤ w) :
    σ.virtualComplexIicInclusion h k hΓ n B ≫ σ.virtualComplexIicInclusion htw k hΓ n B =
      σ.virtualComplexIicInclusion (h.trans htw) k hΓ n B := by
  rw [virtualComplexIicInclusion_def, virtualComplexIicInclusion_def,
    virtualComplexIicInclusion_def,
    ← σ.partialVirtualDiagramIicInclusion_comp_partialVirtualDiagramIicInclusion h htw]
  exact intervalDiagramTotalPushforwardMap_comp ..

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
map of flag totals between the pushforwards along `X^≤s → X` and `X^≤t → X`
(`TopCat.KPresheaf.intervalDiagramTotalPushforwardMap`) of one map of interval diagrams,
`partialVirtualDiagramBoundaryIicInclusion` followed by Tau Ceti's boundary chain maps
`boundaryPartialVirtualDiagramι` of `σ.restrictAtlas t` pushed forward along `X^≤t → X`, and then
the pushforward of the reindexing from the virtual dimension `dim t - 1` to `dim t`. -/
theorem virtualComplexStratumMap_eq_intervalDiagramTotalMap :
    σ.virtualComplexStratumMap hst hdim k hΓ B =
      (pushforward _ _).map
          (eqToHom (congrArg (fun n ↦ (σ.restrictAtlas s).virtualComplex k hΓ n B)
            (by rw [hdim]; ring))) ≫
        intervalDiagramTotalPushforwardMap _
          (σ.partialVirtualDiagramBoundaryIicInclusion hst k hΓ (dim t - 1) B ≫
            Functor.whiskerRight ((σ.restrictAtlas t).boundaryPartialVirtualDiagramι k hΓ B)
              (pushforward
                (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
                (isStratification_iff.1 σ.isStratification_baseStratum t
                  |>.isProperMap_ofHom_subtypeVal))) ≫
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
      (intervalDiagramTotalPushforwardMap (D' := D ⋙ pushforward g pg) N φ ≫
          (pushforward fₜ pₜ).map (intervalDiagramTotalPushforwardIso g pg D N).hom) ≫
        (pushforward fₜ pₜ).map
          ((intervalDiagramTotalPushforwardIso g pg D N).inv ≫ intervalDiagramTotalMap N ι ≫ R) =
      intervalDiagramTotalPushforwardMap N (φ ≫ Functor.whiskerRight ι (pushforward fₜ pₜ)) ≫
        (pushforward fₜ pₜ).map R := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ ι R
    rw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc, Functor.map_comp,
      pushforward_map_intervalDiagramTotalMap_assoc, intervalDiagramTotalPushforwardMap_comp_assoc]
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
    ← virtualComplexIicInclusion_def]
  -- the two sides differ only in the objects through which the composites are typed: the
  -- pushforwards of the virtual complexes on one side and of the flag totals on the other, which
  -- agree by definition
  rfl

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
    (intervalDiagramTotalPushforwardMap_comp_map_intervalDiagramTotalShiftIso_hom m _
      (σ.partialVirtualDiagramIicInclusion_comp_whiskerRight_partialVirtualDiagramReindexIso_hom
        h hΓ B m hn))

open KPresheaf in
/-- **The composite of two untwisted stratum maps does not depend on the stratum in between.**
For `s < t < u` with `dim t = dim s + 1` and `dim u = dim t + 1`, the untwisted stratum map from
`s` to `t` followed by the shift by `1` of the one from `t` to `u` is the following map, in which
`t` does not appear: read the virtual complex of `σ.restrictAtlas s` in the virtual dimension
`dim u - 2`, apply the inclusion of closed strata `virtualComplexIicInclusion` for `s ≤ u` in that
virtual dimension, then reindex the virtual complex of `σ.restrictAtlas u` from `dim u - 2` to
`dim u - 1`, and then, under the shift by `1`, from `dim u - 1` to `dim u`. There is no sign
besides those of the two reindexings of `σ.restrictAtlas u`; in particular the composite through
`t` equals the composite through any other such stratum
(`virtualComplexStratumMap_comp_whiskerRight_virtualComplexStratumMap_congr`). -/
@[reassoc]
theorem virtualComplexStratumMap_comp_whiskerRight_virtualComplexStratumMap {s t u : S}
    (hst : s < t) (htu : t < u) (hdim : dim t = dim s + 1) (hdim' : dim u = dim t + 1) :
    σ.virtualComplexStratumMap hst hdim k hΓ B ≫
        Functor.whiskerRight (σ.virtualComplexStratumMap htu hdim' k hΓ B)
          (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ)) =
      (pushforward _ _).map
          (eqToHom (congrArg (fun n ↦ (σ.restrictAtlas s).virtualComplex k hΓ n B)
            (by rw [hdim', hdim]; ring))) ≫
        σ.virtualComplexIicInclusion (hst.trans htu).le k hΓ (dim u - 2) B ≫
        (pushforward _ _).map
          ((σ.restrictAtlas u).virtualComplexReindexIso k hΓ B (d := dim u - 1) (-1)
            (by ring)).hom ≫
        Functor.whiskerRight
          ((pushforward _ _).map
            ((σ.restrictAtlas u).virtualComplexReindexIso k hΓ B (d := dim u) (-1)
              (by ring)).hom)
          (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ)) := by
  -- a change of virtual dimension commutes with the inclusion of closed strata
  have hI : ∀ {a b : S} (hab : a ≤ b) {n n' : ℤ} (h : n = n'),
      (pushforward _ _).map
          (eqToHom (congrArg (fun n ↦ (σ.restrictAtlas a).virtualComplex k hΓ n B) h)) ≫
        σ.virtualComplexIicInclusion hab k hΓ n' B =
      σ.virtualComplexIicInclusion hab k hΓ n B ≫
        (pushforward _ _).map
          (eqToHom (congrArg (fun n ↦ (σ.restrictAtlas b).virtualComplex k hΓ n B) h)) := by
    intro _ _ _ _ _ h
    subst h
    simp
  -- a change of virtual dimension commutes with the reindexing
  have hR : ∀ {n₁ n₁' n₂ n₂' : ℤ} (h₁ : n₁ = n₁') (h₂ : n₂ = n₂') (hn : n₂ + -1 = n₁)
      (hn' : n₂' + -1 = n₁'),
      (pushforward _ _).map
          ((σ.restrictAtlas t).virtualComplexReindexIso k hΓ B (-1) hn).hom ≫
        Functor.whiskerRight
          ((pushforward
            (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
            (isStratification_iff.1 σ.isStratification_baseStratum t
              |>.isProperMap_ofHom_subtypeVal)).map
            (eqToHom (congrArg (fun n ↦ (σ.restrictAtlas t).virtualComplex k hΓ n B) h₂)))
          (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ)) =
      (pushforward _ _).map
          (eqToHom (congrArg (fun n ↦ (σ.restrictAtlas t).virtualComplex k hΓ n B) h₁)) ≫
        (pushforward _ _).map
          ((σ.restrictAtlas t).virtualComplexReindexIso k hΓ B (-1) hn').hom := by
    intro _ _ _ _ h₁ h₂ _ _
    subst h₁ h₂
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Functor.whiskerRight_id',
      Category.id_comp]
    exact Category.comp_id _
  have h₁ : dim t - 1 = dim u - 2 := by rw [hdim']; ring
  have h₂ : dim t = dim u - 1 := by rw [hdim']; ring
  -- the inclusion for `t ≤ u` moved past the reindexing of `σ.restrictAtlas u`; the lemma shifts
  -- by `- -1`, which is the shift by `1` of the goal only up to defeq (`rw [neg_neg]` would not
  -- give a type-correct motive), so the type is given
  have hd : _ = _ ≫ Functor.whiskerRight (σ.virtualComplexIicInclusion htu.le k hΓ (dim u - 1) B)
      (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ)) :=
    σ.virtualComplexIicInclusion_comp_virtualComplexReindexIso_hom k hΓ B htu.le
      (n := dim u - 1) (n' := dim u - 2) (-1) (by ring)
  rw [virtualComplexStratumMap_eq_virtualComplexIicInclusion,
    virtualComplexStratumMap_eq_virtualComplexIicInclusion]
  simp only [Functor.whiskerRight_comp, Category.assoc]
  rw [reassoc_of% (hR h₁ h₂ (by ring) (by ring : dim u - 1 + -1 = dim u - 2)),
    ← reassoc_of% (hI hst.le h₁), ← reassoc_of% hd,
    virtualComplexIicInclusion_comp_virtualComplexIicInclusion_assoc,
    ← Functor.map_comp_assoc, eqToHom_trans]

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

/-- **The composite of two stratum maps in each degree.** For `s < t < u` with
`dim t = dim s + 1` and `dim u = dim t + 1`, on a compact set `K` and in degree `q`, the stratum
map from `s` to `t` followed by the shift of the one from `t` to `u` is the composite of the
untwisted stratum maps in degrees `q` and `q + 1`, tensored with the base change to `k` of the
composite of the coboundaries `o_s ≅ o_t ≅ o_u`. -/
theorem stratumVirtualComplexMap_comp_whiskerRight_stratumVirtualComplexMap_app_f {s t u : S}
    (hst : s < t) (htu : t < u) (hdim : dim t = dim s + 1) (hdim' : dim u = dim t + 1)
    (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ) (q : ℤ) :
    ((stratumVirtualComplexMap o hΓ B hst hdim ≫
        Functor.whiskerRight (stratumVirtualComplexMap o hΓ B htu hdim')
          (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ))).app K).f q =
      (((σ.virtualComplexStratumMap hst hdim k hΓ B).app K).f q ≫
          ((σ.virtualComplexStratumMap htu hdim' k hΓ B).app K).f (q + 1)) ⊗ₘ
        ModuleCat.ofHom
          (((o.coboundary hst hdim).hom ≫ (o.coboundary htu hdim').hom).hom.baseChange k) := by
  -- `rw` rather than `simp`: with `simp`, the kernel times out on the resulting term
  rw [NatTrans.comp_app, HomologicalComplex.comp_f, Functor.whiskerRight_app,
    CochainComplex.shiftFunctor_map_f', stratumVirtualComplexMap_app_f,
    stratumVirtualComplexMap_app_f, ModuleCat.hom_comp, LinearMap.baseChange_comp,
    ModuleCat.ofHom_comp]
  exact tensorHom_comp_tensorHom _ _ _ _

end Twisted

/-! ### The columns of the stratified double complex and their differential -/

section Columns

open Limits

variable {σ} {k : Type u} [CommRing k] (o : σ.Orientation k)
  (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (B : Finset A)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- **The column of index `p` of the stratified double complex.** The K-presheaf of cochain
complexes on `X` that is the finite biproduct, over the strata `s` with `dim s = p`, of the piece
of `s` shifted by `p` (Mathlib's shift). The term of degree `q` of the piece of `s` is thus in
degree `q - p` of the column, and in total degree `q` of the double complex. -/
abbrev stratifiedVirtualColumn (p : ℤ) :
    TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X) :=
  ⨁ fun s : {s : S // dim s = p} ↦
    stratumVirtualComplex o hΓ B s.val ⋙ shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) p

/-- **The horizontal differential of the stratified double complex**, from the column of index
`p` to that of index `p + 1`. Its component from the piece of `s` to that of `t` is, for `s < t`,
the shift by `p` of the stratum map `stratumVirtualComplexMap`, followed by the identification of
the shift by `1` and then by `p` with the shift by `p + 1` (`shiftFunctorAdd'`), and zero
otherwise (`ι_stratifiedVirtualColumnD_π`). -/
def stratifiedVirtualColumnD (p : ℤ) :
    stratifiedVirtualColumn o hΓ B p ⟶ stratifiedVirtualColumn o hΓ B (p + 1) :=
  open scoped Classical in
  biproduct.desc fun (s : {s : S // dim s = p}) ↦
    biproduct.lift fun (t : {t : S // dim t = p + 1}) ↦
      if hst : s.val < t.val then
        Functor.whiskerRight
            (stratumVirtualComplexMap o hΓ B hst (by rw [s.property, t.property]))
            (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) p) ≫
          Functor.whiskerLeft (stratumVirtualComplex o hΓ B t.val)
            (shiftFunctorAdd' (CochainComplex (ModuleCat.{u} k) ℤ) 1 p (p + 1) (by ring)).inv
      else 0

/-- **The components of the horizontal differential.** The component of
`stratifiedVirtualColumnD` from the piece of `s` to that of `t` is, for `s < t`, the shift by `p`
of the stratum map followed by `shiftFunctorAdd'`, and zero otherwise. -/
@[reassoc]
theorem ι_stratifiedVirtualColumnD_π (p : ℤ) (s : {s : S // dim s = p})
    (t : {t : S // dim t = p + 1}) :
    open scoped Classical in
    biproduct.ι _ s ≫ stratifiedVirtualColumnD o hΓ B p ≫ biproduct.π _ t =
      if hst : s.val < t.val then
        Functor.whiskerRight
            (stratumVirtualComplexMap o hΓ B hst (by rw [s.property, t.property]))
            (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) p) ≫
          Functor.whiskerLeft (stratumVirtualComplex o hΓ B t.val)
            (shiftFunctorAdd' (CochainComplex (ModuleCat.{u} k) ℤ) 1 p (p + 1) (by ring)).inv
      else 0 := by
  rw [stratifiedVirtualColumnD, biproduct.ι_desc_assoc, biproduct.lift_π]

end Columns

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

/-! ### The square of the stratum maps vanishes -/

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [PartialOrder S] [Finite S]
  {dim : S → ℤ} {bdS : LowerSet S} {σ : 𝒜.CellLikeStratification S dim bdS}
  {k : Type u} [CommRing k] (o : σ.Orientation k)
  (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (B : Finset A)

/-- **The square of the stratum maps vanishes.** Let `S` be a finite poset, and let `s`, `u` be
strata with `dim u = dim s + 2`. The sum, over the strata `t` with `s < t < u` and
`dim t = dim s + 1`, of the stratum map from `s` to `t` followed by the shift of the stratum map
from `t` to `u` is zero. This rests on Pardon [Pardon2016], Lemma 6.1.5: two strata of
codimension one meet at each stratum of codimension two. -/
theorem stratumVirtualComplexMap_comp {s u : S} (hdim : dim u = dim s + 2) :
    ∑ᶠ t : {t : S // s < t ∧ t < u ∧ dim t = dim s + 1},
      stratumVirtualComplexMap o hΓ B t.property.1 t.property.2.2 ≫
        Functor.whiskerRight
          (stratumVirtualComplexMap o hΓ B t.property.2.1 (by rw [hdim, t.property.2.2]; ring))
          (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ)) = 0 := by
  classical
  have := Fintype.ofFinite S
  rw [finsum_eq_sum_of_fintype]
  by_cases hreg : ∃ I, (σ.regStratumIic I s).Nonempty
  swap
  · -- no regular locus meets the closed stratum of `s`, so its piece vanishes
    simp only [not_exists, not_nonempty_iff_eq_empty] at hreg
    have hs : σ.baseStratum ⁻¹' Iic s = ∅ := σ.preimage_baseStratum_Iic_eq_empty fun I ↦
      eq_empty_of_forall_notMem fun x hx ↦
        (hreg I).subset (mem_regStratumIic_iff (x := ⟨x, hx.1⟩) |>.2 hx.2)
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    ext K : 2
    exact (isZero_stratumVirtualComplex_obj o hΓ B hs K).eq_of_src _ _
  obtain ⟨I, y, hy⟩ := hreg
  have hc := σ.isCellLikeOn_regLocus I
  obtain ⟨x, hxU, hx⟩ := hc.inter_preimage_singleton_nonempty_iff.2 ⟨y.val, y.property, hy⟩
  rw [mem_preimage, mem_singleton_iff] at hx
  by_cases hsu : s < u
  swap
  · exact Finset.sum_eq_zero fun t _ ↦ absurd (t.property.1.trans t.property.2.1) hsu
  -- exactly two strata `a`, `b` lie strictly between `s` and `u`, of dimension `dim s + 1` and
  -- incomparable
  have hdim' : dim u + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) =
      dim (σ.stratum I x) + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) + 2 := by
    rw [hx, hdim]; ring
  obtain ⟨a, b, hab, hIoo, hda, hdb, hnle⟩ :=
    hc.exists_Ioo_eq_pair (σ.isStratification_stratum I) hxU (hx ▸ hsu) hdim'
  rw [hx] at hIoo hda hdb
  have ha : a ∈ Ioo s u := hIoo ▸ mem_insert a {b}
  have hb : b ∈ Ioo s u := hIoo ▸ mem_insert_of_mem a rfl
  have hda' : dim a = dim s + 1 := by omega
  have hdb' : dim b = dim s + 1 := by omega
  have hua : dim u = dim a + 1 := by omega
  have hub : dim u = dim b + 1 := by omega
  let a' : {t : S // s < t ∧ t < u ∧ dim t = dim s + 1} := ⟨a, ha.1, ha.2, hda'⟩
  let b' : {t : S // s < t ∧ t < u ∧ dim t = dim s + 1} := ⟨b, hb.1, hb.2, hdb'⟩
  rw [Fintype.sum_eq_add a' b' (fun e ↦ hab (congrArg Subtype.val e)) fun t ht ↦ ?_]
  swap
  · have : t.val ∈ Ioo s u := ⟨t.property.1, t.property.2.1⟩
    rw [hIoo] at this
    rcases this with e | e
    · exact absurd (Subtype.ext e) ht.1
    · exact absurd (Subtype.ext (mem_singleton_iff.1 e)) ht.2
  -- the untwisted composites agree, and the composites of coboundaries are opposite
  rw [add_eq_zero_iff_eq_neg]
  ext K q : 3
  have hcob := o.baseChange_coboundary_comp_coboundary_eq_neg I ⟨y, hy⟩ ha.1 ha.2 hb.1 hb.2 hnle
    hda' hua hdb' hub
  have hV := σ.virtualComplexStratumMap_app_f_comp_virtualComplexStratumMap_app_f_congr k hΓ B
    ha.1 ha.2 hda' hua hb.1 hb.2 hdb' hub K q
  rw [NatTrans.app_neg, HomologicalComplex.neg_f_apply,
    stratumVirtualComplexMap_comp_whiskerRight_stratumVirtualComplexMap_app_f,
    stratumVirtualComplexMap_comp_whiskerRight_stratumVirtualComplexMap_app_f, hV, hcob]
  -- The two sides have the same type only up to unfolding the shift, so the last step is
  -- `exact` rather than `rw`.
  rw [ModuleCat.ofHom_neg, tensorHom_def', tensorHom_def', whiskerLeft_neg]
  exact Preadditive.neg_comp _ _

/-! ### The stratified double complex -/

section DoubleComplex

open Limits

attribute [local instance] Abelian.hasFiniteBiproducts

/-- **The square of the horizontal differential vanishes.** The component from the piece of `s` to
that of `u` of the composite of two horizontal differentials is the shift by `p` of the sum that
`stratumVirtualComplexMap_comp` shows to vanish, followed by identifications of shifts that do not
depend on the stratum in between. -/
theorem stratifiedVirtualColumnD_comp_stratifiedVirtualColumnD (p : ℤ) :
    stratifiedVirtualColumnD o hΓ B p ≫ stratifiedVirtualColumnD o hΓ B (p + 1) = 0 := by
  classical
  have := Fintype.ofFinite S
  refine biproduct.hom_ext' _ _ fun s ↦ biproduct.hom_ext _ _ fun u ↦ ?_
  rw [comp_zero, zero_comp, ← Category.id_comp (stratifiedVirtualColumnD o hΓ B (p + 1)),
    ← biproduct.total]
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
  let G (n : ℤ) (s : {s : S // dim s = n}) :=
    stratumVirtualComplex o hΓ B s.val ⋙ shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) n
  -- the composite through the piece of `t`, as the shift of a composite of stratum maps
  have hι : ∀ t, biproduct.ι _ s ≫ stratifiedVirtualColumnD o hΓ B p ≫
      biproduct.π (G (p + 1)) t ≫
      biproduct.ι (G (p + 1)) t ≫ stratifiedVirtualColumnD o hΓ B (p + 1) ≫ biproduct.π _ u =
      Functor.whiskerRight
        (if h : s.val < t.val ∧ t.val < u.val then
          stratumVirtualComplexMap o hΓ B h.1 (by rw [s.property, t.property]) ≫
            Functor.whiskerRight
              (stratumVirtualComplexMap o hΓ B h.2 (by rw [t.property, u.property]))
              (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ))
        else 0) (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) p) ≫
        Functor.whiskerLeft (stratumVirtualComplex o hΓ B u.val ⋙
            shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ))
          (shiftFunctorAdd' (CochainComplex (ModuleCat.{u} k) ℤ) 1 p (p + 1) (by ring)).inv ≫
        Functor.whiskerLeft (stratumVirtualComplex o hΓ B u.val)
          (shiftFunctorAdd' (CochainComplex (ModuleCat.{u} k) ℤ) 1 (p + 1) (p + 1 + 1)
            (by ring)).inv := by
    intro t
    dsimp only [G]
    rw [ι_stratifiedVirtualColumnD_π_assoc, ι_stratifiedVirtualColumnD_π]
    by_cases hst : s.val < t.val
    · by_cases htu : t.val < u.val
      · simp only [hst, htu, and_self, ↓reduceDIte, Functor.whiskerRight_comp, Category.assoc]
        congr 1
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        ext K : 2
        exact ((shiftFunctorAdd' (CochainComplex (ModuleCat.{u} k) ℤ) 1 p (p + 1)
          (by ring)).inv.naturality _).symm
      · simp [hst, htu]
    · simp [hst]
  refine (Finset.sum_congr rfl fun t _ ↦ hι t).trans ?_
  rw [← Preadditive.sum_comp]
  convert zero_comp
  simp only [← Functor.whiskeringRight_obj_map]
  refine (Functor.map_sum _ _ _).symm.trans ((congrArg _ ?_).trans (Functor.map_zero _ _ _))
  have hcomp := stratumVirtualComplexMap_comp o hΓ B (s := s.val) (u := u.val)
    (by rw [s.property, u.property]; ring)
  rw [finsum_eq_sum_of_fintype] at hcomp
  refine Eq.trans ?_ hcomp
  -- the strata between `s` and `u` of dimension `p + 1`, among those of dimension `p + 1`
  let e : {t : S // s.val < t ∧ t < u.val ∧ dim t = dim s.val + 1} →
      {t : S // dim t = p + 1} :=
    fun t ↦ ⟨t.val, by rw [t.property.2.2, s.property]⟩
  have he : Function.Injective e := fun a b h ↦ Subtype.ext (congrArg Subtype.val h :)
  symm
  apply Fintype.sum_of_injective e he
  · intro t ht
    rw [dite_eq_right_iff]
    exact fun h ↦ absurd ⟨⟨t.val, h.1, h.2, by rw [t.property, s.property]⟩, rfl⟩ ht
  · intro t
    simp only [e, t.property.1, t.property.2.1, and_self, ↓reduceDIte,
      Functor.whiskeringRight_obj_map]

/-- **The stratified double complex.** The K-presheaf on `X` of double complexes whose column of
index `p` is `stratifiedVirtualColumn o hΓ B p`, the sum of the pieces of the strata of dimension
`p` shifted by `p`, and whose horizontal differential is `stratifiedVirtualColumnD`, given by the
stratum maps. Its total complex has in degree `q` the sum, over all strata, of the terms of
degree `q` of their pieces. This is the double complex of Pardon [Pardon2016], Definition 6.2.2,
without Koszul signs since the lines carry no parity; see the module docstring. -/
-- Exposed so that its columns and differentials on a compact set can be stated as those of
-- `stratifiedVirtualColumn` and `stratifiedVirtualColumnD`.
@[expose]
def stratifiedVirtualDoubleComplex :
    TopCat.KPresheaf
      (HomologicalComplex₂ (ModuleCat.{u} k) (ComplexShape.up ℤ) (ComplexShape.up ℤ))
      (TopCat.of X) :=
  (CochainComplex.of (stratifiedVirtualColumn o hΓ B) (stratifiedVirtualColumnD o hΓ B)
    (stratifiedVirtualColumnD_comp_stratifiedVirtualColumnD o hΓ B)).asFunctor

/-- The stratified double complex is the functor given by the cochain complex of K-presheaves
with columns `stratifiedVirtualColumn` and differential `stratifiedVirtualColumnD`. -/
theorem stratifiedVirtualDoubleComplex_def :
    stratifiedVirtualDoubleComplex o hΓ B =
      (CochainComplex.of (stratifiedVirtualColumn o hΓ B) (stratifiedVirtualColumnD o hΓ B)
        (stratifiedVirtualColumnD_comp_stratifiedVirtualColumnD o hΓ B)).asFunctor :=
  (rfl)

/-- The column of index `p` of the stratified double complex, as a K-presheaf of cochain
complexes, is `stratifiedVirtualColumn o hΓ B p`. -/
theorem stratifiedVirtualDoubleComplex_comp_eval (p : ℤ) :
    stratifiedVirtualDoubleComplex o hΓ B ⋙ HomologicalComplex.eval _ (ComplexShape.up ℤ) p =
      stratifiedVirtualColumn o hΓ B p :=
  (rfl)

/-- On a compact set `K`, the column of index `p` of the stratified double complex is that of
`stratifiedVirtualColumn o hΓ B p`. -/
@[simp]
theorem stratifiedVirtualDoubleComplex_obj_X (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ)
    (p : ℤ) :
    ((stratifiedVirtualDoubleComplex o hΓ B).obj K).X p =
      (stratifiedVirtualColumn o hΓ B p).obj K :=
  (rfl)

/-- On a compact set `K`, the horizontal differential of the stratified double complex from the
column of index `p` to that of index `p + 1` is `stratifiedVirtualColumnD` at `K`. -/
@[simp]
theorem stratifiedVirtualDoubleComplex_obj_d (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ)
    (p : ℤ) :
    ((stratifiedVirtualDoubleComplex o hΓ B).obj K).d p (p + 1) =
      (stratifiedVirtualColumnD o hΓ B p).app K := by
  -- the statement is typed through `stratifiedVirtualDoubleComplex_obj_X`, so `rw` with the
  -- definition gives no type-correct motive: the differential of `CochainComplex.of` is compared
  -- after unfolding
  exact congrArg (NatTrans.app · K) (CochainComplex.of_d _ _ p)

/-- **The columns of the stratified double complex on a compact set.** On a compact set `K`, the
column of index `p` is the biproduct, over the strata `s` with `dim s = p`, of the pieces of `s`
at `K` shifted by `p`: evaluation at `K` preserves biproducts. -/
def stratifiedVirtualDoubleComplexXIso (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ)
    (p : ℤ) :
    ((stratifiedVirtualDoubleComplex o hΓ B).obj K).X p ≅
      ⨁ fun s : {s : S // dim s = p} ↦ ((stratumVirtualComplex o hΓ B s.val).obj K)⟦p⟧ :=
  ((evaluation _ _).obj K).mapBiproduct _

/-- **The columns of index without strata vanish.** If no stratum has dimension `p`, then the
column of index `p` of the stratified double complex is zero on every compact set. -/
theorem isZero_stratifiedVirtualDoubleComplex_obj_X {p : ℤ} (hp : ∀ s, dim s ≠ p)
    (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ) :
    IsZero (((stratifiedVirtualDoubleComplex o hΓ B).obj K).X p) := by
  rw [stratifiedVirtualDoubleComplex_obj_X]
  have : IsEmpty {s : S // dim s = p} := ⟨fun s ↦ hp s.val s.property⟩
  exact (TauCeti.isZero_biproduct_of_isEmpty _).obj K

end DoubleComplex

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
