/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Iso
public import SymplecticGeometry.Topology.Stratification.CornerChart
import SymplecticGeometry.Topology.Stratification.CornerChart.OrderIso
import SymplecticGeometry.Topology.Stratification.OrderIso

/-!
# Changing the poset of a cell-like stratification along an order isomorphism

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a poset `S` with
dimensions `dim` and boundary faces `∂S`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`, Pardon, Definition 6.1.6), and let
`e : S' ≃o S` be an order isomorphism. Then `𝒜` is cell-like stratified by `S'`, with strata
`e⁻¹ ∘ σ_I`, dimensions `dim ∘ e` and boundary faces `e⁻¹(∂S)`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.comap`): the closed and open-boundary
strata of `e⁻¹ ∘ σ_I` are those of `σ_I`, so the cell-like conditions carry over
(`TauCeti.IsCellLikeOn.orderIso_comp`, `TauCeti.IsCellLike.orderIso_comp`).

The construction takes the dimensions `dim'` and boundary faces `∂S'` of the new poset as
arguments, with proofs that `dim ∘ e = dim'` and `e⁻¹(∂S) = ∂S'`, rather than fixing them as
`dim ∘ e` and a lower set built from `e⁻¹(∂S)`. A user can then name them as it needs, such as
`LowerSet.Iio ⊤`, without a cast. It also makes the laws along the identity and along a composite
equalities (`comap_refl`, `comap_comap`), since both sides have the same type.

The new stratification is isomorphic to `σ`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.comapIso`), by the identity of the
atlas and the order isomorphism `e`. Its stratum maps are corner charted
(`SymplecticGeometry.IsCornerChartedOn`) on a set exactly when those of `σ` are
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.isCornerChartedOn_stratum_comap_iff`,
by `SymplecticGeometry.isCornerChartedOn_orderIso_comp_iff`), so corner charts of the regular loci
carry over.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 6.1.6.
-/

public section

open Set

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
  {S S' S'' : Type*} [Preorder S] [Preorder S'] [Preorder S'']
  {dim : S → ℤ} {dim' : S' → ℤ} {dim'' : S'' → ℤ}
  {bdS : LowerSet S} {bdS' : LowerSet S'} {bdS'' : LowerSet S''}
  (σ : 𝒜.CellLikeStratification S dim bdS)

/-- The **change of poset** of a cell-like stratification `σ` along an order isomorphism
`e : S' ≃o S`: the cell-like stratification of the same atlas by `S'` with strata `e⁻¹ ∘ σ_I`, for
dimensions `dim'` with `dim ∘ e = dim'` and boundary faces `∂S'` with `e⁻¹(∂S) = ∂S'`. Its
cell-like local product models are those of `σ`, with the stratification of the first factor
composed with `e⁻¹`. -/
def comap (e : S' ≃o S) (hdim : ∀ s', dim (e s') = dim' s')
    (hbdS : e ⁻¹' (bdS : Set S) = bdS') : 𝒜.CellLikeStratification S' dim' bdS' where
  stratum I := e.symm ∘ σ.stratum I
  isStratification_stratum I := (σ.isStratification_stratum I).orderIso_comp e.symm
  stratum_act I g x := by
    rw [Function.comp_apply, Function.comp_apply, σ.stratum_act]
  boundary_eq_preimage I := by
    rw [σ.boundary_eq_preimage, preimage_comp, ← hbdS, OrderIso.symm_preimage_preimage]
  stratum_footprintMap I J h x := by
    rw [Function.comp_apply, Function.comp_apply, σ.stratum_footprintMap]
  isCellLikeOn_regLocus I :=
    (σ.isCellLikeOn_regLocus I).orderIso_comp e.symm fun s ↦ by rw [← hdim, e.apply_symm_apply]
  exists_openPartialHomeomorph_stratum I J h x hx := by
    obtain ⟨F, _, τ, hτ, φ, hxφ, hφ, hστ⟩ := σ.exists_openPartialHomeomorph_stratum h x hx
    refine ⟨F, inferInstance, e.symm ∘ τ,
      hτ.orderIso_comp e.symm fun s ↦ by rw [← hdim, e.apply_symm_apply], φ, hxφ, hφ,
      fun y hy ↦ ?_⟩
    rw [Function.comp_apply, Function.comp_apply, hστ y hy]

variable (e : S' ≃o S) (hdim : ∀ s', dim (e s') = dim' s') (hbdS : e ⁻¹' (bdS : Set S) = bdS')

@[simp]
theorem stratum_comap (I : Finset A) (x : T I) :
    (σ.comap e hdim hbdS).stratum I x = e.symm (σ.stratum I x) :=
  (rfl)

/-- The base stratification of the change of poset along `e` is `e⁻¹ ∘ σ.baseStratum`. -/
@[simp]
theorem baseStratum_comap (y : X) :
    (σ.comap e hdim hbdS).baseStratum y = e.symm (σ.baseStratum y) := by
  rw [baseStratum_apply, baseStratum_apply, stratum_comap]

/-- The change of poset along the identity of `S` is `σ`. -/
@[simp]
theorem comap_refl (hdim : ∀ s, dim (OrderIso.refl S s) = dim s)
    (hbdS : OrderIso.refl S ⁻¹' (bdS : Set S) = bdS) :
    σ.comap (OrderIso.refl S) hdim hbdS = σ := by
  ext I x
  rw [stratum_comap, OrderIso.symm_refl, OrderIso.refl_apply]

/-- Changing the poset along `e : S' ≃o S` and then along `e' : S'' ≃o S'` is changing it along
the composite `e'.trans e`. -/
@[simp]
theorem comap_comap (e' : S'' ≃o S') (hdim' : ∀ s'', dim' (e' s'') = dim'' s'')
    (hbdS' : e' ⁻¹' (bdS' : Set S') = bdS'') :
    (σ.comap e hdim hbdS).comap e' hdim' hbdS' =
      σ.comap (e'.trans e) (fun s'' ↦ by rw [OrderIso.trans_apply, hdim, hdim'])
        (by rw [OrderIso.coe_trans, preimage_comp, hbdS, hbdS']) := by
  ext I x
  rw [stratum_comap, stratum_comap, stratum_comap, OrderIso.symm_trans_apply]

/-- The stratum map at `I` of the change of poset of `σ` along `e` is corner charted on `U` in
dimension `n` exactly when that of `σ` is. For `U` the regular locus `𝒜.regLocus I` and `n` its
dimension `𝒜.regLocusDim I`, this carries corner charts of the regular loci of `σ` to the change
of poset. -/
theorem isCornerChartedOn_stratum_comap_iff (I : Finset A) {U : Set (T I)} {n : ℕ} :
    SymplecticGeometry.IsCornerChartedOn ((σ.comap e hdim hbdS).stratum I) U n ↔
      SymplecticGeometry.IsCornerChartedOn (σ.stratum I) U n := by
  have h : (σ.comap e hdim hbdS).stratum I = e.symm ∘ σ.stratum I :=
    funext (σ.stratum_comap e hdim hbdS I)
  rw [h, SymplecticGeometry.isCornerChartedOn_orderIso_comp_iff]

/-- The change of poset of `σ` along `e` is isomorphic to `σ`, by the identity of the atlas and
the order isomorphism `e`. -/
def comapIso : (σ.comap e hdim hbdS).Iso σ where
  toIso := ImplicitAtlas.Core.Iso.refl 𝒜.toCore
  orderIso := e
  dim_orderIso s' := hdim s'
  preimage_orderIso_bdS := hbdS
  stratum_thickeningHomeomorph I x := by
    rw [ImplicitAtlas.Core.Iso.refl_thickeningHomeomorph, Homeomorph.refl_apply, id_eq,
      stratum_comap, e.apply_symm_apply]

@[simp]
theorem comapIso_toIso :
    (σ.comapIso e hdim hbdS).toIso = ImplicitAtlas.Core.Iso.refl 𝒜.toCore :=
  (rfl)

@[simp]
theorem comapIso_orderIso : (σ.comapIso e hdim hbdS).orderIso = e :=
  (rfl)

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
