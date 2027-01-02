/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.CellLike.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.BoundaryMap
import SymplecticGeometry.Topology.Stratification.CellLike

/-!
# The closed strata of the regular loci of a cell-like stratified atlas

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a preorder `S`
with dimension function `dim` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`).
For a finite set of indices `I` and a stratum `s`, write `Y_I^s` for the closed stratum of the
regular locus `X_I^reg`, the points of `𝒜.regLocus I` whose stratum is at most `s`
(`σ.regStratumIic I s`), and `∂Y_I^s` for the points whose stratum lies strictly below `s`
(`σ.regStratumIio I s`). Both are sets of the subspace `𝒜.regLocus I`.

* `isManifoldBoundaryPair_regStratumIic`: `(Y_I^s, ∂Y_I^s)` is a manifold with boundary, and
  its dimension is `dim s + m_I`, where `m_I = ∑ α ∈ I, dim E_α`. This is the cell-likeness of the
  regular loci (`isCellLikeOn_regLocus`), read in the subspace `𝒜.regLocus I`.
* `regStratumIic_eq_preimage`, `regStratumIio_eq_preimage`: `Y_I^s` and `∂Y_I^s` are the
  preimages of the closed stratum `X_I^≤s` of the thickening and of `X_I^<s` in `X_I^reg`. Their
  inclusions into `X_I^≤s` and `X_I^<s` are `Set.restrictPreimage Subtype.val`, open embeddings
  by `Set.restrictPreimage_isOpenEmbedding` since `X_I^reg` is open in `X_I`.
* `le_stratum_of_mem_regStratumIic_of_notMem`: a point of `Y_I^s ∖ ∂Y_I^s` has stratum at least
  `s`; for finite `S`, the points of `X_I^reg` of stratum at least `s` form a neighbourhood of
  each of them (`preimage_stratum_Ici_mem_nhds`).
* `mapsTo_regLocusAct_regStratumIic`: the action of `Γ_I` on `X_I^reg` maps `Y_I^s` to itself.
* For `s < t`, `Y_I^s ⊆ ∂Y_I^t` (`regStratumIic_subset_regStratumIio`); when moreover
  `dim t = dim s + 1`, the interior `Y_I^s ∖ ∂Y_I^s` is open in `∂Y_I^t`
  (`isOpen_regStratumIic_diff_regStratumIio`). Since `∂Y_I^t` is a manifold of dimension
  `dim t + m_I - 1 = dim s + m_I` without boundary, this is the invariance of domain statement
  `TauCeti.IsManifoldBoundaryPair.isOpen_preimage_diff`; it needs only a preorder on `S`, unlike
  `TauCeti.IsCellLikeOn.isOpen_domRestrict_preimage_singleton`. Where `Y_I^t` has dimension at
  most `0`, its boundary is empty, and so is `Y_I^s` (`isEmpty_regStratumIic_of_lt_of_eq_zero`).
* `preimage_baseStratum_Iic_eq_empty`: if no regular locus meets the closed stratum `X_I^≤s`,
  then the closed stratum `X^≤s` of the base is empty, since every point of `X` is the footprint
  of a regular point.
* `regStratumBoundaryMap I k hst hdim`: the boundary map of Pardon's square for condition 3 of
  Definition 6.1.6, a morphism from the inverse image along `Y_I^s → Y_I^t` of the orientation
  sheaf of `Y_I^t` to the orientation sheaf of `Y_I^s`. It is
  `TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryMap` for `Y_I^t` and `Y_I^s ⊆ ∂Y_I^t`:
  the inverse image along `Y_I^s → ∂Y_I^t` of
  `TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso` for `Y_I^t`, followed by
  `TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap` from `∂Y_I^t` to `Y_I^s`
  (`regStratumBoundaryMap_def`). Its isomorphism instance and its stalk lemma are those of the
  shared map.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definitions 6.1.2 and 6.1.6).
-/

public section

open CategoryTheory Set Topology

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)

/-- The **closed stratum** `Y_I^s` of the regular locus of `X_I`: the points of `𝒜.regLocus I`
whose stratum is at most `s`. -/
@[expose] def regStratumIic (I : Finset A) (s : S) : Set (𝒜.regLocus I) :=
  {x | σ.stratum I x ≤ s}

/-- The **boundary** `∂Y_I^s` of the closed stratum of `s` in the regular locus of `X_I`: the
points of `𝒜.regLocus I` whose stratum lies strictly below `s`. -/
@[expose] def regStratumIio (I : Finset A) (s : S) : Set (𝒜.regLocus I) :=
  {x | σ.stratum I x < s}

variable {σ} {I : Finset A} {s t : S}

@[simp]
theorem mem_regStratumIic_iff {x : 𝒜.regLocus I} :
    x ∈ σ.regStratumIic I s ↔ σ.stratum I x ≤ s :=
  Iff.rfl

@[simp]
theorem mem_regStratumIio_iff {x : 𝒜.regLocus I} :
    x ∈ σ.regStratumIio I s ↔ σ.stratum I x < s :=
  Iff.rfl

/-- The closed stratum `Y_I^s` is the preimage of the closed stratum `X_I^≤s` of the thickening
under the inclusion of `X_I^reg` into `X_I`. -/
theorem regStratumIic_eq_preimage (σ : 𝒜.CellLikeStratification S dim bdS) (I : Finset A)
    (s : S) :
    σ.regStratumIic I s = Subtype.val ⁻¹' (σ.stratum I ⁻¹' Iic s) :=
  (rfl)

/-- The boundary `∂Y_I^s` is the preimage of `X_I^<s` under the inclusion of `X_I^reg` into
`X_I`. -/
theorem regStratumIio_eq_preimage (σ : 𝒜.CellLikeStratification S dim bdS) (I : Finset A)
    (s : S) :
    σ.regStratumIio I s = Subtype.val ⁻¹' (σ.stratum I ⁻¹' Iio s) :=
  (rfl)

/-- The boundary of the closed stratum of `s` lies in it. -/
theorem regStratumIio_subset_regStratumIic : σ.regStratumIio I s ⊆ σ.regStratumIic I s :=
  fun _ hx ↦ le_of_lt hx

/-- For `s < t`, the closed stratum of `s` lies in the boundary of the closed stratum of `t`. -/
theorem regStratumIic_subset_regStratumIio (hst : s < t) :
    σ.regStratumIic I s ⊆ σ.regStratumIio I t :=
  fun _ hx ↦ lt_of_le_of_lt hx hst

/-- For `s ≤ t`, the closed stratum of `s` lies in the closed stratum of `t`. -/
theorem regStratumIic_subset_regStratumIic (hst : s ≤ t) :
    σ.regStratumIic I s ⊆ σ.regStratumIic I t :=
  fun _ hx ↦ le_trans hx hst

/-- A point of the closed stratum `Y_I^s` outside its boundary `∂Y_I^s` has stratum at least
`s`. -/
theorem le_stratum_of_mem_regStratumIic_of_notMem {y : 𝒜.regLocus I}
    (hy : y ∈ σ.regStratumIic I s) (hy' : y ∉ σ.regStratumIio I s) : s ≤ σ.stratum I y :=
  not_lt_iff_le_imp_ge.1 (mem_regStratumIio_iff.not.1 hy') (mem_regStratumIic_iff.1 hy)

/-- For a finite preorder `S`, the points of the regular locus `X_I^reg` whose stratum is at
least `s` form a neighbourhood of each of them, since the preimage of an upper set under a
stratification by a finite preorder is open. -/
theorem preimage_stratum_Ici_mem_nhds [Finite S] {y : 𝒜.regLocus I} (hy : s ≤ σ.stratum I y) :
    Subtype.val ⁻¹' (σ.stratum I ⁻¹' Ici s) ∈ 𝓝 y :=
  (((σ.isStratification_stratum I).isOpen_preimage (IsUpperSet.Ici s)).preimage
    continuous_subtypeVal).mem_nhds hy

variable (σ I s)

/-- The action of `Γ_I` on the regular locus `X_I^reg` maps each closed stratum `Y_I^s` to itself,
as the stratification of `X_I` is invariant under `Γ_I`. -/
theorem mapsTo_regLocusAct_regStratumIic (g : (α : I) → Γ α) :
    MapsTo (𝒜.regLocusAct I g) (σ.regStratumIic I s) (σ.regStratumIic I s) := fun x hx ↦ by
  rw [mem_regStratumIic_iff, ImplicitAtlas.Core.coe_regLocusAct_apply, σ.stratum_act]
  exact mem_regStratumIic_iff.1 hx

/-- **The closed strata of the regular loci are manifolds with boundary.** The closed stratum
`Y_I^s` of the regular locus of `X_I` is a topological manifold with boundary `∂Y_I^s` of
dimension `dim s + ∑ α ∈ I, dim E_α`. -/
theorem isManifoldBoundaryPair_regStratumIic :
    IsManifoldBoundaryPair (σ.regStratumIic I s) (σ.regStratumIio I s)
      (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)) := by
  have h := (isCellLikeOn_iff.1 (σ.isCellLikeOn_regLocus I) s).preimage_subtypeVal
    (Z := 𝒜.regLocus I) inter_subset_left
  convert h using 1 <;> ext x <;> simp

variable {σ I s}

/-- For `s < t`, where `halfSpaceFunctionalOrZero (dim t + m_I).toNat = 0`, with
`m_I = ∑ α ∈ I, dim E_α`, the closed stratum `Y_I^s` is empty: it lies in the boundary `∂Y_I^t`
of the closed stratum of `t`, which is empty since `Y_I^t` has dimension `dim t + m_I ≤ 0`. -/
theorem isEmpty_regStratumIic_of_lt_of_eq_zero (I : Finset A) (hst : s < t)
    (hf : SymplecticGeometry.halfSpaceFunctionalOrZero
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat = 0) :
    IsEmpty (σ.regStratumIic I s) := by
  have hB := IsManifoldBoundaryPair.boundary_eq_empty_of_halfSpaceFunctionalOrZero_eq_zero
    (σ.isManifoldBoundaryPair_regStratumIic I t) hf
  exact ⟨fun y ↦ by simpa [hB] using regStratumIic_subset_regStratumIio hst y.property⟩

/-- **A closed stratum without regular points is empty in the base.** If no regular locus
`X_I^reg` meets the closed stratum `X_I^≤s`, then the closed stratum `X^≤s` of the base is empty,
since every point of `X` is the footprint of a regular zero of some `X_I`
(`exists_footprintMap_eq`) and has the same stratum (`baseStratum_footprintMap`). When `S` is a
partial order, the hypothesis holds as soon as no regular locus meets the stratum `s` itself, since
the regular loci are cell-like (`TauCeti.IsCellLikeOn.inter_preimage_singleton_nonempty_iff`). -/
theorem preimage_baseStratum_Iic_eq_empty (σ : 𝒜.CellLikeStratification S dim bdS)
    (hs : ∀ I : Finset A, 𝒜.regLocus I ∩ σ.stratum I ⁻¹' Iic s = ∅) :
    σ.baseStratum ⁻¹' Iic s = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy ↦ ?_
  obtain ⟨I, x, hx, rfl⟩ := 𝒜.exists_footprintMap_eq y
  rw [mem_preimage, mem_Iic, baseStratum_footprintMap] at hy
  exact (hs I).subset ⟨hx, hy⟩

/-- **The interior of a closed stratum is open in the boundary of the next one.** For `s < t`
with `dim t = dim s + 1`, the points of the closed stratum `Y_I^s` outside its boundary `∂Y_I^s`
form an open subset of the boundary `∂Y_I^t` of the closed stratum of `t`. -/
theorem isOpen_regStratumIic_diff_regStratumIio (hst : s < t) (hdim : dim t = dim s + 1) :
    IsOpen ((↑) ⁻¹' (σ.regStratumIic I s \ σ.regStratumIio I s) : Set (σ.regStratumIio I t)) := by
  have hS := σ.isManifoldBoundaryPair_regStratumIic I s
  have hT : IsManifoldBoundaryPair (σ.regStratumIio I t) ∅
      (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)) := by
    convert (σ.isManifoldBoundaryPair_regStratumIic I t).boundary using 1
    omega
  exact hS.isOpen_preimage_diff hT (regStratumIic_subset_regStratumIio hst)

variable (I) (k : Type u) [Ring k]

/-- **The boundary map of Pardon's square** on the closed stratum `Y_I^s`, for `s < t` with
`dim t = dim s + 1`: a morphism of sheaves of `k`-modules on `Y_I^s` from the inverse image along
the inclusion `Y_I^s → Y_I^t` of the orientation sheaf of `Y_I^t` to the orientation sheaf of
`Y_I^s`. It is `TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryMap` for the manifold
with boundary `Y_I^t` and its stratum `Y_I^s` of the boundary `∂Y_I^t`, whose interior is open
in it (`isOpen_regStratumIic_diff_regStratumIio`): the inverse image along `Y_I^s → ∂Y_I^t` of
the isomorphism `orientationSheafBoundaryIso` of `Y_I^t` with the orientation sheaf of its
boundary, followed by the restriction map `orientationSheafRestrictMap` from `∂Y_I^t` to
`Y_I^s`. It is an isomorphism, by
`TauCeti.IsManifoldBoundaryPair.isIso_orientationSheafBoundaryMap`. -/
noncomputable def regStratumBoundaryMap (hst : s < t) (hdim : dim t = dim s + 1) :
    (TopCat.Sheaf.pullback (ModuleCat.{u} k) (TopCat.ofHom (ContinuousMap.inclusion
        (regStratumIic_subset_regStratumIic (σ := σ) (I := I) hst.le)))).obj
        ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf k) ⟶
      (σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k :=
  IsManifoldBoundaryPair.orientationSheafBoundaryMap k (σ.isManifoldBoundaryPair_regStratumIic I t)
    (σ.isManifoldBoundaryPair_regStratumIic I s) (by omega)
    (regStratumIic_subset_regStratumIio hst) (isOpen_regStratumIic_diff_regStratumIio hst hdim)

/-- The boundary map `regStratumBoundaryMap` is
`TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryMap` for the closed stratum `Y_I^t` and
the closed stratum `Y_I^s` in its boundary. -/
theorem regStratumBoundaryMap_def (hst : s < t) (hdim : dim t = dim s + 1) :
    σ.regStratumBoundaryMap I k hst hdim =
      IsManifoldBoundaryPair.orientationSheafBoundaryMap k
        (σ.isManifoldBoundaryPair_regStratumIic I t) (σ.isManifoldBoundaryPair_regStratumIic I s)
        (by omega) (regStratumIic_subset_regStratumIio hst)
        (isOpen_regStratumIic_diff_regStratumIio hst hdim) :=
  (rfl)

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
