/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Sigma
public import SymplecticGeometry.Logic.Equiv.Subtype

/-!
# Diffeomorphisms of disjoint unions along an equivalence of indices

An equivalence `σ : ι ≃ ι'` of index types, with a diffeomorphism
`e i : M i ≃ₘ^n⟮I, J⟯ M' (σ i)` for each index, assembles into a diffeomorphism of the disjoint
unions `Σ i, M i ≃ₘ^n⟮I, J⟯ Σ i, M' i`, sending the point `x` of the copy of `M i` to the point
`e i x` of the copy of `M' (σ i)`. This is the smooth form of Mathlib's `Equiv.sigmaCongr`, and
it extends Tau Ceti's `Diffeomorph.sigmaCongrRight`, which keeps the index fixed.

## Main definitions

* `Diffeomorph.sigmaCongrLeft`: the disjoint union of a family pulled back along an equivalence of
  indices is diffeomorphic to the disjoint union of the family, the smooth form of
  `Equiv.sigmaCongrLeft`.
* `Diffeomorph.sigmaCongr`: the diffeomorphism of disjoint unions along an equivalence of indices
  and diffeomorphisms of the matching components.

## Main results

* `Diffeomorph.sigmaMap_val_sigmaMap_val_sigmaCongr_subtypeNeSubtypeNeComm`: matching the
  components other than `v₁` and `v₂`, nested in the two orders, by the identity of each does not
  move the underlying point of `Σ i, M i`.
-/

public noncomputable section

open scoped Manifold ContDiff

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'}
  {ι ι' : Type*} {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  {M' : ι' → Type*} [∀ i, TopologicalSpace (M' i)] [∀ i, ChartedSpace H' (M' i)]
  {n : ℕ∞ω}

variable (J n M') in
/-- **Reindexing a disjoint union.** For an equivalence `σ : ι ≃ ι'`, the disjoint union of the
family `M' (σ i)` indexed by `ι` is diffeomorphic to the disjoint union of `M'`, the copy of
`M' (σ i)` going to the copy indexed by `σ i`. -/
def sigmaCongrLeft (σ : ι ≃ ι') : (Σ i, M' (σ i)) ≃ₘ^n⟮J, J⟯ Σ j, M' j where
  toEquiv := Equiv.sigmaCongrLeft σ
  contMDiff_toFun := ContMDiff.sigmaMap (f := σ) (g := fun _ ↦ id) fun _ ↦ contMDiff_id
  contMDiff_invFun := by
    refine TauCeti.contMDiff_sigma_iff.mpr fun j ↦ ?_
    -- The inverse sends the copy of `M' j` to the copy indexed by `σ.symm j`, through the cast
    -- along `σ (σ.symm j) = j`; after generalizing that index, the cast is the identity.
    have key : ∀ (i : ι) (h : σ i = j),
        ContMDiff J J n fun x : M' j ↦ (⟨i, h.symm ▸ x⟩ : Σ i, M' (σ i)) := by
      rintro i rfl
      exact TauCeti.contMDiff_sigmaMk (M := fun i ↦ M' (σ i)) i
    exact key _ (σ.apply_symm_apply j)

/-- Reindexing sends the point `x` of the copy of `M' (σ i)` to the copy indexed by `σ i`. -/
@[simp]
theorem sigmaCongrLeft_apply (σ : ι ≃ ι') (x : Σ i, M' (σ i)) :
    sigmaCongrLeft J M' n σ x = ⟨σ x.1, x.2⟩ :=
  (rfl)

/-- The underlying equivalence of reindexing is `Equiv.sigmaCongrLeft`. -/
@[simp]
theorem sigmaCongrLeft_toEquiv (σ : ι ≃ ι') :
    (sigmaCongrLeft J M' n σ).toEquiv = Equiv.sigmaCongrLeft σ :=
  (rfl)

/-- **Diffeomorphism of disjoint unions along an equivalence of indices.** An equivalence
`σ : ι ≃ ι'` and diffeomorphisms `e i : M i ≃ₘ^n⟮I, J⟯ M' (σ i)` give the diffeomorphism
`Σ i, M i ≃ₘ^n⟮I, J⟯ Σ i, M' i` acting by `e i` from the copy of `M i` to the copy of
`M' (σ i)`. -/
def sigmaCongr (σ : ι ≃ ι') (e : ∀ i, M i ≃ₘ^n⟮I, J⟯ M' (σ i)) :
    (Σ i, M i) ≃ₘ^n⟮I, J⟯ Σ j, M' j :=
  (sigmaCongrRight e).trans (sigmaCongrLeft J M' n σ)

/-- The diffeomorphism along `σ` sends the point `x` of the copy of `M i` to the point `e i x` of
the copy of `M' (σ i)`. -/
@[simp]
theorem sigmaCongr_apply (σ : ι ≃ ι') (e : ∀ i, M i ≃ₘ^n⟮I, J⟯ M' (σ i)) (x : Σ i, M i) :
    sigmaCongr σ e x = ⟨σ x.1, e x.1 x.2⟩ := by
  rw [sigmaCongr, coe_trans, Function.comp_apply, sigmaCongrRight_apply, sigmaCongrLeft_apply]

/-- For components `M' j = N (f j)` restricted from a family `N` along `f : ι' → κ`, the image in
`Σ k, N k` under `Sigma.map f` of the point `sigmaCongr σ e x` is the point `e x.1 x.2` of the copy
of `N (f (σ x.1))`. Unlike `sigmaCongr_apply`, both sides lie in `Σ k, N k`, a type that does not
involve the indices `ι'`, so this rewrites under further maps out of `Σ k, N k`. -/
theorem sigmaMap_sigmaCongr_apply {κ : Type*} {N : κ → Type*} [∀ k, TopologicalSpace (N k)]
    [∀ k, ChartedSpace H' (N k)] (f : ι' → κ) (σ : ι ≃ ι') (e : ∀ i, M i ≃ₘ^n⟮I, J⟯ N (f (σ i)))
    (x : Σ i, M i) :
    Sigma.map f (fun _ ↦ id) (sigmaCongr (M' := fun j ↦ N (f j)) σ e x) =
      ⟨f (σ x.1), e x.1 x.2⟩ := by
  rw [sigmaCongr_apply, Sigma.map_mk, id_eq]

/-- Along the restriction `σ.subtypeEquiv h : Subtype p ≃ Subtype q` of an equivalence
`σ : κ ≃ κ'`, with components `N j` of the target indexed by the underlying index `j : κ'`, the
point `sigmaCongr (σ.subtypeEquiv h) e x` has underlying point `e x.1 x.2` of the copy of
`N (σ x.1)`. The family `e` is given with values in `N (σ i)`, so this rewrites where `e` has that
type, which `sigmaCongr` accepts only after unfolding `Equiv.subtypeEquiv`. -/
@[simp]
theorem sigmaMap_sigmaCongr_subtypeEquiv_apply {κ κ' : Type*} {p : κ → Prop} {q : κ' → Prop}
    {M : Subtype p → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    {N : κ' → Type*} [∀ k, TopologicalSpace (N k)] [∀ k, ChartedSpace H' (N k)] (σ : κ ≃ κ')
    (h : ∀ a, p a ↔ q (σ a)) (e : ∀ i, M i ≃ₘ^n⟮I, J⟯ N (σ i)) (x : Σ i, M i) :
    Sigma.map Subtype.val (fun _ ↦ id)
        (sigmaCongr (M' := fun j : Subtype q ↦ N j) (σ.subtypeEquiv h) e x) =
      ⟨σ x.1, e x.1 x.2⟩ :=
  sigmaMap_sigmaCongr_apply Subtype.val (σ.subtypeEquiv h) e x

/-- The underlying equivalence of the diffeomorphism along `σ` is `Equiv.sigmaCongr`. -/
@[simp]
theorem sigmaCongr_toEquiv (σ : ι ≃ ι') (e : ∀ i, M i ≃ₘ^n⟮I, J⟯ M' (σ i)) :
    (sigmaCongr σ e).toEquiv = Equiv.sigmaCongr σ fun i ↦ (e i).toEquiv :=
  Equiv.ext fun x ↦ by rw [coe_toEquiv, sigmaCongr_apply]; rfl

/-- The inverse of the diffeomorphism along `σ` sends the point `y` of the copy of `M' (σ i)` to
the point `(e i).symm y` of the copy of `M i`. -/
@[simp]
theorem sigmaCongr_symm_apply_mk (σ : ι ≃ ι') (e : ∀ i, M i ≃ₘ^n⟮I, J⟯ M' (σ i)) (i : ι)
    (y : M' (σ i)) : (sigmaCongr σ e).symm ⟨σ i, y⟩ = ⟨i, (e i).symm y⟩ :=
  calc _ = (sigmaCongr σ e).symm (sigmaCongr σ e ⟨i, (e i).symm y⟩) := by
        rw [sigmaCongr_apply, apply_symm_apply]
    _ = _ := symm_apply_apply _ _

/-- Along the identity of the indices, the diffeomorphism of disjoint unions is the componentwise
one. -/
@[simp]
theorem sigmaCongr_refl {M' : ι → Type*} [∀ i, TopologicalSpace (M' i)]
    [∀ i, ChartedSpace H' (M' i)] (e : ∀ i, M i ≃ₘ^n⟮I, J⟯ M' i) :
    sigmaCongr (Equiv.refl ι) e = sigmaCongrRight e :=
  Diffeomorph.ext fun x ↦
    (sigmaCongr_apply (Equiv.refl ι) e x).trans (sigmaCongrRight_apply e x).symm

/-- **The identity of the components left over lies over the identity.** Matching the components
other than `v₁` and `v₂` in the two nested orders, by the identity of each, does not move the
underlying point of `Σ i, M i`. -/
theorem sigmaMap_val_sigmaMap_val_sigmaCongr_subtypeNeSubtypeNeComm {v₁ v₂ : ι} (hne : v₁ ≠ v₂)
    (x : Σ i : {i : {i // i ≠ v₁} // i ≠ ⟨v₂, hne.symm⟩}, M i.val.val) :
    Sigma.map Subtype.val (fun _ ↦ id) (Sigma.map Subtype.val (fun _ ↦ id)
        (sigmaCongr (Equiv.subtypeNeSubtypeNeComm hne)
          (fun i ↦ Diffeomorph.refl I (M i.val.val) n) x) : Σ i : {i // i ≠ v₂}, M i) =
      Sigma.map Subtype.val (fun _ ↦ id)
        (Sigma.map Subtype.val (fun _ ↦ id) x : Σ i : {i // i ≠ v₁}, M i) := by
  -- Neither `sigmaCongr_apply` nor `sigmaMap_sigmaCongr_apply` rewrites here: the identity
  -- diffeomorphisms form a family along `Equiv.subtypeNeSubtypeNeComm hne` only after unfolding
  -- it. Both sides are `⟨x.1.1.1, x.2⟩` once `sigmaCongr_apply` is applied.
  exact (congrArg
    (fun z ↦ Sigma.map Subtype.val (fun _ ↦ id)
      (Sigma.map Subtype.val (fun _ ↦ id) z : Σ i : {i // i ≠ v₂}, M i))
    (sigmaCongr_apply _ _ x)).trans rfl

end Diffeomorph

end
