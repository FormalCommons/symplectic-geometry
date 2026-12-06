/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
public import SymplecticGeometry.Geometry.Manifold.Diffeomorph.Prod.Basic
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Diffeomorph.Prod
import TauCeti.Topology.Frontier

/-!
# Basic facts about diffeotopies

For a diffeotopy `φ_t`, `t ∈ [0, 1]`, of a manifold `M` (`TauCeti.Diffeotopy`), of any smoothness,
`φ_t x` lies in the connected component of `x`, since `t ↦ φ_t x` is a path from `x`
(`TauCeti.Diffeotopy.connectedComponent_apply`). For the same reason, a diffeotopy that fixes
the frontier of a set `K` at all times maps `K` onto itself at every time: a path from a point of
`K` to a point outside meets the frontier, and the points of the frontier do not move
(`TauCeti.Diffeotopy.image_timeSlice_eq_of_forall_mem_frontier`).

A diffeomorphism `Ψ` of `[0, 1] × M` that preserves the time coordinate need not be the identity
at time zero, but composing it with `id × Ψ_0⁻¹`, for its time-zero slice `Ψ_0`, gives the
diffeotopy `t ↦ Ψ_t ∘ Ψ_0⁻¹` (`TauCeti.Diffeotopy.ofFstEq`). The time slices of a diffeotopy
are the slices of its total diffeomorphism (`TauCeti.Diffeotopy.timeSlice_eq_slice`).

A diffeotopy restricts to a diffeotopy of every open set that each time slice maps onto itself
(`TauCeti.Diffeotopy.subtype`). Its time slices and its final map are the restrictions of those
of the diffeotopy, in the sense of Tau Ceti's `Diffeomorph.subtype`
(`TauCeti.Diffeotopy.timeSlice_subtype`, `TauCeti.Diffeotopy.final_subtype`).

A diffeotopy of a product `A × B` of normed spaces for the self-model `𝓘(ℝ, A × B)` is also one
for the product `𝓘(ℝ, A).prod 𝓘(ℝ, B)` of the self-models, with the same underlying map
(`TauCeti.Diffeotopy.toProdModel`).

## Main definitions

* `TauCeti.Diffeotopy.ofFstEq Ψ hΨ`: the diffeotopy `t ↦ Ψ_t ∘ Ψ_0⁻¹` of a time-preserving
  diffeomorphism `Ψ` of `[0, 1] × M`.
* `TauCeti.Diffeotopy.subtype Φ U hU`: the restriction of `Φ` to an open set `U` that every time
  slice maps onto itself.
* `TauCeti.Diffeotopy.toProdModel Φ`: a diffeotopy of `A × B` for `𝓘(ℝ, A × B)`, read for
  `𝓘(ℝ, A).prod 𝓘(ℝ, B)`.

## Main results

* `TauCeti.Diffeotopy.connectedComponent_apply`: `φ_t x` lies in the connected component of `x`.
* `TauCeti.Diffeotopy.image_timeSlice_eq_of_forall_mem_frontier`: a diffeotopy fixing the
  frontier of `K` maps `K` onto itself at every time.
* `TauCeti.Diffeotopy.timeSlice_eq_slice`: `Φ.timeSlice t` is the slice at `t` of the total
  diffeomorphism of `Φ` (`Diffeomorph.slice`).
* `TauCeti.Diffeotopy.timeSlice_subtype`, `TauCeti.Diffeotopy.final_subtype`: the time slices
  and the final map of the restriction of `Φ` to `U` are the restrictions of those of `Φ`.
-/

public noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti.Diffeotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- A diffeotopy moves every point inside its connected component: `φ_t x` lies in the connected
component of `x`. -/
theorem connectedComponent_apply (Φ : Diffeotopy J n M) (p : unitInterval × M) :
    connectedComponent (Φ p) = connectedComponent p.2 := by
  have hc : Continuous fun s : unitInterval ↦ Φ (s, p.2) :=
    Φ.contMDiff.continuous.curry_left
  have hsub := (isPreconnected_univ.image _ hc.continuousOn).subset_connectedComponent
    ⟨0, mem_univ _, Φ.apply_zero p.2⟩
  exact (connectedComponent_eq (hsub ⟨p.1, mem_univ _, rfl⟩)).symm

/-- A diffeotopy that fixes every point of the frontier of a set `K` at all times keeps every
other point on its side of `K`: `φ_t x ∈ K` if and only if `x ∈ K`. -/
theorem apply_mem_iff_of_forall_mem_frontier (Φ : Diffeotopy J n M) {K : Set M}
    (hK : ∀ t, ∀ x ∈ frontier K, Φ (t, x) = x) (p : unitInterval × M) :
    Φ p ∈ K ↔ p.2 ∈ K := by
  obtain ⟨t, x⟩ := p
  -- If the path `s ↦ φ_s x`, `s ∈ [0, t]`, meets `K` and its complement, it meets the frontier
  -- of `K` at some `φ_s x = z`; then `φ_s z = z`, so `x = z` is fixed at all times.
  by_contra h
  have hc : Continuous fun s : unitInterval ↦ Φ (s, x) := Φ.contMDiff.continuous.curry_left
  have hpc : IsPreconnected ((fun s ↦ Φ (s, x)) '' Icc 0 t) :=
    isPreconnected_Icc.image _ hc.continuousOn
  have h0 : Φ (0, x) ∈ (fun s ↦ Φ (s, x)) '' Icc 0 t := ⟨0, ⟨le_rfl, t.property.1⟩, rfl⟩
  have h1 : Φ (t, x) ∈ (fun s ↦ Φ (s, x)) '' Icc 0 t := ⟨t, ⟨t.property.1, le_rfl⟩, rfl⟩
  rw [Φ.apply_zero] at h0
  obtain ⟨_, ⟨s, -, rfl⟩, hs⟩ : ((fun s ↦ Φ (s, x)) '' Icc 0 t ∩ frontier K).Nonempty := by
    by_cases hx : x ∈ K
    · exact hpc.inter_frontier_nonempty ⟨x, h0, hx⟩ ⟨_, h1, fun h' ↦ h (iff_of_true h' hx)⟩
    · exact hpc.inter_frontier_nonempty ⟨_, h1, by_contra fun h' ↦ h (iff_of_false h' hx)⟩
        ⟨x, h0, hx⟩
  have hinj : Function.Injective fun y ↦ Φ (s, y) := fun a b hab ↦
    (Φ.timeSlice s).injective (show Φ.timeSlice s a = Φ.timeSlice s b by
      rw [timeSlice_apply, timeSlice_apply]; exact hab)
  have hx : x = Φ (s, x) := hinj (hK s _ hs).symm
  rw [hx, hK t _ hs] at h
  exact h Iff.rfl

/-- A diffeotopy that fixes every point of the frontier of a set `K` at all times maps `K` onto
itself at every time. -/
theorem image_timeSlice_eq_of_forall_mem_frontier (Φ : Diffeotopy J n M) {K : Set M}
    (hK : ∀ t, ∀ x ∈ frontier K, Φ (t, x) = x) (t : unitInterval) :
    Φ.timeSlice t '' K = K := by
  refine Subset.antisymm (image_subset_iff.2 fun x hx ↦ ?_) fun y hy ↦
    ⟨(Φ.timeSlice t).symm y, ?_, Diffeomorph.apply_symm_apply _ y⟩
  · rw [mem_preimage, timeSlice_apply]
    exact (Φ.apply_mem_iff_of_forall_mem_frontier hK (t, x)).2 hx
  · have h := Φ.apply_mem_iff_of_forall_mem_frontier hK (t, (Φ.timeSlice t).symm y)
    rw [← timeSlice_apply, Diffeomorph.apply_symm_apply] at h
    exact h.1 hy

/-- The time-`t` slice of a diffeotopy is the slice at `t` of its total diffeomorphism. -/
theorem timeSlice_eq_slice (Φ : Diffeotopy J n M) (t : unitInterval) :
    Φ.timeSlice t = Φ.toDiffeomorph.slice Φ.fst_apply t :=
  Diffeomorph.ext fun x ↦ by rw [timeSlice_apply, Diffeomorph.slice_apply, coe_apply]

section ofFstEq

variable (Ψ : (unitInterval × M) ≃ₘ^n⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯ unitInterval × M)
  (hΨ : ∀ p, (Ψ p).1 = p.1)

/-- The diffeotopy `t ↦ Ψ_t ∘ Ψ_0⁻¹` of a diffeomorphism `Ψ` of `[0, 1] × M` that preserves the
time coordinate, where `Ψ_t` is the slice of `Ψ` at `t`. Its total diffeomorphism is
`Ψ ∘ (id × Ψ_0⁻¹)`. -/
def ofFstEq : Diffeotopy J n M where
  toDiffeomorph :=
    ((Diffeomorph.refl (𝓡∂ 1) unitInterval n).prodCongr (Ψ.slice hΨ 0).symm).trans Ψ
  fst_apply p := by
    rw [Diffeomorph.coe_trans, Function.comp_apply, hΨ, Diffeomorph.coe_prodCongr,
      Diffeomorph.coe_refl, Prod.map_fst, id_eq]
  snd_apply_zero' x := by
    rw [Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.coe_prodCongr,
      Diffeomorph.coe_refl, Prod.map_apply, id_eq, ← Diffeomorph.slice_apply Ψ hΨ,
      Diffeomorph.apply_symm_apply]

/-- The total diffeomorphism of `ofFstEq Ψ hΨ` is `Ψ ∘ (id × Ψ_0⁻¹)`. -/
theorem toDiffeomorph_ofFstEq : (ofFstEq Ψ hΨ).toDiffeomorph =
    ((Diffeomorph.refl (𝓡∂ 1) unitInterval n).prodCongr (Ψ.slice hΨ 0).symm).trans Ψ :=
  (rfl)

/-- The diffeotopy `ofFstEq Ψ hΨ` sends `(t, x)` to `Ψ_t (Ψ_0⁻¹ x)`. -/
@[simp]
theorem ofFstEq_apply (p : unitInterval × M) :
    ofFstEq Ψ hΨ p = Ψ.slice hΨ p.1 ((Ψ.slice hΨ 0).symm p.2) := by
  rw [coe_apply, toDiffeomorph_ofFstEq, Diffeomorph.slice_apply, Diffeomorph.coe_trans,
    Function.comp_apply, Diffeomorph.coe_prodCongr, Diffeomorph.coe_refl, Prod.map_apply, id_eq]

/-- The time-`t` slice of `ofFstEq Ψ hΨ` is `Ψ_t ∘ Ψ_0⁻¹`. -/
@[simp]
theorem timeSlice_ofFstEq (t : unitInterval) :
    (ofFstEq Ψ hΨ).timeSlice t = (Ψ.slice hΨ 0).symm.trans (Ψ.slice hΨ t) :=
  Diffeomorph.ext fun x ↦ by
    rw [timeSlice_apply, ofFstEq_apply, Diffeomorph.coe_trans, Function.comp_apply]

/-- The final map of `ofFstEq Ψ hΨ` is `Ψ_1 ∘ Ψ_0⁻¹`. -/
@[simp]
theorem final_ofFstEq : (ofFstEq Ψ hΨ).final = (Ψ.slice hΨ 0).symm.trans (Ψ.slice hΨ 1) := by
  rw [final_def, timeSlice_ofFstEq]

end ofFstEq

section prodModel

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
  [NormedSpace ℝ B] (Φ : Diffeotopy 𝓘(ℝ, A × B) n (A × B))

/-- A diffeotopy of a product `A × B` of normed spaces for the self-model `𝓘(ℝ, A × B)`, as a
diffeotopy for the product `𝓘(ℝ, A).prod 𝓘(ℝ, B)` of the self-models. It has the same underlying
map (`TauCeti.Diffeotopy.toProdModel_apply`). -/
def toProdModel : Diffeotopy (𝓘(ℝ, A).prod 𝓘(ℝ, B)) n (A × B) where
  toDiffeomorph :=
    (((Diffeomorph.refl (𝓡∂ 1) unitInterval n).prodCongrOfModels
      (Diffeomorph.prodModelSelf ℝ A B)).symm.trans Φ.toDiffeomorph).trans
        ((Diffeomorph.refl (𝓡∂ 1) unitInterval n).prodCongrOfModels
          (Diffeomorph.prodModelSelf ℝ A B))
  fst_apply p := by simp
  snd_apply_zero' x := by simp

/-- The diffeotopy `Φ.toProdModel` has the same underlying map as `Φ`. -/
@[simp]
theorem toProdModel_apply (p : unitInterval × A × B) : Φ.toProdModel p = Φ p := by
  simp [toProdModel, coe_apply]

/-- The time slices of `Φ.toProdModel` are those of `Φ`, read for the product of the
self-models (`Diffeomorph.prodModelEquiv`). -/
@[simp]
theorem timeSlice_toProdModel (t : unitInterval) :
    Φ.toProdModel.timeSlice t = Diffeomorph.prodModelEquiv (Φ.timeSlice t) :=
  Diffeomorph.ext fun x ↦ by
    rw [timeSlice_apply, toProdModel_apply, Diffeomorph.coe_prodModelEquiv, timeSlice_apply]

end prodModel

/-! ### Restriction to an invariant open set -/

variable (Φ : Diffeotopy J n M) (U : TopologicalSpace.Opens M)
  (hU : ∀ t x, x ∈ U ↔ Φ (t, x) ∈ U)

/-- The restriction of a diffeotopy `Φ` of `M` to an open set `U` that every time slice maps onto
itself, as a diffeotopy of `U`. -/
def subtype : Diffeotopy J n U where
  toDiffeomorph :=
    { toFun := fun p ↦ (p.1, ⟨Φ (p.1, p.2), (hU p.1 p.2).1 p.2.property⟩)
      invFun := fun p ↦ (p.1, ⟨Φ.symm (p.1, p.2),
        (hU p.1 _).2 (by rw [apply_symm_apply_mk]; exact p.2.property)⟩)
      left_inv := fun p ↦ Prod.ext rfl (Subtype.ext (Φ.symm_apply_apply_mk p.1 p.2))
      right_inv := fun p ↦ Prod.ext rfl (Subtype.ext (Φ.apply_symm_apply_mk p.1 p.2))
      contMDiff_toFun := contMDiff_fst.prodMk <| (ContMDiff.subtypeVal_comp_iff U _).1 <|
        Φ.contMDiff.comp (contMDiff_fst.prodMk (contMDiff_subtypeVal.comp contMDiff_snd))
      contMDiff_invFun := contMDiff_fst.prodMk <| (ContMDiff.subtypeVal_comp_iff U _).1 <|
        Φ.symm.contMDiff.comp (contMDiff_fst.prodMk (contMDiff_subtypeVal.comp contMDiff_snd)) }
  fst_apply _ := rfl
  snd_apply_zero' x := Subtype.ext (Φ.apply_zero x)

/-- The restriction `Φ.subtype U hU` moves a point of `U` as `Φ` does. -/
@[simp]
theorem subtype_apply_coe (p : unitInterval × U) : (Φ.subtype U hU p : M) = Φ (p.1, p.2) :=
  (rfl)

/-- The pointwise inverse of the restriction `Φ.subtype U hU` moves a point of `U` as the
pointwise inverse of `Φ` does. -/
theorem subtype_symm_apply_coe (p : unitInterval × U) :
    ((Φ.subtype U hU).symm p : M) = Φ.symm (p.1, p.2) := by
  obtain ⟨t, x⟩ := p
  have h := congrArg Subtype.val ((Φ.subtype U hU).apply_mk_symm_apply t x)
  rw [subtype_apply_coe] at h
  rw [← h, symm_apply_mk_apply]

/-- The time slices of the restriction `Φ.subtype U hU` are the restrictions of the time slices
of `Φ` to `U` (Tau Ceti's `Diffeomorph.subtype`). -/
@[simp]
theorem timeSlice_subtype (t : unitInterval) :
    (Φ.subtype U hU).timeSlice t =
      (Φ.timeSlice t).subtype fun x ↦ by rw [timeSlice_apply]; exact hU t x :=
  Diffeomorph.ext fun x ↦ Subtype.ext <| by
    rw [timeSlice_apply, subtype_apply_coe, Diffeomorph.subtype_apply_coe, timeSlice_apply]

/-- The final map of the restriction `Φ.subtype U hU` is the restriction of the final map of `Φ`
to `U` (Tau Ceti's `Diffeomorph.subtype`). -/
@[simp]
theorem final_subtype :
    (Φ.subtype U hU).final = Φ.final.subtype fun x ↦ by rw [final_apply]; exact hU 1 x :=
  Diffeomorph.ext fun x ↦ Subtype.ext <| by
    rw [final_apply, subtype_apply_coe, Diffeomorph.subtype_apply_coe, final_apply]

end TauCeti.Diffeotopy

end
