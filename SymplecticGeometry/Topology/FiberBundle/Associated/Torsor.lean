/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.FiberBundle.Associated.Basic

/-!
# A principal bundle is its own associated bundle with a torsor fibre

Let `P` be a principal `G`-bundle over `B`, for a group `G` with continuous multiplication, and let
`F` be a space with a continuous action of `G` and a point `v₀` whose orbit map `g ↦ g • v₀` is a
homeomorphism `G ≃ₜ F`: `F` is a copy of `G` as a left `G`-space, for instance `G` itself with `v₀ =
1`. Then `p ↦ [p, v₀]` is a homeomorphism over `B` from the total space of `P` onto that of the
associated bundle `P ×_G F` (`TauCeti.AssociatedBundle.principalHomeomorph`). It is injective
since `[p, v₀] = [q, v₀]` forces the division of `p` and `q` to fix `v₀`, and its inverse sends
`[p, g • v₀]` to `p · g` (`TauCeti.AssociatedBundle.principalHomeomorph_symm_mk`), which is
continuous on the total space of `P ×_G F`, a quotient of pairs `(p, v)`
(`TauCeti.AssociatedBundle.isOpenQuotientMap_totalSpaceMk_mk`), because the right action of `G`
on the total space of `P` is (`Continuous.totalSpaceMk_smul`).

## Main definitions

* `TauCeti.AssociatedBundle.principalHomeomorph`: the homeomorphism `P ≃ₜ P ×_G F`,
  `p ↦ [p, v₀]`, over `B`.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4, §5 (the bundle `P ×_G F`; for `F = G` it is `P`).
-/

public section

noncomputable section

open Bundle MulOpposite

namespace TauCeti.AssociatedBundle

variable {G B F : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] {v₀ : F}

/-- For a point `v₀` of `F` with injective orbit map, `[p, v₀]` and `[q, v₀]` agree only for
`p = q`. -/
private theorem mk_left_injective (hv₀ : IsHomeomorph fun g : G ↦ g • v₀) {b : B} {p q : P b}
    (h : mk G p v₀ = mk G q v₀) : p = q := by
  rw [mk_eq_mk_iff (G := G)] at h
  have h1 : PrincipalBundle.division G p q = 1 :=
    hv₀.injective (show PrincipalBundle.division G p q • v₀ = (1 : G) • v₀ by
      rw [one_smul, ← h])
  rw [← PrincipalBundle.smul_division (G := G) p q, h1, op_one, one_smul]

/-- The class of `(p · g, v₀)` is that of `(p, g • v₀)`, read on total spaces. -/
private theorem totalSpaceMk_mk_smul (hv₀ : IsHomeomorph fun g : G ↦ g • v₀)
    (x : TotalSpace G P × F) :
    (⟨x.1.proj, mk G (op ((hv₀.homeomorph _).symm x.2) • x.1.snd) v₀⟩ :
        TotalSpace F (AssociatedBundle G P F)) = ⟨x.1.proj, mk G x.1.snd x.2⟩ := by
  rw [mk_smul]
  congr 2
  exact (hv₀.homeomorph _).apply_symm_apply x.2

/-- The map `p ↦ [p, v₀]` from the total space of `P` to that of `P ×_G F` is a bijection when
the orbit map of `v₀` is a homeomorphism. -/
private theorem bijective_totalSpaceMk_mk (hv₀ : IsHomeomorph fun g : G ↦ g • v₀) :
    Function.Bijective fun z : TotalSpace G P ↦
      (⟨z.proj, mk G z.snd v₀⟩ : TotalSpace F (AssociatedBundle G P F)) := by
  refine ⟨fun ⟨b, p⟩ ⟨b', q⟩ h ↦ ?_, fun y ↦ ?_⟩
  · obtain rfl : b = b' := congrArg TotalSpace.proj h
    have h' : mk G p v₀ = mk G q v₀ := TotalSpace.mk_inj.1 h
    rw [mk_left_injective hv₀ h']
  · obtain ⟨x, rfl⟩ := (isOpenQuotientMap_totalSpaceMk_mk G P F).surjective y
    exact ⟨⟨x.1.proj, op ((hv₀.homeomorph _).symm x.2) • x.1.snd⟩, totalSpaceMk_mk_smul hv₀ x⟩

variable [ContinuousMul G] (hv₀ : IsHomeomorph fun g : G ↦ g • v₀)

/-- **A principal bundle is its own associated bundle with a torsor fibre.** If the orbit map
`g ↦ g • v₀` of a point `v₀` of `F` is a homeomorphism `G ≃ₜ F`, then `p ↦ [p, v₀]` is a
homeomorphism over `B` from the total space of `P` onto that of `P ×_G F`
(`TauCeti.AssociatedBundle.principalHomeomorph_apply`). Its inverse sends `[p, g • v₀]` to `p · g`
(`TauCeti.AssociatedBundle.principalHomeomorph_symm_mk`). -/
def principalHomeomorph : TotalSpace G P ≃ₜ TotalSpace F (AssociatedBundle G P F) where
  toEquiv := Equiv.ofBijective _ (bijective_totalSpaceMk_mk hv₀)
  continuous_toFun := Continuous.totalSpaceMk_associatedBundleMk (f := TotalSpace.proj)
    continuous_id continuous_const
  continuous_invFun := by
    refine (isOpenQuotientMap_totalSpaceMk_mk G P F).isQuotientMap.continuous_iff.2 ?_
    refine (Continuous.totalSpaceMk_smul (f := fun x : TotalSpace G P × F ↦ x.1.proj)
      continuous_fst ((hv₀.homeomorph _).symm.continuous.comp continuous_snd)).congr fun x ↦ ?_
    exact (Equiv.ofBijective_symm_apply_apply _ (bijective_totalSpaceMk_mk hv₀) _).symm.trans
      (congrArg _ (totalSpaceMk_mk_smul hv₀ x))

/-- The homeomorphism `principalHomeomorph` sends `p` to `[p, v₀]`. -/
@[simp]
theorem principalHomeomorph_apply (z : TotalSpace G P) :
    principalHomeomorph hv₀ z = ⟨z.proj, mk G z.snd v₀⟩ :=
  (rfl)

/-- The homeomorphism `principalHomeomorph` lies over the base. -/
theorem proj_principalHomeomorph (z : TotalSpace G P) :
    (principalHomeomorph hv₀ z).proj = z.proj := by
  rw [principalHomeomorph_apply]

/-- The inverse of `principalHomeomorph` sends `[p, v]` to `p · g`, for the element `g` of `G`
with `g • v₀ = v`. -/
@[simp]
theorem principalHomeomorph_symm_mk {b : B} (p : P b) (v : F) :
    (principalHomeomorph hv₀).symm ⟨b, mk G p v⟩ =
      ⟨b, op ((hv₀.homeomorph _).symm v) • p⟩ :=
  (principalHomeomorph hv₀).symm_apply_eq.2 (totalSpaceMk_mk_smul hv₀ (⟨b, p⟩, v)).symm

/-- The inverse of `principalHomeomorph` lies over the base. -/
@[simp]
theorem proj_principalHomeomorph_symm (y : TotalSpace F (AssociatedBundle G P F)) :
    ((principalHomeomorph hv₀).symm y).proj = y.proj := by
  conv_rhs => rw [← (principalHomeomorph hv₀).apply_symm_apply y, proj_principalHomeomorph]

end TauCeti.AssociatedBundle

end
