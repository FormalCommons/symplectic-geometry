/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.FiberBundle.Associated.Basic
public import SymplecticGeometry.Topology.FiberBundle.Pullback
import TauCeti.Topology.FiberBundle.Associated.Lift
import TauCeti.Topology.FiberBundle.Trivialization

/-!
# A principal bundle is its own associated bundle with a torsor fibre

Let `P` be a principal `G`-bundle over `B`, for a group `G` with continuous multiplication, and let
`F` be a space with a continuous action of `G` and a point `v₀` whose orbit map `g ↦ g • v₀` is a
homeomorphism `G ≃ₜ F`: `F` is a copy of `G` as a left `G`-space, for instance `G` itself with `v₀ =
1`. Then `p ↦ [p, v₀]` is a homeomorphism over `B` from the total space of `P` onto that of the
associated bundle `P ×_G F` (`TauCeti.AssociatedBundle.principalHomeomorph`). Its inverse sends
`[p, g • v₀]` to `p · g` (`TauCeti.AssociatedBundle.principalHomeomorph_symm_mk_smul`).

The homeomorphism is a special case of Tau Ceti's
`TauCeti.AssociatedBundle.totalSpaceLiftTrivialization`, in
`TauCeti.Topology.FiberBundle.Associated.Lift`, taken over a point. The inverse of the orbit map
of `v₀` is a trivialization of the constant map `F → Unit` that intertwines the action on `F`
with left multiplication on `G`. The trivialization of `P ×_G F → Unit` that Tau Ceti builds from
it sends `[p, g • v₀]` to `((), p · g)`, and its inverse sends `((), p)` to `[p, v₀]`.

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
  [TopologicalSpace F] [MulAction G F] {v₀ : F}
  (hv₀ : IsHomeomorph fun g : G ↦ g • v₀)

/-- The trivialization of the constant map `F → Unit` given by the inverse of the orbit map of
`v₀`. -/
private def orbitTrivialization : Trivialization G (ContinuousMap.const F ()) :=
  ((hv₀.homeomorph _).symm.trans (Homeomorph.punitProd G).symm).toTrivialization fun _ ↦ rfl

private theorem orbitTrivialization_apply (v : F) :
    orbitTrivialization hv₀ v = ((), (hv₀.homeomorph _).symm v) := by
  simp [orbitTrivialization, Homeomorph.symm_apply_eq]

/-- The trivialization `orbitTrivialization` intertwines the action on `F` with left
multiplication on `G`. -/
private theorem orbitTrivialization_smul (g : G) (v : F) :
    (orbitTrivialization hv₀ (g • v)).2 = g * (orbitTrivialization hv₀ v).2 := by
  rw [orbitTrivialization_apply, orbitTrivialization_apply, Homeomorph.symm_apply_eq,
    IsHomeomorph.homeomorph_apply, mul_smul]
  exact congrArg (g • ·) ((hv₀.homeomorph _).apply_symm_apply v).symm

variable [ContinuousSMul G F] [ContinuousMul G]

/-- The trivialization of `[p, v] ↦ ()` with fibre the total space of `P`, over the whole point. -/
private abbrev liftTrivialization :
    Trivialization (TotalSpace G P) (totalSpaceLift G P (ContinuousMap.const F ()) fun _ _ ↦ rfl) :=
  totalSpaceLiftTrivialization P _ (orbitTrivialization hv₀) fun g v _ ↦
    orbitTrivialization_smul hv₀ g v

private theorem liftTrivialization_source :
    (liftTrivialization (P := P) hv₀).source = Set.univ := by
  simp [Trivialization.source_eq, orbitTrivialization]

private theorem liftTrivialization_mk {b : B} (p : P b) (v : F) :
    liftTrivialization hv₀ ⟨b, mk G p v⟩ = ((), op ((hv₀.homeomorph _).symm v) • ⟨b, p⟩) := by
  rw [totalSpaceLiftTrivialization_mk _ _ _ _ (by simp [orbitTrivialization]),
    orbitTrivialization_apply]

/-- **A principal bundle is its own associated bundle with a torsor fibre.** If the orbit map
`g ↦ g • v₀` of a point `v₀` of `F` is a homeomorphism `G ≃ₜ F`, then `p ↦ [p, v₀]` is a
homeomorphism over `B` from the total space of `P` onto that of `P ×_G F`
(`TauCeti.AssociatedBundle.principalHomeomorph_apply`). Its inverse sends `[p, g • v₀]` to `p · g`
(`TauCeti.AssociatedBundle.principalHomeomorph_symm_mk_smul`). -/
def principalHomeomorph : TotalSpace G P ≃ₜ TotalSpace F (AssociatedBundle G P F) where
  toFun z := ⟨z.proj, mk G z.snd v₀⟩
  invFun y := (liftTrivialization hv₀ y).2
  left_inv := fun ⟨b, p⟩ ↦ by
    simp only [liftTrivialization_mk, TotalSpace.smul_mk]
    rw [show (hv₀.homeomorph _).symm v₀ = 1 from
      (hv₀.homeomorph _).symm_apply_eq.2 (one_smul G v₀).symm, op_one, one_smul]
  right_inv y := by
    have hy : y ∈ (liftTrivialization (P := P) hv₀).source := by
      rw [liftTrivialization_source]; trivial
    conv_rhs => rw [← (liftTrivialization hv₀).left_inv hy]
    simp [orbitTrivialization]
  continuous_toFun := Continuous.totalSpaceMk_associatedBundleMk (f := TotalSpace.proj)
    continuous_id continuous_const
  continuous_invFun := by
    refine continuous_snd.comp (continuousOn_univ.1 ?_)
    rw [← liftTrivialization_source (P := P) hv₀]
    exact (liftTrivialization hv₀).toOpenPartialHomeomorph.continuousOn

private theorem principalHomeomorph_symm_apply (y : TotalSpace F (AssociatedBundle G P F)) :
    (principalHomeomorph hv₀).symm y = (liftTrivialization hv₀ y).2 :=
  (rfl)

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
theorem principalHomeomorph_symm_mk {b : B} (p : P b) (v : F) :
    (principalHomeomorph hv₀).symm ⟨b, mk G p v⟩ =
      ⟨b, op ((hv₀.homeomorph _).symm v) • p⟩ := by
  rw [principalHomeomorph_symm_apply, liftTrivialization_mk, TotalSpace.smul_mk]

/-- The inverse of `principalHomeomorph` sends `[p, g • v₀]` to `p · g`. -/
@[simp]
theorem principalHomeomorph_symm_mk_smul {b : B} (p : P b) (g : G) :
    (principalHomeomorph hv₀).symm ⟨b, mk G p (g • v₀)⟩ = ⟨b, op g • p⟩ := by
  rw [principalHomeomorph_symm_mk]
  congr
  exact (hv₀.homeomorph _).symm_apply_apply g

/-- The inverse of `principalHomeomorph` sends `[p, v₀]` to `p`. -/
@[simp]
theorem principalHomeomorph_symm_mk_self {b : B} (p : P b) :
    (principalHomeomorph hv₀).symm ⟨b, mk G p v₀⟩ = ⟨b, p⟩ := by
  simpa using principalHomeomorph_symm_mk_smul hv₀ p 1

/-- The inverse of `principalHomeomorph` lies over the base. -/
@[simp]
theorem proj_principalHomeomorph_symm (y : TotalSpace F (AssociatedBundle G P F)) :
    ((principalHomeomorph hv₀).symm y).proj = y.proj := by
  conv_rhs => rw [← (principalHomeomorph hv₀).apply_symm_apply y, proj_principalHomeomorph]

end TauCeti.AssociatedBundle

end
