/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.FiberBundle.Associated.Basic
public import SymplecticGeometry.Topology.FiberBundle.Pullback
import SymplecticGeometry.Topology.FiberBundle.Basic

/-!
# The trivialization of an associated bundle given by a local section

Let `P` be a principal `G`-bundle over `B`, let `G` act continuously on `F`, and let `σ` be a
section of `P` that is continuous on an open set `U`. The map `(b, v) ↦ [σ b, v]` identifies
`U × F` with the part of the associated bundle `P ×_G F` over `U`. This file packages it as a
trivialization `TauCeti.AssociatedBundle.trivializationOfSection σ hU hσ` of `P ×_G F` over `U`,
whose inverse sends `(b, v)` to `[σ b, v]`.

If `σ'` is a second such section, its trivialization differs from that of `σ` by the division map:
the coordinate change from the trivialization of `σ` to that of `σ'` at `b` is the action of
`division G (σ' b) (σ b)` on `F`; so when `σ b = σ' b • g`, it is `v ↦ g • v`, and when
`σ' b = σ b • g`, it is `v ↦ g⁻¹ • v`.

This is the local version of Tau Ceti's `TauCeti.AssociatedBundle.prodHomeomorphOfSection`, which
does the same for a global section; the proof that the trivialization is continuous adapts the
proof of continuity of the inverse of `TauCeti.AssociatedBundle.prodHomeomorphOfSection`.

## Main definitions

* `TauCeti.AssociatedBundle.trivializationOfSection`: the trivialization of `P ×_G F` over `U`
  given by a section of `P` continuous on `U`.

## Main results

* `TauCeti.AssociatedBundle.trivializationOfSection_mk'`,
  `TauCeti.AssociatedBundle.trivializationOfSection_mk`,
  `TauCeti.AssociatedBundle.trivializationOfSection_symm_apply`: the trivialization sends
  `[p, v]` to `(b, division G (σ b) p • v)`, in particular `[σ b, v]` to `(b, v)`, and its
  inverse sends `(b, v)` to `[σ b, v]`.
* `TauCeti.AssociatedBundle.trivializationOfSection_snd_eq_iff`: the fibre coordinate of `y` is
  the `v` with `[σ b, v] = y`.
* `TauCeti.AssociatedBundle.trivializationOfSection_snd_eq_inv_smul`: the fibre coordinate in
  terms of the preferred trivializations.
* `TauCeti.AssociatedBundle.coordChange_trivializationOfSection`,
  `TauCeti.AssociatedBundle.coordChange_trivializationOfSection_of_eq_smul`: the coordinate
  change between the trivializations of two local sections.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §10.7 (associated bundles and their trivializations).
* [N. Steenrod, *The Topology of Fibre Bundles*][Steenrod1951], §9 (associated bundles).
-/

public section

open Bundle MulOpposite Set Topology TauCeti.PrincipalBundle

namespace TauCeti.AssociatedBundle

variable {B G F : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]

/-- The representative of a point `w` of a fibre in a frame `p`, the `v : F` with `[p, v] = w`, is
`g⁻¹ • u`, where `g` and `u` are the coordinates of `p` and of `w` in the preferred trivializations
of `P` and of `P ×_G F` at a point `b'` whose base set contains the base point. -/
private theorem ofBijective_mk_symm_eq_inv_smul {b' b : B}
    (hb : b ∈ (trivializationAt G P b').baseSet) (p : P b) (w : AssociatedBundle G P F b) :
    (Equiv.ofBijective _ (mk_bijective (G := G) (F := F) p)).symm w =
      (trivializationAt G P b' ⟨b, p⟩).2⁻¹ •
        (trivializationAt F (AssociatedBundle G P F) b' ⟨b, w⟩).2 := by
  obtain ⟨v, rfl⟩ := (mk_bijective (G := G) (F := F) p).2 w
  rw [Equiv.ofBijective_symm_apply_apply, trivializationAt_mk_snd hb, inv_smul_smul]

variable [IsTopologicalGroup G] (σ : ∀ b, P b) {U : Set B} (hU : IsOpen U)
  (hσ : ContinuousOn (fun b ↦ TotalSpace.mk' G b (σ b)) U)

/-- The trivialization of the associated bundle `P ×_G F` over an open set `U` given by a section
`σ` of `P` continuous on `U`: it sends the class `[σ b, v]` over `b ∈ U` to `(b, v)`, and its
inverse sends `(b, v)` to `[σ b, v]`. -/
noncomputable def trivializationOfSection : Trivialization F (π F (AssociatedBundle G P F)) where
  toFun y := (y.proj, (Equiv.ofBijective _ (mk_bijective (G := G) (F := F) (σ y.proj))).symm y.snd)
  invFun x := ⟨x.1, mk G (σ x.1) x.2⟩
  source := π F (AssociatedBundle G P F) ⁻¹' U
  target := U ×ˢ univ
  map_source' _ hy := ⟨hy, mem_univ _⟩
  map_target' _ hx := hx.1
  left_inv' y _ := congrArg (TotalSpace.mk y.proj) (Equiv.ofBijective_apply_symm_apply _ _ y.snd)
  right_inv' x _ := Prod.ext rfl (Equiv.ofBijective_symm_apply_apply _ _ x.2)
  open_source := hU.preimage (FiberBundle.continuous_proj F _)
  open_target := hU.prod isOpen_univ
  continuousOn_toFun := by
    have hπ := FiberBundle.continuous_proj F (AssociatedBundle G P F)
    refine hπ.continuousOn.prodMk fun y₀ hy₀ ↦ ContinuousAt.continuousWithinAt ?_
    set e := trivializationAt G P y₀.proj
    set eA := trivializationAt F (AssociatedBundle G P F) y₀.proj
    have hb₀ := mem_baseSet_trivializationAt G P y₀.proj
    -- Near `y₀`, the representative of `y` in the frame `σ y.proj` is `g⁻¹ • (eA y).2`, where
    -- `g` is the coordinate of `σ y.proj` in the chart `e`.
    have hg : ContinuousAt (fun y : TotalSpace F (AssociatedBundle G P F) ↦
        (e ⟨y.proj, σ y.proj⟩).2) y₀ :=
      continuous_snd.continuousAt.comp ((e.continuousAt (e.mem_source.2 hb₀)).comp
        ((hσ.continuousAt (hU.mem_nhds hy₀)).comp hπ.continuousAt))
    have hA : ContinuousAt (fun y ↦ (eA y).2) y₀ :=
      continuous_snd.continuousAt.comp
        (eA.continuousAt (eA.mem_source.2 (by simpa [eA] using hb₀)))
    refine (hg.inv.smul hA).congr_of_eventuallyEq ?_
    filter_upwards [hπ.continuousAt.eventually_mem_baseSet_trivializationAt G P] with y hy
    exact ofBijective_mk_symm_eq_inv_smul hy _ _
  continuousOn_invFun := ContinuousOn.totalSpaceMk_associatedBundleMk (f := Prod.fst)
    (p := fun x ↦ σ x.1) (hσ.comp continuousOn_fst fun _ hx ↦ hx.1) continuousOn_snd
  baseSet := U
  open_baseSet := hU
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

@[simp]
theorem baseSet_trivializationOfSection :
    (trivializationOfSection (F := F) σ hU hσ).baseSet = U :=
  (rfl)

/-- The inverse of the trivialization given by `σ` sends `(b, v)` to the class `[σ b, v]`. -/
@[simp]
theorem trivializationOfSection_symm_apply (x : B × F) :
    (trivializationOfSection σ hU hσ).toOpenPartialHomeomorph.symm x = ⟨x.1, mk G (σ x.1) x.2⟩ :=
  (rfl)

/-- The trivialization given by `σ` preserves the base point, everywhere. -/
@[simp]
theorem trivializationOfSection_fst (y : TotalSpace F (AssociatedBundle G P F)) :
    (trivializationOfSection σ hU hσ y).1 = y.proj :=
  (rfl)

/-- The trivialization given by `σ` sends the class `[σ b, v]` to `(b, v)`. -/
theorem trivializationOfSection_mk (b : B) (v : F) :
    trivializationOfSection σ hU hσ ⟨b, mk G (σ b) v⟩ = (b, v) :=
  Prod.ext rfl (Equiv.ofBijective_symm_apply_apply _ _ v)

/-- The trivialization given by `σ` sends the class `[p, v]` over `b` to
`(b, division G (σ b) p • v)`, where `division G (σ b) p` is the `g` with `p = σ b • g`. -/
@[simp]
theorem trivializationOfSection_mk' {b : B} (p : P b) (v : F) :
    trivializationOfSection σ hU hσ ⟨b, mk G p v⟩ = (b, division G (σ b) p • v) := by
  rw [← trivializationOfSection_mk σ hU hσ b, ← mk_smul, smul_division]

/-- Every point `y` is the class of `σ` at its base point and of its fibre coordinate in the
trivialization given by `σ`. -/
@[simp]
theorem mk_trivializationOfSection_snd (y : TotalSpace F (AssociatedBundle G P F)) :
    mk G (σ y.proj) (trivializationOfSection σ hU hσ y).2 = y.snd :=
  Equiv.ofBijective_apply_symm_apply _ _ y.snd

/-- The fibre coordinate of `y` in the trivialization given by `σ` is the unique `v` with
`[σ b, v] = y`, where `b` is the base point of `y`. -/
theorem trivializationOfSection_snd_eq_iff (y : TotalSpace F (AssociatedBundle G P F)) (v : F) :
    (trivializationOfSection σ hU hσ y).2 = v ↔ mk G (σ y.proj) v = y.snd := by
  rw [← mk_trivializationOfSection_snd σ hU hσ y]
  exact (mk_bijective (G := G) (F := F) (σ y.proj)).1.eq_iff.symm.trans eq_comm

/-- Over the base set of the preferred trivialization of `P` at `b'`, the fibre coordinate of a
point `y` in the trivialization given by `σ` is `g⁻¹ • w`, where `w` is the fibre coordinate of
`y` in the preferred trivialization of `P ×_G F` at `b'` and `g` that of `σ` at the base point of
`y` in the preferred trivialization of `P` at `b'`. -/
theorem trivializationOfSection_snd_eq_inv_smul {b' : B}
    {y : TotalSpace F (AssociatedBundle G P F)} (hy : y.proj ∈ (trivializationAt G P b').baseSet) :
    (trivializationOfSection σ hU hσ y).2 =
      (trivializationAt G P b' ⟨y.proj, σ y.proj⟩).2⁻¹ •
        (trivializationAt F (AssociatedBundle G P F) b' y).2 :=
  ofBijective_mk_symm_eq_inv_smul hy _ _

variable {σ' : ∀ b, P b} {U' : Set B} (hU' : IsOpen U')
  (hσ' : ContinuousOn (fun b ↦ TotalSpace.mk' G b (σ' b)) U')

/-- **The coordinate change of the trivializations of two local sections.** From the trivialization
given by `σ` to the one given by `σ'`, the coordinate change at `b` is the action of the division
map `division G (σ' b) (σ b)`, the element `g` of `G` with `σ b = σ' b • g`. -/
theorem coordChange_trivializationOfSection (b : B) (v : F) :
    (trivializationOfSection σ hU hσ).coordChange (trivializationOfSection σ' hU' hσ') b v =
      division G (σ' b) (σ b) • v := by
  rw [Trivialization.coordChange, trivializationOfSection_symm_apply, trivializationOfSection_mk']

/-- If `σ' b = σ b • g`, the coordinate change at `b` from the trivialization given by `σ` to the
one given by `σ'` is `v ↦ g⁻¹ • v`. -/
theorem coordChange_trivializationOfSection_of_eq_smul {b : B} {g : G}
    (hg : σ' b = op g • σ b) (v : F) :
    (trivializationOfSection σ hU hσ).coordChange (trivializationOfSection σ' hU' hσ') b v =
      g⁻¹ • v := by
  rw [coordChange_trivializationOfSection, hg, division_smul_left, division_self, mul_one]

end TauCeti.AssociatedBundle

end
