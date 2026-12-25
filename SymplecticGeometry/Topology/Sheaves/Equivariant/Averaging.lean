/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Stalk
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.GroupTheory.GroupAction.Quotient
import SymplecticGeometry.Topology.Algebra.GroupAction.CleanNeighbourhood
import TauCeti.Topology.Sheaves.DisjointGluing

/-!
# Germs of invariant sections

Let a finite group `K` act on a Hausdorff space `Y` by homeomorphisms, through
`ρ : K →* (Y ≃ₜ Y)`, let `p : Y → Y'` be a continuous open map with `p ∘ ρ g = p` whose fibres
are the `K`-orbits, and let `F` be a `K`-equivariant sheaf of modules over a ring `k` on `Y`.
At a point `y` whose stabilizer acts by the identity on the stalk of `F` at `y`
(`EquivariantStructure.stalkAction`), every germ of `F` at `y` is the germ of a `K`-invariant
section of `F` over the preimage of an open neighbourhood of `p y`
(`EquivariantStructure.exists_mem_invariantSubmodule_germ_eq`). Nothing is asked of the order of
the stabilizer in `k`: the statement holds over `ℤ` or `ZMod 2` as well.

The proof represents the germ by a section `s` over an open `U ∋ y`. Since an element of the
stabilizer acts by the identity on the stalk, it fixes `s` on some neighbourhood of `y`
(`EquivariantStructure.exists_iso_hom_app_map_eq_map_of_stalkAction_eq_id`); the stabilizer is
finite, so one neighbourhood serves for all of its elements. Inside it, take a neighbourhood `N` of
`y` that the stabilizer preserves and that is disjoint from its other translates (Tau Ceti's
`TauCeti.MulAction.exists_isGClean`). Because the fibres of `p` are the orbits, the preimage of
`p '' N` lies in the union of `N` and of the open set `N'` of points that an element outside the
stabilizer sends into `N`, and these two are disjoint
(`TauCeti.MulAction.IsGClean.preimage_image_subset`,
`TauCeti.MulAction.IsGClean.disjoint_setOf_smul_mem`). So `s` extends by zero to a section `ŝ`
over the preimage (`TopCat.Sheaf.exists_section_sup_of_disjoint`). The stabilizer fixes `ŝ`: it
fixes `s` on `N`, and preserves `N'`, where `ŝ` vanishes. So the translate `g • ŝ` depends only
on the left coset of `g` modulo the stabilizer, and the sum of these translates over the cosets
is invariant. Near `y`, only the coset of the stabilizer contributes to it, with the germ of `s`
(`EquivariantStructure.iso_hom_app_germ_of_stalkAction_eq_id`); the others give zero
(`EquivariantStructure.iso_hom_app_map_eq_zero`). No division is needed.

Pardon works with equivariant sheaves on spaces with finite group actions in Appendix A of
[Pardon2016]. The result here is the step of showing that the pullback of the sheaf of invariant
sections maps onto `F` on stalks.

## Main results

* `SymplecticGeometry.EquivariantStructure.exists_iso_hom_app_map_eq_map_of_stalkAction_eq_id`:
  an element that fixes `y` and acts by the identity on the stalk at `y` fixes each section near
  `y`.
* `SymplecticGeometry.EquivariantStructure.exists_mem_invariantSubmodule_germ_eq`: every germ at
  a point whose stabilizer acts trivially on the stalk is the germ of an invariant section.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], Appendix A
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

variable {K : Type*} [Group K] {Y Y' : TopCat.{u}} {ρ : K →* (Y ≃ₜ Y)} {k : Type u} [Ring k]
  {F : Y.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure ρ F) (p : Y ⟶ Y')
  (hp : ∀ g y, p (ρ g y) = p y)

/-- If `g` fixes `y` and acts by the identity on the stalk of `F` at `y`, then a section `s` of `F`
over an open `U ∋ y` is fixed by `g` near `y`: there is an open `A ∋ y` such that, over every open
`M ⊆ A ∩ U` with `ρ(g)⁻¹ M ⊆ U`, the isomorphism of `g` maps the restriction of `s` to
`ρ(g)⁻¹ M` to the restriction of `s` to `M`. -/
theorem exists_iso_hom_app_map_eq_map_of_stalkAction_eq_id {g : K} {y : Y} (hg : ρ g y = y)
    (h : e.stalkAction hg = 𝟙 _) {U : Opens Y} (hy : y ∈ U) (s : F.obj.obj (op U)) :
    ∃ A : Opens Y, y ∈ A ∧ ∀ (M : Opens Y) (hMU : M ≤ U)
      (hgM : (Opens.map (actionHom ρ g)).obj M ≤ U), M ≤ A →
        (e.iso g).hom.app (op M) (F.obj.map (homOfLE hgM).op s) = F.obj.map (homOfLE hMU).op s := by
  have hinv (z : Y) : (ρ g).symm (ρ g z) = z := (ρ g).symm_apply_apply z
  let U' : Opens Y := U ⊓ (Opens.map (actionHom ρ g⁻¹)).obj U
  have hgU' : (Opens.map (actionHom ρ g)).obj U' ≤ U := fun z hz ↦ by
    simpa [U', hinv] using hz.2
  have hy' : y ∈ (Opens.map (actionHom ρ g)).obj U' := by
    have hy₁ : (ρ g).symm y = y := (ρ g).symm_apply_eq.2 hg.symm
    simpa [U', hg, hy₁] using hy
  have hgerm : F.presheaf.germ U' y (by simpa [hg] using hy')
      ((e.iso g).hom.app (op U') (F.obj.map (homOfLE hgU').op s)) = F.presheaf.germ U y hy s := by
    rw [← ConcreteCategory.comp_apply, e.iso_hom_app_germ_of_stalkAction_eq_id hg h U' hy']
    exact Presheaf.germ_res_apply _ _ _ _ _
  obtain ⟨A, hyA, iA, _iU, hA⟩ := F.presheaf.germ_eq y _ hy _ s hgerm
  refine ⟨A, hyA, fun M hMU hgM hMA ↦ ?_⟩
  have hMU' : M ≤ U' := hMA.trans iA.le
  calc (e.iso g).hom.app (op M) (F.obj.map (homOfLE hgM).op s)
      = (e.iso g).hom.app (op M) (F.obj.map ((Opens.map (actionHom ρ g)).map (homOfLE hMU')).op
          (F.obj.map (homOfLE hgU').op s)) := by
        rw [← ConcreteCategory.comp_apply (F.obj.map (homOfLE hgU').op), ← F.obj.map_comp]
        rfl
    _ = F.obj.map (homOfLE hMU').op ((e.iso g).hom.app (op U') (F.obj.map (homOfLE hgU').op s)) :=
        NatTrans.naturality_apply (e.iso g).hom (homOfLE hMU').op _
    _ = F.obj.map (homOfLE hMA).op
          (F.obj.map iA.op ((e.iso g).hom.app (op U') (F.obj.map (homOfLE hgU').op s))) := by
        rw [← ConcreteCategory.comp_apply (F.obj.map iA.op), ← F.obj.map_comp]
        rfl
    _ = F.obj.map (homOfLE hMA).op (F.obj.map _iU.op s) := congrArg _ hA
    _ = F.obj.map (homOfLE hMU).op s := by
        rw [← ConcreteCategory.comp_apply (F.obj.map _iU.op), ← F.obj.map_comp]
        rfl

/-- Let `K` be finite, `Y` Hausdorff, and `p` an open map whose fibres are the `K`-orbits. At a
point `y` whose stabilizer acts by the identity on the stalk of `F` at `y`, every element of that
stalk is the germ at `y` of an invariant section: a section of `F` over `p⁻¹ V`, for an open
neighbourhood `V` of `p y`, that lies in `invariantSubmodule`. -/
theorem exists_mem_invariantSubmodule_germ_eq [Finite K] [T2Space Y] (hopen : IsOpenMap p)
    (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) {y : Y}
    (hstab : ∀ {g : K} (hg : ρ g y = y), e.stalkAction hg = 𝟙 _) (x : F.presheaf.stalk y) :
    ∃ (V : Opens Y') (hy : p y ∈ V) (t : F.obj.obj (op ((Opens.map p).obj V))),
      t ∈ e.invariantSubmodule p hp V ∧ F.presheaf.germ _ y (Opens.mem_map.2 hy) t = x := by
  classical
  obtain ⟨U, hyU, s, rfl⟩ := F.presheaf.exists_germ_eq x
  -- near `y`, every element of the stabilizer fixes `s`
  choose A hyA hA using fun st : {g : K // ρ g y = y} ↦
    e.exists_iso_hom_app_map_eq_map_of_stalkAction_eq_id st.property (hstab st.property) hyU s
  have hnhds : (U : Set Y) ∩ ⋂ st, (A st : Set Y) ∈ nhds y :=
    Filter.inter_mem (U.isOpen.mem_nhds hyU)
      (Filter.iInter_mem.2 fun st ↦ (A st).isOpen.mem_nhds (hyA st))
  -- a clean neighbourhood `N` of `y` on which the stabilizer fixes `s`, for the action through `ρ`
  let _ : MulAction K Y := MulAction.compHom Y ρ
  have _ : ContinuousConstSMul K Y := ⟨fun g ↦ (ρ g).continuous⟩
  obtain ⟨N₀, hN₀U, hN₀⟩ := TauCeti.MulAction.exists_isGClean (G := K) y _ hnhds
  let N : Opens Y := ⟨N₀, hN₀.isOpen⟩
  have hNU : N ≤ U := fun z hz ↦ (hN₀U hz).1
  have hNA (st) : N ≤ A st := fun z hz ↦ Set.mem_iInter.1 (hN₀U hz).2 st
  have hyN : y ∈ N := hN₀.mem
  let V : Opens Y' := ⟨p '' N, hopen _ N.isOpen⟩
  have hyV : p y ∈ V := ⟨y, hyN, rfl⟩
  let W := (Opens.map p).obj V
  have hyW : y ∈ W := Opens.mem_map.2 hyV
  -- the points that an element outside the stabilizer of `y` carries into `N`
  let N' : Opens Y := ⨆ g : {g : K // ρ g y ≠ y}, (Opens.map (actionHom ρ g)).obj N
  have hmemN' {z : Y} : z ∈ N' ↔ ∃ g, ρ g y ≠ y ∧ ρ g z ∈ N := by
    simp [N']
  have hdisj : Disjoint N N' := disjoint_iff_inf_le.2 fun z hz ↦
    Set.disjoint_left.1 hN₀.disjoint_setOf_smul_mem hz.1 (hmemN'.1 hz.2)
  have hW : W ≤ N ⊔ N' := fun z hz ↦
    (hN₀.preimage_image_subset (p := p) horb hz).elim (fun h ↦ Opens.mem_sup.2 (Or.inl h))
      fun h ↦ Opens.mem_sup.2 (Or.inr (hmemN'.2 h))
  have hNW : N ≤ W := fun z hz ↦ ⟨z, hz, rfl⟩
  have hN'W : N' ≤ W := fun z hz ↦ by
    obtain ⟨g, -, hgz⟩ := hmemN'.1 hz
    exact ⟨_, hgz, hp g z⟩
  -- `s` restricted to `N`, extended by zero to `W`
  obtain ⟨ŝ, h₁, h₂⟩ := Sheaf.exists_section_sup_of_disjoint F hdisj
    (F.obj.map (homOfLE hNU).op s) 0
  let s' := F.obj.map (homOfLE hW).op ŝ
  -- two restrictions between the same opens agree
  have hs'N : F.obj.map (homOfLE hNW).op s' = F.obj.map (homOfLE hNU).op s := by
    rw [← h₁, ← ConcreteCategory.comp_apply, ← F.obj.map_comp]
    exact congrArg (F.obj.map · ŝ) (Subsingleton.elim _ _)
  have hs'N' : F.obj.map (homOfLE hN'W).op s' = 0 := by
    rw [← h₂, ← ConcreteCategory.comp_apply, ← F.obj.map_comp]
    exact congrArg (F.obj.map · ŝ) (Subsingleton.elim _ _)
  -- the translate of `s'` by `g`, a section over `W`
  let t (g : K) := e.translate p hp g V s'
  -- near `y`, the translate of `s'` by `g` has the germ of `s` if `g` fixes `y`, and is zero if not
  have hgerm (g : K) : F.presheaf.germ ((Opens.map p).obj V) y hyW (t g) =
      if ρ g y = y then F.presheaf.germ U y hyU s else 0 := by
    rw [show t g = _ from e.translate_apply p hp g V s']
    split_ifs with hg
    · have hy' : y ∈ (Opens.map (actionHom ρ g)).obj W := by simpa [hg] using hyW
      rw [← ConcreteCategory.comp_apply,
        e.iso_hom_app_germ_of_stalkAction_eq_id hg (hstab hg) W hy', Presheaf.germ_res_apply',
        ← Presheaf.germ_res_apply F.presheaf (homOfLE hNW) y hyN, hs'N, Presheaf.germ_res_apply]
    · have h0 : F.obj.map (homOfLE (hN'W.trans (map_actionHom_obj_map_obj p hp g V).ge)).op
          (F.obj.map (eqToHom (congrArg op (map_actionHom_obj_map_obj p hp g V).symm)) s') = 0 := by
        rw [← h₂, ← ConcreteCategory.comp_apply, ← F.obj.map_comp, ← ConcreteCategory.comp_apply,
          ← F.obj.map_comp]
        exact congrArg (F.obj.map · ŝ) (Subsingleton.elim _ _)
      rw [← Presheaf.germ_res_apply F.presheaf (homOfLE hNW) y hyN,
        e.iso_hom_app_map_eq_zero g _ _ h0 _ fun z hz ↦ hmemN'.2 ⟨g, hg, hz⟩, map_zero]
  -- the stabilizer of `y` fixes `s'`: it fixes `s` on `N`, and `s'` vanishes on `N'`
  have hfix (st : {g : K // ρ g y = y}) : t st = s' := by
    have hstN : (Opens.map (actionHom ρ st)).obj N ≤ N := fun z hz ↦ by
      have := (hN₀.smul_mem_iff (y := (st : K) • z) hz (g := (st : K)⁻¹)).2
        (inv_smul_eq_iff.2 st.property.symm)
      rwa [inv_smul_smul] at this
    have hstN' : (Opens.map (actionHom ρ st)).obj N' ≤ N' := fun z hz ↦ by
      obtain ⟨g, hg, hgz⟩ := hmemN'.1 hz
      refine hmemN'.2 ⟨g * st, ?_, ?_⟩
      · rwa [map_mul, Homeomorph.mul_apply, st.property]
      · rwa [map_mul, Homeomorph.mul_apply]
    have hN'st : N' ≤ (Opens.map (actionHom ρ st)).obj W := fun z hz ↦
      (map_actionHom_obj_map_obj p hp st V).ge (hN'W hz)
    refine Sheaf.eq_of_locally_eq₂ F (homOfLE hNW) (homOfLE hN'W) hW _ _ ?_ ?_
    · rw [show t st = _ from e.translate_apply p hp st V s', hs'N, ← NatTrans.naturality_apply,
        Presheaf.pushforward_obj_map, ← hA st N hNU (hstN.trans hNU) (hNA st)]
      refine congrArg ((e.iso st).hom.app (op N)) ?_
      have hres : F.obj.map (homOfLE (hstN.trans hNU)).op s =
          F.obj.map (homOfLE hstN).op (F.obj.map (homOfLE hNU).op s) := by
        rw [← ConcreteCategory.comp_apply (F.obj.map (homOfLE hNU).op), ← F.obj.map_comp]
        rfl
      rw [hres, ← hs'N]
      simp only [s', ← ConcreteCategory.comp_apply, ← F.obj.map_comp]
      exact congrArg (F.obj.map · ŝ) (Subsingleton.elim _ _)
    · have h0 : F.obj.map (homOfLE hN'st).op (F.obj.map
          (eqToHom (congrArg op (map_actionHom_obj_map_obj p hp st V).symm)) s') = 0 := by
        rw [← hs'N', ← ConcreteCategory.comp_apply, ← F.obj.map_comp]
        exact congrArg (F.obj.map · s') (Subsingleton.elim _ _)
      rw [hs'N', show t st = _ from e.translate_apply p hp st V s',
        e.iso_hom_app_map_eq_zero st _ hN'st h0 hN'W hstN']
  -- so the translates of `s'` are constant on the left cosets of the stabilizer
  obtain ⟨H, hH⟩ : ∃ H : Subgroup K, ∀ g, g ∈ H ↔ ρ g y = y :=
    ⟨MulAction.stabilizer K y, fun _ ↦ Iff.rfl⟩
  have : Finite (K ⧸ H) := Finite.of_surjective _ QuotientGroup.mk_surjective
  have := Fintype.ofFinite (K ⧸ H)
  have ht (a b : K) (hab : a⁻¹ * b ∈ H) : t b = t a := by
    rw [← mul_inv_cancel_left a b]
    change e.translate p hp (a * (a⁻¹ * b)) V s' = t a
    rw [translate_mul, LinearMap.comp_apply]
    exact congrArg _ (hfix ⟨_, (hH _).1 hab⟩)
  let τ : K ⧸ H → F.obj.obj (op W) :=
    Quotient.lift t fun a b hab ↦ (ht a b (QuotientGroup.leftRel_apply.1 hab)).symm
  have hτ (g : K) : τ g = t g := rfl
  -- the sum of the translates of `s'` over the cosets
  refine ⟨V, hyV, ∑ c, τ c, (e.mem_invariantSubmodule_iff p hp V _).2 fun h ↦ ?_, ?_⟩
  · have hτh (c : K ⧸ H) : e.translate p hp h V (τ c) = τ (h • c) := by
      induction c using QuotientGroup.induction_on with | H g => ?_
      rw [hτ, MulAction.Quotient.smul_coe, hτ]
      change e.translate p hp h V (e.translate p hp g V s') = e.translate p hp (h * g) V s'
      rw [translate_mul, LinearMap.comp_apply]
    rw [map_sum]
    simp only [hτh]
    exact Equiv.sum_comp (MulAction.toPerm h) τ
  · have hτy (c : K ⧸ H) : F.presheaf.germ ((Opens.map p).obj V) y hyW (τ c) =
        if c = ((1 : K) : K ⧸ H) then F.presheaf.germ U y hyU s else 0 := by
      induction c using QuotientGroup.induction_on with | H g => ?_
      rw [hτ, hgerm]
      exact if_congr (by rw [QuotientGroup.eq, mul_one, inv_mem_iff, hH]) rfl rfl
    rw [map_sum]
    simp [hτy]

end EquivariantStructure

end SymplecticGeometry

end
