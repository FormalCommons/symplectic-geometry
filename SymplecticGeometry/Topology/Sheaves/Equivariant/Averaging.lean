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
import TauCeti.Topology.Algebra.GroupAction.CleanNeighbourhood
import TauCeti.Topology.Sheaves.DisjointGluing

/-!
# Germs of invariant sections, by averaging

Let a finite group `K` act on a Hausdorff space `Y` by homeomorphisms, through
`ρ : K →* (Y ≃ₜ Y)`, let `p : Y → Y'` be a continuous open map with `p ∘ ρ g = p` whose fibres
are the `K`-orbits, and let `F` be a `K`-equivariant sheaf of modules over a ring `k` on `Y`.
At a point `y` whose stabilizer has an order invertible in `k`, and acts by the identity on the
stalk of `F` at `y` (`EquivariantStructure.stalkAction`), every germ of `F` at `y` is the germ of
a `K`-invariant section of `F` over the preimage of an open neighbourhood of `p y`
(`EquivariantStructure.exists_mem_invariantSubmodule_germ_eq`).

The proof represents the germ by a section `s` over a neighbourhood `N` of `y` that the
stabilizer of `y` preserves and that is disjoint from its other translates (Tau Ceti's
`TauCeti.MulAction.exists_isGClean`). Because the fibres of `p` are the orbits, the preimage of
`p '' N` is the union of `N` and of the open set of points that an element outside the stabilizer
sends into `N`, and these two are disjoint, so `s` extends by zero to a section `ŝ` over the
preimage (`TopCat.Sheaf.exists_section_sup_of_disjoint`). The sum of the translates `g • ŝ` over
all of `K` is invariant. Near `y`, only the elements of the stabilizer contribute to it, each
with the germ of `s`, so dividing by the order of the stabilizer gives the invariant section.

Pardon works with equivariant sheaves on spaces with finite group actions in Appendix A of
[Pardon2016]. The result here is the step of showing that the pullback of the sheaf of invariant
sections maps onto `F` on stalks.

## Main results

* `SymplecticGeometry.EquivariantStructure.sum_iso_hom_app_map_mem_invariantSubmodule`: for a
  finite group, the sum of the translates of a section over `p⁻¹ U` is invariant.
* `SymplecticGeometry.EquivariantStructure.exists_mem_invariantSubmodule_germ_eq`: every germ at
  a point whose stabilizer acts trivially on the stalk, with an order invertible in `k`, is the
  germ of an invariant section.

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

/-- For a finite group `K`, the sum over `K` of the translates of a section `s` of `F` over
`p⁻¹ U` is an invariant section. The translate by `g` is the image of `s`, read as a section over
`ρ(g)⁻¹ (p⁻¹ U) = p⁻¹ U`, under the isomorphism of `g`. -/
theorem sum_iso_hom_app_map_mem_invariantSubmodule [Fintype K] (U : Opens Y')
    (s : F.obj.obj (op ((Opens.map p).obj U))) :
    ∑ g, (e.iso g).hom.app (op ((Opens.map p).obj U))
        (F.obj.map (eqToHom (congrArg op (map_actionHom_obj_map_obj p hp g U).symm)) s) ∈
      e.invariantSubmodule p hp U := by
  let ψ := Sheaf.pushforwardObjObjIso p F U
  let act (g : K) := (e.pushforwardAction p hp g).app (op U)
  -- the translate by `g`, read in `p_* F`, is the action of `g` on `p_* F`
  have hact (g : K) : (e.iso g).hom.app (op ((Opens.map p).obj U))
      (F.obj.map (eqToHom (congrArg op (map_actionHom_obj_map_obj p hp g U).symm)) s) =
        ψ.hom (act g (ψ.inv s)) := by
    simp only [act, ψ, pushforwardAction_app, ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  have hmul (h g : K) (z) : act h (act g z) = act (h * g) z := by
    simp only [act, pushforwardAction_mul, NatTrans.comp_app, ConcreteCategory.comp_apply]
  simp only [hact, ← map_sum]
  rw [invariantSubmodule_def]
  refine ⟨_, Sheaf.mem_fixedPointsSubmodule_iff.2 fun h ↦ ?_, Iso.toLinearEquiv_apply _ _⟩
  rw [map_sum]
  simp only [act] at hmul ⊢
  simp only [hmul]
  exact Equiv.sum_comp (Equiv.mulLeft h) (fun g ↦ act g (ψ.inv s))

/-- Let `K` be finite, `Y` Hausdorff, and `p` an open map whose fibres are the `K`-orbits. At a
point `y` whose stabilizer has an order invertible in `k` and acts by the identity on the stalk of
`F` at `y`, every element of that stalk is the germ at `y` of an invariant section: a section of
`F` over `p⁻¹ V`, for an open neighbourhood `V` of `p y`, that lies in `invariantSubmodule`. -/
theorem exists_mem_invariantSubmodule_germ_eq [Finite K] [T2Space Y] (hopen : IsOpenMap p)
    (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) {y : Y}
    (hunit : IsUnit (Nat.card {g : K // ρ g y = y} : k))
    (hstab : ∀ {g : K} (hg : ρ g y = y), e.stalkAction hg = 𝟙 _) (x : F.presheaf.stalk y) :
    ∃ (V : Opens Y') (hy : p y ∈ V) (t : F.obj.obj (op ((Opens.map p).obj V))),
      t ∈ e.invariantSubmodule p hp V ∧ F.presheaf.germ _ y (Opens.mem_map.2 hy) t = x := by
  classical
  have := Fintype.ofFinite K
  obtain ⟨U, hyU, s, rfl⟩ := F.presheaf.exists_germ_eq x
  -- a clean neighbourhood `N` of `y` inside `U`, for the action through `ρ`
  let _ : MulAction K Y :=
    { smul g z := ρ g z
      one_smul z := show ρ 1 z = z by simp
      mul_smul g h z := show ρ (g * h) z = ρ g (ρ h z) by simp }
  have _ : ContinuousConstSMul K Y := ⟨fun g ↦ (ρ g).continuous⟩
  obtain ⟨N₀, hN₀U, hN₀⟩ := TauCeti.MulAction.exists_isGClean (G := K) y U (U.isOpen.mem_nhds hyU)
  let N : Opens Y := ⟨N₀, hN₀.isOpen⟩
  have hNU : N ≤ U := hN₀U
  have hyN : y ∈ N := hN₀.mem
  have hN (g : K) {z : Y} (hz : z ∈ N) : ρ g z ∈ N ↔ ρ g y = y := hN₀.smul_mem_iff hz
  let V : Opens Y' := ⟨p '' N, hopen _ N.isOpen⟩
  have hyV : p y ∈ V := ⟨y, hyN, rfl⟩
  let W := (Opens.map p).obj V
  have hyW : y ∈ W := Opens.mem_map.2 hyV
  -- the points that an element outside the stabilizer of `y` carries into `N`
  let N' : Opens Y := ⨆ g : {g : K // ρ g y ≠ y}, (Opens.map (actionHom ρ g)).obj N
  have hmemN' {z : Y} : z ∈ N' ↔ ∃ g, ρ g y ≠ y ∧ ρ g z ∈ N := by
    simp [N']
  have hdisj : Disjoint N N' := by
    refine disjoint_iff_inf_le.2 fun z hz ↦ ?_
    obtain ⟨g, hg, hgz⟩ := hmemN'.1 hz.2
    exact absurd ((hN g hz.1).1 hgz) hg
  have hinv (g : K) (z : Y) : ρ g⁻¹ (ρ g z) = z := by simp
  have hW : W ≤ N ⊔ N' := by
    rintro z ⟨n, hn, hnz⟩
    obtain ⟨g, rfl⟩ := horb z n hnz.symm
    by_cases hgy : ρ g y = y
    · refine Opens.mem_sup.2 (Or.inl ?_)
      have := (hN g⁻¹ hn).2 ((congrArg (ρ g⁻¹) hgy).symm.trans (hinv g y))
      rwa [hinv] at this
    · exact Opens.mem_sup.2 (Or.inr (hmemN'.2 ⟨g, hgy, hn⟩))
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
  -- near `y`, the translate of `s'` by `g` has the germ of `s` if `g` fixes `y`, and is zero if not
  have hgerm (g : K) :
      F.presheaf.germ ((Opens.map p).obj V) y hyW ((e.iso g).hom.app (op W)
        (F.obj.map (eqToHom (congrArg op (map_actionHom_obj_map_obj p hp g V).symm)) s')) =
          if ρ g y = y then F.presheaf.germ U y hyU s else 0 := by
    split_ifs with hg
    · have hy' : y ∈ (Opens.map (actionHom ρ g)).obj W := by simpa [hg] using hyW
      have := ConcreteCategory.congr_hom (e.germ_stalkAction hg W hy')
        (F.obj.map (eqToHom (congrArg op (map_actionHom_obj_map_obj p hp g V).symm)) s')
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hstab,
        ConcreteCategory.id_apply] at this
      rw [← this, Presheaf.germ_res_apply',
        ← Presheaf.germ_res_apply F.presheaf (homOfLE hNW) y hyN, hs'N, Presheaf.germ_res_apply]
    · have hgN' : (Opens.map (actionHom ρ g)).obj N ≤ N' := fun z hz ↦ hmemN'.2 ⟨g, hg, hz⟩
      have h0 {Z} (f₁ : op W ⟶ Z) (f₂ : Z ⟶ op ((Opens.map (actionHom ρ g)).obj N)) :
          F.obj.map f₂ (F.obj.map f₁ s') = 0 := by
        rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp,
          Subsingleton.elim (f₁ ≫ f₂) ((homOfLE hN'W).op ≫ (homOfLE hgN').op), F.obj.map_comp,
          ConcreteCategory.comp_apply, hs'N', map_zero]
      rw [← Presheaf.germ_res_apply F.presheaf (homOfLE hNW) y hyN, ← NatTrans.naturality_apply,
        Presheaf.pushforward_obj_map, h0, map_zero, map_zero]
  -- the average of the translates of `s'`
  refine ⟨V, hyV, (↑hunit.unit⁻¹ : k) • ∑ g, (e.iso g).hom.app (op W)
      (F.obj.map (eqToHom (congrArg op (map_actionHom_obj_map_obj p hp g V).symm)) s'),
    Submodule.smul_mem _ _ (e.sum_iso_hom_app_map_mem_invariantSubmodule p hp V s'), ?_⟩
  rw [map_smul, map_sum]
  simp only [hgerm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    hunit.val_inv_mul, one_smul]

end EquivariantStructure

end SymplecticGeometry

end
