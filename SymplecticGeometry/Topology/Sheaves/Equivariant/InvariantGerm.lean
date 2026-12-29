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
import SymplecticGeometry.Topology.Algebra.GroupAction.CleanNeighbourhood
import TauCeti.RepresentationTheory.RelativeNorm
import TauCeti.Topology.Sheaves.DisjointGluing

/-!
# Germs of invariant sections

Let a finite group `K` act on a Hausdorff space `Y` by homeomorphisms, through
`ρ : K →* (Y ≃ₜ Y)`, let `p : Y → Y'` be a continuous open map with `p ∘ ρ g = p` whose fibres
are the `K`-orbits, and let `F` be a `K`-equivariant sheaf of modules over a ring `k` on `Y`.
The germ at `y` of an invariant section is fixed by the action of the stabilizer of `y` on the
stalk at `y` (`EquivariantStructure.stalkAction`,
`EquivariantStructure.stalkAction_germ_of_mem_invariantSubmodule`). Conversely, every germ of `F`
at `y` that the stabilizer fixes is the germ of a `K`-invariant section of `F` over the preimage of
an open neighbourhood of `p y`
(`EquivariantStructure.exists_mem_invariantSubmodule_germ_eq_of_stalkAction`); so, at a point
whose stabilizer acts by the identity on the stalk, every germ is
(`EquivariantStructure.exists_mem_invariantSubmodule_germ_eq`). Nothing is asked of the order of
the stabilizer in `k`: the statement holds over `ℤ` or `ZMod 2` as well.

The proof represents the germ by a section `s` over an open `U ∋ y`. Since an element of the
stabilizer fixes the germ of `s`, it fixes `s` on some neighbourhood of `y`
(`EquivariantStructure.exists_iso_hom_app_map_eq_map_of_stalkAction_germ_eq`); the stabilizer is
finite, so one neighbourhood serves for all of its elements. Inside it, take a neighbourhood `N` of
`y` that the stabilizer preserves and that is disjoint from its other translates (Tau Ceti's
`TauCeti.MulAction.exists_isGClean`). Because the fibres of `p` are the orbits, the preimage of
`p '' N` lies in the union of `N` and of the open set `N'` of points that an element outside the
stabilizer sends into `N`, and these two are disjoint
(`TauCeti.MulAction.IsGClean.preimage_image_subset`,
`TauCeti.MulAction.IsGClean.disjoint_setOf_smul_mem`). So `s` extends by zero to a section `ŝ`
over the preimage (`TopCat.Sheaf.exists_section_sup_of_disjoint`). The stabilizer fixes `ŝ`: it
fixes `s` on `N`, and preserves `N'`, where `ŝ` vanishes
(`EquivariantStructure.translate_eq_self_of_le_sup`). An element outside the stabilizer carries
`N` into `N'`, so its translate of `ŝ` has germ zero at `y`
(`EquivariantStructure.germ_translate_eq_zero`). So the translate `g • ŝ` depends only on the
left coset of `g` modulo the stabilizer, and the sum of these translates over the cosets, the
relative norm of `ŝ` over the stabilizer for the representation
`EquivariantStructure.translateRep`, is invariant (Tau Ceti's
`Representation.relNorm_apply_eq_self`). Near `y` only the coset of the stabilizer contributes to
it, with the germ of `s` (`EquivariantStructure.exists_mem_invariantSubmodule_germ_eq_germ`). No
division is needed.

Pardon works with equivariant sheaves on spaces with finite group actions in Appendix A of
[Pardon2016]. The result here is the step of showing that the pullback of the sheaf of invariant
sections maps onto `F` on stalks.

## Main results

* `SymplecticGeometry.EquivariantStructure.exists_mem_invariantSubmodule_germ_eq_germ`: a section
  fixed by the stabilizer of `y`, whose other translates have germ zero at `y`, has the germ at `y`
  of an invariant section.
* `SymplecticGeometry.EquivariantStructure.stalkAction_germ_of_mem_invariantSubmodule`: the germ of
  an invariant section is fixed by the stabilizer.
* `SymplecticGeometry.EquivariantStructure.stalkAction_eq_id_of_span_germ_eq_top`: so the
  stabilizer acts by the identity on a stalk that the germ of an invariant section spans.
* `SymplecticGeometry.EquivariantStructure.exists_mem_invariantSubmodule_germ_eq_of_stalkAction`:
  every germ fixed by the stabilizer is the germ of an invariant section.
* `SymplecticGeometry.EquivariantStructure.exists_mem_invariantSubmodule_germ_eq`: every germ at
  a point whose stabilizer acts trivially on the stalk is the germ of an invariant section.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], Appendix A
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat
open scoped Pointwise

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

variable {K : Type*} [Group K] {Y Y' : TopCat.{u}} {ρ : K →* (Y ≃ₜ Y)} {k : Type u} [Ring k]
  {F : Y.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure ρ F) (p : Y ⟶ Y')
  (hp : ∀ g y, p (ρ g y) = p y)

/-- Let `s` be a section of `F` over `p⁻¹ V` that vanishes on an open `N' ⊆ p⁻¹ V`, and let `g`
carry an open `N ⊆ p⁻¹ V` into `N'`, that is, `ρ(g)⁻¹ N ⊆ N'`. Then the translate of `s` by `g`
has germ zero at every point of `N`. -/
theorem germ_translate_eq_zero (g : K) {V : Opens Y'} {N N' : Opens Y} {y : Y} (hyN : y ∈ N)
    (hNV : N ≤ (Opens.map p).obj V) (hN'V : N' ≤ (Opens.map p).obj V)
    (hgN : (Opens.map (actionHom ρ g)).obj N ≤ N') (s : F.obj.obj (op ((Opens.map p).obj V)))
    (hs : F.obj.map (homOfLE hN'V).op s = 0) :
    F.presheaf.germ _ y (hNV hyN) (e.translate p hp g V s) = 0 := by
  rw [← Presheaf.germ_res_apply F.presheaf (homOfLE hNV) y hyN,
    e.map_translate_eq_zero p hp g hN'V hNV hgN s hs, map_zero]

/-- Let `N` and `N'` be opens inside `p⁻¹ V` that cover it, and that `g` preserves:
`ρ(g)⁻¹ N ⊆ N` and `ρ(g)⁻¹ N' ⊆ N'`. A section `s` of `F` over `p⁻¹ V` whose restriction to `N` is
fixed by `g`, and whose restriction to `N'` is zero, is fixed by `g`: its translate by `g` is
`s`. -/
theorem translate_eq_self_of_le_sup (g : K) {V : Opens Y'} {N N' : Opens Y}
    (hNV : N ≤ (Opens.map p).obj V) (hN'V : N' ≤ (Opens.map p).obj V)
    (hV : (Opens.map p).obj V ≤ N ⊔ N')
    (hgN : (Opens.map (actionHom ρ g)).obj N ≤ N) (hgN' : (Opens.map (actionHom ρ g)).obj N' ≤ N')
    (s : F.obj.obj (op ((Opens.map p).obj V)))
    (hsN : (e.iso g).hom.app (op N) (F.obj.map (homOfLE hgN).op (F.obj.map (homOfLE hNV).op s)) =
      F.obj.map (homOfLE hNV).op s)
    (hsN' : F.obj.map (homOfLE hN'V).op s = 0) :
    e.translate p hp g V s = s := by
  refine Sheaf.eq_of_locally_eq₂ F (homOfLE hNV) (homOfLE hN'V) hV _ _ ?_ ?_
  · rw [translate_apply, ← NatTrans.naturality_apply, Presheaf.pushforward_obj_map, ← hsN]
    refine congrArg ((e.iso g).hom.app (op N)) ?_
    rw [← ConcreteCategory.comp_apply (F.obj.map (eqToHom _)), ← F.obj.map_comp,
      ← ConcreteCategory.comp_apply (F.obj.map (homOfLE hNV).op), ← F.obj.map_comp]
    exact congrArg (F.obj.map · s) (Subsingleton.elim _ _)
  · rw [hsN']
    exact e.map_translate_eq_zero p hp g hN'V hN'V hgN' s hsN'

/-- The germ at a point `y` of an invariant section is fixed by the action on the stalk at `y` of
every element of the stabilizer of `y`. -/
theorem stalkAction_germ_of_mem_invariantSubmodule {g : K} {y : Y} (hg : ρ g y = y)
    {V : Opens Y'} (hy : y ∈ (Opens.map p).obj V) {s : F.obj.obj (op ((Opens.map p).obj V))}
    (hs : s ∈ e.invariantSubmodule p hp V) :
    e.stalkAction hg (F.presheaf.germ _ y hy s) = F.presheaf.germ _ y hy s := by
  have hy' : y ∈ (Opens.map (actionHom ρ g)).obj ((Opens.map p).obj V) := by
    simpa [hg] using hy
  calc e.stalkAction hg (F.presheaf.germ _ y hy s)
      = e.stalkAction hg (F.presheaf.germ _ y hy'
          (F.obj.map (eqToHom (congrArg op (map_actionHom_obj_map_obj p hp g V).symm)) s)) :=
        congrArg _ (Presheaf.germ_res_apply' _ _ _ hy' s).symm
    _ = F.presheaf.germ _ y hy (e.translate p hp g V s) := by
        rw [← ConcreteCategory.comp_apply, germ_stalkAction, ConcreteCategory.comp_apply,
          translate_apply]
    _ = F.presheaf.germ _ y hy s := by rw [(e.mem_invariantSubmodule_iff p hp V s).1 hs g]

/-- If the germ at `y` of an invariant section spans the stalk at `y`, then every element of the
stabilizer of `y` acts by the identity on that stalk. -/
theorem stalkAction_eq_id_of_span_germ_eq_top {g : K} {y : Y} (hg : ρ g y = y)
    {V : Opens Y'} (hy : y ∈ (Opens.map p).obj V) {s : F.obj.obj (op ((Opens.map p).obj V))}
    (hs : s ∈ e.invariantSubmodule p hp V) (hspan : (k ∙ F.presheaf.germ _ y hy s) = ⊤) :
    e.stalkAction hg = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext_on hspan ?_)
  rintro _ rfl
  rw [ModuleCat.hom_id, LinearMap.id_apply]
  exact e.stalkAction_germ_of_mem_invariantSubmodule p hp hg hy hs

/-- Let `K` be finite and `y` a point of `p⁻¹ V`. A section `s` of `F` over `p⁻¹ V` that the
stabilizer of `y` fixes, and whose translates by the elements outside the stabilizer have germ
zero at `y`, has the germ at `y` of an invariant section over `V`: the relative norm of `s` over
the stabilizer (`Representation.relNorm` for `translateRep`), the sum of the translates of `s` by
representatives of its left cosets. -/
theorem exists_mem_invariantSubmodule_germ_eq_germ [Finite K] {V : Opens Y'} {y : Y}
    (hy : y ∈ (Opens.map p).obj V) (s : F.obj.obj (op ((Opens.map p).obj V)))
    (hfix : ∀ g, ρ g y = y → e.translate p hp g V s = s)
    (hzero : ∀ g, ρ g y ≠ y → F.presheaf.germ _ y hy (e.translate p hp g V s) = 0) :
    ∃ t ∈ e.invariantSubmodule p hp V, F.presheaf.germ _ y hy t = F.presheaf.germ _ y hy s := by
  classical
  let _ : MulAction K Y := MulAction.compHom Y ρ
  obtain ⟨H, hH⟩ : ∃ H : Subgroup K, ∀ g, g ∈ H ↔ ρ g y = y :=
    ⟨MulAction.stabilizer K y, fun _ ↦ Iff.rfl⟩
  have : Finite (K ⧸ H) := Finite.of_surjective _ QuotientGroup.mk_surjective
  have := Fintype.ofFinite (K ⧸ H)
  have hs (h : H) : e.translateRep p hp V h s = s := by
    rw [translateRep_apply]
    exact hfix h ((hH h).1 h.property)
  -- the relative norm of `s` over the stabilizer
  refine ⟨Representation.relNorm (e.translateRep p hp V) H s,
    (e.mem_invariantSubmodule_iff p hp V _).2 fun g ↦ ?_, ?_⟩
  · rw [← translateRep_apply]
    exact Representation.relNorm_apply_eq_self _ hs g
  -- near `y`, only the coset of the stabilizer contributes
  have hy' (c : K ⧸ H) : F.presheaf.germ _ y hy (e.translate p hp c.out V s) =
      if c = ((1 : K) : K ⧸ H) then F.presheaf.germ _ y hy s else 0 := by
    by_cases hc : c = ((1 : K) : K ⧸ H)
    · rw [ite_eq_left hc, ← translateRep_apply,
        Representation.apply_eq_apply_of_quotientGroup_mk_eq _ hs
          ((QuotientGroup.out_eq' c).trans hc), translateRep_apply, translate_one,
        LinearMap.id_apply]
    · rw [ite_eq_right hc]
      refine hzero _ fun hg ↦ hc ?_
      rw [← QuotientGroup.out_eq' c, QuotientGroup.eq, mul_one, inv_mem_iff, hH]
      exact hg
  rw [Representation.relNorm_apply, map_sum]
  simp only [translateRep_apply, hy']
  simp

/-- Let `K` be finite, `Y` Hausdorff, and `p` an open map whose fibres are the `K`-orbits. An
element `x` of the stalk of `F` at a point `y` that the action of every element of the stabilizer
of `y` fixes is the germ at `y` of an invariant section: a section of `F` over `p⁻¹ V`, for an
open neighbourhood `V` of `p y`, that lies in `invariantSubmodule`. -/
theorem exists_mem_invariantSubmodule_germ_eq_of_stalkAction [Finite K] [T2Space Y]
    (hopen : IsOpenMap p) (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) {y : Y}
    (x : F.presheaf.stalk y) (hx : ∀ {g : K} (hg : ρ g y = y), e.stalkAction hg x = x) :
    ∃ (V : Opens Y') (hy : p y ∈ V) (t : F.obj.obj (op ((Opens.map p).obj V))),
      t ∈ e.invariantSubmodule p hp V ∧ F.presheaf.germ _ y (Opens.mem_map.2 hy) t = x := by
  classical
  obtain ⟨U, hyU, s, rfl⟩ := F.presheaf.exists_germ_eq x
  -- near `y`, every element of the stabilizer fixes `s`
  choose A hyA hA using fun st : {g : K // ρ g y = y} ↦
    e.exists_iso_hom_app_map_eq_map_of_stalkAction_germ_eq st.property hyU s (hx st.property)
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
  -- the stabilizer of `y` fixes `s'`: it fixes `s` on `N`, and preserves `N'`, where `s'` vanishes
  have hfix (g : K) (hg : ρ g y = y) : e.translate p hp g V s' = s' := by
    have hgN : (Opens.map (actionHom ρ g)).obj N ≤ N := fun z hz ↦ by
      -- `hz` says `ρ g z ∈ N₀`, which is `g • z ∈ N₀` for the action through `ρ`
      have hz' : g • z ∈ g • N₀ := by
        rw [hN₀.smul_eq g hg]
        exact hz
      exact Set.smul_mem_smul_set_iff.1 hz'
    have hgN' : (Opens.map (actionHom ρ g)).obj N' ≤ N' := fun z hz ↦ by
      obtain ⟨g', hg', hgz⟩ := hmemN'.1 hz
      refine hmemN'.2 ⟨g' * g, ?_, ?_⟩
      · rwa [map_mul, Homeomorph.mul_apply, hg]
      · rwa [map_mul, Homeomorph.mul_apply]
    refine e.translate_eq_self_of_le_sup p hp g hNW hN'W hW hgN hgN' s' ?_ hs'N'
    rw [hs'N, ← ConcreteCategory.comp_apply (F.obj.map (homOfLE hNU).op), ← F.obj.map_comp]
    -- the composite of the inclusions `ρ(g)⁻¹ N ⊆ N ⊆ U` is the inclusion `ρ(g)⁻¹ N ⊆ U`
    exact hA ⟨g, hg⟩ N hNU (hgN.trans hNU) (hNA _)
  -- an element outside the stabilizer carries `N` into `N'`, where `s'` vanishes
  obtain ⟨t, ht, hgt⟩ := e.exists_mem_invariantSubmodule_germ_eq_germ p hp hyW s' hfix
    fun g hg ↦ e.germ_translate_eq_zero p hp g hyN hNW hN'W (fun z hz ↦ hmemN'.2 ⟨g, hg, hz⟩) s'
      hs'N'
  refine ⟨V, hyV, t, ht, hgt.trans ?_⟩
  rw [← Presheaf.germ_res_apply F.presheaf (homOfLE hNW) y hyN, hs'N, Presheaf.germ_res_apply]

/-- Let `K` be finite, `Y` Hausdorff, and `p` an open map whose fibres are the `K`-orbits. At a
point `y` whose stabilizer acts by the identity on the stalk of `F` at `y`, every element of that
stalk is the germ at `y` of an invariant section: a section of `F` over `p⁻¹ V`, for an open
neighbourhood `V` of `p y`, that lies in `invariantSubmodule`. -/
theorem exists_mem_invariantSubmodule_germ_eq [Finite K] [T2Space Y] (hopen : IsOpenMap p)
    (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) {y : Y}
    (hstab : ∀ {g : K} (hg : ρ g y = y), e.stalkAction hg = 𝟙 _) (x : F.presheaf.stalk y) :
    ∃ (V : Opens Y') (hy : p y ∈ V) (t : F.obj.obj (op ((Opens.map p).obj V))),
      t ∈ e.invariantSubmodule p hp V ∧ F.presheaf.germ _ y (Opens.mem_map.2 hy) t = x :=
  e.exists_mem_invariantSubmodule_germ_eq_of_stalkAction p hp hopen horb x fun hg ↦ by
    rw [hstab hg, ConcreteCategory.id_apply]

end EquivariantStructure

end SymplecticGeometry

end
