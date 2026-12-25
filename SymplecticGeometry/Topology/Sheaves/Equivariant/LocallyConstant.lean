/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant.Stalk
import SymplecticGeometry.GroupTheory.GroupAction.Hom
import SymplecticGeometry.Topology.Sheaves.Equivariant.PullbackInvariantPushforward
public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Generator
import SymplecticGeometry.Topology.Sheaves.Equivariant.InvariantGerm

/-!
# Local constancy of the sheaf of invariant sections

Let a finite group `K` act on a Hausdorff space `Y` by homeomorphisms, through
`ρ : K →* (Y ≃ₜ Y)`, let `p : Y → Y'` be a continuous, open and surjective map with
`p ∘ ρ g = p` whose fibres are the `K`-orbits, and let `F` be a `K`-equivariant sheaf of modules
over a ring `k` on `Y`, such that the stabilizer of each point acts by the identity on the stalk
of `F` there (`EquivariantStructure.stalkAction`). If `F` is locally constant with value `k`, so
is its sheaf of invariant sections `(p_* F)^K` (`EquivariantStructure.invariantPushforward`) on
`Y'`.

The proof uses the description of locally constant sheaves with value `k` by local sections that
freely generate the stalks
(`TopCat.Sheaf.isLocallyConstantIn_iff_forall_exists_bijective_smul_germ`).
Near a point `y` of `Y`, take such a section `s` of `F`. Its germ at `y` is the germ of an
invariant section `t` over the preimage of an open neighbourhood of `p y`
(`EquivariantStructure.exists_mem_invariantSubmodule_germ_eq`), so `s` and `t` agree on an open
neighbourhood `N` of `y`, where `t` then generates the stalks of `F`. Read as a section of
`(p_* F)^K`, restricted to the open set `p '' N`, `t` generates its stalks, since the stalk of
`(p_* F)^K` at `p z` is that of `F` at `z`, the germ of `t` going to the germ of `t`
(`stalkFunctor_map_fromPullbackInvariantPushforward_stalkPullbackIso_hom_germ`).
Nothing is asked of the order of `K` in `k`.

The map `p` must be onto: otherwise, for the inclusion of `(0, 1)` in `ℝ` and the trivial group,
the stalks of `(p_* F)^K` are zero at the negative numbers and `k` at `0`.

## Main results

* `SymplecticGeometry.EquivariantStructure.isLocallyConstantIn_invariantPushforward`: the sheaf
  of invariant sections of a locally constant sheaf with value `k` is locally constant with
  value `k`.
* `SymplecticGeometry.EquivariantStructure.bijective_smul_germ_invariantPushforward_iff`: a germ
  of an invariant section freely generates the stalk of the sheaf of invariant sections at `p z`
  exactly when, as a germ of `F`, it freely generates the stalk of `F` at `z`.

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

/-- Let `K` be finite, `Y` Hausdorff, and `p` an open map whose fibres are the `K`-orbits, and
let the stabilizer of every point act by the identity on the stalk of `F` there. For an invariant
section `t` over `V` and a point `z` of `p⁻¹ V`, the germ of `t` at `p z`, as a section of the
sheaf of invariant sections, freely generates its stalk exactly when the germ of `t` at `z`, as a
section of `F` over `p⁻¹ V`, freely generates the stalk of `F`. -/
theorem bijective_smul_germ_invariantPushforward_iff [Finite K] [T2Space Y] (hopen : IsOpenMap p)
    (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z)
    (hstab : ∀ {g : K} {y : Y} (hg : ρ g y = y), e.stalkAction hg = 𝟙 _) (V : Opens Y') (z : Y)
    (hz : p z ∈ V) (t : (e.invariantPushforward p hp).obj.obj (op V)) :
    Function.Bijective (fun c : k ↦ c • (e.invariantPushforward p hp).presheaf.germ V (p z) hz t) ↔
      Function.Bijective fun c : k ↦ c • F.presheaf.germ ((Opens.map p).obj V) z
        (Opens.mem_map.2 hz)
        (e.invariantPushforwardObjEquiv p hp V t : F.obj.obj (op ((Opens.map p).obj V))) := by
  have hbij : Function.Bijective
      ((Presheaf.stalkFunctor _ z).map (e.fromPullbackInvariantPushforward p hp).hom) :=
    ⟨e.stalkFunctor_map_fromPullbackInvariantPushforward_injective p hp hopen horb z,
      e.stalkFunctor_map_fromPullbackInvariantPushforward_surjective p hp hopen horb hstab⟩
  rw [← (ConcreteCategory.bijective_of_isIso
      (Sheaf.stalkPullbackIso (ModuleCat k) p (e.invariantPushforward p hp) z).hom
      ).bijective_smul_map_iff,
    ← hbij.bijective_smul_map_iff,
    stalkFunctor_map_fromPullbackInvariantPushforward_stalkPullbackIso_hom_germ]

/-- **The sheaf of invariant sections of a locally constant sheaf is locally constant.** Let `K`
be finite, `Y` Hausdorff, and `p` a continuous, open and surjective map with `p ∘ ρ g = p` whose
fibres are the `K`-orbits, and let the stabilizer of every point act by the identity on the stalk
of `F` there. If `F` is locally constant with value `k`, then so is the sheaf
`e.invariantPushforward p hp` of `K`-invariant sections of `p_* F` on `Y'`. -/
theorem isLocallyConstantIn_invariantPushforward [Finite K] [T2Space Y] (hopen : IsOpenMap p)
    (hsurj : Function.Surjective p) (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z)
    (hstab : ∀ {g : K} {y : Y} (hg : ρ g y = y), e.stalkAction hg = 𝟙 _)
    (hF : F.IsLocallyConstantIn (Opens.grothendieckTopology Y)
      (ObjectProperty.singleton (ModuleCat.of k k)).isoClosure) :
    (e.invariantPushforward p hp).IsLocallyConstantIn (Opens.grothendieckTopology Y')
      (ObjectProperty.singleton (ModuleCat.of k k)).isoClosure := by
  rw [Sheaf.isLocallyConstantIn_iff_forall_exists_bijective_smul_germ] at hF ⊢
  intro y'
  obtain ⟨y, rfl⟩ := hsurj y'
  -- a section `s` of `F` near `y` that generates the stalks, and an invariant `t` with its germ
  obtain ⟨U, hyU, s, hs⟩ := hF y
  obtain ⟨V, hyV, t, ht, hts⟩ :=
    e.exists_mem_invariantSubmodule_germ_eq p hp hopen horb hstab (F.presheaf.germ U y hyU s)
  obtain ⟨N, hyN, iU, iV, hN⟩ := F.presheaf.germ_eq y hyU (Opens.mem_map.2 hyV) s t hts.symm
  -- on `N`, `t` agrees with `s`, so generates the stalks of `F`
  have hgen (z : Y) (hz : z ∈ N) : Function.Bijective
      fun c : k ↦ c • F.presheaf.germ ((Opens.map p).obj V) z (iV.le hz) t := by
    rw [← Presheaf.germ_res_apply F.presheaf iV z hz, ← hN, Presheaf.germ_res_apply]
    exact hs z (iU.le hz)
  let W : Opens Y' := ⟨p '' N, hopen _ N.isOpen⟩
  have hWV : W ≤ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact iV.le hz
  refine ⟨W, ⟨y, hyN, rfl⟩, (e.invariantPushforward p hp).presheaf.map (homOfLE hWV).op
    ((e.invariantPushforwardObjEquiv p hp V).symm ⟨t, ht⟩), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  -- a `have` and not a direct rewrite: the section is not syntactically one of `.presheaf`, so
  -- `rw [Presheaf.germ_res_apply]` does not find it
  have hres := Presheaf.germ_res_apply (e.invariantPushforward p hp).presheaf (homOfLE hWV) (p z)
    ⟨z, hz, rfl⟩ ((e.invariantPushforwardObjEquiv p hp V).symm ⟨t, ht⟩)
  rw [hres, e.bijective_smul_germ_invariantPushforward_iff p hp hopen horb hstab,
    LinearEquiv.apply_symm_apply]
  exact hgen z hz

end EquivariantStructure

end SymplecticGeometry

end
