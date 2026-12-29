/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationFootprintSection
public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Generator
import SymplecticGeometry.GroupTheory.GroupAction.Hom
import SymplecticGeometry.Topology.Sheaves.Stalks

/-!
# Trivializing the virtual orientation sheaf by compatible chart sections

Let `𝒜` be an implicit atlas with boundary on `X` and `k` a commutative ring. Suppose given, for
every finite `I`, a global section `t I` of the chart orientation sheaf
`𝓛_I = chartOrientationSheaf 𝒜 k I` on the footprint `V_I`, such that

* `t I` freely generates every stalk of `𝓛_I`, and
* the family is compatible: for `I ⊆ J`, `chartOrientationSheafIso 𝒜 k h` sends the restriction of
  `t I` to `V_I ∩ V_J` to the restriction of `t J`.

Then the virtual orientation sheaf `𝔬_X = virtualOrientationSheaf 𝒜 k` is isomorphic to the
constant sheaf with value `k`. The sections of `𝔬_X` over the footprints attached to the `t I`
(`virtualOrientationSheafFootprintSection`) agree on overlaps
(`map_virtualOrientationSheafFootprintSection_inf_eq`) and freely generate the stalks, since the
projection `virtualOrientationSheafπ 𝒜 k I` is an isomorphism on stalks at the points of `V_I`; so
they glue to a trivialization (`TopCat.Sheaf.constantSheafIsoOfIsCompatible`).

When `t I` comes from a `Γ_I`-invariant section over the regular zero set `Z_I` whose germs span
the stalks there, `bijective_smul_germ_chartOrientationSheaf` shows that it freely generates the
stalks of `𝓛_I`.

## Main declarations

All in the namespace `TauCeti.ImplicitAtlasWithBoundary`:

* `iSup_footprintOpens`: the footprints, as opens of `X`, cover `X`.
* `bijective_smul_germ_virtualOrientationSheafFootprintSection`: if `t` freely generates the
  stalks of `𝓛_I`, the section of `𝔬_X` over `V_I` attached to `t` freely generates the stalks of
  `𝔬_X` at the points of `V_I`.
* `virtualOrientationSheafIsoOfChartSection`: the isomorphism of the constant sheaf `k` with `𝔬_X`
  given by a compatible family of generating chart sections.
* `virtualOrientationSheafIsoOfChartSection_hom_hom_app_toSheafify_app`: over an open `W ⊆ V_I`,
  it sends the constant `c` to `c` times the restriction of the section attached to `t I`.
* `virtualOrientationSheafπ_hom_app_virtualOrientationSheafIsoOfChartSection_hom_hom_app`: over an
  open `W ⊆ V_I`, the `I`-th component of the image of the constant `c` is `c • t I`, restricted
  to the preimage of `W`.

Neither local orientability nor the invertibility of the orders of the groups `Γ_α` is used.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the virtual orientation sheaf), and the proof of Theorem 9.2.10 (compatible orientations of
  the charts trivialize the virtual orientation sheaf).
-/

public section

open CategoryTheory Opposite TopCat TopologicalSpace

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- The footprints `V_I`, as opens of `X`, cover `X`. -/
theorem iSup_footprintOpens :
    ⨆ I, (⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩ : Opens (TopCat.of X)) = ⊤ :=
  SetLike.coe_injective <| by simpa using 𝒜.iUnion_footprint

variable (k : Type w) [CommRing k]

/-- Let `t` be a global section of the chart orientation sheaf `chartOrientationSheaf 𝒜 k I` that
freely generates each of its stalks. Then the section of the virtual orientation sheaf over `V_I`
attached to `t` (`virtualOrientationSheafFootprintSection`) freely generates the stalk of the
virtual orientation sheaf at every point `x` of `V_I`: `c ↦ c • germ x` is a bijection from `k`
onto that stalk. -/
theorem bijective_smul_germ_virtualOrientationSheafFootprintSection (I : Finset A)
    (t : ToType ((𝒜.chartOrientationSheaf k I).obj.obj (op ⊤)))
    (ht : ∀ y : TopCat.of (𝒜.footprint I), Function.Bijective fun c : k ↦
      c • (𝒜.chartOrientationSheaf k I).presheaf.germ ⊤ y trivial t)
    {x : X} (hx : x ∈ 𝒜.footprint I) :
    Function.Bijective fun c : k ↦ c • (𝒜.virtualOrientationSheaf k).presheaf.germ
      (⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩ : Opens (TopCat.of X)) x hx
      (𝒜.virtualOrientationSheafFootprintSection k I t) := by
  have := 𝒜.isIso_stalkFunctor_map_virtualOrientationSheafπ k I hx
  rw [← (ConcreteCategory.bijective_of_isIso ((Presheaf.stalkFunctor (ModuleCat.{w} k) x).map
      (𝒜.virtualOrientationSheafπ k I).hom)).bijective_smul_map_iff,
    stalkFunctor_map_virtualOrientationSheafπ_germ_virtualOrientationSheafFootprintSection]
  -- the stalk of the pushforward along the open embedding `V_I → X` is that of `𝓛_I`
  -- (`TopCat.Presheaf.stalkPushforwardIso`), with the germ of a section over `V_I` going to the
  -- germ of the same section over the preimage of `V_I`, which is that of `t`
  let e := Presheaf.stalkPushforwardIso (f := ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))
    Topology.IsInducing.subtypeVal (𝒜.chartOrientationSheaf k I).presheaf ⟨x, hx⟩
  refine ((ConcreteCategory.bijective_of_isIso e.hom).bijective_smul_map_iff _).1 ?_
  refine (congrArg (fun m ↦ Function.Bijective fun c : k ↦ c • m)
    ((Presheaf.germ_stalkPushforwardIso_hom_apply _ _ _ _ hx _).trans
      (Presheaf.germ_res_apply _ (homOfLE le_top) _ _ t))).mpr (ht ⟨x, hx⟩)

section Trivialization

variable (t : ∀ I, ToType ((𝒜.chartOrientationSheaf k I).obj.obj (op ⊤)))
  (ht : ∀ ⦃I J : Finset A⦄ (h : I ⊆ J), (𝒜.chartOrientationSheafIso k h).hom.hom.app (op ⊤)
      (eqToHom ((𝒜.footprintInter I J).sheafRestrict_obj_obj_obj'
          (𝒜.chartOrientationSheaf k I) ⊤).symm
        ((𝒜.chartOrientationSheaf k I).obj.map (homOfLE le_top).op (t I))) =
    eqToHom (Sheaf.pushforward_obj_obj_obj (𝒜.footprintInterIso I J).hom
        ((𝒜.footprintInter J I).sheafRestrict.obj (𝒜.chartOrientationSheaf k J)) ⊤).symm
      (eqToHom ((𝒜.footprintInter J I).sheafRestrict_obj_obj_obj'
          (𝒜.chartOrientationSheaf k J) _).symm
        ((𝒜.chartOrientationSheaf k J).obj.map (homOfLE le_top).op (t J))))
  (hgen : ∀ I (y : TopCat.of (𝒜.footprint I)), Function.Bijective fun c : k ↦
    c • (𝒜.chartOrientationSheaf k I).presheaf.germ ⊤ y trivial (t I))

/-- **The trivialization of the virtual orientation sheaf by compatible chart sections.** Let
`t I` be a global section of `chartOrientationSheaf 𝒜 k I` for every finite `I`, which freely
generates every stalk, such that for every `h : I ⊆ J` the isomorphism `chartOrientationSheafIso h`
sends the restriction of `t I` to `footprintInter I J` to the restriction of `t J` to
`footprintInter J I`. Then the constant sheaf with value `k` on `X` is isomorphic to the virtual
orientation sheaf. Over an open `W ⊆ V_I`, the isomorphism sends the constant `c` to `c` times the
restriction to `W` of the section over `V_I` attached to `t I`
(`virtualOrientationSheafIsoOfChartSection_hom_hom_app_toSheafify_app`), whose image under
`virtualOrientationSheafπ 𝒜 k I` is `c • t I`, restricted to the preimage of `W`
(`virtualOrientationSheafπ_hom_app_virtualOrientationSheafIsoOfChartSection_hom_hom_app`). -/
noncomputable def virtualOrientationSheafIsoOfChartSection :
    (constantSheaf (Opens.grothendieckTopology (TopCat.of X)) (ModuleCat.{w} k)).obj
        (ModuleCat.of k k) ≅ 𝒜.virtualOrientationSheaf k :=
  Sheaf.constantSheafIsoOfIsCompatible 𝒜.iSup_footprintOpens
    (s := fun I ↦ 𝒜.virtualOrientationSheafFootprintSection k I (t I))
    (fun I J ↦ 𝒜.map_virtualOrientationSheafFootprintSection_inf_eq k t ht I J)
    (fun I _ hx ↦
      𝒜.bijective_smul_germ_virtualOrientationSheafFootprintSection k I (t I) (hgen I) hx)

/-- Over an open `W` of `X` inside the footprint `V_I`, the trivialization
`virtualOrientationSheafIsoOfChartSection` sends the class of `c : k` to `c` times the restriction
to `W` of the section of the virtual orientation sheaf over `V_I` attached to `t I`
(`virtualOrientationSheafFootprintSection`). -/
theorem virtualOrientationSheafIsoOfChartSection_hom_hom_app_toSheafify_app (I : Finset A)
    (W : Opens (TopCat.of X)) (hW : (W : Set X) ⊆ 𝒜.footprint I) (c : k) :
    (𝒜.virtualOrientationSheafIsoOfChartSection k t ht hgen).hom.hom.app (op W)
        ((toSheafify (Opens.grothendieckTopology (TopCat.of X))
          ((Functor.const _).obj (ModuleCat.of k k))).app (op W) c) =
      c • (𝒜.virtualOrientationSheaf k).obj.map
        (homOfLE hW : W ⟶ ⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩).op
        (𝒜.virtualOrientationSheafFootprintSection k I (t I)) :=
  Sheaf.constantSheafIsoOfIsCompatible_hom_hom_app_toSheafify_app _ _ _ (homOfLE hW).le c

/-- Over an open `W` of `X` inside the footprint `V_I`, the projection
`virtualOrientationSheafπ 𝒜 k I` sends the image of the class of `c : k` under the trivialization
`virtualOrientationSheafIsoOfChartSection` to `c • t I`, restricted to the preimage of `W` in
`V_I`. -/
theorem virtualOrientationSheafπ_hom_app_virtualOrientationSheafIsoOfChartSection_hom_hom_app
    (I : Finset A) (W : Opens (TopCat.of X)) (hW : (W : Set X) ⊆ 𝒜.footprint I) (c : k) :
    (𝒜.virtualOrientationSheafπ k I).hom.app (op W)
        ((𝒜.virtualOrientationSheafIsoOfChartSection k t ht hgen).hom.hom.app (op W)
          ((toSheafify (Opens.grothendieckTopology (TopCat.of X))
            ((Functor.const _).obj (ModuleCat.of k k))).app (op W) c)) =
      c • (𝒜.chartOrientationSheaf k I).obj.map (homOfLE le_top).op (t I) := by
  rw [virtualOrientationSheafIsoOfChartSection_hom_hom_app_toSheafify_app _ _ _ _ _ I W hW,
    map_smul]
  exact congrArg (c • ·)
    (𝒜.virtualOrientationSheafπ_hom_app_map_virtualOrientationSheafFootprintSection k I (t I) W hW)

end Trivialization

end TauCeti.ImplicitAtlasWithBoundary

end
