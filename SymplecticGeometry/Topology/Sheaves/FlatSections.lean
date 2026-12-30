/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.LocalPredicate
public import TauCeti.AlgebraicTopology.LocalCoefficient
import SymplecticGeometry.AlgebraicTopology.LocalCoefficient.Transport
import SymplecticGeometry.CategoryTheory.Sites.Sheaf
public import Mathlib.Topology.Sheaves.Stalks
public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Basic
public import TauCeti.Topology.Homotopy.Path
import SymplecticGeometry.Topology.Homeomorph.HomeomorphImage
public import Mathlib.Topology.Connected.LocallyPathConnected
public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Module.Basic
public import SymplecticGeometry.Topology.ContinuousMap.Basic
-- Public, so that files importing this one have `FundamentalGroupoid.map_obj` and the lemmas on
-- the operations of the fibres of a pullback in `simp`, which the value lemmas of flat sections of
-- a pullback need (see the implementation notes).
public import SymplecticGeometry.AlgebraicTopology.FundamentalGroupoid.Basic
public import SymplecticGeometry.AlgebraicTopology.LocalCoefficient.Pullback
import SymplecticGeometry.Topology.LocallyConstant.Joined
import SymplecticGeometry.Topology.Path
import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.On
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Corners.Basic

/-!
# The sheaf of flat sections of a local system

Let `L` be a local coefficient system of `k`-modules on a space `Y`, a functor from the
fundamental groupoid of `Y` to `k`-modules (Tau Ceti's `TauCeti.LocalCoefficientSystem`). A flat
section of `L` over a subset `U ⊆ Y` is a family `s x ∈ L(x)`, `x ∈ U`, such that transport along
every path `γ` in `U` sends `s (γ 0)` to `s (γ 1)`. Flat sections over the open subsets of `Y`
form a sheaf of `k`-modules. On a locally path-connected space, these are the locally constant
sections of `L`. Elsewhere they need not be: on the rationals every path is constant, so every
family is flat.

Flatness is a local condition: a family that is flat on each open set of a cover of `U` is flat
on `U`. The proof follows a path `γ` in `U`: the set of times `t` at which transport along the
part of `γ` before `t` gives the value of the family at `γ t` is open and closed in the unit
interval, since near each time the path stays in one open set of the cover, and it contains `0`
(`TauCeti.LocalCoefficientSystem.transport_subpath_eq_of_eventually`).

A morphism of local systems acts on flat sections pointwise, which makes the sheaf of flat
sections a functor from local systems to sheaves. Over a subset `U`, a flat section is the same as
what Tau Ceti calls a flat section of the pullback of `L` to `U` with values in `k`: a morphism
from a constant system on `U` to the pullback of `L` is a linear map from its fibre to the flat
sections of `L` over `U` (`TauCeti.LocalCoefficientSystem.constHomEquivFlatSubmodule`).

On a path-connected set, a flat section is determined by its value at one point. When in addition
any two paths in the set with the same ends are homotopic in `Y`, every vector of a fibre extends
to a flat section over the set, by transport along paths in it. On a locally path-connected space
that is semilocally simply connected at `y` (Tau Ceti's `SemilocallySimplyConnectedAt`), `y` has an
open neighbourhood of this kind, and the stalk at `y` of the sheaf of flat sections is the fibre of
`L` at `y`, by evaluation of germs. The evaluation of germs and the outline of the proof that it
is an isomorphism, by an explicit inverse checked on germs, follow Tau Ceti's
`TopCat.locallyConstantStalkEval` and `TopCat.locallyConstantRingCatStalkIso`, in
`TauCeti/Topology/Sheaves/LocallyConstant/Stalks.lean`, for locally constant sheaves.

Without semilocal simple connectedness this fails. On the Hawaiian earring, which is locally
path-connected, take the rank-one system over `ℚ` on which each circle acts by `-1`. It exists:
the retractions onto the circles map the fundamental group to the group of sequences of signs, and
a homomorphism from that group to `±1` can be chosen that sends each sequence with a single `-1`
to `-1`. Every neighbourhood of the wedge point contains a whole circle, so every flat section near
the wedge point vanishes at it, and the stalk there is zero.

The stalk is defined only for local systems of modules in the universe of the space, as Mathlib's
stalks require.

Flat sections pull back along a continuous map `f : X ⟶ Y`: a flat section `s` of `L` over `U`
gives the flat section `x ↦ s (f x)` of the pullback of `L` along `f` (Tau Ceti's
`TauCeti.LocalCoefficientSystem.pullback`) over `f ⁻¹' U`. This is a morphism from the sheaf of
flat sections of `L` to the pushforward along `f` of that of the pullback. Along an embedding the
map from flat sections over `f '' V` to those over `V` is bijective: a flat section over `V` is
carried to `f '' V` by the homeomorphism `V ≃ₜ f '' V`. So for an open embedding, such as the
inclusion of an open subset, the presheaf of flat sections of the pullback is the restriction of
that of `L`.

For the constant system with fibre `M`, transport is the identity, so a flat section over `U` is
a function `U → M` that takes the same value at the two ends of each path in `U`. A locally
constant function has this property on any subset, which gives a morphism from the sheaf of
locally constant `M`-valued functions to the sheaf of flat sections. When `Y` is locally
path-connected, so is each open subset, and path components of an open subset are open there:
the flat sections are then exactly the locally constant functions, and the morphism is an
isomorphism, natural in `M`.

## Main definitions

* `TauCeti.LocalCoefficientSystem.flatSubmodule L U`: the flat sections of `L` over a subset `U`.
* `TauCeti.LocalCoefficientSystem.flatLocalPredicate L`: flatness, as a local predicate.
* `TauCeti.LocalCoefficientSystem.flatSectionsSheaf L`: the sheaf of `k`-modules of flat sections.
* `TauCeti.LocalCoefficientSystem.flatSectionsMap η`: the morphism of sheaves given by a morphism
  of local systems, and `TauCeti.LocalCoefficientSystem.flatSectionsFunctor k Y`, the functor.
* `TauCeti.LocalCoefficientSystem.flatSectionsStalkToFiber L y`: evaluation of germs at `y`.
* `TauCeti.LocalCoefficientSystem.flatSectionsStalkIso`: on a locally path-connected space that is
  semilocally simply connected at `y`, the stalk at `y` of the sheaf of flat sections is the fibre
  of `L` at `y`.
* `TauCeti.LocalCoefficientSystem.flatSectionsPullbackMap L f`: the comparison morphism from the
  sheaf of flat sections of `L` to the pushforward along `f` of that of the pullback of `L`.
* `TauCeti.LocalCoefficientSystem.flatSectionsRestrictMap L f hf`: for `f : X ⟶ Y` that takes
  `K` into `K'`, the morphism that pulls a flat section of `L|K'` back along the restriction
  `K → K'` of `f` to a flat section of the restriction to `K` of the pullback of `L` along `f`.
* `TauCeti.LocalCoefficientSystem.flatSubmodulePullbackEquiv`: along an embedding `f`, the flat
  sections of `L` over `f '' V` are those of the pullback over `V`.
* `TauCeti.LocalCoefficientSystem.flatSectionsPullbackIso L hf`: along an open embedding, the
  restriction of the presheaf of flat sections of `L` is that of the pullback.
* `TauCeti.LocalCoefficientSystem.locallyConstantToFlatSections Y M`: locally constant functions as
  flat sections of the constant system with fibre `M`, on any space.
* `TauCeti.LocalCoefficientSystem.flatSectionsConstantIso Y M`: on a locally path-connected `Y`,
  the flat sections of the constant system with fibre `M` are the locally constant functions, and
  `TauCeti.LocalCoefficientSystem.flatSectionsConstantNatIso k Y`, the same naturally in `M`.

## Main results

* `TauCeti.LocalCoefficientSystem.isSheaf_flatSectionsPresheaf`: flat sections glue.
* `TauCeti.LocalCoefficientSystem.constHomEquivFlatSubmodule`: morphisms from a constant system
  to the pullback of `L` to `U` are linear maps to the flat sections over `U`.
* `TauCeti.LocalCoefficientSystem.isIso_flatSectionsStalkToFiber`: evaluation of germs is an
  isomorphism, and `stalkFunctor_map_flatSectionsMap_comp_flatSectionsStalkToFiber`, its naturality
  in `L`.
* `TauCeti.LocalCoefficientSystem.bijective_flatSubmodulePullback`: along an embedding `f` that
  maps `V` onto `U`, pulling flat sections back from `U` to `V` is bijective.
* `TauCeti.LocalCoefficientSystem.flatSectionsPullbackMap_comp`: `flatSectionsPullbackMap` is
  compatible with composition, up to `TauCeti.LocalCoefficientSystem.pullbackCompIso`.
* `TauCeti.LocalCoefficientSystem.isIso_flatSectionsPullbackMap`: along a surjective embedding,
  `flatSectionsPullbackMap` is an isomorphism of sheaves.
* `TauCeti.LocalCoefficientSystem.mem_flatSubmodule_constantFunctor_iff`: flat sections of a
  constant system are the functions that are constant along paths.

## Implementation notes

The lemmas that give the values of flat sections of a pulled-back system, such as
`flatSubmodulePullback_apply`, are `@[simp↓]`: `simp` tries them before it visits the subterms of
their left-hand sides. Their left-hand sides mention the fibres `((pullback f).obj L).obj x` in
their types, and Tau Ceti's `pullback_obj_obj` rewrites these to `L.obj ((map f).obj x)` only where
they are not instance arguments, so that an ordinary `@[simp]` lemma no longer matches once `simp`
has visited the subterms. After the rewrite, `FundamentalGroupoid.map_obj` brings the fibre types
of the two sides to the same form, so `simp` closes an equation between such a value and a value
of a flat section of `L`. The same holds when `+`, `-` or `•` is applied to values on both
sides, and for an equation with `0`: these terms keep their instance on the fibre of the pullback,
which `simp` does not rewrite, and the `@[simp]` lemmas of
`SymplecticGeometry/AlgebraicTopology/LocalCoefficient/Pullback.lean`, such as
`pullback_obj_obj_zero` and `pullback_obj_obj_add`, replace it by that of the fibre of `L`.

The lemmas that give the values of flat sections of the constant system, such as
`coe_locallyConstantToFlatSubmodule_apply`, are `@[simp↓]` for the same reason: there Tau Ceti's
`constantFunctor_obj_obj` rewrites the fibres `((constantFunctor Y).obj M).obj x` to `M`. That
rewrite also stops Mathlib's `LinearEquiv.symm_apply_apply` and `LinearEquiv.apply_symm_apply`
from matching the round trips of `locallyConstantEquivFlatSubmodule`, so these have `@[simp↓]`
versions of their own, `locallyConstantEquivFlatSubmodule_symm_apply_apply` and
`locallyConstantEquivFlatSubmodule_apply_symm_apply`.

Three value lemmas have neither tag: `constHomEquivFlatSubmodule_apply_coe`,
`constHomEquivFlatSubmodule_symm_apply_app` and `flatSectionsRestrictMap_hom_app_apply_coe`. In
each, one side is well typed only once `constantFunctor`, `pullback` or a subtype is unfolded. So
after `simp` rewrites with the lemma, the equation that is left is not type-correct at instance
transparency, and `simp` cannot close it, although its two sides are syntactically equal.

Several tagged lemmas whose two sides have types that agree only up to unfolding, such as the
value lemma `flatSubmodulePullback_apply` and the `@[simp]` lemma `flatSectionsPresheaf_map_apply`,
are stated in the type of their right-hand side, by `Eq (α := …)`. After a rewrite, `simp` closes
the goal `a = a` that is left only when the equation has the type of `a` without unfolding plain
definitions such as `pullback`, `constantFunctor` or `flatSectionsPresheaf`; in the type of the
left-hand side, `simp only` would not prove such a lemma's own statement.

An equation between flat sections of the constant system needs more. `simp` also rewrites, by
`constantFunctor_obj_obj`, the type that `=` carries as its first argument, and afterwards the type
of `s` no longer agrees with that argument up to reducible unfolding; so `eq_self` does not apply,
and `simp` leaves even `s = s` open. The `@[simp↓]` lemma
`flatSubmodule_constantFunctor_eq_self_iff_true` closes `s = s` before that rewrite. For an equation
`e (e.symm s) = t`, with `e = locallyConstantEquivFlatSubmodule M U`, the `@[simp↓]` lemma
`locallyConstantEquivFlatSubmodule_apply_symm_apply_eq_iff` turns it into `s = t`, with the type of
`=` still in its original form, so that the former lemma can close it when `t` is `s`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 1.3, for semilocally simply
  connected spaces and transport over a neighbourhood in which paths with the same ends are
  homotopic, and Section 3.H, for local coefficient systems.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology
open scoped unitInterval

universe u v v' w

namespace TauCeti.LocalCoefficientSystem

variable {k : Type u} [Ring k] {Y : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, w} k Y)

section FlatSubmodule

variable (U : Set Y)

/-- The flat sections of a local system `L` over a subset `U`: the families `s x ∈ L(x)`,
`x ∈ U`, such that transport along every path `γ` in `U` sends `s (γ 0)` to `s (γ 1)`. -/
def flatSubmodule : Submodule k (∀ x : U, L.obj (FundamentalGroupoid.mk (x : Y))) where
  carrier := {s | ∀ (x y : U) (γ : Path x y),
    transport L (Path.Homotopic.Quotient.mk (γ.map continuous_subtypeVal)) (s x) = s y}
  add_mem' hs ht x y γ := by rw [Pi.add_apply, Pi.add_apply, map_add, hs x y γ, ht x y γ]
  zero_mem' x y γ := by simp
  smul_mem' c s hs x y γ := by rw [Pi.smul_apply, Pi.smul_apply, map_smul, hs x y γ]

variable {L U} in
/-- A family is a flat section over `U` when transport along each path in `U` sends its value at
the start of the path to its value at the end. -/
theorem mem_flatSubmodule_iff (s : ∀ x : U, L.obj (FundamentalGroupoid.mk (x : Y))) :
    s ∈ L.flatSubmodule U ↔ ∀ (x y : U) (γ : Path x y),
      transport L (Path.Homotopic.Quotient.mk (γ.map continuous_subtypeVal)) (s x) = s y :=
  Iff.rfl

variable {L U}

/-- A flat section is transported along a path in `U` to its value at the end of the path. -/
theorem transport_flatSubmodule (s : L.flatSubmodule U) {x y : U} (γ : Path x y) :
    transport L (Path.Homotopic.Quotient.mk (γ.map continuous_subtypeVal)) (s.val x) = s.val y :=
  s.property x y γ

/-- **Flatness is local.** A family over `U` is flat when each point of `U` has a neighbourhood
`V` such that transport along each path in `U` that stays in `V` sends the value of the family at
its start to its value at its end. -/
theorem mem_flatSubmodule_of_forall_nhds (s : ∀ x : U, L.obj (FundamentalGroupoid.mk (x : Y)))
    (hs : ∀ x : U, ∃ V ∈ 𝓝 (x : Y), ∀ (a b : U) (γ : Path a b), (∀ t, (γ t : Y) ∈ V) →
      transport L (Path.Homotopic.Quotient.mk (γ.map continuous_subtypeVal)) (s a) = s b) :
    s ∈ L.flatSubmodule U := by
  rintro x y ⟨⟨g, hg⟩, rfl, rfl⟩
  set γ : Path (g 0) (g 1) := ⟨⟨g, hg⟩, rfl, rfl⟩
  have key := transport_subpath_eq_of_eventually L (γ.map continuous_subtypeVal)
    (fun t ↦ s (g t)) (fun t₀ ↦ ?_) 1
  · -- The subpath from `0` to `1` is `γ`, cast along the equalities of its ends with themselves.
    rwa [Path.subpath_zero_one] at key
  obtain ⟨V, hV, hsV⟩ := hs (g t₀)
  -- Near `t₀`, the path stays in `V` between `t₀` and `t`.
  have hev : ∀ᶠ t in 𝓝 t₀, Set.uIcc t₀ t ⊆ g ⁻¹' {y | (y : Y) ∈ V} :=
    (tendsto_const_nhds.uIcc Filter.tendsto_id).eventually <|
      Filter.eventually_smallSets_subset.mpr <|
        (continuous_subtypeVal.comp hg).continuousAt.preimage_mem_nhds hV
  filter_upwards [hev] with t ht
  rw [← Path.map_subpath]
  refine hsV (g t₀) (g t) (γ.subpath t₀ t) fun t' ↦ ?_
  obtain ⟨u, hu, hut⟩ := γ.range_subpath t₀ t ▸ Set.mem_range_self t'
  exact hut ▸ ht hu

variable {V : Set Y}

variable (L) in
/-- Restriction of flat sections over `U` to a subset `V ⊆ U`. -/
def flatSubmoduleRestrict (h : V ⊆ U) : L.flatSubmodule U →ₗ[k] L.flatSubmodule V where
  toFun s := ⟨fun x ↦ s.val (Set.inclusion h x), fun x y γ ↦ by
    simpa [Path.map_map] using s.property _ _ (γ.map (continuous_inclusion h))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem flatSubmoduleRestrict_apply (h : V ⊆ U) (s : L.flatSubmodule U) (x : V) :
    (L.flatSubmoduleRestrict h s).val x = s.val (Set.inclusion h x) :=
  (rfl)

end FlatSubmodule

section Sheaf

/-- Flatness, as a local predicate on families `s x ∈ L(x)` over the open subsets of `Y`. -/
def flatLocalPredicate : TopCat.LocalPredicate fun x : Y ↦ L.obj (FundamentalGroupoid.mk x) where
  pred {U} s := s ∈ L.flatSubmodule (U : Set Y)
  res {U V} i s hs := (L.flatSubmoduleRestrict i.le ⟨s, hs⟩).property
  locality {U} s hs := mem_flatSubmodule_of_forall_nhds s fun x ↦ by
    obtain ⟨V, hxV, i, hV⟩ := hs x
    refine ⟨V, V.isOpen.mem_nhds hxV, fun a b γ hγ ↦ ?_⟩
    -- The path `γ` stays in `V`, so it comes from a path in `V`.
    obtain ⟨δ, hδ⟩ : ∃ δ : Path (⟨a, γ.source ▸ hγ 0⟩ : (V : Set Y)) ⟨b, γ.target ▸ hγ 1⟩,
        δ.map continuous_subtypeVal = γ.map continuous_subtypeVal :=
      ⟨_, Path.map_codRestrict _ hγ⟩
    have := hV _ _ δ
    rwa [hδ] at this

/-- A family over an open `U` satisfies the local predicate of flatness when it is a flat section
over `U`. -/
theorem flatLocalPredicate_pred_iff {U : Opens Y}
    (s : ∀ x : U, L.obj (FundamentalGroupoid.mk (x : Y))) :
    L.flatLocalPredicate.pred s ↔ s ∈ L.flatSubmodule (U : Set Y) :=
  Iff.rfl

/-- The presheaf of `k`-modules of flat sections of `L`: its sections over an open `U` are the
flat sections of `L` over `U`, and its maps are restrictions. -/
@[expose] def flatSectionsPresheaf : Y.Presheaf (ModuleCat.{max v w} k) where
  obj U := ModuleCat.of k (L.flatSubmodule (U.unop : Set Y))
  map i := ModuleCat.ofHom (L.flatSubmoduleRestrict i.unop.le)

theorem flatSectionsPresheaf_obj (U : (Opens Y)ᵒᵖ) :
    L.flatSectionsPresheaf.obj U = ModuleCat.of k (L.flatSubmodule (U.unop : Set Y)) :=
  rfl

@[simp]
theorem flatSectionsPresheaf_map_apply {U V : (Opens Y)ᵒᵖ} (i : U ⟶ V)
    (s : L.flatSubmodule (U.unop : Set Y)) :
    Eq (α := L.flatSubmodule (V.unop : Set Y)) (L.flatSectionsPresheaf.map i s)
      (L.flatSubmoduleRestrict i.unop.le s) :=
  rfl

/-- **Flat sections glue**: the presheaf of flat sections of a local system is a sheaf. -/
theorem isSheaf_flatSectionsPresheaf : L.flatSectionsPresheaf.IsSheaf :=
  (Presheaf.isSheaf_iff_isSheaf_comp (P := L.flatSectionsPresheaf) _
      (forget (ModuleCat.{max v w} k))).mpr <|
    TopCat.Presheaf.isSheaf_of_iso
      (NatIso.ofComponents (F := TopCat.subpresheafToTypes L.flatLocalPredicate.toPrelocalPredicate)
        (G := L.flatSectionsPresheaf ⋙ forget _) (fun _ ↦ Iso.refl _) fun _ ↦ rfl)
      (TopCat.subpresheafToTypes.isSheaf L.flatLocalPredicate)

/-- The sheaf of `k`-modules of flat sections of a local system `L` on `Y`: its sections over an
open `U` are the families `s x ∈ L(x)`, `x ∈ U`, such that transport along every path in `U` sends
the value of `s` at its start to its value at its end. -/
@[expose] def flatSectionsSheaf : TopCat.Sheaf (ModuleCat.{max v w} k) Y :=
  ⟨L.flatSectionsPresheaf, L.isSheaf_flatSectionsPresheaf⟩

@[simp]
theorem flatSectionsSheaf_presheaf : L.flatSectionsSheaf.presheaf = L.flatSectionsPresheaf :=
  (rfl)

/-- The module of flat sections over the empty open set is zero. -/
theorem isZero_flatSectionsPresheaf_obj_bot : IsZero (L.flatSectionsPresheaf.obj (op ⊥)) :=
  L.flatSectionsSheaf.isTerminalOfEmpty.isZero

end Sheaf

section Functoriality

variable {L} {L' L'' : LocalCoefficientSystem.{u, v, w} k Y}

/-- A morphism of local systems sends flat sections over `U` to flat sections over `U`, by
applying it pointwise. -/
def flatSubmoduleMap (η : L ⟶ L') (U : Set Y) : L.flatSubmodule U →ₗ[k] L'.flatSubmodule U where
  toFun s := ⟨fun x ↦ η.app _ (s.val x), fun x y γ ↦ by
    rw [← transport_naturality, transport_flatSubmodule]⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := Subtype.ext <| funext fun _ ↦ map_smul _ _ _

@[simp]
theorem flatSubmoduleMap_apply (η : L ⟶ L') (U : Set Y) (s : L.flatSubmodule U) (x : U) :
    (flatSubmoduleMap η U s).val x = η.app _ (s.val x) :=
  (rfl)

/-- The morphism of sheaves of flat sections given by a morphism of local systems, applied
pointwise to sections. -/
def flatSectionsMap (η : L ⟶ L') : L.flatSectionsSheaf ⟶ L'.flatSectionsSheaf where
  hom :=
    { app U := ModuleCat.ofHom (flatSubmoduleMap η (U.unop : Set Y))
      naturality _ _ _ := rfl }

@[simp]
theorem flatSectionsMap_hom_app_apply (η : L ⟶ L') (U : (Opens Y)ᵒᵖ)
    (s : L.flatSubmodule (U.unop : Set Y)) :
    Eq (α := L'.flatSubmodule (U.unop : Set Y)) ((flatSectionsMap η).hom.app U s)
      (flatSubmoduleMap η (U.unop : Set Y) s) :=
  (rfl)

@[simp]
theorem flatSectionsMap_id : flatSectionsMap (𝟙 L) = 𝟙 L.flatSectionsSheaf :=
  (rfl)

@[simp]
theorem flatSectionsMap_comp (η : L ⟶ L') (θ : L' ⟶ L'') :
    flatSectionsMap (η ≫ θ) = flatSectionsMap η ≫ flatSectionsMap θ :=
  (rfl)

variable (k Y) in
/-- The sheaf of flat sections, as a functor from local systems of `k`-modules on `Y` to sheaves
of `k`-modules on `Y`. -/
@[expose] def flatSectionsFunctor :
    LocalCoefficientSystem.{u, v, w} k Y ⥤ TopCat.Sheaf (ModuleCat.{max v w} k) Y where
  obj L := L.flatSectionsSheaf
  map := flatSectionsMap
  map_id _ := flatSectionsMap_id
  map_comp := flatSectionsMap_comp

variable (L) in
@[simp]
theorem flatSectionsFunctor_obj :
    (flatSectionsFunctor k Y).obj L = L.flatSectionsSheaf :=
  (rfl)

-- Not `@[simp]`: after this rewrite, the composites around the right side keep the folded
-- objects of the left side, which agree with those of the right side only after unfolding, so
-- `Category.comp_id`, `Category.id_comp` and the `cancelIso` simproc no longer match. `simp`
-- would then fail on `F.map η ≫ 𝟙 _ = F.map η` and on `F.map e.hom ≫ F.map e.inv = 𝟙 _`, for
-- `F = flatSectionsFunctor k Y`,
-- which it proves while this lemma is untagged.
theorem flatSectionsFunctor_map (η : L ⟶ L') :
    Eq (α := L.flatSectionsSheaf ⟶ L'.flatSectionsSheaf) ((flatSectionsFunctor k Y).map η)
      (flatSectionsMap η) :=
  (rfl)

end Functoriality

section Pullback

variable (U : Set Y) (M : ModuleCat.{w} k)

/-- **Flat sections over `U` and Tau Ceti's flat sections of the pullback.** A morphism from the
constant local system with fibre `M` on `U` to the pullback of `L` to `U`, a family of linear
maps `M ⟶ L(x)` compatible with transport, is the same as a linear map from `M` to the flat
sections of `L` over `U`: the image of `m` is the family of the values at `m`. -/
def constHomEquivFlatSubmodule :
    ((constantFunctor (TopCat.of U)).obj M ⟶
        (pullback (X := TopCat.of U) (ContinuousMap.subtypeVal _ : C(U, Y))).obj L) ≃
      (M →ₗ[k] L.flatSubmodule U) where
  toFun φ :=
    { toFun m := ⟨fun x ↦ φ.app (FundamentalGroupoid.mk x) m, fun x y γ ↦ by
        have := transport_naturality φ (Path.Homotopic.Quotient.mk γ) m
        simp only [transport_constantFunctor, pullback_transport] at this
        rw [← Path.Homotopic.Quotient.mk_map] at this
        exact this.symm⟩
      map_add' _ _ := Subtype.ext <| funext fun _ ↦ map_add _ _ _
      map_smul' _ _ := Subtype.ext <| funext fun _ ↦ map_smul _ _ _ }
  invFun f :=
    { app x := ModuleCat.ofHom (LinearMap.proj x.as ∘ₗ (L.flatSubmodule U).subtype ∘ₗ f)
      naturality x y p := by
        induction p using Path.Homotopic.Quotient.ind with | mk γ => ?_
        ext m
        have h := transport_flatSubmodule (f m) γ
        rw [transport_apply] at h
        simp only [pullback_obj_obj, constantFunctor_obj_obj, constantFunctor_obj_map,
          Category.id_comp, ConcreteCategory.hom_ofHom, pullback_obj_map,
          FundamentalGroupoid.map_map, ModuleCat.hom_comp, ← Path.Homotopic.Quotient.mk_map]
        exact h.symm }
  left_inv φ := by ext; rfl
  right_inv f := by ext; rfl

/-- The flat section that `constHomEquivFlatSubmodule` gives for `m`, at a point `x`: the image
of `m` under the component of `φ` at `x`. -/
-- Not `@[simp]` or `@[simp↓]`: `m : M` is used as an element of a fibre of `constantFunctor`,
-- which holds only by unfolding it. `simp` rewrites with this lemma but then cannot close the goal
-- it leaves.
-- The type of `φ` is left to unification, which takes it from `constHomEquivFlatSubmodule`.
theorem constHomEquivFlatSubmodule_apply_coe (φ) (m : M) (x : U) :
    (L.constHomEquivFlatSubmodule U M φ m).val x = φ.app (FundamentalGroupoid.mk x) m :=
  (rfl)

/-- The inverse of `constHomEquivFlatSubmodule`, evaluated at a point `x` and at `m`: the value
at `x` of the flat section `f m`. -/
-- Not `@[simp]` or `@[simp↓]`: the right side is a value in a fibre of `L` used as one of the
-- pullback of `L`, which holds only by unfolding `pullback`. `simp` rewrites with this lemma but
-- then cannot close the goal it leaves.
theorem constHomEquivFlatSubmodule_symm_apply_app (f : M →ₗ[k] L.flatSubmodule U)
    (x : FundamentalGroupoid (TopCat.of U)) (m : M) :
    ((L.constHomEquivFlatSubmodule U M).symm f).app x m = (f m).val x.as :=
  (rfl)

end Pullback

section Stalk

variable {L} {U : Set Y}

/-- On a path-connected subset, two flat sections that agree at one point are equal. -/
theorem flatSubmodule_ext_of_isPathConnected (hU : IsPathConnected U) {s t : L.flatSubmodule U}
    (y : U) (h : s.val y = t.val y) : s = t := by
  refine Subtype.ext <| funext fun x ↦ ?_
  obtain ⟨γ⟩ := (hU.joinedIn y y.property x x.property).joined_subtype
  rw [← transport_flatSubmodule s γ, ← transport_flatSubmodule t γ, h]

variable (L) in
/-- On a path-connected set `U` in which any two paths with the same ends are homotopic in `Y`, a
flat section over `U` is the same as its value at a point `y` of `U`. The inverse transports a
vector from `y` along paths in `U`. -/
def flatSubmoduleEquivOfIsPathHomotopyTrivial (hU : IsPathConnected U)
    (hU' : IsPathHomotopyTrivial U) (y : U) :
    L.flatSubmodule U ≃ₗ[k] L.obj (FundamentalGroupoid.mk (y : Y)) where
  toFun s := s.val y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨fun x ↦ transport L (Path.Homotopic.Quotient.mk
      (hU.joinedIn y y.property x x.property).somePath) v, fun x x' γ ↦ by
    rw [← LinearEquiv.trans_apply, ← transport_trans, ← Path.Homotopic.Quotient.mk_trans]
    refine LinearEquiv.congr_fun (transport_mk_eq_of_isPathHomotopyTrivial hU'
      (Set.range_subset_iff.1 ?_) (JoinedIn.somePath_mem _)) v
    rw [Path.trans_range]
    exact Set.union_subset (Set.range_subset_iff.2 (JoinedIn.somePath_mem _))
      (Set.range_subset_iff.2 fun t ↦ (γ t).property)⟩
  left_inv s := flatSubmodule_ext_of_isPathConnected hU y <|
    LinearEquiv.congr_fun
      (transport_mk_eq_refl_of_isPathHomotopyTrivial hU' (JoinedIn.somePath_mem _)) _
  right_inv v :=
    LinearEquiv.congr_fun
      (transport_mk_eq_refl_of_isPathHomotopyTrivial hU' (JoinedIn.somePath_mem _)) v

@[simp]
theorem flatSubmoduleEquivOfIsPathHomotopyTrivial_apply (hU : IsPathConnected U)
    (hU' : IsPathHomotopyTrivial U) (y : U) (s : L.flatSubmodule U) :
    L.flatSubmoduleEquivOfIsPathHomotopyTrivial hU hU' y s = s.val y :=
  (rfl)

/-- The flat section that `flatSubmoduleEquivOfIsPathHomotopyTrivial` gives for a vector `v` at
`y`, evaluated at `x`: the transport of `v` along any path from `y` to `x` in `U`. This is not a
`simp` lemma, since the path does not appear on its left-hand side. -/
theorem flatSubmoduleEquivOfIsPathHomotopyTrivial_symm_apply (hU : IsPathConnected U)
    (hU' : IsPathHomotopyTrivial U) (y : U) (v : L.obj (FundamentalGroupoid.mk (y : Y))) {x : U}
    (p : Path (y : Y) x) (hp : ∀ t, p t ∈ U) :
    ((L.flatSubmoduleEquivOfIsPathHomotopyTrivial hU hU' y).symm v).val x =
      transport L (Path.Homotopic.Quotient.mk p) v :=
  LinearEquiv.congr_fun
    (transport_mk_eq_of_isPathHomotopyTrivial hU' (JoinedIn.somePath_mem _) hp) v

section StalkToFiber

variable (L : LocalCoefficientSystem.{u, v, v} k Y)

/-- Evaluation of germs at `y`, from the stalk at `y` of the sheaf of flat sections of `L` to
the fibre of `L` at `y`: the germ of a flat section goes to its value at `y`. -/
def flatSectionsStalkToFiber (y : Y) :
    L.flatSectionsSheaf.presheaf.stalk y ⟶ L.obj (FundamentalGroupoid.mk y) :=
  colimit.desc ((OpenNhds.inclusion y).op ⋙ L.flatSectionsSheaf.presheaf)
    { pt := L.obj (FundamentalGroupoid.mk y)
      ι :=
        { app V := ModuleCat.ofHom
            (LinearMap.proj (⟨y, V.unop.property⟩ : ((OpenNhds.inclusion y).obj V.unop : Set Y)) ∘ₗ
              (L.flatSubmodule ((OpenNhds.inclusion y).obj V.unop : Set Y)).subtype)
          naturality _ _ _ := rfl } }

/-- Evaluation of germs sends the germ at `y` of a flat section over `V` to its value at `y`. -/
@[simp]
theorem flatSectionsStalkToFiber_germ (y : Y) (V : Opens Y) (hy : y ∈ V)
    (s : L.flatSubmodule (V : Set Y)) :
    (L.flatSectionsStalkToFiber y).hom ((L.flatSectionsSheaf.presheaf.germ V y hy).hom s) =
      s.val ⟨y, hy⟩ :=
  ConcreteCategory.congr_hom
    (colimit.ι_desc (F := (OpenNhds.inclusion y).op ⋙ L.flatSectionsSheaf.presheaf) _
      (op (⟨V, hy⟩ : OpenNhds y))) s

/-- **Evaluation of germs is an isomorphism** on a locally path-connected space that is
semilocally simply connected at `y`. The inverse sends a vector to the germ of the flat section
that transports it from `y` along paths in a small neighbourhood of `y`. -/
theorem isIso_flatSectionsStalkToFiber [LocallyPathConnectedSpace Y] {y : Y}
    (hy : SemilocallySimplyConnectedAt y) : IsIso (L.flatSectionsStalkToFiber y) := by
  obtain ⟨W, hWo, hyW, hWc, hWt⟩ := hy.exists_isOpen_mem_isPathConnected_isPathHomotopyTrivial
  -- The value at `y`, typed as a map from the sections of the sheaf over `W`.
  let e : L.flatSectionsSheaf.presheaf.obj (op ⟨W, hWo⟩) ≃ₗ[k] L.obj (FundamentalGroupoid.mk y) :=
    L.flatSubmoduleEquivOfIsPathHomotopyTrivial hWc hWt ⟨y, hyW⟩
  refine ⟨ConcreteCategory.ofHom e.symm.toLinearMap ≫
      L.flatSectionsSheaf.presheaf.germ ⟨W, hWo⟩ y hyW,
    TopCat.Presheaf.stalk_hom_ext _ fun V hyV ↦ ?_, ?_⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun (s : L.flatSubmodule (V : Set Y)) ↦ ?_)
    rw [Category.comp_id]
    refine (congrArg (fun v ↦ (L.flatSectionsSheaf.presheaf.germ ⟨W, hWo⟩ y hyW).hom (e.symm v))
      (L.flatSectionsStalkToFiber_germ y V hyV s)).trans ?_
    -- The two sections agree on the path component `P` of `y` in `V ∩ W`.
    have hyVW : y ∈ (V : Set Y) ∩ W := ⟨hyV, hyW⟩
    let P : Opens Y :=
      ⟨pathComponentIn ((V : Set Y) ∩ W) y, (V.isOpen.inter hWo).pathComponentIn y⟩
    have hPV : P ≤ V := fun _ hx ↦ (pathComponentIn_subset hx).1
    have hPW : P ≤ ⟨W, hWo⟩ := fun _ hx ↦ (pathComponentIn_subset hx).2
    refine TopCat.Presheaf.germ_ext _ P (mem_pathComponentIn_self hyVW) (homOfLE hPW)
      (homOfLE hPV) ?_
    refine flatSubmodule_ext_of_isPathConnected (isPathConnected_pathComponentIn hyVW)
      ⟨y, mem_pathComponentIn_self hyVW⟩ ?_
    -- Both sides are values at `y`: restriction is evaluation at the same point, but the
    -- sections are typed as sections of the sheaf, which `flatSubmoduleRestrict_apply` does not
    -- match.
    exact e.apply_symm_apply _
  · refine ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
    exact (L.flatSectionsStalkToFiber_germ y _ hyW (e.symm v)).trans (e.apply_symm_apply v)

/-- **The stalks of the sheaf of flat sections.** On a locally path-connected space that is
semilocally simply connected at `y`, the stalk at `y` of the sheaf of flat sections of `L` is the
fibre of `L` at `y`: the isomorphism sends the germ of a flat section to its value at `y`
(`flatSectionsStalkIso_hom` and `flatSectionsStalkToFiber_germ`). -/
def flatSectionsStalkIso [LocallyPathConnectedSpace Y] {y : Y}
    (hy : SemilocallySimplyConnectedAt y) :
    L.flatSectionsSheaf.presheaf.stalk y ≅ L.obj (FundamentalGroupoid.mk y) :=
  have := L.isIso_flatSectionsStalkToFiber hy
  asIso (L.flatSectionsStalkToFiber y)

@[simp]
theorem flatSectionsStalkIso_hom [LocallyPathConnectedSpace Y] {y : Y}
    (hy : SemilocallySimplyConnectedAt y) :
    (L.flatSectionsStalkIso hy).hom = L.flatSectionsStalkToFiber y :=
  (rfl)

end StalkToFiber

variable {L L' : LocalCoefficientSystem.{u, v, v} k Y}

/-- Evaluation of germs is natural in the local system: a morphism `η` of local systems, applied
to germs of flat sections and then evaluated at `y`, is evaluation at `y` followed by the
component of `η` at `y`. -/
@[reassoc]
theorem stalkFunctor_map_flatSectionsMap_comp_flatSectionsStalkToFiber (η : L ⟶ L') (y : Y) :
    (TopCat.Presheaf.stalkFunctor _ y).map (flatSectionsMap η).hom ≫
        L'.flatSectionsStalkToFiber y =
      L.flatSectionsStalkToFiber y ≫ η.app (FundamentalGroupoid.mk y) := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun V hy ↦ ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun (s : L.flatSubmodule (V : Set Y)) ↦ ?_)
  simp only [TopCat.Presheaf.stalkFunctor_map_germ_assoc, ModuleCat.hom_comp]
  exact (L'.flatSectionsStalkToFiber_germ y V hy _).trans
    (congrArg (η.app _).hom (L.flatSectionsStalkToFiber_germ y V hy s)).symm

end Stalk

section PullbackAlongMaps

variable {L}

section Submodule

variable {X : TopCat.{v'}}

/-- Pulling back flat sections along a continuous map `f`: a flat section `s` of `L` over `U`
gives the flat section `x ↦ s (f x)` of the pullback of `L` along `f` over any `V` that `f` maps
into `U`. -/
def flatSubmodulePullback (f : C(X, Y)) {U : Set Y} {V : Set X} (h : Set.MapsTo f V U) :
    L.flatSubmodule U →ₗ[k] ((pullback f).obj L).flatSubmodule V where
  toFun s := ⟨fun x ↦ s.val ⟨f x, h x.property⟩, fun x y γ ↦ by
    rw [pullback_transport, ← Path.Homotopic.Quotient.mk_map]
    -- The two paths in `Y` are `γ` followed by `f ∘ (↑)` and by `(↑) ∘ h.restrict`, which agree
    -- by definition, and the fibre of the pullback at `y` is by definition that of `L` at `f y`.
    exact s.property _ _ (γ.map (f.continuous.restrict h))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of a pulled-back flat section at `x` is the value of the section at `f x`. -/
-- A pre-simp lemma: see the implementation notes.
@[simp↓]
theorem flatSubmodulePullback_apply (f : C(X, Y)) {U : Set Y} {V : Set X} (h : Set.MapsTo f V U)
    (s : L.flatSubmodule U) (x : V) :
    Eq (α := L.obj (FundamentalGroupoid.mk (f x))) ((flatSubmodulePullback f h s).val x)
      (s.val ⟨f x, h x.property⟩) :=
  (rfl)

/-- **Flat sections under an embedding.** Along an embedding `f` that maps `V` onto `U`,
pulling back is a bijection from the flat sections of `L` over `U` to the flat sections of the
pullback of `L` over `V`. -/
theorem bijective_flatSubmodulePullback {f : C(X, Y)} (hf : IsEmbedding f) {U : Set Y}
    {V : Set X} (hVU : f '' V = U) (h : Set.MapsTo f V U) :
    Function.Bijective (flatSubmodulePullback (L := L) f h) := by
  subst hVU
  refine ⟨fun s s' hss' ↦ Subtype.ext <| funext fun y ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨_, x, hx, rfl⟩ := y
    exact congr_fun (congrArg Subtype.val hss') ⟨x, hx⟩
  · -- The homeomorphism `e : V ≃ₜ f '' V` lifts points and paths of `f '' V` to `V`.
    set e := hf.homeomorphImage V
    have he := hf.apply_homeomorphImage_symm_apply V
    -- The flat section of `L` over `f '' V`: the value of `t` at the lift, moved to `y`.
    let s : ∀ y : f '' V, L.obj (FundamentalGroupoid.mk (y : Y)) := fun y ↦
      transport L ((Path.Homotopic.Quotient.refl _).cast rfl (he y).symm) (t.val (e.symm y))
    refine ⟨⟨s, fun y y' δ ↦ ?_⟩, Subtype.ext <| funext fun x ↦ ?_⟩
    · have ht := t.property _ _ (δ.map e.symm.continuous)
      rw [pullback_transport, ← Path.Homotopic.Quotient.mk_map] at ht
      exact (transport_mk_transport_refl_cast L
        (((δ.map e.symm.continuous).map continuous_subtypeVal).map f.continuous)
        (δ.map continuous_subtypeVal) (he y) (he y') (fun τ ↦ he (δ τ)) _).trans
          (congrArg _ ht)
    · -- The lift of `f x` is `x`, so the cast is along `rfl`.
      have key (z : V) (hz : z = x) (h : f z = f x) :
          transport L ((Path.Homotopic.Quotient.refl (f z)).cast rfl h.symm) (t.val z) =
            t.val x := by
        subst hz
        simp only [Path.Homotopic.Quotient.cast_rfl_rfl, transport_refl]
        exact LinearEquiv.refl_apply _
      rw [flatSubmodulePullback_apply]
      exact key _ (e.symm_apply_eq.mpr (Subtype.ext rfl)) (he _)

/-- Along an embedding `f`, the flat sections of `L` over `f '' V` are the flat sections of the
pullback of `L` along `f` over `V`, by `s ↦ (x ↦ s (f x))`. -/
def flatSubmodulePullbackEquiv {f : C(X, Y)} (hf : IsEmbedding f) (V : Set X) :
    L.flatSubmodule (f '' V) ≃ₗ[k] ((pullback f).obj L).flatSubmodule V :=
  LinearEquiv.ofBijective _ (bijective_flatSubmodulePullback hf rfl (Set.mapsTo_image f V))

/-- The value of `flatSubmodulePullbackEquiv hf V s` at `x` is the value of `s` at `f x`. -/
-- A pre-simp lemma: see the implementation notes.
@[simp↓]
theorem flatSubmodulePullbackEquiv_apply {f : C(X, Y)} (hf : IsEmbedding f) (V : Set X)
    (s : L.flatSubmodule (f '' V)) (x : V) :
    Eq (α := L.obj (FundamentalGroupoid.mk (f x))) ((flatSubmodulePullbackEquiv hf V s).val x)
      (s.val ⟨f x, Set.mem_image_of_mem f x.property⟩) :=
  (rfl)

/-- The inverse of `flatSubmodulePullbackEquiv hf V` takes a flat section `t` of the pullback
over `V` to the flat section over `f '' V` whose value at `f x` is `t x`. -/
-- A pre-simp lemma: see the implementation notes.
@[simp↓]
theorem flatSubmodulePullbackEquiv_symm_apply {f : C(X, Y)} (hf : IsEmbedding f) (V : Set X)
    (t : ((pullback f).obj L).flatSubmodule V) (x : V) :
    Eq (α := ((pullback f).obj L).obj (FundamentalGroupoid.mk x))
      (((flatSubmodulePullbackEquiv hf V).symm t).val ⟨f x, Set.mem_image_of_mem f x.property⟩)
      (t.val x) := by
  rw [← flatSubmodulePullbackEquiv_apply hf V, LinearEquiv.apply_symm_apply]

-- `simp` closes equations between values of flat sections of a pullback with `•` and `+` applied
-- (see the implementation notes).
example (f : C(X, Y)) {U : Set Y} {V : Set X} (h : Set.MapsTo f V U) (s : L.flatSubmodule U)
    (c : k) (x : V) :
    c • (flatSubmodulePullback f h s).val x = (c • s).val ⟨f x, h x.property⟩ := by
  simp

example (f : C(X, Y)) {U : Set Y} {V : Set X} (h : Set.MapsTo f V U) (s t : L.flatSubmodule U)
    (x : V) :
    (flatSubmodulePullback f h s).val x + (flatSubmodulePullback f h t).val x =
      (s + t).val ⟨f x, h x.property⟩ := by
  simp

example (f : C(X, Y)) {U : Set Y} {V : Set X} (h : Set.MapsTo f V U) (s : L.flatSubmodule U)
    (x : V) :
    (flatSubmodulePullback f h s).val x = 0 ↔ s.val ⟨f x, h x.property⟩ = 0 := by
  simp

example (f : C(X, Y)) {U : Set Y} {V : Set X} (h : Set.MapsTo f V U) (s : L.flatSubmodule U)
    (n : ℕ) (x : V) :
    n • (flatSubmodulePullback f h s).val x = n • s.val ⟨f x, h x.property⟩ := by
  simp

end Submodule

variable {X : TopCat.{v}}

variable (L)

/-- The comparison morphism from the sheaf of flat sections of `L` on `Y` to the pushforward
along `f : X ⟶ Y` of the sheaf of flat sections of the pullback of `L` along `f`: a flat section
`s` over `U` goes to `x ↦ s (f x)` over `f ⁻¹' U`. -/
def flatSectionsPullbackMap (f : X ⟶ Y) :
    L.flatSectionsSheaf ⟶
      (TopCat.Sheaf.pushforward _ f).obj ((pullback f.hom).obj L).flatSectionsSheaf where
  hom :=
    { app U := ModuleCat.ofHom
        (flatSubmodulePullback f.hom (fun _ hx ↦ hx : Set.MapsTo f.hom (f ⁻¹' U.unop) U.unop))
      naturality _ _ _ := rfl }

/-- The comparison morphism sends a flat section `s` over `U` to `x ↦ s (f x)` over `f ⁻¹' U`. -/
-- A pre-simp lemma: see the implementation notes.
@[simp↓]
theorem flatSectionsPullbackMap_hom_app_apply_coe (f : X ⟶ Y) (U : (Opens Y)ᵒᵖ)
    (s : L.flatSubmodule (U.unop : Set Y)) (x : f ⁻¹' U.unop) :
    Eq (α := L.obj (FundamentalGroupoid.mk (f x)))
      (((L.flatSectionsPullbackMap f).hom.app U s).val x)
      (s.val ⟨f x, x.property⟩) :=
  (rfl)

/-- The component of `flatSectionsPullbackMap L f` over `U` is `flatSubmodulePullback` from `U`
to `f ⁻¹' U`. -/
theorem flatSectionsPullbackMap_hom_app (f : X ⟶ Y) (U : (Opens Y)ᵒᵖ) :
    (L.flatSectionsPullbackMap f).hom.app U =
      ModuleCat.ofHom (flatSubmodulePullback f.hom (Set.mapsTo_preimage f.hom U.unop)) :=
  (rfl)

/-- **`flatSectionsPullbackMap` and composition.** For `f : X ⟶ W` and `g : W ⟶ Y`, pulling flat
sections back along `g` and then along `f` is pulling them back along `f ≫ g`, followed by the
identification `pullbackCompIso` of the pullback of `L` along `f ≫ g` with its pullback along
`g` and then `f`. -/
theorem flatSectionsPullbackMap_comp {W : TopCat.{v}} (f : X ⟶ W) (g : W ⟶ Y) :
    (L.flatSectionsPullbackMap g).hom ≫
        (TopCat.Presheaf.pushforward _ g).map
          (((pullback g.hom).obj L).flatSectionsPullbackMap f).hom ≫
        (TopCat.Presheaf.Pushforward.comp f g _).inv =
      (L.flatSectionsPullbackMap (f ≫ g)).hom ≫
        (TopCat.Presheaf.pushforward _ (f ≫ g)).map
          (flatSectionsMap ((pullbackCompIso f.hom g.hom).hom.app L)).hom := by
  ext U : 2
  refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ Subtype.ext (funext fun x ↦ ?_))
  erw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, TopCat.Presheaf.pushforward_map_app',
    TopCat.Presheaf.pushforward_map_app', TopCat.Presheaf.Pushforward.comp_inv_app,
    ModuleCat.id_apply, ModuleCat.hom_comp, LinearMap.comp_apply, flatSectionsMap_hom_app_apply,
    flatSubmoduleMap_apply, flatSectionsPullbackMap_hom_app_apply_coe,
    flatSectionsPullbackMap_hom_app_apply_coe, flatSectionsPullbackMap_hom_app_apply_coe,
    pullbackCompIso_hom_app_app]
  exact (ModuleCat.id_apply _ _).symm

/-- `flatSectionsPullbackMap_comp` followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle objects of the composites are spelled
-- differently as the targets of the first morphisms and the sources of the second, so the
-- generated form keeps both sides as `(_ ≫ _) ≫ h`.
theorem flatSectionsPullbackMap_comp_assoc {W : TopCat.{v}} (f : X ⟶ W) (g : W ⟶ Y)
    {Z : TopCat.Presheaf (ModuleCat k) Y} (h : _ ⟶ Z) :
    (L.flatSectionsPullbackMap g).hom ≫
        (TopCat.Presheaf.pushforward _ g).map
          (((pullback g.hom).obj L).flatSectionsPullbackMap f).hom ≫
        (TopCat.Presheaf.Pushforward.comp f g _).inv ≫ h =
      (L.flatSectionsPullbackMap (f ≫ g)).hom ≫
        (TopCat.Presheaf.pushforward _ (f ≫ g)).map
          (flatSectionsMap ((pullbackCompIso f.hom g.hom).hom.app L)).hom ≫ h :=
  ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).symm.trans <|
    (eq_whisker (flatSectionsPullbackMap_comp L f g) h).trans (Category.assoc _ _ _)

/-- **Flat sections restricted along an open embedding.** For an open embedding `f : X ⟶ Y`, the
restriction of the presheaf of flat sections of `L` along `f`, whose sections over `V` are the
flat sections of `L` over `f '' V`, is isomorphic to the presheaf of flat sections of the
pullback of `L` along `f`, by `s ↦ (x ↦ s (f x))`. -/
def flatSectionsPullbackIso {f : X ⟶ Y} (hf : IsOpenEmbedding f) :
    hf.functor.op ⋙ L.flatSectionsPresheaf ≅ ((pullback f.hom).obj L).flatSectionsPresheaf :=
  NatIso.ofComponents
    (fun V ↦ (flatSubmodulePullbackEquiv (L := L) hf.isEmbedding (V.unop : Set X)).toModuleIso)
    fun _ ↦ rfl

/-- The isomorphism `flatSectionsPullbackIso` sends a flat section `s` over `f '' V` to
`x ↦ s (f x)` over `V`. -/
-- A pre-simp lemma: see the implementation notes.
@[simp↓]
theorem flatSectionsPullbackIso_hom_app_apply_coe {f : X ⟶ Y} (hf : IsOpenEmbedding f)
    (V : (Opens X)ᵒᵖ) (s : L.flatSubmodule (f '' V.unop)) (x : V.unop) :
    Eq (α := L.obj (FundamentalGroupoid.mk (f x)))
      (((L.flatSectionsPullbackIso hf).hom.app V s).val x)
      (s.val ⟨f x, Set.mem_image_of_mem f x.property⟩) :=
  (rfl)

/-- The inverse of `flatSectionsPullbackIso` takes a flat section `t` of the pullback over `V`
to the flat section over `f '' V` whose value at `f x` is `t x`. -/
-- A pre-simp lemma: see the implementation notes.
@[simp↓]
theorem flatSectionsPullbackIso_inv_app_apply_coe {f : X ⟶ Y} (hf : IsOpenEmbedding f)
    (V : (Opens X)ᵒᵖ) (t : ((pullback f.hom).obj L).flatSubmodule V.unop) (x : V.unop) :
    Eq (α := ((pullback f.hom).obj L).obj (FundamentalGroupoid.mk x))
      (((L.flatSectionsPullbackIso hf).inv.app V t).val ⟨f x, Set.mem_image_of_mem f x.property⟩)
      (t.val x) :=
  -- The components of `flatSectionsPullbackIso` are by definition those of
  -- `flatSubmodulePullbackEquiv`; a rewrite cannot reach them, since the point of `f '' V.unop`
  -- on the left is in the open set `hf.functor.obj V.unop` only by unfolding.
  flatSubmodulePullbackEquiv_symm_apply hf.isEmbedding _ t x

section Restrict

variable {K : Set X} {K' : Set Y} (f : X ⟶ Y) (hf : Set.MapsTo f K K')

/-- For a continuous map `f : X ⟶ Y` that takes `K` into `K'`, the morphism of sheaves of flat
sections that sends a flat section `s` of the restriction of `L` to `K'` over `V` to the flat
section `x ↦ s (f x)` over the preimage of `V` in `K` of the restriction to `K` of the pullback
of `L` along `f`. It is `flatSectionsPullbackMap` along the restriction `K → K'` of `f`
(`ContinuousMap.restrictMapsTo`),
followed by the identification of the two pullbacks of `L` to `K` by `pullbackCompIso`. -/
def flatSectionsRestrictMap :
    ((pullback (TopCat.ofHom (ContinuousMap.subtypeVal K')).hom).obj L).flatSectionsSheaf ⟶
      (TopCat.Sheaf.pushforward _
          (TopCat.ofHom (f.hom.restrictMapsTo hf))).obj
        ((pullback (TopCat.ofHom (ContinuousMap.subtypeVal K)).hom).obj
          ((pullback f.hom).obj L)).flatSectionsSheaf :=
  ((pullback (TopCat.ofHom (ContinuousMap.subtypeVal K')).hom).obj L).flatSectionsPullbackMap
      (TopCat.ofHom (f.hom.restrictMapsTo hf)) ≫
    (TopCat.Sheaf.pushforward _ _).map (flatSectionsMap
      ((pullbackCompIso _ (TopCat.ofHom (ContinuousMap.subtypeVal K')).hom).inv.app L ≫
        (pullbackCompIso (TopCat.ofHom (ContinuousMap.subtypeVal K)).hom f.hom).hom.app L))

theorem flatSectionsRestrictMap_def :
    L.flatSectionsRestrictMap f hf =
      ((pullback (TopCat.ofHom (ContinuousMap.subtypeVal K')).hom).obj L).flatSectionsPullbackMap
          (TopCat.ofHom (f.hom.restrictMapsTo hf)) ≫
        (TopCat.Sheaf.pushforward _ _).map (flatSectionsMap
          ((pullbackCompIso _ (TopCat.ofHom (ContinuousMap.subtypeVal K')).hom).inv.app L ≫
            (pullbackCompIso (TopCat.ofHom (ContinuousMap.subtypeVal K)).hom f.hom).hom.app L)) :=
  (rfl)

/-- The morphism `flatSectionsRestrictMap L f hf` sends a flat section `s` over `V` to
`x ↦ s (f x)` over the preimage of `V` in `K`. -/
-- Not `@[simp]` or `@[simp↓]`: the point of the preimage is used as one of a subtype that it
-- equals only by unfolding. `simp` rewrites with this lemma but then cannot close the goal it
-- leaves.
theorem flatSectionsRestrictMap_hom_app_apply_coe (V : (Opens (TopCat.of K'))ᵒᵖ)
    (s : ((pullback (TopCat.ofHom (ContinuousMap.subtypeVal K')).hom).obj L).flatSubmodule
      (V.unop : Set K'))
    (x : hf.restrict f K K' ⁻¹' V.unop) :
    ((L.flatSectionsRestrictMap f hf).hom.app V s).val x =
      s.val ⟨hf.restrict f K K' x, x.property⟩ := by
  -- the composite is one of morphisms of presheaves, read through the pushforward of sheaves,
  -- so its components are reached only up to unfolding
  erw [NatTrans.comp_app, ConcreteCategory.comp_apply,
    TopCat.Presheaf.pushforward_map_app', flatSectionsMap_hom_app_apply, flatSubmoduleMap_apply,
    flatSectionsPullbackMap_hom_app_apply_coe, NatTrans.comp_app, pullbackCompIso_inv_app_app,
    pullbackCompIso_hom_app_app, Category.comp_id, ModuleCat.id_apply]

/-- **`flatSectionsRestrictMap` and composition.** Pulling flat sections back along the inclusion
of `K'` and then by `flatSectionsRestrictMap L f hf` is pulling them back along the inclusion of
`K` followed by `f`, and then identifying the pullback of `L` along that composite with its
pullback along `f` and then the inclusion of `K` by `pullbackCompIso`. -/
theorem flatSectionsPullbackMap_comp_flatSectionsRestrictMap :
    (L.flatSectionsPullbackMap (TopCat.ofHom (ContinuousMap.subtypeVal K'))).hom ≫
        (TopCat.Presheaf.pushforward _ (TopCat.ofHom (ContinuousMap.subtypeVal K'))).map
          (L.flatSectionsRestrictMap f hf).hom ≫
        (TopCat.Presheaf.Pushforward.comp _ _ _).inv =
      (L.flatSectionsPullbackMap (TopCat.ofHom (ContinuousMap.subtypeVal K) ≫ f)).hom ≫
        (TopCat.Presheaf.pushforward _ (TopCat.ofHom (ContinuousMap.subtypeVal K) ≫ f)).map
          (flatSectionsMap ((pullbackCompIso (TopCat.ofHom (ContinuousMap.subtypeVal K)).hom
            f.hom).hom.app L)).hom := by
  set r := TopCat.ofHom (f.hom.restrictMapsTo hf)
  -- `Pushforward.comp` is natural in the presheaf
  have hnat {F G : (TopCat.of K).Presheaf (ModuleCat k)} (α : F ⟶ G) :
      (TopCat.Presheaf.pushforward _ (TopCat.ofHom (ContinuousMap.subtypeVal K'))).map
          ((TopCat.Presheaf.pushforward _ r).map α) ≫ (TopCat.Presheaf.Pushforward.comp _ _ G).inv =
        (TopCat.Presheaf.Pushforward.comp _ _ F).inv ≫ (TopCat.Presheaf.pushforward _ _).map α := by
    ext U : 2
    simp [TopCat.Presheaf.Pushforward.comp_inv_app]
  rw [flatSectionsRestrictMap_def, ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp,
    TopCat.Sheaf.pushforward_map]
  -- the morphisms of sheaves are composed as morphisms of presheaves, whose objects are those of
  -- the composites only up to unfolding the pushforward of sheaves
  erw [Category.assoc, hnat, flatSectionsPullbackMap_comp_assoc L r _,
    ← Functor.map_comp, ← ObjectProperty.FullSubcategory.comp_hom,
    ← flatSectionsMap_comp, Iso.hom_inv_id_app_assoc]
  -- the two maps `K ⟶ Y`, `r ≫ (↑)` and `(↑) ≫ f`, are `x ↦ f x` by definition
  rfl

/-- `flatSectionsPullbackMap_comp_flatSectionsRestrictMap` followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`, for the same reason as
-- `flatSectionsPullbackMap_comp_assoc`.
theorem flatSectionsPullbackMap_comp_flatSectionsRestrictMap_assoc
    {Z : TopCat.Presheaf (ModuleCat k) Y} (h : _ ⟶ Z) :
    (L.flatSectionsPullbackMap (TopCat.ofHom (ContinuousMap.subtypeVal K'))).hom ≫
        (TopCat.Presheaf.pushforward _ (TopCat.ofHom (ContinuousMap.subtypeVal K'))).map
          (L.flatSectionsRestrictMap f hf).hom ≫
        (TopCat.Presheaf.Pushforward.comp _ _ _).inv ≫ h =
      (L.flatSectionsPullbackMap (TopCat.ofHom (ContinuousMap.subtypeVal K) ≫ f)).hom ≫
        (TopCat.Presheaf.pushforward _ (TopCat.ofHom (ContinuousMap.subtypeVal K) ≫ f)).map
          (flatSectionsMap ((pullbackCompIso (TopCat.ofHom (ContinuousMap.subtypeVal K)).hom
            f.hom).hom.app L)).hom ≫ h :=
  ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).symm.trans <|
    (eq_whisker (flatSectionsPullbackMap_comp_flatSectionsRestrictMap L f hf) h).trans
      (Category.assoc _ _ _)

end Restrict

/-- Along a surjective embedding `f`, for instance a homeomorphism, the comparison morphism of
sheaves of flat sections is an isomorphism: a flat section over an open `U` of `Y` is determined
by, and determines, its pullback to `f ⁻¹' U`. -/
theorem isIso_flatSectionsPullbackMap {f : X ⟶ Y} (hf : IsEmbedding f)
    (hs : Function.Surjective f) : IsIso (L.flatSectionsPullbackMap f) :=
  Sheaf.isIso_of_bijective_app _ fun U ↦ by
    rw [flatSectionsPullbackMap_hom_app]
    exact bijective_flatSubmodulePullback hf (Set.image_preimage_eq _ hs) (Set.mapsTo_preimage _ _)

/-- Along the inclusion of `Set.univ`, the comparison morphism of sheaves of flat sections is an
isomorphism. -/
instance isIso_flatSectionsPullbackMap_univ :
    IsIso (L.flatSectionsPullbackMap (TopCat.ofHom (ContinuousMap.subtypeVal Set.univ))) :=
  L.isIso_flatSectionsPullbackMap IsEmbedding.subtypeVal fun y ↦ ⟨⟨y, trivial⟩, rfl⟩

end PullbackAlongMaps

section Constant

variable (M : ModuleCat.{w} k)

/-- A family over `U` is a flat section of the constant local system with fibre `M` when it takes
the same value at any two points of `U` that a path in `U` joins. -/
theorem mem_flatSubmodule_constantFunctor_iff {U : Set Y}
    (s : ∀ x : U, ((constantFunctor Y).obj M).obj (FundamentalGroupoid.mk (x : Y))) :
    s ∈ ((constantFunctor Y).obj M).flatSubmodule U ↔ ∀ x y : U, Joined x y → s x = s y := by
  simp only [mem_flatSubmodule_iff, transport_constantFunctor]
  exact ⟨fun h x y ⟨γ⟩ ↦ h x y γ, fun h x y γ ↦ h x y ⟨γ⟩⟩

/-- A flat section of the constant local system is equal to itself. -/
-- A pre-simp lemma: see the implementation notes. Without it `simp` does not prove `s = s`.
@[simp↓]
theorem flatSubmodule_constantFunctor_eq_self_iff_true {U : Set Y}
    (s : ((constantFunctor Y).obj M).flatSubmodule U) : s = s ↔ True :=
  eq_self_iff_true s

example {U : Set Y} (s : ((constantFunctor Y).obj M).flatSubmodule U) : s = s := by
  simp

/-- A locally constant function on any subset `U` is a flat section of the constant local system
over `U`: it is constant along each path in `U`. -/
theorem coe_mem_flatSubmodule_constantFunctor {U : Set Y} (f : LocallyConstant U M) :
    ⇑f ∈ ((constantFunctor Y).obj M).flatSubmodule U :=
  (mem_flatSubmodule_constantFunctor_iff M f).mpr fun _ _ ↦ f.isLocallyConstant.apply_eq_of_joined

/-- On a locally path-connected subset `U`, a flat section of the constant local system is a
locally constant function. Without the hypothesis this fails: on the rationals every path is
constant, so every function is a flat section. -/
theorem isLocallyConstant_of_mem_flatSubmodule_constantFunctor {U : Set Y}
    [LocallyPathConnectedSpace U]
    {s : ∀ x : U, ((constantFunctor Y).obj M).obj (FundamentalGroupoid.mk (x : Y))}
    (hs : s ∈ ((constantFunctor Y).obj M).flatSubmodule U) :
    IsLocallyConstant (X := U) (Y := (M : Type w)) fun x ↦ s x :=
  .of_forall_joined ((mem_flatSubmodule_constantFunctor_iff M s).mp hs)

variable (U : Set Y)

/-- Locally constant functions on `U`, as flat sections of the constant local system over `U`. -/
def locallyConstantToFlatSubmodule :
    LocallyConstant U M →ₗ[k] ((constantFunctor Y).obj M).flatSubmodule U where
  toFun f := ⟨f, coe_mem_flatSubmodule_constantFunctor M f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The flat section given by a locally constant function `f` is `f`. -/
-- A pre-simp lemma: see the implementation notes.
@[simp↓]
theorem coe_locallyConstantToFlatSubmodule_apply (f : LocallyConstant U M) :
    Eq (α := U → M) (locallyConstantToFlatSubmodule M U f).val ⇑f :=
  (rfl)

/-- On a locally path-connected subset `U`, the locally constant functions on `U` are the flat
sections of the constant local system over `U`. -/
def locallyConstantEquivFlatSubmodule [LocallyPathConnectedSpace U] :
    LocallyConstant U M ≃ₗ[k] ((constantFunctor Y).obj M).flatSubmodule U where
  __ := locallyConstantToFlatSubmodule M U
  invFun s := ⟨s.val, isLocallyConstant_of_mem_flatSubmodule_constantFunctor M s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The flat section given by a locally constant function `f` is `f`. -/
-- A pre-simp lemma: see the implementation notes.
@[simp↓]
theorem coe_locallyConstantEquivFlatSubmodule_apply [LocallyPathConnectedSpace U]
    (f : LocallyConstant U M) :
    Eq (α := U → M) (locallyConstantEquivFlatSubmodule M U f).val ⇑f :=
  (rfl)

/-- The locally constant function given by a flat section `s` is `s`. -/
-- A pre-simp lemma: see the implementation notes.
@[simp↓]
theorem coe_locallyConstantEquivFlatSubmodule_symm_apply [LocallyPathConnectedSpace U]
    (s : ((constantFunctor Y).obj M).flatSubmodule U) :
    Eq (α := ∀ x : U, ((constantFunctor Y).obj M).obj (FundamentalGroupoid.mk (x : Y)))
      ⇑((locallyConstantEquivFlatSubmodule M U).symm s) s.val :=
  (rfl)

/-- Sending a locally constant function to its flat section and back gives the function. -/
-- A pre-simp lemma: see the implementation notes.
@[simp↓]
theorem locallyConstantEquivFlatSubmodule_symm_apply_apply [LocallyPathConnectedSpace U]
    (f : LocallyConstant U M) :
    (locallyConstantEquivFlatSubmodule M U).symm (locallyConstantEquivFlatSubmodule M U f) = f :=
  (locallyConstantEquivFlatSubmodule M U).symm_apply_apply f

/-- Sending a flat section to its locally constant function and back gives the flat section. -/
-- A pre-simp lemma: see the implementation notes.
@[simp↓]
theorem locallyConstantEquivFlatSubmodule_apply_symm_apply [LocallyPathConnectedSpace U]
    (s : ((constantFunctor Y).obj M).flatSubmodule U) :
    locallyConstantEquivFlatSubmodule M U ((locallyConstantEquivFlatSubmodule M U).symm s) = s :=
  (locallyConstantEquivFlatSubmodule M U).apply_symm_apply s

/-- Sending a flat section `s` to its locally constant function and back gives a flat section
`t` exactly when `s = t`. -/
-- A pre-simp lemma: see the implementation notes.
@[simp↓]
theorem locallyConstantEquivFlatSubmodule_apply_symm_apply_eq_iff [LocallyPathConnectedSpace U]
    (s t : ((constantFunctor Y).obj M).flatSubmodule U) :
    locallyConstantEquivFlatSubmodule M U ((locallyConstantEquivFlatSubmodule M U).symm s) = t ↔
      s = t := by
  rw [locallyConstantEquivFlatSubmodule_apply_symm_apply]

example [LocallyPathConnectedSpace U] (s : ((constantFunctor Y).obj M).flatSubmodule U) :
    locallyConstantEquivFlatSubmodule M U ((locallyConstantEquivFlatSubmodule M U).symm s) = s := by
  simp

example [LocallyPathConnectedSpace U] (f : LocallyConstant U M) :
    (locallyConstantEquivFlatSubmodule M U).symm (locallyConstantEquivFlatSubmodule M U f) = f := by
  simp

variable (Y) in
/-- On any space, locally constant `M`-valued functions are flat sections of the constant local
system with fibre `M`, as a morphism of sheaves. -/
def locallyConstantToFlatSections :
    TopCat.locallyConstantModuleCatSheaf Y k M ⟶
      ((constantFunctor Y).obj M).flatSectionsSheaf where
  hom :=
    { app U := ModuleCat.ofHom (locallyConstantToFlatSubmodule M (U.unop : Set Y) ∘ₗ
        (TopCat.locallyConstantModuleCatSheafObjEquiv Y k M U).symm.toLinearMap)
      naturality _ _ i := by
        ext t
        -- Restricting the function of `t` and taking its flat section is restricting the flat
        -- section of the function of `t`.
        exact congrArg (locallyConstantToFlatSubmodule M _)
          (TopCat.locallyConstantModuleCatSheafObjEquiv_symm_map i t) }

/-- Over an open `U`, the morphism `locallyConstantToFlatSections` sends a section `t` to the
flat section of the function of `t`. -/
theorem locallyConstantToFlatSections_hom_app_apply (U : (Opens Y)ᵒᵖ)
    (t : (TopCat.locallyConstantModuleCatSheaf Y k M).presheaf.obj U) :
    (locallyConstantToFlatSections Y M).hom.app U t =
      locallyConstantToFlatSubmodule M (U.unop : Set Y)
        ((TopCat.locallyConstantModuleCatSheafObjEquiv Y k M U).symm t) :=
  (rfl)

/-- Over an open `U`, the morphism `locallyConstantToFlatSections` sends a section `t` to a flat
section whose function is the function of `t`. -/
-- A pre-simp lemma: see the implementation notes.
@[simp↓]
theorem coe_locallyConstantToFlatSections_hom_app (U : (Opens Y)ᵒᵖ)
    (t : (TopCat.locallyConstantModuleCatSheaf Y k M).presheaf.obj U) :
    Eq (α := U.unop → M) ((locallyConstantToFlatSections Y M).hom.app U t).val
      ⇑((TopCat.locallyConstantModuleCatSheafObjEquiv Y k M U).symm t) := by
  rw [locallyConstantToFlatSections_hom_app_apply, coe_locallyConstantToFlatSubmodule_apply]

example (U : (Opens Y)ᵒᵖ) (t : (TopCat.locallyConstantModuleCatSheaf Y k M).presheaf.obj U)
    (x : U.unop) :
    ((locallyConstantToFlatSections Y M).hom.app U t).val x =
      (TopCat.locallyConstantModuleCatSheafObjEquiv Y k M U).symm t x := by
  simp

example (U : (Opens Y)ᵒᵖ) (f : LocallyConstant U.unop M) :
    ((locallyConstantToFlatSections Y M).hom.app U
        (TopCat.locallyConstantModuleCatSheafObjEquiv Y k M U f)).val = ⇑f := by
  simp

variable [LocallyPathConnectedSpace Y]

variable (Y) in
/-- **Flat sections of a constant local system.** On a locally path-connected space `Y`, the sheaf
of flat sections of the constant local system with fibre `M` is the sheaf of locally constant
`M`-valued functions: a flat section over an open `U` is sent to the section of its function. -/
def flatSectionsConstantIso :
    ((constantFunctor Y).obj M).flatSectionsSheaf ≅ TopCat.locallyConstantModuleCatSheaf Y k M :=
  ObjectProperty.isoMk _ <| NatIso.ofComponents
    (fun U ↦
      haveI := U.unop.isOpen.locallyPathConnectedSpace
      ((locallyConstantEquivFlatSubmodule M (U.unop : Set Y)).symm ≪≫ₗ
        TopCat.locallyConstantModuleCatSheafObjEquiv Y k M U).toModuleIso)
    fun {U _} i ↦ by
      have := U.unop.isOpen.locallyPathConnectedSpace
      ext s
      -- Restricting a flat section and taking its function is restricting its function.
      exact (TopCat.locallyConstantModuleCatSheaf_map_objEquiv i
        ((locallyConstantEquivFlatSubmodule M (U.unop : Set Y)).symm s)).symm

/-- Over an open `U`, the isomorphism `flatSectionsConstantIso` sends a flat section `s` to the
section of the function `s`. -/
-- A pre-simp lemma: see the implementation notes.
@[simp↓]
theorem flatSectionsConstantIso_hom_hom_app_apply (U : (Opens Y)ᵒᵖ)
    (s : ((constantFunctor Y).obj M).flatSubmodule (U.unop : Set Y))
    (x : U.unop) :
    Eq (α := ((constantFunctor Y).obj M).obj (FundamentalGroupoid.mk (x : Y)))
      ((TopCat.locallyConstantModuleCatSheafObjEquiv Y k M U).symm
        ((flatSectionsConstantIso Y M).hom.hom.app U s) x)
      (s.val x) :=
  -- The component sends `s` to the section of its function.
  congrArg (fun g : LocallyConstant U.unop M ↦ g x)
    (LinearEquiv.symm_apply_apply (TopCat.locallyConstantModuleCatSheafObjEquiv Y k M U) _)

/-- The inverse of `flatSectionsConstantIso` is the inclusion of locally constant functions into
flat sections. -/
@[simp]
theorem flatSectionsConstantIso_inv :
    (flatSectionsConstantIso Y M).inv = locallyConstantToFlatSections Y M := by
  ext U t
  rw [locallyConstantToFlatSections_hom_app_apply]
  -- The inverse component also takes the function of `t`, then its flat section.
  rfl

variable (k Y) in
/-- **Flat sections of constant local systems, naturally in the fibre.** On a locally
path-connected space `Y`, taking flat sections of the constant local system with fibre `M` is
naturally isomorphic, as a functor of the `k`-module `M`, to taking the sheaf of locally constant
`M`-valued functions. Its component at `M` is `flatSectionsConstantIso Y M`. -/
def flatSectionsConstantNatIso :
    constantFunctor Y ⋙ flatSectionsFunctor k Y ≅ TopCat.locallyConstantModuleCatSheafFunctor Y k :=
  NatIso.ofComponents (fun M ↦ flatSectionsConstantIso Y M) fun f ↦ by
    ext U s
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom]
    simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, Functor.comp_map,
      TopCat.locallyConstantModuleCatSheafFunctor_map]
    -- Both sides apply `f` to the values of `s`: compare their functions pointwise.
    apply (TopCat.locallyConstantModuleCatSheafObjEquiv Y k _ U).symm.injective
    ext x
    refine (flatSectionsConstantIso_hom_hom_app_apply _ U _ x).trans (Eq.trans ?_
      (DFunLike.congr_fun
        (TopCat.locallyConstantModuleCatSheafObjEquiv_symm_hom_app Y f.hom U _) x).symm)
    -- The left side is `f` applied to the value of `s` at `x`.
    exact congrArg f.hom (flatSectionsConstantIso_hom_hom_app_apply _ U s x).symm

-- Not `@[simp]`: after this rewrite, the composites around the right side keep the folded
-- objects of the left side, which agree with those of the right side only after unfolding, so
-- `Iso.trans_refl`, `Iso.refl_trans`, `Iso.hom_inv_id` and `Iso.self_symm_id` no longer match.
-- `simp` would then fail on `e ≪≫ Iso.refl _ = e`, on `Iso.refl _ ≪≫ e = e`, on
-- `e.hom ≫ e.inv = 𝟙 _` and on `e ≪≫ e.symm = Iso.refl _`, for the left side `e`, which it
-- proves while this lemma is untagged.
theorem flatSectionsConstantNatIso_app :
    Eq (α := ((constantFunctor Y).obj M).flatSectionsSheaf ≅
        TopCat.locallyConstantModuleCatSheaf Y k M)
      ((flatSectionsConstantNatIso k Y).app M) (flatSectionsConstantIso Y M) :=
  (rfl)

end Constant

/-! The orientation local system of a manifold with corners, Tau Ceti's
`ModelWithCorners.orientationLocalSystem` in degree `dim E`, has a sheaf of flat sections: its
sections over an open `U` are the families of elements of the local homology groups at the points
of `U`, local orientations when they are generators, that are compatible with transport along
paths in `U`. -/
example {E : Type v} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (J : ModelWithCorners ℝ E H) (M : Type v) [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] : TopCat.Sheaf (ModuleCat.{v} ℤ) (TopCat.of M) :=
  (J.orientationLocalSystem M (Module.finrank ℝ E)).flatSectionsSheaf

end TauCeti.LocalCoefficientSystem

end
