/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Homeomorph.RestrictAction
public import TauCeti.Topology.ImplicitAtlas.Basic
public import Mathlib.Topology.Sets.Opens

/-!
# Zero sets of Kuranishi maps and restricted actions

Facts about Tau Ceti's zero sets `TauCeti.kuranishiZeroSet` of a family of Kuranishi maps,
the domains of the footprint maps of an implicit atlas, and about the restriction
`TauCeti.ImplicitAtlas.restrictAct` of the action of `Γ_I` on `X_I` to an invariant subset,
the action `TauCeti.ImplicitAtlas.Core.regLocusAct` of `Γ_I` on the regular locus `X_I^reg`
obtained this way, as Tau Ceti builds `TauCeti.ImplicitAtlas.Core.zeroSetAct`, extensionality
lemmas for Tau Ceti's implicit atlases and their cores, and the regular footprints of an atlas core
as opens of `X`, which cover `X`.

## Main results

* `TauCeti.isClosed_kuranishiZeroSet`: the zero set of continuous Kuranishi maps with values in
  T1 spaces is closed.
* `TauCeti.ImplicitAtlas.restrictAct_eq_restrictHomeomorph`: `restrictAct act C hC I` is the
  restriction `MonoidHom.restrictHomeomorph` of the action `act I` to `C I`, so that the facts
  about the latter hold for it.
* `TauCeti.ImplicitAtlas.restrictAct_apply_eq_self_iff`: a point of an invariant subset is fixed
  by the restricted action of `g` if and only if it is fixed by the action of `g` on `X_I`.
* `TauCeti.ImplicitAtlas.Core.ext`, `TauCeti.ImplicitAtlas.toCore_injective`: the core of an
  implicit atlas is determined by its base identification, Kuranishi maps, regular loci and
  footprint maps, and an implicit atlas is determined by its core.
* `TauCeti.ImplicitAtlas.Core.footprintOpens`: the regular footprint `V_I`, as an open of `X`.
* `TauCeti.ImplicitAtlas.Core.iSup_footprintOpens_eq_top`: the regular footprints, as opens of
  `X`, cover `X`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 3.1.1.
-/

public section

namespace TauCeti

/-- **The zero set of continuous Kuranishi maps is closed**: when each Kuranishi map
`s J α : T J → E α` is continuous and each `E α` is T1, the set of points of `T J` where the maps
of the indices of `J \ I` vanish is closed. -/
theorem isClosed_kuranishiZeroSet {A : Type*} {T : Finset A → Type*} {E : A → Type*}
    [∀ J, TopologicalSpace (T J)] [∀ α, TopologicalSpace (E α)] [∀ α, Zero (E α)]
    [∀ α, T1Space (E α)] {s : ∀ (J : Finset A) (α : J), T J → E α} {I J : Finset A}
    (hs : ∀ α, Continuous (s J α)) : IsClosed (kuranishiZeroSet s I J) := by
  have : kuranishiZeroSet s I J = ⋂ (α : J) (_ : α.val ∉ I), s J α ⁻¹' {0} := by
    ext; simp
  rw [this]
  exact isClosed_iInter fun α ↦ isClosed_iInter fun _ ↦ isClosed_singleton.preimage (hs α)

namespace ImplicitAtlas

/-- The restriction `TauCeti.ImplicitAtlas.restrictAct act C hC I` of the action of `Γ_I` to an
invariant subset `C_I ⊆ X_I` is the restriction `MonoidHom.restrictHomeomorph` of the action
`act I` to `C_I`. -/
theorem restrictAct_eq_restrictHomeomorph {A : Type*} {Γ : A → Type*} [∀ α, Group (Γ α)]
    {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)]
    (act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)) (C : ∀ I : Finset A, Set (T I))
    (hC : ∀ (I : Finset A) (g : (α : I) → Γ α) (x : T I), x ∈ C I → act I g x ∈ C I)
    (I : Finset A) :
    restrictAct act C hC I = (act I).restrictHomeomorph (C I)
      (fun g ↦ show Set.MapsTo (act I g) (C I) (C I) from fun _ hx ↦ hC I g _ hx) := by
  ext g x
  rw [coe_restrictAct_apply, MonoidHom.restrictHomeomorph_apply_coe]

/-- A point `x` of an invariant subset `C_I ⊆ X_I` is fixed by `g ∈ Γ_I` acting on `C_I`
through `TauCeti.ImplicitAtlas.restrictAct` if and only if it is fixed by `g` acting on
`X_I`. -/
@[simp]
theorem restrictAct_apply_eq_self_iff {A : Type*} {Γ : A → Type*} [∀ α, Group (Γ α)]
    {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)]
    {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)} {C : ∀ I : Finset A, Set (T I)}
    {hC : ∀ (I : Finset A) (g : (α : I) → Γ α) (x : T I), x ∈ C I → act I g x ∈ C I}
    {I : Finset A} {g : (α : I) → Γ α} {x : C I} :
    restrictAct act C hC I g x = x ↔ act I g x = x := by
  rw [restrictAct_eq_restrictHomeomorph, MonoidHom.restrictHomeomorph_apply_eq_self_iff]

section Ext

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {d : ℤ}

/-- Two atlases on `X` with the same base identification, Kuranishi maps, regular loci and
footprint maps are equal. -/
@[ext (iff := false)]
theorem Core.ext {𝒜 𝒜' : ImplicitAtlas.Core Γ E ρ T act X}
    (hb : 𝒜.baseHomeomorph = 𝒜'.baseHomeomorph) (hk : 𝒜.kuranishi = 𝒜'.kuranishi)
    (hr : 𝒜.regLocus = 𝒜'.regLocus)
    (hf : ∀ ⦃I J : Finset A⦄ (h : I ⊆ J) (x : kuranishiZeroSet 𝒜.kuranishi I J),
      𝒜.footprintMap h x = 𝒜'.footprintMap h ⟨x.val, hk ▸ x.property⟩) :
    𝒜 = 𝒜' := by
  cases 𝒜
  cases 𝒜'
  dsimp only at hb hk hr hf
  subst hb hr hk
  congr
  funext I J h x
  exact hf h x

/-- An implicit atlas is determined by its data other than the local product model. -/
theorem toCore_injective :
    Function.Injective
      (toCore : ImplicitAtlas Γ E ρ T act X d → ImplicitAtlas.Core Γ E ρ T act X) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl
  rfl

-- An `abbrev`, so that rewriting with lemmas about an open `⟨s, hs⟩` given by `hs : IsOpen s`,
-- such as those of `IsOpen.sheafRestrictPushforwardExtend`, sees through it; `simp` reduces its
-- coercion and its membership by `TopologicalSpace.Opens.coe_mk` and `Opens.mem_mk`.
/-- The regular footprint `V_I = 𝒜.footprint I` of an atlas core, as an open of `X`. -/
abbrev Core.footprintOpens (𝒜 : ImplicitAtlas.Core Γ E ρ T act X) (I : Finset A) :
    TopologicalSpace.Opens X :=
  ⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩

theorem Core.coe_footprintOpens (𝒜 : ImplicitAtlas.Core Γ E ρ T act X) (I : Finset A) :
    (𝒜.footprintOpens I : Set X) = 𝒜.footprint I :=
  rfl

/-- The regular footprints `V_I`, as opens of `X`, cover `X`. -/
theorem Core.iSup_footprintOpens_eq_top (𝒜 : ImplicitAtlas.Core Γ E ρ T act X) :
    ⨆ I, 𝒜.footprintOpens I = ⊤ :=
  SetLike.coe_injective <| by simpa using 𝒜.iUnion_footprint

namespace Core

variable (𝒜 : ImplicitAtlas.Core Γ E ρ T act X)

/-- The action of `Γ_I` on the regular locus `X_I^reg` by homeomorphisms: the restriction
`TauCeti.ImplicitAtlas.restrictAct` of its action on `X_I`, which maps `X_I^reg` to itself
(`TauCeti.ImplicitAtlas.Core.act_mem_regLocus`). -/
def regLocusAct (I : Finset A) : ((α : I) → Γ α) →* (𝒜.regLocus I ≃ₜ 𝒜.regLocus I) :=
  restrictAct act 𝒜.regLocus 𝒜.act_mem_regLocus I

/-- The action of `Γ_I` on `X_I^reg` is the restriction of its action on `X_I`. -/
theorem regLocusAct_def (I : Finset A) :
    𝒜.regLocusAct I = restrictAct act 𝒜.regLocus 𝒜.act_mem_regLocus I :=
  (rfl)

/-- An element `g` of `Γ_I` acts on `X_I^reg` as it acts on `X_I`. -/
@[simp]
theorem coe_regLocusAct_apply (I : Finset A) (g : (α : I) → Γ α) (x : 𝒜.regLocus I) :
    (𝒜.regLocusAct I g x : T I) = act I g x := by
  rw [regLocusAct_def, coe_restrictAct_apply]

/-- A point of `X_I^reg` is fixed by `g ∈ Γ_I` acting on `X_I^reg` if and only if it is fixed
by `g` acting on `X_I`. -/
@[simp]
theorem regLocusAct_apply_eq_self_iff {I : Finset A} {g : (α : I) → Γ α} {x : 𝒜.regLocus I} :
    𝒜.regLocusAct I g x = x ↔ act I g x = x := by
  rw [regLocusAct_def, restrictAct_apply_eq_self_iff]

end Core

end Ext

end ImplicitAtlas

end TauCeti

end
