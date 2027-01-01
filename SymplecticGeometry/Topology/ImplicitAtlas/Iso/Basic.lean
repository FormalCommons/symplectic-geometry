/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Iso

/-!
# Isomorphisms of implicit atlases that are the identity on groups and obstruction spaces

Tau Ceti's isomorphism of implicit atlases (`TauCeti.ImplicitAtlas.Core.Iso`) identifies the
isotropy groups `Γ_α`, the obstruction spaces `E_α` and the thickenings `X_I` of two atlases on
the same space `X`. When the two atlases share their isotropy groups and obstruction
representations, as do an atlas and one built from it by restricting, transporting or
relabelling, the identifications of groups and obstruction spaces are usually identities. Then
the data of an isomorphism are the homeomorphisms `Φ_I : X_I ≃ₜ X'_I` of the thickenings alone,
subject to `Φ_I ∘ g = g ∘ Φ_I`, `s'_α ∘ Φ_I = s_α`, `Φ_I(X_I^reg) = X'_I^reg`, and the
compatibilities with the base homeomorphisms and the footprint maps.

* `TauCeti.ImplicitAtlas.Core.Iso.ofThickeningHomeomorph`: the isomorphism given by such a family
  `Φ_I`, whose isomorphisms of groups and of obstruction spaces are `MulEquiv.refl` and
  `LinearEquiv.refl` by definition (`ofThickeningHomeomorph_groupEquiv`,
  `ofThickeningHomeomorph_obstructionEquiv`). These are the hypotheses that the virtual complex
  of an isomorphism and the shrinking of an isomorphism ask for.
* `TauCeti.ImplicitAtlas.Core.Iso.ofEq`: equal atlases are isomorphic by identities, which
  identifies atlases that are equal by a theorem and not by definition. The composite of an
  isomorphism with it, on either side, has the same isomorphisms of groups and of obstruction
  spaces and the same homeomorphisms of thickenings as the isomorphism
  (`TauCeti.ImplicitAtlas.Core.Iso.ofEq_trans_groupEquiv`,
  `TauCeti.ImplicitAtlas.Core.Iso.trans_ofEq_groupEquiv` and their analogues).
* `TauCeti.ImplicitAtlas.Core.Iso.symm_groupEquiv_eq_refl`,
  `TauCeti.ImplicitAtlas.Core.Iso.trans_groupEquiv_eq_refl` and their analogues for obstruction
  spaces: the inverse of such an isomorphism, and the composite of two, are again identities on
  groups and obstruction spaces.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 3.1.1
  and Section 5.2.
-/

public section

namespace TauCeti.ImplicitAtlas.Core.Iso

variable {A : Type*} [DecidableEq A] {X : Type*} [TopologicalSpace X]
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type*} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {𝒜' : ImplicitAtlas.Core Γ E ρ T' act' X}

/-- The **isomorphism of implicit atlases with the same isotropy groups and obstruction
representations** given by homeomorphisms `Φ_I : X_I ≃ₜ X'_I` of the thickenings that commute with
the actions of `Γ_I`, lie over the identity of `X` at `I = ∅`, satisfy `s'_α ∘ Φ_I = s_α`, carry
`X_I^reg` onto `X'_I^reg`, and satisfy `ψ'_IJ ∘ Φ_J = Φ_I ∘ ψ_IJ` on the zero sets. Its
isomorphisms of isotropy groups and of obstruction spaces are identities. -/
def ofThickeningHomeomorph (Φ : ∀ I, T I ≃ₜ T' I)
    (thickeningHomeomorph_act : ∀ I g x, Φ I (act I g x) = act' I g (Φ I x))
    (baseHomeomorph_thickeningHomeomorph :
      ∀ x, 𝒜'.baseHomeomorph (Φ ∅ x) = 𝒜.baseHomeomorph x)
    (kuranishi_thickeningHomeomorph : ∀ I α x, 𝒜'.kuranishi I α (Φ I x) = 𝒜.kuranishi I α x)
    (thickeningHomeomorph_mem_regLocus_iff :
      ∀ I x, Φ I x ∈ 𝒜'.regLocus I ↔ x ∈ 𝒜.regLocus I)
    (footprintMap_thickeningHomeomorph : ∀ ⦃I J : Finset A⦄ (h : I ⊆ J)
      (x : kuranishiZeroSet 𝒜.kuranishi I J) (hx : Φ J x ∈ kuranishiZeroSet 𝒜'.kuranishi I J),
      𝒜'.footprintMap h ⟨Φ J x, hx⟩ = Φ I (𝒜.footprintMap h x)) :
    𝒜.Iso 𝒜' where
  groupEquiv _ := MulEquiv.refl _
  obstructionEquiv _ := LinearEquiv.refl ℝ _
  obstructionEquiv_rep _ _ _ := rfl
  thickeningHomeomorph := Φ
  thickeningHomeomorph_act := thickeningHomeomorph_act
  baseHomeomorph_thickeningHomeomorph := baseHomeomorph_thickeningHomeomorph
  kuranishi_thickeningHomeomorph := kuranishi_thickeningHomeomorph
  thickeningHomeomorph_mem_regLocus_iff := thickeningHomeomorph_mem_regLocus_iff
  footprintMap_thickeningHomeomorph := footprintMap_thickeningHomeomorph

section OfEq

variable {𝒜₀ : ImplicitAtlas.Core Γ E ρ T act X}

/-- Equal atlases are isomorphic by identities: the isomorphism whose homeomorphisms of
thickenings, isomorphisms of isotropy groups and isomorphisms of obstruction spaces are
identities. -/
def ofEq (h : 𝒜 = 𝒜₀) : 𝒜.Iso 𝒜₀ :=
  ofThickeningHomeomorph (fun I ↦ Homeomorph.refl (T I)) (fun _ _ _ ↦ rfl)
    (by subst h; intros; rfl) (by subst h; intros; rfl) (by subst h; intros; rfl)
    (by subst h; intros; rfl)

@[simp]
theorem ofEq_groupEquiv (h : 𝒜 = 𝒜₀) (α : A) : (ofEq h).groupEquiv α = MulEquiv.refl _ :=
  (rfl)

@[simp]
theorem ofEq_obstructionEquiv (h : 𝒜 = 𝒜₀) (α : A) :
    (ofEq h).obstructionEquiv α = LinearEquiv.refl ℝ _ :=
  (rfl)

@[simp]
theorem ofEq_thickeningHomeomorph (h : 𝒜 = 𝒜₀) (I : Finset A) :
    (ofEq h).thickeningHomeomorph I = Homeomorph.refl (T I) :=
  (rfl)

variable (𝒜) in
@[simp]
theorem ofEq_rfl : ofEq (rfl : 𝒜 = 𝒜) = refl 𝒜 := by
  ext <;> simp

/-! Composing with `ofEq` on either side changes none of the isomorphisms of groups and
obstruction spaces, nor the homeomorphisms of thickenings. The atlas `𝒜₁` at the other end may
have other isotropy groups and obstruction spaces. These lemmas are not `@[simp]`: `simp` first
rewrites their left sides by `trans_groupEquiv` and its analogues into composites with
identities. They serve where an isomorphism of atlases is read through equalities of atlases that
hold only by a theorem. -/

variable {Γ₁ : A → Type*} [∀ α, Group (Γ₁ α)] [∀ α, Finite (Γ₁ α)]
  {E₁ : A → Type*} [∀ α, NormedAddCommGroup (E₁ α)] [∀ α, NormedSpace ℝ (E₁ α)]
  [∀ α, FiniteDimensional ℝ (E₁ α)] {ρ₁ : ∀ α, Representation ℝ (Γ₁ α) (E₁ α)}
  {T₁ : Finset A → Type*} [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  {act₁ : ∀ I : Finset A, ((α : I) → Γ₁ α) →* (T₁ I ≃ₜ T₁ I)}
  {𝒜₁ : ImplicitAtlas.Core Γ₁ E₁ ρ₁ T₁ act₁ X}

theorem ofEq_trans_groupEquiv (h : 𝒜 = 𝒜₀) (Φ : 𝒜₀.Iso 𝒜₁) (α : A) :
    ((ofEq h).trans Φ).groupEquiv α = Φ.groupEquiv α := by
  ext
  simp

theorem ofEq_trans_obstructionEquiv (h : 𝒜 = 𝒜₀) (Φ : 𝒜₀.Iso 𝒜₁) (α : A) :
    ((ofEq h).trans Φ).obstructionEquiv α = Φ.obstructionEquiv α := by
  rw [trans_obstructionEquiv, ofEq_obstructionEquiv, LinearEquiv.refl_trans]

theorem ofEq_trans_thickeningHomeomorph (h : 𝒜 = 𝒜₀) (Φ : 𝒜₀.Iso 𝒜₁) (I : Finset A) :
    ((ofEq h).trans Φ).thickeningHomeomorph I = Φ.thickeningHomeomorph I := by
  ext
  simp

theorem trans_ofEq_groupEquiv (Φ : 𝒜₁.Iso 𝒜) (h : 𝒜 = 𝒜₀) (α : A) :
    (Φ.trans (ofEq h)).groupEquiv α = Φ.groupEquiv α := by
  ext
  simp

theorem trans_ofEq_obstructionEquiv (Φ : 𝒜₁.Iso 𝒜) (h : 𝒜 = 𝒜₀) (α : A) :
    (Φ.trans (ofEq h)).obstructionEquiv α = Φ.obstructionEquiv α := by
  rw [trans_obstructionEquiv, ofEq_obstructionEquiv, LinearEquiv.trans_refl]

theorem trans_ofEq_thickeningHomeomorph (Φ : 𝒜₁.Iso 𝒜) (h : 𝒜 = 𝒜₀) (I : Finset A) :
    (Φ.trans (ofEq h)).thickeningHomeomorph I = Φ.thickeningHomeomorph I := by
  ext
  simp

end OfEq

variable {T'' : Finset A → Type*} [∀ I, TopologicalSpace (T'' I)] [∀ I, T2Space (T'' I)]
  {act'' : ∀ I : Finset A, ((α : I) → Γ α) →* (T'' I ≃ₜ T'' I)}
  {𝒜'' : ImplicitAtlas.Core Γ E ρ T'' act'' X}

/-- The isomorphisms of isotropy groups of the inverse of an isomorphism of atlases are
identities when those of the isomorphism are. -/
theorem symm_groupEquiv_eq_refl {Φ : 𝒜.Iso 𝒜'} (hg : ∀ α, Φ.groupEquiv α = MulEquiv.refl _)
    (α : A) : Φ.symm.groupEquiv α = MulEquiv.refl _ := by
  rw [symm_groupEquiv, hg, MulEquiv.refl_symm]

/-- The isomorphisms of obstruction spaces of the inverse of an isomorphism of atlases are
identities when those of the isomorphism are. -/
theorem symm_obstructionEquiv_eq_refl {Φ : 𝒜.Iso 𝒜'}
    (hE : ∀ α, Φ.obstructionEquiv α = LinearEquiv.refl ℝ _) (α : A) :
    Φ.symm.obstructionEquiv α = LinearEquiv.refl ℝ _ := by
  rw [symm_obstructionEquiv, hE, LinearEquiv.refl_symm]

/-- The isomorphisms of isotropy groups of a composite of isomorphisms of atlases are identities
when those of both factors are. -/
theorem trans_groupEquiv_eq_refl {Φ : 𝒜.Iso 𝒜'} {Ψ : 𝒜'.Iso 𝒜''}
    (hΦ : ∀ α, Φ.groupEquiv α = MulEquiv.refl _) (hΨ : ∀ α, Ψ.groupEquiv α = MulEquiv.refl _)
    (α : A) : (Φ.trans Ψ).groupEquiv α = MulEquiv.refl _ := by
  rw [trans_groupEquiv, hΦ, hΨ]
  ext
  simp

/-- The isomorphisms of obstruction spaces of a composite of isomorphisms of atlases are
identities when those of both factors are. -/
theorem trans_obstructionEquiv_eq_refl {Φ : 𝒜.Iso 𝒜'} {Ψ : 𝒜'.Iso 𝒜''}
    (hΦ : ∀ α, Φ.obstructionEquiv α = LinearEquiv.refl ℝ _)
    (hΨ : ∀ α, Ψ.obstructionEquiv α = LinearEquiv.refl ℝ _) (α : A) :
    (Φ.trans Ψ).obstructionEquiv α = LinearEquiv.refl ℝ _ := by
  rw [trans_obstructionEquiv, hΦ, hΨ, LinearEquiv.refl_trans]

variable (Φ : ∀ I, T I ≃ₜ T' I)
  (hact : ∀ I g x, Φ I (act I g x) = act' I g (Φ I x))
  (hbase : ∀ x, 𝒜'.baseHomeomorph (Φ ∅ x) = 𝒜.baseHomeomorph x)
  (hkur : ∀ I α x, 𝒜'.kuranishi I α (Φ I x) = 𝒜.kuranishi I α x)
  (hreg : ∀ I x, Φ I x ∈ 𝒜'.regLocus I ↔ x ∈ 𝒜.regLocus I)
  (hfoot : ∀ ⦃I J : Finset A⦄ (h : I ⊆ J)
    (x : kuranishiZeroSet 𝒜.kuranishi I J) (hx : Φ J x ∈ kuranishiZeroSet 𝒜'.kuranishi I J),
    𝒜'.footprintMap h ⟨Φ J x, hx⟩ = Φ I (𝒜.footprintMap h x))

/-- The isomorphisms of isotropy groups of `ofThickeningHomeomorph` are identities. -/
@[simp]
theorem ofThickeningHomeomorph_groupEquiv (α : A) :
    (ofThickeningHomeomorph Φ hact hbase hkur hreg hfoot).groupEquiv α = MulEquiv.refl _ :=
  (rfl)

/-- The isomorphisms of obstruction spaces of `ofThickeningHomeomorph` are identities. -/
@[simp]
theorem ofThickeningHomeomorph_obstructionEquiv (α : A) :
    (ofThickeningHomeomorph Φ hact hbase hkur hreg hfoot).obstructionEquiv α =
      LinearEquiv.refl ℝ _ :=
  (rfl)

/-- The homeomorphisms of the thickenings of `ofThickeningHomeomorph` are the given ones. -/
@[simp]
theorem ofThickeningHomeomorph_thickeningHomeomorph (I : Finset A) :
    (ofThickeningHomeomorph Φ hact hbase hkur hreg hfoot).thickeningHomeomorph I = Φ I :=
  (rfl)

end TauCeti.ImplicitAtlas.Core.Iso

end
