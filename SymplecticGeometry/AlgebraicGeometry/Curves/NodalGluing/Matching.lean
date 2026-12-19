/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Diffeomorph.Sigma
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic

/-!
# Isomorphisms of nodal curves from a matching of components, flag pairs and marks

Tau Ceti's isomorphisms `TauCeti.NodalGluing.Iso` of nodal curves presented by flag-pair data are
diffeomorphisms of the normalizations that carry flag pairs exactly to flag pairs. This file builds
them from combinatorial data that keep each component with its charts: an equivalence
`σ : ι ≃ ι'` of components with a diffeomorphism `e i : X i ≃ₘ^n⟮I, I⟯ X' (σ i)` of each
component onto its partner, and an equivalence `φ : Flag ≃ Flag'` of flag pairs such that the
two points of the flag pair `f` go to the two points of the flag pair `φ f`, in either order. The
diffeomorphism of the normalizations is `Diffeomorph.sigmaCongr σ e`. With a permutation of the
auxiliary labels that matches the marks, this gives an arrow `TauCeti.NodalGluing.AuxiliaryIso`,
that is an arrow of the groupoid `unorderedAuxiliaryIsomorphismGroupoid` of bundled curves.

This is the converse of the restriction of an isomorphism to the components,
`TauCeti.NodalGluing.Iso.componentDiffeomorph`: the isomorphism built here acts on the components
by `σ` (`Iso.vertexEquiv_ofMatching`) and on the flag pairs by `φ` (`Iso.edgeEquiv_ofMatching`).

The flag pairs may also be matched branch by branch: a bijection `ψ : Flag × Bool ≃ Flag' × Bool`
that commutes with exchanging the two branches of a node, such as the map of darts of an
isomorphism of Serre graphs, with `Diffeomorph.sigmaCongr σ e` carrying the flag point of each
branch `p` to that of `ψ p`, gives the isomorphism `Iso.ofBranchEquiv`, whose map of branches is
`ψ` (`Iso.branchEquiv_ofBranchEquiv`). A matching of flag pairs determines such a bijection of
branches, and `Iso.ofMatching` is defined as the isomorphism `Iso.ofBranchEquiv` that it gives.

## Main definitions

* `TauCeti.NodalGluing.Iso.ofMatching`: the isomorphism of nodal curves from a matching of
  components and of flag pairs.
* `TauCeti.NodalGluing.Iso.ofBranchEquiv`: the isomorphism of nodal curves from a matching of
  components and of branches.
* `TauCeti.NodalGluing.AuxiliaryIso.ofMatching`: the arrow with unordered auxiliary marks from a
  matching of components, of flag pairs and of marks.

## References

* Joel W. Robbin and Dietmar A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006), 611–699, §3, for isomorphisms of nodal curves.
-/

public noncomputable section

open scoped Manifold ContDiff

namespace TauCeti.NodalGluing

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X}

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  {ι' Flag' : Type*} {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)]
  [∀ i, ChartedSpace H (X' i)] {d' : FlagPairData ι' Flag' X'}

namespace Iso

variable {σ : ι ≃ ι'} {e : ∀ i, X i ≃ₘ^n⟮I, I⟯ X' (σ i)} {φ : Flag ≃ Flag'}

section OfBranchEquiv

variable {ψ : Flag × Bool ≃ Flag' × Bool}

/-- **An isomorphism of nodal curves from a matching of components and branches.** For an
equivalence of components `σ : ι ≃ ι'`, diffeomorphisms `e i : X i ≃ₘ^n⟮I, I⟯ X' (σ i)`, and a
bijection of branches `ψ` that commutes with exchanging the two branches of a node, such that
`Diffeomorph.sigmaCongr σ e` carries the flag point of each branch `p` to the flag point of `ψ p`,
the diffeomorphism `Diffeomorph.sigmaCongr σ e` is an isomorphism of the nodal curves. -/
def ofBranchEquiv (σ : ι ≃ ι') (e : ∀ i, X i ≃ₘ^n⟮I, I⟯ X' (σ i)) (ψ : Flag × Bool ≃ Flag' × Bool)
    (hψ : ∀ p, ψ (p.1, !p.2) = ((ψ p).1, !(ψ p).2))
    (h : ∀ p, Diffeomorph.sigmaCongr σ e (flagPoint d p) = flagPoint d' (ψ p)) :
    Iso I n d d' where
  toDiffeomorph := Diffeomorph.sigmaCongr σ e
  flagRel_apply_iff' x y := by
    refine ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
    · obtain ⟨q, hx, hy⟩ := flagRel_iff_exists_flagPoint.mp hxy
      obtain ⟨p, rfl⟩ := ψ.surjective q
      rw [← h] at hx
      obtain rfl := EquivLike.injective _ hx
      refine flagRel_iff_exists_flagPoint.mpr ⟨p, rfl, EquivLike.injective
        (Diffeomorph.sigmaCongr σ e) ?_⟩
      rw [hy, h, hψ]
    · obtain ⟨p, rfl, rfl⟩ := flagRel_iff_exists_flagPoint.mp hxy
      rw [h, h, hψ, flagRel_flagPoint_iff]

variable (hψ : ∀ p, ψ (p.1, !p.2) = ((ψ p).1, !(ψ p).2))
  (h : ∀ p, Diffeomorph.sigmaCongr σ e (flagPoint d p) = flagPoint d' (ψ p))

/-- The isomorphism from a matching of components and branches sends the point `x` of the
component `i` to the point `e i x` of the component `σ i`. -/
@[simp]
theorem ofBranchEquiv_apply (x : Σ i, X i) : ofBranchEquiv σ e ψ hψ h x = ⟨σ x.1, e x.1 x.2⟩ :=
  Diffeomorph.sigmaCongr_apply σ e x

/-- The underlying diffeomorphism of the isomorphism from a matching of components and branches
is `Diffeomorph.sigmaCongr σ e`. -/
@[simp]
theorem toDiffeomorph_ofBranchEquiv :
    (ofBranchEquiv σ e ψ hψ h).toDiffeomorph = Diffeomorph.sigmaCongr σ e :=
  (rfl)

/-- The isomorphism from a matching of components and branches acts on the branches by `ψ`. -/
@[simp]
theorem branchEquiv_ofBranchEquiv : (ofBranchEquiv σ e ψ hψ h).branchEquiv = ψ :=
  Equiv.ext fun p ↦ ((ofBranchEquiv σ e ψ hψ h).branchEquiv_apply_eq_iff _ _).mpr <| by
    rw [← h, ← toDiffeomorph_ofBranchEquiv hψ h, coe_toDiffeomorph]

/-- When the components are connected, the isomorphism from a matching of components and branches
acts on the components by `σ`. -/
@[simp]
theorem vertexEquiv_ofBranchEquiv [∀ i, ConnectedSpace (X i)] [∀ i, ConnectedSpace (X' i)] :
    (ofBranchEquiv σ e ψ hψ h).vertexEquiv = σ :=
  Equiv.ext fun i ↦ by
    obtain ⟨x⟩ := ConnectedSpace.toNonempty (α := X i)
    rw [← fst_apply (ofBranchEquiv σ e ψ hψ h) ⟨i, x⟩, ofBranchEquiv_apply]

end OfBranchEquiv

/-- The branch of the flag pair `φ p.1` onto whose flag point `Diffeomorph.sigmaCongr σ e`
carries the flag point of `p`. -/
private def matchBranch
    (h : ∀ p : Flag × Bool, ∃ b, Diffeomorph.sigmaCongr σ e (flagPoint d p) =
      flagPoint d' (φ p.1, b)) (p : Flag × Bool) : Bool :=
  (h p).choose

private theorem sigmaCongr_flagPoint
    (h : ∀ p : Flag × Bool, ∃ b, Diffeomorph.sigmaCongr σ e (flagPoint d p) =
      flagPoint d' (φ p.1, b)) (p : Flag × Bool) :
    Diffeomorph.sigmaCongr σ e (flagPoint d p) = flagPoint d' (φ p.1, matchBranch h p) :=
  (h p).choose_spec

/-- The two branches of a node go to the two branches of a node. -/
private theorem matchBranch_injective
    (h : ∀ p : Flag × Bool, ∃ b, Diffeomorph.sigmaCongr σ e (flagPoint d p) =
      flagPoint d' (φ p.1, b)) (f : Flag) :
    Function.Injective fun b ↦ matchBranch h (f, b) := by
  intro b b' hb
  have : flagPoint d (f, b) = flagPoint d (f, b') :=
    EquivLike.injective (Diffeomorph.sigmaCongr σ e) <| by
      rw [sigmaCongr_flagPoint h (f, b), sigmaCongr_flagPoint h (f, b')]
      exact congrArg (fun c ↦ flagPoint d' (φ f, c)) hb
  exact congrArg Prod.snd (flagPoint_injective d this)

private theorem matchBranch_not
    (h : ∀ p : Flag × Bool, ∃ b, Diffeomorph.sigmaCongr σ e (flagPoint d p) =
      flagPoint d' (φ p.1, b)) (p : Flag × Bool) :
    matchBranch h (p.1, !p.2) = !matchBranch h p := by
  have := (matchBranch_injective h p.1).ne (Bool.not_ne_self p.2)
  revert this
  cases matchBranch h (p.1, !p.2) <;> cases matchBranch h p <;> simp

/-- Every flag point of `d'` is the image of a flag point of `d`. -/
private theorem exists_sigmaCongr_flagPoint_eq
    (h : ∀ p : Flag × Bool, ∃ b, Diffeomorph.sigmaCongr σ e (flagPoint d p) =
      flagPoint d' (φ p.1, b)) (q : Flag' × Bool) :
    ∃ p : Flag × Bool, Diffeomorph.sigmaCongr σ e (flagPoint d p) = flagPoint d' q := by
  obtain ⟨b, hb⟩ := (Finite.injective_iff_surjective.mp (matchBranch_injective h (φ.symm q.1)))
    q.2
  refine ⟨(φ.symm q.1, b), ?_⟩
  rw [sigmaCongr_flagPoint h, Equiv.apply_symm_apply]
  exact congrArg (fun c ↦ flagPoint d' (q.1, c)) hb

/-- The bijection of branches that sends the branch `p` to the branch `matchBranch h p` of the
flag pair `φ p.1`. -/
private def matchBranchEquiv
    (h : ∀ p : Flag × Bool, ∃ b, Diffeomorph.sigmaCongr σ e (flagPoint d p) =
      flagPoint d' (φ p.1, b)) : Flag × Bool ≃ Flag' × Bool :=
  Equiv.ofBijective (fun p ↦ (φ p.1, matchBranch h p))
    ⟨fun p q hpq ↦ flagPoint_injective d <| EquivLike.injective (Diffeomorph.sigmaCongr σ e) <| by
      rw [sigmaCongr_flagPoint h, sigmaCongr_flagPoint h]
      exact congrArg (flagPoint d') hpq,
    fun q ↦ (exists_sigmaCongr_flagPoint_eq h q).imp fun p hp ↦
      flagPoint_injective d' (by rw [← sigmaCongr_flagPoint h, hp])⟩

private theorem matchBranchEquiv_apply
    (h : ∀ p : Flag × Bool, ∃ b, Diffeomorph.sigmaCongr σ e (flagPoint d p) =
      flagPoint d' (φ p.1, b)) (p : Flag × Bool) :
    matchBranchEquiv h p = (φ p.1, matchBranch h p) :=
  Equiv.ofBijective_apply _ _ _

private theorem matchBranchEquiv_not
    (h : ∀ p : Flag × Bool, ∃ b, Diffeomorph.sigmaCongr σ e (flagPoint d p) =
      flagPoint d' (φ p.1, b)) (p : Flag × Bool) :
    matchBranchEquiv h (p.1, !p.2) = ((matchBranchEquiv h p).1, !(matchBranchEquiv h p).2) := by
  rw [matchBranchEquiv_apply, matchBranchEquiv_apply, matchBranch_not]

private theorem sigmaCongr_flagPoint_eq_matchBranchEquiv
    (h : ∀ p : Flag × Bool, ∃ b, Diffeomorph.sigmaCongr σ e (flagPoint d p) =
      flagPoint d' (φ p.1, b)) (p : Flag × Bool) :
    Diffeomorph.sigmaCongr σ e (flagPoint d p) = flagPoint d' (matchBranchEquiv h p) := by
  rw [sigmaCongr_flagPoint h, matchBranchEquiv_apply]

/-- **An isomorphism of nodal curves from a matching of components and flag pairs.** For an
equivalence of components `σ : ι ≃ ι'`, diffeomorphisms `e i : X i ≃ₘ^n⟮I, I⟯ X' (σ i)`, and an
equivalence of flag pairs `φ : Flag ≃ Flag'` such that `Diffeomorph.sigmaCongr σ e` carries each
flag point of the flag pair `f` to a flag point of the flag pair `φ f`, the diffeomorphism
`Diffeomorph.sigmaCongr σ e` of the normalizations is an isomorphism of the nodal curves. -/
def ofMatching (σ : ι ≃ ι') (e : ∀ i, X i ≃ₘ^n⟮I, I⟯ X' (σ i)) (φ : Flag ≃ Flag')
    (h : ∀ p : Flag × Bool, ∃ b, Diffeomorph.sigmaCongr σ e (flagPoint d p) =
      flagPoint d' (φ p.1, b)) : Iso I n d d' :=
  ofBranchEquiv σ e (matchBranchEquiv h) (matchBranchEquiv_not h)
    (sigmaCongr_flagPoint_eq_matchBranchEquiv h)

private theorem ofMatching_eq_ofBranchEquiv
    (h : ∀ p : Flag × Bool, ∃ b, Diffeomorph.sigmaCongr σ e (flagPoint d p) =
      flagPoint d' (φ p.1, b)) :
    ofMatching σ e φ h = ofBranchEquiv σ e (matchBranchEquiv h)
      (matchBranchEquiv_not h) (sigmaCongr_flagPoint_eq_matchBranchEquiv h) :=
  rfl

/-- The isomorphism from a matching sends the point `x` of the component `i` to the point `e i x`
of the component `σ i`. -/
@[simp]
theorem ofMatching_apply
    (h : ∀ p : Flag × Bool, ∃ b, Diffeomorph.sigmaCongr σ e (flagPoint d p) =
      flagPoint d' (φ p.1, b)) (x : Σ i, X i) :
    ofMatching σ e φ h x = ⟨σ x.1, e x.1 x.2⟩ := by
  rw [ofMatching_eq_ofBranchEquiv, ofBranchEquiv_apply]

/-- The underlying diffeomorphism of the isomorphism from a matching is
`Diffeomorph.sigmaCongr σ e`. -/
@[simp]
theorem toDiffeomorph_ofMatching
    (h : ∀ p : Flag × Bool, ∃ b, Diffeomorph.sigmaCongr σ e (flagPoint d p) =
      flagPoint d' (φ p.1, b)) :
    (ofMatching σ e φ h).toDiffeomorph = Diffeomorph.sigmaCongr σ e := by
  rw [ofMatching_eq_ofBranchEquiv, toDiffeomorph_ofBranchEquiv]

/-- The isomorphism from a matching acts on the flag pairs by `φ`. -/
@[simp]
theorem edgeEquiv_ofMatching
    (h : ∀ p : Flag × Bool, ∃ b, Diffeomorph.sigmaCongr σ e (flagPoint d p) =
      flagPoint d' (φ p.1, b)) :
    (ofMatching σ e φ h).edgeEquiv = φ :=
  Equiv.ext fun f ↦ by
    rw [edgeEquiv_apply _ f false, ofMatching_eq_ofBranchEquiv, branchEquiv_ofBranchEquiv,
      matchBranchEquiv_apply]

/-- When the components are connected, the isomorphism from a matching acts on the components
by `σ`. -/
@[simp]
theorem vertexEquiv_ofMatching [∀ i, ConnectedSpace (X i)] [∀ i, ConnectedSpace (X' i)]
    (h : ∀ p : Flag × Bool, ∃ b, Diffeomorph.sigmaCongr σ e (flagPoint d p) =
      flagPoint d' (φ p.1, b)) :
    (ofMatching σ e φ h).vertexEquiv = σ := by
  rw [ofMatching_eq_ofBranchEquiv, vertexEquiv_ofBranchEquiv]

end Iso

namespace AuxiliaryIso

variable {N R : Type*} {m : Marking d (N ⊕ R)} {m' : Marking d' (N ⊕ R)}
  {σ : ι ≃ ι'} {e : ∀ i, X i ≃ₘ^n⟮I, I⟯ X' (σ i)} {φ : Flag ≃ Flag'}

/-- **An arrow with unordered auxiliary marks from a matching of components, flag pairs and
marks.** The isomorphism `Iso.ofMatching σ e φ h`, with a permutation `π` of the auxiliary labels,
is an arrow from `m` to `m'` when `Diffeomorph.sigmaCongr σ e` fixes each distinguished label and
carries the auxiliary mark `j` to the auxiliary mark `π j`. -/
def ofMatching (σ : ι ≃ ι') (e : ∀ i, X i ≃ₘ^n⟮I, I⟯ X' (σ i)) (φ : Flag ≃ Flag')
    (h : ∀ p : Flag × Bool, ∃ b, Diffeomorph.sigmaCongr σ e (flagPoint d p) =
      flagPoint d' (φ p.1, b)) (π : Equiv.Perm R)
    (hinl : ∀ a, Diffeomorph.sigmaCongr σ e (m.point (.inl a)) = m'.point (.inl a))
    (hinr : ∀ j, Diffeomorph.sigmaCongr σ e (m.point (.inr j)) = m'.point (.inr (π j))) :
    AuxiliaryIso I n m m' where
  toIso := Iso.ofMatching σ e φ h
  perm := π
  apply_inl' := hinl
  apply_inr' := hinr

variable (h : ∀ p : Flag × Bool, ∃ b, Diffeomorph.sigmaCongr σ e (flagPoint d p) =
    flagPoint d' (φ p.1, b)) (π : Equiv.Perm R)
  (hinl : ∀ a, Diffeomorph.sigmaCongr σ e (m.point (.inl a)) = m'.point (.inl a))
  (hinr : ∀ j, Diffeomorph.sigmaCongr σ e (m.point (.inr j)) = m'.point (.inr (π j)))

/-- The underlying isomorphism of the arrow from a matching is `Iso.ofMatching`. -/
@[simp]
theorem toIso_ofMatching : (ofMatching σ e φ h π hinl hinr).toIso = Iso.ofMatching σ e φ h :=
  (rfl)

/-- The permutation of the arrow from a matching is `π`. -/
@[simp]
theorem perm_ofMatching : (ofMatching σ e φ h π hinl hinr).perm = π :=
  (rfl)

/-- The arrow from a matching sends the point `x` of the component `i` to the point `e i x` of the
component `σ i`. -/
@[simp]
theorem ofMatching_apply (x : Σ i, X i) :
    ofMatching σ e φ h π hinl hinr x = ⟨σ x.1, e x.1 x.2⟩ :=
  Iso.ofMatching_apply h x

end AuxiliaryIso

end TauCeti.NodalGluing

end
