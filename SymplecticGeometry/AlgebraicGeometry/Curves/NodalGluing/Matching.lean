/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Diffeomorph.Sigma
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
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

Flag-pair data can also be carried along bijections `e i : X i ≃ Y i` of the components, keeping
the components and the flag pairs (`TauCeti.NodalGluing.FlagPairData.mapComponents`, with the
same Serre graph); when the `e i` are diffeomorphisms, `Iso.ofMatching` with the identities of
the components and of the flag pairs is an isomorphism onto the carried data
(`TauCeti.NodalGluing.Iso.toMapComponents`).

## Main definitions

* `TauCeti.NodalGluing.Iso.ofMatching`: the isomorphism of nodal curves from a matching of
  components and of flag pairs.
* `TauCeti.NodalGluing.Iso.ofBranchEquiv`: the isomorphism of nodal curves from a matching of
  components and of branches.
* `TauCeti.NodalGluing.AuxiliaryIso.ofMatching`: the arrow with unordered auxiliary marks from a
  matching of components, of flag pairs and of marks.
* `TauCeti.NodalGluing.FlagPairData.mapComponents`: flag-pair data carried along bijections of
  the components.
* `TauCeti.NodalGluing.Iso.toMapComponents`: the isomorphism onto flag-pair data carried along
  diffeomorphisms of the components.

## References

* Joel W. Robbin and Dietmar A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006), 611–699, §3, for isomorphisms of nodal curves.
-/

public noncomputable section

open scoped Manifold ContDiff

namespace TauCeti.NodalGluing

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X}

/-! ### Flag-pair data carried along maps of the components -/

namespace FlagPairData

variable {Y : ι → Type*}

/-- **Flag-pair data carried along bijections of the components.** The flag-pair data on the
components `Y i` with the same flag pairs and the same components as `d`, whose flag points are
the images under `e i : X i ≃ Y i` of those of `d`. -/
def mapComponents (d : FlagPairData ι Flag X) (e : ∀ i, X i ≃ Y i) : FlagPairData ι Flag Y where
  fst := d.fst
  snd := d.snd
  fstPt f := e _ (d.fstPt f)
  sndPt f := e _ (d.sndPt f)
  flagPointOf_injective' := by
    have h (p : Flag × Bool) : flagPointOf d.fst d.snd (fun f ↦ e _ (d.fstPt f))
        (fun f ↦ e _ (d.sndPt f)) p = Equiv.sigmaCongrRight e (flagPoint d p) := by
      obtain ⟨f, _ | _⟩ := p <;> simp [fstPoint_def, sndPoint_def]
    intro p q hpq
    rw [h, h] at hpq
    exact flagPoint_injective d ((Equiv.sigmaCongrRight e).injective hpq)

variable (d : FlagPairData ι Flag X) (e : ∀ i, X i ≃ Y i)

/-- Carrying flag-pair data along bijections of the components keeps the first components. -/
@[simp]
theorem fst_mapComponents : (d.mapComponents e).fst = d.fst :=
  (rfl)

/-- Carrying flag-pair data along bijections of the components keeps the second components. -/
@[simp]
theorem snd_mapComponents : (d.mapComponents e).snd = d.snd :=
  (rfl)

/-- The first point of a flag pair of the carried data is the image of its first point. -/
theorem fstPoint_mapComponents (f : Flag) :
    fstPoint (d.mapComponents e) f = ⟨d.fst f, e _ (d.fstPt f)⟩ :=
  -- `fstPoint` is not exposed; once unfolded, both sides agree by the definition above.
  fstPoint_def _ f

/-- The second point of a flag pair of the carried data is the image of its second point. -/
theorem sndPoint_mapComponents (f : Flag) :
    sndPoint (d.mapComponents e) f = ⟨d.snd f, e _ (d.sndPt f)⟩ :=
  sndPoint_def _ f

/-- The flag point of a branch of the carried data is the image of its flag point in `d`. -/
theorem flagPoint_mapComponents (p : Flag × Bool) :
    flagPoint (d.mapComponents e) p = ⟨(flagPoint d p).1, e _ (flagPoint d p).2⟩ := by
  obtain ⟨f, _ | _⟩ := p
  · rw [flagPoint_false, flagPoint_false, fstPoint_mapComponents, fstPoint_def]
  · rw [flagPoint_true, flagPoint_true, sndPoint_mapComponents, sndPoint_def]

/-- Carrying flag-pair data along bijections of the components does not change its Serre graph:
the flag points stay on the same components. -/
theorem serreGraph_mapComponents : serreGraph (d.mapComponents e) = serreGraph d := by
  simp only [serreGraph, flagPoint_mapComponents]

end FlagPairData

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

/-- The bijection of branches that sends the branch `p` to the branch `matchBranch h p` of the
flag pair `φ p.1`. -/
private def matchBranchEquiv
    (h : ∀ p : Flag × Bool, ∃ b, Diffeomorph.sigmaCongr σ e (flagPoint d p) =
      flagPoint d' (φ p.1, b)) : Flag × Bool ≃ Flag' × Bool :=
  Equiv.prodShear φ fun f ↦ Equiv.ofBijective _ (matchBranch_injective h f).bijective_of_finite

private theorem matchBranchEquiv_apply
    (h : ∀ p : Flag × Bool, ∃ b, Diffeomorph.sigmaCongr σ e (flagPoint d p) =
      flagPoint d' (φ p.1, b)) (p : Flag × Bool) :
    matchBranchEquiv h p = (φ p.1, matchBranch h p) :=
  rfl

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

/-- The isomorphism from a matching sends the point `x` of the component `i` to the point `e i x`
of the component `σ i`. -/
@[simp]
theorem ofMatching_apply
    (h : ∀ p : Flag × Bool, ∃ b, Diffeomorph.sigmaCongr σ e (flagPoint d p) =
      flagPoint d' (φ p.1, b)) (x : Σ i, X i) :
    ofMatching σ e φ h x = ⟨σ x.1, e x.1 x.2⟩ :=
  ofBranchEquiv_apply ..

/-- The underlying diffeomorphism of the isomorphism from a matching is
`Diffeomorph.sigmaCongr σ e`. -/
@[simp]
theorem toDiffeomorph_ofMatching
    (h : ∀ p : Flag × Bool, ∃ b, Diffeomorph.sigmaCongr σ e (flagPoint d p) =
      flagPoint d' (φ p.1, b)) :
    (ofMatching σ e φ h).toDiffeomorph = Diffeomorph.sigmaCongr σ e :=
  (rfl)

/-- The isomorphism from a matching acts on the flag pairs by `φ`. -/
@[simp]
theorem edgeEquiv_ofMatching
    (h : ∀ p : Flag × Bool, ∃ b, Diffeomorph.sigmaCongr σ e (flagPoint d p) =
      flagPoint d' (φ p.1, b)) :
    (ofMatching σ e φ h).edgeEquiv = φ :=
  Equiv.ext fun f ↦ by
    rw [edgeEquiv_apply _ f false, ofMatching, branchEquiv_ofBranchEquiv, matchBranchEquiv_apply]

/-- When the components are connected, the isomorphism from a matching acts on the components
by `σ`. -/
@[simp]
theorem vertexEquiv_ofMatching [∀ i, ConnectedSpace (X i)] [∀ i, ConnectedSpace (X' i)]
    (h : ∀ p : Flag × Bool, ∃ b, Diffeomorph.sigmaCongr σ e (flagPoint d p) =
      flagPoint d' (φ p.1, b)) :
    (ofMatching σ e φ h).vertexEquiv = σ :=
  vertexEquiv_ofBranchEquiv ..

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

namespace Iso

variable {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)] [∀ i, ChartedSpace H (Y i)]

/-- **The isomorphism onto flag-pair data carried along diffeomorphisms of the components.**
Diffeomorphisms `e i : X i ≃ₘ^n⟮I, I⟯ Y i` of the components give an isomorphism of `d` onto the
flag-pair data `d.mapComponents` carried along them, acting on each component by `e i`. -/
def toMapComponents (e : ∀ i, X i ≃ₘ^n⟮I, I⟯ Y i) :
    Iso I n d (d.mapComponents fun i ↦ (e i).toEquiv) :=
  ofMatching (Equiv.refl ι) e (Equiv.refl Flag) fun p ↦
    ⟨p.2, by simp [FlagPairData.flagPoint_mapComponents]⟩

/-- The isomorphism onto the carried flag-pair data sends the point `x` of the component `i` to
the point `e i x` of the component `i`. -/
@[simp]
theorem toMapComponents_apply (e : ∀ i, X i ≃ₘ^n⟮I, I⟯ Y i) (x : Σ i, X i) :
    toMapComponents (d := d) e x = ⟨x.1, e x.1 x.2⟩ :=
  ofMatching_apply ..

end Iso

end TauCeti.NodalGluing

end
