/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import SymplecticGeometry.Logic.Equiv.Subtype
public import SymplecticGeometry.Geometry.Symplectic.JHolomorphic.Energy.Surface
public import TauCeti.Combinatorics.DepthFirstForest.Basic
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import SymplecticGeometry.Combinatorics.ParentForest
import SymplecticGeometry.SetTheory.Cardinal.NatCard

/-!
# Sums over a family of spheres of functions that vanish on constant maps

In the limit of a sequence of Floer trajectories, the spheres that bubble off are arranged in
trees, and these trees are built from smaller ones by joining, hanging, grafting and contracting.
Each such construction may add or remove constant spheres, which carry no energy and no homology
class. What the construction keeps is therefore the sum, over the spheres, of any quantity that
vanishes on constant maps.

This file names that statement. For a finite family of maps `U : ι → OnePoint ℂ → M` and a
functional `D`, `SymplecticGeometry.Floer.HasSphereSum U D` says that every function `f` on maps
`OnePoint ℂ → M`, with values in an additive commutative monoid, that vanishes on the constant
maps has `∑ x, f (U x) = D f`. Over the empty family, it says that `D f = 0` for every such `f`:
this is how the constructions say that a piece carries nothing, such as a component of a limit
that has no tree of spheres.

A sum identity does not say which sphere of a tree is which sphere of its pieces. The finer
statement `SymplecticGeometry.Floer.HasSameSpheres U V` does: it gives a bijection between the
non-constant spheres of `U` and those of `V` under which the maps agree, and implies the sum
identity.

## Main definitions

* `SymplecticGeometry.Floer.HasSphereSum`: every function that vanishes on constant maps sums
  over the spheres `U` to `D f`.
* `SymplecticGeometry.Floer.HasSameSpheres`: a bijection between the non-constant spheres of two
  families under which the maps agree.
* `SymplecticGeometry.Floer.HasNonconstSphereBelow`: a vertex of a forest at which, or at one of
  whose descendants, some sphere is not constant.

## Main results

* `SymplecticGeometry.Floer.HasSphereSum.sum_eq`: the identity for one function `f`.
* `SymplecticGeometry.Floer.HasSphereSum.trans`: two such identities chained through a second
  family of spheres.
* `SymplecticGeometry.Floer.hasSphereSum_sumElim_iff`: a sum over one family of spheres together
  with several more families, indexed by `ι ⊕ Σ k, α k`, splits into the sums over each family.
* `SymplecticGeometry.Floer.HasSphereSum.sum_energy`: the energies of the spheres add up to the
  value of `D` at the energy, which vanishes on constant maps
  (`TauCeti.SmoothTwoForm.energy_const`).
* `SymplecticGeometry.Floer.hasSphereSum_iff_of_isEmpty`: over an empty family, the predicate says
  that `D f = 0` for every function `f` that vanishes on constant maps.
* `SymplecticGeometry.Floer.HasSameSpheres.hasSphereSum`: families with the same non-constant
  spheres have the same sums of functions that vanish on constant maps;
  `HasSameSpheres.hasSphereSum_sumElim_sigma` and `HasSameSpheres.hasSphereSum_sigma_subtype`
  split these sums over several families of spheres, and
  `HasSameSpheres.hasSphereSum_sigma_finset_sigma_subtype` and
  `HasSameSpheres.hasSphereSum_sumElim_sigma_finset_sigma_subtype` over families indexed by the
  elements of a finset and then, for each of them, by a predicate.
* `SymplecticGeometry.Floer.HasSameSpheres.trans`, `HasSameSpheres.sumElim`,
  `HasSameSpheres.sigma`: the identification composes and passes to disjoint unions.
* `SymplecticGeometry.Floer.hasSameSpheres_comp_of_injective`,
  `SymplecticGeometry.Floer.hasSameSpheres_sumElim_of_forall_const`,
  `SymplecticGeometry.Floer.hasSameSpheres_sumElim_of_forall_const_left`,
  `SymplecticGeometry.Floer.hasSameSpheres_subtype`: reindexing a family, and adding or
  removing constant spheres, keeps its non-constant spheres.
* `SymplecticGeometry.Floer.hasSameSpheres_sumElim_sigma_equiv`: several families of spheres,
  regrouped along an equivalence of their index types.
* `SymplecticGeometry.Floer.hasSameSpheres_sumElim_sigma_subtype`,
  `SymplecticGeometry.Floer.hasSameSpheres_sumElim_sigma_fiber`: several families of spheres,
  regrouped along a predicate or along the fibres of a map.
* `SymplecticGeometry.Floer.hasSameSpheres_sigma_subtype_of_forall_const`: the families of a
  predicate, when every sphere of the other families is constant.
* `SymplecticGeometry.Floer.hasSameSpheres_sumElim_sigma_union`: the families over two disjoint
  finsets, regrouped as one family over their union.
* `SymplecticGeometry.Floer.hasSameSpheres_sumElim_sigma_option`: the families indexed by
  `Option κ`, split into the family at `none` and those at `some k`.
* `SymplecticGeometry.Floer.hasSameSpheres_sumElim_sigma_isAncestor`: in a forest without cycles,
  the families at the descendants of a vertex, split into the family at the vertex and those at
  the descendants of each child, leaving out children below which every sphere is constant.
* `SymplecticGeometry.Floer.not_hasNonconstSphereBelow_iff_hasSameSpheres`,
  `SymplecticGeometry.Floer.hasSphereSum_of_not_hasNonconstSphereBelow`: a vertex has no
  non-constant sphere below it exactly when the spheres at it and at its descendants have the
  same non-constant spheres as an empty family; their sums then vanish.
* `SymplecticGeometry.Floer.hasSameSpheres_sumElim_assoc`: reassociating a disjoint union of
  three families of spheres.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public section

open scoped Manifold TauCeti.ComplexManifold

universe u

namespace SymplecticGeometry.Floer

variable {M ι κ : Type*}

/-- `HasSphereSum U D`: every function `f` on maps `OnePoint ℂ → M`, with values in an additive
commutative monoid `β : Type u`, that vanishes on the constant maps sums over the spheres `U` to
`D f`. The universe of `β` is a parameter `u` of the predicate. -/
def HasSphereSum [Fintype ι] (U : ι → OnePoint ℂ → M)
    (D : ∀ {β : Type u} [AddCommMonoid β], ((OnePoint ℂ → M) → β) → β) : Prop :=
  ∀ {β : Type u} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β), (∀ m, f (fun _ ↦ m) = 0) →
    ∑ x, f (U x) = D f

/-- `HasSphereSum U D` unfolded. -/
theorem hasSphereSum_iff [Fintype ι] {U : ι → OnePoint ℂ → M}
    {D : ∀ {β : Type u} [AddCommMonoid β], ((OnePoint ℂ → M) → β) → β} :
    HasSphereSum U D ↔ ∀ {β : Type u} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β),
      (∀ m, f (fun _ ↦ m) = 0) → ∑ x, f (U x) = D f :=
  Iff.rfl

/-- `HasSphereSum` for the spheres `u` together with the spheres `V k` of finitely many
families, indexed by `ι ⊕ Σ k, α k`: every function `f` that vanishes on constant maps has its
sum over `u` plus its sums over each family `V k` equal to `D f`. -/
theorem hasSphereSum_sumElim_iff [Fintype ι] [Fintype κ] {α : κ → Type*} [∀ k, Fintype (α k)]
    {u : ι → OnePoint ℂ → M} {V : (k : κ) → α k → OnePoint ℂ → M}
    {D : ∀ {β : Type u} [AddCommMonoid β], ((OnePoint ℂ → M) → β) → β} :
    HasSphereSum (Sum.elim u (Sigma.uncurry V)) D ↔
      ∀ {β : Type u} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β),
        (∀ m, f (fun _ ↦ m) = 0) → ∑ c, f (u c) + ∑ k, ∑ j, f (V k j) = D f := by
  simp only [hasSphereSum_iff, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_sigma, Sigma.uncurry]

namespace HasSphereSum

variable [Fintype ι] {U : ι → OnePoint ℂ → M}
  {D : ∀ {β : Type u} [AddCommMonoid β], ((OnePoint ℂ → M) → β) → β}

/-- The identity of `HasSphereSum U D` for one function `f` that vanishes on constant maps. -/
theorem sum_eq (h : HasSphereSum U D) {β : Type u} [AddCommMonoid β]
    (f : (OnePoint ℂ → M) → β) (hf : ∀ m, f (fun _ ↦ m) = 0) : ∑ x, f (U x) = D f :=
  h f hf

/-- If every function vanishing on constant maps has the same sum over the spheres `U` as over
the spheres `V`, and sums over `V` to `D f`, then it sums over `U` to `D f`. -/
theorem trans [Fintype κ] {V : κ → OnePoint ℂ → M}
    (hUV : HasSphereSum.{u} U fun f ↦ ∑ y, f (V y)) (hV : HasSphereSum V D) : HasSphereSum U D :=
  fun f hf ↦ (hUV f hf).trans (hV f hf)

/-- The energies of the spheres `U`, for any almost complex structures on `M` and on the sphere
and any orientation of the sphere, add up to the value of `D` at the energy, since a constant map
has energy zero. -/
theorem sum_energy {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (⊤ : ℕ∞) M] {D' : ∀ {β : Type} [AddCommMonoid β], ((OnePoint ℂ → M) → β) → β}
    (h : HasSphereSum U D') (ω : TauCeti.SmoothTwoForm I M)
    (J : TauCeti.SmoothAlmostComplexStructure I M)
    (j : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) (OnePoint ℂ))
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) (OnePoint ℂ) (Fin 2)) :
    ∑ x, ω.energy J j o (U x) = D' (ω.energy J j o) :=
  h.sum_eq _ TauCeti.SmoothTwoForm.energy_const

end HasSphereSum

/-- Over an empty family of spheres, `HasSphereSum U D` says that `D f = 0` for every function `f`
that vanishes on constant maps. -/
theorem hasSphereSum_iff_of_isEmpty [Fintype ι] [IsEmpty ι] {U : ι → OnePoint ℂ → M}
    {D : ∀ {β : Type u} [AddCommMonoid β], ((OnePoint ℂ → M) → β) → β} :
    HasSphereSum U D ↔ ∀ {β : Type u} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β),
      (∀ m, f (fun _ ↦ m) = 0) → D f = 0 := by
  simp only [hasSphereSum_iff, Finset.univ_eq_empty, Finset.sum_empty, eq_comm]

/-- Over an empty family of spheres, `D f = 0` for every function `f` that vanishes on constant
maps. -/
theorem HasSphereSum.eq_zero_of_isEmpty [Fintype ι] [IsEmpty ι] {U : ι → OnePoint ℂ → M}
    {D : ∀ {β : Type u} [AddCommMonoid β], ((OnePoint ℂ → M) → β) → β} (h : HasSphereSum U D)
    {β : Type u} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β) (hf : ∀ m, f (fun _ ↦ m) = 0) :
    D f = 0 :=
  hasSphereSum_iff_of_isEmpty.1 h f hf

/-! ### Identifying the non-constant spheres of two families -/

/-- `HasSameSpheres U V`: the non-constant spheres of the family `U` correspond one to one to
the non-constant spheres of the family `V`, by a bijection `e` with `V (e x) = U x`. The constant
spheres of either family are ignored. -/
def HasSameSpheres (U : ι → OnePoint ℂ → M) (V : κ → OnePoint ℂ → M) : Prop :=
  ∃ e : {x // ∀ m, U x ≠ fun _ ↦ m} ≃ {y // ∀ m, V y ≠ fun _ ↦ m}, ∀ x, V (e x) = U x

/-- `HasSameSpheres U V` unfolded. -/
theorem hasSameSpheres_iff {U : ι → OnePoint ℂ → M} {V : κ → OnePoint ℂ → M} :
    HasSameSpheres U V ↔
      ∃ e : {x // ∀ m, U x ≠ fun _ ↦ m} ≃ {y // ∀ m, V y ≠ fun _ ↦ m}, ∀ x, V (e x) = U x :=
  Iff.rfl

/-- Two families of spheres that are both constant have the same non-constant spheres, namely
none. -/
theorem hasSameSpheres_of_forall_const {U : ι → OnePoint ℂ → M} {V : κ → OnePoint ℂ → M}
    (hU : ∀ x, ∃ m, U x = fun _ ↦ m) (hV : ∀ y, ∃ m, V y = fun _ ↦ m) : HasSameSpheres U V := by
  have : IsEmpty {x // ∀ m, U x ≠ fun _ ↦ m} :=
    ⟨fun x ↦ (hU x.val).elim fun m hm ↦ x.property m hm⟩
  have : IsEmpty {y // ∀ m, V y ≠ fun _ ↦ m} :=
    ⟨fun y ↦ (hV y.val).elim fun m hm ↦ y.property m hm⟩
  exact ⟨Equiv.equivOfIsEmpty _ _, fun x ↦ isEmptyElim x⟩

/-- A family of spheres has the same non-constant spheres as an empty family exactly when all its
spheres are constant. -/
theorem hasSameSpheres_iff_of_isEmpty [IsEmpty κ] {U : ι → OnePoint ℂ → M}
    {V : κ → OnePoint ℂ → M} : HasSameSpheres U V ↔ ∀ x, ∃ m, U x = fun _ ↦ m := by
  refine ⟨fun ⟨e, _⟩ x ↦ ?_, fun hU ↦ hasSameSpheres_of_forall_const hU isEmptyElim⟩
  by_contra! h
  exact isEmptyElim (e ⟨x, h⟩).val

/-- Reindexing a family of spheres along an injection `g` whose range contains every
non-constant sphere keeps its non-constant spheres. -/
theorem hasSameSpheres_comp_of_injective (V : κ → OnePoint ℂ → M) {g : ι → κ}
    (hg : Function.Injective g) (hV : ∀ y, (∀ m, V y ≠ fun _ ↦ m) → y ∈ Set.range g) :
    HasSameSpheres (V ∘ g) V := by
  refine ⟨Equiv.ofBijective (fun x ↦ ⟨g x.val, x.property⟩) ⟨fun x x' h ↦ ?_, fun y ↦ ?_⟩,
    fun _ ↦ rfl⟩
  · exact Subtype.ext (hg (congrArg Subtype.val h))
  · obtain ⟨x, hx⟩ := hV y.val y.property
    exact ⟨⟨x, by simpa [hx] using y.property⟩, Subtype.ext hx⟩

/-- Reindexing a family of spheres along an equivalence keeps its non-constant spheres. -/
theorem hasSameSpheres_comp_equiv (V : κ → OnePoint ℂ → M) (e : ι ≃ κ) :
    HasSameSpheres (V ∘ e) V :=
  hasSameSpheres_comp_of_injective V e.injective fun y _ ↦ ⟨e.symm y, e.apply_symm_apply y⟩

/-- A function that vanishes on constant maps has the same sum over all the spheres of a
family as over its non-constant spheres. -/
private theorem sum_subtype_nonconst {α β : Type*} [Fintype α] [AddCommMonoid β]
    (W : α → OnePoint ℂ → M) [Fintype {x // ∀ m, W x ≠ fun _ ↦ m}] (f : (OnePoint ℂ → M) → β)
    (hf : ∀ m, f (fun _ ↦ m) = 0) :
    ∑ x : {x // ∀ m, W x ≠ fun _ ↦ m}, f (W x) = ∑ x, f (W x) := by
  refine Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun x hx ↦ ?_) fun _ ↦ rfl
  obtain ⟨m, hm⟩ : ∃ m, W x = fun _ ↦ m := by
    by_contra! h
    exact hx ⟨⟨x, h⟩, rfl⟩
  rw [hm, hf]

namespace HasSameSpheres

variable {U : ι → OnePoint ℂ → M} {V : κ → OnePoint ℂ → M}

/-- Every family of spheres has the same non-constant spheres as itself. -/
@[refl]
protected theorem refl (U : ι → OnePoint ℂ → M) : HasSameSpheres U U :=
  ⟨Equiv.refl _, fun _ ↦ rfl⟩

/-- Every family of spheres has the same non-constant spheres as itself. -/
protected theorem rfl : HasSameSpheres U U :=
  .refl U

/-- The identification of non-constant spheres is symmetric. -/
@[symm]
protected theorem symm (h : HasSameSpheres U V) : HasSameSpheres V U := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun y ↦ by simpa using (he (e.symm y)).symm⟩

/-- The identification of non-constant spheres is symmetric, stated as an iff. -/
protected theorem comm : HasSameSpheres U V ↔ HasSameSpheres V U :=
  ⟨.symm, .symm⟩

/-- Identifications of non-constant spheres compose. -/
@[trans]
protected theorem trans {ι' : Type*} {W : ι' → OnePoint ℂ → M} (hUV : HasSameSpheres U V)
    (hVW : HasSameSpheres V W) : HasSameSpheres U W := by
  obtain ⟨e, he⟩ := hUV
  obtain ⟨e', he'⟩ := hVW
  exact ⟨e.trans e', fun x ↦ (he' (e x)).trans (he x)⟩

/-- Families with the same non-constant spheres have the same sums of every function that
vanishes on constant maps. -/
theorem hasSphereSum [Fintype ι] [Fintype κ] (h : HasSameSpheres U V) :
    HasSphereSum.{u} U fun f ↦ ∑ y, f (V y) := by
  classical
  obtain ⟨e, he⟩ := h
  intro β _ f hf
  dsimp only
  rw [← sum_subtype_nonconst U f hf, ← sum_subtype_nonconst V f hf]
  exact (Fintype.sum_congr _ _ fun x ↦ by rw [he]).symm.trans (e.sum_comp fun y ↦ f (V y.val))

/-- Identifications of the non-constant spheres of two pairs of families give one of their
disjoint unions. -/
theorem sumElim {ι' κ' : Type*} {U' : ι' → OnePoint ℂ → M} {V' : κ' → OnePoint ℂ → M}
    (h : HasSameSpheres U V) (h' : HasSameSpheres U' V') :
    HasSameSpheres (Sum.elim U U') (Sum.elim V V') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨Equiv.subtypeSum.trans ((e.sumCongr e').trans
    (Equiv.subtypeSum (p := fun y ↦ ∀ m, Sum.elim V V' y ≠ fun _ ↦ m)).symm), ?_⟩
  rintro ⟨x | x, hx⟩
  · exact he ⟨x, hx⟩
  · exact he' ⟨x, hx⟩

/-- Identifications of the non-constant spheres of families `U k` and `V k`, for each `k`, give
one of their disjoint unions over `k`. -/
protected theorem sigma {α β : κ → Type*} {U : (k : κ) → α k → OnePoint ℂ → M}
    {V : (k : κ) → β k → OnePoint ℂ → M} (h : ∀ k, HasSameSpheres (U k) (V k)) :
    HasSameSpheres (Sigma.uncurry U) (Sigma.uncurry V) := by
  choose e he using h
  -- The image of `x` is `⟨⟨x.1, e x.1 ⟨x.2, _⟩⟩, _⟩` by definition, since the bodies of
  -- `Equiv.subtypeSigmaEquivSigmaSubtype` and `Equiv.sigmaCongrRight` are exposed: `simp` cannot
  -- rewrite the image under the dependent projections `Sigma.fst` and `Sigma.snd`.
  exact ⟨(Equiv.subtypeSigmaEquivSigmaSubtype fun k a ↦ ∀ m, U k a ≠ fun _ ↦ m).trans
    ((Equiv.sigmaCongrRight e).trans
      (Equiv.subtypeSigmaEquivSigmaSubtype fun k b ↦ ∀ m, V k b ≠ fun _ ↦ m).symm),
    fun x ↦ he _ ⟨x.val.snd, x.property⟩⟩

/-- Identifications of the non-constant spheres of `u` with those of `u'`, and of each family
`V k` with those of `V' k`, give one of the spheres of `u` together with the families `V k`,
indexed by `ι ⊕ Σ k, α k`, with those of `u'` together with the families `V' k`. -/
theorem sumElim_sigma {ι' κ' : Type*} {α α' : κ' → Type*} {u : ι → OnePoint ℂ → M}
    {u' : ι' → OnePoint ℂ → M} {V : (k : κ') → α k → OnePoint ℂ → M}
    {V' : (k : κ') → α' k → OnePoint ℂ → M} (hu : HasSameSpheres u u')
    (hV : ∀ k, HasSameSpheres (V k) (V' k)) :
    HasSameSpheres (Sum.elim u (Sigma.uncurry V)) (Sum.elim u' (Sigma.uncurry V')) :=
  hu.sumElim (.sigma hV)

/-- If the non-constant spheres of `W` are those of `u` together with those of finitely many
families `V k`, then every function `f` that vanishes on constant maps has its sum over `W` equal
to its sum over `u` plus its sums over each family `V k`. -/
theorem hasSphereSum_sumElim_sigma [Fintype ι] [Fintype κ] {ι' : Type*} [Fintype ι']
    {α : κ → Type*} [∀ k, Fintype (α k)] {W : ι' → OnePoint ℂ → M} {u : ι → OnePoint ℂ → M}
    {V : (k : κ) → α k → OnePoint ℂ → M} (h : HasSameSpheres W (Sum.elim u (Sigma.uncurry V))) :
    HasSphereSum.{u} W fun f ↦ ∑ c, f (u c) + ∑ k, ∑ j, f (V k j) :=
  HasSphereSum.trans h.hasSphereSum (hasSphereSum_sumElim_iff.2 fun _ _ ↦ rfl)

/-- If the non-constant spheres of `W` are those of the families `V k` for the `k` with `p k`,
then every function `f` that vanishes on constant maps has its sum over `W` equal to the sum,
over the `k` with `p k`, of its sums over the families `V k`. -/
theorem hasSphereSum_sigma_subtype [Fintype ι] [Fintype κ] {α : κ → Type*}
    [∀ k, Fintype (α k)] {p : κ → Prop} [DecidablePred p] {W : ι → OnePoint ℂ → M}
    {V : (k : κ) → α k → OnePoint ℂ → M}
    (h : HasSameSpheres W (Sigma.uncurry fun k : {k // p k} ↦ V k)) :
    HasSphereSum.{u} W fun f ↦ ∑ k with p k, ∑ j, f (V k j) :=
  HasSphereSum.trans h.hasSphereSum (D := fun f ↦ ∑ k with p k, ∑ j, f (V k j)) fun f _ ↦ by
    rw [Fintype.sum_sigma]
    exact (Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter_univ _) fun k ↦ ∑ j, f (V k j)).symm

/-- If the non-constant spheres of `W` are those of the families `V k l`, for the `k` in a finset
`s` and, for each of them, the `l` with `q k l`, then every function `f` that vanishes on constant
maps has its sum over `W` equal to the sum, over these `k` and `l`, of its sums over the families
`V k l`. -/
theorem hasSphereSum_sigma_finset_sigma_subtype [Fintype ι] {κ' : Type*} [Fintype κ']
    {α : κ → κ' → Type*} [∀ k l, Fintype (α k l)] {s : Finset κ} {q : κ → κ' → Prop}
    [∀ k, DecidablePred (q k)] {W : ι → OnePoint ℂ → M}
    {V : (k : κ) → (l : κ') → α k l → OnePoint ℂ → M}
    (h : HasSameSpheres W (Sigma.uncurry fun k : s ↦
      Sigma.uncurry fun l : {l // q k l} ↦ V k l)) :
    HasSphereSum.{u} W fun f ↦ ∑ k ∈ s, ∑ l with q k l, ∑ j, f (V k l j) :=
  HasSphereSum.trans h.hasSphereSum
    (D := fun f ↦ ∑ k ∈ s, ∑ l with q k l, ∑ j, f (V k l j)) fun f _ ↦ by
    simp only [Fintype.sum_sigma, Sigma.uncurry]
    rw [← Finset.sum_coe_sort s]
    exact Fintype.sum_congr _ _ fun k ↦
      (Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter_univ _) fun l ↦ ∑ j, f (V k l j)).symm

/-- If the non-constant spheres of `W` are those of `u` together with those of the families
`V k l`, for the `k` in a finset `s` and, for each of them, the `l` with `q k l`, then every
function `f` that vanishes on constant maps has its sum over `W` equal to its sum over `u` plus
the sum, over these `k` and `l`, of its sums over the families `V k l`. -/
theorem hasSphereSum_sumElim_sigma_finset_sigma_subtype [Fintype ι] {ι' κ' : Type*}
    [Fintype ι'] [Fintype κ'] {α : κ → κ' → Type*} [∀ k l, Fintype (α k l)] {s : Finset κ}
    {q : κ → κ' → Prop} [∀ k, DecidablePred (q k)] {W : ι' → OnePoint ℂ → M}
    {u : ι → OnePoint ℂ → M} {V : (k : κ) → (l : κ') → α k l → OnePoint ℂ → M}
    (h : HasSameSpheres W (Sum.elim u (Sigma.uncurry fun k : s ↦
      Sigma.uncurry fun l : {l // q k l} ↦ V k l))) :
    HasSphereSum.{u} W fun f ↦ ∑ c, f (u c) + ∑ k ∈ s, ∑ l with q k l, ∑ j, f (V k l j) :=
  HasSphereSum.trans h.hasSphereSum
    (D := fun f ↦ ∑ c, f (u c) + ∑ k ∈ s, ∑ l with q k l, ∑ j, f (V k l j)) fun f hf ↦ by
    rw [Fintype.sum_sum_type]
    exact congrArg _ (HasSphereSum.sum_eq (hasSphereSum_sigma_finset_sigma_subtype .rfl) f hf)

end HasSameSpheres

/-- Adding constant spheres `W` to a family of spheres `U` keeps its non-constant spheres. -/
theorem hasSameSpheres_sumElim_of_forall_const (U : ι → OnePoint ℂ → M)
    {W : κ → OnePoint ℂ → M} (hW : ∀ z, ∃ m, W z = fun _ ↦ m) :
    HasSameSpheres (Sum.elim U W) U := by
  refine (hasSameSpheres_comp_of_injective (Sum.elim U W) Sum.inl_injective ?_).symm
  rintro (x | z) h
  · exact ⟨x, rfl⟩
  · exact (hW z).elim fun m hm ↦ (h m hm).elim

/-- Adding constant spheres `U` in front of a family of spheres `V` keeps its non-constant
spheres. -/
theorem hasSameSpheres_sumElim_of_forall_const_left {U : ι → OnePoint ℂ → M}
    (hU : ∀ x, ∃ m, U x = fun _ ↦ m) (V : κ → OnePoint ℂ → M) :
    HasSameSpheres (Sum.elim U V) V := by
  refine (hasSameSpheres_comp_of_injective (Sum.elim U V) Sum.inr_injective ?_).symm
  rintro (x | z) h
  · exact (hU x).elim fun m hm ↦ (h m hm).elim
  · exact ⟨z, rfl⟩

/-- Removing constant spheres from a family of spheres, by keeping only the indices that satisfy
a predicate `p` that holds at every non-constant sphere, keeps its non-constant spheres. -/
theorem hasSameSpheres_subtype (U : ι → OnePoint ℂ → M) {p : ι → Prop}
    (hp : ∀ x, (∀ m, U x ≠ fun _ ↦ m) → p x) : HasSameSpheres (fun x : Subtype p ↦ U x) U :=
  hasSameSpheres_comp_of_injective U Subtype.val_injective fun x hx ↦ ⟨⟨x, hp x hx⟩, rfl⟩

/-- Regrouping families of spheres along an equivalence `e : ι ⊕ κ ≃ s`: the spheres of the
families `V (e (inl i))` together with those of the families `V (e (inr j))` are the spheres of
all the families `V b`. -/
theorem hasSameSpheres_sumElim_sigma_equiv {s : Type*} {α : s → Type*}
    (V : (b : s) → α b → OnePoint ℂ → M) (e : ι ⊕ κ ≃ s) :
    HasSameSpheres (Sum.elim (Sigma.uncurry fun i : ι ↦ V (e (.inl i)))
      (Sigma.uncurry fun j : κ ↦ V (e (.inr j)))) (Sigma.uncurry V) := by
  convert hasSameSpheres_comp_equiv (Sigma.uncurry V)
    ((Equiv.sumSigmaDistrib _).symm.trans (Equiv.sigmaCongrLeft e)) using 1
  funext x
  rcases x with x | x <;> rfl

/-- The spheres of families `V b`, for `b` in `s`, are those of the families with `p b` together
with those of the families with `¬ p b`. -/
theorem hasSameSpheres_sumElim_sigma_subtype {s : Type*} {α : s → Type*}
    (V : (b : s) → α b → OnePoint ℂ → M) (p : s → Prop) :
    HasSameSpheres (Sum.elim (Sigma.uncurry fun b : {b // p b} ↦ V b)
      (Sigma.uncurry fun b : {b // ¬p b} ↦ V b)) (Sigma.uncurry V) := by
  classical
  exact hasSameSpheres_sumElim_sigma_equiv V (Equiv.sumCompl p)

/-- If every sphere of the families `V b` with `¬ p b` is constant, then the families `V b` with
`p b` have the same non-constant spheres as all the families `V b`. -/
theorem hasSameSpheres_sigma_subtype_of_forall_const {s : Type*} {α : s → Type*}
    (V : (b : s) → α b → OnePoint ℂ → M) {p : s → Prop}
    (h : ∀ b, ¬p b → ∀ y, ∃ m, V b y = fun _ ↦ m) :
    HasSameSpheres (Sigma.uncurry fun b : {b // p b} ↦ V b) (Sigma.uncurry V) :=
  (hasSameSpheres_sumElim_of_forall_const _
      (W := Sigma.uncurry fun b : {b // ¬p b} ↦ V b) fun y ↦ h _ y.1.property y.2).symm.trans
    (hasSameSpheres_sumElim_sigma_subtype V p)

/-- For disjoint finsets `s` and `t`, the spheres of the families `V k` with `k ∈ s` together with
those of the families `V k` with `k ∈ t` are the spheres of the families `V k` with `k ∈ s ∪ t`. -/
theorem hasSameSpheres_sumElim_sigma_union [DecidableEq κ] {α : κ → Type*}
    (V : (k : κ) → α k → OnePoint ℂ → M) {s t : Finset κ} (h : Disjoint s t) :
    HasSameSpheres (Sum.elim (Sigma.uncurry fun k : {k // k ∈ s} ↦ V k)
      (Sigma.uncurry fun k : {k // k ∈ t} ↦ V k))
      (Sigma.uncurry fun k : {k // k ∈ s ∪ t} ↦ V k) :=
  hasSameSpheres_sumElim_sigma_equiv (fun k : {k // k ∈ s ∪ t} ↦ V k) (Equiv.Finset.union s t h)

/-- The spheres of families `V i`, for `i : Option κ`, are those of the family `V none` together
with those of the families `V (some k)`. -/
theorem hasSameSpheres_sumElim_sigma_option {α : Option κ → Type*}
    (V : (i : Option κ) → α i → OnePoint ℂ → M) :
    HasSameSpheres (Sum.elim (V none) (Sigma.uncurry fun k : κ ↦ V (some k)))
      (Sigma.uncurry V) :=
  ((hasSameSpheres_comp_equiv (Sigma.uncurry fun _ : PUnit.{1} ↦ V none)
      (Equiv.uniqueSigma fun _ : PUnit.{1} ↦ α none).symm).sumElim .rfl).trans
    (hasSameSpheres_sumElim_sigma_equiv V
      ((Equiv.sumComm _ _).trans (Equiv.optionEquivSumPUnit.{0} κ).symm))

/-- The spheres of finitely many families `V b` are those of the families whose index `b` is
alone in its fibre under a map `q`, together with, for each point `x` whose fibre has at least two
elements, those of the families indexed by that fibre: the identification behind
`Fintype.sum_eq_sum_add_sum_sum_fiber`. -/
theorem hasSameSpheres_sumElim_sigma_fiber {s X : Type*} [Finite s] {α : s → Type*}
    (V : (b : s) → α b → OnePoint ℂ → M) (q : s → X) :
    HasSameSpheres (Sum.elim (Sigma.uncurry fun b : {b // ∀ b', q b' = q b → b' = b} ↦ V b)
      (Sigma.uncurry fun x : {x // 1 < Nat.card {b // q b = x}} ↦
        Sigma.uncurry fun b : {b // q b = x.val} ↦ V b)) (Sigma.uncurry V) := by
  refine (HasSameSpheres.rfl.sumElim ?_).trans
    (hasSameSpheres_sumElim_sigma_subtype V fun b ↦ ∀ b', q b' = q b → b' = b)
  convert hasSameSpheres_comp_equiv _
    ((Equiv.sigmaAssoc fun (x : {x // 1 < Nat.card {b // q b = x}})
        (b : {b // q b = x.val}) ↦ α b).symm.trans
      (Equiv.sigmaCongrLeft (β := fun b : {b // ¬∀ b', q b' = q b → b' = b} ↦ α b)
        (Equiv.sigmaSubtypeFiberEquivSubtype q fun a ↦ (Nat.one_lt_card_fiber_iff q a).symm)))
    using 1
  funext ⟨x, b, j⟩
  rfl

/-- **A vertex of a forest with a non-constant sphere below it.** For a forest given by `parent`
and a family of spheres `u d` at every vertex `d`, some sphere `u d c` at `a` or at a descendant
`d` of `a` is not constant. -/
def HasNonconstSphereBelow {V : Type*} (parent : V → Option V) {α : V → Type*}
    (u : (d : V) → α d → OnePoint ℂ → M) (a : V) : Prop :=
  ∃ d, TauCeti.IsAncestor parent a d ∧ ∃ c, ∀ m, u d c ≠ fun _ ↦ m

theorem hasNonconstSphereBelow_def {V : Type*} (parent : V → Option V) {α : V → Type*}
    (u : (d : V) → α d → OnePoint ℂ → M) (a : V) :
    HasNonconstSphereBelow parent u a ↔
      ∃ d, TauCeti.IsAncestor parent a d ∧ ∃ c, ∀ m, u d c ≠ fun _ ↦ m :=
  Iff.rfl

/-- A vertex has no non-constant sphere below it exactly when every sphere at it and at its
descendants is constant. -/
theorem not_hasNonconstSphereBelow_iff {V : Type*} {parent : V → Option V} {α : V → Type*}
    {u : (d : V) → α d → OnePoint ℂ → M} {a : V} :
    ¬HasNonconstSphereBelow parent u a ↔
      ∀ d, TauCeti.IsAncestor parent a d → ∀ c, ∃ m, u d c = fun _ ↦ m := by
  simp [hasNonconstSphereBelow_def]

/-- A vertex has no non-constant sphere below it exactly when the spheres at it and at its
descendants have the same non-constant spheres as an empty family, namely none. -/
theorem not_hasNonconstSphereBelow_iff_hasSameSpheres {V : Type*} {parent : V → Option V}
    {α : V → Type*} {u : (d : V) → α d → OnePoint ℂ → M} {a : V} [IsEmpty κ]
    {U : κ → OnePoint ℂ → M} :
    ¬HasNonconstSphereBelow parent u a ↔
      HasSameSpheres (Sigma.uncurry fun d : {d // TauCeti.IsAncestor parent a d} ↦ u d) U := by
  rw [hasSameSpheres_iff_of_isEmpty, not_hasNonconstSphereBelow_iff]
  exact ⟨fun h x ↦ h x.1 x.1.property x.2, fun h d hd c ↦ h ⟨⟨d, hd⟩, c⟩⟩

/-- A vertex with no non-constant sphere below it leaves no spheres: every function that
vanishes on constant maps sums to `0` over the spheres at it and at its descendants. -/
theorem hasSphereSum_of_not_hasNonconstSphereBelow {V : Type*} [Fintype V]
    {parent : V → Option V} {α : V → Type*} [∀ d, Fintype (α d)]
    {u : (d : V) → α d → OnePoint ℂ → M} {a : V} [DecidablePred (TauCeti.IsAncestor parent a)]
    (h : ¬HasNonconstSphereBelow parent u a) :
    HasSphereSum.{u} (Empty.elim : Empty → OnePoint ℂ → M)
      fun f ↦ ∑ d with TauCeti.IsAncestor parent a d, ∑ c, f (u d c) :=
  (not_hasNonconstSphereBelow_iff_hasSameSpheres.1 h).symm.hasSphereSum_sigma_subtype

/-- **The spheres below a vertex of a forest.** Let `parent` describe a forest whose child relation
is well founded, and let `u d` be a family of spheres at every vertex `d`. If every sphere `u d c`
at a descendant `d` of a child `b` of `a` with `¬ P b` is constant, then the spheres of the
families `u d` at the descendants `d` of `a` (`a` included) are those of `u a` together with, for
each child `b` of `a` with `P b`, those of the families `u d` at the descendants `d` of `b`. This
is the counterpart for spheres of `SymplecticGeometry.sum_isAncestor_eq_add_sum_sum`. -/
theorem hasSameSpheres_sumElim_sigma_isAncestor {V : Type*} {parent : V → Option V}
    (hwf : WellFounded fun i j ↦ parent i = some j) {α : V → Type*}
    (u : (d : V) → α d → OnePoint ℂ → M) (a : V) (P : V → Prop)
    (hP : ∀ b, parent b = some a → ¬ P b → ¬HasNonconstSphereBelow parent u b) :
    HasSameSpheres
      (Sum.elim (u a) (Sigma.uncurry fun b : {b // parent b = some a ∧ P b} ↦
        Sigma.uncurry fun d : {d // TauCeti.IsAncestor parent b.val d} ↦ u d))
      (Sigma.uncurry fun d : {d // TauCeti.IsAncestor parent a d} ↦ u d) := by
  let G : α a ⊕ (Σ b : {b // parent b = some a ∧ P b},
      Σ d : {d // TauCeti.IsAncestor parent b.val d}, α d) →
      Σ d : {d // TauCeti.IsAncestor parent a d}, α d :=
    Sum.elim (fun c ↦ ⟨⟨a, .rfl⟩, c⟩)
      fun y ↦ ⟨⟨y.2.1, y.2.1.property.head y.1.property.1⟩, y.2.2⟩
  convert hasSameSpheres_comp_of_injective
    (Sigma.uncurry fun d : {d // TauCeti.IsAncestor parent a d} ↦ u d) (g := G) ?_ ?_ using 1
  · funext y
    rcases y with c | y <;> rfl
  · rintro (c | ⟨⟨b, hb⟩, ⟨d, hd⟩, c⟩) (c' | ⟨⟨b', hb'⟩, ⟨d', hd'⟩, c'⟩) h <;>
      simp only [G, Sum.elim_inl, Sum.elim_inr, Sigma.mk.inj_iff, Subtype.mk.injEq] at h
    · obtain ⟨-, h⟩ := h
      rw [eq_of_heq h]
    · -- `a` is no descendant of its child `b'`.
      obtain ⟨rfl, -⟩ := h
      exact (not_isAncestor_of_parent_eq_some hwf hb'.1 hd').elim
    · obtain ⟨rfl, -⟩ := h
      exact (not_isAncestor_of_parent_eq_some hwf hb.1 hd).elim
    · -- Two children of `a` have no common descendant.
      obtain ⟨rfl, h⟩ := h
      obtain rfl : b = b' := eq_of_isAncestor_of_parent_eq_some hwf hb.1 hb'.1 hd hd'
      rw [eq_of_heq h]
  · rintro ⟨⟨d, hd⟩, c⟩ hc
    rcases TauCeti.isAncestor_iff_eq_or_exists_parent_eq_some.1 hd with rfl | ⟨b, hb, hbd⟩
    · exact ⟨.inl c, rfl⟩
    · -- A non-constant sphere below the child `b` shows that `P b` holds.
      have hPb : P b := by_contra fun hPb ↦
        hP b hb hPb ((hasNonconstSphereBelow_def parent u b).2 ⟨d, hbd, c, hc⟩)
      exact ⟨.inr ⟨⟨b, hb, hPb⟩, ⟨d, hbd⟩, c⟩, rfl⟩

/-- Reassociating a disjoint union of three families of spheres keeps its non-constant spheres. -/
theorem hasSameSpheres_sumElim_assoc {ι' : Type*} (U : ι → OnePoint ℂ → M)
    (V : κ → OnePoint ℂ → M) (W : ι' → OnePoint ℂ → M) :
    HasSameSpheres (Sum.elim (Sum.elim U V) W) (Sum.elim U (Sum.elim V W)) := by
  convert hasSameSpheres_comp_equiv (Sum.elim U (Sum.elim V W)) (Equiv.sumAssoc _ _ _) using 1
  funext x
  rcases x with (x | x) | x <;> rfl

end SymplecticGeometry.Floer

end
