/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Pi
public import Mathlib.LinearAlgebra.Pi
public import TauCeti.Algebra.Group.Pi.Finset
import TauCeti.LinearAlgebra.Pi

/-!
# Splitting a family over a finite set along a subset

For finite sets `I ⊆ J` of indices, `LinearEquiv.piFinsetSdiff` is the linear equivalence
`(∀ i : J, M i) ≃ (∀ i : I, M i) × (∀ i : J ∖ I, M i)` that takes the restrictions of a family to
`I` and to `J ∖ I`; its inverse glues the two families. Tau Ceti's `LinearEquiv.piFinsetUnion`
glues over `I ∪ (J ∖ I)`, a finite set equal to `J` but not by definition, so the splitting is
written for `J` directly.

For finite sets `I = J`, `LinearEquiv.piFinsetCongr` reads a family on `I` as a family on `J`,
the linear version of `Equiv.piCongrSet` for finite sets. It identifies the products over two
finite sets that are equal but not by definition, such as `(K ∖ I) ∖ (J ∖ I)` and `K ∖ J`.

For an embedding `f : ι' ↪ ι` and a finite `s ⊆ ι'`, `LinearEquiv.piFinsetMap` reads a family on
`s` with values in `M (f i)` as a family on `s.map f`: it is `LinearEquiv.piCongrLeft` along
`Finset.equivMap`, the linear version of Tau Ceti's `MulEquiv.piFinsetMap`, and
`LinearEquiv.piFinsetMap_apply_mk` evaluates it at `f i` through Tau Ceti's
`LinearEquiv.piCongrLeft_apply_apply`. `LinearEquiv.piFinsetMap_trans_piFinsetSdiff` says that
relabelling commutes with splitting along `I ⊆ J`, as Tau Ceti's `MulEquiv.restrict₂_piFinsetMap`
does for groups.

For finite sets `I ⊆ J ⊆ K`, `LinearEquiv.piFinsetSdiffSdiff` splits a family over `K ∖ I`
into its restrictions to `K ∖ J` and to `J ∖ I`: it is `LinearEquiv.piFinsetSdiff` for
`J ∖ I ⊆ K ∖ I`, with the factor over `(K ∖ I) ∖ (J ∖ I)` read over `K ∖ J` by
`LinearEquiv.piFinsetCongr`, and the two factors exchanged.

The lemmas `LinearEquiv.piFinsetSdiff_symm_apply_of_mem` and
`LinearEquiv.piFinsetSdiff_symm_apply_of_notMem` evaluate the gluing at an index of `I` and of
`J ∖ I` without a `dite`, as Tau Ceti's `Representation.externalPiExtend_apply_of_mem` and
`Representation.externalPiExtend_apply_of_notMem` do. They are not `@[simp]`, since `simp`
proves them from `LinearEquiv.piFinsetSdiff_symm_apply`. The lemmas
`LinearEquiv.piFinsetSdiffSdiff_symm_apply_of_mem` and
`LinearEquiv.piFinsetSdiffSdiff_symm_apply_of_notMem` evaluate the inverse of
`LinearEquiv.piFinsetSdiffSdiff` at an index of `J ∖ I` and of `K ∖ J`. No other lemma evaluates
that inverse, so these two are `@[simp]`, like Tau Ceti's pair; `simp` discharges their membership
hypothesis from the context.

The lemma `LinearMap.coe_pi` gives the coercion of `LinearMap.pi f` to a function, unapplied, as
`ContinuousLinearMap.coe_pi'` does for continuous linear maps. It lets `simp` rewrite
`LinearMap.pi f` where it stands as an argument, where `LinearMap.pi_apply` cannot fire.

For families in groups and finite sets `s ⊆ t`, `MulEquiv.restrict₂_piFinsetMap_eq_one_iff` says
that a family on `t` is trivial on `s` if and only if its relabelling along `f` by Tau Ceti's
`MulEquiv.piFinsetMap` is trivial on `s.map f`. It is Tau Ceti's `MulEquiv.restrict₂_piFinsetMap`
followed by `EmbeddingLike.map_eq_one_iff`, and carries the condition on the groups in the fibres
of the footprint maps of an implicit atlas through a relabelling of its indices.
-/

public section

namespace LinearMap

/-- The coercion of `LinearMap.pi f` to a function sends `c` to the family `fun i ↦ f i c`. -/
theorem coe_pi {R : Type*} [Semiring R] {M₂ : Type*} [AddCommMonoid M₂] [Module R M₂]
    {ι : Type*} {φ : ι → Type*} [∀ i, AddCommMonoid (φ i)] [∀ i, Module R (φ i)]
    (f : ∀ i, M₂ →ₗ[R] φ i) : ⇑(LinearMap.pi f) = fun c i ↦ f i c :=
  (rfl)

end LinearMap

namespace LinearEquiv

variable (R : Type*) [Semiring R] {ι : Type*} (M : ι → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] {I J : Finset ι}

/-- **The identification of the products over two equal finite sets**: for `h : I = J`, the
linear equivalence `(∀ i : I, M i) ≃ (∀ i : J, M i)` that reads a family on `I` as a family on
`J`. It is the linear version of `Equiv.piCongrSet` for finite sets. -/
def piFinsetCongr (h : I = J) : (∀ i : I, M i) ≃ₗ[R] ∀ i : J, M i where
  toFun x j := x ⟨j, h ▸ j.property⟩
  invFun x i := x ⟨i, h.symm ▸ i.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identification of the products over two equal finite sets keeps the value at each
index. -/
@[simp]
theorem piFinsetCongr_apply (h : I = J) (x : ∀ i : I, M i) (j : J) :
    piFinsetCongr R M h x j = x ⟨j, h ▸ j.property⟩ :=
  (rfl)

/-- The inverse of the identification of the products over `I = J` is the identification over
`J = I`. -/
@[simp]
theorem piFinsetCongr_symm (h : I = J) : (piFinsetCongr R M h).symm = piFinsetCongr R M h.symm :=
  (rfl)

/-- **Relabelling a family on a finite set along an embedding**: for `f : ι' ↪ ι` and a finite
`s ⊆ ι'`, the linear equivalence `(∀ i : s, M (f i)) ≃ (∀ j : s.map f, M j)` that puts the
coordinate at `i` in position `f i`. It is `LinearEquiv.piCongrLeft` along `Finset.equivMap`, the
linear version of Tau Ceti's `MulEquiv.piFinsetMap`. -/
noncomputable def piFinsetMap {ι' : Type*} (f : ι' ↪ ι) (s : Finset ι') :
    (∀ i : s, M (f i)) ≃ₗ[R] ∀ j : s.map f, M j :=
  piCongrLeft R (fun j : s.map f ↦ M j) (s.equivMap f)

theorem piFinsetMap_def {ι' : Type*} (f : ι' ↪ ι) (s : Finset ι') :
    piFinsetMap R M f s = piCongrLeft R (fun j : s.map f ↦ M j) (s.equivMap f) :=
  (rfl)

/-- Relabelling along an embedding `f` puts the coordinate at `i` in position `f i`. -/
@[simp]
theorem piFinsetMap_apply_mk {ι' : Type*} (f : ι' ↪ ι) (s : Finset ι') (x : ∀ i : s, M (f i))
    {i : ι'} (hi : i ∈ s) (h : f i ∈ s.map f) : piFinsetMap R M f s x ⟨f i, h⟩ = x ⟨i, hi⟩ := by
  rw [piFinsetMap_def]
  exact piCongrLeft_apply_apply (R := R) (fun j : s.map f ↦ M j) (s.equivMap f) x ⟨i, hi⟩

/-- The inverse of relabelling along an embedding `f` reads the coordinate at `i` in position
`f i`. -/
@[simp]
theorem piFinsetMap_symm_apply {ι' : Type*} (f : ι' ↪ ι) (s : Finset ι')
    (x : ∀ j : s.map f, M j) (i : s) :
    (piFinsetMap R M f s).symm x i = x ⟨f i, Finset.mem_map_of_mem f i.property⟩ := by
  rw [piFinsetMap_def]
  exact piCongrLeft_symm_apply (R := R) (fun j : s.map f ↦ M j) (s.equivMap f) x i

variable [DecidableEq ι]

/-- **The splitting of a family over `J` along `I ⊆ J`**: the linear equivalence
`(∀ i : J, M i) ≃ (∀ i : I, M i) × (∀ i : J ∖ I, M i)` that takes the restrictions to `I` and
to `J ∖ I` (`LinearEquiv.piFinsetSdiff_apply`). -/
def piFinsetSdiff (h : I ⊆ J) :
    (∀ i : J, M i) ≃ₗ[R] (∀ i : I, M i) × ∀ i : (J \ I : Finset ι), M i where
  toFun x := (Finset.restrict₂ h x, Finset.restrict₂ Finset.sdiff_subset x)
  invFun p j :=
    if hj : (j : ι) ∈ I then p.1 ⟨j, hj⟩ else p.2 ⟨j, Finset.mem_sdiff.2 ⟨j.property, hj⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := funext fun j ↦ by by_cases hj : (j : ι) ∈ I <;> simp [hj]
  right_inv p := by
    ext i
    · simp [i.property]
    · simp [(Finset.mem_sdiff.1 i.property).2]

/-- The splitting of a family over `J` along `I ⊆ J` takes its restrictions to `I` and to
`J ∖ I`. -/
@[simp]
theorem piFinsetSdiff_apply (h : I ⊆ J) (x : ∀ i : J, M i) :
    piFinsetSdiff R M h x =
      (Finset.restrict₂ h x, Finset.restrict₂ Finset.sdiff_subset x) :=
  (rfl)

/-- The inverse of the splitting of a family over `J` along `I ⊆ J` glues a family on `I` and a
family on `J ∖ I`. -/
@[simp]
theorem piFinsetSdiff_symm_apply (h : I ⊆ J) (p : (∀ i : I, M i) × ∀ i : (J \ I : Finset ι), M i)
    (j : J) : (piFinsetSdiff R M h).symm p j =
      if hj : (j : ι) ∈ I then p.1 ⟨j, hj⟩ else p.2 ⟨j, Finset.mem_sdiff.2 ⟨j.property, hj⟩⟩ :=
  (rfl)

/-- At an index of `I`, the gluing of a family on `I` and a family on `J ∖ I` takes the value of
the first. -/
theorem piFinsetSdiff_symm_apply_of_mem (h : I ⊆ J)
    (p : (∀ i : I, M i) × ∀ i : (J \ I : Finset ι), M i) {j : J} (hj : (j : ι) ∈ I) :
    (piFinsetSdiff R M h).symm p j = p.1 ⟨j, hj⟩ := by
  simp [hj]

/-- At an index of `J` outside `I`, the gluing of a family on `I` and a family on `J ∖ I` takes
the value of the second. -/
theorem piFinsetSdiff_symm_apply_of_notMem (h : I ⊆ J)
    (p : (∀ i : I, M i) × ∀ i : (J \ I : Finset ι), M i) {j : J} (hj : (j : ι) ∉ I) :
    (piFinsetSdiff R M h).symm p j = p.2 ⟨j, Finset.mem_sdiff.2 ⟨j.property, hj⟩⟩ := by
  simp [hj]

/-- **Relabelling commutes with splitting**: for an embedding `f : ι' ↪ ι` and `I ⊆ J`,
relabelling a family on `J` along `f` and then splitting it along `f I ⊆ f J` agrees with
splitting it along `I ⊆ J` and then relabelling the two parts, with `(J ∖ I).map f` read as
`J.map f ∖ I.map f` (`Finset.map_sdiff`). It is the linear version of Tau Ceti's
`MulEquiv.restrict₂_piFinsetMap`. -/
theorem piFinsetMap_trans_piFinsetSdiff {ι' : Type*} [DecidableEq ι'] (f : ι' ↪ ι)
    {I J : Finset ι'} (h : I ⊆ J) :
    piFinsetMap R M f J ≪≫ₗ piFinsetSdiff R M (Finset.map_subset_map.2 h) =
      piFinsetSdiff R (fun i ↦ M (f i)) h ≪≫ₗ
        LinearEquiv.prodCongr (piFinsetMap R M f I)
          (piFinsetMap R M f (J \ I) ≪≫ₗ piFinsetCongr R M (Finset.map_sdiff J I)) := by
  refine LinearEquiv.ext fun x ↦ Prod.ext (funext fun ⟨i, hi⟩ ↦ ?_) (funext fun ⟨i, hi⟩ ↦ ?_)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
    simp [piFinsetMap_apply_mk R M f _ _ ha, piFinsetMap_apply_mk R M f _ _ (h ha)]
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (show i ∈ (J \ I).map f by rwa [Finset.map_sdiff])
    simp [piFinsetMap_apply_mk R M f _ _ ha,
      piFinsetMap_apply_mk R M f _ _ (Finset.mem_sdiff.1 ha).1]

/-- **The splitting of a family over `K ∖ I` along `I ⊆ J ⊆ K`**: the linear equivalence
`(∀ i : K ∖ I, M i) ≃ (∀ i : K ∖ J, M i) × (∀ i : J ∖ I, M i)` that takes the restrictions to
`K ∖ J` and to `J ∖ I` (`LinearEquiv.fst_piFinsetSdiffSdiff_apply`,
`LinearEquiv.snd_piFinsetSdiffSdiff_apply`). It is the splitting `piFinsetSdiff` along
`J ∖ I ⊆ K ∖ I`, with `(K ∖ I) ∖ (J ∖ I)` identified with `K ∖ J` by `piFinsetCongr`, followed
by the exchange of the two factors. -/
def piFinsetSdiffSdiff {K : Finset ι} (hIJ : I ⊆ J) (hJK : J ⊆ K) :
    (∀ i : (K \ I : Finset ι), M i) ≃ₗ[R]
      (∀ i : (K \ J : Finset ι), M i) × ∀ i : (J \ I : Finset ι), M i :=
  piFinsetSdiff R M (Finset.sdiff_subset_sdiff hJK subset_rfl) ≪≫ₗ
    (LinearEquiv.refl R _).prodCongr (piFinsetCongr R M (sdiff_sdiff_sdiff_cancel_right hIJ)) ≪≫ₗ
    LinearEquiv.prodComm R _ _

theorem piFinsetSdiffSdiff_def {K : Finset ι} (hIJ : I ⊆ J) (hJK : J ⊆ K) :
    piFinsetSdiffSdiff R M hIJ hJK =
      piFinsetSdiff R M (Finset.sdiff_subset_sdiff hJK subset_rfl) ≪≫ₗ
        (LinearEquiv.refl R _).prodCongr
          (piFinsetCongr R M (sdiff_sdiff_sdiff_cancel_right hIJ)) ≪≫ₗ
        LinearEquiv.prodComm R _ _ :=
  (rfl)

/-- The first component of the splitting of a family over `K ∖ I` along `I ⊆ J ⊆ K` is its
restriction to `K ∖ J`. -/
@[simp]
theorem fst_piFinsetSdiffSdiff_apply {K : Finset ι} (hIJ : I ⊆ J) (hJK : J ⊆ K)
    (x : ∀ i : (K \ I : Finset ι), M i) (j : (K \ J : Finset ι)) :
    (piFinsetSdiffSdiff R M hIJ hJK x).1 j =
      x ⟨j, Finset.sdiff_subset_sdiff subset_rfl hIJ j.property⟩ :=
  (rfl)

/-- The second component of the splitting of a family over `K ∖ I` along `I ⊆ J ⊆ K` is its
restriction to `J ∖ I`. -/
@[simp]
theorem snd_piFinsetSdiffSdiff_apply {K : Finset ι} (hIJ : I ⊆ J) (hJK : J ⊆ K)
    (x : ∀ i : (K \ I : Finset ι), M i) (j : (J \ I : Finset ι)) :
    (piFinsetSdiffSdiff R M hIJ hJK x).2 j =
      x ⟨j, Finset.sdiff_subset_sdiff hJK subset_rfl j.property⟩ :=
  (rfl)

/-- At an index of `J`, the gluing of a family on `K ∖ J` and a family on `J ∖ I` into a family
on `K ∖ I` takes the value of the second. -/
@[simp]
theorem piFinsetSdiffSdiff_symm_apply_of_mem {K : Finset ι} (hIJ : I ⊆ J) (hJK : J ⊆ K)
    (p : (∀ i : (K \ J : Finset ι), M i) × ∀ i : (J \ I : Finset ι), M i)
    {i : (K \ I : Finset ι)} (hi : (i : ι) ∈ J) :
    (piFinsetSdiffSdiff R M hIJ hJK).symm p i =
      p.2 ⟨i, Finset.mem_sdiff.2 ⟨hi, (Finset.mem_sdiff.1 i.property).2⟩⟩ := by
  simp [piFinsetSdiffSdiff_def, piFinsetSdiff_symm_apply_of_mem R M _ _
    (Finset.mem_sdiff.2 ⟨hi, (Finset.mem_sdiff.1 i.property).2⟩)]

/-- At an index of `K ∖ I` outside `J`, the gluing of a family on `K ∖ J` and a family on `J ∖ I`
into a family on `K ∖ I` takes the value of the first. -/
@[simp]
theorem piFinsetSdiffSdiff_symm_apply_of_notMem {K : Finset ι} (hIJ : I ⊆ J) (hJK : J ⊆ K)
    (p : (∀ i : (K \ J : Finset ι), M i) × ∀ i : (J \ I : Finset ι), M i)
    {i : (K \ I : Finset ι)} (hi : (i : ι) ∉ J) :
    (piFinsetSdiffSdiff R M hIJ hJK).symm p i =
      p.1 ⟨i, Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 i.property).1, hi⟩⟩ := by
  simp [piFinsetSdiffSdiff_def,
    piFinsetSdiff_symm_apply_of_notMem R M _ _ fun h ↦ hi (Finset.mem_sdiff.1 h).1]

end LinearEquiv

namespace MulEquiv

/-- For an embedding `f : ι' ↪ ι` and finite sets `s ⊆ t` of `ι'`, the relabelling
`MulEquiv.piFinsetMap π f t g` of a family `g` on `t` is trivial on `s.map f` if and only if `g`
is trivial on `s`. -/
@[to_additive /-- For an embedding `f : ι' ↪ ι` and finite sets `s ⊆ t` of `ι'`, the relabelling
`AddEquiv.piFinsetMap π f t g` of a family `g` on `t` vanishes on `s.map f` if and only if `g`
vanishes on `s`. -/]
theorem restrict₂_piFinsetMap_eq_one_iff {ι ι' : Type*} (π : ι → Type*) [∀ i, MulOneClass (π i)]
    (f : ι' ↪ ι) {s t : Finset ι'} (h : s ⊆ t) (g : ∀ i : t, π (f i)) :
    Finset.restrict₂ (Finset.map_subset_map.2 h) (piFinsetMap π f t g) = 1 ↔
      Finset.restrict₂ (π := fun i ↦ π (f i)) h g = 1 := by
  rw [restrict₂_piFinsetMap, EmbeddingLike.map_eq_one_iff]

end MulEquiv

end
