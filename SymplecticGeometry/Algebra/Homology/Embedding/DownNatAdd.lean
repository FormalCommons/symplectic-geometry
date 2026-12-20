/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import TauCeti.Algebra.Homology.Embedding.DownNatAdd
public import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.MorphismProperty.Basic
import SymplecticGeometry.Algebra.Homology.Embedding.IsSupported
import Mathlib.Algebra.Homology.Embedding.HomEquiv
import TauCeti.Algebra.Homology.Embedding.HomEquiv

/-!
# Chain maps that lower degrees by `k`

Let `K` and `L` be chain complexes indexed by `ℕ`, and let `L.extend (embeddingDownNatAdd k)` be
`L` placed `k` degrees higher, with zero objects in the degrees below `k`, along Tau Ceti's
embedding `ComplexShape.embeddingDownNatAdd k : n ↦ n + k`. A family of maps
`f n : K.X (n + k) ⟶ L.X n` that commutes with the differentials gives a chain map
`K ⟶ L.extend (embeddingDownNatAdd k)` (`ChainComplex.liftExtendDownNatAdd`), whose component
in degree `n + k` is `f n` followed by the identification of that degree of the extension with
`L.X n` (`ChainComplex.liftExtendDownNatAdd_f`).

A chain map into `L.extend (embeddingDownNatAdd k)` is determined by its components in the
degrees `n + k`, since Mathlib's instance makes it strictly supported on the embedding
(`HomologicalComplex.hom_ext_of_isStrictlySupported`), so `liftExtendDownNatAdd` is the only
chain map with components `f n` (`ChainComplex.eq_liftExtendDownNatAdd`), and it is natural in
`K` and `L` (`ChainComplex.comp_liftExtendDownNatAdd`,
`ChainComplex.liftExtendDownNatAdd_comp_extendMap`). In a degree `m = n + k` its component is
isomorphic, as an arrow, to `f n` (`ChainComplex.liftExtendDownNatAddfArrowIso`), so it is an
isomorphism, a monomorphism or an epimorphism exactly when `f n` is
(`ChainComplex.isIso_liftExtendDownNatAdd_f_iff` and its variants).

These lemmas are the counterparts, for `liftExtendDownNatAdd`, of Mathlib's
`ComplexShape.Embedding.liftExtend_f`, `ComplexShape.Embedding.liftExtendfArrowIso`,
`ComplexShape.Embedding.isIso_liftExtend_f_iff`, `ComplexShape.Embedding.mono_liftExtend_f_iff`,
`ComplexShape.Embedding.epi_liftExtend_f_iff`, `ComplexShape.Embedding.homRestrict_precomp` and
`ComplexShape.Embedding.homRestrict_comp_extendMap`; the three criteria are proved from the arrow
isomorphism, as Mathlib proves its own.

It is Mathlib's `ComplexShape.Embedding.liftExtend` of the chain map from the restriction of `K`
along `embeddingDownNatAdd k` to `L`; the lifting condition holds by Tau Ceti's
`ComplexShape.Embedding.hasLift_of_isTruncLE`. The construction is the one of Tau Ceti's
`TauCeti.ChainComplex.capChainMap` and `HomologicalComplex₂.dropRowZero`, with the degreewise
maps given as data.

For `k = 0`, a chain map `f : K ⟶ L.extend (embeddingDownNatAdd 0)` followed in degree `n` by a
chain map `ψ : L ⟶ Z` computes, in homology, the map of any chain map `φ : K ⟶ Z` that agrees with
it in degree `n`, through Mathlib's `HomologicalComplex.extendHomologyIso`
(`ChainComplex.homologyMap_eq_homologyMap_comp_extendHomologyIso_hom_comp_homologyMap`).
-/

public section

open CategoryTheory Limits ComplexShape

namespace ChainComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {K L : ChainComplex C ℕ} (k : ℕ)
  (f : ∀ n, K.X (n + k) ⟶ L.X n)
  (comm : ∀ n, K.d (n + 1 + k) (n + k) ≫ f n = f (n + 1) ≫ L.d (n + 1) n)

/-- The chain map from the restriction of `K` along `n ↦ n + k` to `L` given by maps
`f n : K.X (n + k) ⟶ L.X n` that commute with the differentials. -/
private noncomputable def restrictionHomOfDownNatAdd :
    K.restriction (embeddingDownNatAdd k) ⟶ L where
  f n := (K.restrictionXIso (embeddingDownNatAdd k) (embeddingDownNatAdd_f k n)).hom ≫ f n
  comm' := by
    rintro _ n rfl
    rw [HomologicalComplex.restriction_d_eq _ _ (embeddingDownNatAdd_f k (n + 1))
      (embeddingDownNatAdd_f k n)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, comm]

variable [HasZeroObject C]

/-- The chain map from `K` to `L` placed `k` degrees higher given by maps
`f n : K.X (n + k) ⟶ L.X n` that commute with the differentials. In degree `n + k` it is `f n`
(`ChainComplex.liftExtendDownNatAdd_f`); in the degrees below `k` its target is zero. -/
noncomputable def liftExtendDownNatAdd : K ⟶ L.extend (embeddingDownNatAdd k) :=
  (embeddingDownNatAdd k).liftExtend (restrictionHomOfDownNatAdd k f comm)
    ((embeddingDownNatAdd k).hasLift_of_isTruncLE _)

/-- In a degree `m = n + k`, the chain map `liftExtendDownNatAdd k f comm` is `f n`, between the
identifications of `K.X m` with `K.X (n + k)` and of `L.X n` with the degree `m` of `L` placed
`k` degrees higher. -/
@[reassoc]
lemma liftExtendDownNatAdd_f_of_eq {n m : ℕ} (h : n + k = m) :
    (liftExtendDownNatAdd k f comm).f m = (K.XIsoOfEq h).inv ≫ f n ≫
      (L.extendXIso (embeddingDownNatAdd k) ((embeddingDownNatAdd_f k n).trans h)).inv := by
  rw [liftExtendDownNatAdd,
    (embeddingDownNatAdd k).liftExtend_f _ _ ((embeddingDownNatAdd_f k n).trans h)]
  subst h
  simp [restrictionHomOfDownNatAdd, HomologicalComplex.restrictionXIso]

/-- In degree `n + k`, the chain map `liftExtendDownNatAdd k f comm` is `f n` followed by the
identification of `L.X n` with the degree `n + k` of `L` placed `k` degrees higher. -/
@[reassoc]
lemma liftExtendDownNatAdd_f (n : ℕ) :
    (liftExtendDownNatAdd k f comm).f (n + k) =
      f n ≫ (L.extendXIso (embeddingDownNatAdd k) (embeddingDownNatAdd_f k n)).inv := by
  simp [liftExtendDownNatAdd_f_of_eq k f comm rfl]

/-- In degree `n + k`, the chain map `liftExtendDownNatAdd k f comm`, read in `L.X n`, is
`f n`. -/
@[reassoc (attr := simp)]
lemma liftExtendDownNatAdd_f_comp_extendXIso_hom (n : ℕ) :
    (liftExtendDownNatAdd k f comm).f (n + k) ≫
        (L.extendXIso (embeddingDownNatAdd k) (embeddingDownNatAdd_f k n)).hom = f n := by
  simp [liftExtendDownNatAdd_f]

/-- A chain map into `L` placed `k` degrees higher whose component in degree `n + k`, read in
`L.X n`, is `f n` for every `n` is `liftExtendDownNatAdd k f comm`. -/
lemma eq_liftExtendDownNatAdd {ψ : K ⟶ L.extend (embeddingDownNatAdd k)}
    (h : ∀ n, ψ.f (n + k) ≫
      (L.extendXIso (embeddingDownNatAdd k) (embeddingDownNatAdd_f k n)).hom = f n) :
    ψ = liftExtendDownNatAdd k f comm :=
  HomologicalComplex.hom_ext_of_isStrictlySupported (embeddingDownNatAdd k) fun n ↦ by
    rw [embeddingDownNatAdd_f,
      ← cancel_mono (L.extendXIso (embeddingDownNatAdd k) (embeddingDownNatAdd_f k n)).hom, h,
      liftExtendDownNatAdd_f_comp_extendXIso_hom]

/-- Precomposing `liftExtendDownNatAdd k f comm` with a chain map `α : K' ⟶ K` gives the chain map
of the maps `α.f (n + k) ≫ f n`. -/
@[reassoc]
lemma comp_liftExtendDownNatAdd {K' : ChainComplex C ℕ} (α : K' ⟶ K) :
    α ≫ liftExtendDownNatAdd k f comm =
      liftExtendDownNatAdd k (fun n ↦ α.f (n + k) ≫ f n)
        (fun n ↦ by rw [← α.comm_assoc, comm, Category.assoc]) :=
  HomologicalComplex.hom_ext_of_isStrictlySupported (embeddingDownNatAdd k) fun n ↦ by
    rw [embeddingDownNatAdd_f]
    simp [liftExtendDownNatAdd_f]

/-- Following `liftExtendDownNatAdd k f comm` by the map that a chain map `β : L ⟶ L'` induces
between the complexes placed `k` degrees higher gives the chain map of the maps `f n ≫ β.f n`. -/
@[reassoc]
lemma liftExtendDownNatAdd_comp_extendMap {L' : ChainComplex C ℕ} (β : L ⟶ L') :
    liftExtendDownNatAdd k f comm ≫ HomologicalComplex.extendMap β (embeddingDownNatAdd k) =
      liftExtendDownNatAdd k (fun n ↦ f n ≫ β.f n)
        (fun n ↦ by rw [reassoc_of% (comm n), Category.assoc, β.comm]) :=
  HomologicalComplex.hom_ext_of_isStrictlySupported (embeddingDownNatAdd k) fun n ↦ by
    rw [embeddingDownNatAdd_f]
    simp [liftExtendDownNatAdd_f,
      HomologicalComplex.extendMap_f β (embeddingDownNatAdd k) (embeddingDownNatAdd_f k n)]

/-- In a degree `m = n + k`, the component of `liftExtendDownNatAdd k f comm`, as an arrow, is
isomorphic to `f n`, through the identifications of `K.X m` with `K.X (n + k)` and of the degree
`m` of `L` placed `k` degrees higher with `L.X n`. -/
noncomputable def liftExtendDownNatAddfArrowIso {n m : ℕ} (h : n + k = m) :
    Arrow.mk ((liftExtendDownNatAdd k f comm).f m) ≅ Arrow.mk (f n) :=
  Arrow.isoMk (K.XIsoOfEq h).symm
    (L.extendXIso (embeddingDownNatAdd k) ((embeddingDownNatAdd_f k n).trans h))
    (by simp [liftExtendDownNatAdd_f_of_eq k f comm h])

/-- In a degree `m = n + k`, the chain map `liftExtendDownNatAdd k f comm` is an isomorphism if and
only if `f n` is. -/
lemma isIso_liftExtendDownNatAdd_f_iff {n m : ℕ} (h : n + k = m) :
    IsIso ((liftExtendDownNatAdd k f comm).f m) ↔ IsIso (f n) :=
  (MorphismProperty.isomorphisms C).arrow_mk_iso_iff (liftExtendDownNatAddfArrowIso k f comm h)

/-- In a degree `m = n + k`, the chain map `liftExtendDownNatAdd k f comm` is a monomorphism if
and only if `f n` is. -/
lemma mono_liftExtendDownNatAdd_f_iff {n m : ℕ} (h : n + k = m) :
    Mono ((liftExtendDownNatAdd k f comm).f m) ↔ Mono (f n) :=
  (MorphismProperty.monomorphisms C).arrow_mk_iso_iff (liftExtendDownNatAddfArrowIso k f comm h)

/-- In a degree `m = n + k`, the chain map `liftExtendDownNatAdd k f comm` is an epimorphism if
and only if `f n` is. -/
lemma epi_liftExtendDownNatAdd_f_iff {n m : ℕ} (h : n + k = m) :
    Epi ((liftExtendDownNatAdd k f comm).f m) ↔ Epi (f n) :=
  (MorphismProperty.epimorphisms C).arrow_mk_iso_iff (liftExtendDownNatAddfArrowIso k f comm h)

section Homology

variable {C : Type*} [Category* C] [Abelian C] {K L Z : ChainComplex C ℕ}

/-- Let `f : K ⟶ L.extend (embeddingDownNatAdd 0)`, `ψ : L ⟶ Z` and `φ : K ⟶ Z` be chain maps
such that, in degree `n`, `φ` is `f` read in `L.X n` through `HomologicalComplex.extendXIso`,
followed by `ψ`. Then in degree `n` the map induced by `φ` in homology is the map induced by `f`,
read through `HomologicalComplex.extendHomologyIso`, followed by the map induced by `ψ`. -/
lemma homologyMap_eq_homologyMap_comp_extendHomologyIso_hom_comp_homologyMap
    (f : K ⟶ L.extend (embeddingDownNatAdd 0)) (ψ : L ⟶ Z) (φ : K ⟶ Z) (n : ℕ)
    (hφ : φ.f n = f.f n ≫ (L.extendXIso (embeddingDownNatAdd 0) (embeddingDownNatAdd_f 0 n)).hom ≫
      ψ.f n) :
    HomologicalComplex.homologyMap φ n =
      HomologicalComplex.homologyMap f n ≫
        (L.extendHomologyIso (embeddingDownNatAdd 0) (embeddingDownNatAdd_f 0 n)).hom ≫
        HomologicalComplex.homologyMap ψ n := by
  rw [← cancel_epi (K.homologyπ n), HomologicalComplex.homologyπ_naturality,
    HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.homologyπ_extendHomologyIso_hom_assoc,
    HomologicalComplex.homologyπ_naturality, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono (Z.iCycles n)]
  simp [hφ]

end Homology

end ChainComplex

end
