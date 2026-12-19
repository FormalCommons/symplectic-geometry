/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import TauCeti.Algebra.Homology.Embedding.DownNatAdd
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

It is Mathlib's `ComplexShape.Embedding.liftExtend` of the chain map from the restriction of `K`
along `embeddingDownNatAdd k` to `L`; the lifting condition holds by Tau Ceti's
`ComplexShape.Embedding.hasLift_of_isTruncLE`. The construction is the one of Tau Ceti's
`TauCeti.ChainComplex.capChainMap` and `HomologicalComplex₂.dropRowZero`, with the degreewise
maps given as data.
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

/-- In degree `n + k`, the chain map `liftExtendDownNatAdd k f comm` is `f n` followed by the
identification of `L.X n` with the degree `n + k` of `L` placed `k` degrees higher. -/
@[reassoc]
lemma liftExtendDownNatAdd_f (n : ℕ) :
    (liftExtendDownNatAdd k f comm).f (n + k) =
      f n ≫ (L.extendXIso (embeddingDownNatAdd k) (embeddingDownNatAdd_f k n)).inv := by
  rw [liftExtendDownNatAdd,
    (embeddingDownNatAdd k).liftExtend_f _ _ (embeddingDownNatAdd_f k n)]
  simp [restrictionHomOfDownNatAdd, HomologicalComplex.restrictionXIso]

/-- In degree `n + k`, the chain map `liftExtendDownNatAdd k f comm`, read in `L.X n`, is
`f n`. -/
@[reassoc (attr := simp)]
lemma liftExtendDownNatAdd_f_comp_extendXIso_hom (n : ℕ) :
    (liftExtendDownNatAdd k f comm).f (n + k) ≫
        (L.extendXIso (embeddingDownNatAdd k) (embeddingDownNatAdd_f k n)).hom = f n := by
  simp [liftExtendDownNatAdd_f]

end ChainComplex

end
