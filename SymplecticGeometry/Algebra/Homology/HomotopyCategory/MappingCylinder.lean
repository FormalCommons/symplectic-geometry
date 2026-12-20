/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone

/-!
# The mapping cylinder of a map of cochain complexes

Let `C` be a preadditive category with binary biproducts and `f : K ⟶ L` a map of cochain
complexes in `C`, indexed by `ℤ`. The mapping cylinder of `f` is the mapping cone of the map
`biprod.lift (𝟙 K) (-f) : K ⟶ K ⊞ L`; in degree `n` it is `K.X (n + 1) ⊞ (K ⊞ L).X n`. For
`f = 𝟙 K` this is the construction of Mathlib's `HomologicalComplex.cylinder`.

* `CochainComplex.mappingCylinder f`: the mapping cylinder;
* `CochainComplex.mappingCylinder.ι₀ f : K ⟶ mappingCylinder f`: the inclusion of the source;
* `CochainComplex.mappingCylinder.ι₁ f : L ⟶ mappingCylinder f`: the inclusion of the target;
* `CochainComplex.mappingCylinder.π f : mappingCylinder f ⟶ L`: the projection to the target,
  with `ι₀ f ≫ π f = f` and `ι₁ f ≫ π f = 𝟙 L`, so that `π f` is a split epimorphism;
* `CochainComplex.mappingCylinder.homotopyEquiv f`: `π f` is a homotopy equivalence, with
  inverse `ι₁ f`;
* `CochainComplex.mappingCylinder.map`: the map of mapping cylinders induced by a commutative
  square, which commutes with the inclusions and the projections.

The components in each degree of these maps are stated with Mathlib's
`CochainComplex.mappingCone.inl`, `inr`, `fst` and `snd` and the components of the biproduct
`K ⊞ L`; those of `map` come from Tau Ceti's `CochainComplex.mappingCone.inl_v_map_f` and
`inr_f_map_f`.

The homotopy between `π f ≫ ι₁ f` and the identity is built with Mathlib's
`CochainComplex.mappingCone.descHomotopy`; it plays the role of Mathlib's
`HomologicalComplex.cylinder.πCompι₀Homotopy`.

## References

* [C. Weibel, *An Introduction to Homological Algebra*][Weibel1994], Section 1.5: the mapping
  cylinder of a map of chain complexes, and its homotopy equivalence with the target. Weibel
  works with chain complexes; here the signs are those of Mathlib's mapping cone.
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace CochainComplex

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  {K L : CochainComplex C ℤ} (f : K ⟶ L)

/-- The mapping cylinder of a map `f : K ⟶ L` of cochain complexes: the mapping cone of
`biprod.lift (𝟙 K) (-f) : K ⟶ K ⊞ L`. It is reducible, so that Mathlib's API of mapping cones
applies to it. -/
noncomputable abbrev mappingCylinder : CochainComplex C ℤ :=
  mappingCone (biprod.lift (𝟙 K) (-f))

namespace mappingCylinder

/-- The inclusion of the source of `f` into its mapping cylinder. -/
noncomputable def ι₀ : K ⟶ mappingCylinder f :=
  biprod.inl ≫ mappingCone.inr (biprod.lift (𝟙 K) (-f))

/-- The inclusion of the target of `f` into its mapping cylinder. -/
noncomputable def ι₁ : L ⟶ mappingCylinder f :=
  biprod.inr ≫ mappingCone.inr (biprod.lift (𝟙 K) (-f))

/-- The projection of the mapping cylinder of `f` to the target of `f`: it is zero on the shifted
copy of `K`, and `f` and `𝟙 L` on `K ⊞ L`. -/
noncomputable def π : mappingCylinder f ⟶ L :=
  mappingCone.desc (biprod.lift (𝟙 K) (-f)) 0 (biprod.desc f (𝟙 L)) (by simp)

lemma ι₀_def : ι₀ f = biprod.inl ≫ mappingCone.inr (biprod.lift (𝟙 K) (-f)) := (rfl)

lemma ι₁_def : ι₁ f = biprod.inr ≫ mappingCone.inr (biprod.lift (𝟙 K) (-f)) := (rfl)

lemma π_def :
    π f = mappingCone.desc (biprod.lift (𝟙 K) (-f)) 0 (biprod.desc f (𝟙 L)) (by simp) := (rfl)

@[reassoc (attr := simp)]
lemma ι₀_π : ι₀ f ≫ π f = f := by
  simp [ι₀_def, π_def]

@[reassoc (attr := simp)]
lemma ι₁_π : ι₁ f ≫ π f = 𝟙 L := by
  simp [ι₁_def, π_def]

/-- The projection of a mapping cylinder to the target is split by the inclusion of the
target. -/
noncomputable def splitEpiπ : SplitEpi (π f) := ⟨ι₁ f, ι₁_π f⟩

instance : IsSplitEpi (π f) := ⟨⟨splitEpiπ f⟩⟩

instance : Mono (ι₁ f) := mono_of_mono_fac (ι₁_π f)

/-! ### Components in each degree -/

lemma ι₀_f (n : ℤ) :
    (ι₀ f).f n = (biprod.inl : K ⟶ K ⊞ L).f n ≫ (mappingCone.inr _).f n := (rfl)

lemma ι₁_f (n : ℤ) :
    (ι₁ f).f n = (biprod.inr : L ⟶ K ⊞ L).f n ≫ (mappingCone.inr _).f n := (rfl)

lemma π_f (n : ℤ) :
    (π f).f n = (mappingCone.snd (biprod.lift (𝟙 K) (-f))).v n n (add_zero n) ≫
      (biprod.desc f (𝟙 L) : K ⊞ L ⟶ L).f n := by
  simp [π_def, mappingCone.desc_f _ _ _ _ n (n + 1) rfl]

@[reassoc (attr := simp)]
lemma ι₀_f_fst_v (p q : ℤ) (hpq : p + 1 = q) :
    (ι₀ f).f p ≫ (mappingCone.fst (biprod.lift (𝟙 K) (-f))).val.v p q hpq = 0 := by
  simp [ι₀_f]

@[reassoc (attr := simp)]
lemma ι₀_f_snd_v (p : ℤ) :
    (ι₀ f).f p ≫ (mappingCone.snd (biprod.lift (𝟙 K) (-f))).v p p (add_zero p) =
      (biprod.inl : K ⟶ K ⊞ L).f p := by
  simp [ι₀_f]

@[reassoc (attr := simp)]
lemma ι₁_f_fst_v (p q : ℤ) (hpq : p + 1 = q) :
    (ι₁ f).f p ≫ (mappingCone.fst (biprod.lift (𝟙 K) (-f))).val.v p q hpq = 0 := by
  simp [ι₁_f]

@[reassoc (attr := simp)]
lemma ι₁_f_snd_v (p : ℤ) :
    (ι₁ f).f p ≫ (mappingCone.snd (biprod.lift (𝟙 K) (-f))).v p p (add_zero p) =
      (biprod.inr : L ⟶ K ⊞ L).f p := by
  simp [ι₁_f]

@[reassoc (attr := simp)]
lemma inl_v_π_f (p q : ℤ) (hpq : p + -1 = q) :
    (mappingCone.inl (biprod.lift (𝟙 K) (-f))).v p q hpq ≫ (π f).f q = 0 := by
  simp [π_def]

@[reassoc (attr := simp)]
lemma inr_f_π_f (p : ℤ) :
    (mappingCone.inr (biprod.lift (𝟙 K) (-f))).f p ≫ (π f).f p =
      (biprod.desc f (𝟙 L) : K ⊞ L ⟶ L).f p := by
  simp [π_def]

@[reassoc (attr := simp)]
lemma ι₀_f_π_f (n : ℤ) : (ι₀ f).f n ≫ (π f).f n = f.f n := by
  rw [← comp_f, ι₀_π]

@[reassoc (attr := simp)]
lemma ι₁_f_π_f (n : ℤ) : (ι₁ f).f n ≫ (π f).f n = 𝟙 _ := by
  rw [← comp_f, ι₁_π, id_f]

instance (n : ℤ) : IsSplitEpi ((π f).f n) := ⟨⟨⟨(ι₁ f).f n, ι₁_f_π_f f n⟩⟩⟩

/-! ### The homotopy equivalence with the target -/

open HomComplex in
/-- The composite of the projection of a mapping cylinder to the target with the inclusion of
the target is homotopic to the identity. -/
noncomputable def πCompι₁Homotopy : Homotopy (π f ≫ ι₁ f) (𝟙 (mappingCylinder f)) :=
  mappingCone.descHomotopy _ _ _ 0
    (-(Cochain.ofHom (biprod.fst : K ⊞ L ⟶ K)).comp
      (mappingCone.inl (biprod.lift (𝟙 K) (-f))) (zero_add _))
    (by
      ext p q hpq
      simp [Cochain.comp_v _ _ (add_zero (-1)) p q q hpq (add_zero q),
        Cochain.comp_v _ _ (zero_add (-1)) p p q (add_zero p) hpq])
    (by
      rw [δ_neg, δ_ofHom_comp, mappingCone.δ_inl, ← Cochain.ofHom_comp, ← Cochain.ofHom_neg,
        ← Cochain.ofHom_add]
      congr 1
      refine biprod.hom_ext' _ _ ?_ ?_
      · simp [ι₁_def, π_def, biprod.lift_eq]
      · simp [ι₁_def, π_def])

/-- The projection of a mapping cylinder to the target is a homotopy equivalence, with inverse
the inclusion of the target. -/
noncomputable def homotopyEquiv : HomotopyEquiv (mappingCylinder f) L where
  hom := π f
  inv := ι₁ f
  homotopyHomInvId := πCompι₁Homotopy f
  homotopyInvHomId := Homotopy.ofEq (ι₁_π f)

@[simp]
lemma homotopyEquiv_hom : (homotopyEquiv f).hom = π f := (rfl)

@[simp]
lemma homotopyEquiv_inv : (homotopyEquiv f).inv = ι₁ f := (rfl)

/-! ### Maps of mapping cylinders -/

section map

variable {f} {K' L' K'' L'' : CochainComplex C ℤ} {f' : K' ⟶ L'} {f'' : K'' ⟶ L''}
  (a : K ⟶ K') (b : L ⟶ L') (comm : f ≫ b = a ≫ f')

/-- The map of mapping cylinders induced by a commutative square `f ≫ b = a ≫ f'`: the map of
mapping cones induced by `a` and `biprod.map a b`. -/
noncomputable def map : mappingCylinder f ⟶ mappingCylinder f' :=
  mappingCone.map _ _ a (biprod.map a b) (by apply biprod.hom_ext <;> simp [comm])

lemma map_def :
    map a b comm = mappingCone.map _ _ a (biprod.map a b)
      (by apply biprod.hom_ext <;> simp [comm]) := (rfl)

@[reassoc (attr := simp)]
lemma inl_v_map_f (p q : ℤ) (hpq : p + -1 = q) :
    (mappingCone.inl (biprod.lift (𝟙 K) (-f))).v p q hpq ≫ (map a b comm).f q =
      a.f p ≫ (mappingCone.inl (biprod.lift (𝟙 K') (-f'))).v p q hpq := by
  simp [map_def]

@[reassoc (attr := simp)]
lemma inr_f_map_f (p : ℤ) :
    (mappingCone.inr (biprod.lift (𝟙 K) (-f))).f p ≫ (map a b comm).f p =
      (biprod.map a b).f p ≫ (mappingCone.inr (biprod.lift (𝟙 K') (-f'))).f p := by
  simp [map_def]

@[reassoc (attr := simp)]
lemma ι₀_map : ι₀ f ≫ map a b comm = a ≫ ι₀ f' := by
  ext n
  have hn := HomologicalComplex.congr_hom (biprod.inl_map a b) n
  simp only [comp_f] at hn
  simp [ι₀_f, reassoc_of% hn]

@[reassoc (attr := simp)]
lemma ι₁_map : ι₁ f ≫ map a b comm = b ≫ ι₁ f' := by
  ext n
  have hn := HomologicalComplex.congr_hom (biprod.inr_map a b) n
  simp only [comp_f] at hn
  simp [ι₁_f, reassoc_of% hn]

@[reassoc (attr := simp)]
lemma map_π : map a b comm ≫ π f' = π f ≫ b := by
  have h : biprod.map a b ≫ biprod.desc f' (𝟙 L') = biprod.desc f (𝟙 L) ≫ b := by
    apply biprod.hom_ext' <;> simp [comm]
  ext n
  have hn := HomologicalComplex.congr_hom h n
  simp only [comp_f] at hn
  refine mappingCone.ext_from _ (n + 1) n rfl ?_ ?_
  · simp
  · simpa using hn

lemma map_comp (a' : K' ⟶ K'') (b' : L' ⟶ L'') (comm' : f' ≫ b' = a' ≫ f'') :
    map (a ≫ a') (b ≫ b') (by rw [reassoc_of% comm, comm', Category.assoc]) =
      map a b comm ≫ map a' b' comm' := by
  have h : biprod.map (a ≫ a') (b ≫ b') = biprod.map a b ≫ biprod.map a' b' := by
    apply biprod.hom_ext <;> simp
  ext n
  have hn := HomologicalComplex.congr_hom h n
  simp only [comp_f] at hn
  refine mappingCone.ext_from _ (n + 1) n rfl ?_ ?_
  · simp
  · simp [reassoc_of% hn]

end map

@[simp]
lemma map_id : map (𝟙 K) (𝟙 L) (by simp) = 𝟙 (mappingCylinder f) := by
  have h : biprod.map (𝟙 K) (𝟙 L) = 𝟙 _ := by
    apply biprod.hom_ext <;> simp
  ext n
  refine mappingCone.ext_from _ (n + 1) n rfl ?_ ?_
  · simp
  · simp [h]

end mappingCylinder

end CochainComplex

end
