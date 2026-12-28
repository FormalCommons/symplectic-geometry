/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone.Basic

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
* `CochainComplex.mappingCylinder.splitting f`: the short complex `K ⟶ K ⊞ L ⟶ L`, whose
  first map is the one above and whose second is `biprod.desc f (𝟙 L)`, is split by chain maps;
* `CochainComplex.mappingCylinder.ι₀ShortComplexSplitting f n`: in each degree `n`, the
  inclusion of the source `(ι₀ f).f n` and the projection of `(mappingCylinder f).X n` onto
  `K.X (n + 1) ⊞ L.X n` form a split short complex `ι₀ShortComplex f n`; so `(ι₀ f).f n` is a
  split monomorphism, `ι₀CokernelIso f n` identifies its cokernel with `K.X (n + 1) ⊞ L.X n`, and
  `projective_cokernel_ι₀_f` and `projective_X` give the projectivity of that cokernel and of
  `(mappingCylinder f).X n` from that of the terms of `K` and `L`;
* `CochainComplex.mappingCylinder.homotopyEquiv f`: `π f` is a homotopy equivalence, with
  inverse `ι₁ f`;
* `CochainComplex.mappingCylinder.map`: the map of mapping cylinders induced by a commutative
  square, which commutes with the inclusions and the projections.

The components in each degree of these maps are stated with Mathlib's
`CochainComplex.mappingCone.inl`, `inr`, `fst` and `snd` and the components of the biproduct
`K ⊞ L`; those of `map` come from Tau Ceti's `CochainComplex.mappingCone.inl_v_map_f`,
`inr_f_map_f`, `map_f_fst_v` and `map_f_snd_v`, and `map_id` and `map_comp` from Mathlib's
`CochainComplex.mappingCone.map_id` and `map_comp`.

The homotopy equivalence is Tau Ceti's
`CategoryTheory.ShortComplex.Splitting.homotopyCofiberHomotopyEquiv` for `splitting f`: the
mapping cone of the first map of a short complex split by chain maps is homotopy equivalent to
its third object. Two lemmas at the head of the file, in the namespace
`CochainComplex.mappingCone`, relate Mathlib's `mappingCone.inr` and `mappingCone.desc` with
zero first component to `homotopyCofiber.inr` and `homotopyCofiber.desc`, through which Tau
Ceti's result is stated. A third lemma there, `CochainComplex.mappingCone.projective_X`, gives
the projectivity of `(mappingCone φ).X n` from that of `F.X (n + 1)` and `G.X n`, through
Mathlib's `homotopyCofiber.XIsoBiprod`; that of `(mappingCylinder f).X n` follows from it.

The degreewise splitting of `ι₀ f` adapts Mathlib's
`CochainComplex.mappingCone.triangleRotateShortComplexSplitting`, the degreewise splitting of
`mappingCone.inr`, whose retraction and section are also built from `mappingCone.snd` and
`mappingCone.inl`; here they are composed with the projections and inclusions of `K ⊞ L`.

## References

* [C. Weibel, *An Introduction to Homological Algebra*][Weibel1994], Section 1.5: the mapping
  cylinder of a map of chain complexes, and its homotopy equivalence with the target. Weibel
  works with chain complexes; here the signs are those of Mathlib's mapping cone.
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace CochainComplex

namespace mappingCone

variable {C : Type*} [Category* C] [Preadditive C] {F G K : CochainComplex C ℤ} (φ : F ⟶ G)
  [HasHomotopyCofiber φ]

/-- Mathlib's `mappingCone.inr` is `homotopyCofiber.inr`. -/
lemma inr_eq_homotopyCofiber_inr : inr φ = homotopyCofiber.inr φ := (rfl)

/-- For `β : G ⟶ K` with `φ ≫ β = 0`, the map out of the mapping cone of `φ` that is zero on
`F` and `β` on `G` is the map out of `homotopyCofiber φ` induced by `β` and the homotopy
`φ ≫ β = 0`. -/
lemma desc_zero_eq_homotopyCofiber_desc (β : G ⟶ K) (h : φ ≫ β = 0) :
    desc φ 0 β (by simp [h]) = homotopyCofiber.desc φ β (Homotopy.ofEq (by simpa using h)) := by
  ext n
  -- Mathlib defines `mappingCone` as `homotopyCofiber` and `mappingCone.snd` from `sndX`, and
  -- states no lemma that relates the two, so `snd` is unfolded. The two sides then give `sndX`
  -- types that differ by that definition, which `simp` does not see through but `exact` does.
  rw [desc_f _ _ _ _ n (n + 1) rfl, homotopyCofiber.desc_f _ _ _ n (n + 1) rfl]
  simp only [snd, HomComplex.Cochain.ofHoms, HomComplex.Cochain.mk_v, HomComplex.Cochain.zero_v,
    Homotopy.ofEq_hom, Pi.zero_apply, Limits.comp_zero, zero_add, eqToHom_refl]
  exact congrArg (· ≫ _) (Category.comp_id _)

/-- In degree `n`, the mapping cone of `φ : F ⟶ G` is projective when `F.X (n + 1)` and `G.X n`
are. -/
lemma projective_X (n : ℤ) [Projective (F.X (n + 1))] [Projective (G.X n)] :
    Projective ((mappingCone φ).X n) :=
  have := HasHomotopyCofiber.hasBinaryBiproduct φ n (n + 1) rfl
  Projective.of_iso (homotopyCofiber.XIsoBiprod φ n (n + 1) rfl).symm inferInstance

end mappingCone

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

/-! ### The degreewise splitting of the inclusion of the source -/

-- As for Mathlib's `mappingCone.triangleRotateShortComplex`, `implicit_reducible` lets the
-- objects of this short complex unify with those of the mapping cylinder in
-- `ι₀ShortComplexSplitting`.
/-- The short complex `K.X n ⟶ (mappingCylinder f).X n ⟶ K.X (n + 1) ⊞ L.X n` whose first map is
the inclusion `(ι₀ f).f n` of the source and whose second map has the components
`mappingCone.fst` and `mappingCone.snd` followed by `biprod.snd : K ⊞ L ⟶ L`. -/
@[expose, simps, implicit_reducible]
noncomputable def ι₀ShortComplex (n : ℤ) : ShortComplex C :=
  ShortComplex.mk ((ι₀ f).f n)
    (biprod.lift ((mappingCone.fst (biprod.lift (𝟙 K) (-f))).val.v n (n + 1) rfl)
      ((mappingCone.snd (biprod.lift (𝟙 K) (-f))).v n n (add_zero n) ≫
        (biprod.snd : K ⊞ L ⟶ L).f n))
    (by ext <;> simp)

/-- The short complex `ι₀ShortComplex f n` is split: a retraction of `(ι₀ f).f n` is
`mappingCone.snd` followed by `biprod.fst : K ⊞ L ⟶ K`, and a section of the second map is
`mappingCone.inl` on `K.X (n + 1)` and `biprod.inr : L ⟶ K ⊞ L` followed by `mappingCone.inr` on
`L.X n`. -/
@[expose, simps]
noncomputable def ι₀ShortComplexSplitting (n : ℤ) : (ι₀ShortComplex f n).Splitting where
  r := (mappingCone.snd (biprod.lift (𝟙 K) (-f))).v n n (add_zero n) ≫
    (biprod.fst : K ⊞ L ⟶ K).f n
  s := biprod.desc ((mappingCone.inl (biprod.lift (𝟙 K) (-f))).v (n + 1) n (by lia))
    ((biprod.inr : L ⟶ K ⊞ L).f n ≫ (mappingCone.inr (biprod.lift (𝟙 K) (-f))).f n)
  f_r := by simp
  s_g := by dsimp; apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp
  id := by
    refine mappingCone.ext_from (biprod.lift (𝟙 K) (-f)) (n + 1) n rfl ?_ ?_
    · simp [ι₀_f]
    · simp [ι₀_f, ← comp_f, ← Category.assoc, ← add_f_apply, ← Preadditive.add_comp]

instance (n : ℤ) : IsSplitMono ((ι₀ f).f n) := (ι₀ShortComplexSplitting f n).isSplitMono_f

section HasZeroObject

variable [HasZeroObject C] (n : ℤ)

/-- The second map of `ι₀ShortComplex f n` is a cokernel of the inclusion `(ι₀ f).f n`. -/
noncomputable def isColimitι₀ShortComplex :
    IsColimit (CokernelCofork.ofπ (f := (ι₀ f).f n) _ (ι₀ShortComplex f n).zero) :=
  (ι₀ShortComplexSplitting f n).gIsCokernel

instance : HasCokernel ((ι₀ f).f n) := ⟨⟨⟨_, isColimitι₀ShortComplex f n⟩⟩⟩

/-- The cokernel of the inclusion of the source into the mapping cylinder is, in degree `n`,
`K.X (n + 1) ⊞ L.X n`. -/
noncomputable def ι₀CokernelIso : cokernel ((ι₀ f).f n) ≅ K.X (n + 1) ⊞ L.X n :=
  (colimit.isColimit _).coconePointUniqueUpToIso (isColimitι₀ShortComplex f n)

@[reassoc (attr := simp)]
lemma cokernel_π_ι₀CokernelIso_hom :
    cokernel.π ((ι₀ f).f n) ≫ (ι₀CokernelIso f n).hom = (ι₀ShortComplex f n).g :=
  (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom (isColimitι₀ShortComplex f n)
    WalkingParallelPair.one

/-- In degree `n`, the cokernel of the inclusion of the source into the mapping cylinder is
projective when `K.X (n + 1)` and `L.X n` are. -/
lemma projective_cokernel_ι₀_f [Projective (K.X (n + 1))] [Projective (L.X n)] :
    Projective (cokernel ((ι₀ f).f n)) :=
  Projective.of_iso (ι₀CokernelIso f n).symm inferInstance

end HasZeroObject

/-- In degree `n`, the mapping cylinder is projective when `K.X (n + 1)`, `K.X n` and `L.X n`
are. -/
lemma projective_X (n : ℤ) [Projective (K.X (n + 1))] [Projective (K.X n)] [Projective (L.X n)] :
    Projective ((mappingCylinder f).X n) :=
  have : Projective ((K ⊞ L).X n) := Projective.of_iso (biprodXIso K L n).symm inferInstance
  mappingCone.projective_X _ n

/-! ### The homotopy equivalence with the target -/

/-- The short complex `K ⟶ K ⊞ L ⟶ L` of the maps `biprod.lift (𝟙 K) (-f)` and
`biprod.desc f (𝟙 L)` is split by the chain maps `biprod.fst : K ⊞ L ⟶ K` and
`biprod.inr : L ⟶ K ⊞ L`. The mapping cylinder of `f` is the mapping cone of its first map. -/
@[expose, simps]
noncomputable def splitting :
    (ShortComplex.mk (biprod.lift (𝟙 K) (-f)) (biprod.desc f (𝟙 L)) (by simp)).Splitting where
  r := biprod.fst
  s := biprod.inr
  id := by ext1; simp [biprod.lift_eq, biprod.desc_eq]

/-- The map from the mapping cylinder to the target that is induced, as a map out of
`homotopyCofiber`, by `biprod.desc f (𝟙 L)` is the projection `π f`. -/
lemma homotopyCofiber_desc_eq_π :
    homotopyCofiber.desc (biprod.lift (𝟙 K) (-f)) (biprod.desc f (𝟙 L)) (Homotopy.ofEq (by simp))
      = π f :=
  (mappingCone.desc_zero_eq_homotopyCofiber_desc _ _ (by simp)).symm

/-- The projection of a mapping cylinder to the target is a homotopy equivalence, with inverse
the inclusion of the target. It is Tau Ceti's homotopy equivalence for `splitting f`. -/
noncomputable def homotopyEquiv : HomotopyEquiv (mappingCylinder f) L where
  hom := π f
  inv := ι₁ f
  homotopyHomInvId :=
    (Homotopy.ofEq (by
      rw [ShortComplex.Splitting.homotopyCofiberHomotopyEquiv_hom,
        ShortComplex.Splitting.homotopyCofiberHomotopyEquiv_inv, splitting_s,
        homotopyCofiber_desc_eq_π, ι₁_def, mappingCone.inr_eq_homotopyCofiber_inr]
      -- The two sides differ only in the implicit middle object of the composite: it is
      -- `mappingCone` on the left, from `ι₁_def`, and `homotopyCofiber` on the right. Mathlib
      -- defines the first as the second but states no lemma equating them, hence `rfl`.
      rfl)).trans
      ((splitting f).homotopyCofiberHomotopyEquiv fun j => ⟨j - 1, by simp⟩).homotopyHomInvId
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
lemma map_f_fst_v (p q : ℤ) (hpq : p + 1 = q) :
    (map a b comm).f p ≫ (mappingCone.fst (biprod.lift (𝟙 K') (-f'))).val.v p q hpq =
      (mappingCone.fst (biprod.lift (𝟙 K) (-f))).val.v p q hpq ≫ a.f q := by
  simp [map_def]

@[reassoc (attr := simp)]
lemma map_f_snd_v (p : ℤ) :
    (map a b comm).f p ≫ (mappingCone.snd (biprod.lift (𝟙 K') (-f'))).v p p (add_zero p) =
      (mappingCone.snd (biprod.lift (𝟙 K) (-f))).v p p (add_zero p) ≫ (biprod.map a b).f p := by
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

@[reassoc]
lemma map_comp (a' : K' ⟶ K'') (b' : L' ⟶ L'') (comm' : f' ≫ b' = a' ≫ f'') :
    map (a ≫ a') (b ≫ b') (by rw [reassoc_of% comm, comm', Category.assoc]) =
      map a b comm ≫ map a' b' comm' := by
  simp only [map_def, ← mappingCone.map_comp]
  congr 1
  apply biprod.hom_ext <;> simp

end map

@[simp]
lemma map_id : map (𝟙 K) (𝟙 L) (by simp) = 𝟙 (mappingCylinder f) := by
  rw [map_def, ← mappingCone.map_id]
  congr 1
  apply biprod.hom_ext <;> simp

end mappingCylinder

end CochainComplex

end
