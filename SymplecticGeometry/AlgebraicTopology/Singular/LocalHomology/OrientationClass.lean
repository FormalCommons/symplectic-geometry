/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.KSheaf
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Basic

/-!
# The orientation class of an oriented vector space

Let `F` be a finite-dimensional real normed space of dimension `d` and `ω` an orientation of `F`.
For every coefficient object `R` of an abelian category with coproducts, Tau Ceti's
`Orientation.localHomologyIso` identifies the local homology `H_d(F, F ∖ {0}; R)` at the origin
with `R`. This file spreads that generator over all compact subsets of `F`: it builds a morphism
`Orientation.localHomologyKPresheafSection` from the constant K-presheaf with value `R` to the
local homology K-presheaf `K ↦ H_d(F, F ∖ K; R)` (`TauCeti.localHomologyKPresheaf`), that is, a
compatible family of morphisms `R ⟶ H_d(F, F ∖ K; R)`, one for every compact `K ⊆ F`. For
module coefficients `N` and `d = finrank ℝ F`, `Orientation.orientationKSheafSection` reads it as
a morphism into the underlying K-presheaf of Tau Ceti's orientation K-sheaf
`TauCeti.orientationKSheaf N F F`, that is, a global section of it with coefficients in `N`.

The component at `K` is read through any compact set `L ⊇ K` star-convex about the origin, such
as a closed ball: the restriction `H_d(F, F ∖ L) ⟶ H_d(F, F ∖ {0})` is an isomorphism
(Tau Ceti's `TauCeti.isIso_singularHomologyMap_compl_of_starConvex`), so the generator lifts
uniquely to `L` and is then restricted to `K`
(`Orientation.localHomologyKPresheafSection_app_eq`). For the same reason a morphism from a
constant K-presheaf to the local homology K-presheaf is determined by its component at a single
point (`TauCeti.localHomologyKPresheaf_hom_ext_of_app_singleton`), so the section is the only one
whose component at the origin is the generator
(`Orientation.eq_localHomologyKPresheafSection_iff`). At a point `x` the component is an
isomorphism (`Orientation.isIso_localHomologyKPresheafSection_app_singleton`), since a closed ball
about the origin containing `x` is star-convex about `x` too. For a ring `k` and the coefficients
`k` this says that the class `s {x} ∈ H_d(F, F ∖ {x}; k)` of the section generates that module
freely (`Orientation.bijective_smul_orientationKSheafSection_app_singleton`).

Dimension `0` is included: `F` is then a point, and `Orientation.localHomologyIso` is the
augmentation, negated for the negative orientation.

## Main definitions

* `Orientation.localHomologyKPresheafSection`: the section of the local homology K-presheaf in
  the dimension of `F` selected by an orientation.
* `Orientation.orientationKSheafSection`: the same section, for module coefficients, as a global
  section of the orientation K-sheaf `TauCeti.orientationKSheaf N F F`.

## Main results

* `TauCeti.localHomologyKPresheaf_hom_ext_of_app_singleton`: two morphisms from a constant
  K-presheaf to the local homology K-presheaf of a finite-dimensional real normed space are equal
  once they agree at one point.
* `Orientation.localHomologyKPresheafSection_app_eq`: the component at a compact set `K`, through
  a compact set `L ⊇ K` star-convex about the origin.
* `Orientation.eq_localHomologyKPresheafSection_iff`: the section is characterized by its
  component at the origin.
* `Orientation.isIso_localHomologyKPresheafSection_app_singleton`,
  `Orientation.bijective_smul_localHomologyKPresheafSection_app_singleton`,
  `Orientation.bijective_smul_orientationKSheafSection_app_singleton`: the section generates the
  local homology at every point.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3: orientations of
  `ℝⁿ` and the comparison of `Hₙ(ℝⁿ | B)` with `Hₙ(ℝⁿ | x)` for balls `B`, as in Lemma 3.27.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2
  (the orientation sheaf).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Module Opposite Set TopologicalSpace

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] {R : A}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {X : A} {d : ℕ}

/-- **A morphism from a constant K-presheaf into local homology is determined at a point.** Two
morphisms `α β` from the constant K-presheaf with value `X` to the local homology K-presheaf
`K ↦ H_d(F, F ∖ K; R)` of a finite-dimensional real normed space `F` are equal if their
components at `{x}` agree, for one point `x` of `F`. -/
theorem localHomologyKPresheaf_hom_ext_of_app_singleton (x : F)
    {α β : (Functor.const (Compacts (TopCat.of F))ᵒᵖ).obj X ⟶ localHomologyKPresheaf R F d}
    (h : α.app (op {x}) = β.app (op {x})) : α = β := by
  ext K
  -- Both components at `K` are restrictions of the components at a closed ball `B ⊇ K` about
  -- `x`, which are determined by their restrictions to `{x}`, an isomorphism.
  obtain ⟨r, hr, hKr⟩ := K.unop.isCompact.isBounded.subset_closedBall_lt 0 x
  have hx : x ∈ closedBall x r := mem_closedBall_self hr.le
  let B : Compacts (TopCat.of F) := ⟨closedBall x r, isCompact_closedBall x r⟩
  have hxB : ({x} : Compacts (TopCat.of F)) ≤ B := SetLike.coe_subset_coe.1 (by simpa [B] using hx)
  have res (γ : (Functor.const (Compacts (TopCat.of F))ᵒᵖ).obj X ⟶ localHomologyKPresheaf R F d)
      {K' : Compacts (TopCat.of F)} (hK' : K' ≤ B) :
      γ.app (op K') = γ.app (op B) ≫ (localHomologyKPresheaf R F d).map (homOfLE hK').op := by
    rw [← γ.naturality, Functor.const_obj_map]
    -- The constant K-presheaf takes the value `X` everywhere only up to unfolding `Functor.const`,
    -- which `rw [Category.id_comp]` does not see.
    exact (Category.id_comp _).symm
  have : IsIso ((localHomologyKPresheaf R F d).map (homOfLE hxB).op) := by
    rw [localHomologyKPresheaf_map, localHomologyRestriction_def]
    exact isIso_singularHomologyMap_compl_of_starConvex R ((convex_closedBall x r).starConvex hx)
      hx isBounded_closedBall d
  have hB : α.app (op B) = β.app (op B) :=
    (cancel_mono ((localHomologyKPresheaf R F d).map (homOfLE hxB).op)).1
      (by rw [← res α hxB, ← res β hxB, h])
  have hKB : K.unop ≤ B := SetLike.coe_subset_coe.1 hKr
  rw [res α hKB, res β hKB, hB]

end TauCeti

namespace Orientation

open TauCeti

section LocalHomology

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {d : ℕ} (ω : Orientation ℝ F (Fin d)) (hF : finrank ℝ F = d)

/-- The lift of the generator `(ω.localHomologyIso R hF).inv` to the closed ball of radius `r`
about the origin, through the inverse of the restriction to the origin. -/
private def closedBallHom {r : ℝ} (hr : 0 ≤ r) : R ⟶ localHomology R (closedBall (0 : F) r) d :=
  haveI : IsIso (localHomologyRestriction R
      (singleton_subset_iff.2 (mem_closedBall_self hr : (0 : F) ∈ closedBall 0 r)) d) := by
    rw [localHomologyRestriction_def]
    exact isIso_singularHomologyMap_compl_of_starConvex R
      ((convex_closedBall (0 : F) r).starConvex (mem_closedBall_self hr))
      (mem_closedBall_self hr) isBounded_closedBall d
  (ω.localHomologyIso R hF).inv ≫ inv (localHomologyRestriction R
    (singleton_subset_iff.2 (mem_closedBall_self hr)) d)

private lemma closedBallHom_comp {r : ℝ} (hr : 0 ≤ r) :
    closedBallHom R ω hF hr ≫
        localHomologyRestriction R (singleton_subset_iff.2 (mem_closedBall_self hr)) d =
      (ω.localHomologyIso R hF).inv := by
  simp [closedBallHom]

/-- A radius `r > 0` of a closed ball about the origin containing the compact set `K`. -/
private def radius (K : Compacts F) : ℝ :=
  (K.isCompact.isBounded.subset_closedBall_lt 0 0).choose

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
private lemma radius_pos (K : Compacts F) : 0 < radius K :=
  (K.isCompact.isBounded.subset_closedBall_lt 0 0).choose_spec.1

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
private lemma subset_closedBall_radius (K : Compacts F) : (K : Set F) ⊆ closedBall 0 (radius K) :=
  (K.isCompact.isBounded.subset_closedBall_lt 0 0).choose_spec.2

/-- The component at `K` of the section: the generator lifted to a closed ball about the origin
containing `K`, restricted to `K`. -/
private def sectionApp (K : Compacts F) : R ⟶ localHomology R (K : Set F) d :=
  closedBallHom R ω hF (radius_pos K).le ≫
    localHomologyRestriction R (subset_closedBall_radius K) d

/-- A lift of the generator to a compact set `L` star-convex about the origin is the restriction
of its lift to any closed ball about the origin containing `L`, since the restriction from `L` to
the origin is an isomorphism, hence a monomorphism. -/
private lemma closedBallHom_comp_eq {r : ℝ} (hr : 0 ≤ r) {L : Set F} (hL : StarConvex ℝ 0 L)
    (hLc : IsCompact L) (h0 : (0 : F) ∈ L) (hLr : L ⊆ closedBall 0 r)
    (β : R ⟶ localHomology R L d)
    (hβ : β ≫ localHomologyRestriction R (singleton_subset_iff.2 h0) d =
      (ω.localHomologyIso R hF).inv) :
    closedBallHom R ω hF hr ≫ localHomologyRestriction R hLr d = β := by
  have : IsIso (localHomologyRestriction R (singleton_subset_iff.2 h0) d) := by
    rw [localHomologyRestriction_def]
    exact isIso_singularHomologyMap_compl_of_starConvex R hL h0 hLc.isBounded d
  rw [← cancel_mono (localHomologyRestriction R (singleton_subset_iff.2 h0) d), hβ,
    Category.assoc, localHomologyRestriction_comp, closedBallHom_comp]

/-- The component at `K` may be read through any compact `L ⊇ K` star-convex about the origin,
and any lift `β` of the generator to `L`. -/
private lemma sectionApp_eq (K : Compacts F) {L : Set F} (hL : StarConvex ℝ 0 L)
    (hLc : IsCompact L) (h0 : (0 : F) ∈ L) (hKL : (K : Set F) ⊆ L)
    (β : R ⟶ localHomology R L d)
    (hβ : β ≫ localHomologyRestriction R (singleton_subset_iff.2 h0) d =
      (ω.localHomologyIso R hF).inv) :
    sectionApp R ω hF K = β ≫ localHomologyRestriction R hKL d := by
  -- Compare both lifts with the lift to a closed ball about the origin containing `L` and the
  -- ball of radius `radius K`.
  obtain ⟨r, hr, hLr⟩ := hLc.isBounded.subset_closedBall_lt (radius K) 0
  have hr₀ : 0 ≤ r := (radius_pos K).le.trans hr.le
  have hK := (radius_pos K).le
  rw [sectionApp, ← closedBallHom_comp_eq R ω hF hr₀
      ((convex_closedBall _ _).starConvex (mem_closedBall_self hK)) (isCompact_closedBall _ _)
      (mem_closedBall_self hK) (closedBall_subset_closedBall hr.le) _
      (closedBallHom_comp R ω hF hK),
    ← closedBallHom_comp_eq R ω hF hr₀ hL hLc h0 hLr β hβ, Category.assoc, Category.assoc,
    localHomologyRestriction_comp, localHomologyRestriction_comp]

/-- The components are compatible with the restriction maps. -/
private lemma sectionApp_comp {K K' : Compacts F} (h : (K' : Set F) ⊆ K) :
    sectionApp R ω hF K ≫ localHomologyRestriction R h d = sectionApp R ω hF K' := by
  rw [sectionApp_eq R ω hF K' ((convex_closedBall _ _).starConvex
      (mem_closedBall_self (radius_pos K).le)) (isCompact_closedBall _ _)
      (mem_closedBall_self (radius_pos K).le) (h.trans (subset_closedBall_radius K)) _
      (closedBallHom_comp R ω hF _), sectionApp, Category.assoc, localHomologyRestriction_comp]

/-- **The orientation class.** An orientation `ω` of a finite-dimensional real normed space `F`
of dimension `d` selects a section of the local homology K-presheaf `K ↦ H_d(F, F ∖ K; R)`
with coefficients in `R`: a morphism to it from the constant K-presheaf with value `R`. Its
component at a compact set `K` lifts the generator `(ω.localHomologyIso R hF).inv` of
`H_d(F, F ∖ {0}; R)` to a compact set containing `K` and star-convex about the origin, and
restricts the lift to `K` (`Orientation.localHomologyKPresheafSection_app_eq`). -/
def localHomologyKPresheafSection :
    (Functor.const (Compacts (TopCat.of F))ᵒᵖ).obj R ⟶ localHomologyKPresheaf R F d where
  app K := sectionApp R ω hF K.unop
  naturality _ _ h := (Category.id_comp _).trans (sectionApp_comp R ω hF (leOfHom h.unop)).symm

/-- **The component of the orientation class at a compact set.** For a compact `K ⊆ F`, a compact
set `L ⊇ K` star-convex about the origin, and a morphism `β : R ⟶ H_d(F, F ∖ L; R)` lifting the
generator `(ω.localHomologyIso R hF).inv` of `H_d(F, F ∖ {0}; R)`, the component of the section
at `K` is `β` followed by the restriction to `K`. Such a lift exists and is unique, since the
restriction from `L` to the origin is an isomorphism
(`TauCeti.isIso_singularHomologyMap_compl_of_starConvex`). -/
theorem localHomologyKPresheafSection_app_eq (K : Compacts (TopCat.of F)) {L : Set F}
    (hL : StarConvex ℝ 0 L) (hLc : IsCompact L) (h0 : (0 : F) ∈ L) (hKL : (K : Set F) ⊆ L)
    (β : R ⟶ localHomology R L d)
    (hβ : β ≫ localHomologyRestriction R (singleton_subset_iff.2 h0) d =
      (ω.localHomologyIso R hF).inv) :
    (ω.localHomologyKPresheafSection R hF).app (op K) = β ≫ localHomologyRestriction R hKL d :=
  sectionApp_eq R ω hF K hL hLc h0 hKL β hβ

/-- At the origin, the component of the orientation class is the generator
`(ω.localHomologyIso R hF).inv` of `H_d(F, F ∖ {0}; R)`. -/
-- The point is written in `Compacts F`, not `Compacts (TopCat.of F)`: `simp` reduces
-- `(TopCat.of F).carrier` to `F` in a goal but not in a lemma's keys, so a left-hand side with
-- `Compacts (TopCat.of F)` in the type arguments of `op` and `singleton` would never be tried.
@[simp]
theorem localHomologyKPresheafSection_app_singleton_zero :
    (ω.localHomologyKPresheafSection R hF).app (op (α := Compacts F) {(0 : F)}) =
      (ω.localHomologyIso R hF).inv := by
  rw [localHomologyKPresheafSection_app_eq R ω hF {0} (starConvex_singleton 0)
    isCompact_singleton (mem_singleton 0) subset_rfl (ω.localHomologyIso R hF).inv
    (by rw [localHomologyRestriction_refl, Category.comp_id]), localHomologyRestriction_refl,
    Category.comp_id]

/-- **The orientation class is characterized at the origin.** A morphism `α` from the constant
K-presheaf with value `R` to the local homology K-presheaf `K ↦ H_d(F, F ∖ K; R)` is the
orientation class of `ω` if and only if its component at the origin is the generator
`(ω.localHomologyIso R hF).inv` of `H_d(F, F ∖ {0}; R)`. -/
theorem eq_localHomologyKPresheafSection_iff
    (α : (Functor.const (Compacts (TopCat.of F))ᵒᵖ).obj R ⟶ localHomologyKPresheaf R F d) :
    α = ω.localHomologyKPresheafSection R hF ↔ α.app (op {0}) = (ω.localHomologyIso R hF).inv :=
  ⟨by rintro rfl; exact localHomologyKPresheafSection_app_singleton_zero R ω hF, fun h ↦
    localHomologyKPresheaf_hom_ext_of_app_singleton 0
      (h.trans (localHomologyKPresheafSection_app_singleton_zero R ω hF).symm)⟩

/-- **The orientation class generates the local homology at every point.** The component of the
section at a point `x` of `F` is an isomorphism `R ≅ H_d(F, F ∖ {x}; R)`. -/
instance isIso_localHomologyKPresheafSection_app_singleton (x : F) :
    IsIso ((ω.localHomologyKPresheafSection R hF).app (op {x})) := by
  -- Read the component through a closed ball about the origin that contains `x`; that ball is
  -- star-convex about `x` too.
  have hr : 0 ≤ ‖x‖ := norm_nonneg x
  have hx : x ∈ closedBall (0 : F) ‖x‖ := by simp
  have hxs : ((({x} : Compacts (TopCat.of F))) : Set F) ⊆ closedBall 0 ‖x‖ := by simp
  rw [localHomologyKPresheafSection_app_eq R ω hF {x}
    ((convex_closedBall _ _).starConvex (mem_closedBall_self hr))
    (isCompact_closedBall _ _) (mem_closedBall_self hr) hxs _ (closedBallHom_comp R ω hF hr)]
  have hxi : IsIso (localHomologyRestriction R hxs d) := by
    rw [localHomologyRestriction_def]
    exact isIso_singularHomologyMap_compl_of_starConvex R
      ((convex_closedBall (0 : F) ‖x‖).starConvex hx) hx isBounded_closedBall d
  have : IsIso (localHomologyRestriction R
      (singleton_subset_iff.2 (mem_closedBall_self hr : (0 : F) ∈ closedBall 0 ‖x‖)) d) := by
    rw [localHomologyRestriction_def]
    exact isIso_singularHomologyMap_compl_of_starConvex R
      ((convex_closedBall (0 : F) ‖x‖).starConvex (mem_closedBall_self hr))
      (mem_closedBall_self hr) isBounded_closedBall d
  rw [closedBallHom]
  refine IsIso.comp_isIso' (IsIso.comp_isIso' inferInstance ?_) hxi
  exact IsIso.inv_isIso

/-- **The orientation class with coefficients in a ring.** For a ring `k`, the class
`s = (ω.localHomologyKPresheafSection (ModuleCat.of k k) hF).app (op {x}) 1` in
`H_d(F, F ∖ {x}; k)` is a free generator: `c ↦ c • s` is a bijection from `k`. -/
theorem bijective_smul_localHomologyKPresheafSection_app_singleton {k : Type w} [Ring k]
    (x : F) :
    Function.Bijective fun c : k ↦
      c • (ω.localHomologyKPresheafSection (ModuleCat.of k k) hF).app (op {x}) (1 : k) := by
  set f := (ω.localHomologyKPresheafSection (ModuleCat.of k k) hF).app (op {x})
  have hf : (fun c : k ↦ c • f (1 : k)) = fun c : k ↦ f c :=
    funext fun c ↦ by rw [← map_smul, smul_eq_mul, mul_one]
  rw [hf]
  exact ConcreteCategory.bijective_of_isIso f

end LocalHomology

section OrientationKSheaf

variable {Λ : Type w} [Ring Λ] (N : ModuleCat.{w} Λ)
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (ω : Orientation ℝ F (Fin (finrank ℝ F)))

/-- **The orientation class as a section of the orientation K-sheaf.** For module coefficients
`N`, the orientation class `Orientation.localHomologyKPresheafSection` of an orientation `ω` of
`F`, as a morphism from the constant K-presheaf with value `N` to the underlying K-presheaf of
Tau Ceti's orientation K-sheaf `TauCeti.orientationKSheaf N F F`, through
`TauCeti.orientationKSheaf_obj`. -/
def orientationKSheafSection :
    (Functor.const (Compacts (TopCat.of F))ᵒᵖ).obj N ⟶ (orientationKSheaf N F F).obj :=
  ω.localHomologyKPresheafSection N rfl ≫ eqToHom (orientationKSheaf_obj N F F).symm

/-- The component at a compact `K ⊆ F` of `Orientation.orientationKSheafSection` is that of
`Orientation.localHomologyKPresheafSection`, read in the orientation K-sheaf. -/
theorem orientationKSheafSection_app (K : (Compacts (TopCat.of F))ᵒᵖ) :
    (ω.orientationKSheafSection N).app K =
      (ω.localHomologyKPresheafSection N rfl).app K ≫
        eqToHom (by rw [orientationKSheaf_obj]) := by
  rw [orientationKSheafSection, NatTrans.comp_app, eqToHom_app]

/-- The component of `Orientation.orientationKSheafSection` at a point `x` of `F` is an
isomorphism `N ≅ Hₙ(F, F ∖ {x}; N)`, `n = finrank ℝ F`. -/
instance isIso_orientationKSheafSection_app_singleton (x : F) :
    IsIso ((ω.orientationKSheafSection N).app (op {x})) := by
  rw [orientationKSheafSection_app]
  infer_instance

/-- **The orientation class of the orientation K-sheaf with coefficients in a ring.** For a ring
`k`, the class `s = (ω.orientationKSheafSection (ModuleCat.of k k)).app (op {x}) 1` in the value
`Hₙ(F, F ∖ {x}; k)` of the orientation K-sheaf at `{x}` is a free generator: `c ↦ c • s` is a
bijection from `k`. -/
theorem bijective_smul_orientationKSheafSection_app_singleton {k : Type w} [Ring k] (x : F) :
    Function.Bijective fun c : k ↦
      c • (ω.orientationKSheafSection (ModuleCat.of k k)).app (op {x}) (1 : k) := by
  set f := (ω.orientationKSheafSection (ModuleCat.of k k)).app (op {x})
  have hf : (fun c : k ↦ c • f (1 : k)) = fun c : k ↦ f c :=
    funext fun c ↦ by rw [← map_smul, smul_eq_mul, mul_one]
  rw [hf]
  exact ConcreteCategory.bijective_of_isIso f

end OrientationKSheaf

end Orientation
