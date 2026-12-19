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
module coefficients `R` and `d = finrank ℝ F`, the local homology K-presheaf is the underlying
K-presheaf of Tau Ceti's orientation K-sheaf `TauCeti.orientationKSheaf R F F`, so this is a
global section of it with coefficients in `R`.

The component at `K` is read through any compact set `L ⊇ K` star-convex about the origin, such
as a closed ball: the restriction `H_d(F, F ∖ L) ⟶ H_d(F, F ∖ {0})` is an isomorphism
(`TauCeti.isIso_localHomologyRestriction_singleton_of_starConvex`, from Tau Ceti's
`TauCeti.isIso_localHomologyRestriction_symm_image` for the identity chart), so the generator lifts
uniquely to `L` and is then restricted to `K`
(`Orientation.localHomologyKPresheafSection_app_eq`). At a point `x` the component is an
isomorphism (`Orientation.isIso_localHomologyKPresheafSection_app_singleton`), since a closed ball
about the origin containing `x` is star-convex about `x` too. For a ring `k` and the coefficients
`k` this says that the class `s {x} ∈ H_d(F, F ∖ {x}; k)` of the section generates that module
freely (`Orientation.bijective_smul_localHomologyKPresheafSection_app_singleton`).

Dimension `0` is included: `F` is then a point, and `Orientation.localHomologyIso` is the
augmentation, negated for the negative orientation.

## Main definitions

* `Orientation.localHomologyKPresheafSection`: the section of the local homology K-presheaf in
  the dimension of `F` selected by an orientation.

## Main results

* `TauCeti.isIso_localHomologyRestriction_singleton_of_starConvex`: in a real normed space, local
  homology along a compact set star-convex about `x` restricts isomorphically to `x`.
* `Orientation.localHomologyKPresheafSection_app_eq`: the component at a compact set `K`, through
  a compact set `L ⊇ K` star-convex about the origin.
* `Orientation.isIso_localHomologyKPresheafSection_app_singleton`,
  `Orientation.bijective_smul_localHomologyKPresheafSection_app_singleton`: the section generates
  the local homology at every point.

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

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Local homology along a compact star-convex set of a normed space.** If `K ⊆ F` is compact
and star-convex about `x ∈ K`, then the restriction `Hₖ(F, F ∖ K) ⟶ Hₖ(F, F ∖ {x})` is an
isomorphism. This is `TauCeti.isIso_localHomologyRestriction_symm_image` for the identity chart
of `F`. -/
theorem isIso_localHomologyRestriction_singleton_of_starConvex {K : Set F} {x : F}
    (hK : StarConvex ℝ x K) (hKc : IsCompact K) (hxK : x ∈ K) (k : ℕ) :
    IsIso (localHomologyRestriction R (singleton_subset_iff.2 hxK) k) := by
  have := isIso_localHomologyRestriction_symm_image R (OpenPartialHomeomorph.refl F) hK hKc
    (subset_univ _) (mem_univ x) hxK k
  convert this using 2 <;> simp

end TauCeti

namespace Orientation

open TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {d : ℕ} (ω : Orientation ℝ F (Fin d)) (hF : finrank ℝ F = d)

/-- The lift of the generator `(ω.localHomologyIso R hF).inv` to the closed ball of radius `r`
about the origin, through the inverse of the restriction to the origin. -/
private def closedBallHom {r : ℝ} (hr : 0 ≤ r) : R ⟶ localHomology R (closedBall (0 : F) r) d :=
  haveI := isIso_localHomologyRestriction_singleton_of_starConvex R
    ((convex_closedBall (0 : F) r).starConvex (mem_closedBall_self hr)) (isCompact_closedBall _ _)
    (mem_closedBall_self hr) d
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
  have := isIso_localHomologyRestriction_singleton_of_starConvex R hL hLc h0 d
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
restricts the lift to `K` (`Orientation.localHomologyKPresheafSection_app_eq`). For
module coefficients `R` and `d = finrank ℝ F` it is a global section of the orientation K-sheaf
`TauCeti.orientationKSheaf R F F`, whose underlying K-presheaf is this one. -/
def localHomologyKPresheafSection :
    (Functor.const (Compacts (TopCat.of F))ᵒᵖ).obj R ⟶ localHomologyKPresheaf R F d where
  app K := sectionApp R ω hF K.unop
  naturality _ _ h := (Category.id_comp _).trans (sectionApp_comp R ω hF (leOfHom h.unop)).symm

/-- **The component of the orientation class at a compact set.** For a compact `K ⊆ F`, a compact
set `L ⊇ K` star-convex about the origin, and a morphism `β : R ⟶ H_d(F, F ∖ L; R)` lifting the
generator `(ω.localHomologyIso R hF).inv` of `H_d(F, F ∖ {0}; R)`, the component of the section
at `K` is `β` followed by the restriction to `K`. Such a lift exists and is unique, since the
restriction from `L` to the origin is an isomorphism
(`TauCeti.isIso_localHomologyRestriction_singleton_of_starConvex`). -/
theorem localHomologyKPresheafSection_app_eq (K : Compacts (TopCat.of F)) {L : Set F}
    (hL : StarConvex ℝ 0 L) (hLc : IsCompact L) (h0 : (0 : F) ∈ L) (hKL : (K : Set F) ⊆ L)
    (β : R ⟶ localHomology R L d)
    (hβ : β ≫ localHomologyRestriction R (singleton_subset_iff.2 h0) d =
      (ω.localHomologyIso R hF).inv) :
    (ω.localHomologyKPresheafSection R hF).app (op K) = β ≫ localHomologyRestriction R hKL d :=
  sectionApp_eq R ω hF K hL hLc h0 hKL β hβ

/-- At the origin, the component of the orientation class is the generator
`(ω.localHomologyIso R hF).inv` of `H_d(F, F ∖ {0}; R)`. -/
theorem localHomologyKPresheafSection_app_singleton_zero :
    (ω.localHomologyKPresheafSection R hF).app (op {0}) = (ω.localHomologyIso R hF).inv := by
  rw [localHomologyKPresheafSection_app_eq R ω hF {0} (starConvex_singleton 0)
    isCompact_singleton (mem_singleton 0) subset_rfl (ω.localHomologyIso R hF).inv
    (by rw [localHomologyRestriction_refl, Category.comp_id]), localHomologyRestriction_refl,
    Category.comp_id]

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
  have hxi : IsIso (localHomologyRestriction R hxs d) :=
    isIso_localHomologyRestriction_singleton_of_starConvex R
      ((convex_closedBall (0 : F) ‖x‖).starConvex hx) (isCompact_closedBall _ _) hx d
  have := isIso_localHomologyRestriction_singleton_of_starConvex R
    ((convex_closedBall (0 : F) ‖x‖).starConvex (mem_closedBall_self hr))
    (isCompact_closedBall _ _) (mem_closedBall_self hr) d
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

end Orientation
