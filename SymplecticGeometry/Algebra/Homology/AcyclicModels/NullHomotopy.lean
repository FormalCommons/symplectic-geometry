/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Algebra.Homology.AcyclicModels

/-!
# Acyclic models: null-homotopies of natural maps of degree one

Let `F` and `G` be functors from a category `C` to chain complexes of modules, let `F` be free on
a family of models (`TauCeti.AcyclicModels.MultiModelPresentation`) and let `G` be acyclic in
positive degree on them: on each model, every cycle of positive degree is a boundary. Unlike
`TauCeti.AcyclicModels.IsAcyclicOnMulti`, this asks for no augmentation in degree `0`. A natural
map `φ : Fₙ ⟶ Gₙ₊₁` of degree one that commutes with the differentials, `d ∘ φₙ₊₁ = φₙ ∘ d`, and
whose values in degree `0` are cycles, `d ∘ φ₀ = 0`, is null-homotopic by natural maps
`Dₙ : Fₙ ⟶ Gₙ₊₂`: `φ₀ = d ∘ D₀` and `φₙ₊₁ = d ∘ Dₙ₊₁ + Dₙ ∘ d`. This file chooses such maps by
the method of acyclic models [EilenbergMacLane1953Acyclic]: `Dₙ` is the map
`TauCeti.AcyclicModels.MultiModelPresentation.extend` determined by elements of the models
(`TauCeti.AcyclicModels.MultiModelPresentation.nullHomotopyGen`), chosen by induction on `n` with
prescribed boundaries. Both conditions on `φ` need only hold on the generators of the models.

The construction adapts that of the elements behind Tau Ceti's
`TauCeti.AcyclicModels.MultiModelPresentation.homotopy`
(`TauCeti/Algebra/Homology/AcyclicModels.lean`), which starts from the difference of two natural
chain maps of degree zero, to a natural map of degree one.

## Main definitions

* `TauCeti.AcyclicModels.MultiModelPresentation.nullHomotopyGen`: the chosen elements of the
  models.

## Main results

* `TauCeti.AcyclicModels.MultiModelPresentation.d_nullHomotopyGen_zero`,
  `TauCeti.AcyclicModels.MultiModelPresentation.d_nullHomotopyGen_succ_add`: their boundaries.
* `TauCeti.AcyclicModels.MultiModelPresentation.d_extend_nullHomotopyGen_zero`,
  `TauCeti.AcyclicModels.MultiModelPresentation.d_extend_nullHomotopyGen_succ_add`: the maps they
  determine are a null-homotopy of `φ`.

## References

* [S. Eilenberg and S. Mac Lane, *Acyclic models*, Amer. J. Math. 75 (1953),
  189–199][EilenbergMacLane1953Acyclic]
-/

public section

noncomputable section

open CategoryTheory

universe u v w w'

namespace TauCeti.AcyclicModels.MultiModelPresentation

variable {C : Type w} [Category.{v} C] {k : Type u} [Ring k]
  {F G : C ⥤ ChainComplex (ModuleCat.{u} k) ℕ} {ι : ℕ → Type w'}
  (B : MultiModelPresentation F ι)
  (φ : ∀ n : ℕ, F ⋙ HomologicalComplex.eval _ _ n ⟶ G ⋙ HomologicalComplex.eval _ _ (n + 1))

/-- The elements of the models chosen degree by degree for a null-homotopy of a natural map `φ`
of degree one: in degree `0`, an element whose boundary is the value of `φ₀` on the generator; in
degree `n + 1`, an element whose boundary is the value of `φₙ₊₁` on the generator `u` minus
`Dₙ (∂ u)`, where `Dₙ` is the map determined by the elements chosen in degree `n`. Such elements
exist when `G` is acyclic in positive degree on the models and `φ` commutes with the
differentials (`TauCeti.AcyclicModels.MultiModelPresentation.d_nullHomotopyGen_zero`,
`TauCeti.AcyclicModels.MultiModelPresentation.d_nullHomotopyGen_succ_add`). -/
def nullHomotopyGen : (n : ℕ) → (i : ι n) → (G.obj (B.model n i)).X (n + 2)
  | 0, i => Function.invFun (fun b ↦ (G.obj (B.model 0 i)).d 2 1 b)
      ((φ 0).app (B.model 0 i) (B.gen 0 i))
  | n + 1, i => Function.invFun (fun b ↦ (G.obj (B.model (n + 1) i)).d (n + 3) (n + 2) b)
      ((φ (n + 1) - F.whiskerLeft (HomologicalComplex.dNatTrans _ _ (n + 1) n) ≫
        B.extendNatTrans (nullHomotopyGen n)).app (B.model (n + 1) i) (B.gen (n + 1) i))

/-- The natural transformation `x ↦ φₙ₊₁ x - Dₙ (∂ x)` on the chains of degree `n + 1`, where `Dₙ`
is the map determined by the elements chosen in degree `n`: the boundaries prescribed for the
elements chosen in degree `n + 1` are its values on the generators. -/
private def nullHomotopyTarget (n : ℕ) :
    F ⋙ HomologicalComplex.eval _ _ (n + 1) ⟶ G ⋙ HomologicalComplex.eval _ _ (n + 2) :=
  φ (n + 1) - F.whiskerLeft (HomologicalComplex.dNatTrans _ _ (n + 1) n) ≫
    B.extendNatTrans (B.nullHomotopyGen φ n)

private theorem nullHomotopyGen_succ (n : ℕ) (i : ι (n + 1)) :
    B.nullHomotopyGen φ (n + 1) i =
      Function.invFun (fun b ↦ (G.obj (B.model (n + 1) i)).d (n + 3) (n + 2) b)
        ((B.nullHomotopyTarget φ n).app (B.model (n + 1) i) (B.gen (n + 1) i)) :=
  nullHomotopyGen.eq_2 B φ n i

private theorem nullHomotopyTarget_app_add (n : ℕ) (X : C) (x : (F.obj X).X (n + 1)) :
    (B.nullHomotopyTarget φ n).app X x +
        (B.extendNatTrans (B.nullHomotopyGen φ n)).app X ((F.obj X).d (n + 1) n x) =
      (φ (n + 1)).app X x := by
  simp [nullHomotopyTarget]

variable (hG : ∀ n i q (z : (G.obj (B.model n i)).X (q + 1)),
    (G.obj (B.model n i)).d (q + 1) q z = 0 → ∃ b, (G.obj (B.model n i)).d (q + 2) (q + 1) b = z)
  (hφ₀ : ∀ i, (G.obj (B.model 0 i)).d 1 0 ((φ 0).app (B.model 0 i) (B.gen 0 i)) = 0)
  (hφ : ∀ n i, (G.obj (B.model (n + 1) i)).d (n + 2) (n + 1)
      ((φ (n + 1)).app (B.model (n + 1) i) (B.gen (n + 1) i)) =
    (φ n).app (B.model (n + 1) i) ((F.obj (B.model (n + 1) i)).d (n + 1) n (B.gen (n + 1) i)))

include hG hφ₀ in
/-- **The boundary of the chosen elements in degree `0`**: if `G` is acyclic in positive degree on
the models and the values of `φ₀` on the generators are cycles, the boundary of the element chosen
on a model of degree `0` is the value of `φ₀` on its generator. -/
theorem d_nullHomotopyGen_zero (i : ι 0) :
    (G.obj (B.model 0 i)).d 2 1 (B.nullHomotopyGen φ 0 i) =
      (φ 0).app (B.model 0 i) (B.gen 0 i) := by
  rw [nullHomotopyGen.eq_1]
  exact Function.invFun_eq (hG 0 i 0 _ (hφ₀ i))

include hG hφ₀ in
/-- **The null-homotopy in degree `0`**: if `G` is acyclic in positive degree on the models and the
values of `φ₀` on the generators are cycles, then `d ∘ D₀ = φ₀`, where `D₀` is the map determined
by the elements chosen in degree `0`. -/
theorem d_extend_nullHomotopyGen_zero (X : C) (x : (F.obj X).X 0) :
    (G.obj X).d 2 1 (B.extend (B.nullHomotopyGen φ 0) X x) = (φ 0).app X x :=
  B.d_extend _ (φ 0) (B.d_nullHomotopyGen_zero φ hG hφ₀) X x

include hG hφ₀ hφ in
/-- In positive degree, the boundaries of the chosen elements are the values of
`nullHomotopyTarget` on the generators. -/
private theorem d_nullHomotopyGen_succ_eq_target (n : ℕ) (i : ι (n + 1)) :
    (G.obj (B.model (n + 1) i)).d (n + 3) (n + 2) (B.nullHomotopyGen φ (n + 1) i) =
      (B.nullHomotopyTarget φ n).app (B.model (n + 1) i) (B.gen (n + 1) i) := by
  induction n with
  | zero =>
    rw [nullHomotopyGen_succ]
    refine Function.invFun_eq (hG 1 i 1 _ ?_)
    have h := congrArg ((G.obj (B.model 1 i)).d 2 1)
      (B.nullHomotopyTarget_app_add φ 0 (B.model 1 i) (B.gen 1 i))
    rw [map_add, hφ 0 i, extendNatTrans_app, ModuleCat.ofHom_apply,
      B.d_extend_nullHomotopyGen_zero φ hG hφ₀] at h
    exact add_eq_right.mp h
  | succ n ih =>
    rw [nullHomotopyGen_succ]
    refine Function.invFun_eq (hG (n + 2) i (n + 2) _ ?_)
    have h := congrArg ((G.obj (B.model (n + 2) i)).d (n + 3) (n + 2))
      (B.nullHomotopyTarget_app_add φ (n + 1) (B.model (n + 2) i) (B.gen (n + 2) i))
    rw [map_add, hφ (n + 1) i, extendNatTrans_app, ModuleCat.ofHom_apply,
      B.d_extend _ (B.nullHomotopyTarget φ n) ih,
      eq_sub_of_add_eq (B.nullHomotopyTarget_app_add φ n _ _),
      HomologicalComplex.d_comp_d_apply, map_zero, sub_zero] at h
    exact add_eq_right.mp h

include hG hφ₀ hφ in
/-- **The boundary of the chosen elements in positive degree**: if `G` is acyclic in positive degree
on the models, the values of `φ₀` on the generators are cycles and `φ` commutes with the
differentials on the generators, then for the element chosen on a model of degree `n + 1`, with
generator `u`, its boundary plus `Dₙ (∂ u)` is `φₙ₊₁ u`, where `Dₙ` is the map determined by the
elements chosen in degree `n`. -/
theorem d_nullHomotopyGen_succ_add (n : ℕ) (i : ι (n + 1)) :
    (G.obj (B.model (n + 1) i)).d (n + 3) (n + 2) (B.nullHomotopyGen φ (n + 1) i) +
        B.extend (B.nullHomotopyGen φ n) (B.model (n + 1) i)
          ((F.obj (B.model (n + 1) i)).d (n + 1) n (B.gen (n + 1) i)) =
      (φ (n + 1)).app (B.model (n + 1) i) (B.gen (n + 1) i) := by
  have h := B.nullHomotopyTarget_app_add φ n (B.model (n + 1) i) (B.gen (n + 1) i)
  rwa [extendNatTrans_app, ModuleCat.ofHom_apply,
    ← B.d_nullHomotopyGen_succ_eq_target φ hG hφ₀ hφ] at h

include hG hφ₀ hφ in
/-- **The null-homotopy in positive degree**: if `G` is acyclic in positive degree on the models,
the values of `φ₀` on the generators are cycles and `φ` commutes with the differentials on the
generators, then `d ∘ Dₙ₊₁ + Dₙ ∘ d = φₙ₊₁`, where `Dₙ` is the map determined by the elements
chosen in degree `n`. -/
theorem d_extend_nullHomotopyGen_succ_add (n : ℕ) (X : C) (x : (F.obj X).X (n + 1)) :
    (G.obj X).d (n + 3) (n + 2) (B.extend (B.nullHomotopyGen φ (n + 1)) X x) +
        B.extend (B.nullHomotopyGen φ n) X ((F.obj X).d (n + 1) n x) =
      (φ (n + 1)).app X x := by
  have h := B.nullHomotopyTarget_app_add φ n X x
  rwa [extendNatTrans_app, ModuleCat.ofHom_apply,
    ← B.d_extend _ (B.nullHomotopyTarget φ n)
      (B.d_nullHomotopyGen_succ_eq_target φ hG hφ₀ hφ n)] at h

end TauCeti.AcyclicModels.MultiModelPresentation

end
