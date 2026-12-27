/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.FundamentalChain
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Map
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Simplicial
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Triangulation
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.FundamentalChain
import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Face.FundamentalChain

/-!
# The chain map from the chains of a triangulated MF-set to simplicial chains

TODO
-/

public section

noncomputable section

open CategoryTheory TauCeti Simplicial
open scoped TensorProduct

namespace SymplecticGeometry

universe u v w

namespace MFSet

section FundamentalChain

/-- The `ℤ`-linear map `ULift ℤ ⊗[ℤ] M → M` that sends `r ⊗ m` to `r.down • m`. -/
def uliftIntTensorLift (M : Type*) [AddCommGroup M] : ULift.{u} ℤ ⊗[ℤ] M →ₗ[ℤ] M :=
  TensorProduct.lift
    ((LinearMap.lsmul ℤ M).comp (ULift.ringEquiv.{0, u} (R := ℤ)).toAddMonoidHom.toIntLinearMap)

@[simp]
theorem uliftIntTensorLift_tmul (M : Type*) [AddCommGroup M] (r : ULift.{u} ℤ) (m : M) :
    uliftIntTensorLift M (r ⊗ₜ m) = r.down • m := by
  rw [uliftIntTensorLift, TensorProduct.lift.tmul]
  rfl

/-- `uliftIntTensorLift` commutes with the base change of a linear map. -/
theorem uliftIntTensorLift_baseChange {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →ₗ[ℤ] N) (x : ULift.{u} ℤ ⊗[ℤ] M) :
    uliftIntTensorLift N (f.baseChange (ULift.{u} ℤ) x) = f (uliftIntTensorLift M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r m => simp
  | add x y hx hy => simp only [map_add, hx, hy]

variable (K : TopCat.{u})

/-- The singular chains of a space `K` with coefficients in `ULift ℤ`, read as chains over `ℤ` of
the standard simplicial MF-set: a singular `n`-simplex goes to the standard generator of the
summand of its generator `SymplecticGeometry.MFSet.simplicialGenerator`. -/
def singularToSimplicialIntChains (n : ℕ) :
    ((singularChains (ULift.{u} ℤ)).obj K).X n →+ simplicial.{u}.intChains K n :=
  (uliftIntTensorLift _).toAddMonoidHom.comp
    (singularToSimplicialChains K (ULift.{u} ℤ) n).hom.toAddMonoidHom

variable {K}

theorem singularToSimplicialIntChains_simplexChain {n : ℕ} (σ : (TopCat.toSSet.obj K) _⦋n⦌)
    (a : ULift.{u} ℤ) :
    singularToSimplicialIntChains K n (simplexChain σ a) =
      a.down • simplicial.intChainsLof (simplicialGenerator σ) (PLCell.stdSimplexOrientation ⊤) := by
  simp only [singularToSimplicialIntChains, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
  rw [singularToSimplicialChains_simplexChain, chainsLof_tmul]
  exact uliftIntTensorLift_tmul _ _ _

variable (K) in
theorem singularToSimplicialIntChains_d (n : ℕ) (c : ((singularChains (ULift.{u} ℤ)).obj K).X (n + 1)) :
    singularToSimplicialIntChains K n (((singularChains (ULift.{u} ℤ)).obj K).d (n + 1) n c) =
      simplicial.intDifferential K n (singularToSimplicialIntChains K (n + 1) c) := by
  have h := congrArg (fun f => f.hom c) (singularToSimplicialChains_comp_d (X := K) (ULift.{u} ℤ) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [singularToSimplicialIntChains, singularToSimplicialIntChains, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.toAddMonoidHom_coe,
    LinearMap.toAddMonoidHom_coe, LinearMap.toAddMonoidHom_coe, ← h, chains_d_apply,
    uliftIntTensorLift_baseChange]

/-- The map `singularToSimplicialIntChains` is natural in the space. -/
theorem singularToSimplicialIntChains_map {L : TopCat.{u}} (f : K ⟶ L) {n : ℕ}
    (c : ((singularChains (ULift.{u} ℤ)).obj K).X n) :
    singularToSimplicialIntChains L n (((singularChains (ULift.{u} ℤ)).map f).f n c) =
      simplicial.intChainsMap f.hom n (singularToSimplicialIntChains K n c) := by
  have := singularChains_addMonoidHom_ext (ULift.ringEquiv.{0, u} (R := ℤ))
    (f := (singularToSimplicialIntChains L n).comp
      (((singularChains (ULift.{u} ℤ)).map f).f n).hom.toAddMonoidHom)
    (g := (simplicial.intChainsMap f.hom n).toAddMonoidHom.comp
      (singularToSimplicialIntChains K n)) fun σ => by
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
    rw [singularChains_map_f_simplexChain, singularToSimplicialIntChains_simplexChain,
      singularToSimplicialIntChains_simplexChain, map_zsmul, intChainsMap_intChainsLof]
    rfl
  exact DFunLike.congr_fun this c


variable {X : Type v} [TopologicalSpace X]

/-- The **fundamental simplicial chain** of a stratum `t` of a cell `P` along a continuous map
`ρ : P → X`: the fundamental singular chain of `z : P.orientation t`
(`SymplecticGeometry.PLCell.fundamentalSingularChain`), moved to the equal degree `n`, read as a
chain over `ℤ` of the standard simplicial MF-set on `P` by
`SymplecticGeometry.MFSet.singularToSimplicialIntChains`, and pushed forward along `ρ`. -/
def fundamentalSimplicialChain (P : PLCell.{u}) (ρ : C(P, X)) (t : P.Idx) {n : ℕ}
    (h : P.dim t = n) : P.orientation t →ₗ[ℤ] simplicial.{u}.intChains X n :=
  simplicial.intChainsMap ρ n ∘ₗ
    ((singularToSimplicialIntChains (TopCat.of P) n).comp
      (((singularChains (ULift.{u} ℤ)).obj (TopCat.of P)).XIsoOfEq h).hom.hom.toAddMonoidHom
      ).toIntLinearMap ∘ₗ P.fundamentalSingularChain t

theorem fundamentalSimplicialChain_apply (P : PLCell.{u}) (ρ : C(P, X)) (t : P.Idx) {n : ℕ}
    (h : P.dim t = n) (z : P.orientation t) :
    fundamentalSimplicialChain P ρ t h z =
      simplicial.intChainsMap ρ n (singularToSimplicialIntChains (TopCat.of P) n
        ((((singularChains (ULift.{u} ℤ)).obj (TopCat.of P)).XIsoOfEq h).hom.hom
          (P.fundamentalSingularChain t z))) :=
  (rfl)

/-- Fundamental simplicial chains along a composite `ρ ∘ f` are those along `ρ` of the image under
the map of singular chains of `f`. -/
private theorem fundamentalSimplicialChain_comp_aux {P Q : PLCell.{u}} (f : C(P, Q)) (ρ : C(Q, X))
    {m n : ℕ} (hmn : m = n) (c : ((singularChains (ULift.{u} ℤ)).obj (TopCat.of P)).X m) :
    simplicial.intChainsMap (ρ.comp f) n (singularToSimplicialIntChains (TopCat.of P) n
        ((((singularChains (ULift.{u} ℤ)).obj (TopCat.of P)).XIsoOfEq hmn).hom.hom c)) =
      simplicial.intChainsMap ρ n (singularToSimplicialIntChains (TopCat.of Q) n
        ((((singularChains (ULift.{u} ℤ)).obj (TopCat.of Q)).XIsoOfEq hmn).hom.hom
          ((((singularChains (ULift.{u} ℤ)).map (TopCat.ofHom f)).f m).hom c))) := by
  subst hmn
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, ModuleCat.hom_id, LinearMap.id_apply]
  rw [singularToSimplicialIntChains_map, intChainsMap_comp, LinearMap.comp_apply]
  rfl

/-- **Isomorphisms of cells carry fundamental simplicial chains.** Let a map of vertices `φ`
realize the isomorphism of cells `e : P ⟶ Q`, strictly increasing on each face of the subcomplex of
`s`, and let `e.idxIso s = t`. The fundamental simplicial chain of `z` along `ρ ∘ e` is that of
the transport `e.orientationEquiv h z` along `ρ`. -/
theorem fundamentalSimplicialChain_comp_iso {P Q : PLCell.{u}} (e : P ⟶ Q)
    {φ : P.triangulation.ι ↪ Q.triangulation.ι} (hφ : P.triangulation.Realizes Q.triangulation φ e)
    {s : P.Idx} {t : Q.Idx}
    (hmono : ∀ σ ∈ P.subcomplex s, StrictMonoOn φ (↑σ : Set P.triangulation.ι))
    (h : e.idxIso s = t) (ρ : C(Q, X)) {n : ℕ} (hs : P.dim s = n) (ht : Q.dim t = n)
    (z : P.orientation s) :
    fundamentalSimplicialChain P (ρ.comp ⟨ConcreteCategory.hom e, map_continuous _⟩) s hs z =
      fundamentalSimplicialChain Q ρ t ht (e.orientationEquiv h z) := by
  rw [fundamentalSimplicialChain_apply, fundamentalSimplicialChain_comp_aux,
    PLCell.Iso.singularChains_map_fundamentalSingularChain e hφ hmono h z,
    fundamentalSimplicialChain_apply, ← ModuleCat.comp_apply,
    HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom]

/-- **The inclusion of a face carries fundamental simplicial chains.** For a stratum `t` of the
face of a cell `P` at `s`, the fundamental simplicial chain of `z` along `ρ` restricted to the face
is that of `P.faceOrientationEquiv s t z` along `ρ`. -/
theorem fundamentalSimplicialChain_comp_val {P : PLCell.{u}} (s : P.Idx) (t : (P.face s).Idx)
    (ρ : C(P, X)) {n : ℕ} (h : (P.face s).dim t = n) (h' : P.dim t.val = n)
    (z : (P.face s).orientation t) :
    fundamentalSimplicialChain (P.face s) (ρ.comp ⟨Subtype.val, continuous_subtypeVal⟩) t h z =
      fundamentalSimplicialChain P ρ t.val h' (P.faceOrientationEquiv s t z) := by
  rw [fundamentalSimplicialChain_apply, fundamentalSimplicialChain_comp_aux,
    PLCell.singularChains_map_val_fundamentalSingularChain s t z,
    fundamentalSimplicialChain_apply, ← ModuleCat.comp_apply,
    HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom]

/-- **The boundary of a fundamental simplicial chain.** For a stratum `s` of dimension `n + 1`, the
differential of the fundamental simplicial chain of `z` is the sum, over the strata `t < s` of
dimension `n`, of the fundamental simplicial chains of the incidences of `z`. -/
theorem intDifferential_fundamentalSimplicialChain (P : PLCell.{u}) (ρ : C(P, X)) {s : P.Idx}
    {n : ℕ} (hn : P.dim s = n + 1) (z : P.orientation s) :
    simplicial.intDifferential X n (fundamentalSimplicialChain P ρ s hn z) =
      ∑ᶠ t : {t // t < s ∧ P.dim t = n},
        fundamentalSimplicialChain P ρ t.val t.prop.2
          (P.incidence t.prop.1 (hn.trans (by rw [t.prop.2])) z) := by
  rw [fundamentalSimplicialChain_apply, ← LinearMap.comp_apply,
    intDifferential_comp_intChainsMap, LinearMap.comp_apply]
  refine (congrArg (simplicial.intChainsMap ρ n) (singularToSimplicialIntChains_d (TopCat.of P) n
    _).symm).trans ?_
  rw [← ModuleCat.comp_apply, HomologicalComplex.XIsoOfEq_hom_comp_d,
    PLCell.d_fundamentalSingularChain hn, map_finsum _ (Set.toFinite _),
    map_finsum _ (Set.toFinite _)]
  rfl

end FundamentalChain

end MFSet

end SymplecticGeometry

end
