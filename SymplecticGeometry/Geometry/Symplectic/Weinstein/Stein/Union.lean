/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Submanifold

/-!
# Stein structures on the empty set and on unions of open sets

Being a Stein structure on an open set (`SymplecticGeometry.IsSteinStructureOn`) is a local
condition. This file proves that it holds on the empty open set and passes to unions:

* `SymplecticGeometry.IsSteinStructureOn.iSup`: a Stein structure on each `O i` is a Stein
  structure on `⨆ i, O i`.
* `SymplecticGeometry.isSteinStructureOn_bot`: any data form a Stein structure on `⊥`, the union
  of the empty family.

Integrability on the union is `isIntegrable_restrictOpen_iSup`, and smoothness of the function is
local. A point `p` of the complex manifold `N` of `J` on the union lies over some `O i`, so it is
the image of a point of the complex manifold `N i` of `J` on `O i` under the holomorphic map
`N i → N` that the identity induces, whose derivative is bijective. The conditions at `p` are then
read off those on `N i`: the form by Tau Ceti's `TauCeti.mpullback_apply_eq_mpullback_apply_iff`,
the field as in `SymplecticGeometry.IsSteinStructureOn.mono`, and strict plurisubharmonicity by
`TauCeti.IsManifoldStrictlyPlurisubharmonicAt.of_comp`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry

open TopologicalSpace TauCeti TauCeti.Manifold TauCeti.SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

/-- A Stein structure on `O'` gives the three pointwise conditions of a Stein structure on a
larger open set `O`, on which `J` is integrable and `f` smooth, at every point of the image of the
complex manifold of `J` on `O'`. -/
private theorem IsSteinStructureOn.apply_map_of_le {O O' : Opens M}
    (h : IsSteinStructureOn J σ X f O') (hK : (J.restrictOpen O).IsIntegrable)
    (hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f O) (hO : Set.MapsTo id (O' : Set M) O)
    (q : (J.restrictOpen O').IntegrableModel h.isIntegrable) :
    IsManifoldStrictlyPlurisubharmonicAt E (IntegrableModel.compVal hK hc)
        (IntegrableModel.map h.isIntegrable hK hO q) ∧
      (SmoothForm.mpullback (IntegrableModel.val hK) (IntegrableModel.contMDiff_val hK) σ).val
          (IntegrableModel.map h.isIntegrable hK hO q) =
        (mextDerivₗ 𝓘(ℝ, E) 1
          (covectorComplexStructure
            (ofComplexManifold E ((J.restrictOpen O).IntegrableModel hK))
            (mextDerivₗ 𝓘(ℝ, E) 0
              (SmoothForm.ofFunction (IntegrableModel.compVal hK hc))))).val
          (IntegrableModel.map h.isIntegrable hK hO q) ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (IntegrableModel.val hK)
          (IntegrableModel.map h.isIntegrable hK hO q)
          (dCLiouvilleField (IntegrableModel.compVal hK hc)
            (IntegrableModel.map h.isIntegrable hK hO q)) =
        X (IntegrableModel.val hK (IntegrableModel.map h.isIntegrable hK hO q)) := by
  obtain ⟨hK', hc', hpsh, hpull, hfield⟩ := h
  -- The map `ι : N' → N` that the identity induces, as in the proof of `IsSteinStructureOn.mono`.
  have hlid := (isLocalDiffeomorph_id (I := 𝓘(ℝ, E)) (n := ∞)).isLocalDiffeomorphOn (O' : Set M)
  have hpid := ((isPseudoholomorphic_id J).isPseudoholomorphicOn _).mapsToRestrict hO
  set ι := IntegrableModel.map hK' hK hO
  have hhol := IntegrableModel.mdifferentiable_map hK' hK hO hpid
  have hbij := IntegrableModel.bijective_mfderiv_map hK' hK hO hlid hpid
  have hι := IntegrableModel.contMDiff_map hK' hK hO contMDiffOn_id
  have he := IntegrableModel.contMDiff_val hK
  have hιe : IntegrableModel.val hK ∘ ι = IntegrableModel.val hK' := by
    rw [IntegrableModel.val_comp_map, Function.id_comp]
  have hφ : ⇑(IntegrableModel.compVal hK' hc') = IntegrableModel.compVal hK hc ∘ ι := by
    rw [IntegrableModel.coe_compVal, IntegrableModel.coe_compVal, Function.comp_assoc, hιe]
  -- `φ ∘ ι` is strictly plurisubharmonic at `q`, and `dι` is onto, so `φ` is at `ι q`.
  have hpshq : IsManifoldStrictlyPlurisubharmonicAt E (IntegrableModel.compVal hK hc) (ι q) := by
    have hq := hpsh q
    rw [hφ] at hq
    exact hq.of_comp ((IntegrableModel.compVal hK hc).contMDiff.contMDiffAt.of_le (by simp))
      ((hhol.contMDiff (n := ∞)).contMDiffAt.of_le (by simp)) (hbij q).2
  refine ⟨hpshq, ?_, ?_⟩
  · -- `ι^* e^* σ = e'^* σ = ω_{φ ∘ ι} = ι^* ω_φ`, and the real derivative of `ι` at `q` is onto.
    have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ι q) :=
      ((IntegrableModel.isLocalDiffeomorph_map hK' hK hO hlid q).isInvertible_mfderiv
        (by simp)).surjective
    have hpull' : SmoothForm.mpullback ι hι
        (SmoothForm.mpullback (IntegrableModel.val hK) he σ) =
        SmoothForm.mpullback ι hι (mextDerivₗ 𝓘(ℝ, E) 1
          (covectorComplexStructure
            (ofComplexManifold E ((J.restrictOpen O).IntegrableModel hK))
            (mextDerivₗ 𝓘(ℝ, E) 0
              (SmoothForm.ofFunction (IntegrableModel.compVal hK hc))))) := by
      rw [SmoothForm.mpullback_mpullback,
        SmoothForm.mpullback_congr _ (IntegrableModel.contMDiff_val hK') hιe, hpull]
      exact (mpullback_mextDerivₗ_covectorComplexStructure_of_eq_comp hι
        (IntegrableModel.isPseudoholomorphic_map hK' hK hO hpid) hφ).symm
    have hq := congrFun (congrArg Subtype.val hpull') q
    rw [SmoothForm.coe_mpullback ι hι, SmoothForm.coe_mpullback ι hι] at hq
    exact (TauCeti.mpullback_apply_eq_mpullback_apply_iff hsurj).1 hq
  · -- `de (X_φ (ι q)) = de (dι (X_{φ ∘ ι} q)) = de' (X_{φ ∘ ι} q) = X (e' q)`.
    have hd := mfderiv_comp_apply (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) q
      (he.mdifferentiableAt (by simp))
      (hι.mdifferentiableAt (by simp)) (dCLiouvilleField (IntegrableModel.compVal hK' hc') q)
    rw [mfderiv_dCLiouvilleField_of_eq_comp hhol hφ hpshq (hbij q), hιe, hfield] at hd
    rw [← hd]
    exact congrArg X (congrFun hιe q).symm

/-- **Stein structures glue over unions.** If `(J, σ, X, f)` is a Stein structure on each open set
`O i` of a family, then it is a Stein structure on their union `⨆ i, O i`. -/
theorem IsSteinStructureOn.iSup {ι : Sort*} {O : ι → Opens M}
    (h : ∀ i, IsSteinStructureOn J σ X f (O i)) : IsSteinStructureOn J σ X f (⨆ i, O i) := by
  have hK := J.isIntegrable_restrictOpen_iSup fun i ↦ (h i).isIntegrable
  have hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f (⨆ i, O i : Opens M) := fun x hx ↦ by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
    exact ((h i).contMDiffOn.contMDiffAt ((O i).isOpen.mem_nhds hi)).contMDiffWithinAt
  -- Each point `p` is `ι q` for the map `ι` from the complex manifold of `J` on some `O i`.
  have hpt (p : (J.restrictOpen (⨆ i, O i)).IntegrableModel hK) : ∃ (i : ι)
      (hO : Set.MapsTo id (O i : Set M) (⨆ i, O i : Opens M)) (q : _),
      IntegrableModel.map (h i).isIntegrable hK hO q = p := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (IntegrableModel.val_mem hK p)
    have hO : Set.MapsTo id (O i : Set M) (⨆ i, O i : Opens M) :=
      fun _ hx ↦ Opens.mem_iSup.2 ⟨i, hx⟩
    exact ⟨i, hO, IntegrableModel.exists_map_id_eq hK (h i).isIntegrable hO hi⟩
  refine ⟨hK, hc, fun p ↦ ?_, Subtype.ext (funext fun p ↦ ?_), fun p ↦ ?_⟩ <;>
    obtain ⟨i, hO, q, rfl⟩ := hpt p
  · exact ((h i).apply_map_of_le hK hc hO q).1
  · exact ((h i).apply_map_of_le hK hc hO q).2.1
  · exact ((h i).apply_map_of_le hK hc hO q).2.2

/-- **Stein structures on the empty set.** Any almost complex structure, form, vector field and
function form a Stein structure on the empty open set `⊥`. -/
theorem isSteinStructureOn_bot : IsSteinStructureOn J σ X f ⊥ := by
  simpa using IsSteinStructureOn.iSup (J := J) (σ := σ) (X := X) (f := f)
    (O := fun i : Empty ↦ i.elim) fun i ↦ i.elim

end SymplecticGeometry

end
