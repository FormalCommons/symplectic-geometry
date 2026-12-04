/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Liouville.Rescale
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Dolbeault.Potential
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Submanifold

/-!
# Stein structures on the empty set, on unions of open sets, and their rescaling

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

It also proves that a Stein structure can be rescaled by a convex reparametrization of its
function:

* `SymplecticGeometry.IsSteinStructureOn.rescale_comp`: for `κ` smooth with `κ' > 0` and
  `κ'' ≥ 0` on an open set that holds `f '' O`, and a smooth `h` equal to `κ' ∘ f` on `O`, the
  rescaled form `SymplecticGeometry.rescaledForm σ X h` and field
  `SymplecticGeometry.rescaledField X h` form, with `κ ∘ f`, a Stein structure on `O`.

On the complex manifold `N` of `J` on `O`, with `φ = f ∘ e` and `ψ = κ ∘ φ`, the function `ψ` is
strictly plurisubharmonic by Tau Ceti's `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.scalar_comp`,
and `λ_ψ = (κ' ∘ φ) λ_φ`. Since `e` carries the Liouville field `X_φ` of `φ` to `X` and pulls `σ`
back to `ω_φ`, it pulls the rescaled form back to the rescaled form `d((h ∘ e) ι_{X_φ} ω_φ)` on
`N`, which is `ω_ψ`. On `N` the rescaled field of `X_φ` contracts `ω_ψ` to `λ_ψ`
(`SymplecticGeometry.interior_rescaledField_rescaledForm`, with `h ∘ e + d(h ∘ e)(X_φ) > 0` as
`dφ(X_φ) ≥ 0`), so it is the Liouville field of `ψ`, and `de` carries it to the rescaled field of
`X`.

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

/-- **Rescaling a Stein structure by a convex function of it.** Let `(J, σ, X, f)` be a Stein
structure on `O`, with `X` a smooth vector field, and let `κ : ℝ → ℝ` be smooth on an open set `U`
that contains `f '' O`, with `κ' > 0` and `κ'' ≥ 0` there. If the smooth function `h` equals
`κ' ∘ f` on `O`, then the rescaled form `d(h ι_X σ)` and the rescaled field
`(h / (h + dh(X))) X` form, with the function `κ ∘ f`, a Stein structure on `O`. -/
theorem IsSteinStructureOn.rescale_comp {X : Cₛ^∞⟮𝓘(ℝ, E); E, TangentSpace 𝓘(ℝ, E) (M := M)⟯}
    {O : Opens M} (hS : IsSteinStructureOn J σ X f O) {κ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hfU : Set.MapsTo f O U) (hκ : ContDiffOn ℝ ∞ κ U) (hκ₁ : ∀ t ∈ U, 0 < deriv κ t)
    (hκ₂ : ∀ t ∈ U, 0 ≤ iteratedDeriv 2 κ t) {h : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hh : ∀ x ∈ O, h x = deriv κ (f x)) :
    IsSteinStructureOn J (rescaledForm σ X h) (rescaledField X h) (κ ∘ f) O := by
  obtain ⟨hK, hc, hpsh, hpull, hfield⟩ := hS
  set N := (J.restrictOpen O).IntegrableModel hK
  have he := IntegrableModel.contMDiff_val hK
  set φ := IntegrableModel.compVal hK hc
  have hφU (p : N) : φ p ∈ U := by
    rw [IntegrableModel.compVal_apply]
    exact hfU (IntegrableModel.val_mem hK p)
  have hκc (t : ℝ) (ht : t ∈ U) : ContDiffAt ℝ ∞ κ t := hκ.contDiffAt (hU.mem_nhds ht)
  have hκ' : ContDiffOn ℝ ∞ (deriv κ) U := hκ.deriv_of_isOpen hU (by simp)
  have hc' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (κ ∘ f) O := fun x hx ↦
    (hκc _ (hfU hx)).contMDiffAt.comp_contMDiffWithinAt x (hc x hx)
  set ψ := IntegrableModel.compVal hK hc'
  have hψ : ⇑ψ = κ ∘ ⇑φ := by
    rw [IntegrableModel.coe_compVal, IntegrableModel.coe_compVal, Function.comp_assoc]
  -- `a = h ∘ e = κ' ∘ φ` on `N`, for `e : N → M`.
  obtain ⟨a, hae⟩ : ∃ a : C^∞⟮𝓘(ℝ, E), N; ℝ⟯, ⇑a = h ∘ IntegrableModel.val hK :=
    ⟨h.comp ⟨IntegrableModel.val hK, he⟩, rfl⟩
  have ha (p : N) : a p = deriv κ (φ p) := by
    rw [IntegrableModel.compVal_apply, hae, Function.comp_apply]
    exact hh _ (IntegrableModel.val_mem hK p)
  have hg (p : N) : HasDerivAt κ (deriv κ (φ p)) (φ p) :=
    ((hκc _ (hφU p)).differentiableAt (by simp)).hasDerivAt
  have hg' (p : N) : HasDerivAt (deriv κ) (deriv (deriv κ) (φ p)) (φ p) :=
    ((hκ'.contDiffAt (hU.mem_nhds (hφU p))).differentiableAt (by simp)).hasDerivAt
  -- `ψ` is strictly plurisubharmonic, as `κ' > 0` and `κ'' ≥ 0`.
  have hpsh' (p : N) : IsManifoldStrictlyPlurisubharmonicAt E ψ p := by
    rw [hψ]
    exact (hpsh p).scalar_comp ((hκc _ (hφU p)).of_le (by simp))
      (φ.contMDiff.contMDiffAt.of_le (by simp)) (hκ₁ _ (hφU p)) (hκ₂ _ (hφU p))
  -- The Liouville field `Xφ` of `φ`, as a smooth section.
  have hnd := (isKahler_mextDerivₗ_covectorComplexStructure hpsh).isNondegenerate
  obtain ⟨Xφ, hXφ⟩ : ∃ Y : Cₛ^∞⟮𝓘(ℝ, E); E, TangentSpace 𝓘(ℝ, E) (M := N)⟯,
      ⇑Y = dCLiouvilleField φ :=
    ⟨⟨dCLiouvilleField φ, contMDiff_dCLiouvilleField φ hnd⟩, rfl⟩
  have hlφ : SmoothTwoForm.interiorₗ (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E N).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) Xφ =
      (ofComplexManifold E N).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)) :=
    Subtype.ext ((SmoothTwoForm.coe_interiorₗ _).trans (hXφ ▸ interior_dCLiouvilleField φ hnd))
  -- `λ_ψ = a λ_φ`.
  have hlψ := covectorComplexStructure_mextDerivₗ_ofFunction_comp_of_hasDerivAt
    (J := ofComplexManifold E N) (g' := a) (fun p ↦ congrFun hψ p) fun p ↦ ha p ▸ hg p
  -- `e^* (h ι_X σ) = a ι_{Xφ} ω_φ`.
  have hpull₁ : SmoothForm.mpullback (IntegrableModel.val hK) he
      (SmoothForm.funSMulₗ h (σ.interiorₗ X)) =
      SmoothForm.funSMulₗ a (SmoothTwoForm.interiorₗ (mextDerivₗ 𝓘(ℝ, E) 1
        ((ofComplexManifold E N).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) Xφ) := by
    refine Subtype.ext (funext fun p ↦ ContinuousAlternatingMap.ext_fin_one fun v ↦ ?_)
    rw [SmoothForm.mpullback_apply_one, SmoothForm.coe_funSMulₗ, SmoothForm.coe_funSMulₗ,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
      SmoothTwoForm.coe_interiorₗ, SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply,
      RoughForm.interior_apply, ← hpull, SmoothForm.mpullback_apply, ← hfield p]
    rw [hae, Function.comp_apply, hXφ]
    congr 2
    ext i
    fin_cases i <;> simp
  have hω : rescaledForm (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E N).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) Xφ a =
      mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E N).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ))) := by
    rw [rescaledForm_def, hlφ, hlψ]
  refine ⟨hK, hc', hpsh', ?_, fun p ↦ ?_⟩
  · rw [rescaledForm_def, ← SmoothForm.mextDerivₗ_mpullback, hpull₁, ← rescaledForm_def, hω]
  · -- `a + da(Xφ) = κ' ∘ φ + (κ'' ∘ φ) dφ(Xφ) > 0`, as `dφ(Xφ) ≥ 0`.
    have haf : ⇑a = deriv κ ∘ ⇑φ := funext ha
    have hne (q : N) : a q + mvfderiv 𝓘(ℝ, E) a q (Xφ q) ≠ 0 := by
      have hd : 0 ≤ mvfderiv 𝓘(ℝ, E) φ q (dCLiouvilleField φ q) := by
        rcases eq_or_ne (dCLiouvilleField φ q) 0 with h0 | h0
        · rw [h0, map_zero]
        · exact (mvfderiv_dCLiouvilleField_pos (hpsh q) h0).le
      have h2 := hκ₂ _ (hφU q)
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
      rw [haf, mvfderiv_comp_apply_of_differentiableAt (hg' q).differentiableAt
        (φ.contMDiff.mdifferentiableAt (by simp)), (hg' q).hasFDerivAt.fderiv,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hXφ,
        Function.comp_apply]
      exact (add_pos_of_pos_of_nonneg (hκ₁ _ (hφU q)) (mul_nonneg hd h2)).ne'
    have hLiou : IsLiouvilleVectorField (mextDerivₗ 𝓘(ℝ, E) 1
        ((ofComplexManifold E N).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))).val Xφ := by
      rw [hXφ]
      exact isLiouvilleVectorField_dCLiouvilleField hnd
    have hY := interior_rescaledField_rescaledForm (SmoothForm.isClosed_mextDerivₗ _) hLiou hne
    rw [hlφ, ← hlψ] at hY
    -- The Liouville field of `ψ` is the rescaled field of `Xφ`, as both contract `ω_ψ` to `λ_ψ`.
    have hXψ : dCLiouvilleField ψ p = rescaledField Xφ a p := by
      have hinv := isInvertible_flat_mextDerivₗ_covectorComplexStructure (hpsh' p)
      refine hinv.injective (ContinuousLinearMap.ext fun u ↦ ?_)
      have hu := congrArg (· ![u]) (congrFun hY p)
      simp only [RoughForm.interior_apply] at hu
      rw [SmoothTwoForm.flat_apply, SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply,
        SmoothBundleForm.eval₂_apply, apply_dCLiouvilleField_of_isInvertible ψ hinv, ← hω, hu]
    rw [hXψ, rescaledField_apply, rescaledField_apply, map_smul, hXφ, hfield p, hae,
      Function.comp_apply, mvfderiv_comp_apply p (h.contMDiff.mdifferentiableAt (by simp))
        (he.mdifferentiableAt (by simp)), hfield p]

end SymplecticGeometry

end
