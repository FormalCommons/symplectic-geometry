/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Restriction

/-!
# Stein structures on the empty set, on unions of open sets, and their rescaling

Being a Stein structure on an open set (`SymplecticGeometry.IsSteinStructureOn`) is a local
condition. This file proves that it holds on the empty open set and passes to unions:

* `SymplecticGeometry.IsSteinStructureOn.iSup`: a Stein structure on each `O i` is a Stein
  structure on `⨆ i, O i`.
* `SymplecticGeometry.isSteinStructureOn_bot`: any data form a Stein structure on `⊥`, the union
  of the empty family.
* `SymplecticGeometry.IsSteinStructureOn.isManifoldStrictlyPlurisubharmonicAt_compVal_of_le`:
  if `J` is integrable on a larger open set `O'` on which `f` is smooth, the conditions of a
  Stein structure on `O` that involve only the function hold on the complex manifold of `J` on
  `O'`, at the points over `O`.

Integrability on the union is `isIntegrable_restrictOpen_iSup`, and smoothness of the function is
local. A point `p` of the complex manifold `N` of `J` on the union lies over some `O i`, so it is
the image of a point of the complex manifold `N i` of `J` on `O i` under the holomorphic map
`N i → N` that the identity induces, and the conditions at `p` follow from those on `N i` by
`SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_map_and_iff`.

It also proves that a Stein structure can be rescaled by a convex reparametrization of its
function:

* `SymplecticGeometry.IsSteinStructureOn.rescale_comp`: for `κ` smooth with `κ' > 0` and
  `κ'' ≥ 0` on an open set that holds `f '' O`, and a smooth `h` equal to `κ' ∘ f` on `O`, the
  rescaled form `SymplecticGeometry.rescaledForm σ X h` and field
  `SymplecticGeometry.rescaledField X h` form, with `κ ∘ f`, a Stein structure on `O`.

On the complex manifold `N` of `J` on `O`, with `φ = f ∘ e` and `ψ = κ ∘ φ`, the function `ψ` is
strictly plurisubharmonic by Tau Ceti's `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.scalar_comp`,
and on `N` the form and the Liouville field of `ψ` are the rescaled form and field of `ω_φ` and
`X_φ` by `h ∘ e = κ' ∘ φ` (`SymplecticGeometry.rescaledForm_dCLiouvilleField_comp`,
`SymplecticGeometry.dCLiouvilleField_comp_eq_rescaledField`). Since `de` carries the Liouville
field `X_φ` of `φ` to `X` (so `e` pulls `ι_X σ` back to `ι_{X_φ} ω_φ`, by Tau Ceti's
`TauCeti.mpullback_interior`) and pullback commutes with `d`, `e` pulls the rescaled form back to
`ω_ψ`, and the chain rule shows that `de` carries the rescaled field of `X_φ` to that of `X`.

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
    exact ⟨i, hO, IntegrableModel.exists_map_eq (h i).isIntegrable hK hO ⟨_, hi, rfl⟩⟩
  -- The conditions at `p = ι q` follow from those at `q` on the complex manifold of `J` on `O i`.
  have H (i : ι) (hO : Set.MapsTo id (O i : Set M) (⨆ i, O i : Opens M)) (q) :=
    (isManifoldStrictlyPlurisubharmonicAt_map_and_iff (h i).isIntegrable hK hO
      ((isLocalDiffeomorph_id (I := 𝓘(ℝ, E)) (n := ∞)).isLocalDiffeomorphOn _)
      (((isPseudoholomorphic_id J).isPseudoholomorphicOn _).mapsToRestrict hO) hc
      (h i).contMDiffOn (Function.comp_id f) (IntegrableModel.contMDiff_val _)
      (Function.id_comp _) σ q
      (X (IntegrableModel.val hK (IntegrableModel.map (h i).isIntegrable hK hO q)))).2
    ⟨(h i).isStrictlyPlurisubharmonic q, congrFun (congrArg Subtype.val (h i).mpullback_eq) q,
      ((h i).mfderiv_dCLiouvilleField q).trans (by rw [IntegrableModel.val_map, id_eq])⟩
  refine ⟨hK, hc, fun p ↦ ?_, Subtype.ext (funext fun p ↦ ?_), fun p ↦ ?_⟩ <;>
    obtain ⟨i, hO, q, rfl⟩ := hpt p
  · exact (H i hO q).1
  · exact (H i hO q).2.1
  · exact (H i hO q).2.2

/-- **The data of a Stein structure, read on a larger integrable open set.** Let `(J, σ, X, f)` be
a Stein structure on `O`, and let `J` be integrable on an open set `O' ⊇ O` on which `f` is
smooth, with complex manifold `N'` and map `e' : N' → M`. Then at every point `q` of `N'` with
`e' q ∈ O`, the function `f ∘ e'` is strictly plurisubharmonic, and `de'` carries its Liouville
field at `q` to `X (e' q)`. -/
theorem IsSteinStructureOn.isManifoldStrictlyPlurisubharmonicAt_compVal_of_le
    {O O' : Opens M} (h : IsSteinStructureOn J σ X f O) (hO : O ≤ O')
    (hK : (J.restrictOpen O').IsIntegrable)
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f O') {q : (J.restrictOpen O').IntegrableModel hK}
    (hq : IntegrableModel.val hK q ∈ O) :
    IsManifoldStrictlyPlurisubharmonicAt E (IntegrableModel.compVal hK hf) q ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (IntegrableModel.val hK) q
          (dCLiouvilleField (IntegrableModel.compVal hK hf) q) =
        X (IntegrableModel.val hK q) := by
  obtain ⟨hK₀, hc, hpsh, hpull, hfield⟩ := h
  have hid : Set.MapsTo id (O : Set M) O' := fun _ hx ↦ hO hx
  obtain ⟨q', rfl⟩ := IntegrableModel.exists_map_eq hK₀ hK hid (p := q) (by simpa using hq)
  have H := (isManifoldStrictlyPlurisubharmonicAt_map_and_iff hK₀ hK hid
    ((isLocalDiffeomorph_id (I := 𝓘(ℝ, E)) (n := ∞)).isLocalDiffeomorphOn _)
    (((isPseudoholomorphic_id J).isPseudoholomorphicOn _).mapsToRestrict hid) hf hc
    (Function.comp_id f) (IntegrableModel.contMDiff_val hK₀) (Function.id_comp _) σ q'
    (X (IntegrableModel.val hK₀ q'))).2
    ⟨hpsh q', congrFun (congrArg Subtype.val hpull) q', hfield q'⟩
  exact ⟨H.1, H.2.2.trans (by rw [IntegrableModel.val_map, id_eq])⟩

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
  set a : C^∞⟮𝓘(ℝ, E), N; ℝ⟯ := h.comp ⟨IntegrableModel.val hK, he⟩
  have hae (p : N) : a p = h (IntegrableModel.val hK p) := ContMDiffMap.comp_apply _ _ p
  have ha (p : N) : a p = deriv κ (φ p) := by
    rw [hae, IntegrableModel.compVal_apply]
    exact hh _ (IntegrableModel.val_mem hK p)
  have hg (p : N) : HasDerivAt κ (deriv κ (φ p)) (φ p) :=
    ((hκc _ (hφU p)).differentiableAt (by simp)).hasDerivAt
  have hg' (p : N) : HasDerivAt (deriv κ) (deriv (deriv κ) (φ p)) (φ p) :=
    ((hκ'.contDiffAt (hU.mem_nhds (hφU p))).differentiableAt (by simp)).hasDerivAt
  have hκ₂' (p : N) : 0 ≤ deriv (deriv κ) (φ p) := by
    have h2 := hκ₂ _ (hφU p)
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2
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
  -- `e^* (ι_X σ) = ι_{Xφ} ω_φ`, as `de` carries `Xφ` to `X`.
  have hi : SmoothForm.mpullback (IntegrableModel.val hK) he (σ.interiorₗ X) =
      SmoothTwoForm.interiorₗ (mextDerivₗ 𝓘(ℝ, E) 1
        ((ofComplexManifold E N).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) Xφ := by
    refine Subtype.ext ?_
    rw [SmoothForm.coe_mpullback, SmoothTwoForm.coe_interiorₗ, SmoothTwoForm.coe_interiorₗ,
      TauCeti.mpullback_interior _ _ _ _ fun p ↦ hXφ ▸ hfield p, ← SmoothForm.coe_mpullback _ he,
      hpull]
  refine ⟨hK, hc', hpsh', ?_, fun p ↦ ?_⟩
  · rw [rescaledForm_def, ← SmoothForm.mextDerivₗ_mpullback, SmoothForm.mpullback_funSMulₗ, hi,
      ← rescaledForm_def, rescaledForm_dCLiouvilleField_comp (fun p ↦ congrFun hψ p) ha hg hnd hXφ]
  · rw [dCLiouvilleField_comp_eq_rescaledField hpsh (fun p ↦ congrFun hψ p) ha hg hg'
        (fun p ↦ hκ₁ _ (hφU p)) hκ₂' hXφ, rescaledField_apply, rescaledField_apply, map_smul,
      hXφ, hfield p, hae, show ⇑a = h ∘ IntegrableModel.val hK from funext hae,
      mvfderiv_comp_apply p (h.contMDiff.mdifferentiableAt (by simp))
        (he.mdifferentiableAt (by simp)), hfield p]

end SymplecticGeometry

end
