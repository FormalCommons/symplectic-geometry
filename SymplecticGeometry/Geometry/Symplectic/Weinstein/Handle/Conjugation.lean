/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.StableDisc
import SymplecticGeometry.Geometry.Manifold.Flow.Opens
import SymplecticGeometry.Geometry.Manifold.Flow.Basic
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.TrappedOrbit
import TauCeti.Geometry.Symplectic.Liouville.Scaling

/-!
# Conjugating one Liouville flow by another

Let `X` be a Liouville field of a two-form `σ` on `M`, with maximal flow `φ`, and `X'` a Liouville
field of a two-form `σ'` on an open set `W` of `M`, with maximal flow `φ'`. Where both are defined,
the map `h = φ'_T ∘ φ_{-T}` first flows backwards along `X` for time `T`, landing in `W`, and then
forwards along `X'` for time `T`. If the two structures agree at the point `y = φ_{-T} x`, then at
`x` the map `h` carries the structure of `X` to that of `X'`:

* `TauCeti.IsLiouvilleVectorField.apply_mfderiv_flowOf_mfderiv_flowOf_neg`: `(h^* σ')ₓ = σₓ`;
* `TauCeti.apply_mfderiv_flowOf_mfderiv_flowOf_neg_of_interior_eq`: `(h^* α')ₓ = αₓ` for the
  primitives `α = ι_X σ` and `α' = ι_{X'} σ'`, when `dα = σ` and `dα' = σ'`;
* `TauCeti.mfderiv_flowOf_mfderiv_flowOf_neg_apply_self`, in
  `SymplecticGeometry.Geometry.Manifold.Flow.Basic`: `dhₓ (X x) = X' (h x)`.

Both identities for forms are cases of `TauCeti.apply_mfderiv_mfderiv_of_mpullback_eq_smul`: if
`f` scales a form `β` by `a` at `x`, `g` scales a form `β'` by `b` at `f x`, `b * a = 1`, and
the two forms agree at `f x`, then `g ∘ f` pulls `β'` back to `β` at `x`. Here `f = φ_{-T}`,
`g = φ'_T`, `a = e^{-T}` and `b = e^T`.

The derivative of `h` at `x` is written as the composite of the derivatives of the two flows, so
the identities do not depend on how `h` is extended away from `x`. They follow from the scaling of
forms by Liouville flows, `(φ_{-T}^* β)ₓ = e^{-T} βₓ` and `(φ'_T^* β')_y = e^T β'_y`
(`TauCeti.IsLiouvilleVectorField.mpullback_flowOf_apply_eq_exp_smul` and
`TauCeti.mpullback_flowOf_apply_eq_exp_smul_of_interior_eq`), which need no completeness of either
field, and from the invariance of a field under its own flow (`TauCeti.mfderiv_flowOf_apply_self`).

The second half of the file makes `h` a map, in the namespace `SymplecticGeometry`. For a set
`O ⊆ M`, the set `conjugationDomain X X' O T` of the `x` with `φ_{-T} x` defined and in `O ∩ W`,
and `φ'_T` defined there, is open for open `O` (`isOpen_conjugationDomain`). On an open set `U`
that `φ_{-T}` takes into `W`, `conjugationMap X X' T U _ : U → W` is `x ↦ φ'_T (φ_{-T} x)`. If
`U` lies in the domain:

* `contMDiff_conjugationMap`: `h` is `C^n` for `C^n` fields;
* `injective_conjugationMap`: `h` is injective;
* `image_conjugationMap`: the image of a set `V ⊆ U` is the set of `y` with `φ'_{-T} y`
  and `φ_T (φ'_{-T} y)` defined, the latter in `V`, so that `h` is an open map and
  (`isOpenEmbedding_conjugationMap`) an open embedding.

Going back, `φ_T ∘ φ'_{-T}` takes a point `y` of `W` with `φ'_{-T} y ∈ O`, where both flows are
defined, into the domain (`flowOf_flowOf_neg_mem_conjugationDomain`), and `h` sends it back to `y`
(`conjugationMap_flowOf_flowOf_neg`). So when `U` is the domain, the preimage of a set `S ⊆ W`
on which this holds is `φ_T '' (φ'_{-T} '' S)` in `M` (`image_val_preimage_conjugationMap`).

At each point `x` of `U` at which both flows are defined, whether or not `U` lies in the domain:

* `flowOf_flowOf_neg_conjugationMap`: `φ_T ∘ φ'_{-T}` undoes `h` at `x`;
* `mfderiv_conjugationMap_apply`: `dhₓ = dφ'_T ∘ dφ_{-T}`, so that
  (`bijective_mfderiv_conjugationMap`) `dhₓ` is bijective, by `TauCeti.bijective_mfderiv_flowOf`;
* `mpullback_conjugationMap_apply`: `(h^* β')ₓ` is `β'` at `h x` evaluated through
  `dφ'_T ∘ dφ_{-T}`.

No completeness of either field is assumed.

Through the chain rule, the pointwise identities become identities of the map `h`, when the
structures agree over `O`:

* `mfderiv_conjugationMap_apply_self`: `dhₓ (X x) = X' (h x)` when `X' = X` over `O`, at each
  `x ∈ U` in the domain;
* `mpullback_conjugationMap_of_isLiouvilleVectorField`: `h^* σ' = σ|U` when `σ' = σ` over `O`;
* `mpullback_conjugationMap_of_interior_eq`: `h^* α' = α|U` for the primitives, when moreover
  `X' = X` over `O`;
* `coe_conjugationMap_of_mapsTo`: `h x = x` when `O` is open, `X' = X` over `O`, and the orbit
  of `x` under `X` stays in `O ∩ W` between the times `-T` and `0`, since that orbit is then
  also an orbit of `X'` (`TauCeti.coe_flowOf_opens_eq_flowOf`, applied to the orbit of
  `φ_{-T} x`, which `TauCeti.mapsTo_flowOf_flowOf_neg` keeps in `O ∩ W`); such an `x` lies in
  the domain (`mem_conjugationDomain_of_mapsTo`).

The last section chooses the time `T`. In
`SymplecticGeometry.IsWeinsteinStructure.exists_forall_ge_mapsTo_flowOf_neg`, `X` is the Liouville
field of a Weinstein structure, with flow `φ`, and `X'` is gradient-like for a function `g` on `W`
on its compact sublevel `K = {g ≤ c₀}`. If `X' = X` over an open set `O` that holds the critical
points of `g` in `K` with their stable sets for `φ`, then for every large `T` the flow `φ'_{-T}`
is defined on `K` and maps it into `K ∩ O`, and `φ_T '' (φ'_{-T} '' K)` is compact. The proof runs
on a flow `Φ` on `W` of a field equal to `X'` near `K`, such as a cut-off of `X'`. `Φ` keeps `K`
backwards (`SymplecticGeometry.mapsTo_flow_neg_of_eq_inter_setOfPred_le`), so it agrees there with
`φ'` (`IsMIntegralCurve.flowOf_eq_of_eqOn`), and it pushes `K` into `O` for large times, by the
comparison of its trapped orbits with the orbits of `φ` on `M`
(`SymplecticGeometry.exists_forall_ge_mapsTo_flow_neg_preimage_val`). That comparison needs the
critical points of `g` in `K` to be finitely many, and the lemma derives this itself: by `hcrit`
each of them is a critical point of the generalized Morse function `f` in the compact image of
`K` in `M`, and there are only finitely many of those
(`IsGeneralizedMorse.finite_criticalPoints_inter`).

`SymplecticGeometry.IsWeinsteinStructure.exists_conjugation` puts the pieces together. When
moreover `X'` is a smooth Liouville field of a two-form `σ'` on `W` that equals `σ` over `O`,
then for every large `T` the conjugating map `h` on `R = conjugationDomain X X' O T` is a smooth
open embedding and a local diffeomorphism that carries `(σ, X)` to `(σ', X')`
(`SymplecticGeometry.IsLiouvilleConjugation`). Its domain holds,
and `h` fixes, the points whose backward orbit of length `T` stays in `O ∩ W`. Its range holds
`K`, and for each `c ≤ c₀` the sublevel `{g ∘ h ≤ c}` is compact, with image
`φ_T '' (φ'_{-T} '' {g ≤ c})` in `M`, by `image_val_preimage_conjugationMap`, since
`φ'_{-T}` maps `K` into `O`. `SymplecticGeometry.IsFlowConjugation` bundles these properties.

The identities and the map are the content of conjugating two Weinstein structures that agree near
the stable sets of their critical points by their Liouville flows, a step of the library's proof of
Proposition 13.12 of [CieliebakEliashberg2012].

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

noncomputable section

open Bundle TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {X : (x : M) → TangentSpace I x} {W : Opens M} {X' : (y : W) → TangentSpace I y}
  {T : ℝ} {x : M}

/-- **Composing two pullbacks that scale two forms by inverse factors.** Let `f : M → M` and
`g : W → W`, with `y = f x` in `W`. Let `β` be a `k`-form on `M` with `(f^* β)ₓ = a βₓ`, and `β'`
a `k`-form on `W` with `(g^* β')_y = b β'_y`, where `b * a = 1`. If `β' y = β y`, then `g ∘ f`
pulls `β'` back to `β` at `x`, its derivative at `x` being written as `dg_y ∘ df_x`. -/
theorem apply_mfderiv_mfderiv_of_mpullback_eq_smul {k : ℕ}
    {β : RoughForm I M ℝ k} {β' : RoughForm I W ℝ k} {f : M → M} {g : W → W} {a b : ℝ}
    (hxW : f x ∈ W) (hab : b * a = 1) (hβ : mpullback I I f β x = a • β x)
    (hβ' : mpullback I I g β' ⟨_, hxW⟩ = b • β' ⟨_, hxW⟩)
    (hββ' : β' ⟨_, hxW⟩ = β (f x)) (v : Fin k → TangentSpace I x) :
    β' (g ⟨_, hxW⟩) (fun i ↦ mfderiv I I g ⟨_, hxW⟩ (mfderiv I I f x (v i))) = β x v := by
  have h₁ := (mpullback_apply (I := I) (I' := I) g β' ⟨_, hxW⟩
    (fun i ↦ mfderiv I I f x (v i))).symm.trans
    (congrArg (fun c ↦ c (fun i ↦ mfderiv I I f x (v i))) hβ')
  have h₂ := congrArg (fun c ↦ c v) hβ
  have h₃ := congrArg (fun c ↦ (b • c) (fun i ↦ mfderiv I I f x (v i))) hββ'
  rw [mpullback_apply, smul_apply] at h₂
  have h₄ : (b • β (f x)) (fun i ↦ mfderiv I I f x (v i)) = β x v := by
    rw [smul_apply, h₂, smul_smul, hab, one_smul]
  exact (h₁.trans h₃).trans h₄

section Forms

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 2 M] [T2Space M]

/-- **The conjugated flow carries one Liouville form to the other.** Let `X` be a `C¹` Liouville
field of a differentiable two-form `σ` on `M`, and `X'` one of a differentiable two-form `σ'` on an
open set `W`. If the flow of `X` takes `x` at time `-T` to a point `y` of `W`, the flow of `X'` is
defined at `(T, y)`, and `σ' y = σ y`, then `φ'_T ∘ φ_{-T}` pulls `σ'` back to `σ` at `x`. -/
theorem IsLiouvilleVectorField.apply_mfderiv_flowOf_mfderiv_flowOf_neg
    {σ : RoughForm I M ℝ 2} {σ' : RoughForm I W ℝ 2}
    (hX : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hX' : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X' z⟩ : TangentBundle I W)))
    (hσ : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) z (σ z)))
    (hσ' : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) z (σ' z)))
    (hXσ : IsLiouvilleVectorField σ X) (hX'σ' : IsLiouvilleVectorField σ' X')
    (hxT : (-T, x) ∈ flowDomain X) (hxW : flowOf X (-T) x ∈ W)
    (hyT : (T, (⟨_, hxW⟩ : W)) ∈ flowDomain X')
    (hσσ' : σ' ⟨_, hxW⟩ = σ (flowOf X (-T) x)) (v : Fin 2 → TangentSpace I x) :
    σ' (flowOf X' T ⟨_, hxW⟩)
        (fun i ↦ mfderiv I I (flowOf X' T) ⟨_, hxW⟩ (mfderiv I I (flowOf X (-T)) x (v i))) =
      σ x v :=
  apply_mfderiv_mfderiv_of_mpullback_eq_smul hxW
    (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
    (hXσ.mpullback_flowOf_apply_eq_exp_smul hX hσ hxT)
    (hX'σ'.mpullback_flowOf_apply_eq_exp_smul hX' hσ' hyT) hσσ' v

/-- **The conjugated flow carries one Liouville primitive to the other.** Let `α` be a
differentiable one-form on `M` with `dα = σ`, and `X` a `C¹` field with `ι_X σ = α`; let `α'`,
`σ'` and `X'` on an open set `W` be the same. If the flow of `X` takes `x` at time `-T` to a point
`y` of `W`, the flow of `X'` is defined at `(T, y)`, `σ' y = σ y` and `X' y = X y`, then
`φ'_T ∘ φ_{-T}` pulls `α'` back to `α` at `x`. -/
theorem apply_mfderiv_flowOf_mfderiv_flowOf_neg_of_interior_eq
    {σ : RoughForm I M ℝ 2} {σ' : RoughForm I W ℝ 2}
    {α : RoughForm I M ℝ 1} {α' : RoughForm I W ℝ 1}
    (hX : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hX' : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X' z⟩ : TangentBundle I W)))
    (hα : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) z (α z)))
    (hα' : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) z (α' z)))
    (hdα : mextDeriv α = σ) (hdα' : mextDeriv α' = σ')
    (hXα : σ.interior X = α) (hX'α' : σ'.interior X' = α')
    (hxT : (-T, x) ∈ flowDomain X) (hxW : flowOf X (-T) x ∈ W)
    (hyT : (T, (⟨_, hxW⟩ : W)) ∈ flowDomain X')
    (hσσ' : σ' ⟨_, hxW⟩ = σ (flowOf X (-T) x))
    (hXX' : X' ⟨_, hxW⟩ = X (flowOf X (-T) x)) (v : Fin 1 → TangentSpace I x) :
    α' (flowOf X' T ⟨_, hxW⟩)
        (fun i ↦ mfderiv I I (flowOf X' T) ⟨_, hxW⟩ (mfderiv I I (flowOf X (-T)) x (v i))) =
      α x v := by
  refine apply_mfderiv_mfderiv_of_mpullback_eq_smul hxW
    (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
    (mpullback_flowOf_apply_eq_exp_smul_of_interior_eq hX hα hdα hXα hxT)
    (mpullback_flowOf_apply_eq_exp_smul_of_interior_eq hX' hα' hdα' hX'α' hyT) ?_ v
  rw [← hXα, ← hX'α']
  ext w
  exact (RoughForm.interior_apply _ _ _ _).trans <|
    ((congrArg (fun b ↦ b (Matrix.vecCons (X' ⟨_, hxW⟩) w)) hσσ').trans
      (congrArg (fun u ↦ σ (flowOf X (-T) x) (Matrix.vecCons u w)) hXX')).trans
    (RoughForm.interior_apply _ _ _ _).symm

end Forms

end TauCeti

/-! ### The conjugating map as a smooth open embedding -/

namespace SymplecticGeometry

open TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {X : (x : M) → TangentSpace I x} {W : Opens M} {X' : (y : W) → TangentSpace I y}
  {T : ℝ} {x : M}

section Embedding

/-- The **domain of the conjugating map** of two flows: the points `x` of `M` that the flow of `X`
takes at time `-T` to a point `y` of `O ∩ W` at which the flow of the field `X'` on `W` is defined
up to time `T`. -/
def conjugationDomain (X : (x : M) → TangentSpace I x) (X' : (y : W) → TangentSpace I y)
    (O : Set M) (T : ℝ) : Set M :=
  {x | (-T, x) ∈ flowDomain X ∧ flowOf X (-T) x ∈ O ∧
    ∃ hx : flowOf X (-T) x ∈ W, (T, (⟨_, hx⟩ : W)) ∈ flowDomain X'}

theorem mem_conjugationDomain_iff {O : Set M} :
    x ∈ conjugationDomain X X' O T ↔ (-T, x) ∈ flowDomain X ∧ flowOf X (-T) x ∈ O ∧
      ∃ hx : flowOf X (-T) x ∈ W, (T, (⟨_, hx⟩ : W)) ∈ flowDomain X' :=
  Iff.rfl

/-- The domain of the conjugating map is open, when `O` is. -/
theorem isOpen_conjugationDomain [CompleteSpace E] [BoundarylessManifold I M] [IsManifold I 1 M]
    [T2Space M]
    (hX : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hX' : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X' z⟩ : TangentBundle I W)))
    {O : Set M} (hO : IsOpen O) : IsOpen (conjugationDomain X X' O T) := by
  -- The points of `W` at which the flow of `X'` is defined up to time `T` form an open set of `M`.
  have hS : IsOpen (Subtype.val '' {y : W | (T, y) ∈ flowDomain X'}) :=
    W.isOpen.isOpenMap_subtypeVal _
      (isOpen_setOf_mem_flowDomain hX' continuous_const continuous_id)
  have h := (isOpen_setOf_mem_flowDomain_and_flowOf_mem hX (hO.inter hS)).preimage
    (continuous_const.prodMk continuous_id : Continuous fun x : M ↦ (-T, x))
  convert h using 1
  ext x
  simp only [mem_conjugationDomain_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff,
    Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]

/-- A point of the domain of the conjugating map is taken into `W` by the flow of `X` at
time `-T`. -/
theorem flowOf_neg_mem_of_mem_conjugationDomain {O : Set M}
    (hx : x ∈ conjugationDomain X X' O T) : flowOf X (-T) x ∈ W :=
  hx.2.2.1

/-- The **conjugating map** `x ↦ φ'_T (φ_{-T} x)` of the flow `φ` of `X` on `M` and the flow `φ'`
of `X'` on `W`, on an open set `U` that `φ_{-T}` takes into `W`. -/
def conjugationMap (X : (x : M) → TangentSpace I x) (X' : (y : W) → TangentSpace I y) (T : ℝ)
    (U : Opens M) (hU : ∀ x : U, flowOf X (-T) x ∈ W) : U → W :=
  fun x ↦ flowOf X' T ⟨_, hU x⟩

theorem conjugationMap_def {U : Opens M} (hU : ∀ x : U, flowOf X (-T) x ∈ W) (x : U) :
    conjugationMap X X' T U hU x = flowOf X' T ⟨_, hU x⟩ :=
  (rfl)

variable {O : Set M} {U : Opens M} {hU : ∀ x : U, flowOf X (-T) x ∈ W}
variable [CompleteSpace E] [BoundarylessManifold I M] [IsManifold I 1 M] [T2Space M]

/-- The conjugating map is `C^n` on an open subset of its domain, for `C^n` fields. -/
theorem contMDiff_conjugationMap {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    (hX : ContMDiff I I.tangent n (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hX' : ContMDiff I I.tangent n (fun z ↦ (⟨z, X' z⟩ : TangentBundle I W)))
    (hUR : (U : Set M) ⊆ conjugationDomain X X' O T) :
    ContMDiff I I n (conjugationMap X X' T U hU) := by
  intro x
  have hR := hUR x.property
  -- First `x ↦ φ_{-T} x`, as a map from `U` into `W`.
  have hg : ContMDiffAt I I n (fun z : U ↦ (⟨_, hU z⟩ : W)) x :=
    (TauCeti.ContMDiffAt.subtypeVal_comp_iff (n := (n : WithTop ℕ∞)) W _ x).1 <|
      contMDiffAt_flowOf_comp hn hX contMDiffAt_const contMDiff_subtypeVal.contMDiffAt hR.1
  rw [funext (conjugationMap_def hU)]
  exact contMDiffAt_flowOf_comp hn hX' contMDiffAt_const hg hR.2.2.2

omit [CompleteSpace E] [BoundarylessManifold I M] in
/-- The conjugating map is undone by `y ↦ φ_T (φ'_{-T} y)` at each point `x` of `U` at which
the flow of `X` is defined up to time `-T`, and the flow of `X'` at `φ_{-T} x` up to time `T`. -/
theorem flowOf_flowOf_neg_conjugationMap
    (hX : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hX' : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X' z⟩ : TangentBundle I W)))
    {x : U} (hxT : (-T, (x : M)) ∈ flowDomain X) (hyT : (T, (⟨_, hU x⟩ : W)) ∈ flowDomain X') :
    flowOf X T ((flowOf X' (-T) (conjugationMap X X' T U hU x) : W) : M) = x := by
  rw [conjugationMap_def, flowOf_neg_flowOf hX' hyT]
  simpa only [neg_neg] using flowOf_neg_flowOf hX hxT

omit [CompleteSpace E] [BoundarylessManifold I M] in
/-- A point `y` of `W` at which `φ'_{-T}` is defined, with `φ'_{-T} y ∈ O`, and at whose image
`φ_T` is defined, is taken by `z ↦ φ_T (φ'_{-T} z)` into the domain of the conjugating map
for `O`. -/
theorem flowOf_flowOf_neg_mem_conjugationDomain
    (hX : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hX' : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X' z⟩ : TangentBundle I W)))
    {y : W} (hy : (-T, y) ∈ flowDomain X') (hyO : ((flowOf X' (-T) y : W) : M) ∈ O)
    (hyT : (T, ((flowOf X' (-T) y : W) : M)) ∈ flowDomain X) :
    flowOf X T ((flowOf X' (-T) y : W) : M) ∈ conjugationDomain X X' O T := by
  have he : flowOf X (-T) (flowOf X T ((flowOf X' (-T) y : W) : M)) = flowOf X' (-T) y :=
    flowOf_neg_flowOf hX hyT
  have hW : flowOf X (-T) (flowOf X T ((flowOf X' (-T) y : W) : M)) ∈ W :=
    he.symm ▸ (flowOf X' (-T) y).property
  refine ⟨neg_mem_flowDomain_flowOf hX hyT, he.symm ▸ hyO, hW, ?_⟩
  rw [show (⟨_, hW⟩ : W) = flowOf X' (-T) y from Subtype.ext he]
  simpa only [neg_neg] using neg_mem_flowDomain_flowOf hX' hy

omit [CompleteSpace E] [BoundarylessManifold I M] in
/-- The conjugating map sends `φ_T (φ'_{-T} y)` back to `y`, when that point lies in `U`,
`φ'_{-T}` is defined at `y`, and `φ_T` at `φ'_{-T} y`. -/
theorem conjugationMap_flowOf_flowOf_neg
    (hX : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hX' : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X' z⟩ : TangentBundle I W)))
    {y : W} (hy : (-T, y) ∈ flowDomain X')
    (hyT : (T, ((flowOf X' (-T) y : W) : M)) ∈ flowDomain X)
    (hyU : flowOf X T ((flowOf X' (-T) y : W) : M) ∈ U) :
    conjugationMap X X' T U hU ⟨_, hyU⟩ = y := by
  have he : (⟨_, hU ⟨_, hyU⟩⟩ : W) = flowOf X' (-T) y :=
    Subtype.ext (flowOf_neg_flowOf hX hyT)
  rw [conjugationMap_def, he]
  simpa only [neg_neg] using flowOf_neg_flowOf hX' hy

omit [CompleteSpace E] [BoundarylessManifold I M] in
/-- On the domain `U` of the conjugating map for `O`, the preimage of a set `S ⊆ W` is, in `M`,
the set `φ_T '' (φ'_{-T} '' S)`, when `φ'_{-T}` is defined on `S` and maps it into `O`, and `φ_T`
is defined on `φ'_{-T} '' S`. -/
theorem image_val_preimage_conjugationMap
    (hX : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hX' : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X' z⟩ : TangentBundle I W)))
    (hUR : (U : Set M) = conjugationDomain X X' O T) {S : Set W}
    (hS : ∀ y ∈ S, (-T, y) ∈ flowDomain X')
    (hSO : Set.MapsTo (flowOf X' (-T)) S (Subtype.val ⁻¹' O))
    (hST : ∀ y ∈ S, (T, ((flowOf X' (-T) y : W) : M)) ∈ flowDomain X) :
    Subtype.val '' (conjugationMap X X' T U hU ⁻¹' S) =
      flowOf X T '' (Subtype.val '' (flowOf X' (-T) '' S)) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hR := hUR.subset x.property
    exact ⟨_, ⟨_, ⟨_, hx, rfl⟩, rfl⟩, flowOf_flowOf_neg_conjugationMap hX hX' hR.1 hR.2.2.2⟩
  · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    have hyU : flowOf X T ((flowOf X' (-T) y : W) : M) ∈ U := hUR.symm.subset
      (flowOf_flowOf_neg_mem_conjugationDomain hX hX' (hS y hy) (hSO hy) (hST y hy))
    refine ⟨⟨_, hyU⟩, ?_, rfl⟩
    rw [Set.mem_preimage, conjugationMap_flowOf_flowOf_neg hX hX' (hS y hy) (hST y hy)]
    exact hy

omit [CompleteSpace E] [BoundarylessManifold I M] in
/-- The conjugating map is injective on an open subset of its domain. -/
theorem injective_conjugationMap
    (hX : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hX' : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X' z⟩ : TangentBundle I W)))
    (hUR : (U : Set M) ⊆ conjugationDomain X X' O T) :
    Function.Injective (conjugationMap X X' T U hU) := fun x x' hxx' ↦ Subtype.ext <| by
  have h (z : U) :=
    flowOf_flowOf_neg_conjugationMap (hU := hU) hX hX' (hUR z.property).1 (hUR z.property).2.2.2
  rw [← h x, hxx', h x']

omit [CompleteSpace E] [BoundarylessManifold I M] in
/-- The image of a set `V` under the conjugating map is the set of points `y` of `W` at
which `φ'_{-T}` and then `φ_T` are defined, landing in `V`. -/
theorem image_conjugationMap
    (hX : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hX' : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X' z⟩ : TangentBundle I W)))
    (hUR : (U : Set M) ⊆ conjugationDomain X X' O T) (V : Set U) :
    conjugationMap X X' T U hU '' V = {y : W | (-T, y) ∈ flowDomain X' ∧
      (T, ((flowOf X' (-T) y : W) : M)) ∈ flowDomain X ∧
      flowOf X T ((flowOf X' (-T) y : W) : M) ∈ Subtype.val '' V} := by
  ext y
  constructor
  · rintro ⟨x, hxV, rfl⟩
    have hR := hUR x.property
    refine ⟨neg_mem_flowDomain_flowOf hX' hR.2.2.2, ?_, x, hxV,
      (flowOf_flowOf_neg_conjugationMap (hU := hU) hX hX' hR.1 hR.2.2.2).symm⟩
    rw [conjugationMap_def, flowOf_neg_flowOf hX' hR.2.2.2]
    simpa only [neg_neg] using neg_mem_flowDomain_flowOf hX hR.1
  · rintro ⟨hy, hyT, x, hxV, hx⟩
    obtain ⟨x, hxU⟩ := x
    subst hx
    exact ⟨_, hxV, conjugationMap_flowOf_flowOf_neg hX hX' hy hyT hxU⟩

/-- The conjugating map is an open map on an open subset of its domain. -/
theorem isOpenMap_conjugationMap
    (hX : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hX' : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X' z⟩ : TangentBundle I W)))
    (hUR : (U : Set M) ⊆ conjugationDomain X X' O T) :
    IsOpenMap (conjugationMap X X' T U hU) := fun V hV ↦ by
  rw [image_conjugationMap hX hX' hUR]
  have hS : IsOpen (Subtype.val ⁻¹' {z : M | (T, z) ∈ flowDomain X ∧
      flowOf X T z ∈ Subtype.val '' V} : Set W) :=
    ((isOpen_setOf_mem_flowDomain_and_flowOf_mem hX (U.isOpen.isOpenMap_subtypeVal V hV)).preimage
      (continuous_const.prodMk continuous_id : Continuous fun z : M ↦ (T, z))).preimage
        continuous_subtypeVal
  exact (isOpen_setOf_mem_flowDomain_and_flowOf_mem hX' hS).preimage
    (continuous_const.prodMk continuous_id : Continuous fun y : W ↦ (-T, y))

/-- The conjugating map is an open embedding on an open subset of its domain. -/
theorem isOpenEmbedding_conjugationMap
    (hX : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hX' : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X' z⟩ : TangentBundle I W)))
    (hUR : (U : Set M) ⊆ conjugationDomain X X' O T) :
    Topology.IsOpenEmbedding (conjugationMap X X' T U hU) :=
  .of_continuous_injective_isOpenMap (contMDiff_conjugationMap le_rfl hX hX' hUR).continuous
    (injective_conjugationMap hX hX' hUR) (isOpenMap_conjugationMap hX hX' hUR)

/-- **The chain rule for the conjugating map.** At a point `x` of `U` at which the flow of `X` is
defined up to time `-T`, and the flow of `X'` at `φ_{-T} x` up to time `T`, the derivative of
`x ↦ φ'_T (φ_{-T} x)` is the composite of the derivatives of the two flow maps, the tangent spaces
of `U`, `W` and `M` all being the model space. -/
theorem mfderiv_conjugationMap_apply
    (hX : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hX' : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X' z⟩ : TangentBundle I W)))
    {x : U} (hxT : (-T, (x : M)) ∈ flowDomain X) (hyT : (T, (⟨_, hU x⟩ : W)) ∈ flowDomain X')
    (v : TangentSpace I x) :
    mfderiv I I (conjugationMap X X' T U hU) x v =
      mfderiv I I (flowOf X' T) ⟨_, hU x⟩ (mfderiv I I (flowOf X (-T)) x v) := by
  set g : U → W := fun z ↦ ⟨_, hU z⟩
  have hφ : ContMDiffAt I I 1 (flowOf X (-T) ∘ Subtype.val) x :=
    contMDiffAt_flowOf_comp le_rfl hX contMDiffAt_const contMDiff_subtypeVal.contMDiffAt hxT
  have hg : ContMDiffAt I I 1 g x := (TauCeti.ContMDiffAt.subtypeVal_comp_iff (n := 1) W _ x).1 hφ
  have hφ' : ContMDiffAt I I 1 (flowOf X' T) (g x) :=
    contMDiffAt_flowOf_comp le_rfl hX' contMDiffAt_const contMDiffAt_id hyT
  -- The derivative of `g` is that of `φ_{-T}`, as `Subtype.val ∘ g = φ_{-T} ∘ Subtype.val`.
  have hdg : mfderiv I I g x v = mfderiv I I (flowOf X (-T)) x v :=
    Manifold.mfderiv_apply_of_subtype_val_comp_eq (I' := I) (f := g) (A := flowOf X (-T)) rfl v
  have hh : conjugationMap X X' T U hU = flowOf X' T ∘ g := funext (conjugationMap_def hU)
  rw [hh, mfderiv_comp_apply (I' := I) x (hφ'.mdifferentiableAt one_ne_zero)
    (hg.mdifferentiableAt one_ne_zero) v, hdg]

/-- The derivative of the conjugating map is bijective at a point `x` of `U` at which the flow of
`X` is defined up to time `-T`, and the flow of `X'` at `φ_{-T} x` up to time `T`. -/
theorem bijective_mfderiv_conjugationMap
    (hX : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hX' : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X' z⟩ : TangentBundle I W)))
    {x : U} (hxT : (-T, (x : M)) ∈ flowDomain X) (hyT : (T, (⟨_, hU x⟩ : W)) ∈ flowDomain X') :
    Function.Bijective (mfderiv I I (conjugationMap X X' T U hU) x) := by
  have h : ⇑(mfderiv I I (conjugationMap X X' T U hU) x) =
      ⇑(mfderiv I I (flowOf X' T) ⟨_, hU x⟩) ∘ ⇑(mfderiv I I (flowOf X (-T)) x) :=
    funext (mfderiv_conjugationMap_apply hX hX' hxT hyT)
  rw [h]
  exact (bijective_mfderiv_flowOf hX' hyT).comp (bijective_mfderiv_flowOf hX hxT)

/-- **The pullback by the conjugating map at a point.** At a point `x` of `U` at which the flow of
`X` is defined up to time `-T`, and the flow of `X'` at `φ_{-T} x` up to time `T`, the pullback
of a `k`-form `β'` on `W` by the conjugating map is, at `x`, the form `β'` at `φ'_T (φ_{-T} x)`
evaluated on the images of the vectors under `dφ'_T ∘ dφ_{-T}`. -/
theorem mpullback_conjugationMap_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (hX : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hX' : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X' z⟩ : TangentBundle I W)))
    (β' : RoughForm I W F k) {x : U} (hxT : (-T, (x : M)) ∈ flowDomain X)
    (hyT : (T, (⟨_, hU x⟩ : W)) ∈ flowDomain X') (v : Fin k → TangentSpace I x) :
    mpullback I I (conjugationMap X X' T U hU) β' x v =
      β' (flowOf X' T ⟨_, hU x⟩)
        (fun i ↦ mfderiv I I (flowOf X' T) ⟨_, hU x⟩ (mfderiv I I (flowOf X (-T)) x (v i))) := by
  rw [mpullback_apply]
  simp only [mfderiv_conjugationMap_apply hX hX' hxT hyT]
  rw [conjugationMap_def]

end Embedding

/-! ### The conjugating map carries one structure to the other -/

section Structures

variable {O : Set M} {U : Opens M} {hU : ∀ x : U, flowOf X (-T) x ∈ W}

section Field

variable [BoundarylessManifold I M] [IsManifold I 1 M] [T2Space M]

/-- **The conjugating map carries one field to the other.** If `X' = X` over `O`, then
`dhₓ (X x) = X' (h x)` at every point `x` of `U` that lies in the domain of the conjugating map `h`
for `O`. -/
theorem mfderiv_conjugationMap_apply_self [CompleteSpace E]
    (hX : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hX' : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X' z⟩ : TangentBundle I W)))
    (hXX' : ∀ y : W, (y : M) ∈ O → X' y = X y) {x : U}
    (hx : (x : M) ∈ conjugationDomain X X' O T) :
    mfderiv I I (conjugationMap X X' T U hU) x (X x) = X' (conjugationMap X X' T U hU x) := by
  refine (mfderiv_conjugationMap_apply (hU := hU) hX hX' hx.1 hx.2.2.2 (X x)).trans ?_
  rw [conjugationMap_def]
  exact mfderiv_flowOf_mfderiv_flowOf_neg_apply_self hX hX' hx.1 (hU x) hx.2.2.2
    (hXX' _ hx.2.1)

/-- **The conjugating map is the identity where the backward orbit stays where the fields
agree.** Let `O` be open, with `X' = X` over `O`. If the flow of `X` is defined at `x ∈ U` up to
time `-T`, and the orbit of `x` stays in `O ∩ W` for the times between `-T` and `0`, then the
conjugating map fixes `x`. -/
theorem coe_conjugationMap_of_mapsTo
    (hX : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hX' : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X' z⟩ : TangentBundle I W)))
    (hO : IsOpen O) (hXX' : ∀ y : W, (y : M) ∈ O → X' y = X y) {x : U}
    (hxT : (-T, (x : M)) ∈ flowDomain X)
    (hxO : Set.MapsTo (fun s ↦ flowOf X s x) (Set.uIcc (-T) 0) (O ∩ W)) :
    (conjugationMap X X' T U hU x : M) = x := by
  have hyT : (T, flowOf X (-T) (x : M)) ∈ flowDomain X := by
    simpa only [neg_neg] using neg_mem_flowDomain_flowOf hX hxT
  rw [conjugationMap_def, (coe_flowOf_opens_eq_flowOf hX hX' hO hXX' (hU x) hyT
    (mapsTo_flowOf_flowOf_neg hX hxT hxO)).2]
  simpa only [neg_neg] using flowOf_neg_flowOf hX hxT

/-- Let `O` be open, with `X' = X` over `O`. If the flow of `X` is defined at `x` up to time `-T`,
and the orbit of `x` stays in `O ∩ W` for the times between `-T` and `0`, then `x` lies in the
domain of the conjugating map for `O`. -/
theorem mem_conjugationDomain_of_mapsTo
    (hX : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hX' : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X' z⟩ : TangentBundle I W)))
    (hO : IsOpen O) (hXX' : ∀ y : W, (y : M) ∈ O → X' y = X y) {x : M}
    (hxT : (-T, x) ∈ flowDomain X)
    (hxO : Set.MapsTo (fun s ↦ flowOf X s x) (Set.uIcc (-T) 0) (O ∩ W)) :
    x ∈ conjugationDomain X X' O T := by
  have hyT : (T, flowOf X (-T) x) ∈ flowDomain X := by
    simpa only [neg_neg] using neg_mem_flowDomain_flowOf hX hxT
  have hy := hxO Set.left_mem_uIcc
  exact ⟨hxT, hy.1, hy.2,
    (coe_flowOf_opens_eq_flowOf hX hX' hO hXX' hy.2 hyT (mapsTo_flowOf_flowOf_neg hX hxT hxO)).1⟩

end Field

section Forms

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 2 M] [T2Space M]

/-- **The conjugating map carries one Liouville form to the other.** Let `X` be a `C¹` Liouville
field of a differentiable two-form `σ` on `M`, and `X'` one of a differentiable two-form `σ'` on
`W`. On an open subset `U` of the domain of the conjugating map `h` for `O`, if `σ' = σ` over `O`,
then `h` pulls `σ'` back to the restriction of `σ` to `U`. -/
theorem mpullback_conjugationMap_of_isLiouvilleVectorField
    {σ : RoughForm I M ℝ 2} {σ' : RoughForm I W ℝ 2}
    (hX : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hX' : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X' z⟩ : TangentBundle I W)))
    (hσ : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) z (σ z)))
    (hσ' : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) z (σ' z)))
    (hXσ : IsLiouvilleVectorField σ X) (hX'σ' : IsLiouvilleVectorField σ' X')
    (hUR : (U : Set M) ⊆ conjugationDomain X X' O T)
    (hσσ' : ∀ y : W, (y : M) ∈ O → σ' y = σ y) :
    mpullback I I (conjugationMap X X' T U hU) σ' = mpullback I I (Subtype.val : U → M) σ := by
  funext x
  ext v
  have hR := hUR x.property
  rw [mpullback_conjugationMap_apply (hU := hU) hX hX' _ hR.1 hR.2.2.2, mpullback_apply]
  simp only [Manifold.mfderiv_subtype_val_apply]
  exact hXσ.apply_mfderiv_flowOf_mfderiv_flowOf_neg hX hX' hσ hσ' hX'σ' hR.1 (hU x) hR.2.2.2
    (hσσ' _ hR.2.1) v

/-- **The conjugating map carries one Liouville primitive to the other.** Let `α` be a
differentiable one-form on `M` with `dα = σ`, and `X` a `C¹` field with `ι_X σ = α`; let `α'`,
`σ'` and `X'` on `W` be the same. On an open subset `U` of the domain of the conjugating map `h`
for `O`, if `σ' = σ` and `X' = X` over `O`, then `h` pulls `α'` back to the restriction of `α`
to `U`. -/
theorem mpullback_conjugationMap_of_interior_eq
    {σ : RoughForm I M ℝ 2} {σ' : RoughForm I W ℝ 2}
    {α : RoughForm I M ℝ 1} {α' : RoughForm I W ℝ 1}
    (hX : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hX' : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X' z⟩ : TangentBundle I W)))
    (hα : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) z (α z)))
    (hα' : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) z (α' z)))
    (hdα : mextDeriv α = σ) (hdα' : mextDeriv α' = σ')
    (hXα : σ.interior X = α) (hX'α' : σ'.interior X' = α')
    (hUR : (U : Set M) ⊆ conjugationDomain X X' O T)
    (hσσ' : ∀ y : W, (y : M) ∈ O → σ' y = σ y) (hXX' : ∀ y : W, (y : M) ∈ O → X' y = X y) :
    mpullback I I (conjugationMap X X' T U hU) α' = mpullback I I (Subtype.val : U → M) α := by
  funext x
  ext v
  have hR := hUR x.property
  rw [mpullback_conjugationMap_apply (hU := hU) hX hX' _ hR.1 hR.2.2.2, mpullback_apply]
  simp only [Manifold.mfderiv_subtype_val_apply]
  exact apply_mfderiv_flowOf_mfderiv_flowOf_neg_of_interior_eq hX hX' hα hα' hdα hdα' hXα hX'α'
    hR.1 (hU x) hR.2.2.2 (hσσ' _ hR.2.1) (hXX' _ hR.2.1) v

end Forms

end Structures

end SymplecticGeometry
/-! ### The backward flow of the second field on a compact sublevel -/

namespace SymplecticGeometry

open Filter Set TauCeti
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  [T2Space M] {σ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

/-- **The backward flow of the second field keeps a compact sublevel in the agreement set.** Let
`(σ, X, f)` be a Weinstein structure on `M`, with flow `φ`, and `X'` a `C¹` field on an open set
`W`, gradient-like for a differentiable `g : W → ℝ` at each point of `K = {g ≤ c₀}`, with `K`
compact. Let `O` be an open set of `M` with `X' = X` over `O`, such that each critical point `q`
of `g` in `K` is a critical point of `f` with stable set `φ.stableSet q ⊆ O`. Let `Φ` be a flow
on `W` whose orbits are integral curves of a field `Y` equal to `X'` near each point of `K`. Then
for every `T` large enough, the maximal flow `φ'` of `X'` is defined on `K` at time `-T`,
`φ'_{-T}` maps `K` into `K` and into `O`, and `φ_T '' (φ'_{-T} '' K)` is compact. -/
theorem IsWeinsteinStructure.exists_forall_ge_mapsTo_flowOf_neg (hW : IsWeinsteinStructure σ X f)
    {W : Opens M} {X' : (x : W) → TangentSpace 𝓘(ℝ, E) x} {g : W → ℝ}
    (hX' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (fun x ↦ (⟨x, X' x⟩ : TangentBundle 𝓘(ℝ, E) W)))
    (hg : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) g) {c₀ : ℝ}
    (hgX' : ∀ x ∈ {x | g x ≤ c₀}, IsGradientLikeAt g X' x)
    (hK : IsCompact {x | g x ≤ c₀}) {O : Set M} (hO : IsOpen O)
    (hXX' : ∀ x : W, (x : M) ∈ O → X' x = X x)
    (hcrit : ∀ q ∈ criticalPoints 𝓘(ℝ, E) g ∩ {x | g x ≤ c₀},
      (q : M) ∈ criticalPoints 𝓘(ℝ, E) f ∧ hW.flow.stableSet q ⊆ O) {Φ : Flow ℝ W}
    {Y : (x : W) → TangentSpace 𝓘(ℝ, E) x} (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) Y)
    (hYX' : ∀ x ∈ {x | g x ≤ c₀}, Y =ᶠ[𝓝 x] X') :
    ∃ T₀, ∀ T, T₀ ≤ T →
      (∀ x ∈ {x | g x ≤ c₀}, (-T, x) ∈ flowDomain X') ∧
      MapsTo (flowOf X' (-T)) {x | g x ≤ c₀} {x | g x ≤ c₀} ∧
      MapsTo (flowOf X' (-T)) {x | g x ≤ c₀} (Subtype.val ⁻¹' O) ∧
      IsCompact (hW.flow T '' (Subtype.val '' (flowOf X' (-T) '' {x | g x ≤ c₀}))) := by
  set K := {x | g x ≤ c₀}
  -- The critical points of `g` in `K` are critical points of the generalized Morse function `f`
  -- in the compact set `K` of `M`, so there are finitely many of them.
  have hfin : (criticalPoints 𝓘(ℝ, E) g ∩ K).Finite :=
    ((hW.isGeneralizedMorse.finite_criticalPoints_inter (hK.image continuous_subtypeVal)).preimage
      Subtype.val_injective.injOn).subset fun q hq ↦ ⟨(hcrit q hq).1, q, hq.2, rfl⟩
  have hY : ∀ x ∈ K, IsGradientLikeAt g Y x := fun x hx ↦
    (hgX' x hx).congr_field (hYX' x hx)
  -- Step 1: the backward flow of `Φ` keeps `K`, since `g` does not increase along it.
  have hmaps : ∀ t, 0 ≤ t → MapsTo (Φ (-t)) K K := fun t ht ↦
    mapsTo_flow_neg_of_eq_inter_setOfPred_le hΦ isOpen_univ (isClosed_le hg.continuous
      continuous_const) (univ_inter _).symm (fun y _ ↦ hg y) hY ht
  -- Step 2: for `T ≥ 0`, on `K` the backward flow of `Φ` is that of `X'`, since its orbit
  -- stays in `K`, near which `Y = X'`.
  have hflow : ∀ T, 0 ≤ T → ∀ x ∈ K, (-T, x) ∈ flowDomain X' ∧ flowOf X' (-T) x = Φ (-T) x := by
    intro T hT x hx
    have h := (hΦ x).flowOf_eq_of_eqOn hX'
      (isOpen_setOfPred_eventually_nhds (p := fun y ↦ Y y = X' y)) (fun _ hy ↦ hy.self_of_nhds)
      fun s hs ↦ hYX' _ <| by
        rw [uIcc_of_ge (neg_nonpos.2 hT)] at hs
        simpa using hmaps (-s) (by linarith [hs.2]) hx
    simpa only [Flow.map_zero_apply] using h
  -- Step 3: the backward flow of `Φ` eventually maps `K` into `O`, by comparing `Φ` with the flow
  -- of `X` on `M`; each critical point of `g` in `K` lies in `O`, being in its own stable set.
  obtain ⟨T₀, hT₀⟩ := exists_forall_ge_mapsTo_flow_neg_preimage_val
    (hW.contMDiff_field.of_le (by simp)) hΦ hW.isMIntegralCurve_flow hK (fun y _ ↦ hg y) hY hfin
    hO (fun x hx ↦ by
      filter_upwards [hYX' x hx.2, (hO.preimage continuous_subtypeVal).mem_nhds hx.1]
        with y hy hyO
      rw [hy, hXX' y hyO])
    (fun q hq ↦ (hcrit q hq).2 (hW.mem_stableSet_self (hcrit q hq).1))
    (fun q hq ↦ (hcrit q hq).2) hmaps
  refine ⟨max T₀ 0, fun T hT ↦ ?_⟩
  have hT0 : 0 ≤ T := (le_max_right _ _).trans hT
  have himage : flowOf X' (-T) '' K = Φ (-T) '' K :=
    image_congr fun x hx ↦ (hflow T hT0 x hx).2
  refine ⟨fun x hx ↦ (hflow T hT0 x hx).1, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · rw [(hflow T hT0 x hx).2]
    exact hmaps T hT0 hx
  · rw [(hflow T hT0 x hx).2]
    exact hT₀ T ((le_max_left _ _).trans hT) hx
  -- Step 4: the set is a continuous image of the compact set `K`.
  rw [himage]
  exact ((hK.image (Φ.continuous_toFun _)).image
    continuous_subtypeVal).image (hW.flow.continuous_toFun _)

/-- **A conjugation of one Liouville structure onto another.** Let `σ` be a smooth two-form and
`X` a field on `M`, and `σ'` a smooth two-form and `X'` a field on an open set `W` of `M`. A map
`h : R → W` on an open set `R` of `M` conjugates `(σ, X)` onto `(σ', X')` if it is a smooth local
diffeomorphism and an open embedding, it pulls `σ'` back to the restriction of `σ` to `R`, and
`dh (X y) = X' (h y)` at each `y ∈ R`. -/
structure IsLiouvilleConjugation (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) {W : Opens M} (σ' : SmoothTwoForm 𝓘(ℝ, E) W)
    (X' : (x : W) → TangentSpace 𝓘(ℝ, E) x) {R : Opens M} (h : R → W) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ h
  isOpenEmbedding : Topology.IsOpenEmbedding h
  mpullback_eq : mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) h σ'.val =
    mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : R → M) σ.val
  mfderiv_apply (y : R) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h y (X y) = X' (h y)

/-- **A conjugation of Liouville structures by their flows.** Let `σ` and `X` be on `M`, `φ` a
flow on `M`, `σ'` and `X'` on an open set `W` of `M`, `g : W → ℝ`, `c₀` and `T` reals and `O` a
set of `M`. A map `h : R → W` on an open set `R` of `M` is such a conjugation if
* it conjugates `(σ, X)` onto `(σ', X')`, in the sense of `IsLiouvilleConjugation`;
* each `y ∈ M` whose orbit under `φ` stays in `O ∩ W` between the times `-T` and `0` lies in `R`,
  and `h y = y`;
* `{g ≤ c₀}` lies in the range of `h`;
* for each `c ≤ c₀`, the sublevel `{y ∈ R | g (h y) ≤ c}` is compact, and its image in `M` is
  `φ_T '' (φ'_{-T} '' {g ≤ c})`, where `φ'` is the maximal flow of `X'`. -/
structure IsFlowConjugation (σ : SmoothTwoForm 𝓘(ℝ, E) M) (X : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (φ : Flow ℝ M) {W : Opens M} (σ' : SmoothTwoForm 𝓘(ℝ, E) W)
    (X' : (x : W) → TangentSpace 𝓘(ℝ, E) x) (g : W → ℝ) (c₀ : ℝ) (O : Set M) (T : ℝ)
    {R : Opens M} (h : R → W) : Prop extends IsLiouvilleConjugation σ X σ' X' h where
  exists_mem_of_mapsTo (y : M) : MapsTo (fun s ↦ φ s y) (uIcc (-T) 0) (O ∩ W) →
    ∃ hy : y ∈ R, (h ⟨y, hy⟩ : M) = y
  subset_range : {x | g x ≤ c₀} ⊆ range h
  isCompact_sublevel (c : ℝ) : c ≤ c₀ → IsCompact {y : R | g (h y) ≤ c}
  image_val_sublevel (c : ℝ) : c ≤ c₀ → Subtype.val '' {y : R | g (h y) ≤ c} =
    φ T '' (Subtype.val '' (flowOf X' (-T) '' {x | g x ≤ c}))

/-- **Conjugating two Liouville structures by their flows.** Let `(σ, X, f)` be a Weinstein
structure on `M`, with flow `φ`, and `X'` a smooth Liouville field of a smooth two-form `σ'` on an
open set `W`, with maximal flow `φ'`, gradient-like for a differentiable `g : W → ℝ` at each point
of `K = {g ≤ c₀}`, with `K` compact. Let `O` be an open set of `M` with `σ' = σ` and `X' = X` over
`O`, such that each critical point `q` of `g` in `K` is a critical point of `f` with stable set
`φ.stableSet q ⊆ O`. Let `Φ` be a flow on `W` whose orbits are integral curves of a field `Y`
equal to `X'` near each point of `K`.

Then for every `T` large enough there are an open set `R` of `M` and a map `h : R → W` that
form a conjugation of `(σ, X)` onto `(σ', X')` by the flows, for `φ`, `g`, `c₀`, `O` and `T`,
in the sense of `IsFlowConjugation`.

The map is `h = φ'_T ∘ φ_{-T}` (`conjugationMap`) on `R = conjugationDomain X X' O T`. -/
theorem IsWeinsteinStructure.exists_conjugation (hW : IsWeinsteinStructure σ X f)
    {W : Opens M} {σ' : SmoothTwoForm 𝓘(ℝ, E) W} {X' : (x : W) → TangentSpace 𝓘(ℝ, E) x}
    {g : W → ℝ}
    (hX' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞)
      (fun x ↦ (⟨x, X' x⟩ : TangentBundle 𝓘(ℝ, E) W)))
    (hX'σ' : IsLiouvilleVectorField σ'.val X') (hg : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) g) {c₀ : ℝ}
    (hgX' : ∀ x ∈ {x | g x ≤ c₀}, IsGradientLikeAt g X' x)
    (hK : IsCompact {x | g x ≤ c₀}) {O : Set M} (hO : IsOpen O)
    (hσσ' : ∀ x : W, (x : M) ∈ O → σ'.val x = σ.val x)
    (hXX' : ∀ x : W, (x : M) ∈ O → X' x = X x)
    (hcrit : ∀ q ∈ criticalPoints 𝓘(ℝ, E) g ∩ {x | g x ≤ c₀},
      (q : M) ∈ criticalPoints 𝓘(ℝ, E) f ∧ hW.flow.stableSet q ⊆ O) {Φ : Flow ℝ W}
    {Y : (x : W) → TangentSpace 𝓘(ℝ, E) x} (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) Y)
    (hYX' : ∀ x ∈ {x | g x ≤ c₀}, Y =ᶠ[𝓝 x] X') :
    ∃ T₀, ∀ T, T₀ ≤ T → ∃ (R : Opens M) (h : R → W),
      IsFlowConjugation σ X hW.flow σ' X' g c₀ O T h := by
  have hX1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun z ↦ (⟨z, X z⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    hW.contMDiff_field.of_le (by simp)
  have hX'1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun x ↦ (⟨x, X' x⟩ : TangentBundle 𝓘(ℝ, E) W)) :=
    hX'.of_le (by simp)
  have hdomX := hW.isCompleteVectorField.mem_flowDomain
  obtain ⟨T₀, hT₀⟩ := hW.exists_forall_ge_mapsTo_flowOf_neg hX'1 hg hgX' hK hO hXX' hcrit hΦ hYX'
  refine ⟨T₀, fun T hT ↦ ?_⟩
  obtain ⟨hdom, -, hKO, hcpt⟩ := hT₀ T hT
  let R : Opens M := ⟨conjugationDomain X X' O T, isOpen_conjugationDomain hX1 hX'1 hO⟩
  -- `R` is the domain itself, as an open set.
  have hUR : (R : Set M) = conjugationDomain X X' O T := rfl
  have hU : ∀ x : R, flowOf X (-T) x ∈ W := fun x ↦
    flowOf_neg_mem_of_mem_conjugationDomain x.property
  have hh : Topology.IsOpenEmbedding (conjugationMap X X' T R hU) :=
    isOpenEmbedding_conjugationMap hX1 hX'1 hUR.subset
  -- The sublevels of `g ∘ h` are the images of those of `g` under `φ_T ∘ φ'_{-T}`.
  have himage (c : ℝ) (hc : c ≤ c₀) :
      Subtype.val '' (conjugationMap X X' T R hU ⁻¹' {x | g x ≤ c}) =
        hW.flow T '' (Subtype.val '' (flowOf X' (-T) '' {x | g x ≤ c})) := by
    rw [← hW.flowOf_eq_flow]
    exact image_val_preimage_conjugationMap hX1 hX'1 hUR (fun x hx ↦ hdom x (hx.trans hc))
      (fun x hx ↦ hKO (hx.trans hc)) fun _ _ ↦ hdomX _ _
  have hcpt₀ : IsCompact (conjugationMap X X' T R hU ⁻¹' {x | g x ≤ c₀}) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, himage c₀ le_rfl]
    exact hcpt
  have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) (⊤ : ℕ∞) (conjugationMap X X' T R hU) :=
    contMDiff_conjugationMap le_top hW.contMDiff_field hX' hUR.subset
  -- Its differentials are bijective, so it is a local diffeomorphism.
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (conjugationMap X X' T R hU) :=
    fun y ↦ isLocalDiffeomorphAt_of_bijective_mfderiv hsm.contMDiffOn isOpen_univ (Set.mem_univ y)
      BoundarylessManifold.isInteriorPoint (by simp)
      (bijective_mfderiv_conjugationMap (hU := hU) hX1 hX'1 y.property.1 y.property.2.2.2)
  refine ⟨R, conjugationMap X X' T R hU, ⟨⟨hloc, hh,
    mpullback_conjugationMap_of_isLiouvilleVectorField hX1 hX'1 σ.mdifferentiable
      σ'.mdifferentiable hW.isLiouvilleVectorField hX'σ' hUR.subset hσσ',
    fun y ↦ mfderiv_conjugationMap_apply_self hX1 hX'1 hXX' y.property⟩, fun y hy ↦ ?_,
    fun x hx ↦ ?_, fun c hc ↦ ?_, himage⟩⟩
  · rw [← hW.flowOf_eq_flow] at hy
    have hyR : y ∈ R := mem_conjugationDomain_of_mapsTo hX1 hX'1 hO hXX' (hdomX _ _) hy
    exact ⟨hyR, coe_conjugationMap_of_mapsTo (x := ⟨y, hyR⟩) hX1 hX'1 hO hXX' (hdomX _ _) hy⟩
  · have hyR : flowOf X T ((flowOf X' (-T) x : W) : M) ∈ R :=
      flowOf_flowOf_neg_mem_conjugationDomain hX1 hX'1 (hdom x hx) (hKO hx) (hdomX _ _)
    exact ⟨⟨_, hyR⟩, conjugationMap_flowOf_flowOf_neg hX1 hX'1 (hdom x hx) (hdomX _ _) hyR⟩
  · -- A closed subset of the compact sublevel at `c₀`.
    exact hcpt₀.of_isClosed_subset
      (isClosed_le (hg.continuous.comp hh.continuous) continuous_const) fun y hy ↦ hy.trans hc

end SymplecticGeometry

end
