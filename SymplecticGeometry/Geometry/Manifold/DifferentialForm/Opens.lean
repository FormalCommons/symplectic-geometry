/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
public import TauCeti.Geometry.Manifold.TwoForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.PartialDiffeomorph
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.Basic
public import SymplecticGeometry.Geometry.Manifold.Diffeomorph.NestedOpens
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Injective
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.Topology.Sets.Opens.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.DifferentialForm.Cutoff
import TauCeti.Topology.Algebra.Support
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.ExtDeriv
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Section.Opens

/-!
# Differential forms restricted to open subsets

For an open subset `U` of a manifold `M`, a rough form on `M` restricts to `U` by pullback along
`Subtype.val : U → M`. Tau Ceti's file of the same name treats restriction along
`TopologicalSpace.Opens.inclusion` between two open subsets, and pull-backs along
`PartialDiffeomorph.liftOpens`; this file gives the counterparts for restriction from `M` itself,
and the pull-back of restricted forms along a partial diffeomorphism of open subsets.

## Restriction along `Subtype.val`

* A form on `U` extends by zero to a form on `M` (`TauCeti.RoughForm.extendByZeroOfOpens`)
  whose restriction to `U` is the form, so every form on `U` is the restriction of a form on `M`
  (`TauCeti.mpullback_subtypeVal_surjective`). Its restriction to any open subset `W` is Tau
  Ceti's `TauCeti.RoughForm.extendByZero W` of the form
  (`TauCeti.RoughForm.mpullback_subtypeVal_extendByZeroOfOpens_eq_extendByZero`). It commutes
  with multiplication by a function on `M` (`TauCeti.RoughForm.extendByZeroOfOpens_fun_smul`), is
  supported in the image of the support of a compactly supported form on a Hausdorff manifold
  (`TauCeti.RoughForm.tsupport_extendByZeroOfOpens_subset`), and has the exterior derivative of
  the form at the points of `U` (`TauCeti.RoughForm.mextDeriv_extendByZeroOfOpens_coe`), hence
  everywhere if it vanishes near every point outside `U`
  (`TauCeti.RoughForm.mextDeriv_extendByZeroOfOpens`). Its product with a `C^n` function whose
  support lies in `U` is `C^n` when the form is
  (`TauCeti.IsSmoothForm.fun_smul_extendByZeroOfOpens`).
* Restricting to an open subset `W` and then to an open subset `V ≤ W` is restricting to `V`
  (Tau Ceti's `TauCeti.mpullback_inclusion_mpullback_subtype_val`, and
  `TauCeti.SmoothForm.mpullback_inclusion_mpullback_subtypeVal` for smooth forms). So a primitive
  on `W` of the restriction of a smooth form restricts to a primitive on `V` of its restriction
  (`TauCeti.SmoothForm.mextDeriv_mpullback_inclusion_eq`).
* A closed smooth form on `U` agrees, on a set whose closure lies in `U`, with a smooth form on
  `M` that is closed there (`TauCeti.exists_isSmoothForm_eq_on_of_closure_subset`): extend the
  form to `M` arbitrarily and cut it off with Tau Ceti's
  `TauCeti.RoughForm.exists_isSmoothForm_eventuallyEq_nhdsSet`.
* Let `W` be an open set with `W ∪ U = univ`. A smooth form on `M` and a smooth form on `U` that
  agree on `U ∩ W` glue to a smooth form on `M`, equal to the first on `W`, whose restriction to
  `U` is the second (`TauCeti.SmoothForm.exists_forall_eq_and_mpullback_subtypeVal_eq`).
* At a point of `U`, a form and its restriction have the same regularity
  (`TauCeti.contMDiffAt_mpullback_subtypeVal_iff`), since `Subtype.val` is a local
  diffeomorphism.
* A form that is `C^n` on `U` restricts to a `C^n` form on `U`
  (`TauCeti.isSmoothForm_mpullback_subtypeVal_of_contMDiffOn`).
* The product `f • μ` of a form `μ` whose restriction to `U` is `C^n` with a `C^n` function `f`
  whose support lies in `U` is a `C^n` form on `M`
  (`TauCeti.isSmoothForm_fun_smul_of_mpullback_subtypeVal`). For such `f` and `μ` and a smooth
  form `ν` on `M`, the blend `f • μ + (1 - f) • ν` is the smooth form
  `TauCeti.SmoothForm.blend f hf hfW μ hμ ν`.
* For a form `γ` and a vector field `Z` that are both `C^n` on `U`, the restriction of `ι_Z γ`
  to `U` is a `C^n` form (`TauCeti.isSmoothForm_mpullback_subtypeVal_interior`), although
  `ι_Z γ` need not be smooth on all of `M`. For a smooth form `γ`, this restriction is the smooth
  form `TauCeti.SmoothForm.restrictInterior γ Z hZ`.
* At a point of `U`, the restriction of a two-form takes the values of the form itself
  (`TauCeti.SmoothForm.eval₂_mpullback_subtypeVal`;
  `TauCeti.SmoothForm.eval₂_mpullback_subtypeVal_tangentSpaceOpenEquiv_symm` for vectors of `M`
  carried to `U` by `Manifold.tangentSpaceOpenEquiv`;
  `TauCeti.SmoothForm.eval₂_mpullback_subtypeVal_mpullback` on the restriction of a vector field).
* A function `g` on `U` with `σ (X' - X, ·) = dg` on an open subset `W` of `U`, for a two-form
  `σ` and a vector field `X` on `M` restricted to `U` and a vector field `X'` on `U`, extends to
  a function `K` on `M` with `σ (X' - X, ·) = dK` on the image of `W`
  (`TauCeti.SmoothForm.exists_comp_subtypeVal_eq_and_eval₂_sub_eq_mvfderiv`).
* A smooth map `ψ` between open subsets that pulls the restriction of a two-form `σ'` back to the
  restriction of a two-form `σ` preserves the forms on tangent vectors at each point
  (`TauCeti.SmoothForm.eval₂_mfderiv_eq_of_mpullback_subtypeVal_eq`). The same holds for a smooth
  map `ψ : U → M'` that pulls `σ'` itself back to the restriction of `σ`
  (`TauCeti.SmoothForm.eval₂_mfderiv_eq_of_mpullback_eq_mpullback_subtypeVal`).
* Two forms on `M` agree at a point of `U` if their restrictions to `U`, pulled back to `M'`
  along the inverse of a diffeomorphism `Φ` from `U` onto `M'`, agree at its image
  (`TauCeti.SmoothForm.apply_eq_of_mpullback_symm_mpullback_subtypeVal_apply_eq`).
* If `G ∘ φ` agrees near `y` with a map `Φ` into `U` read in `M`, then a form on `U`, evaluated at
  `G (φ y)` on vectors pushed forward by the differentials of `φ` and of `G`, is the pull-back of
  the form along `Φ` (`TauCeti.apply_mfderiv_mfderiv_eq_mpullback_apply_of_eventuallyEq`), by the
  chain rule and Tau Ceti's `TauCeti.Manifold.mfderiv_subtype_val_apply`.
* For an injective local diffeomorphism `f`, pulling the restriction of a smooth form to the image
  of `f` back along Tau Ceti's `IsLocalDiffeomorph.diffeomorphOfInjective` is pulling the form
  back along `f` (`TauCeti.SmoothForm.mpullback_diffeomorphOfInjective_mpullback_subtypeVal`).
* For an open subset `V` of an open subset `W` of `M`, a smooth form on `V` moves to the image
  of `V` in `M` by pullback along the inverse of `TopologicalSpace.Opens.diffeomorphImageVal V`.
  If its exterior derivative is the restriction of a form `η` on `W`, that of the moved form is
  the restriction of `η` to the image
  (`TauCeti.SmoothForm.mextDeriv_mpullback_diffeomorphImageVal_symm_eq`).
* Restriction commutes with the exterior derivative, with no regularity assumption
  (`TauCeti.mpullback_subtypeVal_mextDeriv`), since near every point of `U` the coordinate
  expressions of a form and of its restriction agree
  (`TauCeti.RoughForm.inChartAt_mpullback_subtypeVal_eventuallyEq`).

The proofs of the last item adapt those of Tau Ceti's `TauCeti.mpullback_inclusion_mextDeriv` and
`TauCeti.RoughForm.inChartAt_mpullback_inclusion_eventuallyEq`, with Tau Ceti's
`TopologicalSpace.Opens.coe_extChartAt_symm_apply` for the agreement of the inverse charts. The
proof of `TauCeti.RoughForm.mextDeriv_extendByZeroOfOpens` adapts that of Tau Ceti's
`TauCeti.RoughForm.mextDeriv_extendByZero` to extension along `Subtype.val`.

## Pull-back along a partial diffeomorphism of open subsets

Let `Φ` be a partial diffeomorphism from an open subset `U` of `M` to an open subset `V` of `M'`.
Tau Ceti reads `Φ` in the ambient manifolds as `PartialDiffeomorph.liftOpens`, and a partial
diffeomorphism as a diffeomorphism between its source and its target as
`PartialDiffeomorph.toDiffeomorphSourceTarget`. Composing the two gives a diffeomorphism `φ`
between open subsets of `M` and `M'`.

An identity `Φ^* (σ|_V) = τ|_U` between forms, known at the points of the source of `Φ`, becomes
the identity `φ^* (σ|_{target}) = τ|_{source}` between the smooth forms restricted to the source
and the target of `φ` (`PartialDiffeomorph.mpullback_toDiffeomorphSourceTarget_liftOpens`). This
is how a construction carried out on an open submanifold, such as a Moser flow defined only on
part of a tube, gives a diffeomorphism of open subsets of the ambient manifold that pulls one form
back to another.

For a partial diffeomorphism `Φ` from `M` to `M'` itself, read as a diffeomorphism between its
source and its target, the same holds with no lift: this is one direction of Tau Ceti's
`TauCeti.SmoothForm.mpullback_toDiffeomorphSourceTarget_eq_iff`. The version with a lift is the
case `Φ.liftOpens` of it, with Tau Ceti's `TauCeti.mpullback_liftOpens_apply_coe` to read the
pull-back along the lift. The tubular neighbourhood theorem
`TauCeti.SmoothEmbedding.exists_symplectomorphism_opens_mfderiv_eq` uses that version.

A partial diffeomorphism `Φ` from `X` to `M'` can also be read on another manifold `Y`, through an
injective local diffeomorphism `e : X → Y`: the partial diffeomorphism `e` defines on `X` has an
inverse, and composing `Φ` with it gives a diffeomorphism from an open subset of `Y` onto an open
subset of `M'` that sends `e x` to `Φ x`. If `Φ` pulls `σ` back to `e^* τ` on its source, this
diffeomorphism pulls the restriction of `σ` back to the restriction of `τ`
(`PartialDiffeomorph.exists_diffeomorph_opens_mpullback_eq`), by
`PartialDiffeomorph.mpullback_symm_mpullback_apply`. The Legendrian neighbourhood theorem uses it
with `e (w, z) = (w, z)`, from a product with an open subset to the product with the whole
manifold.

A form `α` on `M` can be pushed forward along a partial diffeomorphism `Φ` from `M` to `M'`
and glued with a form `η` on `M'` off a closed set `C` inside the target, provided `α` agrees
with `Φ^* η` at the points of the source that `Φ` sends off `C`: the result is a form `β` on `M'`
with `Φ^* β = α` on the source and `β = η` off `C`
(`PartialDiffeomorph.exists_smoothForm_mpullback_eq_and_eq_of_notMem`). It is built with
`TauCeti.SmoothForm.exists_forall_eq_and_mpullback_subtypeVal_eq`, on the cover of `M'` by the
complement of `C` and the target. For `η = 0` this extends the push-forward by zero, and if
`d α = Φ^* τ` on the source for a form `τ` vanishing off `C`, then `d β = τ`
(`PartialDiffeomorph.exists_smoothForm_mpullback_eq_and_mextDeriv_eq`). The symplectic blowup
uses both, to build its forms and their primitives from those of the model.

For an injective local diffeomorphism `f : M → M'` into a Hausdorff manifold, the first of these,
applied to `IsLocalDiffeomorph.partialDiffeomorphOfInjective` with `η = 0`, pushes a
smooth form vanishing off a compact set `K` forward to a smooth form on `M'` vanishing off
`f '' K` (`IsLocalDiffeomorph.exists_smoothForm_mpullback_eq_of_injective`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Chapter 14.
-/

public section

open Set Filter TopologicalSpace Bundle
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- The extension by zero of a rough form on an open subset `U` to `M`: it agrees with the form at
the points of `U` and vanishes at the others. It is Tau Ceti's `TauCeti.extendSectionByZero` at the
type of rough forms, whose fibres over `U` and over `M` agree only after unfolding the bundle of
forms and `TangentSpace`, so the family of fibres is given. Tau Ceti's
`TauCeti.RoughForm.extendByZero` extends to another open subset of `M` instead. -/
noncomputable def RoughForm.extendByZeroOfOpens {U : Opens M} (ξ : RoughForm I U F k) :
    RoughForm I M F k :=
  extendSectionByZero (V := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] F) ξ

namespace RoughForm

/-- The extension by zero of a form on `U` to `M` agrees with the form at the points of `U`. -/
theorem extendByZeroOfOpens_apply_of_mem {U : Opens M} (ξ : RoughForm I U F k) {x : M}
    (hx : x ∈ U) : extendByZeroOfOpens ξ x = ξ ⟨x, hx⟩ :=
  extendSectionByZero_of_mem (V := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] F) ξ hx

/-- At a point `x` of `U`, the extension by zero of a form `ξ` on `U` to `M` takes the value
`ξ x`. -/
@[simp]
theorem extendByZeroOfOpens_coe {U : Opens M} (ξ : RoughForm I U F k) (x : U) :
    extendByZeroOfOpens ξ (x : M) = ξ x :=
  extendSectionByZero_apply_coe (V := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] F) ξ x

/-- The extension by zero of a form on `U` to `M` vanishes outside `U`. -/
theorem extendByZeroOfOpens_apply_of_notMem {U : Opens M} (ξ : RoughForm I U F k) {x : M}
    (hx : x ∉ U) : extendByZeroOfOpens ξ x = 0 :=
  extendSectionByZero_of_notMem (V := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] F) ξ hx

/-- Restricting to `U` the extension by zero of a form on `U` gives back the form. -/
@[simp]
theorem mpullback_subtypeVal_extendByZeroOfOpens {U : Opens M} (ξ : RoughForm I U F k) :
    mpullback I I (Subtype.val : U → M) (extendByZeroOfOpens ξ) = ξ := by
  funext x
  rw [mpullback_subtype_val_apply, extendByZeroOfOpens_apply_of_mem ξ x.property]

/-- Restricting to an open subset `W` the extension by zero of a form on `U` to `M` is Tau Ceti's
extension by zero of the form from `U` to `W`. -/
theorem mpullback_subtypeVal_extendByZeroOfOpens_eq_extendByZero {U : Opens M} (W : Opens M)
    (ξ : RoughForm I U F k) :
    mpullback I I (Subtype.val : W → M) (extendByZeroOfOpens ξ) = extendByZero W ξ := by
  funext x
  rw [mpullback_subtype_val_apply]
  by_cases hx : (x : M) ∈ U
  · exact (extendByZeroOfOpens_apply_of_mem ξ hx).trans (extendByZero_apply_of_mem ξ hx).symm
  · exact (extendByZeroOfOpens_apply_of_notMem ξ hx).trans
      (extendByZero_apply_of_notMem ξ hx).symm

/-- The extension by zero to `M` of the product of a form on `U` with the restriction of a
function on `M` is the product of the function with the extension by zero of the form. -/
theorem extendByZeroOfOpens_fun_smul {U : Opens M} (f : M → ℝ) (ξ : RoughForm I U F k) :
    extendByZeroOfOpens (fun y : U ↦ f y • ξ y) = fun x ↦ f x • extendByZeroOfOpens ξ x := by
  funext x
  by_cases hx : x ∈ U
  · rw [extendByZeroOfOpens_apply_of_mem _ hx, extendByZeroOfOpens_apply_of_mem ξ hx]
    rfl
  · rw [extendByZeroOfOpens_apply_of_notMem _ hx, extendByZeroOfOpens_apply_of_notMem ξ hx,
      smul_zero]

/-- On a Hausdorff manifold, the extension by zero to `M` of a compactly supported form on an
open subset `U` is supported in the image of the support of the form. -/
theorem tsupport_extendByZeroOfOpens_subset [T2Space M] {U : Opens M} {ξ : RoughForm I U F k}
    (hξ : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) ξ)) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) (extendByZeroOfOpens ξ) ⊆
      Subtype.val '' _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) ξ := by
  refine (IsClosed.tsupport_subset_iff (hξ.image continuous_subtypeVal).isClosed).2
    (fun x hx ↦ ?_)
  by_cases hU : x ∈ U
  · rw [extendByZeroOfOpens_apply_of_mem ξ hU]
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hx ⟨_, h, rfl⟩
  · exact extendByZeroOfOpens_apply_of_notMem ξ hU

end RoughForm

/-- Every form on an open subset `U` of `M` is the restriction to `U` of a form on `M`. -/
theorem mpullback_subtypeVal_surjective (U : Opens M) :
    Function.Surjective (mpullback (F := F) (k := k) I I (Subtype.val : U → M)) :=
  fun ξ ↦
    ⟨RoughForm.extendByZeroOfOpens ξ, RoughForm.mpullback_subtypeVal_extendByZeroOfOpens ξ⟩

/-- At a point of an open subset `U`, a form on `M` is `C^n` exactly when its restriction to `U`
is. -/
theorem contMDiffAt_mpullback_subtypeVal_iff [IsManifold I 1 M] {U : Opens M}
    {n : WithTop ℕ∞} (γ : RoughForm I M F k) (x : U) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y
          (mpullback I I (Subtype.val : U → M) γ y)) x ↔
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (γ y)) (x : M) :=
  (isLocalDiffeomorph_subtype_val (n := ω) x).contMDiffAt_mpullback_form_iff (by simp)

variable [IsManifold I 1 M]

/-- Restricting a smooth form on `M` to an open subset `W`, and then to an open subset `V ≤ W`,
is restricting it to `V`. -/
@[simp]
theorem SmoothForm.mpullback_inclusion_mpullback_subtypeVal {V W : Opens M} (h : V ≤ W)
    (σ : SmoothForm I M F k) :
    SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h)
        (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal σ) =
      SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtypeVal σ :=
  (SmoothForm.mpullback_eq_iff _).2 <| by
    simp only [SmoothForm.coe_mpullback, TauCeti.mpullback_inclusion_mpullback_subtype_val]

/-- Let `V ≤ W` be open subsets of `M`. If `β` is a primitive on `W` of the restriction of a
smooth form `η` on `M`, then the restriction of `β` to `V` is a primitive on `V` of the
restriction of `η`. -/
theorem SmoothForm.mextDeriv_mpullback_inclusion_eq {V W : Opens M} (h : V ≤ W)
    {η : SmoothForm I M F (k + 1)} {β : SmoothForm I W F k}
    (hβ : mextDeriv β.val =
      (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal η).val) :
    mextDeriv (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) β).val =
      (SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtypeVal η).val := by
  rw [SmoothForm.coe_mpullback, ← mpullback_inclusion_mextDeriv, hβ,
    ← SmoothForm.coe_mpullback _ (contMDiff_inclusion h),
    SmoothForm.mpullback_inclusion_mpullback_subtypeVal]

/-- A form on `M` that is `C^n` on an open subset `U` restricts to a `C^n` form on `U`. -/
theorem isSmoothForm_mpullback_subtypeVal_of_contMDiffOn {U : Opens M} {n : WithTop ℕ∞}
    {γ : RoughForm I M F k}
    (hγ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (γ y)) U) :
    IsSmoothForm I n (mpullback I I (Subtype.val : U → M) γ) :=
  (isSmoothForm_def n _).mpr fun x ↦ (contMDiffAt_mpullback_subtypeVal_iff _ x).2
    (hγ.contMDiffAt (U.isOpen.mem_nhds x.property))

/-- Let `W` be an open set of `M`, `μ` a form on `M` whose restriction to `W` is `C^n`, and `f` a
`C^n` function whose topological support lies in `W`. Then `f • μ` is a `C^n` form on `M`. -/
theorem isSmoothForm_fun_smul_of_mpullback_subtypeVal {n : WithTop ℕ∞} {W : Opens M}
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) n f) (hfW : tsupport f ⊆ W) {μ : RoughForm I M F k}
    (hμ : IsSmoothForm I n (mpullback I I (Subtype.val : W → M) μ)) :
    IsSmoothForm I n (fun x ↦ f x • μ x) := by
  rw [isSmoothForm_def]
  exact ContMDiffOn.smul_section_of_tsupport hf.contMDiffOn W.isOpen hfW fun x hx ↦
    ((contMDiffAt_mpullback_subtypeVal_iff μ ⟨x, hx⟩).1 (hμ.contMDiff _)).contMDiffWithinAt

/-- **Blending two forms by a cut-off.** Let `W` be an open set of `M`, `f` a smooth function
whose topological support lies in `W`, `μ` a form on `M` whose restriction to `W` is smooth, and
`ν` a smooth form on `M`. This is the smooth form `f • μ + (1 - f) • ν` on `M`. It is `μ` at the
points where `f = 1` and `ν` at those where `f = 0`. -/
noncomputable def SmoothForm.blend {W : Opens M} (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hfW : tsupport f ⊆ W) (μ : RoughForm I M F k)
    (hμ : IsSmoothForm I ∞ (TauCeti.mpullback I I (Subtype.val : W → M) μ))
    (ν : SmoothForm I M F k) :
    SmoothForm I M F k :=
  ⟨fun x ↦ f x • μ x + (1 - f x) • ν.val x,
    ((isSmoothForm_fun_smul_of_mpullback_subtypeVal hf hfW hμ).add
      (ν.isSmoothForm.fun_smul ((contMDiff_const (c := (1 : ℝ))).sub hf))).mem_smoothBundleForms⟩

@[simp]
theorem SmoothForm.blend_apply {W : Opens M} (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hfW : tsupport f ⊆ W) (μ : RoughForm I M F k)
    (hμ : IsSmoothForm I ∞ (TauCeti.mpullback I I (Subtype.val : W → M) μ))
    (ν : SmoothForm I M F k) (x : M) :
    (SmoothForm.blend f hf hfW μ hμ ν).val x = f x • μ x + (1 - f x) • ν.val x :=
  (rfl)

/-- As a form, the blend of `μ` and `ν` by `f` is `f • μ + (1 - f) • ν`. -/
theorem SmoothForm.coe_blend {W : Opens M} (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hfW : tsupport f ⊆ W) (μ : RoughForm I M F k)
    (hμ : IsSmoothForm I ∞ (TauCeti.mpullback I I (Subtype.val : W → M) μ))
    (ν : SmoothForm I M F k) :
    (SmoothForm.blend f hf hfW μ hμ ν : RoughForm I M F k) = f • μ + (1 - f) • ν.val :=
  (rfl)

/-- At a point where the cut-off is `1`, the blend of `μ` and `ν` is `μ`. -/
theorem SmoothForm.blend_apply_of_eq_one {W : Opens M} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfW : tsupport f ⊆ W) {μ : RoughForm I M F k}
    (hμ : IsSmoothForm I ∞ (TauCeti.mpullback I I (Subtype.val : W → M) μ))
    (ν : SmoothForm I M F k) {x : M} (hx : f x = 1) :
    (SmoothForm.blend f hf hfW μ hμ ν).val x = μ x := by
  simp [hx]

/-- At a point where the cut-off is `0`, the blend of `μ` and `ν` is `ν`. -/
theorem SmoothForm.blend_apply_of_eq_zero {W : Opens M} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfW : tsupport f ⊆ W) {μ : RoughForm I M F k}
    (hμ : IsSmoothForm I ∞ (TauCeti.mpullback I I (Subtype.val : W → M) μ))
    (ν : SmoothForm I M F k) {x : M} (hx : f x = 0) :
    (SmoothForm.blend f hf hfW μ hμ ν).val x = ν.val x := by
  simp [hx]

/-- Let `ξ` be a `C^n` form on an open subset `U` of `M` and `f` a `C^n` function on `M` whose
topological support lies in `U`. Then the product of `f` with the extension by zero of `ξ` to `M`
is a `C^n` form on `M`. -/
theorem IsSmoothForm.fun_smul_extendByZeroOfOpens {n : WithTop ℕ∞} {U : Opens M}
    {ξ : RoughForm I U F k} (hξ : IsSmoothForm I n ξ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) n f)
    (hfU : tsupport f ⊆ U) :
    IsSmoothForm I n (fun x ↦ f x • RoughForm.extendByZeroOfOpens ξ x) :=
  isSmoothForm_fun_smul_of_mpullback_subtypeVal hf hfU
    (by rw [RoughForm.mpullback_subtypeVal_extendByZeroOfOpens]; exact hξ)

/-- **Gluing a form on an open subset with a global form.** Let `M` be covered by an open set `W`
and an open subset `V`. A smooth form `η` on `M` and a smooth form `σ` on `V` that agree at the
points of `V ∩ W` glue to a smooth form on `M` that is `η` at the points of `W` and whose
restriction to `V` is `σ`. -/
theorem SmoothForm.exists_forall_eq_and_mpullback_subtypeVal_eq {V : Opens M} {W : Set M}
    (hW : IsOpen W) (hWV : W ∪ V = univ) (η : SmoothForm I M F k) (σ : SmoothForm I V F k)
    (h : ∀ x : V, (x : M) ∈ W → σ.val x = η.val x) :
    ∃ τ : SmoothForm I M F k, (∀ x ∈ W, τ.val x = η.val x) ∧
      SmoothForm.mpullback Subtype.val contMDiff_subtypeVal τ = σ := by
  classical
  let γ : RoughForm I M F k := fun y ↦ if hy : y ∈ V then σ.val ⟨y, hy⟩ else η.val y
  have hγW : ∀ y ∈ W, γ y = η.val y := fun y hyW ↦ by
    by_cases hy : y ∈ V
    · exact (dite_eq_left hy).trans (h ⟨y, hy⟩ hyW)
    · exact dite_eq_right hy
  have hγV : TauCeti.mpullback I I (Subtype.val : V → M) γ = σ.val :=
    funext fun x ↦ (mpullback_subtype_val_apply γ x).trans (dite_eq_left x.property)
  have hγ : IsSmoothForm I ∞ γ := by
    refine (isSmoothForm_def _ _).2 fun y ↦ ?_
    by_cases hy : y ∈ V
    · exact (contMDiffAt_mpullback_subtypeVal_iff γ ⟨y, hy⟩).1 (hγV ▸ σ.contMDiff ⟨y, hy⟩)
    · have hyW : y ∈ W := (hWV.symm.subset (mem_univ y)).resolve_right hy
      refine (η.contMDiff y).congr_of_eventuallyEq ?_
      filter_upwards [hW.mem_nhds hyW] with z hz
      rw [hγW z hz]
  exact ⟨⟨γ, hγ.mem_smoothBundleForms⟩, hγW, (SmoothForm.mpullback_eq_iff _).2 hγV⟩

/-- Let `γ` be a form and `Z` a vector field on `M`, both `C^n` on an open subset `U`. Then the
restriction to `U` of the interior product `ι_Z γ` is a `C^n` form on `U`. -/
theorem isSmoothForm_mpullback_subtypeVal_interior {U : Opens M} {n : WithTop ℕ∞}
    {γ : RoughForm I M F (k + 1)} {Z : (x : M) → TangentSpace I x}
    (hγ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F) y (γ y)) U)
    (hZ : ContMDiffOn I I.tangent n (T% Z) U) :
    IsSmoothForm I n (mpullback I I (Subtype.val : U → M) (γ.interior Z)) :=
  isSmoothForm_mpullback_subtypeVal_of_contMDiffOn fun _ hx ↦
    (RoughForm.contMDiffAt_interior (hZ.contMDiffAt (U.isOpen.mem_nhds hx))
      (hγ.contMDiffAt (U.isOpen.mem_nhds hx))).contMDiffWithinAt

/-- For a smooth `(k + 1)`-form `γ` on `M` and a vector field `Z` on `M` that is smooth on an open
subset `U`, the restriction to `U` of the interior product `ι_Z γ`, as a smooth `k`-form on `U`.
The field `Z` need not be smooth outside `U`. -/
noncomputable def SmoothForm.restrictInterior (γ : SmoothForm I M F (k + 1))
    (Z : (x : M) → TangentSpace I x) {U : Opens M} (hZ : ContMDiffOn I I.tangent ∞ (T% Z) U) :
    SmoothForm I U F k :=
  ⟨TauCeti.mpullback (F := F) (k := k) I I (Subtype.val : U → M)
      (RoughForm.interior Z γ.val),
    (isSmoothForm_mpullback_subtypeVal_interior γ.contMDiff.contMDiffOn hZ).mem_smoothBundleForms⟩

@[simp]
theorem SmoothForm.coe_restrictInterior (γ : SmoothForm I M F (k + 1))
    (Z : (x : M) → TangentSpace I x) {U : Opens M} (hZ : ContMDiffOn I I.tangent ∞ (T% Z) U) :
    (γ.restrictInterior Z hZ : RoughForm I U F k) =
      TauCeti.mpullback (F := F) (k := k) I I (Subtype.val : U → M)
        (RoughForm.interior Z γ.val) :=
  (rfl)

/-- Near the chart image of a point of an open subset `U`, the coordinate expression of the
restriction to `U` of a form on `M` agrees with that of the form itself. -/
theorem RoughForm.inChartAt_mpullback_subtypeVal_eventuallyEq {U : Opens M}
    (γ : RoughForm I M F k) (x : U) :
    (mpullback I I (Subtype.val : U → M) γ).inChartAt x =ᶠ[𝓝[range I] (extChartAt I x x)]
      γ.inChartAt (x : M) := by
  filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
  have hev : (extChartAt I (x : M)).symm =ᶠ[𝓝[range I] z] Subtype.val ∘ (extChartAt I x).symm :=
    Filter.mem_of_superset (extChartAt_target_mem_nhdsWithin_of_mem hz)
      fun w hw ↦ (U.coe_extChartAt_symm_apply x hw).symm
  have h0 : (Subtype.val ∘ (extChartAt I x).symm) z = (extChartAt I (x : M)).symm z :=
    U.coe_extChartAt_symm_apply x hz
  have hmf : mfderivWithin 𝓘(ℝ, E) I (Subtype.val ∘ (extChartAt I x).symm) (range I) z =
      mfderivWithin 𝓘(ℝ, E) I (extChartAt I (x : M)).symm (range I) z :=
    hev.symm.mfderivWithin_eq h0
  rw [inChartAt_mpullback γ _ x hz mdifferentiableAt_subtypeVal, hmf,
    ← Function.comp_apply (f := Subtype.val), h0]
  ext v
  exact (inChartAt_apply γ (x : M) z v).symm

/-- Restriction to an open subset commutes with the exterior derivative, with no regularity
assumption. -/
theorem mpullback_subtypeVal_mextDeriv {U : Opens M} (γ : RoughForm I M F k) :
    mpullback I I (Subtype.val : U → M) (mextDeriv γ) =
      mextDeriv (mpullback I I (Subtype.val : U → M) γ) := by
  funext x
  have heq := RoughForm.inChartAt_mpullback_subtypeVal_eventuallyEq γ x
  rw [mpullback_subtype_val_apply, mextDeriv_def, mextDeriv_def,
    ← Opens.extChartAt_apply U x x]
  exact (heq.extDerivWithin_eq (heq.self_of_nhdsWithin (mem_range_self _))).symm

/-- At a point of an open subset `U`, the exterior derivative of the extension by zero to `M` of a
form `ξ` on `U` is that of `ξ`, with no regularity assumption. -/
@[simp]
theorem RoughForm.mextDeriv_extendByZeroOfOpens_coe {U : Opens M} (ξ : RoughForm I U F k)
    (x : U) : mextDeriv (extendByZeroOfOpens ξ) (x : M) = mextDeriv ξ x := by
  have h := congrFun (mpullback_subtypeVal_mextDeriv (U := U) (extendByZeroOfOpens ξ)) x
  rwa [mpullback_subtype_val_apply, RoughForm.mpullback_subtypeVal_extendByZeroOfOpens] at h

/-- The exterior derivative commutes with extension by zero from an open subset `U` to `M`,
provided the extension vanishes near every point outside `U`. No regularity is needed. -/
theorem RoughForm.mextDeriv_extendByZeroOfOpens {U : Opens M} {ξ : RoughForm I U F k}
    (hzero : ∀ x ∉ U, ∀ᶠ y in 𝓝 x, extendByZeroOfOpens ξ y = 0) :
    mextDeriv (extendByZeroOfOpens ξ) = extendByZeroOfOpens (mextDeriv ξ) := by
  funext x
  by_cases hx : x ∈ U
  · rw [extendByZeroOfOpens_apply_of_mem _ hx]
    exact mextDeriv_extendByZeroOfOpens_coe ξ ⟨x, hx⟩
  · rw [extendByZeroOfOpens_apply_of_notMem _ hx]
    exact mextDeriv_apply_eq_zero_of_eventuallyEq_zero (hzero x hx)

section Diffeomorph

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- Let `Φ` be a diffeomorphism from an open subset `U` of `M` onto `M'`. Two forms `σ` and `τ`
on `M` agree at a point `x` of `U` if their restrictions to `U`, pulled back to `M'` along `Φ⁻¹`,
agree at `Φ x`. -/
theorem SmoothForm.apply_eq_of_mpullback_symm_mpullback_subtypeVal_apply_eq {U : Opens M}
    (Φ : U ≃ₘ⟮I, I'⟯ M') {σ τ : SmoothForm I M F k} (x : U)
    (h : (SmoothForm.mpullback Φ.symm Φ.symm.contMDiff
          (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ)).val (Φ x) =
        (SmoothForm.mpullback Φ.symm Φ.symm.contMDiff
          (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal τ)).val (Φ x)) :
    σ.val x = τ.val x := by
  simp only [SmoothForm.coe_mpullback] at h
  rw [mpullback_apply_eq_mpullback_apply_iff
      (Φ.symm.isInvertible_mfderiv (x := Φ x) (by simp)).surjective,
    Diffeomorph.symm_apply_apply] at h
  simp only [mpullback_subtype_val_apply] at h
  -- `h` is stated with the tangent space of `U` at `x`, which is that of `M` by definition.
  exact h

/-- Let `f : M' → M` be an injective local diffeomorphism. Pulling the restriction of a form `σ`
on `M` to the image of `f` back along the diffeomorphism of `M'` onto that image is pulling `σ`
back along `f`. -/
@[simp]
theorem SmoothForm.mpullback_diffeomorphOfInjective_mpullback_subtypeVal {f : M' → M}
    (hf : IsLocalDiffeomorph I' I ∞ f) (hinj : Function.Injective f)
    (σ : SmoothForm I M F k) :
    SmoothForm.mpullback (hf.diffeomorphOfInjective hinj) (hf.diffeomorphOfInjective hinj).contMDiff
        (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ) =
      SmoothForm.mpullback f hf.contMDiff σ := by
  rw [SmoothForm.mpullback_mpullback]
  exact SmoothForm.mpullback_congr _ _ (funext (hf.coe_diffeomorphOfInjective_apply hinj)) σ

end Diffeomorph

section CompEventuallyEq

variable {EN HN N EL HL L : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [TopologicalSpace HL]
  {IL : ModelWithCorners ℝ EL HL} [TopologicalSpace L] [ChartedSpace HL L]

omit [IsManifold I 1 M] in
/-- Let `U` be an open subset of `M`, let `φ : L → N` and `G : N → M` be differentiable at `y`
and at `φ y`, and let `Φ : L → U` be a map with `G ∘ φ` equal near `y` to `Φ` read in `M`. Then a
form `β` on `U`, evaluated at `G (φ y)` on the images of vectors `w` at `y` under the
differentials of `φ` and then `G`, is the pull-back of `β` along `Φ` at `y` on `w`. -/
theorem apply_mfderiv_mfderiv_eq_mpullback_apply_of_eventuallyEq {U : Opens M} {G : N → M}
    {φ : L → N} {Φ : L → U} {y : L} (h : G ∘ φ =ᶠ[𝓝 y] Subtype.val ∘ Φ)
    (hG : MDifferentiableAt IN I G (φ y)) (hφ : MDifferentiableAt IL IN φ y)
    (β : RoughForm I U F k) (hGy : G (φ y) ∈ U) (w : Fin k → TangentSpace IL y) :
    β ⟨G (φ y), hGy⟩ (fun i ↦ mfderiv IN I G (φ y) (mfderiv IL IN φ y (w i))) =
      mpullback IL I Φ β y w := by
  have hpt : (⟨G (φ y), hGy⟩ : U) = Φ y := Subtype.ext h.eq_of_nhds
  have hΦ : MDifferentiableAt IL I Φ y := Manifold.mdifferentiableAt_subtype_val_comp_iff.1
    ((hG.comp y hφ).congr_of_eventuallyEq h.symm)
  have hd (i : Fin k) : mfderiv IN I G (φ y) (mfderiv IL IN φ y (w i)) =
      mfderiv IL I (Subtype.val ∘ Φ) y (w i) := by
    rw [← mfderiv_comp_apply _ hG hφ, h.mfderiv_eq]
    -- `tangentSpaceCast` sends each vector to itself; Mathlib states this by no lemma.
    rfl
  simp_rw [hd, mfderiv_comp_apply _ ((contMDiff_subtypeVal (n := 1)).mdifferentiableAt
    one_ne_zero) hΦ, Manifold.mfderiv_subtype_val_apply]
  rw [mpullback_apply, hpt]

end CompEventuallyEq

section ImageVal

omit [IsManifold I 1 M]

variable [IsManifold I ∞ M] {W : Opens M} {V : Opens W}

/-- Let `V` be an open subset of an open subset `W` of `M`, and `φ` a smooth form on `V` whose
exterior derivative is the restriction to `V` of a smooth form `η` on `W`. Then the pullback of
`φ` along the inverse of `Opens.diffeomorphImageVal V`, a form on the image of `V` in `M`, has as
exterior derivative the restriction of `η` to that image. -/
theorem SmoothForm.mextDeriv_mpullback_diffeomorphImageVal_symm_eq
    {η : SmoothForm I W F (k + 1)} {φ : SmoothForm I V F k}
    (hφ : mextDeriv φ.val =
      (SmoothForm.mpullback (Subtype.val : V → W) contMDiff_subtypeVal η).val) :
    mextDeriv (SmoothForm.mpullback (Opens.diffeomorphImageVal (I := I) (n := ∞) V).symm
        (Opens.diffeomorphImageVal V).symm.contMDiff φ).val =
      (SmoothForm.mpullback (Opens.inclusion (Opens.imageVal_le V))
        (contMDiff_inclusion (Opens.imageVal_le V)) η).val := by
  have hφ' : mextDerivₗ I k φ =
      SmoothForm.mpullback (Subtype.val : V → W) contMDiff_subtypeVal η :=
    Subtype.ext ((mextDerivₗ_apply _ _ _).trans hφ)
  rw [← mextDerivₗ_apply, SmoothForm.mextDerivₗ_mpullback, hφ', SmoothForm.mpullback_mpullback]
  exact congrArg Subtype.val (SmoothForm.mpullback_congr _ _
    (Opens.subtypeVal_comp_diffeomorphImageVal_symm V) η)

end ImageVal

section TwoForm

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- At a point `x` of an open set `U`, the restriction of a two-form `σ` to `U` evaluates on two
tangent vectors as `σ` does at `x`, the tangent spaces of `U` and of `M` at `x` being the same
model space. -/
theorem SmoothForm.eval₂_mpullback_subtypeVal {U : Opens M} (σ : SmoothForm I M F 2) (x : U)
    (v w : TangentSpace I x) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ) x
      v w = SmoothBundleForm.eval₂ σ (x : M) v w := by
  simp only [SmoothForm.eval₂_mpullback, Manifold.mfderiv_subtype_val_apply]

/-- At a point `x` of an open set `U`, the restriction of a two-form `σ` to `U` evaluates on the
restriction of a vector field `X` to `U` and a tangent vector `v` as `σ` does at `x` on `X x` and
`v`. -/
theorem SmoothForm.eval₂_mpullback_subtypeVal_mpullback {U : Opens M} (σ : SmoothForm I M F 2)
    (X : Π x : M, TangentSpace I x) (x : U) (v : TangentSpace I x) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ) x
      (VectorField.mpullback I I (Subtype.val : U → M) X x) v =
      SmoothBundleForm.eval₂ σ (x : M) (X x) v :=
  -- The tangent spaces of `U` at `x` and of `M` at `↑x` are both `E`, which `rw` does not see
  -- through, so the value of the field is rewritten by `congrArg`.
  (SmoothForm.eval₂_mpullback_subtypeVal σ x _ v).trans
    (congrArg (SmoothBundleForm.eval₂ σ (x : M) · v) (VectorField.mpullback_subtypeVal_apply X x))

/-- **Extending a primitive from an open set.** Let `σ` be a two-form and `X` a vector
field on `M`, let `U` be an open set and `X'` a vector field on `U`, and let `g : U → ℝ` satisfy
`σ (X' - X, v) = dg (v)` on an open subset `W` of `U`, for the restrictions of `σ` and `X` to `U`.
Then the image `V` of `W` in `M` is an open subset of `U`, and there is a function `K : M → ℝ`
equal to `g` on `U` with `σ (X' - X, v) = dK (v)` on `V`. -/
theorem SmoothForm.exists_comp_subtypeVal_eq_and_eval₂_sub_eq_mvfderiv
    (σ : SmoothForm I M ℝ 2) (X : (x : M) → TangentSpace I x) {U : Opens M}
    (X' : (x : U) → TangentSpace I x) {W : Set U} (hW : IsOpen W) {g : U → ℝ}
    (hg : ∀ y ∈ W, ∀ v : TangentSpace I y,
      SmoothBundleForm.eval₂ (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ)
          y (X' y) v -
        SmoothBundleForm.eval₂ (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ)
          y (VectorField.mpullback I I (Subtype.val : U → M) X y) v = mvfderiv I g y v) :
    ∃ V : Opens M, ∃ hVU : V ≤ U, (V : Set M) = Subtype.val '' W ∧ ∃ K : M → ℝ,
      K ∘ (Subtype.val : U → M) = g ∧ ∀ x (hx : x ∈ V) (v : TangentSpace I x),
        SmoothBundleForm.eval₂ σ x (X' ⟨x, hVU hx⟩) v - SmoothBundleForm.eval₂ σ x (X x) v =
          mvfderiv I K x v := by
  classical
  set K : M → ℝ := fun x ↦ if hx : x ∈ U then g ⟨x, hx⟩ else 0
  have hK : K ∘ (Subtype.val : U → M) = g := funext fun y ↦ dite_eq_left y.property
  refine ⟨Opens.imageVal ⟨W, hW⟩, Opens.imageVal_le _, Opens.coe_imageVal _, K, hK, ?_⟩
  intro x hx v
  obtain ⟨y, hyW, rfl⟩ := (Opens.coe_imageVal _).subset hx
  rw [← Manifold.mvfderiv_comp_subtype_val K y, hK]
  refine Eq.trans ?_ (hg y hyW v)
  -- The tangent spaces of `U` at `y` and of `M` at `↑y` are both `E`, which `rw` does not see
  -- through, so the two sides are matched term by term.
  exact congrArg₂ (· - ·) (SmoothForm.eval₂_mpullback_subtypeVal σ y _ v).symm
    (SmoothForm.eval₂_mpullback_subtypeVal_mpullback σ X y v).symm

/-- At a point `x` of an open set `U`, the restriction of a two-form `σ` to `U` evaluates on the
tangent vectors of `U` that `Manifold.tangentSpaceOpenEquiv` sends to `v` and `w` as `σ` does at
`x` on `v` and `w`. -/
theorem SmoothForm.eval₂_mpullback_subtypeVal_tangentSpaceOpenEquiv_symm {U : Opens M}
    (σ : SmoothForm I M F 2) (x : U) (v w : TangentSpace I (x : M)) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ) x
      ((Manifold.tangentSpaceOpenEquiv (I := I) x).symm v)
      ((Manifold.tangentSpaceOpenEquiv (I := I) x).symm w) =
      SmoothBundleForm.eval₂ σ (x : M) v w := by
  rw [SmoothForm.eval₂_mpullback_subtypeVal, Manifold.tangentSpaceOpenEquiv_symm_apply,
    Manifold.tangentSpaceOpenEquiv_symm_apply]

/-- Let `ψ : U → M'` be a smooth map from an open subset of `M` that pulls a two-form `σ'` on `M'`
back to the restriction of a two-form `σ` on `M`. Then at each point `x` of `U`, `σ'` at `ψ x`
takes the same values on `dψ a` and `dψ b` as `σ` at `x` on `a` and `b`. -/
theorem SmoothForm.eval₂_mfderiv_eq_of_mpullback_eq_mpullback_subtypeVal {U : Opens M}
    {ψ : U → M'} (hψ : ContMDiff I I' ∞ ψ) {σ : SmoothForm I M F 2} {σ' : SmoothForm I' M' F 2}
    (h : SmoothForm.mpullback ψ hψ σ' = SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ)
    (x : U) (a b : TangentSpace I x) :
    SmoothBundleForm.eval₂ σ' (ψ x) (mfderiv I I' ψ x a) (mfderiv I I' ψ x b) =
      SmoothBundleForm.eval₂ σ (x : M) a b := by
  have := congrArg (fun s ↦ SmoothBundleForm.eval₂ s x a b) h
  rwa [SmoothForm.eval₂_mpullback_subtypeVal, SmoothForm.eval₂_mpullback] at this

/-- Let `ψ : U → V` be a smooth map between open subsets of `M` and `M'` that pulls the restriction
of a two-form `σ'` on `M'` back to the restriction of a two-form `σ` on `M`. Then at each point
`x` of `U`, `σ'` at `ψ x` takes the same values on `dψ a` and `dψ b` as `σ` at `x` on `a` and
`b`. -/
theorem SmoothForm.eval₂_mfderiv_eq_of_mpullback_subtypeVal_eq {U : Opens M} {V : Opens M'}
    {ψ : U → V} (hψ : ContMDiff I I' ∞ ψ) {σ : SmoothForm I M F 2} {σ' : SmoothForm I' M' F 2}
    (h : SmoothForm.mpullback ψ hψ (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ') =
      SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ) (x : U) (a b : TangentSpace I x) :
    SmoothBundleForm.eval₂ σ' (ψ x : M') (mfderiv I I' ψ x a) (mfderiv I I' ψ x b) =
      SmoothBundleForm.eval₂ σ (x : M) a b := by
  rw [← Manifold.mfderiv_subtype_val_comp_apply, ← Manifold.mfderiv_subtype_val_comp_apply]
  refine SmoothForm.eval₂_mfderiv_eq_of_mpullback_eq_mpullback_subtypeVal
    (contMDiff_subtypeVal.comp hψ) ?_ x a b
  rw [SmoothForm.mpullback_comp ψ Subtype.val hψ contMDiff_subtypeVal, LinearMap.comp_apply, h]

end TwoForm

/-- **Cutting off a closed form on an open subset.** Let `M` be a Hausdorff σ-compact manifold
modelled on a finite-dimensional space, `U` an open subset of `M` and `W` a set whose closure lies
in `U`. A closed smooth form `η` on `U` agrees on `W` with a smooth form `η'` on `M` that is closed
at the points of `W`. -/
theorem exists_isSmoothForm_eq_on_of_closure_subset [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {U : Opens M} {W : Set M} (hWU : closure W ⊆ U) {k : ℕ}
    {η : SmoothForm I U ℝ k} (hη : mextDerivₗ I k η = 0) :
    ∃ η' : RoughForm I M ℝ k, IsSmoothForm I ∞ η' ∧
      (∀ z (hz : z ∈ W), η' z = η.val ⟨z, hWU (subset_closure hz)⟩) ∧
      ∀ z ∈ W, mextDeriv η' z = 0 := by
  obtain ⟨φ, hφ⟩ := mpullback_subtypeVal_surjective U η.val
  obtain ⟨η', hη's, hη'φ, -⟩ := RoughForm.exists_isSmoothForm_eventuallyEq_nhdsSet (n := ⊤)
    U.isOpen isClosed_closure hWU (φ := φ) fun x hx ↦
      (contMDiffAt_mpullback_subtypeVal_iff φ ⟨x, hx⟩).mp (hφ ▸ η.isSmoothForm.contMDiff _)
  have hnear : ∀ z ∈ W, ∀ᶠ y in 𝓝 z, η' y = φ y := fun z hz ↦
    hη'φ.filter_mono (nhds_le_nhdsSet (subset_closure hz))
  have hφz (z : U) : φ z = η.val z := by rw [← hφ, mpullback_subtype_val_apply]
  refine ⟨η', hη's, fun z hz ↦ (hnear z hz).self_of_nhds.trans (hφz ⟨z, _⟩), fun z hz ↦ ?_⟩
  have hdφ := congrFun (mpullback_subtypeVal_mextDeriv (U := U) φ) ⟨z, hWU (subset_closure hz)⟩
  rw [mpullback_subtype_val_apply, hφ] at hdφ
  rw [mextDeriv_congr_of_eventuallyEq (hnear z hz), hdφ]
  rw [← mextDerivₗ_apply, hη, SmoothBundleForm.zero_apply]
  -- The two zeros are those of the forms on `U` and on `M` at the same point.
  rfl

end TauCeti

namespace PartialDiffeomorph

variable {E H M E' H' M' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- Let `Φ` be a partial diffeomorphism from an open subset `U` of `M` to an open subset `V` of
`M'`, and let `φ` be its reading in the ambient manifolds as a diffeomorphism between its source
and its target. If, at every point of the source of `Φ`, `Φ` pulls the restriction of a form `σ`
on `M'` to `V` back to the value of a form `τ` on `M`, then `φ` pulls the restriction of `σ` to
the target of `φ` back to the restriction of `τ` to the source of `φ`. -/
theorem mpullback_toDiffeomorphSourceTarget_liftOpens {U : Opens M} {V : Opens M'}
    (Φ : PartialDiffeomorph I I' U V ∞) (hU : Nonempty U) (hV : Nonempty V)
    {σ : TauCeti.SmoothForm I' M' F k} {τ : TauCeti.SmoothForm I M F k}
    (h : ∀ x ∈ Φ.source, TauCeti.mpullback I I' Φ
      (TauCeti.mpullback I' I' (Subtype.val : V → M') σ.val) x = τ.val x) :
    TauCeti.SmoothForm.mpullback (Φ.liftOpens hU hV).toDiffeomorphSourceTarget
        (Φ.liftOpens hU hV).toDiffeomorphSourceTarget.contMDiff
        (TauCeti.SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ) =
      TauCeti.SmoothForm.mpullback Subtype.val contMDiff_subtypeVal τ := by
  refine (TauCeti.SmoothForm.mpullback_toDiffeomorphSourceTarget_eq_iff _).2 fun z hz ↦ ?_
  obtain ⟨y, hy, rfl⟩ : z ∈ Subtype.val '' Φ.source := Φ.liftOpens_source hU hV ▸ hz
  rw [TauCeti.mpullback_liftOpens_apply_coe Φ (by simp) hU hV _ hy, h y hy]

/-- **Push-forward along a partial diffeomorphism, glued with a global form.** Let `Φ` be a
partial diffeomorphism from `M` to `M'`, and `C` a closed subset of `M'` inside the target of
`Φ`. A smooth form `α` on `M` that agrees with `Φ^* η` at the points `y` of the source with
`Φ y ∉ C`, for a smooth form `η` on `M'`, is `Φ^* β` on the source of `Φ` for a smooth form `β` on
`M'` that is `η` off `C`: on the target, `β` is the push-forward of `α` along `Φ`. -/
theorem exists_smoothForm_mpullback_eq_and_eq_of_notMem (Φ : PartialDiffeomorph I I' M M' ∞)
    {C : Set M'} (hC : IsClosed C) (hCΦ : C ⊆ Φ.target) (η : TauCeti.SmoothForm I' M' F k)
    (α : TauCeti.SmoothForm I M F k)
    (hα : ∀ y ∈ Φ.source, Φ y ∉ C → α.val y = TauCeti.mpullback I I' Φ η.val y) :
    ∃ β : TauCeti.SmoothForm I' M' F k,
      (∀ y ∈ Φ.source, TauCeti.mpullback I I' Φ β.val y = α.val y) ∧
        ∀ x ∉ C, β.val x = η.val x := by
  set D := Φ.toDiffeomorphSourceTarget
  have hcover : Cᶜ ∪ ((⟨Φ.target, Φ.open_target⟩ : Opens M') : Set M') = univ :=
    compl_subset_iff_union.1 (by rwa [compl_compl])
  obtain ⟨β, hβC, hβT⟩ := TauCeti.SmoothForm.exists_forall_eq_and_mpullback_subtypeVal_eq
    hC.isOpen_compl hcover η
    (TauCeti.SmoothForm.mpullback D.symm D.symm.contMDiff
      (TauCeti.SmoothForm.mpullback (Subtype.val : (⟨Φ.source, Φ.open_source⟩ : Opens M) → M)
        contMDiff_subtypeVal α))
    fun x hx ↦ by
      rw [← TauCeti.SmoothForm.coe_mpullback_subtype_val_apply η x,
        ← TauCeti.SmoothForm.mpullback_symm_mpullback D
          (TauCeti.SmoothForm.mpullback Subtype.val contMDiff_subtypeVal η)]
      simp only [TauCeti.SmoothForm.coe_mpullback]
      refine TauCeti.mpullback_apply_congr ?_
      rw [TauCeti.mpullback_toDiffeomorphSourceTarget_apply Φ (by simp),
        TauCeti.mpullback_subtype_val_apply]
      exact hα _ (D.symm x).property (Φ.apply_toDiffeomorphSourceTarget_symm x ▸ hx)
  exact ⟨β, (TauCeti.SmoothForm.mpullback_toDiffeomorphSourceTarget_eq_iff Φ).1
    (by rw [hβT, TauCeti.SmoothForm.mpullback_mpullback_symm]), hβC⟩

/-- **Push-forward along a partial diffeomorphism, extended by zero, and its exterior
derivative.** Let `Φ` be a partial diffeomorphism from `M` to `M'`, and `C` a closed subset of
`M'` inside the target of `Φ`. A smooth form `α` on `M` that vanishes at the points `y` of the
source with `Φ y ∉ C` is `Φ^* β` on the source for a smooth form `β` on `M'` that vanishes off
`C`. If moreover `d α = Φ^* τ` on the source, for a form `τ` on `M'` that vanishes off `C`, then
`d β = τ`. -/
theorem exists_smoothForm_mpullback_eq_and_mextDeriv_eq (Φ : PartialDiffeomorph I I' M M' ∞)
    {C : Set M'} (hC : IsClosed C) (hCΦ : C ⊆ Φ.target) (α : TauCeti.SmoothForm I M F k)
    (hα : ∀ y ∈ Φ.source, Φ y ∉ C → α.val y = 0) {τ : TauCeti.RoughForm I' M' F (k + 1)}
    (hdα : ∀ y ∈ Φ.source, TauCeti.mextDeriv α.val y = TauCeti.mpullback I I' Φ τ y)
    (hτ : ∀ x ∉ C, τ x = 0) :
    ∃ β : TauCeti.SmoothForm I' M' F k,
      (∀ y ∈ Φ.source, TauCeti.mpullback I I' Φ β.val y = α.val y) ∧
        (∀ x ∉ C, β.val x = 0) ∧ TauCeti.mextDeriv β.val = τ := by
  obtain ⟨β, hΦβ, hβC⟩ := exists_smoothForm_mpullback_eq_and_eq_of_notMem Φ hC hCΦ 0 α
    fun y hy hyC ↦ by simpa using hα y hy hyC
  have hβ0 : ∀ x ∉ C, β.val x = 0 := fun x hx ↦ by simpa using hβC x hx
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I' 2 M' := IsManifold.of_le (n := ∞) (by simp)
  refine ⟨β, hΦβ, hβ0, funext fun x ↦ ?_⟩
  by_cases hx : x ∈ C
  · obtain ⟨y, hy, rfl⟩ := Φ.toPartialEquiv.image_source_eq_target ▸ hCΦ hx
    refine ((Φ.isLocalDiffeomorphAt _ _ _ hy).mextDeriv_apply_eq_iff (by simp)
      ((β.contMDiff _).of_le (by simp))).2 ?_
    rw [TauCeti.mextDeriv_congr_of_eventuallyEq
      (Filter.eventually_of_mem (Φ.open_source.mem_nhds hy) hΦβ), hdα y hy]
  · rw [TauCeti.mextDeriv_apply_eq_zero_of_eventuallyEq_zero
      (Filter.eventually_of_mem (hC.isOpen_compl.mem_nhds hx) hβ0), hτ x hx]

section Transport

variable {EX HX X EY HY Y : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X] [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY ∞ Y]

/-- Let `Φ` be a partial diffeomorphism from `X` to `M'` and `e : X → Y` an injective local
diffeomorphism. If, at every point of the source of `Φ`, `Φ` pulls a form `σ` on `M'` back to the
value of `e^* τ`, for a form `τ` on `Y`, then there is a diffeomorphism `Ψ` between open subsets of
`Y` and `M'` that pulls the restriction of `σ` back to the restriction of `τ`, with
`Ψ (e x) = Φ x` for each `x` in the source of `Φ`. -/
theorem exists_diffeomorph_opens_mpullback_eq {e : X → Y}
    (he : IsLocalDiffeomorph IX IY ∞ e) (heinj : Function.Injective e)
    (Φ : PartialDiffeomorph IX I' X M' ∞) {σ : TauCeti.SmoothForm I' M' F k}
    {τ : TauCeti.SmoothForm IY Y F k}
    (hΦ : ∀ x ∈ Φ.source, TauCeti.mpullback IX I' Φ σ.val x =
      (TauCeti.SmoothForm.mpullback e he.contMDiff τ).val x) :
    ∃ (U : Opens Y) (V : Opens M') (Ψ : U ≃ₘ⟮IY, I'⟯ V),
      (∀ x ∈ Φ.source, ∃ h : e x ∈ U, (Ψ ⟨_, h⟩ : M') = Φ x) ∧
      TauCeti.SmoothForm.mpullback Ψ Ψ.contMDiff
          (TauCeti.SmoothForm.mpullback (Subtype.val : V → M') contMDiff_subtypeVal σ) =
        TauCeti.SmoothForm.mpullback (Subtype.val : U → Y) contMDiff_subtypeVal τ := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨⊥, ⊥, Diffeomorph.ofIsEmpty, fun x ↦ isEmptyElim x, Subtype.ext (funext isEmptyElim)⟩
  let ee := he.partialDiffeomorphOfInjective heinj
  have hee : ⇑ee = e := he.coe_partialDiffeomorphOfInjective heinj
  have hees (x : X) : ee.symm (e x) = x := he.partialDiffeomorphOfInjective_symm_apply_apply heinj x
  let Ψ := ee.symm.trans Φ
  have hΨ : ⇑Ψ = Φ ∘ ee.symm := PartialDiffeomorph.coe_trans _ _
  have hmemΨ {x : X} (hx : x ∈ Φ.source) : e x ∈ Ψ.source := by
    rw [PartialDiffeomorph.trans_source]
    refine ⟨?_, by rw [mem_preimage, hees]; exact hx⟩
    rw [PartialDiffeomorph.symm_toPartialEquiv, PartialEquiv.symm_source,
      IsLocalDiffeomorph.partialDiffeomorphOfInjective_target]
    exact mem_range_self x
  refine ⟨⟨Ψ.source, Ψ.open_source⟩, ⟨Ψ.target, Ψ.open_target⟩, Ψ.toDiffeomorphSourceTarget,
    fun x hx ↦ ⟨hmemΨ hx, ?_⟩, ?_⟩
  · rw [PartialDiffeomorph.toDiffeomorphSourceTarget_apply_coe, hΨ, Function.comp_apply, hees]
  refine (TauCeti.SmoothForm.mpullback_toDiffeomorphSourceTarget_eq_iff Ψ).2 fun y hy ↦ ?_
  rw [PartialDiffeomorph.trans_source] at hy
  obtain ⟨hyt, hys⟩ := hy
  rw [hΨ, TauCeti.mpullback_comp_at (ee.symm.mdifferentiableAt (by simp) hyt)
    (Φ.mdifferentiableAt (by simp) hys)]
  calc _ = TauCeti.mpullback IY IX ee.symm (TauCeti.mpullback IX IY ee τ.val) y :=
        TauCeti.mpullback_apply_congr (by rw [hΦ _ hys, TauCeti.SmoothForm.coe_mpullback, hee])
    _ = _ := ee.mpullback_symm_mpullback_apply (by simp) τ.val hyt

end Transport

end PartialDiffeomorph

namespace IsLocalDiffeomorph

variable {E H M E' H' M' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  [T2Space M'] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- **Push-forward along an injective local diffeomorphism, extended by zero.** Let `f : M → M'`
be an injective local diffeomorphism into a Hausdorff manifold, and `α` a smooth form on `M` that
vanishes off a compact set `K`. Then `α = f^* β` for a smooth form `β` on `M'` that vanishes off
`f '' K`. -/
theorem exists_smoothForm_mpullback_eq_of_injective {f : M → M'}
    (hf : IsLocalDiffeomorph I I' ∞ f) (hinj : Function.Injective f)
    (α : TauCeti.SmoothForm I M F k) {K : Set M} (hK : IsCompact K)
    (hαK : ∀ y ∉ K, α.val y = 0) :
    ∃ β : TauCeti.SmoothForm I' M' F k, TauCeti.SmoothForm.mpullback f hf.contMDiff β = α ∧
      ∀ x ∉ f '' K, β.val x = 0 := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, Subtype.ext (funext isEmptyElim), fun _ _ ↦ by simp⟩
  set Φ := hf.partialDiffeomorphOfInjective hinj
  have hΦ : ⇑Φ = f := hf.coe_partialDiffeomorphOfInjective hinj
  obtain ⟨β, hβα, hβ0⟩ := PartialDiffeomorph.exists_smoothForm_mpullback_eq_and_eq_of_notMem Φ
    (hK.image hf.contMDiff.continuous).isClosed
    (by rw [hf.partialDiffeomorphOfInjective_target hinj]; exact image_subset_range f K) 0 α
    fun y _ hy ↦ by
      rw [hαK y fun hyK ↦ hy (hΦ ▸ mem_image_of_mem f hyK)]
      simp
  refine ⟨β, Subtype.ext (funext fun y ↦ ?_), fun x hx ↦ by simpa using hβ0 x hx⟩
  rw [TauCeti.SmoothForm.coe_mpullback, ← hΦ]
  exact hβα y (by simp [Φ])

end IsLocalDiffeomorph

end
