/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Instances and lemmas for smooth manifolds and their tangent spaces

An instance that Mathlib's `Mathlib/Geometry/Manifold/IsManifold/Basic.lean` lacks in a form
that instance search finds: the tangent space `TangentSpace I x` is a normable space
(`TangentSpace.instIsNormableSpace`). Mathlib derives `instIsNormableSpaceTangentSpace` with
`TangentSpace`, but the type of that instance carries the module structure of the model space `E`
(`NormedSpace.toModule`) instead of the one of the tangent space (`instModuleTangentSpace`). The
two agree only after unfolding `TangentSpace`, which instance search does not do, so it never
applies. The instance here has the type that instance search looks for. It is the local instance
of Tau Ceti's `Geometry/Manifold/Riemannian/Induced.lean` and
`Geometry/Symplectic/Manifold/Flat.lean`, made global.

The file also evaluates Mathlib's `tangentSpaceCast I x y`, which identifies the tangent spaces
at two points through the identity of the model space: `tangentSpaceCast_apply` says that it sends
each vector to itself. Tau Ceti's `TauCeti.tangentSpaceCast_self` covers only the case of a single
point, while `Filter.EventuallyEq.mfderiv_eq` inserts the cast between two points that are equal
only propositionally; rewriting with `tangentSpaceCast_apply` removes it there. For equal points
`x` and `y`, `map_tangentSpaceCast` says that `tangentSpaceCast I x y` maps the member at `x` of
a family of submodules of the tangent spaces onto the member at `y`, so that a submodule given at
one point, such as a kernel of a derivative, can be compared with the one at the other within
the tangent space at `y`. Composing a continuous linear map into the tangent space at `x` with
`tangentSpaceCast I x y` keeps its range (`range_tangentSpaceCast_comp`).
In the same way, `tangentSpaceCastModel_apply` and `tangentSpaceCastModel_symm_apply` evaluate
Mathlib's `tangentSpaceCastModel I x`, which identifies the tangent space at `x` with the model
space, and its inverse. A continuous linear map between model spaces, read between two tangent
spaces through these identifications, is the map itself (`tangentSpaceCastModel_symm_comp_comp`),
even where the two points lie on different manifolds; this is the form in which Mathlib's
`mfderiv` presents a derivative in coordinates. Conversely, a continuous linear map between two
tangent spaces, read between the model spaces, is the map itself
(`tangentSpaceCastModel_comp_comp_symm`), the form of the definition of Mathlib's `HasMFDerivAt`.

For a product model `I.prod J` whose second factor has no boundary, such as `I.prod 𝓘(𝕜, E')`,
`ModelWithCorners.range_prod_of_boundaryless` writes its range as `range I ×ˢ univ`, from
Mathlib's `ModelWithCorners.range_prod` and `ModelWithCorners.range_eq_univ`.

Last, three instances compare smoothness exponents in `ℕ∞ω` as a `Fact`: `ENat.fact_le_refl`
(`m ≤ m`), `ENat.fact_le_infty` (`m ≤ ∞`, from Mathlib's `ENat.LEInfty m`) and
`ENat.fact_le_omega` (`m ≤ ω`). They let an instance that gives a `C^m` structure from a `C^n` one
under `[Fact (m ≤ n)]` apply at `n = m`, `n = ∞` and `n = ω`.
-/

public section

open scoped ContDiff Manifold

namespace TangentSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The tangent space of a manifold at a point is a normable space, since the model space is
one. -/
instance instIsNormableSpace (x : M) : IsNormableSpace 𝕜 (TangentSpace I x) :=
  instIsNormableSpaceTangentSpace I x

end TangentSpace

namespace ModelWithCorners

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']

/-- The range of a product model `I.prod J` whose second factor `J` has no boundary, such as
`I.prod 𝓘(𝕜, E')`, is the range of `I` times the whole model space of `J`. -/
theorem range_prod_of_boundaryless (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 E' H')
    [J.Boundaryless] : Set.range (I.prod J) = Set.range I ×ˢ Set.univ := by
  rw [ModelWithCorners.range_prod, J.range_eq_univ]

end ModelWithCorners

section tangentSpaceCast

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The identification `tangentSpaceCast I x y` of the tangent spaces of a manifold at `x` and at
`y` sends each tangent vector at `x` to itself, as a vector of the model space, now read as a
tangent vector at `y`.

This is not a `simp` lemma: for `x ≠ y` its right-hand side is a vector of `TangentSpace I x` in
a place that expects one of `TangentSpace I y`, so rewriting with it stops other lemmas, such as
`map_smul`, from matching. Use it explicitly, with `rw` or `simp only`. -/
theorem tangentSpaceCast_apply (x y : M) (v : TangentSpace I x) : tangentSpaceCast I x y v = v :=
  (rfl)

/-- The identification `tangentSpaceCastModel I x` of the tangent space at `x` with the model space
sends each tangent vector to itself, read as a vector of the model space.

This is not a `simp` lemma: its right-hand side is a vector of `TangentSpace I x` in a place
that expects one of `E`, where the operations around it, such as a norm, keep the instances of
`E`. These can differ from those of the tangent space, such as the norm of a Riemannian metric at
`x`, and rewriting with it gives terms whose type and instances disagree, which other lemmas,
such as `map_smul`, then fail to match. Use it explicitly, with `rw` or `simp only`. -/
theorem tangentSpaceCastModel_apply (x : M) (v : TangentSpace I x) :
    tangentSpaceCastModel I x v = v :=
  (rfl)

/-- The inverse of `tangentSpaceCastModel I x` sends each vector of the model space to itself,
read as a tangent vector at `x`.

This is not a `simp` lemma, for the reason given at `tangentSpaceCastModel_apply` with the roles
of `E` and `TangentSpace I x` exchanged: its right-hand side is a vector of `E` in a place that
expects one of the tangent space, whose instances the operations around it keep. Use it
explicitly, with `rw` or `simp only`. -/
theorem tangentSpaceCastModel_symm_apply (x : M) (v : E) :
    (tangentSpaceCastModel I x).symm v = v :=
  (rfl)

/-- A continuous linear map `f` between the model spaces `E` and `E'` of two manifolds, read
between the tangent spaces at `x` and at `y` through `tangentSpaceCastModel`, is `f` itself, seen
as a map between these tangent spaces, which are `E` and `E'` by definition. The two points may
lie on different manifolds, such as a point of a component of a disjoint union and the same point
of the union, where the casts cannot be compared vector by vector. Rewriting with it removes the
casts that Mathlib's `mfderiv` puts around a derivative in coordinates. -/
theorem tangentSpaceCastModel_symm_comp_comp {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] (x : M) (y : M') (f : E →L[𝕜] E') :
    ((tangentSpaceCastModel I' y).symm : E' →L[𝕜] TangentSpace I' y) ∘L f ∘L
      (tangentSpaceCastModel I x : TangentSpace I x →L[𝕜] E) = f :=
  (rfl)

/-- A continuous linear map `f` between the tangent spaces at `x` and at `y` of two manifolds,
read between the model spaces through `tangentSpaceCastModel`, is `f` itself, seen as a map
between the model spaces, which these tangent spaces are by definition. This is the reverse of
`tangentSpaceCastModel_symm_comp_comp`, and the form in which the definition of Mathlib's
`HasMFDerivAt` reads a derivative in coordinates. -/
theorem tangentSpaceCastModel_comp_comp_symm {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] (x : M) (y : M')
    (f : TangentSpace I x →L[𝕜] TangentSpace I' y) :
    (tangentSpaceCastModel I' y : TangentSpace I' y →L[𝕜] E') ∘L f ∘L
      ((tangentSpaceCastModel I x).symm : E →L[𝕜] TangentSpace I x) = f :=
  (rfl)

/-- For a family `S` of submodules of the tangent spaces of a manifold, the identification
`tangentSpaceCast I x y` maps `S x` onto `S y` when `x = y`. With it, a submodule that depends on
a point, such as the kernel of a derivative there, moves along an equality of points while each
submodule stays in the tangent space at its own point. -/
theorem map_tangentSpaceCast (S : ∀ x : M, Submodule 𝕜 (TangentSpace I x)) {x y : M}
    (h : x = y) : (S x).map (tangentSpaceCast I x y : TangentSpace I x →ₗ[𝕜] TangentSpace I y) =
      S y := by
  subst h
  rw [show (tangentSpaceCast I x x : TangentSpace I x →ₗ[𝕜] TangentSpace I x) = LinearMap.id from
    LinearMap.ext (tangentSpaceCast_apply x x), Submodule.map_id]

/-- Composing a continuous linear map into the tangent space at `x` with the identification
`tangentSpaceCast I x y` does not change its range, read in the model space. -/
theorem range_tangentSpaceCast_comp {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [Module 𝕜 F] (x y : M) (A : F →L[𝕜] TangentSpace I x) :
    ((tangentSpaceCast I x y).toContinuousLinearMap.comp A).range =
      LinearMap.range (A.toLinearMap : F →ₗ[𝕜] E) := by
  ext v
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, (tangentSpaceCast_apply (I := I) _ _ _).symm.trans hw⟩,
    fun ⟨w, hw⟩ ↦ ⟨w, (tangentSpaceCast_apply (I := I) _ _ _).trans hw⟩⟩

end tangentSpaceCast

namespace ENat

/-- Every smoothness exponent is at most itself. -/
instance fact_le_refl (m : ℕ∞ω) : Fact (m ≤ m) := ⟨le_rfl⟩

/-- A smoothness exponent with `ENat.LEInfty` is at most `∞`. -/
instance fact_le_infty (m : ℕ∞ω) [h : LEInfty m] : Fact (m ≤ ∞) := ⟨h.out⟩

/-- Every smoothness exponent is at most `ω`. -/
instance fact_le_omega (m : ℕ∞ω) : Fact (m ≤ ω) := ⟨le_top⟩

end ENat

end
