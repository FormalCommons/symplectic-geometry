/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Prod.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StdSimplex

/-!
# The orientation module of a stratum of a cell

The **orientation module** `SymplecticGeometry.PLCell.orientation X s` of a stratum `s` of a cell
`X` (`SymplecticGeometry.PLCell`) is the `ℤ`-module of integral relative top cycles of the
subcomplex of `s`, as a pseudomanifold of dimension `X.dim s`
(`PreAbstractSimplicialComplex.relativeTopCycles`): the ordered simplicial chains of degree
`X.dim s`, in Tau Ceti's `TauCeti.orderedSimplicialChainComplex`, whose boundary is supported on
the union of the subcomplexes of the strata below `s`. In dimension `0` these are the `0`-chains
supported on the single vertex of the stratum.

The pseudomanifold conditions in the definition of a cell make it free of rank one. A relative
top cycle spans it exactly when one of its coefficients on a top simplex of the stratum is `±1`;
in positive dimension these generators are the coherent orientations of the subcomplex
(`PreAbstractSimplicialComplex.IsCoherentOrientation`). This is the orientation module from
which the chains of a cell and the incidence signs between its strata are built; it is general
chain-model infrastructure, not tied to circle actions.

For the standard simplex on a finite linearly ordered type, the orientation module of the face
`V` is spanned by the cell of `V` itself; for the model circle, it is the module of `1`-cycles
of the boundary of the standard `2`-simplex.

For strata `s` of `X` and `t` of `Y`, the subcomplex of the stratum `(s, t)` of the product cell
`X.prod Y` is the staircase product of those of `s` and `t`, so its orientation module is the
tensor product of theirs (`SymplecticGeometry.PLCell.orientationProd`): `z ⊗ w` goes to the
Eilenberg–Zilber shuffle product of `z` and `w`. This is
`PreAbstractSimplicialComplex.IsPseudomanifold.relativeTopCyclesTensorEquiv` for those
subcomplexes.

## Main definitions

* `SymplecticGeometry.PLCell.orientation`: the orientation module of a stratum of a cell.
* `SymplecticGeometry.PLCell.orientationProd`: the orientation module of a product stratum as
  the tensor product of those of its factors.
* `SymplecticGeometry.PLCell.orientationProdCircle`: the product orientation `z ⊗ w` with a fixed
  orientation `w` of the model circle, as a linear map in `z`.
* `SymplecticGeometry.PLCell.stdSimplexOrientation`,
  `SymplecticGeometry.PLCell.stdSimplexOrientationEquiv`:
  the standard generator of the orientation module of a face of the standard simplex, and the
  isomorphism of that module with `ℤ` that it gives.

## Main results

* `SymplecticGeometry.PLCell.span_singleton_eq_orientation_iff`: the generators of the
  orientation module.
* `SymplecticGeometry.PLCell.finrank_orientation`: the orientation module is free of rank one.
* `SymplecticGeometry.PLCell.mem_and_card_of_mem_support_toFinsetFinsupp_orientation`,
  `SymplecticGeometry.PLCell.filter_toFinsetFinsupp_orientation`,
  `SymplecticGeometry.PLCell.filter_toFinsetFinsupp_orientation_eq_zero`: a chain of the
  orientation module of `s`, as a function on finite sets of vertices, is supported on the faces
  of `s` with `X.dim s + 1` elements, so it vanishes on the faces of a stratum of smaller
  dimension.
* `SymplecticGeometry.PLCell.toFinsetFinsupp_val_ofEq_cast`: a relative top cycle of the
  subcomplex of `s` in a degree equal to `X.dim s`, read in the orientation module of `s`, keeps
  its function on finite sets of vertices.
* `SymplecticGeometry.PLCell.stdSimplex_orientation`,
  `SymplecticGeometry.PLCell.circle_orientation`:
  the orientation modules of the standard simplex and of the model circle.
* `SymplecticGeometry.PLCell.toFinsetFinsupp_orientationProd_tmul`: the value of
  `SymplecticGeometry.PLCell.orientationProd` on pure tensors, as a function on finite sets of
  vertices.
* `SymplecticGeometry.PLCell.ofEq_orientationProd_tmul`: the value of
  `SymplecticGeometry.PLCell.orientationProd` on pure tensors, read as relative top cycles.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
* [S. Eilenberg, J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953),
  200–204][EilenbergZilber1953]
-/

public section

noncomputable section

open PreAbstractSimplicialComplex TauCeti AbstractSimplicialComplex

namespace SymplecticGeometry

namespace PLCell

universe u

variable (X : PLCell.{u})

/-- The **orientation module** of the stratum `s` of a cell `X`: the integral relative top cycles
of the subcomplex of `s`, as a pseudomanifold of dimension `X.dim s`. These are the ordered
simplicial chains of degree `X.dim s` on the subcomplex of `s` whose boundary is supported on the
union of the subcomplexes of the strata below `s`; in dimension `0`, the `0`-chains supported on
the vertex of the stratum. -/
def orientation (s : X.Idx) :
    Submodule ℤ
      (OrderedSimplicialChain (addSingletons X.triangulation.ι (X.subcomplex s)) ℤ (X.dim s)) :=
  (X.subcomplex s).relativeTopCycles ℤ (X.dim s)

variable {X}

theorem orientation_def (s : X.Idx) :
    X.orientation s = (X.subcomplex s).relativeTopCycles ℤ (X.dim s) :=
  (rfl)

section Support

open OrderedSimplicialChain Finset

/-- Each set in the support of the function on finite sets of vertices of a chain `z` of the
orientation module of `s` is a face of the subcomplex of `s` with `X.dim s + 1` elements. -/
theorem mem_and_card_of_mem_support_toFinsetFinsupp_orientation {s : X.Idx} (z : X.orientation s)
    {σ : Finset X.triangulation.ι} (hσ : σ ∈ (toFinsetFinsupp ℤ (X.dim s) z.val).support) :
    σ ∈ X.subcomplex s ∧ #σ = X.dim s + 1 :=
  mem_and_card_of_mem_support_of_mem_relativeTopCycles ((orientation_def s).le z.property) hσ

/-- The function on finite sets of vertices of a chain `z` of the orientation module of `s` is
supported on the faces of the subcomplex of `s`. -/
theorem filter_toFinsetFinsupp_orientation {s : X.Idx} [DecidablePred (· ∈ X.subcomplex s)]
    (z : X.orientation s) :
    (toFinsetFinsupp ℤ (X.dim s) z.val).filter (· ∈ X.subcomplex s) =
      toFinsetFinsupp ℤ (X.dim s) z.val :=
  filter_toFinsetFinsupp_of_mem_relativeTopCycles ((orientation_def s).le z.property)

/-- The function on finite sets of vertices of a chain `z` of the orientation module of `s`
vanishes on the faces of the subcomplex of a stratum `t` of smaller dimension: it is supported on
sets with `X.dim s + 1` elements, and the faces of `t` have at most `X.dim t + 1`. -/
theorem filter_toFinsetFinsupp_orientation_eq_zero {s t : X.Idx}
    [DecidablePred (· ∈ X.subcomplex t)] (hdim : X.dim t < X.dim s) (z : X.orientation s) :
    (toFinsetFinsupp ℤ (X.dim s) z.val).filter (· ∈ X.subcomplex t) = 0 :=
  (Finsupp.filter_eq_zero_iff _ _).mpr fun σ hσt ↦ Finsupp.notMem_support_iff.mp fun hσ ↦ by
    have hσc := (mem_and_card_of_mem_support_toFinsetFinsupp_orientation z hσ).2
    have := (X.isPseudomanifold t).isPure.card_le hσt
    omega

/-- Reading a relative top cycle `w` of the subcomplex of `s` in a degree `n = X.dim s` as an
element of the orientation module of `s` keeps its function on finite sets of vertices. -/
theorem toFinsetFinsupp_val_ofEq_cast {s : X.Idx} {n : ℕ} (hs : X.dim s = n)
    (w : (X.subcomplex s).relativeTopCycles ℤ n) :
    toFinsetFinsupp ℤ (X.dim s)
        (LinearEquiv.ofEq _ _ (orientation_def s).symm (cast (by rw [hs]) w) :
          X.orientation s).val =
      toFinsetFinsupp ℤ n w.val := by
  subst hs
  rfl

end Support

/-- A chain of the orientation module of a stratum `s` spans it exactly when its coefficient on
some top simplex of the subcomplex of `s` is a unit, that is `±1`. -/
theorem span_singleton_eq_orientation_iff {s : X.Idx}
    {z : OrderedSimplicialChain (addSingletons X.triangulation.ι (X.subcomplex s)) ℤ (X.dim s)}
    (hz : z ∈ X.orientation s) :
    Submodule.span ℤ {z} = X.orientation s ↔
      ∃ σ : RealizationCell (addSingletons X.triangulation.ι (X.subcomplex s)) (X.dim s),
        σ.val.val ∈ X.subcomplex s ∧ IsUnit (z σ) := by
  rw [orientation_def] at hz ⊢
  exact (X.isPseudomanifold s).span_singleton_eq_relativeTopCycles_iff hz

/-- The orientation module of a stratum is spanned by one nonzero chain. -/
theorem exists_span_singleton_eq_orientation (s : X.Idx) :
    ∃ e ≠ 0, Submodule.span ℤ {e} = X.orientation s := by
  rw [orientation_def]
  exact (X.isPseudomanifold s).exists_span_singleton_eq_relativeTopCycles

/-- The orientation module of a stratum is a free `ℤ`-module. -/
instance free_orientation (s : X.Idx) : Module.Free ℤ (X.orientation s) := by
  rw [orientation_def]
  exact (X.isPseudomanifold s).free_relativeTopCycles

/-- The orientation module of a stratum has rank one. -/
@[simp]
theorem finrank_orientation (s : X.Idx) : Module.finrank ℤ (X.orientation s) = 1 := by
  rw [orientation_def]
  exact (X.isPseudomanifold s).finrank_relativeTopCycles

/-- The orientation module of a stratum is a finitely generated `ℤ`-module. -/
instance finite_orientation (s : X.Idx) : Module.Finite ℤ (X.orientation s) :=
  Module.finite_of_finrank_eq_succ (finrank_orientation s)

/-! ### Product strata -/

section Prod

open TensorProduct OrderedSimplicialChain

variable {X Y : PLCell.{u}}

variable (X Y) in
/-- The orientation module of the stratum `(s, t)` of the product cell `X.prod Y` is the tensor
product of the orientation modules of `s` and `t`: the `ℤ`-linear isomorphism that sends `z ⊗ w`
to the Eilenberg–Zilber shuffle product of the relative top cycles `z` and `w`
(`PLCell.toFinsetFinsupp_orientationProd_tmul`). It is
`PreAbstractSimplicialComplex.IsPseudomanifold.relativeTopCyclesTensorEquiv` for the subcomplexes
of `s` and `t`, whose staircase product is the subcomplex of `(s, t)`. -/
def orientationProd (s : X.Idx) (t : Y.Idx) :
    X.orientation s ⊗[ℤ] Y.orientation t ≃ₗ[ℤ]
      (X.prod Y).orientation ((s, t) : (X.prod Y).Idx) :=
  (X.isPseudomanifold s).relativeTopCyclesTensorEquiv (Y.isPseudomanifold t)

/-- Read as relative top cycles (`PLCell.orientation_def`), the image of `z ⊗ w` under
`PLCell.orientationProd` is the image of `z ⊗ w` under
`PreAbstractSimplicialComplex.IsPseudomanifold.relativeTopCyclesTensorEquiv` for the subcomplexes
of `s` and `t`. -/
theorem ofEq_orientationProd_tmul {s : X.Idx} {t : Y.Idx} (z : X.orientation s)
    (w : Y.orientation t) :
    LinearEquiv.ofEq _ _ (orientation_def (X := X.prod Y) (s, t))
        (X.orientationProd Y s t (z ⊗ₜ w)) =
      (X.isPseudomanifold s).relativeTopCyclesTensorEquiv (Y.isPseudomanifold t)
        (LinearEquiv.ofEq _ _ (orientation_def s) z ⊗ₜ
          LinearEquiv.ofEq _ _ (orientation_def t) w) :=
  (rfl)

/-- As a function on finite sets of vertices, the image of `z ⊗ w` under `PLCell.orientationProd`
is the signed staircase product of the functions of `z` and `w`. -/
theorem toFinsetFinsupp_orientationProd_tmul {s : X.Idx} {t : Y.Idx} (z : X.orientation s)
    (w : Y.orientation t) :
    toFinsetFinsupp ℤ ((X.prod Y).dim (s, t)) (X.orientationProd Y s t (z ⊗ₜ w)).val =
      SymplecticGeometry.staircaseProd (toFinsetFinsupp ℤ (X.dim s) z.val)
        (toFinsetFinsupp ℤ (Y.dim t) w.val) :=
  IsPseudomanifold.toFinsetFinsupp_relativeTopCyclesTensorEquiv_tmul _ _ z w

end Prod

/-! ### Examples -/

/-- The orientation module of the face `V` of the standard simplex on `ι` is spanned by the cell
of `V` itself, with coefficient `1`. -/
theorem stdSimplex_orientation {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]
    (V : (stdSimplex ι).Idx) :
    (stdSimplex ι).orientation V =
      Submodule.span ℤ {Finsupp.single (simplexTopCell (k := (stdSimplex ι).dim V)
        (Nat.sub_add_cancel V.property.card_pos).symm) 1} :=
  -- `(stdSimplex ι).subcomplex V` is `simplex V.val` by definition (`stdSimplex_subcomplex`); it
  -- is matched by unification, since a rewrite would change the type of the chains.
  (orientation_def V).trans (span_single_simplexTopCell_eq_relativeTopCycles _).symm

section StdSimplex

variable {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]

/-- The **standard generator** of the orientation module of the face `V` of the standard simplex
on `ι`: the cell of `V` itself, its vertices in increasing order, with coefficient `1`. -/
def stdSimplexOrientation (V : (stdSimplex ι).Idx) : (stdSimplex ι).orientation V :=
  ⟨Finsupp.single (simplexTopCell (k := (stdSimplex ι).dim V)
      (Nat.sub_add_cancel V.property.card_pos).symm) 1,
    (stdSimplex_orientation V).ge (Submodule.mem_span_singleton_self _)⟩

/-- The standard generator of the orientation module of `V` is the cell of `V` with
coefficient `1`. -/
theorem coe_stdSimplexOrientation (V : (stdSimplex ι).Idx) :
    (stdSimplexOrientation V).val = Finsupp.single (simplexTopCell (k := (stdSimplex ι).dim V)
      (Nat.sub_add_cancel V.property.card_pos).symm) 1 :=
  (rfl)

/-- As a function on finite sets of vertices, the standard generator of the orientation module
of `V` is `1` at `V` and `0` elsewhere. -/
theorem toFinsetFinsupp_stdSimplexOrientation (V : (stdSimplex ι).Idx) :
    OrderedSimplicialChain.toFinsetFinsupp ℤ ((stdSimplex ι).dim V)
        (stdSimplexOrientation V).val = Finsupp.single V.val 1 := by
  rw [coe_stdSimplexOrientation, OrderedSimplicialChain.toFinsetFinsupp_single,
    simplexTopCell_val_val]

/-- `PLCell.toFinsetFinsupp_stdSimplexOrientation` for a face `V` of the standard `n`-simplex
`PLCell.simplex n`: as a function on finite sets of vertices, the standard generator of the
orientation module of `V` is `1` at `V` and `0` elsewhere. -/
theorem toFinsetFinsupp_stdSimplexOrientation_simplex {n : ℕ} (V : (simplex.{u} n).Idx) :
    OrderedSimplicialChain.toFinsetFinsupp ℤ ((simplex.{u} n).dim V)
        (stdSimplexOrientation V).val = Finsupp.single V.val 1 :=
  -- `simplex n` is `stdSimplex (ULift (Fin (n + 1)))` by definition (`simplex_eq_stdSimplex`);
  -- the general lemma is matched by unification, since a rewrite would change the type of `V`.
  toFinsetFinsupp_stdSimplexOrientation V

/-- Every element of the orientation module of the face `V` of the standard simplex is an integral
multiple of the standard generator. -/
theorem exists_zsmul_stdSimplexOrientation_eq {V : (stdSimplex ι).Idx}
    (z : (stdSimplex ι).orientation V) : ∃ k : ℤ, k • stdSimplexOrientation V = z := by
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp ((stdSimplex_orientation V).le z.property)
  exact ⟨k, Subtype.ext hk⟩

/-- The standard generator spans the orientation module of the face `V` of the standard
simplex. -/
theorem span_stdSimplexOrientation (V : (stdSimplex ι).Idx) :
    Submodule.span ℤ {stdSimplexOrientation V} = ⊤ :=
  Submodule.eq_top_iff'.mpr fun z ↦ Submodule.mem_span_singleton.mpr
    (exists_zsmul_stdSimplexOrientation_eq z)

/-- An integral multiple of the standard generator vanishes only for the coefficient `0`. -/
theorem zsmul_stdSimplexOrientation_eq_zero_iff {V : (stdSimplex ι).Idx} {k : ℤ} :
    k • stdSimplexOrientation V = 0 ↔ k = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_smul]⟩
  have h' := congrArg Subtype.val h
  rwa [Submodule.coe_smul, coe_stdSimplexOrientation, Finsupp.smul_single_one,
    Submodule.coe_zero, Finsupp.single_eq_zero] at h'

/-- The standard generator of the orientation module of the face `V` of the standard simplex is
not zero. -/
theorem stdSimplexOrientation_ne_zero (V : (stdSimplex ι).Idx) : stdSimplexOrientation V ≠ 0 :=
  fun h ↦ one_ne_zero (zsmul_stdSimplexOrientation_eq_zero_iff.mp ((one_smul ℤ _).trans h))

/-- The orientation module of the face `V` of the standard simplex is free of rank one on the
standard generator: `k` goes to `k` times `PLCell.stdSimplexOrientation V`. -/
def stdSimplexOrientationEquiv (V : (stdSimplex ι).Idx) :
    ℤ ≃ₗ[ℤ] (stdSimplex ι).orientation V :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _ (stdSimplexOrientation V))
    ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun _ h ↦
      zsmul_stdSimplexOrientation_eq_zero_iff.mp h), fun z ↦
      exists_zsmul_stdSimplexOrientation_eq z⟩

/-- The isomorphism `PLCell.stdSimplexOrientationEquiv` sends `k` to `k` times the standard
generator. -/
theorem stdSimplexOrientationEquiv_apply (V : (stdSimplex ι).Idx) (k : ℤ) :
    stdSimplexOrientationEquiv V k = k • stdSimplexOrientation V :=
  (rfl)

/-- The inverse of `PLCell.stdSimplexOrientationEquiv V` sends the standard generator to `1`. -/
@[simp]
theorem stdSimplexOrientationEquiv_symm_stdSimplexOrientation (V : (stdSimplex ι).Idx) :
    (stdSimplexOrientationEquiv V).symm (stdSimplexOrientation V) = 1 := by
  rw [LinearEquiv.symm_apply_eq, stdSimplexOrientationEquiv_apply, one_smul]

end StdSimplex

/-- The orientation module of the model circle is the module of integral `1`-cycles of the
boundary of the standard `2`-simplex: its boundary subcomplex is void. -/
theorem circle_orientation (s : circle.Idx) :
    circle.orientation s = LinearMap.ker (OrderedSimplicialChain.boundary ℤ 0) := by
  -- `circle.dim s` is `0 + 1` by definition (`circle_dim`); it is matched by unification, since a
  -- rewrite would change the type of the chains. Likewise `circle.subcomplex s` is the complex
  -- of `standardSuccSimplexBoundary 1` by definition (`circle_subcomplex`).
  refine (orientation_def s).trans ((relativeTopCycles_succ_eq_comap _ _ 0).trans ?_)
  have h : (circle.subcomplex s).pseudomanifoldBoundary (0 + 1) = ⊥ :=
    pseudomanifoldBoundary_standardSuccSimplexBoundary_one
  rw [h, OrderedSimplicialChain.supportedOn_bot, Submodule.comap_bot]

section ProdCircle

open TensorProduct

/-- The product orientation `z ⊗ w` of an orientation `z` of the greatest stratum of a cell `X`
with a fixed orientation `w` of the model circle, as a `ℤ`-linear map in `z` to the orientation
module of the greatest stratum of `X.prod circle`. -/
def orientationProdCircle (X : PLCell.{0}) (w : circle.orientation ⊤) :
    X.orientation ⊤ →ₗ[ℤ] (X.prod circle).orientation ⊤ :=
  (X.orientationProd circle ⊤ ⊤).toLinearMap ∘ₗ (TensorProduct.mk ℤ _ _).flip w

/-- `PLCell.orientationProdCircle X w` sends `z` to the product orientation `z ⊗ w`. -/
theorem orientationProdCircle_apply (X : PLCell.{0}) (w : circle.orientation ⊤)
    (z : X.orientation ⊤) :
    X.orientationProdCircle w z = X.orientationProd circle ⊤ ⊤ (z ⊗ₜ w) :=
  (rfl)

end ProdCircle

end PLCell

end SymplecticGeometry

end
