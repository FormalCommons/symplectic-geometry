/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Path
public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedRestrict

/-!
# Composites of coboundaries along chains of strata

Let `σ : M → S` be a stratification with a dimension function `dim : S → ℤ`, and let
`L : SymplecticGeometry.StratumLines σ dim C` be coefficient lines on its strata. Each pair of
strata `s < t` with `dim t = dim s + 1` has a coboundary `L.line s ≅ L.line t`. This file
composes them along a chain of strata `s₀ < s₁ < ⋯ < sₖ` in which each dimension is one more
than the one before, as in the induction of Pardon's proof of Proposition 6.2.3, which goes up
such a chain from the stratum of a point to a stratum of top dimension.

* `SymplecticGeometry.DimStep dim`: a copy of `S` with the quiver that has one arrow `s ⟶ t`
  exactly when `s < t` and `dim t = dim s + 1`. A chain of strata as above is a path
  (`Quiver.Path`) in it; this keeps both ends of the chain in its type, so that the composite
  below is an isomorphism between the lines of the two ends with no transport. The stratum of a
  vertex and the vertex of a stratum are `SymplecticGeometry.DimStep.stratum` and
  `SymplecticGeometry.DimStep.of`; they and `SymplecticGeometry.DimStep.map` are reducible, so
  that `rw` and `simp` see the lines of the ends of a chain and of its image as those of `S`. A
  strictly monotone map `f : S → S'` that preserves the dimensions gives a prefunctor
  `SymplecticGeometry.DimStep.map`, which carries the chains of `S` to chains of `S'` by
  `Prefunctor.mapPath`. The strata increase along a path (`SymplecticGeometry.DimStep.le_of_path`).
* `SymplecticGeometry.StratumLines.coboundaryPath L p`: the composite of the coboundaries of `L`
  along a path `p`, an isomorphism from the line of its source to the line of its target. It is
  the identity on the empty path (`SymplecticGeometry.StratumLines.coboundaryPath_nil`), adding an
  arrow `t ⟶ u` at the end composes it with the coboundary `L.coboundary`
  (`SymplecticGeometry.StratumLines.coboundaryPath_cons`), and it takes the composition of paths
  to the composition of isomorphisms (`SymplecticGeometry.StratumLines.coboundaryPath_comp`).
* For a set `T` of strata, the composite for the lines `L.restrictPreimage T` of the
  stratification of `σ ⁻¹' T` by `T` along a chain of strata in `T` is the composite for `L`
  along the same chain read in `S`
  (`SymplecticGeometry.StratumLines.restrictPreimage_coboundaryPath`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), proof of Proposition 6.2.3][Pardon2016]
-/

public section

open CategoryTheory

universe w v u

namespace SymplecticGeometry

/-- A copy of a type `S` of strata, with a dimension function `dim : S → ℤ`, on which the quiver
has one arrow `s ⟶ t` exactly when `s < t` and `dim t = dim s + 1`. Its paths are the chains of
strata in which each dimension is one more than the one before. -/
@[expose]
def DimStep {S : Type*} [LT S] (_dim : S → ℤ) : Type _ :=
  S

namespace DimStep

section LT

variable {S : Type*} [LT S] {dim : S → ℤ}

variable (dim) in
/-- A stratum, as a vertex of `DimStep dim`. It is reducible, as are `DimStep.stratum` and
`DimStep.map`, so that the line `L.line (of dim s).stratum` of a vertex is seen as `L.line s`. -/
@[expose, reducible]
def of (s : S) : DimStep dim :=
  s

/-- The stratum of a vertex of `DimStep dim`. -/
@[expose, reducible]
def stratum (a : DimStep dim) : S :=
  a

instance : Quiver (DimStep dim) where
  Hom a b := PLift (a.stratum < b.stratum ∧ dim b.stratum = dim a.stratum + 1)

/-- The arrow `a ⟶ b` of `DimStep dim` for `a.stratum < b.stratum` with
`dim b.stratum = dim a.stratum + 1`. -/
def homMk {a b : DimStep dim} (hab : a.stratum < b.stratum)
    (hdim : dim b.stratum = dim a.stratum + 1) : a ⟶ b :=
  PLift.up ⟨hab, hdim⟩

theorem lt_of_hom {a b : DimStep dim} (e : a ⟶ b) : a.stratum < b.stratum :=
  e.down.1

theorem dim_eq_of_hom {a b : DimStep dim} (e : a ⟶ b) : dim b.stratum = dim a.stratum + 1 :=
  e.down.2

instance (a b : DimStep dim) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (PLift _))

end LT

variable {S : Type*} [Preorder S] {dim : S → ℤ} {S' : Type*} [Preorder S'] {dim' : S' → ℤ}

/-- The strata along a path of `DimStep dim` increase: the stratum of its source lies below that of
its target. -/
theorem le_of_path {a b : DimStep dim} : Quiver.Path a b → a.stratum ≤ b.stratum
  | .nil => le_rfl
  | .cons p e => (le_of_path p).trans (lt_of_hom e).le

/-- The prefunctor `DimStep dim ⥤q DimStep dim'` of a strictly monotone map `f : S → S'` that
preserves the dimensions. -/
@[expose, reducible]
def map (f : S → S') (hf : StrictMono f) (hdim : ∀ s, dim' (f s) = dim s) :
    DimStep dim ⥤q DimStep dim' where
  obj a := of dim' (f a.stratum)
  map e := homMk (hf (lt_of_hom e)) (by simp only [hdim, dim_eq_of_hom e])

end DimStep

variable {S : Type} [PartialOrder S] {dim : S → ℤ} {C : Type u} [Category.{v} C] [Preadditive C]
  {M : Type w} {σ : M → S}

namespace StratumLines

variable (L : StratumLines σ dim C)

/-- The composite of the coboundaries of `L` along a chain of strata, a path `p` from `a` to `b`
in `DimStep dim`: an isomorphism from the line of the stratum of `a` to the line of the stratum
of `b`. -/
def coboundaryPath {a : DimStep dim} :
    ∀ {b : DimStep dim}, Quiver.Path a b → (L.line a.stratum ≅ L.line b.stratum)
  | _, .nil => Iso.refl _
  | _, .cons p e =>
    coboundaryPath p ≪≫ L.coboundary (DimStep.lt_of_hom e) (DimStep.dim_eq_of_hom e)

/-- The composite of the coboundaries along the empty chain is the identity. -/
@[simp]
theorem coboundaryPath_nil (a : DimStep dim) :
    L.coboundaryPath (Quiver.Path.nil : Quiver.Path a a) = Iso.refl _ :=
  (rfl)

/-- Adding an arrow `b ⟶ c` at the top of a chain from `a` to `b` composes the composite of the
coboundaries along it with the coboundary from the stratum of `b` to that of `c`. -/
@[simp]
theorem coboundaryPath_cons {a b c : DimStep dim} (p : Quiver.Path a b) (e : b ⟶ c) :
    L.coboundaryPath (p.cons e) =
      L.coboundaryPath p ≪≫ L.coboundary (DimStep.lt_of_hom e) (DimStep.dim_eq_of_hom e) :=
  (rfl)

/-- The composite of the coboundaries along a single arrow `a ⟶ b` is the coboundary. -/
@[simp]
theorem coboundaryPath_toPath {a b : DimStep dim} (e : a ⟶ b) :
    L.coboundaryPath e.toPath = L.coboundary (DimStep.lt_of_hom e) (DimStep.dim_eq_of_hom e) := by
  simp [Quiver.Hom.toPath]

/-- The composite of the coboundaries along two consecutive chains is the composite of the two
composites. -/
@[simp]
theorem coboundaryPath_comp {a b : DimStep dim} (p : Quiver.Path a b) :
    ∀ {c : DimStep dim} (q : Quiver.Path b c),
      L.coboundaryPath (p.comp q) = L.coboundaryPath p ≪≫ L.coboundaryPath q
  | _, .nil => by simp
  | _, .cons q e => by simp [coboundaryPath_comp p q]

/-- For a set `T` of strata, the composite of the coboundaries of the restricted lines
`L.restrictPreimage T` along a chain of strata in `T` is the composite of the coboundaries of `L`
along the same chain, read in `S`. -/
@[simp]
theorem restrictPreimage_coboundaryPath (T : Set S) {a : DimStep (fun t : T ↦ dim t)} :
    ∀ {b : DimStep (fun t : T ↦ dim t)} (p : Quiver.Path a b),
      (L.restrictPreimage T).coboundaryPath p =
        L.coboundaryPath ((DimStep.map Subtype.val (Subtype.val_strictMono _)
          fun _ ↦ rfl).mapPath p)
  | _, .nil => by simp
  | _, .cons p e => by simp [restrictPreimage_coboundaryPath T p]

end StratumLines

end SymplecticGeometry

end
