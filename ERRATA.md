# Errata and differences

Errors found in the plan and in the sources it cites while formalizing them,
and the places where the library knowingly differs from the plan or from a
source although no error has been shown; and what the library does about
each. `AGENTS.md` says when to add an entry, in *Errors in the plan and its
sources* and *Differences from the plan and its sources*.

Every entry has a kind:

- `error`: an error that is shown here, by a counterexample or by the step
  that is false or does not follow. Only an entry of this kind corrects the
  plan.
- `reported error`: a result that the library avoids because an issue, a
  comment or a design says that it is wrong, and that nobody has shown to be
  wrong here. It is a report, not a finding of the library.
- `difference`: the library states less than a source's result, or a
  statement that is not comparable with it; or it gave up a step or a route
  of a source or of the plan that it could not justify; or it does not use
  a convention of the plan. No error is claimed.

An entry without a **Kind** line was added before the kinds existed, and may
lack **Compared with**. Read it by what it says: as an `error` only if it
shows one.

There is a section for each page that the plan had while it was a
repository of pages, headed with the page's file name, such as
`## atlas/linear-symplectic-geometry.md`, in the order of the table of
those pages in `AGENTS.md`. After them comes `## Items of the plan`, for
entries on items of the plan that no page's section covers, and
`## Other sources` last, for entries on sources that none of these covers.
Add a missing section in its place in that order. A section can begin with the
line `**Sources not read:** Key1, Key2.`, with the keys that the library
cites the sources with;
`AGENTS.md` says which sources it lists (*Differences from the plan and its
sources*). Within a section, entries go in alphabetical order of their
titles, ignoring case, with a blank line between them, so that two pull
requests conflict only when their entries land in the same place.

Each entry has this form:

```markdown
### <A short title>

- **Kind:** `error`, `reported error` or `difference`.
- **Where:** the plan's item: its tag, its title, and the statement with
  its revision, such as `21FF4` *Flow category diagram*, statement
  `C7JTZ@1`; for an entry on a former page, the page and milestone; or the
  source and its location.
- **Error:** for an `error`: what the plan or the source says, in your own
  words for the atlas, which is private and must not be quoted, or quoted
  for a published source; and why that is wrong: a counterexample, or the
  step that is false or does not follow.
- **Report:** for a `reported error`, in place of **Error**: what is said to
  be wrong, where that was said, what has been checked and what has not,
  and how the library avoids the result.
- **Difference:** for a `difference`, in place of **Error**: what the plan
  or the source states or does, what the library states or does instead,
  naming the declarations, and why.
- **Fix:** for an `error`: what the library proves instead, or the route it
  takes, naming the declarations.
  Or, while there is none, **Unresolved:** the routes tried, and where each
  failed.
- **Compared with:** the source itself, named by the library's key for it,
  in a copy that counts (`AGENTS.md`: one that is legally free to read, or
  one that the plan links); or an account of
  it, and where that is; or, where no such copy was found, what is
  generally known of the result; or the plan alone. Where the source was
  not read, the entry says so.
- **Issue:** #<number>.
```

## atlas/linear-symplectic-geometry.md

**Sources not read:** McDuffSalamon2017.

### Circle connection forms are real one-forms

- **Kind:** `difference`.
- **Where:** `atlas/linear-symplectic-geometry.md`, *Chern–Weil formula for
  circle bundles over surfaces*.
- **Difference:** the plan takes a connection on the unit circle bundle $P$
  to be a form $A\in\Omega^1(P,i\mathbb{R})$, so that its curvature $F_A$ and
  the forms $\tau$ of the converse are $i\mathbb{R}$-valued 2-forms on
  $\Sigma$. The library uses real forms only, since Tau Ceti integrates real
  forms: a connection form is a real 1-form $\alpha$ on $P$, with $A=i\alpha$
  (`SymplecticGeometry.IsCircleConnectionForm`), normalized to be $1$ on the
  fundamental vector field of `TauCeti.circleGroupLieAlgebraGenerator`, the
  velocity at $0$ of `Circle.exp`, $t\mapsto e^{it}$; its curvature
  `IsCircleConnectionForm.curvature` is the real 2-form $f$ with $F_A=if$.
  The milestone
  `SymplecticGeometry.Bundle.chernNumber_eq_integral_curvature_and_exists`
  therefore states $c_1=-(2\pi)^{-1}\int_\Sigma f$, and its converse for a
  real 2-form $\sigma$ with $\int_\Sigma\sigma=-2\pi c_1$. To translate, put
  $A=i\alpha$, $F_A=if$ and $\tau=i\sigma$: then
  $\frac{i}{2\pi}\int F_A=-\frac{1}{2\pi}\int f$, and
  $\int\tau=-2\pi i\,c_1$ becomes $\int\sigma=-2\pi c_1$. The Chern number
  there is taken for the homological orientation given by the smooth
  orientation of $\Sigma$
  (`TauCeti.Manifold.Orientation.toHomologicalOrientation`); for $TS^2$, with
  the orientation of the complex structure of $S^2$, both sides are $2$
  (*Conventions* and `ChernWeil.lean` in `design/first-chern-number.md`).
- **Compared with:** the plan alone, and the *Conventions* of
  `design/first-chern-number.md`; McDuffSalamon2017, Theorem 2.7.4, was read
  in no copy.
- **Issue:** #16165.

### Complex structures on the zero space form one component

- **Kind:** `error`.
- **Where:** `atlas/linear-symplectic-geometry.md`, *Linear complex
  structures are standard*.
- **Error:** the milestone says, with no bound on $n$, that the space of
  linear complex structures on $\mathbb{R}^{2n}$ has two connected
  components. For $n=0$ this is false: the zero space carries exactly one
  complex structure, the zero map (its square is $0=-\mathbb{1}$), so the
  space is a single point and has one component. The quotient
  $\mathrm{GL}(0,\mathbb{R})/\mathrm{GL}(0,\mathbb{C})$ is a point too.
- **Fix:** `nat_card_connectedComponents_almostComplexStructure_stdSpace`
  counts two components for `Nonempty ι`, the generality in which the book's
  argument works, and the milestone `complexStructures_classification` has
  the hypothesis `n ≠ 0` in its third conjunct. The counterexample is
  `nat_card_connectedComponents_almostComplexStructure_stdSpace_of_isEmpty`:
  for empty `ι` the count is one. The other conclusions of the milestone are
  stated for every $n$ (`design/linear-complex-structures.md`).
- **Compared with:** the plan alone; McDuffSalamon2017, Propositions 2.5.1
  and 2.5.2, was read in no copy.
- **Issue:** #16, #16158.

### Crossing form: no identification of the tangent space with quadratic forms

- **Kind:** `difference`.
- **Where:** `atlas/linear-symplectic-geometry.md`, *Maslov index for paths
  of Lagrangian subspaces*, the quadratic form $Q_t$; [RobbinSalamon1993],
  Theorem 1.1.
- **Difference:** Robbin–Salamon read the form $Q$ that a curve
  $\Lambda(t)$ with $\Lambda(0)=\Lambda$ induces on $\Lambda$ as the image
  of its velocity under an identification of the tangent space
  $T_\Lambda\mathcal{L}(n)$ with the quadratic forms on $\Lambda$, which they
  announce just before Theorem 1.1 and define through it. The library does
  not set up that identification. It defines $Q$ by the frame expression
  of part (2) of the theorem:
  `SymplecticGeometry.lagrangianCrossingForm Z Z' V` is
  $u\mapsto\omega_0(Zu,Z'u)$ on the $u$ with $Zu\in V$
  (`LinearAlgebra/Symplectic/Lagrangian/Maslov/Crossing/Form.lean`). It
  proves that this does not depend on the frame
  (`SymplecticGeometry.lagrangianCrossingForm_mul_apply`, a conjunct of the
  milestone theorem
  `SymplecticGeometry.pathMaslovIndex_eq_crossing_sum_and_properties`, and
  `lagrangianCrossingForm_mul_equivalent`), part (3) up to isometry
  (`lagrangianCrossingForm_symplectic_mul_equivalent`), and part (1): the
  form defined through a complement $W$ of $\Lambda$,
  `SymplecticGeometry.complementCrossingForm`, equals the frame expression
  for every complement, Lagrangian or not
  (`complementCrossingForm_eq_lagrangianCrossingForm`), so it does not depend
  on $W$. The library's form is a function on $\Lambda$ attached to a path
  with a differentiable frame, not a function of a tangent vector of
  $\mathcal{L}(n)$. The milestone's statement, which asks for the frame
  expression and its independence of the frame, is met.
- **Compared with:** the source itself: Theorem 1.1, its three parts and
  its proof, and the sentence before it, read in the preprint of
  [RobbinSalamon1993] dated August 1992, which the plan links in the
  text of the milestone and so counts (`AGENTS.md`); by the plan, its
  numbering is that of the published version. #16379 first wrote the
  account from that copy; #16533 compared part (1) with the earlier text
  of this entry; #21474 checked the whole account, part (1) included,
  against the preprint again. The published version was not read.
- **Issue:** #16379, #16533, #21474.

### Hörmander index: only its independence of the path

- **Kind:** `difference`.
- **Where:** `atlas/linear-symplectic-geometry.md`, *Maslov index for paths
  of Lagrangian subspaces*, the property on the dependence on the reference
  Lagrangian; [RobbinSalamon1993], Theorem 3.5.
- **Difference:** Theorem 3.5 of Robbin–Salamon has three parts. Part (1)
  says that $s(V_0,V_1;\Lambda_0,\Lambda_1)=\mu(\Lambda,V_1)-\mu(\Lambda,V_0)$
  does not depend on the path $\Lambda$ from $\Lambda_0$ to $\Lambda_1$;
  part (2) is the antisymmetry
  $s(\Lambda_0,\Lambda_1;V_0,V_1)=-s(V_0,V_1;\Lambda_0,\Lambda_1)$; part (3)
  gives, for $V_j=\mathrm{Gr}(A_j)$ and $\Lambda_j=\mathrm{Gr}(B_j)$ with
  $A_j$, $B_j$ symmetric, the value
  $\tfrac12\operatorname{sign}(B_1-A_1)-\tfrac12\operatorname{sign}(B_0-A_1)
  -\tfrac12\operatorname{sign}(B_1-A_0)+\tfrac12\operatorname{sign}(B_0-A_0)$.
  The milestone asks for part (1) only, and the library proves part (1)
  only:
  `SymplecticGeometry.LagrangianGrassmannian.pathMaslovIndex_sub_pathMaslovIndex`
  (`LinearAlgebra/Symplectic/Lagrangian/Maslov/Path/Naturality.lean`), a
  conjunct of the milestone theorem
  `SymplecticGeometry.pathMaslovIndex_eq_crossing_sum_and_properties`. Neither
  the library nor `design/maslov-index.md` defines $s$ as a function of four
  Lagrangians, or proves parts (2) and (3). The milestone's statement is met;
  the rest of Theorem 3.5 is not.
- **Compared with:** the source itself: Theorem 3.5 and its proof, read in
  the preprint of [RobbinSalamon1993] dated August 1992, which the plan
  links in the text of the milestone and so counts (`AGENTS.md`); by the
  plan, its numbering is that of the published version. #21474 checked the
  account of the three parts above against it again. The published version
  was not read.
- **Issue:** #16155, #16278, #21474.

### Maslov indices along a splitting are paired with the boundary class

- **Kind:** `difference`.
- **Where:** `atlas/linear-symplectic-geometry.md`, *First Chern number of
  symplectic vector bundles over surfaces*: its formula for $c_1$ through the
  splitting $\Sigma=\Sigma_1\cup_C\Sigma_2$; also the extension lemma for maps
  $\partial\Sigma\to\mathrm{Sp}(2n)$.
- **Difference:** the plan adds up the Maslov indices of the transition
  loops $\Psi=\Phi_1^{-1}\Phi_2$ along the components of $C$, each run
  through in the direction that $\Sigma_1$ induces on its boundary, and its
  extension lemma asks for $\deg(\rho\circ\Psi)=0$ along $\partial\Sigma$ run
  through in the same way. Tau Ceti has the pieces this needs: the induced
  orientation of a boundary (`TauCeti.boundaryOrientation`), the boundary
  orientation `TauCeti.HomologicalOrientation.boundary`, whose fundamental
  class is the boundary of the relative fundamental class
  (`TauCeti.HomologicalOrientation.fundamentalClass_boundary`), and the
  parametrization of a compact connected oriented 1-manifold without
  boundary by `Circle`
  (`TauCeti.exists_diffeomorph_circle_apply_one_eq_and_isOrientationPreservingAt`).
  The library's main forms use the boundary Maslov index
  (`TauCeti.HomologicalOrientation.boundaryMaslovIndex`, with its forms
  `TauCeti.HomologicalOrientation.sublevelBoundaryMaslovIndex` and
  `TauCeti.Manifold.Orientation.boundaryMaslovIndex`): the degree of
  $\rho\circ\Psi$ paired with the boundary class of the relative fundamental
  class of $(\Sigma_1,C)$. A splitting is given by a smooth
  $g:\Sigma\to\mathbb{R}$ with regular value $0$, with $\Sigma_1=\{g\le0\}$
  and $\Sigma_2=\{g\ge0\}$
  (`SymplecticGeometry.Bundle.symplecticChernNumber_eq_boundaryMaslovIndex`),
  and the extension lemma
  (`TauCeti.Manifold.Orientation.exists_extension_iff_boundaryMaslovIndex_eq_zero`)
  is stated for a compact connected surface over `𝓡∂ 2` with an orientation
  of its interior. Both are also stated with the plan's sum. For a smooth
  orientation of $\Sigma$,
  `SymplecticGeometry.Bundle.symplecticChernNumber_eq_sum_maslovIndex`
  writes the number as the sum of the Maslov indices of $\Psi$ along loops
  `Circle → ∂Σ₁` that are open embeddings with disjoint ranges covering the
  boundary of $\Sigma_1$, given Tau Ceti's structure of a surface with
  boundary (`TauCeti.scalarRegularSublevelChartedSpace`), and that preserve
  orientation for the boundary orientation of
  `TauCeti.Manifold.Orientation.scalarRegularSublevel`. For a surface with
  boundary and an orientation of the whole surface,
  `TauCeti.Manifold.Orientation.boundaryMaslovIndex_interior_eq_sum` writes
  the boundary Maslov index as the same kind of sum over loops `Circle → ∂S`,
  and `TauCeti.Manifold.Orientation.exists_extension_iff_sum_maslovIndex_eq_zero`
  is the extension lemma with that sum. These take the loops as hypotheses,
  and `TauCeti.exists_circle_parametrization_boundary_isOrientationPreservingAt`
  shows that such loops exist, on $\Sigma_1$ as on any compact surface with
  boundary. What remains of the difference: the library does not prove that
  every splitting along a smooth separating curve comes from such a $g$, so
  the splitting formula covers splittings by a regular level set and, in
  the disc clutching formula
  `SymplecticGeometry.Bundle.symplecticChernNumber_eq_sum_maslovIndex_clutching`
  (`ChernNumber/Clutching.lean`), splittings of a compact surface with a
  homological orientation into a finite union of coordinate discs with
  pairwise disjoint closed discs and the complement of the open discs,
  given with no function $g$; it takes symplectic frames on
  both pieces and sums the Maslov indices of the transition loops on the
  boundary circles. Splittings along other separating curves are not
  covered. The
  extension lemma does not ask for a nonempty boundary, which only makes it
  more general.
- **Compared with:** the plan alone, and `Splitting.lean` and
  `Extension.lean` in `design/first-chern-number.md`; McDuffSalamon2017,
  Theorem 2.7.1 and Lemma 2.7.3, was read in no copy.
- **Issue:** #16165, #16769, #17048.

### The fundamental group of U(n) in dimension zero

- **Kind:** `error`.
- **Where:** `atlas/linear-symplectic-geometry.md`, *Fundamental group of the
  unitary group*.
- **Error:** the milestone asserts, with no bound on $n$, that the complex
  determinant induces an isomorphism from $\pi_1(\mathrm{U}(n))$ onto
  $\pi_1(S^1)\cong\mathbb{Z}$, and that $\pi_1(\mathrm{Sp}(2n))\cong\mathbb{Z}$.
  For $n=0$ this is false: `Matrix.unitaryGroup (Fin 0) ℂ` and
  `Matrix.symplecticGroup (Fin 0) ℝ` each have one element (the empty matrix),
  so their fundamental groups are trivial, while $\pi_1(S^1)\cong\mathbb{Z}$.
- **Fix:** the *Unitary group topology* part of `DESIGN.md` states both
  isomorphisms for $n\ge1$, where the plan's proof route, through the
  fibrations of $\mathrm{U}(n)$ over $S^1$ and of $\mathrm{SU}(n)$ over
  $S^{2n-1}$, works; for $n=0$, next to them, the library proves that the
  fundamental groups are trivial, which is the counterexample. For the
  unitary group this is `Matrix.UnitaryGroup.bijective_fundamentalGroupMap_detCircle_and_simplyConnectedSpace`,
  stated for a nonempty index type, with the counterexample
  `Matrix.UnitaryGroup.not_bijective_fundamentalGroupMap_detCircle_of_isEmpty`
  (`Analysis/Matrix/UnitaryGroup/FundamentalGroup.lean`); that the fundamental
  group is trivial for an empty index type needs no new lemma, as instance
  search derives it from the group being a point. For the symplectic group it
  is `TauCeti.GLSymplectic.nonempty_fundamentalGroup_mulEquiv_int`, with the
  isomorphism induced by `TauCeti.GLSymplectic.maslovPhase`
  (`bijective_fundamentalGroupMap_maslovPhase`), stated for a nonempty index
  type, with the counterexample
  `TauCeti.GLSymplectic.not_bijective_fundamentalGroupMap_maslovPhase_of_isEmpty`
  (`Analysis/Matrix/SymplecticGroup/FundamentalGroup.lean`); again instance
  search shows that the fundamental group is trivial for an empty index type.
  The simple connectivity of
  $\mathrm{SU}(n)$ holds for every $n$.
- **Compared with:** the plan alone; the counterexample is checked in Lean.
  McDuffSalamon2017 (Proposition 2.2.6) was read in no copy.
- **Issue:** #4.

### The standard orientation of $\mathbb{R}^{2n}$ is read as the symplectic one

- **Kind:** `difference`.
- **Where:** `atlas/linear-symplectic-geometry.md`, *Linear complex
  structures are standard*, the description of the component of $J_0$.
- **Difference:** the plan describes the component of $J_0$ as the complex
  structures compatible with an orientation of $\mathbb{R}^{2n}$ that it calls
  standard. It fixes neither that orientation nor what compatibility means,
  that is, the order in which a basis adapted to $J$ lists its vectors.
  The library takes the interleaved order $(v_1,Jv_1,\dots,v_n,Jv_n)$ together
  with the symplectic orientation `(stdForm ι).orientation` (Tau Ceti's
  `TauCeti.SymplecticForm.orientation`), which is the orientation of the
  interleaved Darboux bases $(x_1,y_1,\dots,x_n,y_n)$; this is the fourth
  conjunct of `complexStructures_classification`, from
  `isPositivelyOriented_iff_orientation` and
  `connectedComponent_stdComplexStructure`. It is also the complex orientation
  that the identification $(x,y)\mapsto x+iy$ of the plan's conventions
  gives. The other natural pairing, the block order
  $(v_1,\dots,v_n,Jv_1,\dots,Jv_n)$ with the orientation of the coordinate
  basis $(x_1,\dots,x_n,y_1,\dots,y_n)$, describes the same component, since
  $J_0x_j=y_j$. The two orientations, and the two orders, differ by the sign
  $(-1)^{n(n-1)/2}$, so a statement in one convention translates into the
  other by changing both together; for $n=1$ they agree. Only a mix of the
  two conventions would leave out $J_0$, when $n\equiv2,3$ modulo $4$.
- **Compared with:** the plan alone, and decision 6 of
  `design/linear-complex-structures.md`; McDuffSalamon2017 was read in no
  copy.
- **Issue:** #16158.

## atlas/symplectic-manifolds.md

**Sources not read:** McDuffSalamon2017.

### Contact Hamiltonian flows are rescaled over all real times

- **Kind:** `difference`.
- **Where:** `atlas/symplectic-manifolds.md`, *Contact vector fields and
  contact Hamiltonians*, the clause on the flow of a smooth family $H_t$.
- **Difference:** the page states
  $\phi_t^*\alpha=\exp\bigl(\int_0^tR(H_s)\circ\phi_s\,ds\bigr)\alpha$
  wherever the flow from the identity is defined, and does not say over
  which times the family $H_t$ is given; the plan's other families, such as
  that of *Gray stability*, are over $[0,1]$. The library states the clause
  for a family over all of `ℝ`, a function `f : ℝ → M → ℝ` smooth on
  `ℝ × M`, with the maximal flow `TauCeti.timeDependentFlowOf` of the fields
  $X_{f_t}$ on its domain `TauCeti.timeDependentFlowDomain`
  (`TauCeti.SmoothForm.IsContactForm.contactVectorFields_correspondence`,
  from Tau Ceti's
  `TauCeti.SmoothForm.IsContactForm.mpullback_timeDependentFlowOf_contactHamiltonianVectorField`),
  because the library's isotopies over $[0,1]$, Tau Ceti's
  `TauCeti.Diffeotopy`, are defined at every time and point, and cannot
  express a flow that exists only on part of $[0,1]\times M$. If the
  plan's $H_t$ is a family over `ℝ`, the library's clause is the plan's.
  If it is a family over $[0,1]$ only, the library states nothing about
  it directly: such a family first has to be extended to a smooth family
  over `ℝ`, by
  `SymplecticGeometry.timeExtend` (smooth by `ContMDiff.timeExtend`), and
  the clause is then about the flow of that extension at times in $[0,1]$;
  the library defines no flow of a family over $[0,1]$ to compare it with.
  The plan's wording admits both readings.
- **Compared with:** the plan alone; McDuffSalamon2017, whose discussion of
  contact flows on p. 132 the page cites, was not read.
- **Issue:** #16203.

### The page and the plan's sign page use opposite signs

- **Kind:** `difference`.
- **Where:** the signs in which `atlas/symplectic-manifolds.md` states its
  milestones, among them *Symplectic vector fields and isotopy
  generators*, *Hamiltonian flows and the Poisson algebra*, *Hamiltonian
  isotopies and their composition*, *Canonical cotangent structure and
  cotangent lifts* and the milestones on symplectizations and on
  hypersurfaces of contact type; against `auxiliary/02-signs.md`.
- **Difference:** `auxiliary/02-signs.md` fixes, for every page, the
  usual bracket of vector fields, $\iota(X_H)\omega=-dH$,
  $\omega_{\mathrm{can}}=d\lambda_{\mathrm{can}}$ on $T^*L$, the
  symplectization $(\mathbb{R}\times M,d(e^t\alpha))$ and the contact form
  $\iota(Z)\omega|_M$ of a hypersurface of contact type, and asks a page
  whose source has other signs to restate it in these. The page instead
  states its milestones in McDuff–Salamon's signs: the bracket
  $[X,Y]_{\mathrm b}$, which is minus the usual one,
  $\iota(X_H)\omega=dH$, $\omega_{\mathrm{can}}=-d\lambda_{\mathrm{can}}$,
  $-d(e^s\alpha)$ for symplectizations, and $-i^*(\iota_Y\omega)$ for
  contact forms of hypersurfaces.
  The page does not say that it departs from the sign page, and the sign
  page names no page as an exception, so the plan is not consistent here.
  The library follows the milestones, which fix their own signs
  (`DESIGN.md`, *Manifolds, families and signs* and *Signs on
  `atlas/symplectic-manifolds.md`*): it writes them with Tau Ceti's and
  Mathlib's objects as they are, and makes no definition for a sign
  change. A statement of the page reads in the signs of
  `auxiliary/02-signs.md` as follows.
  - On a given symplectic manifold $(M,\omega)$, the page's $X_H$ and the
    page's bracket are minus those of the sign page: the sign page's
    $X_H$ is `TauCeti.SmoothTwoForm.hamiltonianVectorField` of $-H$, and
    the page's bracket is `-VectorField.mlieBracket`. Both pages define
    $\{F,G\}$ as $\omega(X_F,X_G)$, where the two signs cancel, so the
    Poisson brackets agree; and with each page's own bracket of vector
    fields, $F\mapsto X_F$ takes Poisson brackets to brackets on both.
    The contact form that the page gives a hypersurface transverse to a
    Liouville field $Z$ of $\omega$ is minus the sign page's; with Tau
    Ceti's `TauCeti.IsContactType`, whose primitive $\lambda$ satisfies
    $\iota_Z\omega=\lambda$, it is $-i^*\lambda$.
  - On cotangent bundles and symplectizations the page's symplectic form
    is minus the sign page's: Tau Ceti's
    `TauCeti.CotangentBundle.symplecticForm` is $-d\lambda_{\mathrm{can}}$
    (`TauCeti.CotangentBundle.symplecticForm_eq_neg_mextDeriv`), as on the
    page, and the page's $-d(e^s\alpha)$ is $-d$ of
    `TauCeti.SmoothForm.symplectization α`, which the sign page uses
    without the sign. On these, the Hamiltonian field of a function, the
    Liouville fields, the induced contact forms and the Reeb fields are
    the same under both, the orientation given by $\omega^n$ in dimension
    $2n$ changes by $(-1)^n$, and $(q,p)\mapsto(q,-p)$ carries one
    cotangent form to the other.
- **Compared with:** the plan alone, `atlas/symplectic-manifolds.md`
  and `auxiliary/02-signs.md`; McDuffSalamon2017, whose signs the page
  takes, was not read. The approving review of #420 first noted that the
  two pages disagree.
- **Issue:** #16190.

## atlas/almost-complex-structures.md

**Sources not read:** Chern1955, GriffithsHarris1978, McDuffSalamon2017.

### Chern classes over compact bases, Leray–Hirsch over a finite cover

- **Kind:** `difference`.
- **Where:** [Hatcher2017], Section 3.1, Theorem 3.2, which the module
  docstrings of `Topology/VectorBundle/Complex/ChernClass/Basic.lean`,
  `Naturality.lean` and `Whitney.lean` (part 33 *Chern classes*) credit;
  A. Hatcher, *Algebraic Topology*, Section 4.D, Theorem 4D.1, which the
  module docstring of `AlgebraicTopology/Cohomology/LerayHirsch/Bundle.lean`
  credits; Milnor–Stasheff, *Characteristic Classes*, §14, which
  `EulerClass.lean` and `FirstChernClass.lean` in the `ChernClass` folder
  credit for the top class and for $c_1$, and `Tensor.lean` and `Core.lean`
  there credit for $c_1$ of a tensor product of line bundles; Milnor–Stasheff,
  §16, which `Newton.lean` there credits for the Newton classes $s_j$;
  *The bases* in `design/chern-classes.md`.
- **Difference:** Hatcher's Theorem 3.2 gives, for every complex vector
  bundle over a paracompact base (the standing convention of his Chapter 3),
  classes $c_i(E)\in H^{2i}(B;\mathbb Z)$ that are natural, satisfy the
  Whitney sum formula, vanish above the rank and are normalized on the
  tautological line over $\mathbb CP^\infty$; and it says that these
  properties determine them. His Theorem 4D.1, the Leray–Hirsch theorem,
  holds for a fibre bundle over any base whose fibre has cohomology free
  and finitely generated in each degree.

  The library's Leray–Hirsch theorem, `TopCat.lerayHirsch_bijective` and
  `TopCat.integralLerayHirsch_bijective`, differs in two hypotheses. It
  assumes that finitely many of the trivializations `trivializationAt`
  cover the base. And in place of Hatcher's condition on the cohomology of
  the fibre it asks that the homology $H_d(F;k)$ be `Projective` in every
  degree (an instance argument) and `Module.Finite` in the degrees
  $d\le n$. Over $\mathbb Z$ neither condition is shown here to imply the
  other; for the fibre $\mathbb CP^{n-1}$, the only one part 33 uses, both
  hold.

  Its Chern classes `SymplecticGeometry.Bundle.chernClass` are defined over
  every base, and over every base $c_0=1$ and the classes above the rank
  vanish (`chernClass_zero`, `chernClass_eq_zero_of_finrank_lt`, and the
  lemmas on `totalChernClass` that follow from them). Where the
  Leray–Hirsch map of the projective bundle in degree $2n$, $n$ the rank,
  is not bijective, the classes of positive degree are `0` by definition;
  the library proves that map bijective only over a compact base. The results that
  rest on the Leray–Hirsch theorem assume `[CompactSpace B]`: the
  Leray–Hirsch theorem for the projective bundle
  (`bijective_integralLerayHirsch_projectiveBundle`), the defining relation
  and its uniqueness (`sum_chernClass_mul_projectiveBundleClass_pow`,
  `chernClass_eq_of_sum_mul_pow_eq_zero`), naturality along maps between
  compact spaces (`chernClass_pullback`, `chernClass_congr`,
  `chernClass_trivial`), the Whitney formula (`chernClass_prod`,
  `totalChernClass_prod`), and, with `[T2Space B]` too, the top class as the
  Euler class and $c_1$ as `TauCeti.firstChernClass`
  (`chernClass_finrank_eq_complexEulerClass`,
  `chernClass_one_eq_firstChernClass`). So does the first Chern class of a
  tensor product of complex line bundles, $c_1(L\otimes L')=c_1(L)+c_1(L')$,
  for bundles (`chernClass_one_tensorProduct`) and for Tau Ceti's
  finite-rank cores (`TauCeti.FiniteRankBundleCore.chernClass_one_tensorObj`),
  which `Tensor.lean` and `Core.lean` credit to Milnor–Stasheff, whose
  account takes no compact base. The two other results of `Core.lean`,
  `TauCeti.FiniteRankBundleCore.chernClass_ofBundleOfFinrankEq` and
  `TauCeti.FiniteRankBundleCore.chernClass_trivial`, assume
  `[CompactSpace B]` too, since they rest on `chernClass_congr` and
  `SymplecticGeometry.Bundle.chernClass_trivial` above.
  The Newton classes $s_j$ of `Newton.lean`, whose account in Milnor–Stasheff
  takes no compact base, are defined over every base too, and over every
  base $s_0$ is the rank (`newtonClass_zero`), $s_j(L)=c_1(L)^j$ for a line
  bundle (`newtonClass_of_finrank_eq_one`) and Newton's identity holds
  (`newtonClass_eq_of_cup_eq_zero`); but naturality and invariance
  (`newtonClass_pullback`, `newtonClass_congr`), the vanishing on a trivial
  bundle (`newtonClass_trivial`) and additivity on direct sums
  (`newtonClass_prod`) assume `[CompactSpace B]`, since they rest on the
  results on Chern classes above.
  That the properties of Theorem 3.2 determine the classes is neither in
  the library nor in `design/chern-classes.md`. The design takes compact
  bases because every base of *Projective hypersurfaces* is compact, and
  the plan asks for nothing more.
- **Compared with:** [Hatcher2017] itself, in the free copy at the `url` of
  `references.bib` (version 2.2, November 2017), Theorem 3.2 and the
  convention at the start of Chapter 3; Hatcher's *Algebraic Topology*,
  Theorem 4D.1, in the free copy on its author's web page, which has no key
  in `references.bib`. Not read, having no free copy: Milnor–Stasheff, §14,
  which `EulerClass.lean`, `FirstChernClass.lean`, `Tensor.lean` and
  `Core.lean` cite; Milnor–Stasheff, §16, which `Newton.lean` cites; and
  [BottTu1982], §20, which `Basic.lean`, `Naturality.lean`,
  `Whitney.lean`, `EulerClass.lean`, `FirstChernClass.lean` and
  `Tensor.lean` cite.
- **Issue:** #16213, #16393, #16553.

### Classes of pseudoholomorphic curves are taken for the opposite homological orientation

- **Kind:** `difference`.
- **Where:** `atlas/almost-complex-structures.md`, *Energy identity for
  J-holomorphic curves*, the statements for closed $\omega$ about a curve
  $u$ that represents $A\in H_2(M;\mathbb Z)$; the milestone
  `TauCeti.SmoothTwoForm.Compatible.energy_identity_and_homology`, and
  `energy_eq_closedFormHomologyPeriod`, `Compatible.energy_le_energy` and
  `Tames.closedFormHomologyPeriod_pos`, all in
  `Geometry/Symplectic/JHolomorphic/Energy/Homology.lean`.
- **Difference:** a sign convention of a definition taken from Tau Ceti.
  The plan's $u_*[\Sigma]$ is the push-forward of the fundamental class of
  $\Sigma$ with the orientation of its complex structure, whose local
  orientations are the classes of positively oriented simplices, as in
  Hatcher. Tau Ceti's homological orientation of a smooth orientation $o$,
  `TauCeti.Manifold.Orientation.toHomologicalOrientation`, has the other
  sign in dimension two: the class of the standard simplex is minus its
  local orientation
  (`TopPair.relClass_fullSimplex_eq_neg_euclideanSpace`, in
  `AlgebraicTopology/Singular/LocalHomology/Orientation/StdSimplex.lean`).
  The library's own convention for fundamental classes, in *Conventions* of
  `DESIGN.md`, is Tau Ceti's. So the statements above say that $u$
  represents $A$ when $A$ is the image of the fundamental class of
  `(-o).toHomologicalOrientation hE'`, with $o$ the orientation for which
  the frames $(e,je)$ are positive; that is the plan's $u_*[\Sigma]$, and
  with it the statements are the plan's. Read with Tau Ceti's fundamental
  class of $o$ itself, the class $B$ that $u$ represents is $-A$, and the
  energy of a pseudoholomorphic $u$ is $-\langle[\omega],B\rangle$.
- **Compared with:** the plan alone, and Decision 6 of
  `design/pseudoholomorphic-energy.md`; McDuffSalamon2017 was read in no
  copy.
- **Issue:** #16210.

### Energy of pseudoholomorphic curves: another energy and no area on noncompact surfaces

- **Kind:** `difference`.
- **Where:** Wendl2010 (arXiv version 2), equation (2.6), Definition 2.18
  and Proposition 2.19, which `atlas/almost-complex-structures.md` cites
  for the pseudoholomorphic case of *Energy identity for J-holomorphic
  curves*.
- **Difference:** Wendl takes $\omega$ symplectic and $J$ tame, and a
  $J$-holomorphic map $u$ from a Riemann surface that need not be compact.
  Equation (2.6) says that the area of $u$ for the symmetrized metric
  $g_J$ is $\int_\Sigma u^*\omega$; Definition 2.18 calls that integral the
  energy; Proposition 2.19 says that it is nonnegative, and zero exactly
  when $u$ is locally constant. For any oriented surface and any $J$, the
  library has the identity: the energy of a pseudoholomorphic map, Tau
  Ceti's `TauCeti.SmoothTwoForm.energy`, is $\int_\Sigma u^*\omega$
  (`TauCeti.SmoothTwoForm.energy_eq_integralTopForm_mpullback`). Under
  tameness it has the nonnegativity when the orientation makes the frames
  $(e,je)$ positive (`TauCeti.SmoothTwoForm.Tames.energy_nonneg`); under
  the opposite orientation the energy changes sign. These integrals are
  Tau Ceti's `TauCeti.integralTopForm`, which is $0$ unless the form has
  compact support and is integrable (`TauCeti.IntegrableTopForm`,
  `TauCeti.integralTopForm_eq_zero_of_not_isCompact`). So the library's
  energy is never infinite, and on a noncompact surface it is Wendl's
  energy only when $du$ has compact support. Under tameness the energy
  form vanishes exactly where $du$ does, so a map whose differential does
  not have compact support has library energy $0$. There Proposition 2.19
  fails for the library's energy: the inclusion of the open unit disc in
  $\mathbb C$ is holomorphic and not constant, its energy in Wendl's sense
  is $\pi$, and its library energy is $0$. On a surface $\Sigma$, that the
  energy is zero exactly when the map is locally constant is proved for a
  compact surface and a $C^1$ map
  (`TauCeti.SmoothTwoForm.Tames.energy_eq_zero_iff_isLocallyConstant`, in
  `Geometry/Symplectic/JHolomorphic/Energy/Surface.lean`). For maps from
  open subsets of $\mathbb R^2$, with no compactness, Tau Ceti has more,
  for an energy `TauCeti.SymplecticForm.stdComplexLineEnergy` in
  $[0,\infty]$, a lower integral.
  For a tame pair on a vector space, a $C^1$ map on a connected open
  domain has zero energy exactly when it is constant
  (`TauCeti.SymplecticForm.stdComplexLineEnergy_eq_zero_iff_exists_eqOn_const`);
  for a tame manifold target, the energy is zero exactly when the
  differential vanishes almost everywhere
  (`TauCeti.SmoothTwoForm.Tames.stdComplexLineEnergy_eq_zero_iff`). It
  also has the metric area of a map to a vector space,
  `TauCeti.SymplecticForm.stdComplexLineArea`, which for a compatible
  pair equals the energy of a holomorphic map
  (`TauCeti.SymplecticForm.stdComplexLineArea_eq_stdComplexLineEnergy`).
  What neither the library, Tau Ceti nor the design has is an energy of
  Wendl's kind for a map from a noncompact surface $\Sigma$ to a manifold,
  with its zero-energy case, and the geometric area of a map from such a
  surface: there the left side of (2.6) appears only as the energy
  $\tfrac12\int_\Sigma\lvert du\rvert^2\mathrm{dvol}_\Sigma$, which for
  a pseudoholomorphic map is that area, but the library does not say so.
  The milestone, whose surface is closed, needs neither.
- **Compared with:** Wendl2010 itself, in the free copy of arXiv:1011.1690,
  version 2.
- **Issue:** #16210.

### Euler number of the tangent bundle in positive dimension only

- **Kind:** `difference`.
- **Where:** `atlas/almost-complex-structures.md`, *Chern classes of
  projective hypersurfaces*, the fact about the Euler class of a tangent
  bundle that the page lists among the inputs of the milestone; and
  Milnor–Stasheff, *Characteristic Classes*, §11, which the module
  docstring of `Geometry/Manifold/Orientation/EulerCharacteristic.lean`
  credits for it.
- **Difference:** the plan takes $\langle e(TM),[M]\rangle=\chi(M)$ for
  closed oriented manifolds $M$ with no bound on their dimension. The
  library's
  `TauCeti.Manifold.Orientation.evalFundamentalClass_eulerClass_eq_sum_finrank_singularHomology`
  and `evalFundamentalClass_eulerClass_eq_eulerChar_of_finiteCWType` (same
  namespace and file) assume a model space of dimension `m + 1`, with an
  orientation indexed by `Fin (m + 1)`, so manifolds of dimension zero, the
  finite sets of points, are left out. The reason is Tau Ceti's: its Euler
  class of an oriented vector bundle,
  `TauCeti.VectorBundleOrientation.eulerClass`, is defined only for a fibre
  of dimension `n + 1`.
- **Compared with:** the plan alone. Milnor–Stasheff, §11, and
  [BottTu1982], §11, which the module docstring also cites, have no free
  copy and were not read.
- **Issue:** #16213.

### Hirzebruch's signature theorem is a hypothesis for surfaces in ℂP³

- **Kind:** `difference`.
- **Where:** `atlas/almost-complex-structures.md`, *Chern classes of
  projective hypersurfaces*: the signature $\sigma$ and the numbers $b^\pm$
  of a smooth surface of degree $d$ in $\mathbb CP^3$.
- **Difference:** the plan obtains $\sigma=\tfrac13(4-d^2)d$ and the
  formulas for $b^\pm$ from the Chern numbers and Hirzebruch's signature
  theorem $3\sigma=\langle c_1^2-2c_2,[X]\rangle$, a result it quotes from
  McDuffSalamon2017 (Remark 4.1.10 and Example 4.4.3) without making it a
  milestone. The plan can be read in two ways: as stating the three
  formulas outright, or as deriving them from the signature theorem,
  which it quotes rather than proves. The library proves the second
  reading. It does not prove the signature theorem.
  `signature_surface` (`Hypersurface/Surface.lean`, namespace
  `SymplecticGeometry.SmoothProjectiveHypersurface`) assumes that identity
  for the given surface (hypothesis `hsignature`) and derives the formula
  for $\sigma$ from it, in every degree. `sigPos_sigNeg_surface` (same
  file) assumes it too, and derives those for $b^\pm$ with the relation
  $b^++b^-=b_2$, which it proves, for `d ≠ 0` (see *Hypersurfaces of
  degree zero are empty*).
  The Chern classes, $\chi$ and $b_2$ are proved without the
  hypothesis. A proof of the signature theorem would need cobordism or
  index theory; `DESIGN.md` records the choice under *Departures from the
  plan's advice*, *The signature theorem*.
- **Compared with:** the plan alone.
- **Issue:** #16214.

### Hodge pieces are subspaces of de Rham cohomology, not Dolbeault groups

- **Kind:** `difference`.
- **Where:** `atlas/almost-complex-structures.md`, *Hodge decomposition on
  closed Kähler manifolds*; Demailly2012, Chapter VI, Theorem (8.5), p. 311,
  and (8.12), p. 313.
- **Difference:** Demailly's $H^{p,q}(X;\mathbb C)$ is Dolbeault
  cohomology, and Theorem (8.5) gives canonical isomorphisms
  $H^k_{DR}(X;\mathbb C)\cong\bigoplus_{p+q=k}H^{p,q}(X;\mathbb C)$ and
  $H^{q,p}\cong\overline{H^{p,q}}$; Corollary (8.7) adds that Bott–Chern
  cohomology maps isomorphically onto both. The plan takes $H^{p,q}(M)$ to
  be the classes of closed forms of type $(p,q)$, and remarks that this
  agrees with Dolbeault cohomology. The library follows the plan:
  `TauCeti.complexDeRhamCohomology.hodgePiece J k p q`
  (`Geometry/Manifold/DeRham/Kahler/Decomposition.lean`) is a subspace of
  `complexDeRhamCohomology I M k`, and the milestone
  `TauCeti.SmoothTwoForm.IsKahler.hodge_decomposition`
  (`Kahler/HodgeNumbers.lean`) and `isHodgeDecomposition_hodgePiece` are
  about these subspaces. Neither the library nor `design/hodge-theory.md`
  compares them with Dolbeault or Bott–Chern cohomology (Tau Ceti's
  `dolbeaultCohomology` needs a manifold modelled on `𝓘(ℂ, E)`), so the
  library has the plan's statement but not the identification of its pieces
  and Hodge numbers with Demailly's.
- **Compared with:** Demailly2012, in the free copy that `references.bib`
  links to (the version of June 21, 2012), pp. 311–313.
- **Issue:** #16209.

### Hypersurfaces of degree zero are empty

- **Kind:** `error`.
- **Where:** `atlas/almost-complex-structures.md`, *Chern classes of
  projective hypersurfaces* (the Betti numbers and $b^\pm$ of
  surfaces in $\mathbb CP^3$, the Betti numbers of threefolds in
  $\mathbb CP^4$, and that surfaces in $\mathbb CP^3$ are connected and
  simply connected) and the example of plane curves in *Adjunction formula*.
- **Error:** the page allows any degree $d$, and its formulas for these
  numbers are stated with no bound on $d$. For $d=0$ the polynomial is a
  nonzero constant, so the hypersurface is empty and all its Betti numbers,
  its $b^\pm$ and its genus vanish. The formulas give other values: for
  the empty surface in $\mathbb CP^3$, $b_2=d^3-4d^2+6d-2=-2$ and
  $3b^+=3b^-=-3$; for the empty threefold, $b_2=b_4=1$ and $b_3=4$; for the
  empty plane curve, $g=\tfrac12(d-1)(d-2)=1$. The Chern classes,
  $\chi=d^3-4d^2+6d$ and $\sigma=\tfrac13(4-d^2)d$ do hold for $d=0$, all
  being zero. Nor is the empty surface connected or simply connected, as
  the page says when it uses the Lefschetz theorem: both notions ask for a
  point. For the same reason the empty plane curve is not connected, while
  the example in *Adjunction formula* relies on the curve being connected.
- **Fix:** the library assumes `d ≠ 0` in `bettiNumber_two_surface`,
  `sigPos_sigNeg_surface` (`Hypersurface/Surface.lean`),
  `bettiNumber_two_threefold`, `bettiNumber_four_threefold`,
  `bettiNumber_three_threefold` (`Hypersurface/Threefold.lean`) and
  `two_mul_surfaceGenus` (`Hypersurface/PlaneCurve.lean`), and in
  `pathConnectedSpace`, `connectedSpace` and `simplyConnectedSpace`
  (`Hypersurface/Lefschetz.lean`), all in the
  namespace `SymplecticGeometry.SmoothProjectiveHypersurface`. The Chern
  classes, `eulerChar_surface` and the formula for $\sigma$
  (`signature_surface`) are stated for every `d`. The
  counterexamples are the Fermat hypersurfaces of degree zero, which are
  empty (`instIsEmpty` in `Hypersurface/Basic.lean`): the surface has
  $b_2=0\neq-2$ (`bettiNumber_two_fermat_zero`) and $b^+=0\neq-1$
  (`sigPos_fermat_zero`), the threefold has $b_2=0\neq1$
  (`bettiNumber_two_fermat_zero_threefold`) and $b_3=0\neq4$
  (`bettiNumber_three_fermat_zero_threefold`), and the curve
  has genus $0$, while $(d-1)(d-2)=2$ (`surfaceGenus_fermat_zero`);
  being empty, the surfaces are neither connected nor simply connected,
  and the curve is not connected, since Mathlib's `ConnectedSpace` and
  `SimplyConnectedSpace` both imply `Nonempty`.
- **Compared with:** the plan alone.
- **Issue:** #1148, #17048.

### Lie brackets in the Nijenhuis tensor are Mathlib's

- **Kind:** `difference`.
- **Where:** `atlas/almost-complex-structures.md`, *Nijenhuis tensor*, and
  the page's conventions on the Lie bracket and on $N_J$.
- **Difference:** the plan writes brackets of vector fields with the book's
  sign, $[X,Y]_{\mathrm b}=-[X,Y]$, where $[X,Y]$ is the commutator of
  derivations, and defines $N_J$ through them. The library uses Mathlib's
  `VectorField.mlieBracket`, the commutator, and Tau Ceti's
  `TauCeti.SmoothAlmostComplexStructure.nijenhuis`, whose value on vector
  fields (`nijenhuis_apply`) is $[JX,JY]-[X,Y]-J[JX,Y]-J[X,JY]$ for that
  bracket. Putting $[X,Y]_{\mathrm b}=-[X,Y]$ into the plan's definition
  gives this expression, so `nijenhuis` is the plan's $N_J$ itself, with no
  sign and no factor, and each statement about `nijenhuis` in
  `TauCeti.SmoothAlmostComplexStructure.nijenhuis_tensor`
  (`Geometry/Symplectic/Manifold/Nijenhuis.lean`) reads as the plan's
  statement about $N_J$, the formula of part 5 included. Only a bracket
  written out changes sign: `mlieBracket I X Y` is $-[X,Y]_{\mathrm b}$ in
  the plan, and Tau Ceti's `TauCeti.complexMlieBracket` in part 6, the
  complex-bilinear extension of `mlieBracket`, is the negative of the
  plan's complexified bracket, which does not change which fields are
  closed under it.
- **Compared with:** the plan alone; McDuffSalamon2017 was read in no copy.
- **Issue:** #16200.

### Sign of the de Rham class of the Fubini–Study form

- **Kind:** `difference`.
- **Where:** `atlas/almost-complex-structures.md`, *Fubini–Study form on
  complex projective space*, the remark after the milestone that relates
  the normalization to the hyperplane class $h$.
- **Difference:** the plan concludes $[\omega_{\mathrm{FS}}]=\pi h$ from the
  area $\pi$ of a line and $\langle h,[\mathbb CP^1]\rangle=1$. The library
  has both facts, for the orientation of $\mathbb CP^1$ as a complex curve
  (`integralTopForm_mpullback_map_fubiniStudyForm` and
  `Projectivization.complexManifoldEvalFundamentalClass_integralHyperplaneClass`),
  but Tau Ceti's fundamental class of $\mathbb CP^1$ for that orientation,
  on which the second fact is stated, is minus the classical one, as the
  entry *Real first Chern classes are Chern–Weil de Rham classes* under
  `atlas/symplectic-fibrations.md` explains. So
  `deRhamHom_fubiniStudyForm_eq_neg_integralHyperplaneClass`
  (`Projectivization/FubiniStudy/DeRhamClass.lean`) says that the image of
  $[\omega_{\mathrm{FS}}/\pi]$ is $-h$, and
  `deRhamHom_fubiniStudyForm_eq_neg_firstChernClass` that the image of
  $[(n+1)\,\omega_{\mathrm{FS}}/\pi]$ is minus Tau Ceti's first Chern class
  of the tangent bundle. The form, its normalization, the area of a line and
  the map `TauCeti.deRhamHom` are the classical ones; the sign is that of
  Tau Ceti's integral classes. The library's
  `Projectivization.integralHyperplaneClass`, minus Tau Ceti's Euler class of the
  tautological line, is minus the classical hyperplane class. So the plan's
  equation, for the classical $h$, is what the first theorem says: where
  the plan has $h$, read $-h$ for the library's class, in both theorems.
- **Compared with:** the plan alone; McDuffSalamon2017 was not read.
- **Issue:** #8883, #16207.

## atlas/symplectic-group-actions.md

**Sources not read:** Atiyah1982, GuilleminSternberg1990, McDuffSalamon2017.

### Bjorndahl–Karshon's Theorem 30 only for a compact manifold

- **Kind:** `difference`.
- **Where:** `atlas/symplectic-group-actions.md`, *Convexity and
  connectedness of moment-map fibers*; [BjorndahlKarshon2010], Theorem 30,
  which the plan cites for the proof.
- **Difference:** Theorem 30 of Bjorndahl and Karshon does not ask the
  manifold to be compact: it asks only that the moment map be proper as a
  map to some convex subset of $\mathfrak t^*$ (the manifold being
  connected, as their Theorem 10 needs). Besides convexity of the image and
  connectedness of the levels, it also concludes that the moment map is open
  as a map onto its image. The library's
  `SymplecticGeometry.atiyah_guillemin_sternberg` assumes `M` compact, as
  the plan's milestone does, and does not state openness onto the image.
  Tau Ceti has the non-compact case for a moment map proper into a convex
  open set, for the convexity of the image and the connectedness of the
  fibres
  (`TauCeti.SmoothTwoForm.IsMomentMap.convex_range_toContinuousLinearMap_of_codRestrict`,
  `isPreconnected_preimage_singleton_toContinuousLinearMap_of_codRestrict`),
  but neither library proves the openness, nor the case of a convex set
  that is not open.
- **Compared with:** [BjorndahlKarshon2010], Theorems 10 and 30, in the
  arXiv copy math/0701745v4.
- **Issue:** #16166.

### Connection forms normalized on the generator of period 2π

- **Kind:** `difference`.
- **Where:** `atlas/symplectic-group-actions.md`, *Minimal coupling*, the
  connection forms of its construction.
- **Difference:** the page's circle has period one, and its connection
  forms $\alpha_\lambda$ take the value $1$ on the fundamental field $X$ of
  the period-one generator. The library's connection forms
  (`SymplecticGeometry.IsCircleConnectionForm`) take the value $1$ on the
  fundamental field of `circleGroupLieAlgebraGenerator`, whose exponential has period
  $2\pi$, and $X$ is the field of
  `circlePeriodOneGenerator = 2π • circleGroupLieAlgebraGenerator`. So a connection
  form of the page is $(2\pi)^{-1}$ times one of the library, and its
  curvature is $(2\pi)^{-1}$ times the library's `curvature`. The
  construction of `Coupling/Existence.lean` carries this factor
  (`SymplecticGeometry.couplingOneForm`). No statement of the milestone
  mentions a connection form, so the milestone needs no translation.
- **Compared with:** the plan alone.
- **Issue:** #16159.

### The centre of the equivariant Darboux chart is a fixed point

- **Kind:** `error`.
- **Where:** `atlas/symplectic-group-actions.md`, *Equivariant Darboux
  theorem and quadratic local moment maps*.
- **Error:** the milestone lets the point $p$ be any point of $M$, but asks
  for $G$ to act on $T_pM$ through the derivatives of its elements and for
  an equivariant $\Phi$ with $\Phi(0)=p$. Both need $g\cdot p=p$ for every
  $g$: the derivative of $g$ at $p$ maps $T_pM$ to $T_{g\cdot p}M$, and
  equivariance gives $g\cdot p=g\cdot\Phi(0)=\Phi(g\cdot 0)=\Phi(0)=p$. For
  the rotations of $S^2$ about an axis and a point $p$ off the axis, no such
  $\Phi$ exists. The sources state the theorem at a fixed point.
- **Fix:** the library states the milestone for a point fixed by $G$, the
  hypothesis of Tau Ceti's
  `TauCeti.SmoothTwoForm.IsSymplectic.exists_equivariant_darbouxChart` and
  `TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelChart`, which
  *Equivariant normal forms* translates (see `DESIGN.md`).
- **Compared with:** the plan, and CannasdaSilva2001, Theorems 3.1.1 and
  3.1.2, in the free copy that `references.bib` links to (the notes of
  July 2001, pp. 33–34): both theorems take the centre of the chart to be a
  point fixed by the group. GuilleminSternberg1990, which the plan cites
  for the proof, was not read.
- **Issue:** #2247.

### The complexification of the group is a hypothesis given as data

- **Kind:** `difference`.
- **Where:** `atlas/symplectic-group-actions.md`, *Kempf–Ness
  correspondence* and *Hilbert–Mumford numerical criteria*;
  [GeorgoulasRobbinSalamon2021], arXiv v2, Chapter 2 and Appendix B.
- **Difference:** the plan and the source start from the complexification
  $G^{\mathbb C}$ of $G$, which the source realizes as a closed subgroup of
  $\mathrm{GL}(n,\mathbb C)$ for $G\subset\mathrm U(n)$, and whose polar
  decomposition $G^{\mathbb C}=\exp(i\mathfrak g)G$ it proves. Neither
  Mathlib nor Tau Ceti constructs it, and the library does not either: the
  milestones `kempfNess` (`KempfNess/Stability.lean`) and `hilbertMumford`
  (`KempfNess/NumericalCriterion.lean`) take a `LieComplexification I G IC Gc`
  (`Geometry/Lie/Complexification/Basic.lean`), that is a Lie group `Gc`
  with an injective morphism from `G`, a complex structure on its Lie
  algebra in which that of `G` is maximal totally real, and the polar map
  as a diffeomorphism, and they hold for every such `Gc`. The holomorphic
  extension of the action is the predicate `IsComplexifiedAction`, which
  asks only that the action of `Gc` extend that of `G` and that
  $X_{i\xi}=JX_\xi$. So the milestones apply to the plan's
  setting once its $G^{\mathbb C}$ is shown to carry this structure, which
  the source does in Appendix B and the library does not.
- **Compared with:** [GeorgoulasRobbinSalamon2021], arXiv v2 (the free copy
  that `references.bib` links), and the plan.
- **Issue:** #16170.

### The converse of Minimal coupling for a band in a boundaryless manifold

- **Kind:** `difference`.
- **Where:** `atlas/symplectic-group-actions.md`, *Minimal coupling*, its
  converse, from [McDuffSalamon2017], Proposition 5.1.9 (ii).
- **Difference:** the page starts from a compact connected symplectic
  manifold $M$ with boundary $H^{-1}(a)\sqcup H^{-1}(b)$, on which a free
  Hamiltonian circle action has $H(M)=[a,b]$, and concludes that $M$ is
  equivariantly symplectomorphic to a coupling form on $P\times[a,b]$. The
  library's `SymplecticGeometry.exists_isCouplingForm_comp_eq` takes a
  boundaryless symplectic manifold $M$ with a Hamiltonian circle action
  whose band $K=H^{-1}([a,b])$ is compact and on which the action is free;
  so $M$ of the page is that band, as the page's notes on the source read
  it, but it must lie in a boundaryless manifold to which the form, the
  action and $H$ extend. Connectedness and $H(K)=[a,b]$ are not assumed.
  The conclusion gives, for the circle bundle $P$ of the level $H^{-1}(a)$,
  a smooth, equivariant, injective map $\psi:P\times[a,b]\to M$ with range
  $K$ and $H\circ\psi=\lambda$, such that $\psi^*\omega$ is a coupling form
  for a smooth family of symplectic forms satisfying the page's
  cohomological condition. The band carries no smooth structure in the
  statement, so the inverse of $\psi$ is not shown to be smooth; since
  $\psi^*\omega$ is nondegenerate, $\psi$ is an immersion. `DESIGN.md`
  (part 39) and `design/minimal-coupling.md` (*Decisions*) chose this form:
  a statement on Tau Ceti's atlas of the band would need to compare, along
  the two end levels, the charts of $P\times[a,b]$, products of charts of
  the boundaryless $P$ with those of the interval, with the half-space
  charts of the band, and Tau Ceti's product theorem for bands
  (`TauCeti.exists_bandHomeomorph_diffeomorph`) leaves that out. That a
  compact manifold with boundary as on the page embeds in such a
  boundaryless manifold, which would give the page's hypotheses, is not proved.
- **Compared with:** the plan alone; [McDuffSalamon2017] was not read.
- **Issue:** #16159.

### The Hilbert–Mumford criteria test only nonzero periods

- **Kind:** `difference`.
- **Where:** `atlas/symplectic-group-actions.md`, *Hilbert–Mumford
  numerical criteria*; [GeorgoulasRobbinSalamon2021], arXiv v2, Theorems
  12.2, 12.5 and 12.6.
- **Difference:** each of the three theorems of the source states that its
  stability condition is equivalent to a weight condition over each of four
  sets of directions: the nonzero periods $\Lambda$, all nonzero
  $\xi\in\mathfrak g$, and the $G^{\mathbb C}$-conjugates $\Lambda^c$ and
  $\mathcal T^c$ of these, with weights along such conjugates. The plan
  asks for the conditions over $\Lambda$, and `hilbertMumford`
  (`KempfNess/NumericalCriterion.lean`) states those. The conditions over
  all nonzero $\xi$ follow from library lemmas that are not part of the
  milestone: `IsSemistable.momentWeight_nonpos`,
  `IsPolystable.limitPoint_mem_orbit` and `IsStable.momentWeight_neg`
  (`MomentMap/HilbertMumford.lean`) hold for every $\xi$, and the converse
  directions follow from those over $\Lambda$. The library defines no weight
  along a direction outside $\mathfrak g$ (`design/kahler-stability.md`,
  decision 8), so the conditions over $\Lambda^c$ and $\mathcal T^c$ are
  not stated.
- **Compared with:** [GeorgoulasRobbinSalamon2021], arXiv v2 (the free copy
  that `references.bib` links), and the plan.
- **Issue:** #16170.

### The Kempf–Ness function is convex along the curves $g\exp(it\xi)$

- **Kind:** `difference`.
- **Where:** `atlas/symplectic-group-actions.md`, *Kempf–Ness
  correspondence*; [GeorgoulasRobbinSalamon2021], arXiv v2, Theorem 4.3 (i).
- **Difference:** the plan and the source state that $\Phi_p$ is convex
  along the geodesics of $G^{\mathbb C}/G$, for the Riemannian metric of
  nonpositive curvature that the source puts on it, whose geodesics it
  describes as the curves $\pi(g\exp(it\xi))$. The library puts no metric
  on `Gc ⧸ C.toHom.range`. The milestone `kempfNess`
  (`KempfNess/Stability.lean`) states instead that
  `t ↦ kempfNessFunction C μ p (g * C.expI (t • ξ))` is convex for all `g`
  and `ξ` (`convexOn_kempfNessFunction_geodesic`), and that $\Phi_p$ is
  invariant under right multiplication by `G`, so that it induces
  `kempfNessFunctionQuotient` (both declarations in
  `KempfNess/Function.lean`). Through the source's description of the
  geodesics this is the plan's statement; the library does not prove that
  description.
- **Compared with:** [GeorgoulasRobbinSalamon2021], arXiv v2 (the free copy
  that `references.bib` links), Chapter 4, and the plan.
- **Issue:** #16170.

### The Kempf–Ness milestone states part of the source's Theorems 4.1 and 4.3

- **Kind:** `difference`.
- **Where:** `atlas/symplectic-group-actions.md`, *Kempf–Ness
  correspondence*; [GeorgoulasRobbinSalamon2021], arXiv v2, Lemma 2.1 and
  Theorems 4.1 and 4.3.
- **Difference:** the plan cites these results for the existence,
  uniqueness, convexity and critical points of $\Phi_p$ and for the
  uniqueness of the $G$-orbit of zeros, and `kempfNess`
  (`KempfNess/Stability.lean`) states those parts. It does not state the
  rest of the cited results: Theorem 4.1 (ii), that $g\mapsto g^{-1}p$
  carries the gradient of $\Phi_p$ for the left-invariant metric on
  $G^{\mathbb C}$ to that of $\tfrac12\|\mu\|^2$; Theorem 4.3, that
  $\Phi_p$ is Morse–Bott on $G^{\mathbb C}/G$, that its critical set is a
  closed connected submanifold made of its absolute minima, that its
  negative gradient flow lines converge exponentially when that set is
  nonempty and always approach the infimum, the formula for its
  covariant Hessian, that (vi) a curve $g$ in $G^{\mathbb C}$ projects to
  a negative gradient flow line exactly when
  $\mathrm{Im}(g^{-1}\dot g)=\mu(g^{-1}p)$, that (vii)
  $\Phi_{h^{-1}p}(h^{-1}g)=\Phi_p(g)-\Phi_p(h)$, and that (viii) when the
  critical set is nonempty, a sequence on which $\Phi_p$ is bounded above
  has a convergent subsequence after left multiplication by elements of
  the identity component of the stabilizer of $p$ in $G^{\mathbb C}$; and
  the second claim of Lemma 2.1, that from
  $\exp(i\eta)u\,x_0=x_1$ with $\mu(x_0)=\mu(x_1)=0$ follow $ux_0=x_1$ and
  $X_\eta(x_1)=0$. The library defines no metric on `Gc` or on
  `Gc ⧸ C.toHom.range`, so the gradient and Morse–Bott statements are not
  there. Some neighbours are: the second derivative of $\Phi_p$ along
  $g\exp(it\xi)$ (`hasDerivAt_deriv_kempfNessFunction_geodesic`), that
  $\Phi_p\ge0$ when $\mu(p)=0$ (`kempfNessFunction_nonneg_of_moment_eq_zero`),
  the cocycle identity in the form
  $\Phi_p(ag)=\Phi_p(a)+\Phi_{a^{-1}p}(g)$, which is (vii) and which the
  milestone does not restate (`kempfNessFunction_mul`, all three in
  `KempfNess/Function.lean`), the flow of $\|\mu\|^2$ written in
  `Gc` (`exists_mem_orbit_maximalIntegralCurve`, `KempfNess/NormSquare.lean`)
  and the stabilizer of a zero of $\mu$
  (`IsComplexifiedAction.mem_stabilizer_iff_of_moment_eq_zero`,
  `KempfNess/Stabilizer.lean`).
- **Compared with:** [GeorgoulasRobbinSalamon2021], arXiv v2 (the free copy
  that `references.bib` links), and the plan.
- **Issue:** #16170.

### The real first Chern class of Minimal coupling is a Chern–Weil class

- **Kind:** `difference`.
- **Where:** `atlas/symplectic-group-actions.md`, *Minimal coupling*, the
  class $c_1(P)_{\mathbb R}$ of its cohomological condition.
- **Difference:** the page uses the real first Chern class of $P$ in the
  book's convention. The library states the condition with
  `SymplecticGeometry.realFirstChernClass`, a de Rham class defined by
  Chern–Weil theory as $-(2\pi)^{-1}[F_\alpha]$ for the curvature of any
  connection form `α` (`IsCircleConnectionForm.realFirstChernClass_eq`).
  With this class the page's condition is the curvature condition that the
  page's construction needs. The library compares it with the integral
  class when $P$ is the unitary frame bundle of a Hermitian line bundle
  $V$ over a closed connected orientable surface
  (`SymplecticGeometry.Bundle.deRhamHom_realFirstChernClass_eq_neg_of_connectedSpace`),
  over $\mathbb CP^N$
  (`SymplecticGeometry.Bundle.deRhamHom_realFirstChernClass_eq_neg_projectiveSpace`),
  and when $V$ is the pull-back of $\mathcal O(1)$ along a smooth map
  (`SymplecticGeometry.Bundle.deRhamHom_realFirstChernClass_eq_neg`). In
  each case `TauCeti.deRhamHom` sends `realFirstChernClass` to minus the
  real image of the Euler class of $V$, which is its first Chern class
  (`SymplecticGeometry.Bundle.firstChernClass_eq_complexEulerClass`). The
  minus sign is that of Tau Ceti's integral classes: `TauCeti.deRhamHom` is
  the classical map, and Tau Ceti's Euler class of a complex line bundle is
  minus the classical first Chern class, as the entry *Real first Chern
  classes are Chern–Weil de Rham classes* under
  `atlas/symplectic-fibrations.md` explains. So the real image of the
  classical $c_1(P)$ is the library's class. For a principal circle
  bundle over a general base that is not given as such a frame bundle, the
  comparison is not proved: `design/minimal-coupling.md` (*Decisions*,
  *The Chern class*) leaves it out, and no milestone uses it.
- **Compared with:** the plan alone; [McDuffSalamon2017] was not read.
- **Issue:** #16159.

### The transverse clause of clean Lagrangian reduction asks for a nonempty intersection

- **Kind:** `difference`.
- **Where:** `atlas/symplectic-group-actions.md`, *Clean reduction of
  Lagrangian submanifolds*.
- **Difference:** the plan does not assume that $L\cap Q$ is nonempty;
  when it is empty, its conclusions hold trivially, because the image
  $\bar L$ is empty. The transverse clause of the library's theorem
  `SymplecticGeometry.IsCleanIntersection.isLagrangianImmersionRange_leafSpaceMk_image_and_transverse_and_injective`,
  from `isLagrangianImmersion_leafSpaceMk_comp_of_transverse`, assumes
  that the intersection `C` is nonempty. An empty `C` can be modelled on a
  space of any dimension, so the source of `leafSpaceMk ∘ c` need not have
  dimension $n-k$. The general and injective clauses allow an empty `C`,
  and an empty `N`. In place of a nonempty `N`, the theorem assumes that
  the model of `N` has dimension at most that of `M`, which is the
  plan's hypothesis that $Q$ has a codimension $k$; for a nonempty `N` it
  follows from `f` being an immersion.
- **Compared with:** the plan alone. [McDuffSalamon2017], Proposition
  5.4.7, was not read.
- **Issue:** #16161, #16297.

## atlas/symplectic-fibrations.md

**Sources not read:** Arnold1995, GotayLashofSniatyckiWeinstein1983,
GuilleminLermanSternberg1996, McDuff1990, McDuff1994, McDuffSalamon2017,
Seidel1997Thesis, Sternberg1977, Thurston1976, Weinstein1978.

### Dehn twists are compared by symplectic, not exact, isotopies

- **Kind:** `difference`.
- **Where:** [Seidel2003], the paragraph before Proposition 1.11, for
  *Dehn twist along a framed Lagrangian sphere* in
  `atlas/symplectic-fibrations.md`.
- **Difference:** Seidel makes two separate claims. Each twist he builds is
  exact and satisfies the analogue of his equation (1.8) for the action of
  an exact Lagrangian. And its class in $\pi_0(\mathrm{Symp}^e(M))$, the
  group of exact symplectic automorphisms that are the identity near the
  boundary, does not depend on the choices. The library's
  `SymplecticGeometry.exists_diffeotopy_dehnTwist_eq`, and the milestone,
  join two twists by a compactly supported diffeotopy whose time slices
  preserve the symplectic form; they do not say that the slices are exact.
  Each twist is exact on its own
  (`SymplecticGeometry.exists_mpullback_dehnTwist_sub_eq`), but the library
  has no analogue of (1.8). On the page, too, the class is taken among
  symplectomorphisms with compact support, with no exactness.
- **Compared with:** [Seidel2003] in arXiv version 2.
- **Issue:** #16182.

### Fibre integrals over compact fibres only

- **Kind:** `difference`.
- **Where:** [BottTu1982], §6, integration along the fibre, its
  commutation with $d$ and the projection formula, which
  `atlas/symplectic-fibrations.md` cites for the operator $\int_F$ that
  *Coupling form of a symplectic connection* uses.
- **Difference:** as the design reports it, Bott–Tu define the operator
  and prove that it commutes with $d$ and satisfies the projection formula
  for oriented bundles and forms whose support is compact in the vertical
  direction, so that the fibre need not be compact. The library treats only
  a compact fibre, and integrates every smooth form: `TauCeti.MapFiber.Atlas.fiberIntegral`,
  `TauCeti.MapFiber.Atlas.fiberIntegral_mextDeriv` and
  `TauCeti.MapFiber.Atlas.fiberIntegral_wedge_mpullback`, and on a product
  `SymplecticGeometry.prodFiberIntegral`,
  `SymplecticGeometry.prodFiberIntegral_mextDeriv` and
  `SymplecticGeometry.prodFiberIntegral_wedge_mpullback_fst`, all with
  `[CompactSpace F]`. Only the two results on $d$,
  `fiberIntegral_mextDeriv` and `prodFiberIntegral_mextDeriv`, also take
  the fibre to be boundaryless (`[BoundarylessManifold J F]`): there
  Stokes's theorem on the closed fibre takes the place of the support
  condition. The other four allow a fibre with boundary, which goes beyond
  the source and needs no entry. The case of a non-compact fibre is in neither
  the library nor its design (`design/fiber-integration.md`, *Closed
  fibre*); the page needs only compact fibres, since its total spaces are
  compact. The sign convention, base vectors first, is the one the design
  attributes to Bott–Tu, and the page fixes none, so no difference of
  convention is recorded.
- **Compared with:** the account of [BottTu1982], §6, in
  `design/fiber-integration.md` (*Decisions* and *References*); the source
  itself was not read.
- **Issue:** #16176.

### Framings of a Lagrangian sphere are read with smooth isotopies

- **Kind:** `difference`.
- **Where:** `atlas/symplectic-fibrations.md`, *Dehn twist along a framed
  Lagrangian sphere*, the definition of a framing; [Seidel2003], the
  paragraph before Proposition 1.11.
- **Difference:** the page and Seidel call two parametrizations
  $f_1,f_2\colon S^n\to L$ equivalent when $f_2^{-1}\circ f_1$ can be joined,
  inside $\mathrm{Diff}(S^n)$, to some $A\in O(n+1)$. This can be read
  with smooth isotopies or with continuous paths in $\mathrm{Diff}(S^n)$.
  The library's `SymplecticGeometry.FramingRel` (`SmoothEmbedding/Framing.lean`)
  takes the smooth reading: $f_1=f_2\circ\Phi_1\circ A$ for a smooth
  diffeotopy `Φ` of $S^n$ and $A\in O(n+1)$. A smooth isotopy gives a path
  (`TauCeti.Diffeotopy.toPath`), so each class of the path reading is a
  union of classes of `FramingRel`, and the invariance of the twist under
  `FramingRel`, in `SymplecticGeometry.exists_diffeotopy_dehnTwist_eq` and
  the milestone, would on its face say less than invariance under the path
  reading. The two readings agree:
  `SymplecticGeometry.framingRel_iff_exists_joined` (`SmoothEmbedding/Framing.lean`)
  proves that `FramingRel f₁ f₂` holds exactly when $f_1=f_2\circ D$ for a
  smooth diffeomorphism $D$ of $S^n$ joined, by a path in
  $\mathrm{Diff}(S^n)$ with the weak Whitney topology, to some
  $A\in O(n+1)$. Its proof combines Tau Ceti's
  `TauCeti.joined_iff_exists_diffeotopy_mul_final_eq`
  (`TauCeti/Geometry/Diffeomorphism/Sphere/LocalIsotopy.lean`: for
  $1\le k$, two $C^k$ diffeomorphisms $f,g$ of the unit sphere are
  joined by such a path exactly when $g=f\circ\Phi_1$ for a $C^k$
  diffeotopy $\Phi$) with the fact that $O(n+1)$ normalizes the final
  diffeomorphisms of diffeotopies
  (`TauCeti.Diffeotopy.final_transDiffeomorph_eq_mul_mul_inv`). So the
  invariance of the twist, and the milestone, hold under both readings,
  and the plan's two readings give the same framings.
- **Compared with:** the plan; [Seidel2003] in arXiv version 2. For $n=2$,
  [Seidel1997Thesis] was not read.
- **Issue:** #16182, #17048, #17064.

### Hamiltonian fibrations: independence of the lifting condition from τ

- **Kind:** `difference`.
- **Where:** `atlas/symplectic-fibrations.md`, *Characterization of
  Hamiltonian fibrations*, as the page attributes to
  [McDuffSalamon2017], Remark 6.5.4; and [LalondeMcDuff2005], Appendix B
  of arXiv:math/0010275v3, the paragraph before Theorem B.2.
- **Difference:** both sources add to the theorem that whether the flux
  homomorphism $f_\tau$ lifts to $H^1(F;\mathbb R)$ does not depend on the
  closed connection form $\tau$ that restricts to the fibre forms (the
  erratum says it for the class $a=[\tau]$). The library proves the
  characterization with "some $\tau$" in statement 3, as the milestone
  has it (`TauCeti.MapFiber.Atlas.isHamiltonianFibration_tfae` and
  `TauCeti.MapFiber.Atlas.isHamiltonianFibration_tfae_triangulation`),
  but not that a lift for one such $\tau$ gives a lift for every other.
  `design/hamiltonian-fibrations.md` leaves it out
  (`Characterization.lean`), as not part of the milestone. What the
  library has for every closed $\tau$ is that $f_\tau$ lifts exactly when
  it vanishes on torsion classes, and exactly when the loop transgressions
  of $[\tau]$ along loops with torsion class lie in $\Gamma_\sigma$
  (`TauCeti.IsEhresmannConnection.forall_loopTransgression_mem_fluxGroup_iff_torsion_le_ker`
  with `AddMonoidHom.exists_lift_of_torsion_le_ker` and its converse
  `AddMonoidHom.torsion_le_ker_of_lift`).
- **Compared with:** [LalondeMcDuff2005], in Appendix B of arXiv version 3
  of math/0010275; for [McDuffSalamon2017], the plan's account and the
  design, not the book.
- **Issue:** #16180.

### Hamiltonian fibrations: the characterization assumes trivial loops

- **Kind:** `difference`.
- **Where:** `atlas/symplectic-fibrations.md`, *Characterization of
  Hamiltonian fibrations*; [LalondeMcDuff2005], Theorem B.2 (the corrected
  Theorem 1.1 of [LalondeMcDuff2003]), Appendix B of
  arXiv:math/0010275v3.
- **Difference:** Theorem B.2 says, for a symplectic bundle over a
  connected CW complex with closed symplectic fibre, that the bundle is
  Hamiltonian if and only if (i) its restriction to the 1-skeleton has a
  symplectic trivialization whose flux vanishes on loops with torsion
  class in $H_1(B;\mathbb Z)$, and (ii) the fibre class extends to a class
  of $H^2$ of the total space. It assumes no triviality along loops:
  triviality over the 1-skeleton is part of condition (i). The library's
  theorem, like the milestone, takes as a hypothesis that every smooth
  1-periodic loop of $B$ has a symplectic trivialization along it
  (`TauCeti.MapFiber.Atlas.HasSymplecticTrivializationsAlongLoops`), and
  its base is a compact manifold, the image of the compact total space.
  The library proves neither that a Hamiltonian fibration has
  trivializations along all loops nor that a symplectic trivialization
  near the 1-skeleton gives them; so it does not yield Theorem B.2 where
  that hypothesis is not known. Under the hypothesis, its statement 4 for
  some trivialization (`TauCeti.MapFiber.Atlas.isHamiltonianFibration_tfae_triangulation`)
  corresponds to conditions (i) and (ii) of Theorem B.2, and statement 2
  to its conclusion.
- **Compared with:** [LalondeMcDuff2005], in Appendix B of arXiv version 3
  of math/0010275.
- **Issue:** #16180.

### Hamiltonian fibrations: trivializations near the 1-skeleton

- **Kind:** `difference`.
- **Where:** [McDuffSalamon2017], Exercise 6.5.1, as
  `atlas/symplectic-fibrations.md` describes it in its section on
  Hamiltonian fibrations; `design/hamiltonian-fibrations.md`, Decision 9.
- **Difference:** the page gives the exercise as two equivalences: a
  symplectic trivialization over the 1-skeleton exists exactly when the
  holonomy of every symplectic connection around every loop is
  symplectically isotopic to the identity; and a symplectic fibration over
  the circle with fibre $(F,\sigma)$ that is not trivial exists exactly
  when the symplectomorphism group of $(F,\sigma)$ is not connected. The
  design calls its Decision 9 this exercise. The library proves one
  implication, from another hypothesis: if every smooth 1-periodic loop
  has a symplectic trivialization along it, then a symplectic
  trivialization exists over a path-connected open neighbourhood of the
  image of the 1-skeleton of any triangulation
  (`TauCeti.MapFiber.Atlas.exists_trivialization_skeleton_one`). Under the
  same hypothesis it shows that holonomies are symplectically isotopic to
  the identity
  (`TauCeti.IsEhresmannConnection.IsSymplectic.parallelTransportInDiffeomorph_mem_isotopyStabilizer`).
  It does not prove that a trivialization near the 1-skeleton gives the
  holonomy condition for loops that leave its base set, nor that the
  holonomy condition gives a trivialization, nor the statement about
  fibrations over the circle.
- **Compared with:** the plan's account of the exercise, and the design;
  not [McDuffSalamon2017].
- **Issue:** #16180.

### Model Dehn twists are built for one turn only

- **Kind:** `difference`.
- **Where:** [Seidel2003], Lemma 1.8 and equation (1.7), for *Dehn twist
  along a framed Lagrangian sphere* in `atlas/symplectic-fibrations.md`.
- **Difference:** Seidel's lemma takes a smooth $R$ that vanishes for large
  $t$ and satisfies $R(-t)=R(t)-kt$ for small $|t|$, for any integer $k$,
  and shows that the time-$2\pi$ map of $R(\mu)$ extends to a compactly
  supported symplectic automorphism $\phi$ of $T^*S^n$ with
  $\phi^*\theta-\theta=dK$. The library's
  `SymplecticGeometry.IsTwistProfile` (`DehnTwist/Model.lean`) asks for
  $k=1$, with the relation for every $t$; `SymplecticGeometry.modelTwist`,
  `SymplecticGeometry.mpullback_modelTwist_liouvilleForm` and the rest of
  the file treat that case only, and $k=-1$ only as the inverse
  (`SymplecticGeometry.coe_modelTwist_symm`). The relation for every $t$
  loses nothing, since the twist depends only on $R$ restricted to
  $[0,\infty)$. The
  page's milestone takes $k=1$, as the library does.
- **Compared with:** [Seidel2003] in arXiv version 2.
- **Issue:** #16182.

### Oriented 2-sphere bundles are bundles with a smooth atlas in Diff⁺(S²)

- **Kind:** `difference`.
- **Where:** `atlas/symplectic-fibrations.md`, *Classification of oriented
  2-sphere bundles over surfaces*, which cites [McDuffSalamon2017],
  Lemma 6.2.3 and Exercise 6.2.4.
- **Difference:** the plan counts the orientable $S^2$-bundles over a
  closed connected oriented surface $B$ up to isomorphism, and says that
  $P\times_{S^1}S^2$ is trivial exactly when the Euler number of the
  principal circle bundle $P$ is even. The library reads an orientable
  bundle as a map with a smooth atlas whose fibre is `OnePoint ℂ` and
  whose coordinate changes lie in `diffPlus`, and an isomorphism as a
  diffeomorphism over $B$. `exists_diffeomorph_prod_xor_ruledSurface`
  says that every such bundle is diffeomorphic over $B$ to exactly one of
  `S × OnePoint ℂ` and the fixed model `ruledSurface S`. That a bundle
  whose total space is orientable has such an atlas, which is the other
  reading of the word, is not proved. The plan's word "orientable" can be
  read the library's way, since the milestone's name speaks of oriented
  bundles. The parity criterion,
  `exists_diffeomorph_prod_iff_even_chernNumber_powerBundle`, holds for
  every smooth principal `Circle`-bundle $P$; it takes as Euler number of
  $P$ the first Chern number of the line bundle `PowerBundle P 1`, that
  is $P\times_{S^1}\mathbb C$ for the weight-one character. Conventions
  for the Euler number differ by a sign, which does not change its
  parity. The library proves it only for smooth bundles, and does not
  show that a topological principal circle bundle has a smooth structure.
- **Compared with:** the plan alone; [McDuffSalamon2017] was read in no
  copy.
- **Issue:** #16184; the parity criterion for every principal circle
  bundle is #16329.

### Real first Chern classes are Chern–Weil de Rham classes

- **Kind:** `difference`.
- **Where:** `atlas/symplectic-fibrations.md`, its convention that real
  cohomology is de Rham cohomology, and *Chern class criterion for
  compatible symplectic forms*, which uses the first Chern classes of $TF$
  and of the vertical bundle only through their images in real cohomology.
- **Difference:** the page takes the image of the integral first Chern class
  in real cohomology and reads it as a de Rham class. The library does not
  define its real first Chern class as the image of the integral one: it
  defines it directly as a de Rham class by Chern–Weil. For a principal
  circle bundle it is $-(2\pi)^{-1}$ times the class of the curvature
  of any connection form (`SymplecticGeometry.realFirstChernClass`); for a
  complex line bundle with a Hermitian metric it is that class of the
  bundle of unitary frames
  (`Bundle.ContMDiffRiemannianMetric.realFirstChernClass`); and for a
  symplectic vector bundle it is the class of the complex bundle given by a
  tamed complex structure
  (`SymplecticGeometry.Bundle.ContMDiffTwoForm.IsNondegenerate.realFirstChernClass`,
  and `TauCeti.SmoothTwoForm.IsNondegenerate.realFirstChernClass` for a
  tangent bundle such as $TF$). The vertical class of the milestone is
  `TauCeti.MapFiber.Atlas.realFirstChernClass_vertical`.
  The page's real $c_1$ is this Chern–Weil class, so the milestone, which
  is stated in de Rham cohomology, needs no translation. Over a closed
  oriented surface the integral of the class is the first Chern number
  (`Bundle.ContMDiffRiemannianMetric.integral_realFirstChernClass`, and
  `SymplecticGeometry.Bundle.ContMDiffComplexStructure.integral_realFirstChernClass`
  for the class of a complex vector bundle, which is behind the vertical
  class and that of $TF$).
  A sign enters only when the class is compared with Tau Ceti's integral
  classes. In the plane, Tau Ceti's local orientation is minus the class of
  the positively oriented standard 2-simplex
  (`TopPair.relClass_fullSimplex_eq_neg_euclideanSpace`, which is
  about `fullSimplex 2` in `EuclideanSpace ℝ (Fin 2)` only). Hence Tau
  Ceti's fundamental class of an oriented surface, and its Thom and Euler
  classes of a complex line bundle, among them `TauCeti.firstChernClass`,
  are the negatives of the classical ones; a Chern number, which pairs two
  such classes, is the classical one. The sign in other dimensions was not
  compared, and this entry claims nothing about it. The de Rham homomorphism
  `TauCeti.deRhamHom` is the classical map: it integrates forms over smooth
  simplices, and so, on a closed surface oriented by $o$, the class of a
  two-form takes the value $\int_o$ on Tau Ceti's fundamental class of $-o$,
  which is the classical fundamental class of $o$
  (`TauCeti.Manifold.Orientation.evalFundamentalClass_singularCohomologyIntChainsIso_hom_deRhamHom_mk`,
  in `Geometry/Manifold/DeRham/FundamentalClass.lean`). Put the other way,
  on Tau Ceti's fundamental class of $o$ it takes the value $-\int_o$; this
  is a sign of Tau Ceti's fundamental class, not of the comparison map.
  This paragraph is the account of the sign that the other entries of this
  file which meet it refer to. The image under `TauCeti.deRhamHom` of
  `Bundle.ContMDiffRiemannianMetric.realFirstChernClass` is expected to be
  minus the real image of `TauCeti.firstChernClass`, which for a line bundle is
  `TauCeti.complexEulerClass`
  (`SymplecticGeometry.Bundle.firstChernClass_eq_complexEulerClass`). The
  main results of
  `Geometry/Manifold/VectorBundle/Hermitian/ChernWeil.lean`, all in the
  namespace `SymplecticGeometry.Bundle`, prove this identity in the
  following cases, not yet for every line bundle: for every line bundle
  over a closed connected oriented surface
  (`deRhamHom_realFirstChernClass_eq_neg_of_connectedSpace`, whose
  numerical form is the integral identity above), for pull-backs and
  descent along them (`deRhamHom_realFirstChernClass_pullback_eq_neg`,
  `deRhamHom_realFirstChernClass_eq_neg_of_pullback`), over a base that a
  surface maps to by a homotopy equivalence
  (`deRhamHom_realFirstChernClass_eq_neg_of_homotopyEquiv`), for every line
  bundle over $\mathbb{CP}^N$
  (`deRhamHom_realFirstChernClass_eq_neg_projectiveSpace`), and for
  pull-backs of `Projectivization.twistCore 1`
  (`deRhamHom_realFirstChernClass_eq_neg`). The same sign, from the plane,
  enters the comparison with Tau Ceti's dual class of a codimension-two
  submanifold, as in the entry *Sign of the exceptional class in the class
  of the blowup form* below.
  `DESIGN.md` gives the reason for the choice (*Departures from the plan's
  advice*, *Real Chern classes*): the Chern–Weil class is defined over every
  Hausdorff $\sigma$-compact base and comes with a curvature form that
  represents it.
- **Compared with:** the plan alone.
- **Issue:** #16167.

### The chart and framing of a Dehn twist are compared only without boundary

- **Kind:** `difference`.
- **Where:** `atlas/symplectic-fibrations.md`, *Dehn twist along a framed
  Lagrangian sphere*, the twist along a sphere; [Seidel2003], §1.1 and the
  paragraph before Proposition 1.11.
- **Difference:** the page lets $M$ have a boundary, with the sphere $L$ in
  its interior. In Seidel's §1.1 a symplectic manifold is compact, with a
  boundary along which a Liouville field points outward. The library's
  twist `SymplecticGeometry.dehnTwist` (`DehnTwist/Sphere.lean`), its
  symplecticity and exactness (`SymplecticGeometry.mpullback_dehnTwist`,
  `SymplecticGeometry.exists_mpullback_dehnTwist_sub_eq`) and its
  independence of the profile
  (`SymplecticGeometry.exists_diffeotopy_dehnTwist_eq_of_isTwistProfile`)
  allow a boundary. Its independence of the chart and of the framing, such as
  `SymplecticGeometry.exists_diffeotopy_dehnTwist_eq`, and hence the
  milestone `SymplecticGeometry.dehnTwist_isSymplectic_and_framing_invariant`,
  assume `[I.Boundaryless]`. For a manifold with boundary they apply to its
  interior, where the twist and the isotopies have compact support, but the
  library does not state the passage back to $M$. `design/dehn-twists.md`
  (*Decisions*) makes this choice.
- **Compared with:** the plan; [Seidel2003] in arXiv version 2.
- **Issue:** #16182.

### The coefficients on the nontrivial 2-sphere bundle are integrals over two sections

- **Kind:** `difference`.
- **Where:** `atlas/symplectic-fibrations.md`, *Symplectic classes on the
  nontrivial 2-sphere bundle over a surface*, and the basis $b_\pm$ that
  the page takes from [McDuffSalamon2017], equation (6.2.1).
- **Difference:** the plan writes a class as $a=\mu_+b_++\mu_-b_-$ in the
  basis $b_+=\mathrm{PD}([B_1])$, $b_-=-\mathrm{PD}([B_{-1}])$ of
  $H^2(X_B;\mathbb R)$. The library uses no Poincaré duality here: its
  `ruledCoefficients S a` is the pair of integrals over $B$ of the
  pull-backs of $a$ along the two pole sections of `ruledSurface S`, the
  one through `0` first and the one through `∞` second. By the pairings
  $\langle b_\pm,[B_{\pm1}]\rangle=1$ and
  $\langle b_\pm,[B_{\mp1}]\rangle=0$ that the plan gives, this pair is
  $(\mu_-,\mu_+)$ when the section through `∞` is $B_1$ and the one
  through `0` is $B_{-1}$. The library makes that choice by the vertical
  Chern numbers $1$ and $-1$ of the two sections
  (`verticalChernNumber_poleSection_ruledSurface`), and checks it against
  the fibre integral $\mu_+-\mu_-$ of a class
  (`fiberInclusionIntegral_ruledSurfaceAtlas_eq_sub`). It proves neither
  that these Chern numbers are the self-intersections of the sections,
  nor the relations $[B_{k+2}]=[B_k]+[F]$, nor that $b_\pm$ is a basis.
  So the milestone `ruledCoefficients_abs_lt_and_exists_isOrientedCompatible`
  reads the plan's $(\mu_-,\mu_+)$ as `ruledCoefficients S a`, in that
  order.
- **Compared with:** the plan alone; [McDuffSalamon2017] was read in no
  copy.
- **Issue:** #16184.

### The flux group is the set of fluxes of smooth loops

- **Kind:** `difference`.
- **Where:** `atlas/symplectic-fibrations.md`, the flux group $\Gamma_\sigma$
  and its countability, used by *Coupling form of a symplectic connection*,
  *Curvature identity for symplectic connections* and *Characterization of
  Hamiltonian fibrations*; McDuff–Salamon [McDuffSalamon2017], Definition
  10.2.9 and the countability of $\Gamma_\sigma$ stated after it.
- **Difference:** the book defines $\Gamma_\sigma$ as the image under the
  flux of the fundamental group of $\mathrm{Symp}_0$, the identity
  component of the symplectomorphism group with its topology, so it uses
  continuous loops in that group. It proves that $\Gamma_\sigma$ is
  countable through the local contractibility of $\mathrm{Symp}_0$. The
  library's flux group is instead Tau Ceti's `TauCeti.fluxGroup σ`, which is
  not defined through a fundamental group: its elements are the fluxes of
  diffeotopies, smooth in time and space, that preserve `σ` at every time
  and end at the identity. A $C^\infty$ topology on diffeomorphism groups
  is available (Tau Ceti's `Diffeomorph.weakWhitneyTopology`), but neither
  the library nor Tau Ceti compares continuous loops in it with smooth ones,
  and the library's proof of countability does not use it.
  `TauCeti.countable_fluxGroup`
  (`SymplecticGeometry/Geometry/Symplectic/Flux/Countable.lean`) proves
  that this set is countable, for any closed `σ` on a closed manifold,
  connected or not. Every smooth loop is a continuous loop in
  $\mathrm{Symp}_0$ (`TauCeti.Diffeotopy.continuous_timeSlice`), so this
  set lies in the book's $\Gamma_\sigma$. But neither the library nor its
  design shows the reverse inclusion, which would need every continuous
  loop in $\mathrm{Symp}_0$ to be homotopic to a smooth one. So the
  library's countability is about a group that may be smaller than the
  book's. Proposition 10.2.12 is not affected:
  `TauCeti.Diffeotopy.isHamiltonian_of_forall_timeSlice_mem_hamiltonianGroup`
  (`SymplecticGeometry/Geometry/Symplectic/Flux/Family.lean`) is about
  smooth paths, as the book's is, and its proof needs only the
  countability of the smaller group.
- **Compared with:** the plan's account of the book
  (`atlas/symplectic-fibrations.md`, its notes on the flux group and its
  conventions) and `design/flux-homomorphism.md`, Decisions 1 and 4; the
  book itself was not read.
- **Issue:** #16177.

### The one framing of a Lagrangian 2-sphere is not proved

- **Kind:** `difference`.
- **Where:** [Seidel2008], §1a, for *Dehn twist along a framed Lagrangian
  sphere* in `atlas/symplectic-fibrations.md`.
- **Difference:** for a Lagrangian 2-sphere in a closed symplectic
  4-manifold, Seidel explains that the twist does not depend on the
  identification of $S^2$ with $L$, since the model twist commutes with
  $O(3)$ and $\mathrm{Diff}(S^2)$ is homotopy equivalent to $O(3)$ by Smale's theorem.
  The library proves only that the twist depends on the class of the
  parametrization under `SymplecticGeometry.FramingRel`, for every $n$; it
  does not prove that any two parametrizations of a 2-sphere, or of a
  circle, are related. `DESIGN.md` (part 55) and `design/dehn-twists.md`
  (*Milestones*) leave this out of the milestone, so that the part does not
  wait for *Diffeomorphisms of the 2-sphere*. The page mentions the fact
  among its remarks, not in the statement of the milestone.
- **Compared with:** [Seidel2008] in arXiv version 3; for the same fact in
  [Seidel1997Thesis], Proposition 2.3, the thesis was not read.
- **Issue:** #16182.

## atlas/constructing-symplectic-manifolds.md

**Sources not read:** Donaldson1996, Donaldson1999, EliashbergMishachev2002,
Gompf1995, McDuff1991, McDuffPolterovich1994, McDuffSalamon2017.

### Asymptotic holomorphy is measured by jets in rescaled charts

- **Kind:** `difference`.
- **Where:** `atlas/constructing-symplectic-manifolds.md`, the definition of
  asymptotically holomorphic sequences before *Asymptotically holomorphic
  peak sections*, and through it that milestone, *Global uniform
  transversality of asymptotically holomorphic sections* and *Lefschetz
  connectivity of asymptotically holomorphic hypersurfaces*; Auroux
  [Auroux2002], Definition 1.
- **Difference:** Auroux, and the plan after him, call a sequence $s_k$
  asymptotically holomorphic when the covariant derivatives
  $\nabla^ps_k$ of every order are bounded, in the metric $g_k$, by
  constants $C_p$ that do not depend on $k$, and those of $\bar\partial s_k$
  by $C_pk^{-1/2}$. The library's
  `RescaledUnitaryCharts.IsAsymptoticallyHolomorphic`
  (`Geometry/Symplectic/AsymptoticallyHolomorphic/Basic.lean`) takes a
  family `D` of rescaled unitary charts and frames as a parameter, and asks,
  for all large $k$ and every centre $x$, that the reading of $s_k$ in the
  chart and frame of `D` at $x$, and its $\bar\partial$ reading, be smooth
  at the centre, and that the norms of their iterated derivatives at the
  centre, up to each order $r$ (`jetNorm`, `dbarJetNorm` in
  `Reading.lean`), be at most $C_r$ and $C_rk^{-1/2}$. The design
  (`design/asymptotically-holomorphic-sections.md`, *How the
  $k$-dependent estimates are written*) chose this form so that the
  estimates are written in charts. The library shows that, at the centre
  of each chart, the two kinds of bounds agree up to constants, at every
  order and in both directions, with constants that depend neither on $k$
  nor on the centre. Take Tau Ceti's
  `CovariantDerivative.iteratedCovariantDerivative` built from the metric
  $g_J=\sigma(\cdot,J\cdot)$ through its Levi-Civita connection, from
  `powerConnection` on $L^{\otimes k}$, and from the connection these two
  induce on $T^*M\otimes L^{\otimes k}$. Then the sum over $p\le r$
  of $(2\pi k)^{-p/2}\|\nabla^ps_k(x)\|$ and the jet norm of order $r$ of
  $s_k$ at $x$ bound each other
  (`RescaledUnitaryCharts.exists_sum_rpow_mul_norm_iteratedCovariantDerivative_le_jetNorm`,
  `RescaledUnitaryCharts.exists_jetNorm_le_sum_rpow_mul_norm_iteratedCovariantDerivative`
  in `CovariantJet/Basic.lean`), and so do the sum over $p\le r$ of
  $(2\pi k)^{-(p+1)/2}\|\nabla^p\bar\partial s_k(x)\|$ and the
  $\bar\partial$ jet norm of order $r$
  (`RescaledUnitaryCharts.exists_sum_rpow_mul_norm_iteratedCovariantDerivative_zeroOnePart_le_dbarJetNorm`,
  `RescaledUnitaryCharts.exists_dbarJetNorm_le_sum_rpow_mul_norm_iteratedCovariantDerivative_zeroOnePart`
  in `CovariantJet/Dbar.lean`). These need the reading of $s_k$ to be
  $C^r$, respectively $C^{r+1}$, at the centre, which the definition
  provides. The factors $(2\pi k)^{-1/2}$ per slot turn norms in $g_J$
  into norms in $g_k=2\pi k\,g_J$. So, for sequences whose readings are
  smooth at the centres, the library's notion and the source's agree,
  for every family `D`, and two families `D`, `D'` for the same $\sigma$,
  $J$, $\alpha$, with positive radii, give the same notion
  (`RescaledUnitaryCharts.isAsymptoticallyHolomorphic_iff` in
  `CovariantJet/ChartFamily.lean`). What still differs is only the form
  of the definition, which takes the family as a parameter. So
  `exists_peakSection_estimates`, `exists_isUniformlyTransverse` and
  `IsUniformlyTransverse.exists_relCWComplex_homotopyEquiv_zeroSet` name
  a family of charts in their statements, and their Gaussian bounds are
  bounds on jets in that family. The
  hypersurface theorem `exists_symplecticHypersurface` mentions no chart
  and is not affected. The estimates use explicit constants and "for all
  large $k$" (`Filter.atTop`), as the plan's do, and no
  `Asymptotics.IsBigO`.
- **Compared with:** [Auroux2002], Definition 1 and Theorem 1, in the arXiv
  copy (math/0204286v1); [Auroux1997], Proposition 2, in the author's copy
  that `references.bib` links; and the plan.
- **Issue:** #16187.

### Auroux's avoidance estimate is proved for maps to ℂⁿ⁺¹ only

- **Kind:** `difference`.
- **Where:** Auroux [Auroux2000], Proposition 2, which
  `atlas/constructing-symplectic-manifolds.md` cites for *Local quantitative
  transversality for approximately holomorphic functions*.
- **Difference:** Auroux's proposition takes maps $f$ from the ball of
  radius $\frac{11}{10}$ in $\mathbb C^n$ to $\mathbb C^m$ for every $m>n$,
  with $|f|\le1$, $|\bar\partial f|\le\eta$ and
  $|\nabla\bar\partial f|\le\eta$, for every $\delta$ with
  $0<\delta<\frac12$ and $\eta=\delta\log(\delta^{-1})^{-p}$; it gives a
  $w$ with $|w|\le\delta$ and $|f-w|\ge\eta$ on the unit ball, and the same
  for one-parameter families, with $w_t$ continuous in $t$. The library's
  forms in `Analysis/Complex/Avoidance.lean` (`exists_infDist_image_ge`,
  `exists_infDist_iUnion_image_ge`,
  `exists_norm_le_lt_infDist_image_of_norm_le`,
  `exists_norm_le_lt_infDist_iUnion_image_of_norm_le`) have $m=n+1$ only,
  and hold for $\delta$ below some $\delta_0$ that the proof does not
  make explicit; there is no version for families. They need less of the
  maps (`C¹`, with a sup bound on $\bar\partial$ and none on its
  derivative) and also treat finitely many maps at once. The case $m>n+1$
  follows from $m=n+1$ by keeping $n+1$ of the coordinates, as Auroux
  notes, but the library does not state it; no part of the library needs
  it or the families.
- **Compared with:** [Auroux2000], Proposition 2 and the start of its proof
  in §2.3, in the author's copy that `references.bib` links.
- **Issue:** #16187.

### Cieliebak–Eliashberg's gradient-like condition with a constant

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], (9.9) in §9.3 and Definition
  11.10, with the definition of a Weinstein structure in the introduction
  (p. 4); for the Weinstein structures of *Passage between Stein and
  Weinstein structures* in `atlas/constructing-symplectic-manifolds.md`.
- **Difference:** in (9.9), $X$ is gradient-like for $\varphi$ when
  $X\cdot\varphi \ge \delta(|X|^2 + |d\varphi|^2)$ for some Riemannian
  metric and some constant $\delta > 0$. The library's `IsGradientLike`
  (`Geometry/Manifold/Morse/GradientLike/Basic.lean`), which
  `IsWeinsteinStructure` and `IsWeinsteinDomain` use, lets $\delta$ be a
  positive continuous function. The book's condition implies the
  library's. The converse holds on a compact set, where $\delta$ has a
  positive minimum, and away from the zeros of $X$, where the metric
  $d\varphi\otimes d\varphi/d\varphi(X)$ plus any metric on
  $\ker d\varphi$ makes $X$ the gradient of $\varphi$ and gives
  $\delta = 1/2$; the condition with a fixed $\delta$ survives convex
  combinations of metrics, since $|d\varphi|^2$ is a convex function of
  the metric. So the two agree for Weinstein domains (the field points
  out along the boundary, and `IsWeinsteinDomain.finite_criticalPoints`)
  and for Weinstein structures with finitely many critical points. They
  differ near infinitely many zeros: on the disjoint union of planes
  $\mathbb{N}\times\mathbb{C}$, the structure with the standard form,
  $X = \tfrac12 r\partial_r + k\partial_\theta$ and
  $\varphi = r^2 + k$ on the $k$-th plane satisfies the library's
  condition, with $\delta$ constant on each plane, but no metric gives a
  constant: at the zero of the $k$-th plane, averaging the linearized
  inequality over the unit circle bounds $\delta$ by a multiple of
  $1/k$. (The example is disconnected; a connected one was not
  checked.) Of the milestone's theorem
  `exists_isWeinsteinStructure_of_isSteinFunction_and_areWeinsteinHomotopic`
  (`Geometry/Symplectic/Weinstein/Stein/Basic.lean`), the second half
  takes a Weinstein structure in the library's sense, so it assumes less
  than the book, but the members of its homotopy are also Weinstein
  structures only in that sense. The first half concludes only the
  library's condition, although $X_\psi$ is the gradient of $\psi$ for
  the metric of $\omega_\psi$ and $J$, so it meets (9.9) with
  $\delta = 1/2$. The other conditions of Definition 11.10 and of the
  introduction's definition are those of the library: an exhausting
  function is a proper one bounded below; birth–death points are the
  subject of *Cieliebak–Eliashberg's Theorem 13.9 without its fixed
  function*; and for a domain, `IsWeinsteinDomain` asks that the
  function be constant on the boundary and below that value inside, with
  $d\varphi(Y) > 0$ on the boundary. The book gets the last from its
  Lyapunov cobordisms (Definition 9.26), whose field points outwards along
  the upper boundary, and the inequality inside because the function has
  no interior maximum in positive dimension, a zero of a Liouville field
  having index at most half the dimension (Lemma 11.13 (a)).
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: §9.3 with (9.9) and (9.10), Definition
  9.26, Definition 11.10 with the paragraph after it, Remark 11.11, Lemma
  11.13 (a) and the introduction (p. 4). McDuff–Salamon's Definition
  7.4.5, which the module docstring of `GradientLike/Basic.lean` also
  cites, was read in no copy.
- **Issue:** #16361.

### Cieliebak–Eliashberg's Lemma 12.7 (i) with one constant on both ends

- **Kind:** `error`.
- **Where:** [CieliebakEliashberg2012], §12.2, Lemma 12.7 (i), read with
  the book's definition, just before Lemma 12.5, of two Weinstein
  structures that agree up to scaling on a subset; the book invokes the
  lemma in the proof of Theorem 13.6, for *Passage between Stein and
  Weinstein structures* in `atlas/constructing-symplectic-manifolds.md`,
  in Chapter 14, and in the proof of Theorem 15.1 (§15.2).
- **Error:** on a product cobordism $W = [a,d]\times\Sigma$ with
  $\varphi(r,x) = r$ and $W' = ([a,b]\cup[c,d])\times\Sigma$, the lemma
  lifts a path $W'_t$ of Weinstein structures on $W'$ with function
  $\varphi$, starting at the restriction of a structure $W$, to a path
  $W_t$ on $W$ with function $\varphi$, starting at $W$, whose
  restriction to $W'$ is $W'_t$ up to scaling. By the book's definition,
  agreeing up to scaling on a subset means that one structure is
  $(C\omega, X, \varphi)$ for the other's $(\omega, X, \varphi)$ and a
  single constant $C > 0$. Read so on $W'$, which has two components, (i)
  is false. Take a closed manifold $\Sigma$ of dimension $2n - 1$ with a
  contact form $\alpha$, $\lambda = e^r\alpha$ on $[0,3]\times\Sigma$,
  $b = 1$, $c = 2$, and let $W'_t$ have the Liouville form
  $e^{4t}\lambda$ on $[0,1]\times\Sigma$ and $\lambda$ on
  $[2,3]\times\Sigma$; both have the Liouville field $\partial_r$, which
  is gradient-like for $r$. If $W_t$ had the form $C_t e^{4t}\lambda$
  near $\{1\}\times\Sigma$ and $C_t\lambda$ near $\{2\}\times\Sigma$,
  Stokes' theorem on $[1,2]\times\Sigma$ would give
  $\int (d\lambda_t)^n = C_t^n\,(e^{2n} - e^{n(1+4t)})
  \int_\Sigma \alpha\wedge(d\alpha)^{n-1}$, which is not positive for
  $t \ge 1/4$. But $(d\lambda_t)^n$ is a volume form for every $t$,
  continuous in $t$ and positive at $t = 0$ for the orientation in which
  that integral over $\Sigma$ is positive, so its integral is positive.
  For $n = 1$, $\Sigma = S^1$ and $\alpha = d\theta$ this is the test of
  #16139. With a constant for each end the path lifts: $e^{4t}\lambda$ on
  all of $W$ is $W'_t$ on the lower end and $e^{4t}$ times it on the
  upper one. The proof does not say which reading it gives: it first
  multiplies the path on $W'$ by $e^{\sigma\circ\varphi}$ for an
  increasing $\sigma$, and does not say how that factor is removed again
  on $W'$.
- **Fix:** the library does not use Lemma 12.7. At the top of each step
  of row 19 of `design/stein-weinstein.md` it uses
  `IsWeinsteinHomotopy.exists_isWeinsteinHomotopy_exp_smul_above`
  (`Geometry/Symplectic/Weinstein/Handle/Homotopy/Collar/Top.lean`),
  which keeps the given homotopy as it is below a regular collar and is
  the starting structure scaled by $e^{Ct}$ above it: the reading with a
  constant for each end, equal to $1$ at the lower one. Whether the uses
  of Lemma 12.7 in the proof of Theorem 13.6, in Chapter 14 and in the
  proof of Theorem 15.1 (§15.2) need only that reading was not checked.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: §12.2, the definition before Lemma 12.5,
  Lemma 12.7 and its proof.
- **Issue:** #16148.

### Cieliebak–Eliashberg's Lemma 5.40 only at the real points of ℂⁿ

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], Lemma 5.40, used through the
  proof of Proposition 8.12 for *Passage between Stein and Weinstein
  structures* in `atlas/constructing-symplectic-manifolds.md`.
- **Difference:** the lemma extends a real analytic map from a real
  analytic totally real submanifold $M$ of half dimension in a complex
  manifold $V$, uniquely, to a holomorphic map on a neighbourhood of all
  of $M$; when the map is a real analytic diffeomorphism onto a totally
  real submanifold of a complex manifold of the same dimension, the
  extension is a biholomorphism between neighbourhoods of the two. The
  design of `Geometry/Manifold/Complex/Complexification.lean` in
  `design/stein-weinstein.md` (issues 19b and 19c) states it only for
  $M$ an open set of real points of $\mathbb{C}^\iota$:
  `ContMDiffOn.exists_complexification` extends the map to an open set
  whose real points are those of the given one,
  `MDifferentiableOn.eqOn_of_forall_real` gives uniqueness on
  preconnected open sets that contain the real parts of their points,
  and `MDifferentiableOn.exists_isOpen_injOn_bijective_mfderiv` gives a
  biholomorphism only near a compact set on which the map is injective.
  That is all that the design's use, one disc at a time, needs.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at the `url` of
  `references.bib`.
- **Issue:** #16106.

### Cieliebak–Eliashberg's Lemma 8.7 only for a disc

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], Lemma 8.7, used in Step 3 of the
  proof of Proposition 13.12 for *Passage between Stein and Weinstein
  structures* in `atlas/constructing-symplectic-manifolds.md`.
- **Difference:** the lemma takes any compact totally real submanifold
  $L$, possibly with boundary, and a nowhere vanishing field $X$ tangent
  to $L$ and gradient-like for $\varphi$, and gives a $J$-convex
  $\tilde\varphi$ near $L$, equal to $\varphi$ on $L$ and near the
  compact $K$, with $\nabla\tilde\varphi = X$ along $L$ and with $L$
  $J$-orthogonal to the level sets of $\tilde\varphi$. Row 19g of
  `design/stein-weinstein.md`,
  `Manifold.IsSmoothEmbedding.exists_isManifoldStrictlyPlurisubharmonicAt_dCLiouvilleField_eq`,
  states it only for $L$ the image of a closed ball under a smooth
  embedding, and does not conclude that $L$ is $J$-orthogonal to the
  level sets of the new function; no step of the design reads that
  conclusion. It allows the field to vanish at points where the given
  function already has the prescribed germ, which the lemma does not.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at the `url` of
  `references.bib`.
- **Issue:** #16106.

### Cieliebak–Eliashberg's Proposition 13.12 with a new almost complex structure and without its diffeotopy

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], §13.3, Proposition 13.12 and its
  proof, from which the book proves Theorem 13.4 and, through it,
  Theorem 13.5; for *Passage between Stein and Weinstein structures* in
  `atlas/constructing-symplectic-manifolds.md`.
- **Difference:** the proposition assumes what Theorem 13.4 does: a
  Weinstein cobordism $(W,\omega,X,\varphi)$ with an integrable complex
  structure $J$ on all of $W$, such that near $\partial_-W$ the function
  $\varphi$ is $J$-convex and the structure is $W(J,\varphi)$, and such
  that $J$ is homotopic rel $\partial_-W$ to an almost complex structure
  compatible with $\omega$. It gives a Weinstein homotopy
  $(\omega_t, X_t, \varphi_t)$ and a regular value $c$ of $\varphi_1$
  with (i) the homotopy starts at the given structure and agrees with it
  near $\partial_-W$ and up to scaling near $\partial_+W$; (ii)
  $\varphi_1$ is $J$-convex on $\{\varphi_1 \le c\}$, where the end
  structure is $W(J,\varphi_1)$ for the given $J$; (iii) $\varphi_1$ has
  no critical point in $\{\varphi_1 \ge c\}$; (iv)
  $\varphi_t = \varphi\circ f_t$ for a diffeotopy $f_t$ fixed near
  $\partial W$ with $f_0 = \mathrm{id}$. The module docstring of
  `Geometry/Symplectic/Weinstein/Stein/Handle.lean` presents
  `IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_sublevel`
  as the outcome of the library's proof of Proposition 13.12, which
  follows the proof of Theorem 13.6 for a point instead. It crosses one
  nondegenerate critical point `p` on a manifold without boundary,
  starting from a structure that is Stein for an almost complex `J` only
  on an open set around `{f ≤ l}`, and its end (`SteinSublevelStep`) is
  the Stein structure of its function on an open set around `{f ≤ m}`
  for a new almost complex structure `J'`, equal to `J` near `{f ≤ a}`.
  So (ii) holds for `J'` and not for a given integrable structure on the
  whole manifold: the setting is that of Theorems 13.5 and 13.6, where
  the complex structure is built along the way, and the two statements
  are not comparable. Conclusion (i) holds in the form of the fields
  `ωt_apply_of_mem`, `Xt_apply_of_mem`, `ft_apply_of_mem` (fixed near
  `{f ≤ a}`) and `ωt_apply_of_le`, `Xt_apply_of_le`, `ft_apply_of_le`
  (above the level `c''` the function and the field are fixed and the
  form is `exp (μ t) • σ`), and (iii) in the form of
  `SteinSublevelStep.exists_pos_forall_mem_Ioo_preimage_Iic_subset`: at
  and above a level just above `ρ 1`, the critical points of `ft 1` are
  those of `f` above `b`.
  Conclusion (iv) is neither stated nor planned by the design: a step
  gives instead that no function `ft t` has a critical point that `f`
  does not have, that each maps the band `{a < f ≤ c''}` into
  `Ioc a c''`, and that `{ft t ≤ ρ t} = {f ≤ m}` along a smooth path `ρ`
  of regular values. In §13.3 the book uses (iv) to derive Theorem 13.4,
  which the library does not state; how the end function differs from
  the book's fixed one is in *Cieliebak–Eliashberg's Theorem 13.9
  without its fixed function*.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: §13.2, Theorems 13.4–13.6 and the proof
  of Theorem 13.5; §13.3, Proposition 13.12 and its proof, and the proofs
  of Theorems 13.4 and 13.6.
- **Issue:** #16360.

### Cieliebak–Eliashberg's Proposition 8.12 without C⁰-smallness

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], §8.3, Proposition 8.12 and
  Remark 8.13, used in a parametric form in Step 1 of the proof of
  Theorem 13.6, for *Passage between Stein and Weinstein structures* in
  `atlas/constructing-symplectic-manifolds.md`.
- **Difference:** the proposition takes an almost complex manifold
  $(W,J)$ of dimension $2n$ with compact boundary $\partial_-W$, near
  which $J$ is integrable, and an embedded totally real $k$-disc
  $\Delta$, $k \le n$, attached transversely to $\partial_-W$ along
  $\partial\Delta$. It gives a $C^0$-small perturbation $\tilde J$ of $J$
  that is integrable near $\partial_-W \cup \Delta$, equals $J$ near
  $\partial_-W$ and outside a neighbourhood of $\Delta$, and for which
  $\Delta$ is totally real; Remark 8.13 adds a parametric version.
  `TauCeti.SmoothAlmostComplexStructure.exists_isIntegrable_nhds_disc`
  and `TauCeti.SmoothAlmostComplexStructure.exists_isIntegrable_nhds_disc_of_tames`
  (`Geometry/Manifold/Complex/TotallyReal/DiscNeighborhood.lean`; *The
  integrable structure across one handle* in `design/stein-weinstein.md`)
  work on a manifold without boundary, with a closed set `W` inside an
  open set where `J` is integrable in place of the collar of
  $\partial_-W$, and with a smooth injective immersion `ι` of a ball of
  radius greater than `1` whose tangent images are totally real, with no
  condition of attachment. They give `J'` equal to `J` off a compact set
  `Z` disjoint from `W`, integrable on an open set around `W` and the
  image of the closed unit ball, along which `ι` stays totally real; the
  second also gives that a two-form that tames `J` along that image
  tames `J'` near it, which is the form that the library's proof of
  Proposition 13.12 uses. Neither says that `J'` is $C^0$-close to `J`,
  nor puts `Z` inside a prescribed neighbourhood of the disc, and there
  is no parametric version (see *Cieliebak–Eliashberg's Theorem 13.6
  only for a point*).
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: §8.3, Proposition 8.12, its proof and
  Remark 8.13; §13.3, Step 1 of the proof of Theorem 13.6.
- **Issue:** #16360.

### Cieliebak–Eliashberg's Theorem 13.6 only for a point

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], §13.2, Theorem 13.6, for
  *Passage between Stein and Weinstein structures* in
  `atlas/constructing-symplectic-manifolds.md`.
- **Difference:** the theorem takes a family of Weinstein cobordism
  structures $(W,\omega_u,X_u,\varphi)$, $u \in D^k$, $k \ge 0$, with one
  Morse function $\varphi$, Stein near $\partial_-W$ for every $u$ and on
  all of $W$ for $u \in \partial D^k$. After a target reparametrization
  of $\varphi$ it gives Stein structures $(J_u,\varphi)$ extending the
  given ones near $\partial_-W$ and for $u \in \partial D^k$, and a
  homotopy with fixed function from $W(J_u,\varphi)$ to the given family,
  fixed near $\partial_-W$ and for $u \in \partial D^k$; Corollary 13.7,
  a weak homotopy equivalence, follows from it, and is equivalent to it
  without the condition near $\partial_-W$. The library proves no case
  of Theorem 13.6, nor of Theorem 13.5, as the book states them. It
  proves a step across one critical level, on a manifold without
  boundary, that follows the book's proof with a point as parameter
  space but ends Stein for a new almost complex structure and moves the
  function
  (`IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_sublevel`,
  `Geometry/Symplectic/Weinstein/Stein/Handle.lean`, whose module
  docstring credits Theorem 13.6), and from it the result for a whole
  manifold that *Cieliebak–Eliashberg's Theorem 13.9 without its fixed
  function* describes. `design/stein-weinstein.md` plans no family
  version, nor the parametric forms of Proposition 8.12, Lemma 8.7,
  Proposition 12.14 and Theorem 8.5 that the book's proof uses. The
  milestone needs only a point.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: §13.2, Theorems 13.5 and 13.6 and
  Corollary 13.7; §13.3, the proof of Theorem 13.6.
- **Issue:** #16360.

### Cieliebak–Eliashberg's Theorem 13.9 without its fixed function

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], Theorem 13.9 and Theorem 1.1
  (a), for *Passage between Stein and Weinstein structures* in
  `atlas/constructing-symplectic-manifolds.md`; and the versions for
  cobordisms, Theorems 13.4–13.6.
- **Difference:** the book gives, on a Weinstein manifold
  $(V,\omega,X,\varphi)$, a Stein structure $(J,\varphi)$ with the same
  function, up to a target reparametrization that Theorem 1.1 leaves
  out of its notation, and a Weinstein homotopy to $W(J,\varphi)$ with
  the function fixed. In Theorem 13.9, $\varphi$ is an exhausting Morse
  function (Definition 11.10). In Theorem 1.1 (a), $\varphi$ is an
  exhausting generalized Morse function, since the introduction defines
  Weinstein structures that way (p. 4); the remark after Corollary 13.7
  (p. 274) extends that corollary to generalized Morse functions.
  Theorems 13.4, 13.5 and 13.6 keep the function in the same way, within
  an ambient complex structure, relative to the lower boundary, and for
  families. The theorem
  `IsWeinsteinStructure.exists_isSteinFunction_areWeinsteinHomotopic`
  (`Geometry/Symplectic/Weinstein/Stein/Basic.lean`; rows 20 and 21 of
  `design/stein-weinstein.md`), which is also the second conjunct of the
  milestone
  `exists_isWeinsteinStructure_of_isSteinFunction_and_areWeinsteinHomotopic`,
  gives a Stein function `ψ` and a homotopy that need not fix the
  function, and `ψ` need not be a reparametrization of the given one.
  The plan's milestone asks only for a homotopy through Weinstein
  structures, so it can be read in this weaker form or in the book's.
  Neither the book nor the design assumes anything on the dimension.

  The homotopy is that of
  `IsWeinsteinStructure.exists_areWeinsteinHomotopic_isSteinStructureOn_top`
  (`Geometry/Symplectic/Weinstein/Stein/Exhaustion.lean`), made of five
  pieces, and four of them may change the function:
  1. `IsWeinsteinStructure.exists_isWeinsteinHomotopy_isMorse` (row 18g)
     perturbs the function near each birth–death point to make it Morse.
     The library's Weinstein structures allow such points. Definition
     11.10, and so Theorem 13.9, excludes them, but Theorem 1.1 (a)
     admits them and keeps the function there, so this piece changes the
     function in a case that Theorem 1.1 (a) covers.
  2. `IsWeinsteinStructure.exists_isWeinsteinHomotopy_injOn_criticalPoints`
     (row 20b) moves the critical values apart, so that each step of the
     induction crosses a single critical point.
  3. The rescaling of the Liouville form,
     `IsWeinsteinStructure.isWeinsteinHomotopy_rescale`, holds the
     function fixed.
  4. The induction over sublevels,
     `IsWeinsteinStructure.nonempty_steinInduction` (row 19), crosses each
     critical level by the route of #14240 (`design/stein-weinstein.md`,
     *The route: a marked regular level and a scaled top*). A step starts
     from the function $g$ of the current stage, which the earlier pieces
     and steps may already have changed, and has its own marked regular
     level $m$. It keeps the sublevel $\{g\le m\}$ as a set
     (`SteinSublevelStep.preimage_Iic_ρ`), but its end function there
     need not be a reparametrization of $g$; in particular it need not
     be `κ 1 ∘ g` (*The comparison inside the handle* in the design).
  5. `IsWeinsteinStructure.isWeinsteinHomotopy_comp_of_tendsto` replaces
     the limit function `f ∞` by `exp ∘ f ∞`. This is a change of
     target, but `f ∞` need not be target equivalent to the given
     function.

  Why: across one critical level the book pulls the Stein structure back
  by a diffeomorphism that takes the sublevels of the given function to
  those of the $J$-convex one (Lemma 9.29), and then joins the result to
  the given structure with the function fixed (Theorem 6.23 and
  Corollary 12.3). The design calls this route (i)
  (`design/stein-weinstein.md`, *The comparison inside the handle: the
  marked regular level (#14240)*) and names three ingredients for it
  that neither the library nor Tau Ceti has: Lemma 9.29, which compares
  two functions across the critical level; a Morse lemma with
  parameters, since near the critical point the function is the point
  model of row 18d and not a reparametrization of the given one; and a
  homotopy with fixed function across the critical level, where the
  level is singular, built from the isotopies of contact structures that
  the Gray theorems (`Geometry/Contact/Gray.lean` and Tau Ceti's) give
  on the regular levels only. The marked regular level reuses the rows
  already built inside the handle and gives all that the induction
  needs, so it was taken instead.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at the `url` of
  `references.bib`: Theorem 1.1 (a) with the convention on target
  equivalence just before it and the definition of a Weinstein structure
  (p. 4), Definition 11.10, Section 13.2 with Theorems 13.4–13.6 and
  13.9, the proofs of Theorems 13.4 and 13.5 and of Proposition 13.12,
  the remark after Corollary 13.7 (pp. 273–274), and the proof of
  Theorem 8.16, along which the book derives Theorem 13.9; and, for the
  three ingredients of route (i), `design/stein-weinstein.md`.
- **Issue:** #16106, #16143.

### Cieliebak–Eliashberg's Theorem 5.53 only on compact sets

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], Theorem 5.53, used through the
  proof of Proposition 8.12 for *Passage between Stein and Weinstein
  structures* in `atlas/constructing-symplectic-manifolds.md`.
- **Difference:** the theorem approximates a smooth section of a real
  analytic fibre bundle over a real analytic manifold by real analytic
  sections, in $C^k$ within a positive continuous function on the whole
  base, and keeps the normal $d$-jet of the section along a properly
  embedded real analytic submanifold on which that jet is real analytic.
  Issue 19a of
  `design/stein-weinstein.md`, `ContDiff.exists_analyticOnNhd_near`,
  approximates maps from a Euclidean space to a finite-dimensional space
  in $C^r$ within a constant on a compact set, with no jet condition, and
  issue 19d approximates a totally real embedding into a complex
  manifold in $C^1$ on a compact set. The design needs no more.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at the `url` of
  `references.bib`.
- **Issue:** #16106.

### Cieliebak–Eliashberg's Theorem 8.5 in a relative form

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], Theorem 8.5, used in Step 4 of
  the proof of Proposition 13.12 for *Passage between Stein and Weinstein
  structures* in `atlas/constructing-symplectic-manifolds.md`.
- **Difference:** the theorem takes a $J$-convex Morse function
  $\varphi$ on a complex cobordism with $J$-concave lower boundary and a
  critical point $p$, and gives a $J$-convex $\psi$ on the whole
  cobordism, equal to $\varphi$ near the lower boundary and outside a
  neighbourhood of the stable disc, target equivalent to $\varphi$ near
  the disc, whose only critical point near the disc is $p$ with the same
  stable disc, and with a level set that surrounds the lower boundary and
  the disc; it also gives a homotopy of such functions from $\varphi$,
  and a version that keeps a larger totally real submanifold
  $J$-orthogonal to the levels. Row 19h5 of `design/stein-weinstein.md`,
  `IsJOrthogonallyAttached.exists_surround_eqOn_steinGerm`, works on a
  manifold without boundary, with the sublevel `{φ ≤ 0}` in place of
  the lower boundary, and gives a function equal to a second given
  function `φ̂` near the disc and the collar, equal to `κ̃ ∘ φ` (not to
  `φ`) near the points outside a neighbourhood `U` of the disc where
  `φ < 0`, strictly plurisubharmonic only on its compact sublevel below
  the regular level `c₀`, with critical points there only at `p` and
  at critical points of `φ`. It gives no homotopy of functions and no
  totally real version. The two statements are not comparable; the
  design uses only its own.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at the `url` of
  `references.bib`.
- **Issue:** #16106.

### Cieliebak–Eliashberg's Weinstein homotopies with a single regular barrier

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], §11.6, Definition 11.19 and the
  definition of simple and composed Morse homotopies after it (author
  version, p. 246), with Definition 11.5; the notion of homotopy in
  Theorem 1.1 (a) and in *Passage between Stein and Weinstein structures*
  in `atlas/constructing-symplectic-manifolds.md`, whose notes for
  formalizers point to these places.
- **Difference:** on a manifold, the book calls a family of functions
  $\varphi_t$ a simple Morse homotopy when smooth functions
  $c_1 < c_2 < \cdots$ on $[0,1]$ exist with $c_k(t)$ a regular value of
  $\varphi_t$ and $\bigcup_k\{\varphi_t \le c_k(t)\} = V$, and a Morse
  homotopy when it is a composition of finitely many simple ones; a
  Weinstein homotopy is a smooth family of Weinstein structures whose
  functions form a Morse homotopy, and Liouville homotopies (Definition
  11.5) are composed of simple ones in the same way. Figure 11.1 shows a
  composition of two simple homotopies that is not simple. So the book's
  relation of being Weinstein homotopic is transitive. The library's
  `IsWeinsteinHomotopy` (`Geometry/Symplectic/Weinstein/Homotopy.lean`)
  asks for one sequence of levels on all of $[0,1]$
  (`IsRegularBarrier`, with $c_k \to \infty$ uniformly, which for
  exhausting functions is the book's union condition): it is the book's
  simple case. `AreWeinsteinHomotopic` means joined by one such homotopy.
  It is reflexive and symmetric, and two homotopies concatenate by
  `IsWeinsteinHomotopy.trans` and
  `IsWeinsteinHomotopy.areWeinsteinHomotopic_trans` only when their
  barriers agree at the seam; the library does not claim that the
  relation is transitive.

  On a manifold, the two notions ask the same of the critical points of
  each member: the book's formulation by exhaustions asks of each
  $\varphi_t$ only that its critical points be Morse or birth–death, and
  the library's `IsWeinsteinHomotopy` asks that each member be an
  `IsWeinsteinStructure`, whose function is generalized Morse (see the
  module docstring of `Geometry/Symplectic/Weinstein/Basic.lean` and
  *Cieliebak–Eliashberg's Theorem 13.9 without its fixed function*). The
  finitely many separated birth–death times of Smale homotopies
  (Definition 9.32) are asked only on a cobordism; at most, the
  description of a simple homotopy through Smale homotopies could be
  read as such a condition on each piece between two consecutive levels.
  The members differ instead in the gradient-like condition: each member
  of a homotopy of the book satisfies (9.9) with a constant $\delta$,
  while `IsGradientLike` lets $\delta$ be a positive continuous function,
  as *Cieliebak–Eliashberg's gradient-like condition with a constant*
  says. So neither notion contains the other: the book's has several
  barriers where the library's has one, and the library's allows members
  that meet (9.9) with no constant $\delta$. A library homotopy whose
  members all satisfy (9.9) with a constant $\delta$, for instance one
  whose members each have finitely many critical points, is a Weinstein
  homotopy of the book, and a Weinstein homotopy of the book is a chain
  of finitely many library homotopies, each starting where the one
  before ends. The milestone's theorem
  `exists_isWeinsteinStructure_of_isSteinFunction_and_areWeinsteinHomotopic`
  (`Geometry/Symplectic/Weinstein/Stein/Basic.lean`) concludes that a
  homotopy exists in the library's sense, so its conclusion is not
  comparable with the book's.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: Theorem 1.1, Definition 9.32,
  Definition 11.5, §11.6 with Definition 11.19, the paragraph after it and
  Figure 11.1.
- **Issue:** #16361.

### Donaldson's hypersurfaces on connected manifolds of dimension at least four

- **Kind:** `difference`.
- **Where:** `atlas/constructing-symplectic-manifolds.md`, *Donaldson's
  symplectic hypersurface theorem*; Giroux [Giroux2017], Theorem 0, which
  the page lists among its sources.
- **Difference:** Giroux states Donaldson's theorem for every closed
  manifold $V$ with a symplectic form with integral periods: for all large
  $k$ there is a symplectic submanifold of codimension two, Poincaré dual
  to $k[\omega]$, whose inclusion is $(n-1)$-connected, with
  $2n=\dim V$. He asks neither that $V$ be connected nor that $n\ge2$, and
  does not claim that the submanifold is connected. The plan's milestone
  assumes both, and also asserts that $Z_k$ is connected, and
  `exists_symplecticHypersurface`
  (`Geometry/Symplectic/AsymptoticallyHolomorphic/Hypersurface.lean`) has
  the plan's hypotheses (`ConnectedSpace M`, dimension $2(n+2)$). So for a
  surface, or a manifold that is not connected, the library states no
  hypersurface theorem, although the results it is assembled from up to
  `exists_isUniformlyTransverse` hold on every closed manifold. The library
  takes any integral lift of $[\omega]$, which includes Giroux's integral
  periods.
- **Compared with:** [Giroux2017], Theorem 0, in the arXiv copy
  (1803.05929); and the plan.
- **Issue:** #16187.

### Giroux's Corollary 18 without the Morse property

- **Kind:** `difference`.
- **Where:** [Giroux2017], Corollary 18, used for the Stein conclusion of
  *Stein and Weinstein complements of Donaldson hypersurfaces* in
  `atlas/constructing-symplectic-manifolds.md`.
- **Difference:** Corollary 18 gives, on a Weinstein domain $(F,\lambda)$,
  a complex structure $J$ on $F$ and a $J$-convex Morse function
  $\phi\colon F\to\mathbb{R}_{\le 0}$ with $\partial F=\{\phi=0\}$ a regular
  level and $d\lambda=dd^J\phi$. `Weinstein/Stein/Domain.lean` embeds $F$
  in a complex manifold with a Stein function that is only generalized
  Morse (`IsWeinsteinDomain.exists_isSteinFunction_mpullback_eq`), and
  `IsWeinsteinDomain.exists_isManifoldStrictlyPlurisubharmonicAt_mpullback_eq`
  gives a function with $\partial F$ as its regular zero level that is
  only said to have finitely many critical points in $F$, not to be Morse.
  Theorem 1, and the milestone, ask for no more.
- **Compared with:** [Giroux2017], in arXiv:1803.05929v1.
- **Issue:** #16192.

### Giroux's Corollary 4 with countably many discs at each of finitely many points

- **Kind:** `difference`.
- **Where:** [Giroux2017], Corollary 4 and the sentence after it, for
  *Stein and Weinstein complements of Donaldson hypersurfaces* in
  `atlas/constructing-symplectic-manifolds.md`.
- **Difference:** Giroux takes for $\Delta$ the skeleton of a Weinstein
  domain of Theorem 2, which his introduction describes as the union of the
  stable manifolds of the critical points of a Lyapunov function, each an
  isotropic submanifold; $V\setminus\Delta$ then carries the structure of
  Biran's standard disc bundle over $W$, of area $1/k$.
  `exists_isWeinsteinDomain_skeleton_compl_zeroSet`
  (`Complement/Skeleton.lean`), through `HasSkeletonDiscBundleDecomposition`,
  gives the disc bundle, and writes the image of the skeleton as a union,
  over finitely many points `p`, of the ranges of countably many smooth
  embeddings `d p j` of $\mathbb{R}^m$, each through `p` and pulling the
  symplectic form back to zero, with $2m$ at most the dimension. It does
  not say that the embeddings at one point together make up one
  injectively immersed disc, the stable manifold of `p`: the library has
  no global stable manifold theorem for these fields
  (`design/stein-weinstein.md`, *Giroux's Remark 3 and Corollary 4*).
- **Compared with:** [Giroux2017], in arXiv:1803.05929v1.
- **Issue:** #16192.

### Giroux's Corollary 8 for one compactification, without full measure

- **Kind:** `difference`.
- **Where:** [Giroux2017], Corollary 8, used through Corollary 4 for
  *Stein and Weinstein complements of Donaldson hypersurfaces* in
  `atlas/constructing-symplectic-manifolds.md`.
- **Difference:** Corollary 8 takes any symplectic hypersurface $W$ of
  degree $k$ and any Liouville compactification $(F,\lambda)$ of
  $V\setminus W$ in the sense of Proposition 5, and says that the
  complement in $V$ of the skeleton of $(F,\lambda)$ has full measure and
  is a standard symplectic disc bundle of area $1/k$.
  `PowerBundle.exists_discBundleOpens_diffeomorph_compl_zeroSet`
  (`Complement/DiscBundle/Basic.lean`) takes the hypersurfaces of the
  entry *Giroux's Proposition 5 only for zero sets of sections*, and the
  one compactification that it builds, with the corrected primitive
  $\lambda'$: a symplectic diffeomorphism `Θ` of the whole open disc bundle
  of area $1/k$ onto the set of points of $M$ that are on $Z$ or whose
  forward orbit under the Liouville field of $\lambda'$ does not exist for
  all times. It does not say that this set has full measure. Corollary 4
  uses neither.
- **Compared with:** [Giroux2017], in arXiv:1803.05929v1, on which the
  comparison rests.
  The plan links the published version by its DOI,
  https://doi.org/10.4310/pamq.2017.v13.n3.a1, so that copy would count
  if the page there offers it without a login or a paywall; on
  2026-12-21 the page refused the job's requests with a challenge page
  (HTTP 403), so whether it does could not be told. An earlier job read
  the published version at the address that `references.bib` gave, but
  this comparison does not rest on it.
- **Issue:** #16192, #16242.

### Giroux's Lemma 12 does not reach the compactification

- **Kind:** `difference`.
- **Where:** [Giroux2017], Section B, the second sentence of Lemma 12 and
  its use after Proposition 13, for *Stein and Weinstein complements of
  Donaldson hypersurfaces* in `atlas/constructing-symplectic-manifolds.md`.
- **Difference:** Giroux deduces from Lemma 12 that, when a quasiholomorphic
  section vanishes transversely and $\varphi=-\log|s|$ is Morse, the
  Liouville compactification of Proposition 5 is a Weinstein domain. In
  his proof of Proposition 5 the form on the interior of the
  compactification is the one that the connection induces, which is the
  primitive $\lambda_s$ of Lemma 12 itself, so on the interior Lemma 12
  gives the Lyapunov function that the deduction needs. The deduction
  leaves the boundary to the reader: $\varphi$ is infinite on the boundary
  of the compactification, while $-|s|^2$, which is finite there, is not
  smooth on it, since the compactification map is a square root in the
  radial coordinate; so a function on the whole domain, with the boundary
  as a regular level, has to be made near the boundary. This is a step
  that the source does not write, not one that is shown to fail. The
  library's compactification is not Giroux's: on the interior it carries
  the field of $\lambda_s-dh$, where `h` comes from the correction near
  the zero set of the entry *Giroux's Lemma 7 replaced by a correction near
  the zero set*, so Lemma 12 does not apply to it as stated. The library
  takes the route of *Giroux's Proposition 13* in
  `design/stein-weinstein.md`. The field of $\lambda_s-dh$ is the field of
  Lemma 12 for the section $e^{2\pi i k h}s$, which stays quasiholomorphic
  when `h` is supported near the hypersurface with `‖s‖ ‖dh‖` small
  (issues 26a–26c), and near the boundary the function is interpolated
  with the height of the completion (issue 26f), in
  `exists_isWeinsteinDomain_compl_zeroSet`.
- **Compared with:** [Giroux2017], in arXiv:1803.05929v1: Lemma 12, the
  paragraph after it, and Proposition 5 with its proof.
- **Issue:** #12634, #16349.

### Giroux's Lemma 14 by its proof, not by the cheaper route of his remark

- **Kind:** `difference`.
- **Where:** [Giroux2017], Section B, the remark after the proof of
  Lemma 14, used through Proposition 13 for *Stein and Weinstein
  complements of Donaldson hypersurfaces* in
  `atlas/constructing-symplectic-manifolds.md`.
- **Difference:** Giroux proves Lemma 14 with the real form, due to
  Mohsen, of the quantitative Sard theorem of Section 5 of
  [Donaldson1999], and remarks that the argument could be changed to use
  a trick of Auroux instead, which would be technically simpler. The
  library does not take that route. `design/stein-weinstein.md` (*The local step of Giroux's
  Lemma 14*) found that the estimates of that kind which it has need the
  bad parameters to lie in a set of complex codimension one, while the
  parameters at which $\nabla's$ has a degenerate zero form a set of real
  codimension one; it did not find how to change the argument, and it
  shows no error in the remark.
  `IsUniformlyTransverse.exists_isUniformlyTransverseDel`
  (`Complement/Transversality/Global.lean`) follows Giroux's proof, with a
  real quantitative Sard estimate proved through thin tubes around real
  algebraic hypersurfaces.
- **Compared with:** [Giroux2017], in arXiv:1803.05929v1; Auroux's trick
  only through the account in `design/stein-weinstein.md`.
- **Issue:** #16192.

### Giroux's Lemma 19 smooths the wrong maximum

- **Kind:** `error`.
- **Where:** [Giroux2017], proof of Lemma 19 (arXiv:1803.05929v1), used
  for *Stein and Weinstein complements of Donaldson hypersurfaces* in
  `atlas/constructing-symplectic-manifolds.md` through Corollary 18.
- **Error:** the proof builds $\phi_2=(w+c\phi_1)\phi_1$ and
  $\phi_3=a\phi_1+b$, and has three slips there. It takes
  "$b := \tfrac12 \sup \{\phi_2(x) \mid \phi(x) = -\delta\}$", where the
  level of $\phi_1$, not of the function $\phi$ being built, is meant. It
  asks for "$a < \frac b \delta$": since $\phi_2<0$ on
  $\{\phi_1=-\delta\}$, $b<0$, so no positive $a$, which the
  $J$-convexity of $\phi_3$ needs, satisfies this. And it smooths
  "$\max (\phi_1,\phi_2)$", which is not $\phi_2$ near $\partial F$ and
  so does not have the differential $w\,d\phi_1$ there; the function to
  smooth is $\max(\phi_2,\phi_3)$. The statement also claims that the new
  function is Morse and equivalent to $\phi_1$, which the proof does not
  address and nothing downstream uses.
- **Fix:** `exists_isManifoldStrictlyPlurisubharmonicAt_mvfderiv_eq_smul`
  (`Geometry/Manifold/Complex/JConvex/BoundaryRescaling.lean`) takes
  $b$ from the level $\{\phi_1=-\delta\}$, $0<a<-b/\delta$ (precisely
  $a=-b/(2\delta)$), and the smoothed maximum of $\phi_2$ and $\phi_3$. It
  claims that $\psi$ is strictly plurisubharmonic near the sublevel, with
  the same sublevel and level as $\phi_1$, the prescribed differential
  along the level, and no critical points in the sublevel but those of
  $\phi_1$; it does not claim the Morse property or the equivalence. For
  the Levi-form estimate it uses $F(1+cF)$ with $F=w\phi_1$ in place of
  $(w+c\phi_1)\phi_1$; the two agree to first order along the level.
- **Compared with:** [Giroux2017], in arXiv:1803.05929v1, for all three
  slips, on which the comparison rests.
  The plan links the published version by its DOI,
  https://doi.org/10.4310/pamq.2017.v13.n3.a1, so that copy would count
  if the page there offers it without a login or a paywall; on
  2026-12-21 the page refused the job's requests with a challenge page
  (HTTP 403), so whether it does could not be told. An earlier job read
  the published version at the address that `references.bib` gave, but
  this comparison does not rest on it.
- **Issue:** #14761, #16106.

### Giroux's Lemma 7 replaced by a correction near the zero set

- **Kind:** `difference`.
- **Where:** [Giroux2017], Lemma 7 and the proof of Proposition 5, for
  *Stein and Weinstein complements of Donaldson hypersurfaces* in
  `atlas/constructing-symplectic-manifolds.md`.
- **Difference:** Lemma 7 takes a domain $F$ with a one-form $\lambda$
  that is a positive contact form on $\partial F$ and whose differential is
  symplectic inside $F$ but may degenerate along $\partial F$. It extends
  the foliation of the Liouville field to a foliation of $F$ transverse to
  $\partial F$, and gives a unique smooth homeomorphism from the collar of
  orbits that leave through $\partial F$ onto the part $s\le 1$ of the
  symplectization of $\partial F$, carrying $\lambda$ to the canonical
  form, whose singular points are those where $d\lambda$ degenerates, with
  folds where $(d\lambda)^n$ vanishes transversely. Giroux applies it to a
  real blow-up of $V$ along $W$. The library proves no such lemma. The
  theorem that takes its place,
  `PowerBundle.exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive`
  (`Complement/Liouville/SmallCorrection.lean`), says that near the zero
  set the primitive $\lambda_s$ minus $dh$, for a small `h` supported near
  the zero set, is the model primitive $\lambda_0$ of a disc bundle; the
  compactification of Proposition 5 is then a truncated completion of a
  sublevel (`design/stein-weinstein.md`, *Giroux's Section A*). The two
  statements are not comparable.
- **Compared with:** [Giroux2017], in arXiv:1803.05929v1, on which the
  comparison rests.
  The plan links the published version by its DOI,
  https://doi.org/10.4310/pamq.2017.v13.n3.a1, so that copy would count
  if the page there offers it without a login or a paywall; on
  2026-12-21 the page refused the job's requests with a challenge page
  (HTTP 403), so whether it does could not be told. An earlier job read
  the published version at the address that `references.bib` gave, but
  this comparison does not rest on it.
- **Issue:** #16192, #16242, #16349.

### Giroux's Proposition 5 only for zero sets of sections

- **Kind:** `difference`.
- **Where:** [Giroux2017], Proposition 5, used for the Weinstein
  conclusion of *Stein and Weinstein complements of Donaldson
  hypersurfaces* in `atlas/constructing-symplectic-manifolds.md`.
- **Difference:** Proposition 5 takes any symplectic hypersurface $W$
  Poincaré dual to $k[\omega]$. Besides the properties that Theorem 2
  repeats, it says that $-2k\pi i\lambda$ restricts to $\partial F$ as a
  unitary connection form with curvature $-2k\pi i\,\omega|_W$.
  `PowerBundle.exists_isStrongFilling_compl_zeroSet`
  (`Complement/Liouville/ZeroSet.lean`) takes $k>0$ and only the zero set
  of a smooth section of `PowerBundle P k` whose derivative at each zero
  has a smaller complex-antilinear than complex-linear part, for a
  compatible `J`; and it says nothing of the form $\iota_Y\sigma_W$ on
  $\partial W$: the diffeomorphism `e` of $\partial W$ onto the circle
  bundle `S` is not shown to carry it to a multiple of the connection form
  of `S`. The milestone needs neither: its hypersurface is such a zero set,
  and Theorem 2 has no clause on the boundary form. The rest agrees with
  Giroux's normalization, as the approving review of #3345 asked to check:
  Giroux's $\partial F$ is the unit circle bundle of $L$ over $W$, and the
  library's is the bundle of unitary frames of the restriction of
  `PowerBundle P k` to `Z`, which
  `exists_isWeinsteinDomain_compl_isSmoothEmbedding_normalSpace` embeds
  onto the unit normal vectors of `Z`; Giroux's $c_1(L)$ lifts $k[\omega]$,
  and `Z` is dual to the Euler class of `PowerBundle P k`
  (`dualClass_zeroSet_eq_complexEulerClass_of_norm_dbar_lt`), whose real
  image is $k[\sigma]$ since `α` has curvature $-2\pi\sigma$.
- **Compared with:** [Giroux2017], in arXiv:1803.05929v1.
- **Issue:** #16192.

### Giroux's Remark 3 only for the sequence the construction starts from

- **Kind:** `difference`.
- **Where:** [Giroux2017], Remark 3, and the first paragraph of the proof
  of Proposition 13, for *Stein and Weinstein complements of Donaldson
  hypersurfaces* in `atlas/constructing-symplectic-manifolds.md`.
- **Difference:** Remark 3 deduces from the uniqueness theorem of
  [Auroux1997], Theorem 2, that for large $k$ the hypersurfaces of
  Theorems 1 and 2 are Hamiltonian isotopic to the zero sets of any
  asymptotically holomorphic, uniformly transverse sequence, Donaldson's
  among them. The library gives the isotopy only to the sequence $s_0$
  that the section is built from:
  `IsUniformlyTransverse.eventually_exists_isSteinFunction_and_isWeinsteinDomain_compl`
  (`Complement/Skeleton.lean`) gives, for a given $s_0$ and each large
  $k$, a section `s`, depending on $s_0$, whose zero set is the image of
  that of $s_0\,k$ under the time-one map of a compactly supported
  Hamiltonian diffeotopy, as the proof of Proposition 13 says. For
  another sequence $s_0'$ the library's isotopy,
  `RescaledUnitaryCharts.IsAsymptoticallyHolomorphic.eventually_exists_isCompactlySupportedHamiltonian_image_zeroSet`,
  needs the linear homotopy from $s_0$ to $s_0'$ to stay uniformly
  transverse; Auroux's theorem does without that hypothesis, and neither
  the library nor its design (row 29d) has it.
- **Compared with:** [Giroux2017], in arXiv:1803.05929v1; [Auroux1997]
  only through Giroux's citation of it.
- **Issue:** #16192.

### Giroux's standard disc bundle in a radial coordinate

- **Kind:** `difference`.
- **Where:** [Giroux2017], Section A, the standard symplectic disc bundle
  before Corollary 8, used through Corollary 8 and Corollary 4 for *Stein
  and Weinstein complements of Donaldson hypersurfaces* in
  `atlas/constructing-symplectic-manifolds.md`.
- **Difference:** Giroux takes the part $s\le 1$ of the symplectization of
  the circle bundle $K$, with the form $d(s\alpha)$, and collapses each
  circle of $K=\{s=1\}$ to a point. arXiv:1803.05929v1 fixes no radial
  coordinate on the fibres, so it does not say which fibre coordinate goes
  with $s$ near the zero section. The library fixes one: its disc bundle is
  `discBundleOpens` with `modelForm`
  (`Geometry/Symplectic/Fibration/DiscBundle/Basic.lean`), on the line
  bundle with its linear fibre coordinate; its primitive off the zero
  section is `spherePrimitive`, $(r^2/2-c)A$ with $c=(2\pi k)^{-1}$, which
  is $s$ times $-cA$ for $s=1-\pi k r^2$. Corollary 8,
  `PowerBundle.exists_discBundleOpens_diffeomorph_compl_zeroSet`
  (`Weinstein/Complement/DiscBundle/Basic.lean`), is stated for this disc
  bundle. A fibre coordinate in which $1-r$ is $s$, for polar coordinates
  $(r,\theta)$ on the fibre, would not do: on a fibre, where $\alpha$
  restricts to $d\theta/2\pi$, the form would be $-dr\wedge d\theta/2\pi$,
  that is $-(2\pi r)^{-1}\,dx\wedge dy$ in the coordinates
  $x+iy=re^{i\theta}$, which is unbounded as $r\to 0$, while with $1-r^2$
  in place of $1-r$ the fibre form is $-dx\wedge dy/\pi$, which is smooth.
  No error is claimed.
- **Compared with:** [Giroux2017], in arXiv:1803.05929v1, which fixes no
  radial coordinate, and on which the comparison rests.
  The plan links the published version by its DOI,
  https://doi.org/10.4310/pamq.2017.v13.n3.a1, so that copy would count
  if the page there offers it without a login or a paywall; on
  2026-12-21 the page refused the job's requests with a challenge page
  (HTTP 403), so whether it does could not be told. An earlier job read
  the published version at the address that `references.bib` gave, but
  that reading is not known to have been of a copy that counts, so the
  published wording on the fibre coordinate was not read in such a copy,
  and this entry does not rest on it.
- **Issue:** #16242.

### Giroux's Theorem 1 is exhausting by compact negative sublevels

- **Kind:** `difference`.
- **Where:** [Giroux2017], Section C (Theorem 17, Corollary 18, Lemma 19)
  and the sentence after Theorem 2 that derives Theorem 1 from it and
  [CieliebakEliashberg2012], for *Stein and Weinstein complements of
  Donaldson hypersurfaces* in `atlas/constructing-symplectic-manifolds.md`.
  Below, $V$ and $W$ are Giroux's names for the closed symplectic manifold
  and the hypersurface, the milestone's $M$ and $Z$; this $W$ is not the
  Weinstein domain that `design/stein-weinstein.md` calls `W`. The entry
  also concerns the Stein conclusion that `design/stein-weinstein.md` gives
  `Complement/Stein.lean` (row 27) and
  `exists_isSteinFunction_and_isWeinsteinDomain_compl` (row 28).
- **Difference:** Section C announces that it derives Theorem 1 from Theorem 2,
  and ends with the proof of Lemma 19. What it proves is Corollary 18: on
  the compact Weinstein domain $(F,\lambda)$ of Theorem 2, a complex
  structure $J$ and a $J$-convex Morse function
  $\varphi\colon F\to\mathbb{R}_{\le 0}$ with $\partial F=\{\varphi=0\}$
  regular and $d\lambda=dd^J\varphi$. Theorem 1 calls its function on
  $V\setminus W\cong\operatorname{int}F$ *exhausting*, and Section C does
  not say in which sense. The word has two senses here:
  - *Compact negative sublevels.* The restriction $\psi$ of $\varphi$ to
    $\operatorname{int}F=\{\varphi<0\}$ is negative and bounded below, and
    $\{\psi\le-\varepsilon\}$ is compact for every $\varepsilon>0$, so
    $\psi$ is proper as a map to $(-\infty,0)$. Section C gives this
    function, and the library reads Theorem 1's potential of $\omega$ in
    this sense.
  - *The usual sense:* bounded below and proper as a map to $\mathbb{R}$.
    On a noncompact $\operatorname{int}F$, $\psi$ is not, since a compact
    interval contains its image. The function $u=-\log(-\psi)$ is, and it
    makes $(V\setminus W,J)$ a Stein manifold of finite type in the usual
    sense.

  Giroux's introduction, in the Kähler model that comes before
  Theorem 1, uses the word in the usual sense: there the function is
  $-\frac1{2k\pi}\log|s|$ on $V\setminus W$, for a holomorphic section
  $s$ cutting out a hyperplane section, which is bounded below and proper
  as a map to $\mathbb{R}$. The milestone in the plan also calls its
  function exhausting without saying in which sense, so it can be read
  both ways; the library proves the reading in the first sense.

  Two arguments show why a potential of the prescribed form cannot be
  exhausting in the usual sense for the complex structure of Corollary 18
  on $\operatorname{int}F$, the second also for the interior of any compact
  Stein domain. They claim nothing for other complex structures.
  - With $J$ kept on $\operatorname{int}F$, a proper $\phi$ bounded below
    with $dd^J\phi=d\lambda$ would make $\phi-\varphi$ pluriharmonic and
    tend to $+\infty$ at $\partial F$, so it would have an interior minimum
    and be constant on a component, which is absurd.
  - No plurisubharmonic exhaustion $\phi$ of $\operatorname{int}F$ for this
    $J$ has finite Monge–Ampère mass. With $\varphi\ge -a$ and
    $w=A(\varphi+a+1)$, the set $\{\phi<w\}$ is relatively compact and
    contains $\{\phi<A\}$, and the comparison principle of E. Bedford and
    B. A. Taylor (*A new capacity for plurisubharmonic functions*, Acta
    Math. 149, 1982) gives $\int_{\{\phi<w\}}(dd^J\phi)^n\ge
    A^n\int_{\{\phi<w\}}(dd^J\varphi)^n$, which grows without bound with
    $A$. The same holds for the defining function of any compact Stein
    domain. Since the prescribed form has finite total volume, a complex
    structure admitting a bounded-below proper real-valued exhaustion with
    that form cannot be biholomorphic to the interior of a compact Stein
    domain.

  The library states the Stein conclusion with $\psi$ as the
  function of Theorem 1, exhausting in the first sense, and $u$ as the
  exhaustion in the usual sense: on $V\setminus W$ there are an integrable
  complex structure $J$ and a smooth function $\psi<0$, strictly
  $J$-plurisubharmonic, with $\omega=d(-d\psi\circ J)$, with
  $\{\psi\le-\varepsilon\}$ compact for every $\varepsilon>0$, and with
  finitely many critical points, none near $W$. Then $u=-\log(-\psi)$ is a
  strictly $J$-plurisubharmonic function, bounded below and proper as a
  map to $\mathbb{R}$, whose critical points are those of $\psi$, finitely
  many: the usual Stein exhaustion of finite type on $(V\setminus W,J)$.
  - *Proof.* By rows 27d and 27e5 of `design/stein-weinstein.md`, which do
    Corollary 18 in the library, the Weinstein domain $F$ of Theorem 2
    embeds in a complex manifold $N$ with a function $\psi$, strictly
    plurisubharmonic near $F$, whose form pulls back to that of $F$, with
    $F=\{\psi\le 0\}$, $\partial F=\{\psi=0\}$ a regular level, and
    finitely many critical points of $\psi$ in $F$, all in
    $\operatorname{int}F$. Take $\psi$ on
    $\operatorname{int}F=\{\psi<0\}$, carried to $V\setminus W$ by the
    symplectomorphism of Theorem 2. Since $F$ is compact,
    $\{\psi\le-\varepsilon\}$, closed in $F$, is compact and
    holds every critical point once $\varepsilon$ is small, so none lies
    near $W$, and $\psi$ is bounded below. With $h(s)=-\log(-s)$ on
    $s<0$, $h'=-1/s>0$ and $h''=1/s^2>0$, so $u=h\circ\psi$ is strictly
    plurisubharmonic, $du=h'(\psi)\,d\psi$ vanishes where $d\psi$ does,
    $u$ is bounded below, and $\{u\le a\}=\{\psi\le-e^{-a}\}$ is compact.
  - *No counterexample in Lean.* The entry fixes the sense of the word in
    the plan's milestone, which admits both readings. Section C of the
    source gives a function only in the first sense, while its
    introduction uses the usual one. No statement is false, so there is
    nothing to refute.
  - *Record.* The routes tried towards a potential of $\omega$ that is
    exhausting in the usual sense, for another complex structure on
    $V\setminus W$, are recorded in the comments of #14637 and #14631,
    and #14655 chose the route of this entry.
    They are a record, not work left for this milestone.
- **Compared with:** [Giroux2017], in arXiv:1803.05929v1: the
  introduction with Theorems 1 and 2, the sentence after Theorem 2, and
  Section C; and the milestone in the plan.
- **Issue:** #14637, #14655, #15090.

### Lemma 7.1.25 is stated for smooth families of ball embeddings

- **Kind:** `difference`.
- **Where:** `atlas/constructing-symplectic-manifolds.md`, *Uniqueness of
  the symplectic blowup*, the paragraph on simply connected $M$, and
  [McDuffSalamon2017], Lemma 7.1.25, which it cites.
- **Difference:** the plan states that, for simply connected $M$, the
  inclusion of the symplectic embeddings of $B(\lambda)$ centred at $p_0$
  into all of them induces a bijection of path components, and derives the
  isotopy of the blowup forms from it. The library puts no topology on
  spaces of embeddings, so the bijection is not stated. What it proves is
  the injectivity and the surjectivity, for smooth families over
  `unitInterval`. For the injectivity, `exists_based_family_of_family`
  (`Geometry/Symplectic/IsotopyExtension/Ball/Based.lean`) replaces a
  smooth family of ball embeddings whose two ends are centred at $p_0$ by
  one with the same ends that is centred at $p_0$ at all times; two based
  embeddings joined only by a continuous path of embeddings are not
  covered. The consequence for the blowup is
  `IsNormalizedBallEmbedding.exists_diffeotopy_of_simplyConnected`
  (`Geometry/Symplectic/Blowup/Uniqueness.lean`). For the surjectivity,
  `IsSymplecticBallEmbedding.exists_family_apply_one_zero_eq` (same file
  as the injectivity) joins every ball embedding by a smooth family to one
  centred at $p_0$, for connected $M$.
- **Compared with:** the plan alone, with its account of
  [McDuffSalamon2017], Lemma 7.1.25; the book was read in no copy, since
  `references.bib` gives no free one.
- **Issue:** #16183, #16280.

### Local quantitative transversality for small δ only

- **Kind:** `difference`.
- **Where:** `atlas/constructing-symplectic-manifolds.md`, *Local
  quantitative transversality for approximately holomorphic functions*;
  Auroux [Auroux2002], Proposition 3.
- **Difference:** Auroux's proposition holds for every $\delta$ with
  $0<\delta<\frac14$, with an exponent $p'$ that depends only on $n$, for
  $f$ with $|f|_{C^1}\le1$ and $|\bar\partial f|_{C^2}\le\eta$, and its
  conclusion is that $f_w$ is $\eta$-transverse to $0$ on the unit ball:
  where $|f_w|<\eta$, the derivative $\nabla f_w$ is onto and has a right
  inverse of norm less than $\eta^{-1}$. The plan asks for the estimate
  only for all sufficiently small $\delta$, and the
  library's `exists_norm_le_max_ge_of_dbar_le`
  (`Geometry/Symplectic/AsymptoticallyHolomorphic/LocalTransversality.lean`)
  proves it, as the plan has it, for $\delta$ below some $\delta_0$ that it
  does not make explicit. Its conclusion
  $\epsilon\le\max(|f_w|,|\partial f_w|)$ gives no right inverse at all:
  where $|f_w|<\epsilon$ it gives $|\partial f_w|\ge\epsilon$, while the
  hypothesis allows $|\bar\partial f_w|=|\bar\partial f|$ up to $\epsilon$,
  so the lower bound $|\partial f_w|-|\bar\partial f_w|$ on the smallest
  singular value of $df_w$ can be $0$. The
  plan notes that the two forms agree only after $\eta$ is made smaller;
  the library does not prove that step. The theorem also assumes that $f$
  is $C^2$ on the open ball of radius $\frac{11}{10}$. Auroux's hypotheses
  give this only through the regularity of $\bar\partial$, a step the
  library does not prove. The plan's milestone asks only that $f$ have
  $C^1$ norm at most $1$ and that $\bar\partial f$ be bounded in $C^2$. It can
  be read for every such $f$, which the theorem reaches only through that
  regularity step. It can
  also be read for $f$ the reading of a smooth section in a chart, as in
  its use for global transversality, and that is covered. The experts may
  decide which reading was meant. The theorem bounds $\bar\partial f$ in
  $C^1$ only, and it allows any bound $A$ in
  place of $1$, with $p$ depending on $A$ and $n$.
- **Compared with:** [Auroux2002], Proposition 3 and the definition of
  $\eta$-transversality before Theorem 1, in the arXiv copy
  (math/0204286v1); and the plan.
- **Issue:** #16187.

### McDuff–Salamon's induction on the dimension of the core is not used

- **Kind:** `difference`.
- **Where:** McDuffSalamon2017, Lemma 7.3.2, the induction on $m$, for
  `atlas/constructing-symplectic-manifolds.md`, *Relative extension of
  exact symplectic forms over a handle core*.
- **Difference:** the source proves the case of a one-dimensional core and
  only sketches an induction on the dimension $m$ of the core, as the plan
  notes. The design could not complete the sketch and gave it up
  (`design/symplectic-h-principle.md`, Decision 2 and the section on
  `HandleCore/Basic.lean`): applying a lower case to a splitting of the core gives
  a homotopy fixed only near the faces of the smaller core, so it moves the
  form near the other attaching faces; and the formula along the fibres with
  which the library proves the case $m=1$
  (`exists_homotopy_exact_of_closed_near_attaching_fin_one`,
  `Geometry/Symplectic/HPrinciple/HandleCore/OneDimensional.lean`) keeps the
  pullback of the restriction of $\tau$ to the core, which vanishes when
  $m=1$ but need not be small when $m>1$. Neither
  is shown to be an error of the source, whose induction may be completed
  in another way. The library proves every $m$ at once by holonomic
  approximation near the core and compression of the cube, after
  Eliashberg–Mishachev's argument (EliashbergMishachev2002, §10.2):
  `exists_homotopy_exact_of_exact_near_attaching` and the milestone
  `exists_homotopy_exact_of_forall_exact_near_attaching`
  (`Geometry/Symplectic/HPrinciple/HandleCore/Basic.lean`).
- **Compared with:** the plan's account of the source, and the design's
  (`design/symplectic-h-principle.md`, the section on `HandleCore/Basic.lean`);
  McDuffSalamon2017 was not read.
- **Issue:** #16186.

### Peak sections are bounded below on a ball of unspecified radius

- **Kind:** `difference`.
- **Where:** `atlas/constructing-symplectic-manifolds.md`, *Asymptotically
  holomorphic peak sections*; Auroux [Auroux2002], Lemma 2.
- **Difference:** Auroux's lemma bounds the norm of the section
  $s^{\mathrm{ref}}_{k,x}$ below by a universal constant on the ball of
  $g_k$-radius $1$ about $x$. The plan asks for such a bound on a ball of
  some fixed positive radius, and `exists_peakSection_estimates`
  (`Geometry/Symplectic/AsymptoticallyHolomorphic/PeakSection.lean`) gives
  the bound $e^{-1/4}$ for rescaled distances less than some $R>0$ that
  it does not make explicit, with the rescaled distance
  $\sqrt{2\pi k}\,d_g$, which is the distance of Auroux's $g_k$. Its
  Gaussian bounds hold for derivatives of every order, where Auroux's
  lemma has order two, and it also treats the sections $z_jp_{k,x}$.
- **Compared with:** [Auroux2002], Lemma 2, in the arXiv copy
  (math/0204286v1); and the plan.
- **Issue:** #16187.

### Sign of the canonical class term in the genus of the regular fibres

- **Kind:** `difference`.
- **Where:** `atlas/constructing-symplectic-manifolds.md`, *Donaldson's
  Lefschetz pencil theorem in dimension four*, the genus of the regular
  fibre closures and the number of singular fibres; and, in
  `design/lefschetz-pencils.md`, `two_mul_genus_sub_two` in the section on
  `Lefschetz/FiberClosure.lean`, and `card_criticalPoints` and
  `exists_isLefschetzPencil` in the section on `Lefschetz/Pencil/Basic.lean`.
- **Difference:** a sign convention, which follows from the one in the
  entry below. The page gives $2g-2=mk^2+k\langle K\smile a,[M]\rangle$
  for an integral lift $a$ of $[\omega]$ and $K=-c_1(TM,J)$. In the library, the
  regular fibre closures $\Sigma$ satisfy $i_*[\Sigma]=(-k\,a)\frown[M]$, so
  $\langle c_1,i_*[\Sigma]\rangle=-k\langle c_1\smile a,[M]\rangle
  =k\langle K\smile a,[M]\rangle$; adjunction, in the form
  $2g-2=\Sigma\cdot\Sigma-\langle c_1,i_*[\Sigma]\rangle$, then yields
  $2g-2=mk^2-k\langle K\smile a,[M]\rangle$. The two formulas differ by
  $2k\langle K\smile a,[M]\rangle$, which is not zero in general: for
  $\mathbb CP^2$ with the Fubini–Study form normalized so that a line has
  area one, the library's lift is minus the library's hyperplane class $h$
  (it pairs with Tau Ceti's fundamental class of a line as minus the area),
  $m=1$, and $K$, minus Tau Ceti's first Chern class of $TM$, is $-3h$
  (`firstChernClass_tangentSpace`, in
  `Geometry/Manifold/Projectivization/ChernClass.lean`), so that
  $\langle K\smile a,[M]\rangle=3$. Since the library's $h$ is minus the
  classical hyperplane class, this $K$ is minus the classical canonical
  class. The fibres of degree $k$ have genus $(k-1)(k-2)/2$, so
  $2g-2=k^2-3k$, which the library's formula gives and the page's, read
  with this $K$, does not. The library takes its own sign:
  `two_mul_genus_sub_two` (in
  `Geometry/Symplectic/Lefschetz/FiberClosure.lean`) states
  $2g-2=k^2\langle a\smile a,[M]\rangle-k\langle K\smile a,[M]\rangle$ for
  a closed connected symplectic surface with
  $(-k\,a)\frown[M]=i_*[\Sigma]$: the page's formula for the lift $-a$.
  The design's milestone `exists_isLefschetzPencil` takes this sign: its
  fibre closures have $2g-2=mk^2-k\langle K\smile a,[M]\rangle$, and its
  Lefschetz fibration on the blowup $\widetilde M$ has
  $\ell=3mk^2-2k\langle K\smile a,[M]\rangle+\chi(M)$ critical points
  (`card_criticalPoints`), since $\chi(\widetilde M)=\chi(M)+mk^2$ equals
  $2(2-2g)+\ell$. On $\mathbb CP^2$ this gives no singular fibre for the
  pencil of lines and three for the pencil of conics, as it should; with
  the library's lift, the page's signs give $12$ and $27$. The reason is
  the sign of Tau Ceti's integral classes, which the entry *Real first
  Chern classes are Chern–Weil de Rham classes* under
  `atlas/symplectic-fibrations.md` explains: `TauCeti.deRhamHom` is the
  classical map, so $a$ is an integral lift of $[\omega]$ in the classical
  sense. The other classes in the formula are Tau Ceti's: $K$ is minus
  Tau Ceti's first Chern class of $TM$, which on $\mathbb CP^2$ is minus
  the classical canonical class, as above, and the pairing is with Tau
  Ceti's fundamental class $[M]$, whose sign against the classical one in
  dimension four this file does not compare. Read with Tau Ceti's classes,
  the library's statement is the page's for the lift $-a$; with that
  translation the page's formulas and the library's say the same thing.
- **Compared with:** the plan alone, and its reading in
  `design/lefschetz-pencils.md`; McDuffSalamon2017, Theorem 7.4.12, and
  Donaldson1999 were read in no copy.
- **Issue:** #12513, #12643.

### Sign of the class of the regular fibres of a Lefschetz pencil

- **Kind:** `difference`.
- **Where:** `atlas/constructing-symplectic-manifolds.md`, *Donaldson's
  Lefschetz pencil theorem in dimension four*, the class of the regular
  fibre closures; and the item *Fibres in real homology* of
  `design/lefschetz-pencils.md`, which reads that class through an
  equation in $H_2(M;\mathbb R)$ and, under the library's signs, states it
  as $(-k\,[\omega]_{\mathbb R})\frown[M]=i_*[\bar F]$, where
  $[\omega]_{\mathbb R}$ is `TauCeti.deRhamHom` of $[\omega]$; and
  the milestone `exists_isLefschetzPencil` in the section on
  `Lefschetz/Pencil/Basic.lean` of that file.
- **Difference:** a sign convention. The page gives the class of each
  regular fibre closure as $\mathrm{PD}(k[\omega])$; under the library's
  conventions, with the fundamental classes of
  `toHomologicalOrientation` for the symplectic orientations, that
  equation is false. The fibre closure $\bar F$ is the zero set of a
  section of the $k$-th power of the prequantum bundle of an integral lift
  $a$, whose Euler class is $-k\,a$, so $i_*[\bar F]=(-k\,a)\frown[M]$. The
  pairing of $[\omega]_{\mathbb R}$ with $i_*[\bar F]$ is the pairing of
  $i^*[\omega]_{\mathbb R}$ with Tau Ceti's fundamental class $[\bar F]$,
  which on a closed oriented surface is minus the integral of $\omega$ over
  it
  (`TauCeti.Manifold.Orientation.integralTopForm_eq_closedFormHomologyPeriod`,
  in `Geometry/Manifold/DeRham/FundamentalClass.lean`). Since $\bar F$ is
  symplectic, that integral is positive, so $i_*[\bar F]$ is not zero in
  real homology. If both equations held, $i_*[\bar F]$ would equal its own
  negative there, which is impossible. The library takes the opposite
  sign: `eventually_exists_isLefschetzPencil_of_integral` (in
  `Geometry/Symplectic/Lefschetz/FiberClosure.lean`) states the class of
  the regular fibre closures as $(-k\,a)\frown[M]=i_*[\bar F]$, whose real
  image is $(-k\,[\omega]_{\mathbb R})\frown[M]=i_*[\bar F]$: the page's
  statement for the lift $-a$. The minus sign of the pairing is that of Tau
  Ceti's fundamental class of a surface, not of `TauCeti.deRhamHom`, as
  the entry *Real first Chern classes are Chern–Weil de Rham classes* under
  `atlas/symplectic-fibrations.md` explains; the entry above gives the
  translation. The sign is the one `exists_symplecticHypersurface` already
  has for Donaldson's hypersurfaces. The base-point count
  $k^2\langle a\smile a,[M]\rangle$ does not change. The design's milestone
  `exists_isLefschetzPencil` takes this sign: its regular fibre closures
  satisfy $(-k\,a)\frown[M]=i_*[\bar F]$.
- **Compared with:** the plan alone, and its reading in
  `design/lefschetz-pencils.md`; McDuffSalamon2017, Theorem 7.4.12, and
  Donaldson1999 were read in no copy.
- **Issue:** #12512, #12647.

### Sign of the exceptional class in the class of the blowup form

- **Kind:** `difference`.
- **Where:** `atlas/constructing-symplectic-manifolds.md`, *Symplectic
  structure on the almost complex blowup*, the item on the cohomology class,
  and *Ball embeddings give symplectic forms on the blowup*, whose class
  formula has the same convention; McDuff–Salamon, Theorem 7.1.21 (v) and
  Corollary 7.1.24.
- **Error:** not a mathematical error but a sign convention. The page and
  the book give the class of $\tilde\omega_{\psi,\lambda,\varepsilon}$ as
  $\pi_M^*[\omega]-\pi\lambda^2 e$, where $e$ is Poincaré dual to $Z$ and so
  takes the value $+1$ on a disc that meets $Z$ once, transversally, with
  the orientation of the normal bundle. The library's exceptional class
  `Blowup.exceptionalClass` is the dual class
  `TauCeti.SmoothEmbedding.dualClass` of $Z$, whose real relative version
  takes the value $-1$ on such a disc
  (`TauCeti.SmoothEmbedding.singularKronecker_realRelDualClass_relClass_of_hasFDerivAt_of_eq_comp`,
  from the sign of `TauCeti.SmoothSimplex.singularKronecker_localCohomologyClass_relClass`).
  The form $\tilde\omega_{\psi,\lambda,\varepsilon}-\pi_M^*\omega$ integrates
  to $-\pi\lambda^2$ over such a disc, so with the library's $e$ the class
  is $\pi_M^*[\omega]+\pi\lambda^2 e$.
- **Fix:** `IsNormalizedBallEmbedding.relativeDeRhamHom_mk_eq_smul_realRelDualClass`
  shows that the relative class is $+\pi\lambda^2$ times the real relative
  dual class, and `IsNormalizedBallEmbedding.deRhamHom_normalizedBlowupForm`,
  item (v) of the milestone `IsNormalizedBallEmbedding.normalizedBlowupForm_spec`
  (both in `Geometry/Symplectic/Blowup/Normalized/Class.lean`), states the
  class as $\pi_M^*[\omega]+\pi\lambda^2 e$ for `Blowup.exceptionalClass`,
  which is the page's statement for the Poincaré dual $-e$. The first Chern
  class part of *Ball embeddings give symplectic forms on the blowup* does
  not change: `exists_symplectic_class_firstChernClass`
  (`Geometry/Symplectic/Blowup/BallEmbedding.lean`) states it as
  $\pi_M^*c_1(\omega)-n\,e$, the book's formula, since in Tau Ceti's integral
  convention $e$ restricts on $Z$ to the first Chern class of its normal
  bundle (both are minus the hyperplane class, by
  `Blowup.exceptionalClass_restrict_divisor` and
  `Blowup.firstChernClass_normalComplexStructure_divisorRealEmbedding`). The
  sign appears only when integral classes are compared with de Rham
  integration.
- **Compared with:** the plan alone, with its account of the convention for
  $e$ in [McDuffSalamon2017], p. 311, and of (7.1.30); the book was read in
  no copy, since `references.bib` gives no free one.
- **Issue:** #8166.

### Sign of the integral lift in Donaldson's hypersurface theorem

- **Kind:** `difference`.
- **Where:** `atlas/constructing-symplectic-manifolds.md`, *Donaldson's
  symplectic hypersurface theorem* and the choice of the line bundle in the
  proof that follows it.
- **Difference:** a sign convention. The page takes a Hermitian line bundle
  $L$ with $c_1(L)=a$, for the integral lift $a$ of $[\omega]$, and a
  connection of curvature $-2\pi i\omega$, and gets $[Z_k]=\mathrm{PD}(ka)$.
  The library keeps the curvature: `exists_prequantumLineBundle`
  (`Geometry/Symplectic/AsymptoticallyHolomorphic/LineBundle.lean`) gives
  a connection of curvature $-2\pi i\omega$, but its bundle has Euler class
  `complexEulerClass L = -a`, and `exists_symplecticHypersurface`
  (`Hypersurface.lean`) states $i_*[Z]=(-k\,a)\frown[M]$, for the
  fundamental classes of `toHomologicalOrientation` of the symplectic
  orientations. The reason is the sign of Tau Ceti's integral classes,
  which the entry *Real first Chern classes are Chern–Weil de Rham
  classes* under `atlas/symplectic-fibrations.md` explains: the lift $a$ is
  taken through `TauCeti.deRhamHom`, which is the classical map, so $a$ is
  the page's lift; but Tau Ceti's Euler class of a line bundle is minus its
  classical first Chern class, so the bundle with classical $c_1(L)=a$ has
  `complexEulerClass L = -a`
  (`SymplecticGeometry.Bundle.deRhamHom_realFirstChernClass_eq_neg`). Read
  with Tau Ceti's classes, the library's statement is the page's for the
  lift $-a$, as in the entries above on Lefschetz pencils. How the
  fundamental classes of `toHomologicalOrientation` compare with
  integration in higher dimensions is not fixed in the library, as the
  docstring of `exists_symplecticHypersurface` says. The zero-set
  criterion `dualClass_zeroSet_eq_complexEulerClass_of_norm_dbar_lt`
  involves no lift and has the page's form, with $c_1(L)$ read as Tau
  Ceti's Euler class and the Poincaré dual as Tau Ceti's dual class.
- **Compared with:** the plan alone; [McDuffSalamon2017] and
  [Donaldson1996] were not read.
- **Issue:** #16187.

### The handle-core lemma is stated for forms on the whole model space

- **Kind:** `difference`.
- **Where:** `atlas/constructing-symplectic-manifolds.md`, *Relative
  extension of exact symplectic forms over a handle core*.
- **Difference:** in the plan the forms $\tau_\lambda$ live on the cube
  $I^{2n}$, so exactness near the attaching faces means exactness on a
  neighbourhood of $(\partial I^m)\times I^{2n-m}$ inside the cube, and the
  relative clause is about parameters at which $\tau_\lambda$ is exact on
  the cube. The milestone
  `exists_homotopy_exact_of_forall_exact_near_attaching`
  (`Geometry/Symplectic/HPrinciple/HandleCore/Basic.lean`), like its case
  $m=1$, `exists_homotopy_exact_of_closed_near_attaching_fin_one`
  (`Geometry/Symplectic/HPrinciple/HandleCore/OneDimensional.lean`),
  which asks for closed forms near the faces, takes forms on all of
  $D=\mathbb R^m\times\mathbb R^k$ (`design/symplectic-h-principle.md`,
  Decision 2, so that no form on a subset is needed). Its hypothesis asks
  each $\tau_\lambda$, $\lambda\in K$, to have a primitive on a
  neighbourhood of the attaching faces in $D$, and its relative clause
  applies at parameters where $\tau_\lambda$ has a primitive on a
  neighbourhood of the cube in $D$. Both ask the form to be closed a little
  outside the cube, which the plan does not; in exchange the conclusions
  hold on neighbourhoods in $D$ and the end form is exact on all of $D$. To
  apply the library's statement to a family given on the cube, one has to
  extend it to $D$ so that the extension stays exact near the faces, and
  near the cube at the parameters of the relative clause. The library
  proves no lemma that makes such an extension, so for a family given only
  on the cube, or exact only on the cube itself, the two statements are
  not comparable.
- **Compared with:** the plan alone; McDuffSalamon2017, whose Lemma 7.3.2
  the plan cites, was not read.
- **Issue:** #16186.

### The normal bundle of the divisor of a weighted blowup is a real isomorphism

- **Kind:** `difference`.
- **Where:** `atlas/constructing-symplectic-manifolds.md`, *Symplectic
  blowup along a ball*, the item on the exceptional divisor, after
  [McDuffSalamon2017], (7.1.14).
- **Difference:** the plan says that the divisor $Z$ of the blowup
  $\widetilde M_\psi$ has normal bundle $L$, the tautological line bundle.
  The milestone `WeightBlowup.isSymplectic_form_and_divisor`
  (`Geometry/Symplectic/Blowup/Weight/Collapse.lean`) gives, at each line
  $\ell$, an $\mathbb R$-linear isomorphism $e_\ell$ from the normal space
  of $Z$ (Tau Ceti's `NormalSpace` of the immersion, a real vector space)
  onto $\ell$. These maps form a continuous map of total spaces, and send
  the normal class of each tangent vector of the model at the zero section
  to its image under the differential of the blowdown, which determines
  them. Each $e_\ell$ factors as an isomorphism $\Phi_\ell$ onto the normal
  space of the zero section of the model, followed by the model's
  identification `BlowupModel.normalSpaceZeroSectionRealEquiv` of that
  space with $\ell$. The milestone states that the $\Phi_\ell$ are smooth
  on total spaces and carry the normal symplectic form of the blowup to
  that of the model, so that they give the hypothesis of `exists_blowdown`
  (`Geometry/Symplectic/Blowup/Blowdown.lean`), as
  `WeightBlowup.exists_normalSpaceEquiv_divisor` also shows. The statement
  does not say that the $e_\ell$ are complex linear for a complex structure
  on the normal bundle of $Z$, nor that they are smooth into a smooth
  structure on $L$: it gives an isomorphism of real vector bundles of rank
  two, smooth and preserving the symplectic orientations up to the model's
  fixed identification, not an isomorphism of complex line bundles.
- **Compared with:** the plan alone, with its account of
  [McDuffSalamon2017], (7.1.14); the book was read in no copy, since
  `references.bib` gives no free one.
- **Issue:** #16183, #16281.

### The normal bundle of the exceptional divisor is a continuous isomorphism

- **Kind:** `difference`.
- **Where:** `atlas/constructing-symplectic-manifolds.md`, *Tautological
  line bundle and the exceptional divisor*, its clause on the normal bundle
  of $Z$, after [McDuffSalamon2017], Lemma 7.1.1.
- **Difference:** the plan identifies the normal bundle of $Z$, the divisor
  of $\widetilde{\mathbb C}^n$, with $L$; for a complex
  submanifold this reads most naturally as an isomorphism of holomorphic,
  or at least smooth complex, line bundles. The library gives, at each line
  $\ell$, a complex-linear isomorphism from Tau Ceti's normal space of the
  zero section of the model blowup onto the line $\ell$, induced by the
  differential of the blowdown
  (`SymplecticGeometry.BlowupModel.normalSpaceZeroSectionEquiv`,
  `Geometry/Manifold/Complex/Blowup/Tautological.lean`), and shows that
  these maps are continuous on total spaces, for Tau Ceti's quotient
  topology on the normal bundle
  (`SymplecticGeometry.BlowupModel.continuous_normalSpaceZeroSectionEquiv`).
  No declaration states that they are smooth or holomorphic. In the
  library the tautological line `Projectivization.Tautological` is only a
  topological vector bundle; the smooth and complex structure is on Tau Ceti's
  `Projectivization.twistCore (-1)`, to which it is identified by the
  continuous `Projectivization.tautologicalTwistCoreEquiv`. That the
  blowup is the total space of that bundle as a complex manifold is proved
  (`SymplecticGeometry.BlowupModel.blowupModelTotalSpaceDiffeomorph`), and
  for the zero section of a smooth vector bundle the library proves the
  identification of the normal bundle with the bundle smooth
  (`SymplecticGeometry.Bundle.contMDiff_normalSpaceZeroSectionEquiv`), but
  the two are not combined into a statement about $Z$.
- **Compared with:** the plan alone; [McDuffSalamon2017] was read in no
  copy, since `references.bib` gives no free one.
- **Issue:** #17048.

### The parametric h-principle on open manifolds is a weak equivalence

- **Kind:** `difference`.
- **Where:** `atlas/constructing-symplectic-manifolds.md`, *Gromov's
  h-principle for symplectic forms on open manifolds*, its parametric
  statement.
- **Difference:** the page asks for the inclusion of the symplectic forms in a
  class $a$ into the nondegenerate two-forms, both in the compact-open
  $C^\infty$ topology, to be a homotopy equivalence. The proofs in the
  sources give a weak homotopy equivalence: they deform families over a
  cube, relative to its boundary (Y. Eliashberg and N. Mishachev,
  *Holonomic approximation and Gromov's h-principle*, arXiv:math/0101196,
  §2.1 and Theorem 2.1.2; M. Bertelson, *A h-principle for open relations
  invariant under foliated isotopies*, arXiv:math/0011045, Theorem 8.2,
  for a prescribed class). A weak equivalence between spaces of CW type is
  a homotopy equivalence, but when a component of $M$ does not compress
  into a compact set, as for a connected $M$ of infinite type, neither
  space need have CW type (`design/symplectic-h-principle.md`, Decision 5),
  and the step from the weak to the genuine equivalence is missing there.
  No counterexample is known; for a connected open $M$ of infinite type the
  genuine equivalence is an open question. The expert group ruled on #3898
  that the parametric statement is to be read as a weak homotopy
  equivalence. The library proves the weak homotopy equivalence for every
  open $M$, `isWeakHomotopyEquivalence_inclusion_symplecticFormsInClass`,
  which carries the milestone line, and, as a corollary, the homotopy
  equivalence for an $M$ each of whose components compresses into a
  compact set, `exists_homotopyEquiv_symplecticFormsInClass` (both in
  `Geometry/Symplectic/HPrinciple/Parametric.lean`). That corollary allows
  infinitely many components, so only a component that does not compress,
  such as one of infinite type, is left open.
- **Compared with:** the plan, and the account of the two arXiv papers
  above that the expert group gave on #3898; EliashbergMishachev2002,
  which the plan cites for the parametric statement, was not read.
- **Issue:** #3898.

### The path statement on open manifolds keeps the regularity of the path

- **Kind:** `difference`.
- **Where:** `atlas/constructing-symplectic-manifolds.md`, *Gromov's
  h-principle for symplectic forms on open manifolds*, the assertion on
  paths.
- **Difference:** by the plan, a path of nondegenerate two-forms between
  two symplectic forms of class $a$ can be replaced by a smooth one that
  stays among the symplectic forms of that class; the plan does not say how
  regular the given path is. The library proves two versions
  (`Geometry/Symplectic/HPrinciple/OpenManifold.lean`). For a given path
  that is a smooth family over $[0,1]$ it gives a smooth path of
  symplectic forms in the class,
  `TauCeti.SmoothTwoForm.IsSymplectic.exists_isSmoothFamily_isSymplectic_of_homotopy`.
  For a given path that is only continuous in the compact-open $C^\infty$
  topology (the frame topology) it gives a path among the symplectic forms
  of the class that is again only continuous in that topology,
  `SymplecticGeometry.joinedIn_symplecticFormsInClass_of_joined`. So if
  the plan's given path is meant to be continuous, the library does not
  show that the new path can be taken smooth. The plan can be read both
  ways; with a smooth given path, the first version is the plan's
  statement.
- **Compared with:** the plan alone; McDuffSalamon2017, whose Theorem 7.3.1
  the plan cites, was not read.
- **Issue:** #16186.

### The pointwise connected-sum obstruction in dimension zero

- **Kind:** `error`.
- **Where:** `atlas/constructing-symplectic-manifolds.md`, *Pointwise
  connected-sum obstruction for symplectic forms*.
- **Error:** the milestone excludes only the dimensions $2n=2$ and $2n=6$,
  and the page's conventions allow manifolds of dimension zero. For $n=0$
  the claim is false. Take $M_1=M_2$ a point: removing the centre of the
  ball leaves nothing, so the connected sum is empty, the zero form on it
  is symplectic, and the required homotopies on the empty punctured
  summands exist trivially. More generally, on a manifold of dimension
  zero every two-form is zero and nondegenerate, so the conclusion fails
  for any summands.
- **Fix:** the milestone `not_exists_isSymplectic_connectedSum` assumes
  $n\ne0$ along with $n\ne1$, $n\ne3$, and
  `exists_isSymplectic_connectedSum_of_eq_zero` proves that for $n=0$ the
  symplectic form and both homotopies always exist (both in
  `Geometry/Symplectic/Sum/Pointwise.lean`).
- **Compared with:** the plan alone; McDuffSalamon2017, Lemma 7.2.2, was
  read in no copy.
- **Issue:** #3447.

### The rational elliptic surface is the total space of the Hesse pencil

- **Kind:** `difference`.
- **Where:** `atlas/constructing-symplectic-manifolds.md`, *Fundamental
  group after summing with the rational elliptic surface*.
- **Difference:** the plan builds $E(1)$ by blowing up $\mathbb CP^2$ in the
  nine base points of a cubic pencil. Its statement takes a smooth fibre
  $T$ and asks that $T$ and $T'$ be identified symplectically once the areas
  agree. This can be read in two ways: for some smooth fibre and some such
  identification, or for every fibre, identification and framing. The
  library proves more than the first reading but not the second, for its
  own model of $E(1)$, and the experts may decide which reading the plan
  means. Its $E(1)$ is the
  hypersurface $s(x^3+y^3+z^3)+t\,xyz=0$ of
  $\mathbb CP^2\times\mathbb CP^1$, the total space of the Hesse pencil
  (`SymplecticGeometry.rationalEllipticSurface`, in
  `Geometry/Symplectic/Sum/RationalEllipticSurface/Basic.lean`), with the
  pull-back of $\omega_{\mathrm{FS}}\oplus\omega_{\mathrm{FS}}$ as its
  form. Its torus is the one fibre over $[1:0]$, the Fermat cubic
  (`rationalEllipticSurface.fibreEmbedding`), identified with the standard
  torus by one chosen diffeomorphism
  (`rationalEllipticSurface.torusDiffeomorph`, from Moser's theorem), and
  framed by one chosen framing, built from the affine coordinate of the
  base (`rationalEllipticSurface.OnModel.torusFraming`). The milestone
  `SymplecticGeometry.fibreSum_fundamentalGroupMulEquiv` is stated for the
  sum with this framed torus only. It holds for any framing of the torus
  in $X$, any radii $0\le\delta<\varepsilon$, and any product
  neighbourhoods on both sides. It also holds for every identification of
  the torus in $X$ with the Fermat fibre: the embedding `ι` of the standard
  torus in $X$ is arbitrary, so an identification $\psi$ of a torus
  $T\subset X$ with the fibre is the case of the embedding obtained by
  composing the fibre's parametrization by the standard torus with
  $\psi^{-1}$. What is fixed is the fibre of $E(1)$ and its framing on the
  side of $E(1)$. That the total space of a
  pencil with nine distinct base points is the blowup of $\mathbb CP^2$ at
  them is classical, but the library proves neither this nor a
  diffeomorphism with the surface of another pencil, nor the statement for
  another fibre of $E(1)$ or another framing of the Fermat fibre. The
  total space was taken so
  that the part waits for no part on blowups (*The rational elliptic
  surface* in *Departures from the plan's advice* of `DESIGN.md`, and
  Decisions 4 and 6 of `design/symplectic-sums.md`).
- **Compared with:** the plan alone; McDuffSalamon2017, Exercise 7.2.6 and
  Example 7.1.7, was read in no copy.
- **Issue:** #16185, #17048.

## auxiliary/connected-sums-and-blowups.md

**Sources not read:** Hirsch1976, Kosinski1993, McDuffSalamon2017,
Palais1960.

## auxiliary/diffeomorphisms-of-the-2-sphere.md

**Sources not read:** EarleEells1967, Smale1959.

## auxiliary/first-chern-class.md

**Sources not read:** BottTu1982.

### Order of the normal and tangent orientations of a submanifold

- **Kind:** `difference`.
- **Where:** `auxiliary/first-chern-class.md`, *Thom class and Poincaré
  dual of a submanifold*, the normal orientation induced by orientations of
  $X$ and $Z$; and *The order of the orientations* under *Decisions* in
  `design/poincare-duals.md`.
- **Difference:** the page orients $X|_Z$ with the normal directions first and
  those of $Z$ second, and states $d_Z=\mathrm{PD}(i_*[Z])$ for the
  normal orientation that this order induces. The library's
  `TauCeti.SmoothEmbedding.normalOrientation f hn hdim oX oZ`, which the
  fifth part of the milestone
  `TauCeti.SmoothEmbedding.bijective_thomMap_and_dualClass_cap_fundamentalClass`
  (`Geometry/Manifold/Orientation/DualClass.lean`) uses, is Tau Ceti's
  `Orientation.cokerOfExact` of $0\to T_zZ\to T_{f(z)}X\to\nu_z\to0$: as an
  orientation of vector spaces it puts the tangent directions first, so a
  positive basis of $T_zZ$ followed by lifts of a positive basis of $\nu_z$
  is a positive basis of $T_{f(z)}X$. As a linear orientation of $\nu_z$ it
  is $(-1)^{r\dim Z}$ times the one that the page's order gives, $r$ being
  the codimension. The library takes it because, in local homology, the
  cross product of the classes selected by orientations
  $\omega$ and $\omega'$ is $(-1)^{\dim\cdot\dim'}$ times the class
  selected by the product orientation
  (the library's
  `TauCeti.LocalOrientation.coe_cross_localOrientation_eq_neg_one_pow_smul`):
  the tangent-first linear orientation is the normal-first cross product
  there, and with it $d_Z\frown[X]=f_*[Z]$ holds with no sign for Tau Ceti's
  fundamental classes. So the library's statement is the page's with
  "followed by" read as the homology cross product, normal factor first.
  Read with linear orientations instead, the two normal orientations agree
  when $r\dim Z$ is even and are opposite otherwise; since reversing the
  normal orientation negates $d_Z$ (`TauCeti.SmoothEmbedding.dualClass_neg`),
  the page's normal orientation then has
  $d_Z\frown[X]=(-1)^{r\dim Z}f_*[Z]$ for Tau Ceti's fundamental classes.
- **Compared with:** the plan alone, and `design/poincare-duals.md`.
- **Issue:** #16179.

## auxiliary/smooth-primitives.md

**Sources not read:** BottTu1982, McDuffSalamon2017, Weil1952.

### Weil's convex covers only on compact manifolds, as contractible covers

- **Kind:** `difference`.
- **Where:** `auxiliary/smooth-primitives.md`, *Smooth families of
  primitives*, where the page gets a finite good cover of a closed manifold
  from Weil's construction [Weil1952, §1, pp. 120–122]; and
  `SymplecticGeometry.hasFiniteGoodCover_of_compactSpace`
  (`Geometry/Manifold/DeRham/GoodCover/Compact.lean`), whose module
  docstring credits that construction.
- **Difference:** as the page reports it, Weil's result holds on every
  paracompact manifold: its open sets have compact closures, form a
  locally finite family, and each nonempty finite intersection of them is
  diffeomorphic to a convex open subset of $\mathbb{R}^n$. The
  library proves only the compact case, for a compact Hausdorff
  boundaryless manifold modelled on a finite-dimensional space, and its
  conclusion, `HasFiniteGoodCover I M`, says only that each nonempty
  intersection of members of a finite cover is smoothly contractible
  (`SymplecticGeometry.IsSmoothlyContractible`), not that it is
  diffeomorphic to a convex or star-shaped open set. Its proof does carry
  each such intersection onto a convex set in a chart, but no statement
  records it. Neither the library nor `design/smooth-families.md` has the
  noncompact case or the convex charts. The milestone does not need them:
  `SymplecticGeometry.exists_primitiveMap_of_hasFiniteGoodCover` assumes
  only `HasFiniteGoodCover I M`, which every good cover in the page's sense
  satisfies, through the straight-line contractions of its star-shaped
  sets, and the page applies Weil's result only to closed manifolds.
- **Compared with:** the page's account of Weil1952; the article itself
  was not read.
- **Issue:** #16191.

## Items of the plan

**Sources not read:** BourgeoisEliashbergHoferWysockiZehnder2003, CieliebakEliashberg2012,
GinzburgGurel2016, Weinstein1991.

### Cells of MF-sets are wider than Pardon's PL manifolds with cells

- **Kind:** `difference`.
- **Where:** [Pardon2016], §8.7.1: the definitions of a PL manifold with
  cells, of an MF-set and of a saturated MF-set, and Lemma 8.7.7; these are
  the chain models that the design of `320JQ` *Circle actions and homology
  groups*, statement `649FC@1`, uses (`design/circle-implicit-atlases.md`,
  Decision 3).
- **Difference:** Pardon's cells are compact orientable PL manifolds with
  boundary, stratified so that each closed stratum is a connected
  orientable PL submanifold with boundary whose interior is the open
  stratum. The library's cells, `SymplecticGeometry.PLCell`, are
  triangulated compact spaces whose closed strata are subcomplexes that
  only satisfy the conditions of
  `PreAbstractSimplicialComplex.IsPseudomanifold`: pure, each facet of
  codimension one in one or two top simplices, the top simplices joined
  through such facets, and a coherent orientation, with the boundary of a
  stratum the union of the strata below it. Nothing is asked of links. A
  triangulated PL manifold with cells meets these conditions, but so does,
  for example, the suspension of a triangulated torus with one stratum,
  which is not a manifold. These conditions alone do not give the first
  step of Pardon's proof of Lemma 8.7.7, triangulations of all cells of a
  saturated MF-set compatible with the face identifications (#25507): the
  cone on a triangulated torus with an open disk removed, with its
  boundary torus as the only proper stratum, meets them, but its cone
  point lies inside that torus and is a vertex of every triangulation, and
  saturation asks for a copy of it over every PL homeomorphism of a torus
  cell onto its boundary. So the design also asks, of every cell of a
  saturated MF-set and of every filler that saturation provides, that the
  boundary of each closed stratum have a PL collar
  (`SymplecticGeometry.PLCell.IsCollared`). A PL manifold with
  cells has such collars, by the collaring theorem; the inductive step of
  Pardon's construction of the triangulations needs only them; and unlike
  combinatorial manifolds, of which Tau Ceti has no products, collared
  cells are shown directly to be closed under products. Cells with one
  stratum have empty boundary and are collared, the suspended torus above
  among them. So the class of cells of saturated MF-sets is still wider
  than Pardon's, and the library's saturation cannot be compared with
  his. `SymplecticGeometry.MFSet.IsSaturated` asks that every cell of the
  MF-set be collared, and for a filler of every collared `PLCell` whose
  proper faces are cells of the MF-set; by
  `MFSet.IsSaturated.exists_nonempty_iso_of_subsingleton`, an MF-set that
  is saturated in this sense has a cell isomorphic to every `PLCell` with
  one stratum, such as the suspended torus above. So it is none of
  Pardon's MF-sets, and none of Pardon's saturated MF-sets is saturated in
  the library's sense. Lemma 8.7.7 as the library states it,
  `MFSet.IsSaturated.homologyIsoSingular`, thus covers none of the
  MF-sets that Pardon's lemma covers. The same holds for the saturated
  $S^1$-MF-sets of the library (`SymplecticGeometry.CircleMFSet.IsSaturated`), whose
  bases are of the wider class of collared cells, and Lemma 8.7.10. The milestones are not
  affected. They are stated with $\mathbb H(\mathcal X)$ of the library's
  resolution, whose models (`FlowChainModel`, planned) are saturated in
  the library's sense, and the library is to prove these lemmas for that
  saturation. The extension step, Proposition 8.7.11, needs saturated
  models, and `MFSet.exists_saturated_embedding` gives them for an
  MF-set whose cells are collared, as the embedding into a saturated
  MF-set does in Pardon's proof. So the
  groups are defined, and the milestones keep their hypotheses and
  conclusions, although the library's models are not Pardon's.
- **Compared with:** [Pardon2016], arXiv 1309.2370v6 (its TeX source),
  §8.7.1, the definition of a PL manifold with cells and the proof of
  Lemma 8.7.7.
- **Issue:** #24945, #25507, #25583.

### Circle cells of $S^1$-MF-sets are trivial circle bundles

- **Kind:** `difference`.
- **Where:** [Pardon2016], §8.7.1: the definitions of an $S^1$-MF-set and
  of a saturated $S^1$-MF-set, and Lemma 8.7.10 (in the numbering of
  arXiv 1309.2370v6); these are the equivariant chain models that the
  design of `320JQ` *Circle actions and homology groups*, statement
  `649FC@1`, uses (`design/circle-implicit-atlases.md`, Decision 3).
- **Difference:** In Pardon's definition each index $i$ comes with a
  pullback square of the principal bundle
  $(ES^1)_\mathcal Y\to(BS^1)_\mathcal Y$ along a PL map
  $N_i\to(BS^1)_\mathcal Y$, so the cell $M_i$ may be any principal circle
  bundle over $N_i$ that such a map classifies, trivial or not. His
  saturation asks for a contractible $(ES^1)_\mathcal Y$ and for every
  such pullback over a PL manifold with cells whose proper faces are
  identified with indices. Then $(BS^1)_\mathcal Y$ classifies circle
  bundles, so nontrivial ones must occur: for instance the pullback of
  the Hopf bundle $S^3\to S^2$ over the $2$-sphere with one stratum, along
  a PL map that classifies it. The design's circle cells,
  `SymplecticGeometry.CircleCell` (in `ChainModel/CircleMFSet/Cell.lean`), are a `PLCell` $N$
  with a continuous map $g:N\to(ES^1)_\mathcal Y$, whose total cell is the
  product $N\times S^1$ with the map $(n,u)\mapsto u\cdot g(n)$: always a
  trivial bundle, with the section $g$. `SymplecticGeometry.CircleMFSet.IsSaturated`
  asks only for these. So no $S^1$-MF-set that is saturated in
  Pardon's sense is an $S^1$-MF-set of the library, since it has
  nontrivial cells such as the one above. This difference is besides the wider
  class of bases that the entry *Cells of MF-sets are wider than Pardon's
  PL manifolds with cells* records: over each base the library's
  saturation asks only for the trivial bundle, where Pardon's
  asks for every bundle pulled back from $(BS^1)_\mathcal Y$. The design
  takes trivial bundles because they are closed under what Pardon's §8.7
  uses (faces and cylinders in the proof of Lemma 8.7.10; products with
  cells and products of two circle cells in the products of
  Definition 8.7.8 and in §§8.7.2–8.7.3), because a bundle over a simplex,
  which that proof uses over PL maps $\Delta^n\to(BS^1)_\mathcal Y$, is
  trivial, and because the base of a product is then a product
  of cells and the model circle, with no quotient to triangulate. The
  milestones are not affected, for the reason that the entry on cells
  gives: $\mathbb H(\mathcal X)$ is defined with the library's resolution,
  whose equivariant models are saturated in the library's sense, and the
  library proves the comparison with equivariant homology,
  `CircleMFSet.IsSaturated.homologyIso`, for that saturation.
- **Compared with:** [Pardon2016], arXiv 1309.2370v6 (its TeX source),
  §8.7.1; and the account of the choice in
  `design/circle-implicit-atlases.md`, Decision 3.
- **Issue:** #25011.

### Flow modules ask for the commutation identities of their maps

- **Kind:** `difference`.
- **Where:** `21FF4` *Flow category diagram*, statement `C7JTZ@1`, the
  flow modules; [Pardon2016], Definition 7.1.4.
- **Difference:** the plan's condition on the product and face maps of a
  flow module can be read in two ways. Read literally, any two composites
  of these maps between the same two objects agree. Read as Pardon writes
  it, the composite that a stratum (vertices $j_0<\dots<j_\ell$, cut
  points and generators) determines does not depend on the order in which
  its product and face maps are applied, and Pardon remarks that this comes
  down to three basic commutation identities. The two readings differ,
  because two different faces of a simplex of a semisimplicial set can be
  the same simplex. For example, let $Z$ be the terminal semisimplicial
  set, with one generator of action $0$, and let
  $\mathcal W(\sigma,p,p)=[0,1]^{n-1}$ for $\sigma\in Z_n$, with the face
  map at $k$ inserting the coordinate $0$ at place $k$ and the product map
  at $k$ inserting $1$ there. This satisfies the identities, but for
  $n=3$ the face maps at $k=1$ and at $k=2$ are two different maps between
  the same two objects, which the literal reading forbids. The library
  takes Pardon's reading: `SymplecticGeometry.FlowModule` asks for the
  identities `prod_assoc`, `face_face`, `prod_face_left` and
  `prod_face_right`, the last two being Pardon's identity for a product and
  a face, split by the factor that carries the face.
- **Compared with:** [Pardon2016], arXiv 1309.2370v6, Definition 7.1.4,
  and the plan's statement.
- **Issue:** #17656.

### Cube coordinates of broken flow lines on a simplex

- **Kind:** `difference`.
- **Where:** `4CBV7` *Thickened moduli spaces of Floer trajectories*,
  statement `D7YBY@5` (the same passage in `D7YBY@4`), the broken flow
  lines on a simplex and the cube;
  [Pardon2016], Definition 10.1.4.
- **Difference:** Pardon describes the homeomorphism of the space of broken
  flow lines on $\Delta^n$ with $[0,1]^{n-1}$ by its coordinates, one for
  each middle vertex, the coordinate being $1$ exactly when the line breaks
  at that vertex. The library's homeomorphism
  `SymplecticGeometry.Floer.brokenSimplexFlowLineHomeomorphCube`, whose map
  is `SymplecticGeometry.Floer.brokenSimplexFlowLineEquivCube`, takes the
  ratio of a level as the coordinate, so a coordinate is $0$ exactly when the
  line breaks at its vertex: the coordinate at the place `j` belongs to the
  vertex `n - 1 - j`. Composing with $t\mapsto1-t$ in each coordinate turns
  one description into the other. The plan only says that the space is a
  cube, and the library also proves this for `n = 0`, where both sides are
  points.
- **Compared with:** [Pardon2016], the LaTeX source of the arXiv e-print
  1309.2370, Definition 10.1.4, and the plan's statement.
- **Issue:** #18425.

### Domains of stable maps are connected

- **Kind:** `difference`.
- **Where:** `Q40JG` *Thickened moduli spaces of stable maps*, statement
  `KS994@1`, the moduli space of stable maps and the thickened maps;
  [Pardon2016], Definitions 9.1.1–9.1.3 and 9.2.3.
- **Difference:** the plan and the source ask the domain of a stable map
  to be a compact nodal Riemann surface of arithmetic genus $g$, and say
  nothing explicit about connectedness. The library's
  `SymplecticGeometry.StableMap` asks the glued curve to be connected, and
  each normalization component to be connected, as Tau Ceti's
  `TauCeti.effectiveClasses` does, so its moduli set
  `SymplecticGeometry.StableMap.moduli` has only connected domains;
  `SymplecticGeometry.StableMap.ThickenedMap` asks the same of the domains
  of thickened maps (the source's Definition 9.2.3). This
  is the usual reading, under which the arithmetic genus is that of the
  dual graph and the domains stabilize to points of the Deligne–Mumford
  space $\overline{\mathcal M}_{g,n}$ that the source uses; but the wording
  of the plan and of the source also admits disconnected domains.
- **Compared with:** [Pardon2016], read in the arXiv e-print of
  arXiv:1309.2370 (the LaTeX source of its last version).
- **Issue:** #17627.

### Floer thickening data carry their own chart of genus-zero curves

- **Kind:** `difference`.
- **Where:** `4CBV7` *Thickened moduli spaces of Floer trajectories*,
  statement `D7YBY@5`, the thickening data, which `D7YBY@4` had in the
  same words; and, through the hypothesis below, `PW3VE` *Hamiltonian Floer
  cohomology for closed symplectic manifolds*, statement `6XYWZ@2`, `WYMZB`
  *The circle action for small Hamiltonian functions*, statement `EZVVT@3`,
  `YK817` *Calculation of Hamiltonian Floer cohomology*, statement
  `ZZGDX@2` (the earlier `6XYWZ@1`, `EZVVT@2` and `ZZGDX@1` used the
  atlas in the same way), and `DJ9XR` *The Arnold
  conjecture for nondegenerate Hamiltonian functions*, statement
  `JBC45@1`; [Pardon2016], Definition 10.3.1 and Lemma 10.3.4.
- **Difference:** the plan and the source take the perturbation
  $\lambda_\alpha$ of a Floer thickening datum with values in smooth
  sections of the relative $(0,1)$-forms, with values in $TM$, on the
  product of $M$ with the universal curve of genus zero with $2+r_\alpha$
  marks. The
  library's universal curve of genus-zero curves
  (`SymplecticGeometry.StableCurve.Moduli`) has no smooth structure, so
  the design of *Floer trajectories* (`design/floer-trajectories.md`,
  section `Thickening/`) gives `SymplecticGeometry.Floer.ThickeningDatum`
  a field `chart : SymplecticGeometry.CurveChart 0 2 r`, asked to have
  the group `Equiv.Perm (Fin r)` acting on the auxiliary marks and to
  meet every stable curve, and takes the perturbation with values in
  `SymplecticGeometry.CurveChart.perturbationForms` of that chart. Such a
  chart is a smooth model of the universal curve with its action of
  $S_r$, but it is chosen by the datum, so the set of data is larger than
  the source's; and the library does not show that such a chart exists
  for each $r\ge1$, which the covering axiom needs. The design of
  *Hamiltonian Floer cohomology* (`design/hamiltonian-floer-cohomology.md`,
  Decision 11) therefore gives the atlas a family
  `𝒞 : ∀ r, Set (SymplecticGeometry.CurveChart 0 2 r)` as an argument,
  indexes it only by the data whose chart lies in `𝒞` and has unfoldings
  (`SymplecticGeometry.CurveChart.HasUnfoldings`), as *Gromov–Witten
  atlas* does for stable maps, and takes the hypothesis
  `SymplecticGeometry.Floer.GenusZeroChartHypothesis 𝒞`: for every
  $r\ge1$ a chart of `𝒞` as above with unfoldings, and every chart of
  `𝒞` satisfies `SymplecticGeometry.CurveChart.IsGluingChart`, the
  properties of the universal curve that the part's proof of the gluing
  proposition uses (unfoldings smooth jointly in the base point, the
  standard model of a smoothed node, and regluings: the curve made from a
  fibre by moving its nodes along their branches, smoothing them in
  Möbius coordinates and moving its auxiliary marks is identified with a
  nearby fibre, continuously in these parameters and, for fixed node
  moves and gluing parameters `(σ, τ)`, smoothly in the marks and the
  point off the nodes that stay, which the source takes from the universal
  property of the universal curve in its Appendix C, §C.1; the smoothness of
  `normalizationLift` off the flag points holds for every chart, by
  `SymplecticGeometry.CurveChart.contMDiffAt_normalizationLift`). `𝒞`
  and the hypothesis are arguments of
  `SymplecticGeometry.Floer.trajectoryAtlas` and of every milestone
  theorem that uses the atlas, so those theorems, the Arnold
  conjecture among them, hold under it, where the source has no such
  hypothesis: there the chart is the universal curve over
  $\overline{\mathcal M}_{0,2+r}$, a complex manifold that it quotes.
  Taking for `𝒞 r` that universal curve alone satisfies the hypothesis,
  and the index set of the atlas is then the source's. As for the
  Gromov–Witten data (entry *Perturbations of the Gromov–Witten
  thickening data are not antilinear*), the values are all real linear
  maps from the tangent spaces of the fibres to $TM$, and the thickened
  equation uses their $J$-antilinear parts, which is the projection that
  the source makes in its Definition 10.3.2.
- **Compared with:** [Pardon2016], read in the LaTeX source of the arXiv
  e-print arXiv:1309.2370, Definitions 10.3.1 and 10.3.2, Proposition
  10.3.3, Lemma 10.3.4 and the covering argument that follows it, and,
  for the regluings, Appendix C, §C.1 (the circular bubble ends, the
  glued curves and the linear map λ); and the
  plan's statements `D7YBY@4`, `6XYWZ@1`, `EZVVT@2`, `ZZGDX@1` and
  `JBC45@1`. The thickening data and the use of the atlas are the
  same in `D7YBY@5`, `6XYWZ@2`, `EZVVT@3` and `ZZGDX@2`.
- **Issue:** #21999, #22018, #28414.

### Giroux–Pardon's Lemma 2.6 in normalized coordinates

- **Kind:** `difference`.
- **Where:** `5RWTG` *Quantitatively transverse holomorphic functions on
  Stein manifolds*, statement `PRC31@1`; [GirouxPardon2017], Lemma 2.6.
- **Difference:** the source takes a smooth strictly plurisubharmonic
  germ $\phi$ at $0$ of $\mathbb C^n$ and finds a holomorphic germ $u$
  with $|\operatorname{Re}u-(\phi-\frac12d_\phi(z,0)^2)|\le\varepsilon\,
  d_\phi(z,0)^2$ near $0$, for the distance $d_\phi$ of the Kähler metric
  of $\phi$. The library's
  `SymplecticGeometry.exists_holomorphic_re_sub_le`
  (`Geometry/Manifold/Complex/Transversality/Chart.lean`) assumes instead
  that the diagonal of the Levi form of $\phi$ at $0$ is the squared norm,
  and bounds $|\operatorname{Re}u-(\phi-\|z\|^2)|$ by
  $\varepsilon\|z\|^2$, with $u$ the explicit
  `SymplecticGeometry.holomorphicTwoJet`; it asks only that $\phi$ be
  $C^2$ at $0$, on any complex normed space.
  `SymplecticGeometry.exists_normalized_chart_family` and
  `SymplecticGeometry.IsSteinFunction.exists_chart_family` (same file)
  give, in the normalized charts $\psi$ at the points of a compact set
  $K$ and with one radius for all of $K$, a holomorphic $u$ with
  $\phi-\frac38\|z\|^2\le\operatorname{Re}u\le\phi-\frac18\|z\|^2$
  read in $\psi$: the case $\varepsilon=\frac14$, with the chart norm
  in the place of $d_\phi$. Since the metric of the source is half of
  $g_\phi$, $d_\phi(z,0)^2$ is $\frac12\|z\|^2$ to second order in
  these charts, so the two forms agree only to that order. The form for
  every $\varepsilon>0$ exists only in one chart
  (`exists_holomorphic_re_sub_le`, and
  `IsCompact.exists_pos_forall_abs_re_holomorphicTwoJet_comp_extChartAt_symm_sub_le`
  in `Geometry/Manifold/Complex/UniformLeviMetricChart.lean` for one
  radius over a compact set in a chart); the comparison of $d_\phi$ with
  the norm is made nowhere in the library.
- **Compared with:** [GirouxPardon2017], read in the TeX source of the
  arXiv e-print arXiv:1411.6176v3.
- **Issue:** #33988, #33991.

### Giroux–Pardon's passage from Stein to Weinstein deformations only for families of sublevels

- **Kind:** `difference`.
- **Where:** `WRB03` *Stein domain*, statement `GDV1F@1`;
  [GirouxPardon2017], §6.1.
- **Difference:** in §6.1 the source says that a deformation of Stein
  domains whose functions are all generalized Morse induces a deformation
  of the associated Weinstein domains, and that any deformation can be
  perturbed so that its functions are generalized Morse. The design of
  *Stein domains* (`design/stein-domains.md`) proves both only for the
  deformations given by a smooth family of regular sublevels of functions
  on one complex manifold, in
  `SymplecticGeometry.IsSteinDomainFunction.weinsteinDeformationEquivalent_of_isRegularValue`
  and
  `SymplecticGeometry.IsSteinDomainFunction.exists_weinsteinDeformationEquivalent_of_isRegularValue`,
  and not for every deformation in the sense of the plan's definition,
  with integrable structures $J_t$ on a fixed manifold with boundary. The
  deformations that the later parts use are of the first kind. The
  definitions of the released statement are formalized as stated; this
  entry concerns only the source's remark on them.
- **Compared with:** [GirouxPardon2017], read in the TeX source of the
  arXiv e-print arXiv:1411.6176v3.
- **Issue:** #33648.

### Giroux–Pardon's Lemma 6.6 only over an interval

- **Kind:** `difference`.
- **Where:** [GirouxPardon2017], Lemma 6.6, which `38Z5X` *Abstract
  Weinstein Lefschetz fibration*, statement `1JFZD@1`, and `YPP90`
  *Vanishing cycles of a Stein Lefschetz fibration*, statement `PKEGN@1`,
  cite for the independence of a Weinstein handle attachment of its
  choices; design of part 80, `design/weinstein-lefschetz-fibrations.md`,
  Decision 5.
- **Difference:** the lemma takes a contact manifold $Y$ with a fixed contact
  form and finitely many disjoint Legendrian spheres in it, each with a
  parametrization up to the orthogonal group. It considers triples of an
  elementary Weinstein cobordism with lower end identified with $Y$, the
  stable manifold of each critical point ending on one of the spheres,
  and a path joining the two parametrizations; it says this space of
  triples is weakly contractible:
  every family over the boundary of a disc of any dimension extends over
  the disc. The design proves only what the total space needs, the case
  of the boundary of an interval: two attachments along the same spheres,
  and attachments along a smooth family of domains and a Legendrian
  isotopy of the spheres, give deformation equivalent domains
  (`IsCriticalHandleAttachment.areDeformationEquivalent`, planned in
  `Weinstein/Handle/Uniqueness.lean`). The higher homotopy groups of that
  space are not treated.
- **Compared with:** [GirouxPardon2017] itself, in the authors' arXiv
  version 1411.6176v3.
- **Issue:** #33651.

### Vanishing cycles in the interior of the central fibre

- **Kind:** `difference`.
- **Where:** `38Z5X` *Abstract Weinstein Lefschetz fibration*, statement
  `1JFZD@1`; [GirouxPardon2017], Definition 1.9;
  `SymplecticGeometry.IsVanishingCycle` in
  `Geometry/Symplectic/Weinstein/Lefschetz/Basic.lean`.
- **Difference:** Giroux and Pardon ask only that each vanishing cycle be an
  exact parametrized Lagrangian sphere contained in the central fibre
  $W_0$. The plan, and the library with it, ask that the sphere lie in the
  interior of $W_0$: `IsVanishingCycle` asks for $f_0<0$ on the sphere,
  where the fibre is $\{f_0\le0\}$ and $0$ is a regular value. So a sphere
  of $W_0$ that meets $\partial W_0$ is a vanishing cycle for the source's
  wording but not for the library's. Nothing is claimed about whether such
  spheres occur.
- **Compared with:** [GirouxPardon2017] itself, in the authors' arXiv
  version 1411.6176v3.
- **Issue:** #33796.

### Gromov compactness of stable maps is a hypothesis

- **Kind:** `difference`.
- **Where:** `Q40JG` *Thickened moduli spaces of stable maps*, statement
  `KS994@1`, and `3Q19D` *Implicit atlas on the space of stable maps*,
  statement `ACZV4@1`; [Pardon2016], Definition 9.1.3.
- **Difference:** the plan and the source state that the moduli space of
  stable maps with the Gromov topology is compact and Hausdorff, and take
  this from the literature. The design of *Gromov–Witten atlas*
  (`design/gromov-witten-atlas.md`) does not prove it: the milestone
  theorems take it as the hypothesis
  `SymplecticGeometry.StableMap.CompactnessHypothesis`, for the moduli
  space of one structure and for that of a path of structures. The
  thickened spaces with a nonempty index set are Hausdorff by their
  definition when the parameter space and the manifold are, since their
  topology is induced by an injective map into a product of the parameter
  space with spaces that are Hausdorff when the manifold is
  (`SymplecticGeometry.StableMap.t2Space_thickened`), and need no other
  hypothesis.
- **Compared with:** [Pardon2016], read in the arXiv e-print of
  arXiv:1309.2370.
- **Issue:** #17340.

### The Deligne–Mumford spaces are a hypothesis

- **Kind:** `difference`.
- **Where:** `Q40JG` *Thickened moduli spaces of stable maps*, statement
  `KS994@1`, item 4 of the thickening data, and `3Q19D` *Implicit atlas on
  the space of stable maps*, statement `ACZV4@1`; [Pardon2016], §9.1 and
  Definition 9.2.1.
- **Difference:** the plan and the source use the Deligne–Mumford space
  $\overline{\mathcal M}_{g,n}$ as a compact orbifold with its universal
  curve, taken from the literature: the charts of the thickening data are
  orbifold charts of $\overline{\mathcal M}_{g,n+r}/S_r$, and the
  Gromov–Witten class lives over $\overline{\mathcal M}_{g,n}\times X^n$.
  The library does not build these spaces in positive genus. The design
  of *Gromov–Witten atlas* (`design/gromov-witten-atlas.md`) defines the
  set of stable marked nodal curves up to isomorphism, the charts as
  structures (a manifold of dimension $6g-6+2(n+r)$ with a finite group
  action and a family of such curves over it, with the marks as smooth
  sections that avoid the nodes, the local model $zw=t$ of a smoothed
  node at each node of the family
  (`SymplecticGeometry.NodalCurveFamily.exists_nodeChart`), and
  stabilizers equal to the automorphism groups of the fibres), the
  topology on curves induced by
  all charts, and the stabilization of a domain. The milestone theorems
  take as the hypothesis
  `SymplecticGeometry.StableMap.DeligneMumfordHypothesis` that charts
  exist around every curve, that every chart is an open embedding of its
  quotient, that the space of curves is compact and Hausdorff, and that
  forgetting extra marks and stabilizing is continuous, and that the
  charts around every curve can be taken universal for moving the
  auxiliary marks of their fibres: moving them a little gives a curve
  isomorphic to a nearby fibre, by an isomorphism that depends smoothly
  on the marks off the nodes, and whose image of a point in the total
  space depends continuously on the marks and the point, nodes included
  (`SymplecticGeometry.CurveChart.Unfolding`). That such an
  isomorphism is unique near the identity is not assumed: on every chart
  it follows from the finiteness of the group, the Hausdorff total space
  and the stabilizers being the automorphism groups of the fibres
  (`SymplecticGeometry.CurveChart.unfolding_eventuallyEq`). This is only
  the part of the universality of the Deligne–Mumford family that moves
  marks on a fixed curve, not deformations of the complex structure. The
  source has it from the universal curve and the étaleness of its
  orbifold charts, and uses it to let the isomorphisms $\phi_\alpha$
  follow the extra marks in the definition of the regular locus. Since a
  chart in this sense need not have such unfoldings, the atlas is
  indexed only by the thickening data whose chart has an unfolding at
  every point of its base (`SymplecticGeometry.CurveChart.HasUnfoldings`)
  and lies in a family of charts that the milestone theorems take as an
  argument (entry *The gluing proposition for stable maps is a
  hypothesis*), not by all of them as in the source; the covering
  argument uses only such data. This does not weaken `ACZV4@1`
  (`3Q19D`): every thickening
  datum of the source is built on an orbifold chart of the Deligne–Mumford
  space with the pullback of the universal curve, an étale chart, and
  such a chart has an unfolding at each point of its base by the
  universality of that family, so the restriction leaves out only charts
  that the source does not allow. The smooth structure of the orbifold
  enters only through the smoothness of each chart's family and of these
  unfoldings. A curve counts as stable when each of its components
  satisfies $2g_i-2+n_i>0$
  (`SymplecticGeometry.IsStableDomainCurve`),
  the combinatorial stability of Deligne and Mumford, and not by the
  finiteness of its automorphism group: the classical equivalence of the
  two needs analytic input in every genus, uniformization in genus 0
  and 1 and the finiteness of the automorphisms of a compact Riemann
  surface (Hurwitz) in higher genus. Tau Ceti has both
  (`Diffeomorph.finite_fixingSubgroup_iff_eulerChar_lt`), and from it
  the library proves the equivalence for every prestable domain
  (`SymplecticGeometry.IsPrestableDomain.isStableDomainCurve_iff_finite_ordered`),
  so the two notions of stability agree, and every stable curve has
  finitely many automorphisms
  (`SymplecticGeometry.IsStableDomainCurve.finite_auxiliaryAut`) without
  `DeligneMumfordHypothesis`.
  The local model at the nodes was added because, without it, the
  hypothesis was false, at least for $g\ge2$ and $n\ge3$ (#20120).
  Since its clauses concern every chart, and every chart enters the
  topology, a chart could be changed over a single point $b_0$ of its
  base: collapsing two disjoint compact sets of the fibre over $b_0$
  turns it into another stable curve of the same type while keeping all
  other fibres, and the result was still a chart. Its classifying map and
  the original one are both continuous and agree off $b_0$, which the
  Hausdorff clause rules out; the same change makes the range of an
  orbifold chart fail to be open. With the local model, the hypothesis
  holds of the Deligne–Mumford spaces by the following argument, checked
  in #20246 against the fields of `SymplecticGeometry.CurveChart` but not
  published in this form nor proved in the library. Each `classify` is
  continuous into $\overline{\mathcal M}_{g,n+r}/S_r$ with its classical
  topology: for $b_k\to b$, a smooth trivialization of the family away
  from the node charts, followed in each node chart by the map that cuts
  the neck $zw=t(b_k)$ along $|z|=|w|=\sqrt{|t(b_k)|}$, gives
  deformations in the sense of [RobbinSalamon2006], Definition 16.2,
  along which the fibres converge as in Definition 16.3, so the curves
  converge by Theorem 16.6 there; the rank of $dt$ plays no role. Each
  `classify` is open, by invariance of domain on the coarse space and
  without lifting the chart to an orbifold chart. Near the image of a
  point take a linear orbifold chart $V/G$, let $K$ be the kernel of the
  action, which may be nontrivial, and let $R$ be the image of the points
  of $V$ with stabilizer $K$: the fixed spaces of the other elements are
  proper complex subspaces, so $R$ is a connected dense open set and a
  manifold of the dimension $d$ of the base. By `bijective_fibreIso`, a
  point of the base and its image have stabilizers of the same order. A
  point whose stabilizer has least order in a given open set has a
  neighbourhood on which the stabilizers are all equal and `classify` is
  injective (`nonempty_hom_fibre_iff`, the finite group, and the base,
  which is Hausdorff since the projection from the Hausdorff total space
  is proper and onto). If its image had a stabilizer $H$ larger than $K$,
  `classify` would map an open set of $\mathbb R^d$ injectively and
  continuously into the image of the fixed space of $H$, of smaller
  dimension, against invariance of domain. So every open set of the
  preimage of $V/G$ meets the preimage of $R$, and over $R$ the map is
  open, by invariance of domain between manifolds of dimension $d$. At
  any point $b$, take a compact coordinate ball $D$ about $b$ whose
  boundary misses the orbit of $b$, and shrink $V/G$ so that it misses
  the image of the boundary: the image of $D$ then meets $R$ in a
  nonempty set that is open and closed in $R$, hence contains $R$, and,
  being closed, contains $V/G$. Since the orbifold charts with their
  universal families are charts in this sense and cover, the topology
  given by all charts is the classical one, and every `classify` is open
  for it. The other clauses are properties of the Deligne–Mumford spaces:
  compactness and the Hausdorff property by [RobbinSalamon2006],
  Theorem 6.6 and Corollary 2.13; the covering clause
  `isUnfoldingCover_univ`, that charts with `HasUnfoldings` cover,
  since the universal families cover
  ([RobbinSalamon2006], Definition 6.2 and Proposition 6.3) and have
  unfoldings by their universality ([RobbinSalamon2006], §§5–6,
  [Pardon2016], §§9.1–9.2); and the continuity of forgetting marks and
  stabilizing, since forgetting one mark and stabilizing is the
  projection of the universal curve, a holomorphic map
  ([Pardon2016], §9.1), and composites of these pass to the quotients by
  the permutations of the auxiliary marks.
- **Compared with:** [Pardon2016], read in the arXiv e-print of
  arXiv:1309.2370, also for its §9.1 on the forgetful maps; the topology,
  compactness and Hausdorff property of the Deligne–Mumford space with
  [RobbinSalamon2006], §§2, 6, 16 and 17, read in the source files of
  the arXiv e-print math/0407090; the definition of stability with the
  plan alone, which
  takes the Deligne–Mumford space of stable curves from the literature;
  the local model at the nodes with the nodal families of
  [RobbinSalamon2006], §4, read in the arXiv e-print math/0407090; the
  unfoldings with [Pardon2016], Definitions 9.2.1 and 9.2.5 and §9.1, read
  in the source files of the arXiv e-print arXiv:1309.2370, and with the
  account in the design of the universal unfoldings of
  [RobbinSalamon2006], §§5–6, which was not read for this comparison.
- **Issue:** #17340, #18420, #20034, #20120, #20158.

### The gluing proposition for stable maps is a hypothesis

- **Kind:** `difference`.
- **Where:** `3Q19D` *Implicit atlas on the space of stable maps*,
  statement `ACZV4@1`; [Pardon2016], Proposition 9.2.6 and Appendix B.
- **Difference:** the source proves that the regular loci of the thickened
  spaces are open, that the extra Kuranishi maps are locally product
  projections of the expected dimension over them, and that their
  orientation sheaves are canonically those of the obstruction spaces, by
  a gluing analysis at nodal curves. The plan quotes this proposition and
  notes that a formalization may assume it. The design of *Gromov–Witten
  atlas* takes the first two statements as the hypothesis
  `SymplecticGeometry.StableMap.GluingHypothesis` of both statements of
  the item, also for a path of structures, and the third as orientation
  data `TauCeti.ImplicitAtlasWithBoundary.OrientationData` over the atlas;
  everything else in the source's proof is proved. Local orientability of
  the atlas is drawn from the orientation data, as the source draws it
  from its canonical isomorphism, so the theorem stating it takes them as
  an argument. That theorem
  (`SymplecticGeometry.StableMap.atlas_isLocallyOrientable`) asks for
  data with coefficients in one nontrivial commutative ring in which the
  orders of the finite groups are units, such as the rationals. The
  source works over such rings throughout (its standing assumption of
  §4), and its canonical isomorphism of Proposition 9.2.6 (iii) comes
  from the complex orientation of the linearized operators, which does
  not depend on the ring, so it serves every such ring at once; the
  library asks for data over the one ring it is given. In the same way, the
  trivialization of the virtual orientation sheaf
  (`TauCeti.ImplicitAtlasWithBoundary.OrientationData.virtualOrientationSheafIso`) is made
  from orientation data over the one commutative ring it is given, and
  depends on them, where the source's trivialization is canonical. The
  orientation data
  ask less than the source's canonical isomorphism: an isomorphism between
  the orientation sheaf of each regular locus and the orientation line of
  its obstruction space on the regular zero set only, invariant under the
  finite groups and compatible with the footprint maps, with nothing on how
  it arises from the linearized operators. So the library's Gromov–Witten
  class depends on the orientation data it is given, where the source's
  uses the canonical orientation, and its independence of $J$ compares the
  classes of the two ends for the orientation data that one path of
  structures induces on them.
  The hypothesis and the atlas are stated for the data whose chart lies
  in a family `𝒰` of charts, an argument of the milestone theorems, and
  has unfoldings (`UnfoldableDatum 𝒰` of the design);
  the further hypothesis `SymplecticGeometry.StableMap.IsUnfoldingCover 𝒰`
  asks that every curve lies in the range of a chart of `𝒰` with
  unfoldings. Both hold when `𝒰` consists of the orbifold charts of
  $\overline{\mathcal M}_{g,n+r}/S_r$ with the pullback of the universal
  curve, the charts of the source's Definition 9.2.1 (iv): its data are
  then the source's thickening data, and the hypothesis is its
  Proposition 9.2.6. The hypothesis was first stated for all data whose
  chart has an unfolding at each point of its base, and in that form it
  was false (#21934). Pulling a genuine chart back along a smooth
  homeomorphism of its base whose inverse is not smooth can keep an
  unfolding at each point while the derivative of the unfoldings in the
  marks is unbounded near a point; the motion of the marks enters the
  linearization of the regular locus through that derivative. In genus
  $0$ with four marks and maps of degree one to $\mathbb P^1$, such a
  chart has points that are not regular converging to a regular zero, so
  the regular locus is not open, and two such charts make the product
  charts fail near a regular point as well.
- **Compared with:** [Pardon2016], read in the arXiv e-print of
  arXiv:1309.2370 (the LaTeX source of its last version, of May 2016),
  Definition 9.2.1 (iv), Proposition 9.2.6, Theorem 9.2.10, the setup
  of Appendix B, and the standing assumption on the ring of §4 with
  Definition 4.1.2: the source's base of a datum is a manifold with a finite
  group whose quotient is identified, as orbifolds, with an open part of
  $\overline{\mathcal M}_{g,n+r}/S_r$, its proposition is stated for all
  finite sets of such data, and its appendix moves the marks through the
  étale map of that base to the Deligne–Mumford space.
- **Issue:** #17340, #21934.

### The Gromov–Witten atlas depends on a family of charts

- **Kind:** `difference`.
- **Where:** `3Q19D` *Implicit atlas on the space of stable maps*,
  statement `ACZV4@1`; `Q40JG` *Thickened moduli spaces of stable maps*,
  statement `KS994@1`, for the Gromov topology; [Pardon2016], Definitions
  9.1.3 and 9.2.1 and Theorem 9.2.10.
- **Difference:** the source indexes its atlas by all thickening data, so
  the index set, the atlas and the Gromov–Witten invariant involve no
  choice, and the plan relies on this for a single class. The design of
  *Gromov–Witten atlas* states `atlas`, `atlasWithBoundary` and the
  class for a family `𝒰` of charts that the milestone theorems take as
  an argument, with the hypotheses `IsUnfoldingCover 𝒰` and
  `GluingHypothesis 𝒰` (entry *The gluing proposition for stable maps is
  a hypothesis*). The library cannot define the source's family of
  orbifold charts, since the Deligne–Mumford spaces are a hypothesis
  (entry *The Deligne–Mumford spaces are a hypothesis*). For that family
  the index type is the source's index set; for another family the
  hypotheses may hold too, and nothing in the design shows that two such
  families give the same class. Independence of `𝒰` is not stated. The
  homeomorphism axiom of the footprint maps takes a further hypothesis on
  `𝒰`, `SymplecticGeometry.StableMap.HasTransitions 𝒰`: for any chart, a
  point of its base and extra marks in the smooth part of that fibre, an
  isomorphism of the curve so marked, with the chart's own auxiliary
  marks forgotten, onto a fibre of a chart of `𝒰` extends to nearby base
  points and marks, with a continuous map to the base of the chart of
  `𝒰` and isomorphisms whose images in the total space are continuous.
  The source has this from the universality of the Deligne–Mumford
  family and the étaleness of its orbifold charts. That universality
  concerns holomorphic families, while the source chart of
  `HasTransitions` is only a continuous family, and continuity at the
  nodes is a separate step; so the design (*Which charts*) gives an
  argument for the orbifold charts: rigidify by finitely many extra
  marks so that the central curve has no automorphism, use that the
  class of a rigidified fibre in the moduli space of labelled curves is
  continuous on the base of any chart, invert the target chart's map to
  that moduli space near the centre by invariance of domain, read off
  the map to the base and the isomorphisms, get continuity in the total
  space off the nodes and marks by one more mark, and at the nodes and
  marks from properness and connected small neighbourhoods. The
  continuity of classes is taken from [RobbinSalamon2006], §13, as cited
  in a review comment, not from a reading of it. The homeomorphism
  axiom is then
  stated for inclusions `A ⊆ B` whose data of `B \ A` have charts in
  `𝒰`, which covers every inclusion of the atlas. The design also
  compares the library's Gromov topology with the source's neighbourhood
  base (Definition 9.1.3) under hypotheses on `𝒰`: the inclusion of one
  of the source's sets in every neighbourhood of the library's topology
  is stated for a family `𝒰` with `IsUnfoldingCover 𝒰` and
  `HasTransitions 𝒰`, since its route reads a nearby stable map in the
  chart of a datum through the given one, and needs that chart in `𝒰`.
  So `SymplecticGeometry.StableMap.nhds_hasBasis_graph`, which states
  that the source's sets form a base of the library's topology, takes
  these two hypotheses on `𝒰`, and indexes the base by the charts of
  `𝒰` with unfoldings; it reads the universal curve through such a chart
  `c`, and compares graphs in the Vietoris topology on the compact
  subsets of `M × c.X` in place of the Hausdorff distance.
  The source defines the topology on the unthickened space by that base,
  so it needs no such comparison and no such family.
- **Compared with:** [Pardon2016], read in the arXiv e-print of
  arXiv:1309.2370, Definitions 9.1.3 and 9.2.1 and Theorem 9.2.10; the
  universality of the Deligne–Mumford family with the account of
  [RobbinSalamon2006], §§5–6 and §13, in the design and in adamtopaz's
  review comment on #22038, not read for this entry.
- **Issue:** #21934, #22026, #22335, #24550, #21832.

### The Gromov–Witten class is a functional on Čech cohomology

- **Kind:** `difference`.
- **Where:** `3Q19D` *Implicit atlas on the space of stable maps*,
  statement `ACZV4@1`, the second statement; [Pardon2016], Definition
  9.3.1 and Lemma 9.3.2.
- **Difference:** the plan and the source place the Gromov–Witten class in
  the rational homology of $\overline{\mathcal M}_{g,n}\times X^n$. The
  design of *Gromov–Witten atlas* defines
  `SymplecticGeometry.StableMap.gromovWittenClass` as the pushforward of
  the virtual fundamental class, a linear functional on the rational Čech
  cohomology of that space, and proves its independence of $J$ as an
  equality of functionals. The two readings agree on a finite CW complex,
  but no part of the library shows that the Deligne–Mumford spaces are
  one.
- **Compared with:** [Pardon2016], read in the arXiv e-print of
  arXiv:1309.2370.
- **Issue:** #17340.

### Index type of the atlas of a section

- **Kind:** `difference`.
- **Where:** `Z9RRD` *The zero set of a section as a space with an implicit
  atlas*, statement `TDZSB@1`; [Pardon2016], Definition 5.3.1.
- **Difference:** the plan, like Pardon, indexes the atlas of a section by
  all triples of an open set of the base, a finite-dimensional real vector
  space $E_\alpha$ and a bundle map, which do not form a type. The design
  (`design/virtual-fundamental-class.md`, `ZeroSet/Atlas.lean`) indexes
  `sectionZeroSetAtlas` and `sectionZeroSetAtlasOfBoundaryless` by
  `SectionThickeningIndex`, the triples with
  $E_\alpha$ = `EuclideanSpace ℝ (Fin n)` for some `n`. Every
  finite-dimensional space is isomorphic to one of these, so the library's
  atlas contains a copy of each of the plan's indices, and the virtual
  class does not depend on the choice of atlas
  (`virtualClass_restrict`); but the two atlases are not the same.
- **Compared with:** the plan and [Pardon2016], arXiv:1309.2370.
- **Issue:** #17334.

### Integrable structures on a manifold with boundary read as a vanishing Nijenhuis tensor

- **Kind:** `difference`.
- **Where:** `WRB03` *Stein domain*, statement `GDV1F@1`, and `DDVFM`
  *Integrable almost complex structure — definition*.
- **Difference:** the deformation relation of Stein domains in `GDV1F@1`
  asks for integrable almost complex structures $J_t$ on a compact
  manifold `W` with boundary, and `DDVFM` defines integrability by charts
  to $\mathbb C^n$ that carry $J$ to the standard structure, as the
  library's `TauCeti.SmoothAlmostComplexStructure.IsIntegrable` does. At a
  boundary point such a chart is not defined, so the plan's wording can be
  read in two ways: charts from neighbourhoods of boundary points into
  $\mathbb C^n$ that carry $J_t$ to the standard structure, or the
  vanishing of the Nijenhuis tensor. The design of *Stein domains*
  (`design/stein-domains.md`) takes the second, with the field
  `nijenhuis_eq_zero` of `SymplecticGeometry.IsSteinDeformation`. It is a
  priori weaker, so the relation `SymplecticGeometry.SteinDeformationEquivalent`
  may be larger than the one of the first reading. The gap would be
  closed by the Newlander–Nirenberg theorem in the interior together
  with its version up to a strictly pseudoconvex boundary (Catlin; Hanges and
  Jacobowitz), which gives such charts near the boundary; neither the
  library nor Tau Ceti has these results.
- **Compared with:** the plan alone, and what is generally known of the
  Newlander–Nirenberg theorem up to the boundary.
- **Issue:** #33648.

### The map $s_*$ of the virtual complexes needs weights

- **Kind:** `error`.
- **Where:** `XZYGS` *Virtual cochain complexes*, statement `CF3FA@1`, the
  map to the obstruction space; `JD0AN` *Circle-equivariant implicit
  atlas*, statement `C5AZ4@1`, the map $s_*$; [Pardon2016], Definition
  4.2.6, map (4.2.12).
- **Error:** the plan takes the homotopy colimit with the arrows from the
  interval $(I,J)$ to $(I',J')$ weighted by $1/\#\Gamma_{J\setminus J'}$,
  and defines $s_*$ as the pushforward along $(e,t,x)\mapsto e$ on the
  flags of length zero, without weights, and as zero on the longer flags.
  Pardon writes that (4.2.12) "is given by (4.2.7) on the $p = 0$ part of
  the hocolim and is zero on the rest". This is not a chain map once a
  group is nontrivial. On the summand of a flag $I_0\subsetneq I_1$ the
  differential has a component to $(I_1,I_1)$ with weight $1$ and one to
  $(I_0,I_0)$ with weight $1/\#\Gamma_{I_1\setminus I_0}$, both followed by
  the same pushforward, so $s_*\circ d$ is $\pm(1-1/\#\Gamma_{I_1\setminus
  I_0})$ times the pushforward, while $d\circ s_*$ vanishes there.
  Counterexample: $X$ a point, one index $\alpha$, $E_\alpha=0$,
  $\Gamma_\alpha=\mathbb Z/2$ acting trivially on $X_\alpha$ a point,
  $X^{\rm reg}_\varnothing=X_\varnothing$, $X^{\rm reg}_\alpha=X_\alpha$,
  $d=0$, $R=\mathbb Q$. The point $(0,0,x)$ of $X_{\varnothing,\{\alpha\},
  \{\alpha\}}$ is an invariant $0$-chain on the flag
  $\varnothing\subsetneq\{\alpha\}$ whose pushforward is the point $0$ of
  $E_\alpha$, nonzero in $C_0(E_\alpha,E_\alpha\setminus0)$, so the
  defect is $\tfrac12$ of a nonzero chain.
- **Fix:** the library uses Tau Ceti's `TauCeti.ImplicitAtlas.Core.globalTrace`,
  which weights the pushforward on the interval $(I,J)$ by
  $1/\#\Gamma_J$; since $\#\Gamma_{J'}\cdot\#\Gamma_{J\setminus J'}=
  \#\Gamma_J$ these legs form a cocone
  (`partialVirtualComplexArrow_app_comp_partialVirtualTrace`), and the
  induced map of flag totals is a chain map. It agrees with the plan's map
  on the interval $(\varnothing,\varnothing)$, and everywhere when all
  groups are trivial, as in the atlas of a section (`TDZSB@1`). The virtual
  class (`K62P0@1`) is read off from this map, with $[E_B]\mapsto1$ as in
  the plan; the maps for larger atlases keep $J$, so they commute with it.
  The equivariant $s_*$ of `JD0AN` (`C5AZ4@1`), built from the equivariant
  virtual cochains as the plan builds $s_*$ from the ordinary ones, has the
  same defect and the same fix:
  `SymplecticGeometry.CircleEquivariantAtlas.globalTrace` weights the
  pushforward on $(I,J)$ by $1/\#\Gamma_J$.
- **Compared with:** [Pardon2016], arXiv:1309.2370, Definition 4.2.6, and
  Tau Ceti's docstring of `Topology/ImplicitAtlas/Trace/Basic.lean`, which
  notes the same defect; for the equivariant case, the plan's statement
  `C5AZ4@1`.
- **Issue:** #17334.

### Local circle-orientability from a global section whose germs span the stalks

- **Kind:** `difference`.
- **Where:** `JD0AN` *Circle-equivariant implicit atlas*, statement
  `C5AZ4@1`, the sufficient condition for local circle-orientability;
  [Pardon2016], the remark after Definition 8.3.1.
- **Difference:** the plan says that a nowhere vanishing global section of
  $\mathfrak o_X$ makes a locally orientable atlas locally
  $S^1$-orientable, and Pardon says the same of a global section. The
  library's `SymplecticGeometry.CircleEquivariantAtlas.isLocallyCircleOrientable_of_section`
  asks that the germ of the section at every point span the stalk there,
  over the coefficient ring `k` of `IsLocallyCircleOrientable k`. The plan
  can be read both ways: nowhere vanishing as a germ that generates the
  rank-one stalk, or only as a nonzero germ. The proof uses that an
  automorphism of the stalk fixing the germ is the identity, which needs a
  generator: over $\mathbb Z/4$ the unit $3$ fixes the nonzero element $2$
  of $\mathbb Z/4$. Over a domain, or when $2$ is a unit and the action on
  the stalk is by a sign as Pardon notes, a nonzero germ is enough. The
  library proves the first of these cases, as
  `SymplecticGeometry.CircleEquivariantAtlas.isLocallyCircleOrientable_of_germ_ne_zero`
  (#31284), which asks for a domain `k` and germs that are nonzero; it does
  not prove the case where `2` is a unit and `k` is not a domain.
- **Compared with:** the plan and [Pardon2016], arXiv:1309.2370v6, the
  LaTeX source of the e-print, Definition 8.3.1 and the remark after it.
- **Issue:** #30387.

### Local orientability is defined with integral coefficients

- **Kind:** `difference`.
- **Where:** `2JTFD` *Virtual orientation sheaf*, statement `TRYF2@1`, the
  definition of local orientability; [Pardon2016], Definition 4.1.2.
- **Difference:** the plan fixes a ring $R$ in which the orders of the
  groups $\Gamma_\alpha$ are units, and asks that the stabilizer of each
  regular zero fix every element of the germ there, with coefficients in
  $R$, of the line $\mathfrak o_{X_I^{\rm reg}}\otimes\mathfrak
  o_{E_I}^\vee$; Pardon remarks that the condition does not depend on $R$.
  The library's `TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable` takes no ring:
  off $\partial X_I$ it asks Tau Ceti's condition on the integral local
  homology $H_n(X_I,X_I\setminus x;\mathbb Z)$, and on the boundary it asks
  Tau Ceti's predicate for the boundary atlas, whose local orientation line
  the boundary map of the pair identifies with the stalk of $j_*\mathfrak
  o$ ([Pardon2016], §A.6). For a nonzero $R$ the two conditions agree, as
  `isLocallyOrientable_iff_stalk` states (#20668); for the zero ring
  the plan's condition holds for every atlas, while the library's need not.
- **Compared with:** the plan and [Pardon2016], arXiv:1309.2370v6, the
  LaTeX source of the e-print, Definition 4.1.2.
- **Issue:** #19148.

### Local transversality along a real hyperplane for small δ only

- **Kind:** `difference`.
- **Where:** [GirouxPardon2017], Proposition 4.1, a step of the proof of
  `5RWTG` *Quantitatively transverse holomorphic functions on Stein
  manifolds*, statement `PRC31@1`.
- **Difference:** Giroux–Pardon take $f$ holomorphic on $B(1+\epsilon)$
  with $|f|\le1$, and for every $\eta$ with $0<\eta<\frac13$ find $w$ with
  $|w|\le\eta|\log\eta|^{p}$ such that
  $|f_w|+|df_w|_\xi|>\eta$ on $B(1)\cap\{\operatorname{Re}z_1=0\}$, with
  $p$ depending on $n$ and $\epsilon$ only. The library's
  `exists_norm_le_forall_le_max_of_differentiableOn`
  (`Geometry/Manifold/Complex/Transversality/Local.lean`) allows any bound
  $A$ on $|f|$, but gives, for $\delta$ below a threshold $\delta_0$ that
  it does not make explicit, some $w$ with $|w|\le\delta$ and the lower
  bound $c\,\delta/\log(1/\delta)^p$ for
  $\max(|f_w|,|(\partial_jf_w)_j|)$, with an unspecified constant $c>0$
  and with $p$, $c$ and $\delta_0$ depending on $n$, $R=1+\epsilon$ and
  $A$. It says nothing for $\eta$ or $\delta$ near $\frac13$. The milestone's
  proof needs the estimate only for small $\delta$.
- **Compared with:** [GirouxPardon2017], read in the TeX source of the
  authors' arXiv version, arXiv:1411.6176v3, Proposition 4.1 and its proof.
- **Issue:** #33785.

### Morse–Smale metrics for a fixed Morse function: one metric, not a generic or nearby one

- **Kind:** `difference`.
- **Where:** `VSEHZ` *Existence of a Morse–Smale metric for a fixed Morse
  function*, statement `WRD00@1`; [Mescher2016], the remark after
  Definition 1.2; [Weber2006], the remarks after Theorem 3.3.
- **Difference:** Mescher remarks, citing Schwarz and Banyaga–Hurtubise,
  that for a fixed Morse function on a closed manifold the metrics making
  the pair Morse–Smale form a generic set, for a suitable topology on the
  metrics. Weber, citing Schwarz, remarks that one may keep the function
  and reach transversality by perturbing only a given metric. The plan
  asks for one such metric, and the library states only that:
  `SymplecticGeometry.exists_isMorseSmaleGradient` puts no topology on the
  metrics, says nothing of density or genericity, and gives a metric that
  need not be close to any metric given in advance. Its route builds the
  metric from a Morse–Smale adapted pseudo-gradient, and the library's
  perturbation of those
  (`TauCeti.IsAdaptedPseudoGradient.exists_isMorseSmale_eqOn`) states no
  density either.
- **Compared with:** [Mescher2016], arXiv:1611.07916, in arXiv's HTML
  rendering of the e-print, Definition 1.2 and the paragraph after it;
  [Weber2006], arXiv:math/0411465, in arXiv's HTML rendering of the
  e-print, Theorem 3.3 and the paragraphs after it.
- **Issue:** #21371, #21423.

### Moving marks in the gluing of thickened Floer trajectories

- **Kind:** `difference`.
- **Where:** `PW3VE` *Hamiltonian Floer cohomology for closed symplectic
  manifolds*, statement `6XYWZ@2`, through the gluing that gives the
  local models of the atlas; [Pardon2016], Appendix C, §C.1 (the
  intersection functions $x^i$) and §C.5 (the based section
  $\mathcal F_{\alpha,w,y}$ of the Floer case), with the quadratic
  estimate and the gluing that use it, and Appendix B, §B.5 (the
  linearized operator of the based section, with the velocity of the
  marks).
- **Difference:** the source works in $W^{k,2}$ with weights, $k\ge6$,
  and determines the marks of the based section as functions $x^i(\xi)$
  of the correction: the unique point near the old mark where the
  corrected map, with the time and the flow line, meets the divisor
  $D_i$. For large $k$ these functions are highly differentiable, and the
  section with them is the one to which the Newton iteration applies.
  The design of `Gluing/Section.lean` (`design/hamiltonian-floer-cohomology.md`,
  *Pregluing and the Newton iteration of `Gluing/`*) works in weighted
  $W^{1,r}$, $2<r<\infty$, where the map is only continuous and these
  functions are not differentiable. It takes instead one displacement
  for each extra mark of each datum as a finite unknown, on a fixed
  domain, and the incidences at the moved marks as finitely many further
  equations, so that marks of different data that coincide may move
  apart, as they do for nearby trajectories. Those equations, read at a
  moving point, have no quadratic estimate in $W^{1,r}$, so the
  correction is found in two steps: a Newton iteration with the
  incidences replaced by their affine part at $0$ and a given right side
  $b$, then a contraction in the finitely many variables $b$, using a
  Hölder bound for evaluation at a moving point and interior regularity
  of the solutions. The resulting zero of the section, its uniqueness
  near the preglued map, and the linearization at $g=0$ (with
  $-\operatorname{proj}_{TC_\alpha}\xi(x_i)$ as the velocity of the marks)
  are those of the source; only the route differs.
- **Compared with:** [Pardon2016], read in the LaTeX source of the arXiv
  e-print arXiv:1309.2370v6: Appendix B, §B.1 (the functions $x_i$
  and the first section) and §B.5 (the based section and the lemma on
  the linearized operator); Appendix C, §C.1 (the functions $x^i$) and
  §C.5 (the based section $\mathcal F_{\alpha,w,y}$ and the lemma on
  its linearized operator).
- **Issue:** #31629.

### Normalization of the Floer grading for small multiples of one Morse function

- **Kind:** `difference`.
- **Where:** `4CBV7` *Thickened moduli spaces of Floer trajectories*,
  statement `D7YBY@5` (the same sentence in `D7YBY@4`), the normalization
  of the grading of capped orbits;
  [Pardon2016], §10.2 and §10.5.
- **Difference:** the plan fixes the grading by asking that a Morse
  Hamiltonian $H$ which is small in $C^2$ give each critical point, capped
  by the constant disc, its Morse index. This admits two readings. In the
  uniform one, a single bound on the $C^2$ norm works for every Morse
  function below it. In the other, which is the one Pardon uses in §10.5,
  one fixes a Morse function $H_0$ and takes $H=\varepsilon H_0$ for every
  small enough $\varepsilon>0$, the bound depending on $H_0$; §10.2 itself
  only says that the grading is the usual Conley–Zehnder index. The
  library proves the second reading:
  `SymplecticGeometry.Floer.DiscCappedOrbit.exists_pos_forall_grading_const_eq_manifoldMorseIndex`
  gives, for a Morse function $f$ on a compact $M$, a bound $\varepsilon_0>0$
  such that for $0<\varepsilon\le\varepsilon_0$ every contractible orbit of
  $\varepsilon f$ is constant at a critical point $p$ and has grading
  $\operatorname{ind}_p(f)$ with the constant disc, and
  `SymplecticGeometry.Floer.LoopCappedOrbit.exists_pos_forall_grading_const_eq_manifoldMorseIndex`
  gives the same for the orbits of a class of constant loops capped by
  classes of cylinders whose disc class is that of the constant disc. Neither
  proves one bound for all Morse functions of small $C^2$ norm. The first
  follows Tau Ceti's
  `TauCeti.Floer.CappedOrbit.exists_pos_forall_grading_const_eq_manifoldMorseIndex_sub`,
  which has the same form, and the second is read from the first.
- **Compared with:** [Pardon2016], arXiv 1309.2370v6 (its LaTeX source),
  §10.2 and §10.5, and the plan's statement.
- **Issue:** #17680, #24257.

### Novikov completions are right modules over the ring of the opposite group

- **Kind:** `difference`.
- **Where:** `N2992` *Homology groups of a flow category diagram*,
  statement `HMKGQ@1`.
- **Difference:** The plan makes $R[[\mathcal P_z]]$ a module over
  $R[[H]]$, with $H$ acting on the left on $\mathcal P_z$. Following the
  convention of *Conventions* in `design/flow-category-diagrams.md`, the
  library uses Tau Ceti's `TauCeti.IsDGRightModule`: in Tau Ceti, left DG
  modules (`TauCeti.IsDGLeftModule`) have cohomology and tensor products,
  but only right ones form a DG category (`TauCeti.DGRightModuleCat`, with
  its Hom complexes and restriction, which `TauCeti.DGBimoduleCat`
  extends), and a left module becomes a right one only over the
  Koszul-signed graded opposite, whose signs the plan does not have. So it
  makes `SymplecticGeometry.novikovCompletion R gr a` a right
  module over
  `SymplecticGeometry.novikovRing R G N'` of the opposite group `Hᵃᵒᵖ`
  (`SymplecticGeometry.novikovCompletion.rightModule`). An element `b` of
  that ring acts by the convolution with the series on `H` that has the
  same coefficients (`SymplecticGeometry.novikovRing.opToNovikovSeries`,
  through `TauCeti.NovikovSeries.opAlgEquiv`), so right modules over the
  ring of `Hᵃᵒᵖ` are left modules over the ring of `H`, and the plan's
  statements translate by reading `op b • x` as $b\cdot x$. The degree and
  the action on `Hᵃᵒᵖ` are maps `G` and `N'` with `N' (op h) = N h`. When
  $H$ is commutative the two rings are the same.
- **Compared with:** [Pardon2016], arXiv 1309.2370, in the TeX source of
  its latest arXiv version, Definitions 7.7.2 and 7.7.3, where
  $R[[\mathcal P_z]]$ is a graded $R[[H]]$-module; the plan; and the
  conventions of `design/flow-category-diagrams.md`.
- **Issue:** #17632.

### Orientation data of the atlases on a flow category diagram are normalized only at the top

- **Kind:** `difference`.
- **Where:** `3CR0Y` *Implicit atlas on a flow category diagram*,
  statement `WS54T@1`, the atlases; [Pardon2016], Definition 7.2.4.
- **Difference:** the plan, like Pardon, gives each atlas
  $\mathcal A(\sigma,p,q)^{\ge\mathfrak s}$ the orientation data of its
  local model: the line of a stratum $\mathfrak s'\preceq\mathfrak s$ is
  the orientation line of $\mathbb R^G$, for the set $G$ of operations
  from $\mathfrak s'$ to $\mathfrak s$, which Pardon writes
  $\mathfrak o_{\mathbb R}^{\otimes G(\mathfrak s',\mathfrak s)}$. The
  design of *Flow category diagrams* keeps the lines and coboundaries of
  `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Orientation`
  as data of `FlowCategoryDiagram.ImplicitAtlas`, and its field
  `orientation_model` asks only that the line of the top stratum be
  identified with $\mathbb Z$ so that the isomorphisms `normalIso I ⊤` are
  the canonical ones `regStratumIicOrientationIso`. Pardon's data satisfy
  this, with the identity of $\mathfrak o_{\mathbb R}^{\otimes\varnothing}=\mathbb Z$.
  The isomorphisms of the lower strata are then fixed by the coboundaries
  through the field `normalIso_coboundary`, and on the strata of
  codimension one, where the boundary orientation is taken, the
  coboundary to the top identifies the line with $\mathbb Z$; but the
  design does not ask the lines of strata of higher codimension to be
  those of $\mathbb R^G$, nor the coboundaries to be those of the model,
  which would need the bijection between the covers of a stratum and the
  covers of a stratum above it. No proof is given that every datum that
  satisfies `orientation_model` is isomorphic to Pardon's.
- **Compared with:** [Pardon2016], arXiv:1309.2370, Definition 7.2.4 in
  the TeX source of its latest arXiv version; and the plan.
- **Issue:** #31979.

### Orientation lines of strata without parity

- **Kind:** `difference`.
- **Where:** `M6EWJ` *Implicit atlas with cell-like stratification*,
  statement `6DN98@1`, and `AP31C` *Stratified virtual cochain complexes*,
  statement `QHR06@1`; [Pardon2016], Definitions 6.1.6 and 6.2.2, and
  Example 6.2.1.
- **Difference:** Pardon gives each stratum $s$ a rank-one line
  $\mathfrak o_s$ with a parity, and odd coboundary maps
  $\mathfrak o_s\to\mathfrak o_t$, whose Koszul sign enters the differential
  of the stratified complex. The plan does the same in its paragraph on
  atlases of `6DN98`: its lines have parities and its coboundaries are odd.
  It writes no sign in the differential of the stratified complex, but with
  odd coboundaries the Koszul rule gives Pardon's sign.
  The design of *Stratified virtual complexes* takes ungraded lines and
  coboundary isomorphisms
  (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Orientation`),
  and the signs of the stratified complex are those of Mathlib's total
  complex. A datum of the plan gives one of the library by forgetting the
  parities, with the signs of condition 3 changed as *Signs in condition 3
  of cell-like stratified atlases without parity* says. The two conventions
  give the same sign. In Pardon's convention `signconventions` (labels of the
  TeX source) the $\mathbb Z/2$-grading of a complex need not be its
  $\mathbb Z$-grading mod 2. By his definition `CSTcomplexdef`, a
  cochain of degree $q$ of a partial complex of $s$ is a chain of degree
  $\dim s+\dim E_A-q$ with coefficients in $\mathfrak o_{E_A}^\vee$, of
  parity $\dim E_A$ (definition `manordef`), so it has parity
  $q+\dim s$. The piece of $s$ is the homotopy colimit of the partial
  complexes (`Ccomplexdef`, built with `homotopycolimit`): in its degree
  $q$, the summand of a flag of length $p$ is a partial complex in degree
  $q+p$, and the flag has parity $p$, since the differential is odd. So a
  cochain of degree $q$ of the piece of $s$ has parity $q+\dim s$ too. The
  Koszul sign of the odd coboundary, written to the
  right, on the stratum term out of it is therefore $(-1)^{q+\dim s}$; the
  internal differential, tensored with the identity of $\mathfrak o_s$, gets
  no sign. The library's differential on the piece of $s$ is the
  differential of the piece plus the stratum maps, with no further sign
  (`stratifiedVirtualComplexι_d`), and in degree $q$ the stratum map is
  $(-1)^{q-\dim s}$ times the map induced by the inclusion of closed strata,
  the sign of Tau Ceti's reindexing of the virtual complex: the untwisted
  stratum map factors through the pushforward of that reindexing
  (`virtualComplexStratumMap_eq_virtualComplexIicInclusion`, with
  `stratumVirtualComplexMap_app_f` for the coboundary), and Lean states the
  sign of that pushforward in each degree
  (`pushforward_map_virtualComplexReindexIso_hom_app_f`), not yet that of
  the stratum map itself (#34325). So, reading the plan's and Pardon's maps
  as that induced map, the
  library's stratified virtual complex is Pardon's, and the
  quasi-isomorphism of `QHR06@1` is the one for Pardon's complex. For the
  stratified relative
  chains at a point of a manifold of dimension $d$ (Pardon's Example 6.2.1,
  `SymplecticGeometry.stratifiedChains` in
  `AlgebraicTopology/Singular/StratifiedChains/Basic.lean`), the columns are
  indexed by the codimension $i=d-\dim s$, and the differential of the total
  complex is, on the chains of degree $j$ of a stratum $s$, the sum of the
  stratum maps with the sign $+1$ (`stratifiedChainsι_D₁`) and of $(-1)^i$
  times the boundary of the chains (`stratifiedChainsι_D₂`). These are the
  Koszul signs of $\mathfrak o_s\otimes C_*$, the line of parity $d-\dim s$
  written to the left of the chains. The plan writes its lines to the
  right of the complexes, as in $C_*\otimes\mathfrak o_s$; the map
  $c\otimes o\mapsto(-1)^{ij}\,o\otimes c$ takes the complex with lines on
  the right, with its Koszul signs, to the library's.
- **Compared with:** [Pardon2016], arXiv:1309.2370, in the TeX source of
  its latest arXiv version (#17335); for the chains at a point, an account
  of Pardon's Example 6.2.1 in #17402, which gives the parity $d-\dim s$;
  and the plan. The sign of the stratum terms was checked for #33729 against
  the TeX source of the latest arXiv version (convention `signconventions`,
  definitions `CSTcomplexdef`, `Ccomplexdef`, `homotopycolimit`, `manordef` and
  Definition 6.2.2); the plan's
  `6DN98@1` does not give the parity of the cochains.
- **Issue:** #17335, #17402, #33729.

### Signs in condition 3 of cell-like stratified atlases without parity

- **Kind:** `difference`.
- **Where:** `M6EWJ` *Implicit atlas with cell-like stratification*,
  statement `6DN98@1`, condition 3; [Pardon2016], Definition 6.1.6.
- **Difference:** Pardon's lines $\mathfrak o_s$ have parities, his
  orientation sheaves have the parity of the dimension, the coboundaries
  and the boundary maps of the closed strata are odd, and the left vertical
  map of his square for $\dim t=\dim s+1$ is the tensor product of the
  inverse boundary map with the coboundary, so the Koszul rule puts a sign
  in it. The library's
  `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Orientation`
  (`Topology/ImplicitAtlas/CellLike/Orientation/Basic.lean`) has ungraded lines
  and states its two compatibilities with ungraded maps:
  `normalIso_footprintMap` swaps the twists by $k\otimes\mathfrak o_s$ and
  $k\otimes\mathfrak o(E_{J\setminus I})$ with no sign, and
  `normalIso_coboundary` has the sign $(-1)^{m_I}$, $m_I=\sum_{\alpha\in
  I}\dim E_\alpha$, the sign that the library's boundary maps carry on the
  chart at $I$ (see *Signs of the boundary maps of the virtual orientation
  sheaf on the charts*). The design asked for no sign there; but the
  library's slice comparisons commute with its boundary maps only up to
  $(-1)^{\dim E_{J\setminus I}}$
  (`regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryMap`),
  and its slice comparisons of the closed strata commute with their
  boundary maps up to the same sign
  (`regStratumSliceFootprintOrientationSheafMap_eq_zsmul`,
  `Topology/ImplicitAtlas/CellLike/SliceBoundaryMap.lean`),
  so without a sign the two compatibilities could not both hold near a
  point of a slice in the interior of a stratum when $\dim E_{J\setminus
  I}$ is odd. Reading Pardon's data without parities, his square holds
  with the sign $(-1)^{\dim s+m_I}$, the Koszul sign of the odd coboundary
  passing the line $\mathfrak o_{(X_I^{\rm reg})^{\le s}}$. Pardon does
  not write out the signs of his compatibility with $\psi_{IJ}$. Write
  $D=E_{J\setminus I}$ and read that compatibility on his even isomorphism
  $F_{I,s}\colon\mathfrak o_{(X_I^{\rm reg})^{\le s}}\otimes\mathfrak o_s
  \to\mathfrak o_{X_I^{\rm reg}}$, before any currying, with $\mathfrak o_D$
  on the same side of both orientation sheaves. If it is on the left, as
  in the library's slice comparisons, no Koszul sign arises. If it is on
  the right, putting $\mathfrak o_D$ first in both sheaves and moving it
  past $\mathfrak o_s$ gives the sign $(-1)^{\dim D\,(|\mathfrak o_s|+\dim
  s+d)}$. That sign is $1$: since $F_{I,s}$ is even, $|\mathfrak o_s|\equiv
  d-\dim s$ modulo $2$ wherever $(X_I^{\rm reg})^{\le s}$ is nonempty. In
  both readings, his compatibility, with the parities forgotten and the
  twists swapped without a sign, is `normalIso_footprintMap` for the
  inverses of the curried maps $F_{I,s}$. Multiplying $F_{I,s}$ by
  $(-1)^{\dim s(\dim s-1)/2}$ keeps this compatibility, since the factor
  depends on $s$ alone. From $s$ to $t$ its exponent grows by $\dim s$,
  which turns the sign of the square into $(-1)^{m_I}$. So the inverses of
  the curried maps, after this change of sign, give data of the library,
  and no assumption on the signs is needed. The conversion keeps Pardon's
  coboundaries. The library asks them to be isomorphisms, and Pardon asks
  only for odd maps. If some $(X_I^{\rm reg})^{\le s}$ is nonempty, his
  square at one of its points has isomorphisms on three sides, so the
  coboundary $\mathfrak o_s\to\mathfrak o_t$ must be an isomorphism too.
  If every $(X_I^{\rm reg})^{\le s}$ is empty, the library's condition for
  $s<t$ concerns sheaves on the empty space, so any isomorphism can stand
  in for that coboundary. In that case $X^{\le s}$ is empty as well, by
  the covering axiom, and the piece of $s$ in Pardon's stratified complex
  is zero. These signs were worked out by hand for this entry and not
  checked in Lean.
- **Compared with:** [Pardon2016], arXiv:1309.2370, the TeX source of its
  latest arXiv version, Definition 6.1.6 and Remark 4.4.1; the library's theorem
  `regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryMap`
  and its analogue for the closed strata,
  `regStratumSliceFootprintOrientationSheafMap_eq_zsmul`;
  for the signs of the compatibility with $\psi_{IJ}$, the argument given in
  #30371; and the plan.
- **Issue:** #30275, #30407.

### Equivariance and coefficients of condition 3 of cell-like stratified atlases

- **Kind:** `difference`.
- **Where:** `M6EWJ` *Implicit atlas with cell-like stratification*,
  statement `6DN98@1`, condition 3; [Pardon2016], Definition 6.1.6.
- **Difference:** neither the plan nor Pardon says that the isomorphisms of
  condition 3 commute with the action of $\Gamma_I$ on
  $(X_I^{\rm reg})^{\le s}$. The library's
  `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Orientation`
  (`Topology/ImplicitAtlas/CellLike/Orientation/Basic.lean`) asks for it, in the
  field `normalIso_isHom`: `normalIso I s` is a morphism of
  $\Gamma_I$-equivariant sheaves, with $\Gamma_I$ acting trivially on the
  line. Without this field the structure has data that induce no map of
  virtual orientation sheaves. Take one index $\alpha$ with $\Gamma_\alpha$
  of order two and $E_\alpha=0$, and $X$ a point with one top stratum of
  dimension $0$. Take $X_\varnothing^{\rm reg}$ empty, and
  $X_{\{\alpha\}}^{\rm reg}=\Gamma_\alpha$ with the translation action. The
  slice of $\varnothing\subseteq\{\alpha\}$ is empty and no other condition compares
  the two points, so changing the sign of `normalIso {α}` at one of them
  turns a datum into another, which is not equivariant. Pardon's proof of
  Proposition 6.2.3 passes condition 3 to the quotients by $\Gamma_I$, which needs equivariance, and
  his Definition 4.1.3 states it for the isomorphisms of the virtual
  orientation sheaf. So the field makes explicit what the proof uses.
  Second, Pardon's and the plan's isomorphisms are of sheaves of abelian
  groups, so at a top stratum they give signs $\pm1$. The library's
  `normalIso` is an isomorphism of sheaves of $k$-modules, and multiplying
  every `normalIso I s` by one unit of $k$ keeps all the fields. A datum
  over `ℤ` gives one of the library by extending scalars to $k$, but not
  the converse. The design therefore takes the local identifications of the
  top lines with $k$ as locally constant functions to $k$, invariant under
  $\Gamma_I$, and not as signs.
- **Compared with:** [Pardon2016], arXiv:1309.2370, the TeX source of its
  latest arXiv version, Definitions 4.1.3 and 6.1.6 and Proposition 6.2.3;
  and the plan.
- **Issue:** #30371.

### Orientation data of the boundary of a cell-like stratified atlas

- **Kind:** `difference`.
- **Where:** `M6EWJ` *Implicit atlas with cell-like stratification*,
  statement `6DN98@1`, the restriction of the atlas to $\partial X$;
  [Pardon2016], Definition 6.1.6.
- **Difference:** the plan says only that the atlas restricts to one of the
  same kind on $\partial X$. Pardon says that the restriction tensors every
  line $\mathfrak o_s$ with $\mathfrak o_{\mathbb R}$, and writes out neither
  its coboundaries nor its isomorphisms of condition 3. The library's
  boundary data (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Orientation.boundaryNormalIso`,
  `Topology/ImplicitAtlas/CellLike/Boundary/NormalIso/Basic.lean`) keep the
  lines $\mathfrak o_s$ and the coboundaries of the datum $o$. For a
  boundary face $s$, condition 3 at $I$ is `normalIso I s` carried to the
  regular locus of the boundary atlas by
  `regLocusOrientationSheafBoundaryIso`, the transpose of the connecting
  map $\beta_I$ of the manifold $X_I^{\rm reg}$, with no sign, and then
  multiplied by $(-1)^{m_I}$, $m_I=\sum_{\alpha\in I}\dim E_\alpha$. With
  this factor the boundary data satisfy the three conditions of the
  library's structure: `isHom_boundaryNormalIso_hom`,
  `boundaryNormalIso_footprintMap` and `boundaryNormalIso_coboundary`. In
  the last one the sign is again $(-1)^{m_I}$, because the factor appears
  on both sides. Without the factor, the compatibility with the footprint
  maps would fail when $\dim E_{J\setminus I}$ is odd, since the library's
  slice comparisons commute with $\beta_I$ only up to
  $(-1)^{\dim E_{J\setminus I}}$
  (`regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryMap`).
  To compare with Pardon, read his restriction $\partial D$ of a datum $D$
  as follows. Its line at $s$ is $\mathfrak o_s\otimes\mathfrak
  o_{\mathbb R}$, with $\mathfrak o_{\mathbb R}$ to the right of
  $\mathfrak o_s$, and its map $F^\partial_{I,s}\colon\mathfrak
  o_{(X_I^{\rm reg})^{\le s}}\otimes\mathfrak o_s\otimes\mathfrak
  o_{\mathbb R}\to\mathfrak o_{\partial X_I^{\rm reg}}$ is
  $F_{I,s}\otimes 1$, where $F_{I,s}\colon\mathfrak o_{(X_I^{\rm
  reg})^{\le s}}\otimes\mathfrak o_s\to\mathfrak o_{X_I^{\rm reg}}$ is
  the map of $D$, followed by his even boundary map $b_I\colon\mathfrak
  o_{X_I^{\rm reg}}\to\mathfrak o_{\partial X_I^{\rm
  reg}}\otimes\mathfrak o_{\mathbb R}$ (Remark 4.4.1) and the pairing of
  the two factors $\mathfrak o_{\mathbb R}$, which is a constant sign once
  $\mathfrak o_{\mathbb R}$ is identified with $\mathbb Z$ by the
  standard orientation of $\mathbb R$. Its compatibility with
  $\psi_{IJ}$ is then read as for $D$ in *Signs in condition 3 of
  cell-like stratified atlases without parity*, with the line $\mathfrak
  o_s\otimes\mathfrak o_{\mathbb R}$ in place of $\mathfrak o_s$ and the
  comparison $\mathfrak o_{\partial X_J^{\rm reg}}\cong\mathfrak
  o_{E_{J\setminus I}}\otimes\mathfrak o_{\partial X_I^{\rm reg}}$ of the
  boundary atlas, with $\mathfrak o_{E_{J\setminus I}}$ on the left. That
  entry's argument does not depend on the parity of the line, so the
  conversion of $\partial D$ is a datum of the library, with the factor of
  that entry for each stratum, the same on $X$ and on $\partial X$ since
  the boundary stratification keeps the dimensions of the strata. The
  compatibility of $\partial D$ with $\psi_{IJ}$ follows from that of $D$:
  $b_I$ is even and acts on the factor $\mathfrak o_{X_I^{\rm reg}}$, so
  it commutes with the comparisons $\mathfrak o_{X_J^{\rm
  reg}}\cong\mathfrak o_{E_{J\setminus I}}\otimes\mathfrak o_{X_I^{\rm
  reg}}$ with no sign. Dropping $\mathfrak o_{\mathbb R}$ on the right,
  $b_I$ is $(-1)^{m_I}$ times the library's unsigned map $\beta_I$, up to
  one sign $\epsilon$ that depends neither on $I$ nor on $s$. Both are
  the connecting map of $X_I^{\rm reg}$ and differ only in where the
  normal line stands: if $\beta_I$ puts it first, moving $\mathfrak
  o_{\mathbb R}$ past $\mathfrak o_{\partial X_I^{\rm reg}}$, of dimension
  $d-1+m_I$, gives the Koszul sign $(-1)^{d-1}(-1)^{m_I}$. The factor
  $(-1)^{m_I}$ is also what the slice comparisons force: $b_I$ commutes
  with them with no sign, and $\beta_I$ only up to $(-1)^{\dim
  E_{J\setminus I}}=(-1)^{m_J-m_I}$ (the theorem named above). So the conversion of $\partial D$ is $\epsilon$
  times the library's boundary data of the conversion of $D$: both carry
  the data of $D$ to $\partial X$ by the same maps, $(-1)^{m_I}\beta_I$ for
  the library and $b_I$ for Pardon. A sign that depends neither on $I$ nor
  on $s$ keeps the three conditions of the library's structure, since each
  has `normalIso` once on each side. On the charts, the library's
  boundary map of the virtual orientation sheaf has the same factor
  $(-1)^{m_I}$ (*Signs of the boundary maps of the virtual orientation
  sheaf on the charts*), so the library's boundary data are its data on
  $X$ carried to $\partial X$ by its own signed boundary maps. Pardon does
  not say where $\mathfrak o_{\mathbb R}$ stands in the lines of $\partial
  D$; this entry takes it to the right of $\mathfrak o_s$, and other
  places, which change the conversion by Koszul signs, were not worked
  out. The experts may want to fix that choice. These signs were worked
  out by hand for this entry, and are not checked in Lean.
- **Compared with:** [Pardon2016], arXiv:1309.2370, the TeX source of its
  latest arXiv version, Definition 6.1.6 and Remark 4.4.1; the library's
  theorems named above; and the plan.
- **Issue:** #32110.

### Perturbations of the Gromov–Witten thickening data are not antilinear

- **Kind:** `difference`.
- **Where:** `Q40JG` *Thickened moduli spaces of stable maps*, statement
  `KS994@1`, item 6 of the thickening data; [Pardon2016], Definition
  9.2.1 (vi).
- **Difference:** the plan and the source take the perturbation of a
  thickening datum with values in the smooth sections, over the pulled-back
  universal curve times $X$, of the relative $(0,1)$-forms with values in
  $TX$, which are antilinear for the almost complex structure $J$. The
  library's `SymplecticGeometry.StableMap.Datum` takes it with values in
  `SymplecticGeometry.CurveChart.perturbationForms`: smooth families of
  all real linear maps from the tangent spaces of the fibres to $TX$,
  vanishing near the nodes and marks, with no condition of antilinearity.
  So a datum does not refer to $J$, and one index set serves every
  structure of a family, as the independence of $J$ (the source's Lemma
  9.3.2) needs at both ends of a path. The thickened equation is to use
  the $J$-antilinear part of the perturbation. For one fixed $J$, taking
  that part sends the library's data onto the source's, with the same
  thickened equation; the index set is larger, but the source's
  arguments treat each datum on its own and apply to it unchanged.
- **Compared with:** [Pardon2016], read in the LaTeX source of the arXiv
  e-print arXiv:1309.2370, Definition 9.2.1; and the plan's statement.
- **Issue:** #19131.

### Products of three equivariant chains associate up to a sign

- **Kind:** `difference`.
- **Where:** `9AS9E` *Circle actions and homology groups — sources and
  correspondence*, on the models of equivariant chains; [Pardon2016], §8.7.
- **Difference:** the plan requires that multiplying two equivariant
  chains, which raises the degree by one, be strictly associative, and
  it names no sign. The library's product
  `SymplecticGeometry.CircleMFSet.intChainsCross` puts the new circle
  coordinate after the two bases. With that convention, the theorems
  `SymplecticGeometry.CircleMFSet.intChainsCross_assoc` and
  `SymplecticGeometry.CircleMFSet.chainsCross_assoc` show that the products
  of chains of degrees $p$, $q$, $r$ associate with no homotopy, after the
  associators of circle MF-sets and of spaces, up to the sign
  $(-1)^{r+1}$. The sign comes from the transport of orientations along
  the isomorphism of base cells of the associator, which moves the circle
  coordinate of the inner product past a factor of dimension $r + 1$
  (`SymplecticGeometry.CircleCell.orientationEquiv_prodAssocBaseIso_orientationProd_tmul`).
  So the products here are strictly associative up to that sign in each
  tridegree. Multiplying the product of chains of degrees $p$ and $q$ by
  $(-1)^q$ would absorb it: both sides then equal $(-1)^{q+1}$ times
  $a \times (b \times c)$.
- **Compared with:** the plan alone; [Pardon2016] was not read for this
  entry.
- **Issue:** #29684.

### Quantitatively transverse holomorphic functions ask for a regular level

- **Kind:** `difference`.
- **Where:** `5RWTG` *Quantitatively transverse holomorphic functions on
  Stein manifolds*, statement `PRC31@1`; [GirouxPardon2017], Theorem 1.7.
- **Difference:** Giroux–Pardon state Theorem 1.7 for any smooth
  exhausting strictly plurisubharmonic $\phi$, with no condition on the
  level $\{\phi=0\}$. The plan's statement, and the milestone that
  `design/holomorphic-transversality.md` plans
  (`SymplecticGeometry.exists_mdifferentiable_lt_norm_add_levelCovectorNorm`,
  in `Geometry/Manifold/Complex/Transversality/Global.lean`), assume that
  $0$ is a regular value of $\phi$ (`TauCeti.IsRegularValue`). Their proof
  uses it: the coordinates of their §3 at a point of the level write
  $\phi$ as $a\operatorname{Re}z_1+O(|z|^2)$ with $a=|d\phi|$, and their
  Proposition 4.1 is applied along $\operatorname{Re}z_1=0$. At a critical
  point of $\phi$ on the level, the kernel of $d\phi$ and of
  $d\phi\circ J$ is the whole tangent space, and that step does not apply.
  No error is claimed.
- **Compared with:** [GirouxPardon2017], read in the authors' arXiv
  version, arXiv:1411.6176v3 (Theorem 1.7, §3 and Proposition 4.1).
- **Issue:** #33649.

### Regular loci of thickened Floer trajectories ask for smooth decaying variations

- **Kind:** `difference`.
- **Where:** `4CBV7` *Thickened moduli spaces of Floer trajectories*,
  statement `D7YBY@5` (the same passage in `D7YBY@4`), the regular
  loci; [Pardon2016], the paragraph on
  regular loci after Definition 10.3.2, and Appendix C, the subsection on
  the regular locus of the setup for gluing.
- **Difference:** the source asks, besides a trivial automorphism group,
  that the linearized thickened operator, with the curve fixed and the
  map, the flow line and the vectors $e_\alpha$ varied, be onto from maps
  of class $W^{k,2}$ with an exponential weight $e^{\delta|s|}$ on the
  ends of the cylinders, for small $\delta>0$, to sections of class
  $W^{k-1,2}$ with the same weight. The design of
  `Floer.thickenedModuli.regLocus` (`design/floer-trajectories.md`,
  *The regular locus*) asks instead that every smooth section, of
  compact support in $s$ on the cylinders, be the derivative of the
  thickened operator along a smooth family through the point whose
  variation of the map tends to zero at the ends of the cylinders, the
  flow lines moving with fixed vertices and the marks of each datum
  moving with the map and the flow line as in the source. The two
  conditions are equivalent by elliptic regularity and exponential
  decay at nondegenerate orbits. The library proves the comparison in
  order one only,
  `Floer.thickenedModuli.mk_mem_regLocus_iff_surjective_sobolevL` in
  `Regular/Sobolev/Regularity.lean`: from weighted $W^{1,p}$ to weighted
  $L^p$ with $2<p<\infty$, for admissible weights, that is, $\delta>0$
  such that no shift by $\delta'\in[0,\delta]$ of the asymptotic operators
  at the orbits has eigenvalue zero. It is stated in order one
  since Tau Ceti's Sobolev spaces on the cylinder are of order one and
  $p>2$ makes the sections continuous at the nodes; the source's higher
  orders with $p=2$ are not stated. The plan's statement, through
  `KS994@1` to which it defers, asks for unweighted $W^{k,p}$, $1<p<\infty$,
  $k$ large, and says that surjectivity does not depend on $k$ and $p$.
  Neither the unweighted condition nor its independence of $k$ and $p$
  is stated in the library. For $\delta$ below the spectral gaps the
  weighted and the unweighted operators have the same index, and the
  kernel of the unweighted one decays exponentially at a rate above
  $\delta$, so it lies in the weighted space; hence one is onto exactly
  when the other is, and the library's condition is equivalent to the
  plan's by the same regularity and decay as above.
- **Compared with:** [Pardon2016], read in the LaTeX source of the arXiv
  e-print arXiv:1309.2370v6; and the plan's statement, with `KS994@1`.
- **Issue:** #23413.

### Regular loci of thickened spaces ask for smooth variations

- **Kind:** `difference`.
- **Where:** `Q40JG` *Thickened moduli spaces of stable maps*, statement
  `KS994@1`, the regular loci; [Pardon2016], Definition 9.2.5.
- **Difference:** the source puts a point in the regular locus when its
  automorphism group is trivial and the thickened Cauchy–Riemann section,
  on maps of class $W^{k,p}$ from the fixed curve and the vectors $e_\alpha$,
  with $\phi_\alpha$ following the marks, is transverse to the zero section
  there. The library's `SymplecticGeometry.StableMap.regLocus` asks for the
  trivial automorphism group and for
  `SymplecticGeometry.StableMap.IsRegularAt` of the perturbation term
  `SymplecticGeometry.StableMap.ThickenedMap.regPerturbation x w` for some
  family `w` of unfoldings: every smooth antilinear section is the
  derivative along a smooth family through the point, with the curve and
  the parameter fixed. This term has the derivative of the source's term
  along such families (`ThickenedMap.sectionDeriv_movingPullback_eq`), so
  the two conditions ask for the same linearization, the library's on
  smooth variations and the source's on Sobolev completions.
  `SymplecticGeometry.StableMap.LinearizationSplitting.isRegularAt_iff_surjective_sobolevL`
  shows the two readings equivalent for a perturbation that has a
  splitting of its linearization.
  `SymplecticGeometry.StableMap.ThickenedMap.linearizationSplitting` builds
  one for `regPerturbation`, and
  `SymplecticGeometry.StableMap.mk_mem_regLocus_iff_surjective_sobolevL`
  reads `regLocus` as the surjectivity, for some family `w`, of its Sobolev
  realization from order $k+1$ to order $k$, for $1<p<\infty$ and
  $(k+1)p>2$; for $k=0$ this is the source's $W^{1,p}$ condition, for
  the term `regPerturbation`.
- **Compared with:** [Pardon2016], read in the LaTeX source of the arXiv
  e-print arXiv:1309.2370, Definition 9.2.5; and the plan's statement.
- **Issue:** #17597.

### Regularity over a path of structures is taken at a fixed parameter

- **Kind:** `difference`.
- **Where:** `3Q19D` *Implicit atlas on the space of stable maps*,
  statement `ACZV4@1`, the second statement; [Pardon2016], Definition
  9.2.5 and the proof of Lemma 9.3.2.
- **Difference:** for the independence of $J$, the source builds the atlas
  of the space of stable maps over a path $(J_t)$ by the same
  construction, and leaves open what its regular locus is: the most direct
  reading lets the linearization vary $t$ together with the map and the
  obstruction vectors. The library defines
  `SymplecticGeometry.StableMap.IsRegularAt` for one structure, and for a
  family of structures takes it at the structure of the point's
  parameter, so that $t$ is not varied. This asks for more at each point.
  It is what the covering argument of the source's Lemma 9.2.9 gives,
  since that argument covers the cokernel at a fixed structure; it
  implies the surjectivity with $t$ varied; and at the ends of the path
  the regular points are those of the atlases for $J_0$ and $J_1$, so that
  the atlas over the path restricts to theirs on its boundary, as that
  proof needs, and transversality along the boundary holds.
- **Compared with:** [Pardon2016], read in the arXiv e-print of
  arXiv:1309.2370 (its TeX source).
- **Issue:** #18674.

### Signs of the boundary maps of the virtual orientation sheaf on the charts

- **Kind:** `difference`.
- **Where:** `2JTFD` *Virtual orientation sheaf*, statement `TRYF2@1`, and
  `C5TRZ` *Calculation of virtual cohomology*, statement `NHFBJ@1`, its
  third point (the sequences of the pair $(X,\partial X)$); [Pardon2016],
  Definition A.6.2, Remark 4.4.1 and Proposition 4.4.2.
- **Difference:** Pardon gives orientation lines the parity of their
  dimension and uses the Koszul rule (his sign convention in Appendix
  A.1). In Remark 4.4.1 he says that the map $\mathfrak o_X\to i_*\mathfrak
  o_{\partial X}$ is odd, or even with values in $i_*\mathfrak o_{\partial
  X}\otimes\mathfrak o_{\mathbb R}$; on the chart at $I$ it is the
  connecting map of $(X_I^{\rm reg},\partial X_I^{\rm reg})$ applied to the
  first factor of $\mathfrak o_{X_I^{\rm reg}}\otimes\mathfrak
  o_{E_I}^\vee$, and the graded comparisons of the charts commute with it.
  The library's lines are ungraded, and its comparisons
  (`chartOrientationSheafRestrictIso`) have no sign that depends on $\dim
  X_I^{\rm reg}$, so they are the same for $\mathfrak o_X$ and for
  $\mathfrak o_{\partial X}$. With them the unsigned chart maps at
  $I\subseteq J$ differ by $(-1)^{\dim E_{J\setminus I}}$, as a comment
  on #21026 showed. The design (`design/virtual-fundamental-class.md`, *The
  boundary map of the virtual orientation sheaf*) therefore takes
  $(-1)^{\dim E_I}$ times the connecting map on the chart at $I$
  (`chartOrientationSheafBoundaryMap`), and glues these to
  `virtualOrientationSheafBoundaryMap`. To translate: on the chart at
  $I$, the library's boundary map is $(-1)^{\dim E_I}$ times Pardon's, with
  his line $\mathfrak o_{\mathbb R}$ dropped; for $I=\varnothing$, as for a
  manifold with boundary, the two agree. The identification of the long
  exact sequences in `NHFBJ@1` holds up to a sign that depends on `B`
  only. With Tau Ceti's cone, and the Thom class of $E_{B\setminus I}$
  written first on the slice $t|_I=1$ of each deformation space, the
  connecting map of the cone on $H^0$ of every partial complex is
  $(-1)^{\dim E_B}$ times `virtualOrientationSheafBoundaryMap`. The
  library states the boundary square with Tau Ceti's map from the cone to
  the boundary term, `absolutePartialVirtualComplexToBoundary`, which
  uses Mathlib's triangle (the negative first projection) and is $-1$
  times that connecting map on $H^0$; so on $H^0$ it is
  $(-1)^{\dim E_B+1}$ times `virtualOrientationSheafBoundaryMap`
  (`absolutePartialVirtualComplexHomologyZeroIso_boundary`). In Čech
  cohomology Tau Ceti's map of the mapping cone to the boundary term is
  $(-1)^{\dim E_B+1}$ times the map induced by
  `virtualOrientationSheafBoundaryMap`, in every degree, with no sign
  that depends on the degree
  (`absoluteVirtualCohomologyIso_naturality_boundary`); the positive
  first projection would give $(-1)^{\dim E_B}$.
- **Compared with:** [Pardon2016], arXiv:1309.2370v6, the TeX source of the
  e-print: Definition A.6.2, Remark 4.4.1, Lemmas 4.3.1 and 4.3.2,
  Proposition 4.4.2 and the sign
  convention of Appendix A.1; the comment on #21026 for
  the sign of the unsigned chart maps; and, for the sign of Tau Ceti's
  map from the cone, its definition in Tau Ceti's `Boundary/Shift.lean`
  and Mathlib's `mappingCone.triangle`, as a comment on #29830 noted.
- **Issue:** #26865, #33983.

### Small transverse divisors only for maps from curves

- **Kind:** `difference`.
- **Where:** `3Q19D` *Implicit atlas on the space of stable maps*, statement
  `ACZV4@1`, the stabilization step of its proof; [Pardon2016], Lemma 9.2.7.
- **Difference:** the source proves its lemma for a smooth map $f\colon N\to
  M$ between any manifolds with $\dim N\le\dim M$: where $df$ is injective,
  a submanifold with boundary of codimension $\dim N$ in a given
  neighbourhood of the image point is transverse to $f$ and meets it near
  the point. The library's
  `SymplecticGeometry.StableMap.exists_divisor_isTransverse_of_injective_mfderiv`
  states only the case that the stabilization of stable maps uses: $N$ is
  the normalization of a marked nodal curve, with countably many second
  countable components, countably many flag points and marks, and $M$ is
  boundaryless and modelled on a finite-dimensional space. Transversality
  is that of Definition 9.2.2 of the source, so the divisor also misses the
  images of the flag points and marks. In exchange, the map need only be
  `C¹`, and the divisor is a small sphere of the chart, compact and without
  boundary, instead of a cut-off fibre of a local projection. The general
  case for other $N$ is neither in the library nor in its design.
- **Compared with:** [Pardon2016], read in the LaTeX source of the arXiv
  e-print arXiv:1309.2370, Lemma 9.2.7.
- **Issue:** #21820.

### Stratifications are compared with the plan's for finite posets only

- **Kind:** `difference`.
- **Where:** `M6EWJ` *Implicit atlas with cell-like stratification*,
  statement `6DN98@1`; [Pardon2016], Definition 6.1.1.
- **Difference:** the plan and Pardon call a map $X\to\mathcal S$ a
  stratification when every upper preimage $X^{\ge s}$ is open. The library
  uses Tau Ceti's `TauCeti.IsStratification`, which asks every closed
  stratum $X^{\le s}$ to be closed. For a finite poset the two agree
  (`TauCeti.isStratification_iff_isOpen_preimage_Ici`, in
  `SymplecticGeometry/Topology/Stratification/CellLike.lean`). For any poset the plan's
  condition implies Tau Ceti's, since the complement of $X^{\le s}$ is the
  union of the sets $X^{\ge t}$ over $t\not\le s$. The converse fails for
  infinite posets: the identity of $[0,1]$, read as a map to the antichain
  on $[0,1]$, has closed but not open fibres. So for infinite posets the
  library's notion is the weaker one. The atlases of the plan and the
  results built on them use finite posets only.
- **Compared with:** [Pardon2016], arXiv:1309.2370, in the TeX source of
  its latest arXiv version; and the plan.
- **Issue:** #17335.

### Support of Pardon's local description of the diagonal partial complexes

- **Kind:** `error`.
- **Where:** `C5TRZ` *Calculation of virtual cohomology*, statement
  `NHFBJ@1`, where `ZXS7V` *Calculation of virtual cohomology — sources
  and correspondence* cites the lemma; [Pardon2016], Lemma 4.3.2.
- **Error:** the lemma compares the diagonal complex at $(I,I)$ with
  invariant chains of the product of $E_{A\setminus I}$ and $X_I^{\rm reg}$,
  placed in cochain degrees $d+\dim E_A-\bullet$, relative to the product
  of $E_{A\setminus I}$ with the complement in $X_I^{\rm reg}$ of
  $\psi_{\varnothing I}^{-1}(K)$, and calls the map a quasi-isomorphism.
  With that relative set, the homology at a point is the local homology of
  $X_I^{\rm reg}$, which is in degree $d+\dim E_I$, so it lies in cochain
  degree $\dim E_{A\setminus I}$. But by Lemma 4.3.1 the diagonal complex
  has its cohomology in degree $0$. So the two cannot be quasi-isomorphic
  at a point $p\in V_I$ when $\dim E_{A\setminus I}>0$ and $k\ne0$. The
  slice map
  $(e',x)\mapsto(e'+s_I(x),1_I,x)$ takes the support of $K$ back to
  $\{0\}\times\psi_{\varnothing I}^{-1}(K)$, not to its product with
  $E_{A\setminus I}$.
- **Fix:** the library's local description takes the chains relative to
  the complement of $\{0\}\times\psi_{\varnothing I}^{-1}(K)$, where the
  degrees agree. It states that description for every interval $(I,J)$
  through the slice $t|_I=1$ (`partialVirtualSliceComplex` and
  `quasiIso_partialVirtualSliceComplexHom_app`, planned in
  `design/virtual-fundamental-class.md`). Lemma 4.3.1 is not affected.
- **Compared with:** [Pardon2016], arXiv:1309.2370v6, the TeX source of
  the e-print: Lemmas 4.3.1 and 4.3.2, and the definition of the partial
  virtual cochain complexes in §4.2.
- **Issue:** #29725.

### Symmetries of flow category diagrams obey the laws of an action

- **Kind:** `difference`.
- **Where:** `21FF4` *Flow category diagram*, statement `C7JTZ@1`, the
  symmetries; [Pardon2016], Definition 7.2.1.
- **Difference:** the plan asks, for an equivariant diagram, for
  compatible maps from the flow space of $(\sigma,p,q)$ to that of
  $(\sigma,hp,hq)$. This can be read as maps that only commute with the
  product and face maps, one for each $h$, with no relation between the
  maps of different elements of $H$. Pardon asks for an action of $H$ on
  the flow module. The library takes Pardon's reading:
  `SymplecticGeometry.FlowCategoryDiagram.EquivariantStructure` asks that the
  neutral element act as the identity and a sum as the composite
  (`iso_zero`, `iso_add`), so that each map is an isomorphism of
  `CompHaus`, besides the commutation with the product and face maps
  (`iso_prod`, `iso_face`). It also asks that the maps carry the
  stratification to the stratification (`stratum_iso`), which neither the
  plan nor Pardon writes out. Under the weaker reading, a family of maps
  that commute with the product and face maps but do not compose as an
  action would make a diagram equivariant in the plan's sense and not in
  the library's.
- **Compared with:** [Pardon2016], the LaTeX source of the arXiv e-print
  1309.2370v6, Definition 7.2.1; and the plan.
- **Issue:** #19638.

### Homology groups of flow category diagrams use Pardon's chain models

- **Kind:** `difference`.
- **Where:** `9YXA1` *Coherent choices of virtual cycles: the resolution*,
  statement `ESXPA@1`; `YD5ZR` *Coherent choices of virtual cycles extend*,
  statement `RXHGW@1`; `N2992` *Homology groups of a flow category
  diagram*, statement `HMKGQ@1`; `YFXCD` *Flow spaces that are cut out
  transversely*, statement `N63NH@1`.
- **Difference:** The plan builds the augmented complexes, the resolution
  $\tilde Z\to Z$ and $\mathbb H(\mathcal X)$ from singular chains, as
  [Pardon2016, §7] does. The design of *Flow category diagrams*
  (`design/flow-category-diagrams.md`, Decision 9) states these milestones
  for Pardon's second construction [Pardon2016, §8.7.2–8.7.4]. There, each
  simplex of `SymplecticGeometry.FlowCategoryDiagram.resolution` also
  carries flow modules of MF-sets and $S^1$-MF-sets
  (`SymplecticGeometry.FlowChainModel`, from *Circle actions on implicit
  atlases*), and the augmented complexes use the chains of these models in
  place of singular chains. The reason is that the localization of *Circle
  actions and homology groups* needs these models, and Pardon proves it
  only for the groups of §8.7.4. Pardon expects the two constructions to
  give canonically isomorphic groups, but does not prove it (the remark
  at the end of §8.7.4). The library does not prove it either, so its
  $\mathbb H(\mathcal X)$ is Pardon's group of §8.7.4. The four milestones,
  their hypotheses and their conclusions are otherwise the plan's.
- **Compared with:** [Pardon2016], arXiv 1309.2370v6, §7 and §8.7.2–8.7.4.
- **Issue:** #17336.

### Transverse counts are maps of semisimplicial sets

- **Kind:** `difference`.
- **Where:** `YFXCD` *Flow spaces that are cut out transversely*, statement
  `N63NH@1`; [Pardon2016], Proposition 7.8.4.
- **Difference:** Pardon defines the counts $f_\sigma$ of zero-dimensional
  flow spaces as a diagram from the simplicial set $Z$ to the differential
  graded nerve, and shows that $\mathbb H(\mathcal X)$ is this diagram read
  in $H^0$. A map of simplicial sets needs $f_\sigma=0$ on every degenerate
  simplex of dimension at least two. The hypotheses constrain only the
  totally degenerate simplices $z^i$. For example, take a nondegenerate
  edge $e$ and generators with $\operatorname{gr}q-\operatorname{gr}p=-1$.
  Then $\mathcal X(s_0e,p,q)$ has dimension zero, and its boundary strata
  have negative dimension, so they are empty when every flow space is
  regular. Nothing in the hypotheses makes the signed count of
  $\mathcal X(s_0e,p,q)$ vanish. So the library's
  `SymplecticGeometry.FlowCategoryDiagram.countDiagram` is a map of
  semisimplicial sets into the differential graded nerve. Its image in
  $H^0$, `countHomology`, sends degenerate edges to identities by the
  hypotheses on vertices, and so it is a map of simplicial sets.
  `homologyDescentIsoCount` compares it with $\mathbb H(\mathcal X)$ there.
  This is all that the plan's statement asks; the library does not claim
  that the counts form a map of simplicial sets into the nerve.
- **Compared with:** [Pardon2016], arXiv 1309.2370v6, Proposition 7.8.4,
  and the plan's statement.
- **Issue:** #17336.

### Cohomology of a complex of pure homotopy K-sheaves on compact spaces

- **Kind:** `difference`.
- **Where:** `4CXYN` *Cohomology of a pure homotopy sheaf*, statement
  `JWDR3@1`, the third statement; [Pardon2016], Proposition A.5.4.
- **Difference:** Pardon's appendix works over locally compact Hausdorff
  spaces, and his Proposition A.5.4 is stated there. The plan, and
  `TopCat.KPresheaf.homologyTotalComplexIsoCompactCoverCechHypercohomology'`,
  take `X` compact Hausdorff, since Tau Ceti's compact-cover Čech
  hypercohomology, and the results of Tau Ceti that the proof uses, are
  stated for compact spaces. So the library does not have the case of a
  space that is only locally compact. The library's theorem allows the
  nonzero columns to lie in any interval `[a, b]` rather than `[0, n]`.
- **Compared with:** [Pardon2016], in the source of arXiv:1309.2370v6, and
  the plan's statement.
- **Issue:** #17483.

### Wehrheim's Theorem 2.3 only between critical points and with topological corners

- **Kind:** `difference`.
- **Where:** `EZVVT` *The circle action for small Hamiltonian functions —
  statement*, statement `EZVVT@3` (as in `EZVVT@2`), whose proof (`RES86@1`,
  Step 3) relies on
  [Wehrheim2012] for the corners of the fixed point set, as its sources
  (`1STCE@2`) say; `1STCE@2` cites the paper without a theorem number, and
  taking Theorem 2.3 as the result meant is the library's reading.
- **Difference:** for a Morse–Smale pair on a compact manifold
  $X$, [Wehrheim2012], Theorem 2.3, makes each space of generalized
  trajectories, with ends at critical points or on all of $X$
  (half-infinite and finite trajectories, with a stratum of trajectories
  of length zero), a compact metric space with the structure of a smooth
  manifold with corners whose strata are given by the breakings.
  `design/hamiltonian-floer-cohomology.md` (section
  `Geometry/Manifold/Morse/GradientTrajectories.lean`, *Corners for any
  metric*) states less:
  `SymplecticGeometry.IsMorseSmaleGradient.exists_levelChart` and
  `SymplecticGeometry.IsMorseSmaleGradient.exists_chartedSpace_brokenTrajectorySpace`
  give only topological charts and a charted space on a quadrant, for the
  space of broken trajectories between two critical points, topologized by
  its records on regular levels rather than by Wehrheim's metric, with the
  depth of a point in every chart equal to its number of breaks. They give
  no smooth structure and no statement for ends on $X$; the topological
  structure is what `RES86@1` uses (invariance of domain). Wehrheim
  builds smooth charts only for pairs whose metric is Euclidean in Morse
  coordinates of $f$ (Definition 1.1, Theorem 2.7) and reaches the general
  case by a topological conjugacy (Remark 1.2 (ii), Remark 3.6); the library takes
  another route to the general case.
- **Compared with:** [Wehrheim2012], arXiv 1205.0713v1, Definition 1.1,
  Theorems 2.3 and 2.7, Remarks 1.2, 2.4 and 3.6.
- **Issue:** #18094.

### Weinstein domains are fibres up to their function near the boundary

- **Kind:** `difference`.
- **Where:** `38Z5X` *Abstract Weinstein Lefschetz fibration*, statement
  `1JFZD@1`; [GirouxPardon2017], Definition 1.9;
  `SymplecticGeometry.IsWeinsteinDomain.exists_isAbstractWeinsteinLefschetzFibration_of_fibre`
  in `Geometry/Symplectic/Weinstein/Lefschetz/Basic.lean`; design of part
  80, `design/weinstein-lefschetz-fibrations.md`, Decision 1.
- **Difference:** the source, and the plan, take as central fibre any
  Weinstein domain $(W_0,\lambda_0,\phi_0)$ with a Morse function that is
  constant on $\partial W_0$. The library carries the fibre as the sublevel
  $\{f_0\le0\}$ of a Weinstein structure $(\omega_0,X_0,f_0)$ on a
  boundaryless manifold, the completion of the domain. The theorem above
  takes a compact Weinstein domain $(W,\sigma,Y,f)$ of positive dimension
  with top level $c$, $f$ Morse on the interior, and exact Lagrangian
  spheres in the interior, and gives a closed embedding
  $\iota:W\to M_0$ onto $\{f_0\le0\}$ with $\iota^*\omega_0=\sigma$,
  $d\iota(Y)=X_0\circ\iota$, and the spheres sent to the vanishing cycles.
  It gives $f_0\circ\iota=f-c$ only off a thin collar of $\partial W$, the
  image of $(-\delta,0]\times\partial W$ under the collar map, for some
  $\delta>0$ with $2\delta$ less than the collar width, where the
  completion replaces $f$ by another function
  (`SymplecticGeometry.IsWeinsteinDomain.exists_isWeinsteinStructure_completion`).
  So the fibration recovers the form, the Liouville field and the spheres of
  the domain, but its function only up to that change near the boundary.
  Fibres of dimension zero, which the library's `IsWeinsteinDomain` does not
  cover, are described by
  `SymplecticGeometry.isAbstractWeinsteinLefschetzFibration_dim_zero_iff`.
- **Compared with:** [GirouxPardon2017] itself, in the TeX source of the
  authors' arXiv version 1411.6176v3: Definition 1.9 and the definition of
  a Weinstein domain just before it.
- **Issue:** #33766.

## Other sources

### Audin–Damian's Theorem 2.2.5 without density

- **Kind:** `difference`.
- **Where:** [AudinDamian2014], Theorem 2.2.5 and its proof in §2.2.
- **Difference:** the library's results in
  `Morse/PseudoGradient/MorseSmale.lean` perturb the given adapted
  pseudo-gradient `X₀` only within one finite-dimensional family
  `X₀ + ∑ i, s i • Y i`, whose smooth fields `Y i` vanish outside a
  compact set free of critical points.
  `TauCeti.IsAdaptedPseudoGradient.exists_ae_isMorseSmale_add_sum_smul`
  shows that every parameter `s` of sup norm below some `ε > 0` gives an
  adapted field, and almost every such `s` a Morse–Smale one;
  `TauCeti.IsAdaptedPseudoGradient.exists_isMorseSmale_add_sum_smul`
  gives Morse–Smale fields for parameters of arbitrarily small norm; and
  `TauCeti.IsAdaptedPseudoGradient.exists_isMorseSmale_eqOn` gives one
  that agrees with `X₀` on an open set containing the critical points. So
  the Morse–Smale field can be taken as close to `X₀` as one likes in the
  parameter, hence in any norm on the span of the `Y i`; but no topology
  on the space of all vector fields is used, and closeness in such a
  topology is not stated. Nor is density: the fields `Y i` depend on
  `X₀`, and nothing states that Morse–Smale fields are dense among
  adapted pseudo-gradients. Whether Theorem 2.2.5 itself asserts
  closeness in a given topology or density was not checked, since the
  book was not read. Of the accounts compared, #17668 cites the theorem only as the
  published proof of Smale's induction, #17694 names closeness and
  density only as differences that might exist, and Tau Ceti's account
  says only that the Smale condition is generic.
- **Compared with:** the accounts of the theorem in #17668 and #17694,
  and in the module docstring of Tau Ceti's
  `TauCeti/Analysis/Calculus/Morse/MorseSmale/Generic/Basic.lean`; the
  book itself was not read.
- **Issue:** #17694, #18818.

### Banyaga–Hurtubise's and Wehrheim's unbroken trajectory spaces without a canonical structure

- **Kind:** `difference`.
- **Where:** [BanyagaHurtubise2004], Chapter 6, and [Wehrheim2012], §2.1:
  the space of unbroken trajectories between two distinct critical points
  of a Morse–Smale pair, as `design/hamiltonian-floer-cohomology.md` uses
  it for `Morse/Gradient/Trajectory.lean`.
- **Difference:** Wehrheim describes this space in two ways, as the
  intersection of the unstable and stable manifolds divided by the flow,
  and as that intersection cut by any regular level between the two
  critical values, and gives both a canonical smooth structure. The
  library proves that each nonempty level slice is a smooth manifold
  smoothly embedded in $M$
  (`SymplecticGeometry.IsMorseSmaleGradient.exists_isSmoothEmbedding_unstableSet_inter_stableSet_level`,
  `Geometry/Manifold/Morse/Gradient/Transversality.lean`), and that the
  quotient by the flow admits some smooth structure, of dimension
  `ind a - ind b - 1`, pulled back from the slice at the value $f(z)$
  of a point $z$ of some trajectory along a homeomorphism
  (`SymplecticGeometry.IsMorseSmaleGradient.exists_isManifold_orbitQuotient`,
  `Geometry/Manifold/Morse/Gradient/Trajectory.lean`). For `f` of
  class `C^(n+1)` with `1 ≤ n`, it also proves that the structure does
  not depend on the level: following the flow from one level slice to
  another is a `C^n` diffeomorphism, for any structures on the two
  slices whose inclusions into $M$ are smooth embeddings
  (`SymplecticGeometry.negGradientFlowLevelSliceDiffeomorph`), so the
  identity of the quotient is a diffeomorphism between the structures
  pulled back from the two slices
  (`SymplecticGeometry.exists_diffeomorph_orbitQuotient_eq_id`, same
  file). It does not show that this structure is that of the quotient
  of the manifold $W^u(a)\cap W^s(b)$ by its free and proper action of
  $\mathbb R$, and it gives the structure no name of its own: a
  statement that uses it picks a level.
  The dimension, and the emptiness of the space when the index does not
  drop (`SymplecticGeometry.IsMorseSmaleGradient.isEmpty_orbitQuotient`),
  agree with the sources.
- **Compared with:** [Wehrheim2012], arXiv 1205.0713v1, §2.1; for
  [BanyagaHurtubise2004], the account of it in #18096 and #18123, the
  source itself was not read.
- **Issue:** #18123, #18394.

### Banyaga–Hurtubise's stable manifold theorem with C^n slice charts

- **Kind:** `difference`.
- **Where:** [BanyagaHurtubise2004], Chapter 4, the stable and unstable
  manifold theorem for the gradient flow of a Morse function on a compact
  Riemannian manifold, as `design/hamiltonian-floer-cohomology.md` uses it
  for `Geometry/Manifold/Morse/`.
- **Difference:** the source shows that the stable and the unstable
  manifold of a critical point are images of smooth embeddings of open
  discs. The library's
  `SymplecticGeometry.exists_submodule_forall_isSliceChart_stableSet_negGradientFlow`
  and `exists_submodule_forall_isSliceChart_unstableSet_negGradientFlow`
  (`Geometry/Manifold/Morse/Gradient/StableManifold.lean`) give, for any smooth metric, one linear subspace, the same for every
  `n`, finite or `∞`, and, for each such `n` with `f` of class `C^(n+1)`,
  a slice chart of the maximal `C^n` atlas with that slice around every
  point of the set; for a smooth `f`, this includes the maximal smooth
  atlas. Neither the library nor its design shows that these sets
  are discs.
- **Compared with:** the account of the source in
  `design/hamiltonian-floer-cohomology.md` and in #17661; the source itself
  was not read.
- **Issue:** #17684, #18047.

### Bott's integrality on spheres without its converse

- **Kind:** `difference`.
- **Where:** [Hatcher2017], Section 4.1, Corollary 4.4 (version 2.2), which
  part 60 *Almost complex spheres* uses for the input on spheres of
  *Pointwise connected-sum obstruction for symplectic forms* in
  `atlas/constructing-symplectic-manifolds.md`.
- **Difference:** Hatcher proves that a class of $H^{2n}(S^{2n};\mathbb Z)$
  is $c_n(E)$ for some complex vector bundle $E\to S^{2n}$ if and only if it
  is divisible by $(n-1)!$. The library's
  `SymplecticGeometry.Bundle.factorial_dvd_evalFundamentalClass_chernClass_sphere`
  (`Topology/VectorBundle/Complex/ChernClass/Sphere/Integrality.lean`),
  whose docstring calls it Bott's integrality theorem, proves one direction:
  for a complex vector bundle $V$ over $S^{2(r+1)}$ and an orientation of
  the sphere, $r!$ divides $\langle c_{r+1}(V),[S^{2(r+1)}]\rangle$. That
  every multiple of $r!$ arises from some bundle is neither in the library
  nor in `design/almost-complex-spheres.md`; the theorem on almost complex
  spheres needs only the divisibility.
- **Compared with:** [Hatcher2017] itself, in the free copy at the `url` of
  `references.bib` (version 2.2, November 2017).
- **Issue:** #16179.

### Cieliebak–Eliashberg's Corollary 12.13 as the standard handle at one critical point

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], §12.4, Corollary 12.13 (p. 264 of
  the authors' version).
- **Difference:** the book deduces from Proposition 12.12 that a Weinstein
  structure with hyperbolic and embryonic critical points is homotopic to
  one that is Stein, near all its critical points, for a complex structure
  given in advance. The theorem that `Handle/Homotopy/CriticalPoint.lean`
  calls Corollary 12.13,
  `IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_modelHandle_nhds`,
  treats one nondegenerate critical point `p`: with the form fixed, it ends
  at `modelHandleField k m` and `f p + modelHandle k m a b`, read near `p`
  through a chart in which `ω` is constant and a linear isomorphism with
  `ℂᵏ × ℂᵐ`. It says nothing of a complex structure, which it neither takes
  as data nor shows the end to be Stein for; the point model is made Stein
  in `Handle/SteinGerm.lean`, for the route of Proposition 13.12. Neither
  the library nor `design/stein-weinstein.md` has the corollary at all
  critical points at once, nor its embryonic case (see *Cieliebak–Eliashberg's
  Proposition 12.12 only at nondegenerate critical points*).
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: Proposition 12.12 and Corollary 12.13.
- **Issue:** #16359.

### Cieliebak–Eliashberg's Corollary 4.4 without its homotopy

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], §4.1, Corollary 4.4.
- **Difference:** the corollary gives a smooth family of functions
  $\Psi_t$, $t \in [0,1]$, on $\mathbb{C}^n$, with $J$-convex levels,
  that starts at $\Psi_0 = ar^2 - R^2$, equals $ar^2 - R^2$ for every $t$
  where $r \ge \gamma$ or $R \ge 1 + \gamma$, is target equivalent to
  $ar^2 - R^2$ near $\{r = 0\}$, and has $\Psi_1 \le -1$ on the domain
  bounded by the hypersurface of Theorem 4.1. `exists_modelSurround`
  (`Geometry/Manifold/Complex/JConvex/Surround/ModelHandle/Surround.lean`)
  states only the end $t = 1$, for the standard complex structure: a
  function `H ∘ shape` with a convex increasing `g` making `g ∘ H ∘ shape`
  strictly plurisubharmonic, equal to the model function where `γ² ≤ t`
  or `(1 + γ)² ≤ s`, equal to $-1$ on the cylinder `t = δ²`, `s ≤ 1`, and
  below it inside, with $-1$ a regular value and a target
  reparametrization of the model function near the core. It gives no
  path from $ar^2 - R^2$. That no homotopy is planned is recorded in the
  entry *The surrounding has no homotopy from the given function (Theorem 8.5)*.
  The bound (4.1) and clause (iv) have
  their own entry, *Corollary 4.4 and clause (iv) of Theorems 4.1 and 4.2
  fail far out*.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: the statement of Corollary 4.4.
- **Issue:** #16188.

### Cieliebak–Eliashberg's Lemma 12.9 only at a point and along a disc

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], §12.3, Lemma 12.9 (p. 260–261 of
  the authors' version).
- **Difference:** the book's lemma takes an isotropic submanifold `L`,
  possibly with boundary, a compact `K ⊆ L`, and two Liouville fields `X`
  and `X_loc` tangent to `L` and gradient-like for a function that is
  transversely nondegenerate along `L`; it gives Liouville fields `X_t`,
  tangent to `L` and gradient-like, equal to `X` off `V_loc` and on
  `L ∩ {X_loc = X}`, and equal to `(1 - t) X + t X_loc` near `K` for every
  `t`. The library proves two cases, both with a fixed function, in
  `Handle/Homotopy/LiouvilleField.lean`:
  `IsWeinsteinStructure.exists_isWeinsteinHomotopy_field_eq_nhds`, for `L`
  a point `p` that is a nondegenerate critical point or the centre of a
  birth–death chart, and
  `IsWeinsteinStructure.exists_isWeinsteinHomotopy_field_eq_nhdsSet_image_closedBall`,
  for a disc on whose points the two fields already agree. Both give the
  segment `(1 - t) X + t X_loc` near `K` at every time, stated with a field
  `Y'` on `M` that equals `X_loc` on its domain; they do not say that the
  fields stay tangent to a submanifold. The lemma for an isotropic
  submanifold of positive dimension on which the fields differ is neither
  in the library nor in `design/stein-weinstein.md`: the steps that the
  book takes with it (in Propositions 12.12 and 12.14) are taken there by
  other routes. That
  one step suffices at a point, where the book takes several small ones, is
  a different proof and not a difference of statement.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: Lemma 12.9 and its proof.
- **Issue:** #16359.

### Cieliebak–Eliashberg's Lemma 2.7 only on a compact set

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], Lemma 2.7.
- **Difference:** the lemma takes a function $\varphi$ without critical
  points on an almost complex manifold, all of whose level sets are compact
  and $J$-convex, and gives one convex increasing $f$ with $f\circ\varphi$
  $J$-convex on the whole manifold.
  `exists_isManifoldStrictlyPlurisubharmonicAt_comp_of_isCompact`
  (`Geometry/Manifold/Complex/JConvex/Hypersurface.lean`) works on a
  complex manifold and only on a compact set `K`: if at each point of `K`
  the Levi form of `f` is positive on the complex tangencies of its level,
  there is `C ≥ 0` such that `g ∘ f` is strictly plurisubharmonic on `K`
  for every `g` with `0 < g'` and `C g' ≤ g''` on `f '' K`. It allows
  critical points, but it does not give one reparametrization that works
  on all of a manifold whose levels are compact. The design uses it only
  on compact sets.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: the statement of Lemma 2.7.
- **Issue:** #16188.

### Cieliebak–Eliashberg's Lemma 4.18 (a)–(c) places the crossings without the factor λ

- **Kind:** `error`.
- **Where:** [CieliebakEliashberg2012], §4.5, Lemma 4.18 (a)–(c).
- **Error:** the lemma is stated for every $\lambda > 0$, for the shapes
  $S_\lambda(r) = \sqrt{\lambda^2 + a r^2}$,
  $Q_\lambda(r) = \lambda + b r + c r^2/(2\lambda)$ and
  $L_\lambda(r) = \lambda + d r$, but each of its three clauses gives the
  crossings of the shapes for $\lambda = 1$: (a) says that $Q_\lambda$ and
  $L_\lambda$ meet only at $r_{QL} = 2(d-b)/c$, (b) that $S_\lambda$ and
  $L_\lambda$ meet only at $r_{SL} = 2d/(a-d^2)$, and (c) that the two
  crossings $r_{SQ} < r'_{SQ}$ of $S_\lambda$ and $Q_\lambda$ satisfy
  $0 < r_{SQ} < 4b/(a-c) < r'_{SQ}$; the proof of (c) reduces to
  $\lambda = 1$ by rescaling, and calls (a) and (b) simple computations.
  Since $Q_\lambda(r) = \lambda Q_1(r/\lambda)$,
  $S_\lambda(r) = \lambda S_1(r/\lambda)$ and
  $L_\lambda(r) = \lambda L_1(r/\lambda)$, the crossings for $\lambda$ are
  $\lambda$ times those for $\lambda = 1$, so all three clauses fail for
  $\lambda \ne 1$:
  - (a) for $\lambda = 2$, $b = 1$, $c = 1$, $d = 2$ the formula gives
    $2$, but $Q_2(2) = 5$ and $L_2(2) = 6$; the shapes meet at $4$.
  - (b) for $\lambda = 2$, $a = 2$, $d = 1$ the formula gives $2$, but
    $S_2(2) = \sqrt{12}$ and $L_2(2) = 4$; the shapes meet at $4$.
  - (c) for $a = 4$, $b = 0.1$, $c = 1$ and $\lambda = 10$ the numerical
    condition holds ($0.5 < 27$), but the crossings are about $0.67$ and
    $32.3$, both above $4b/(a-c) \approx 0.13$.

  What the rescaling gives is $r_{QL} = 2\lambda(d-b)/c$,
  $r_{SL} = 2\lambda d/(a-d^2)$ and
  $0 < r_{SQ} < 4\lambda b/(a-c) < r'_{SQ}$. The proof of Lemma 4.19
  applies (a) and (c) with $\lambda = 1$ only, where the printed
  formulas are right.
- **Fix:** the library states (a) and (b) with the factor:
  `quadratic_eq_linear_iff` and `sqrt_eq_linear_iff`
  (`Geometry/Manifold/Complex/JConvex/Surround/SpecialShape.lean`) give
  the crossings `2 ℓ (d - b) / c` and `2 ℓ d / (a - d²)` of the shapes of
  parameter `ℓ`. It states no bound on the crossings of (c), so no
  statement changes there. `exists_crossings_quadratic_sqrt` (same file)
  places them on either side of a point `r₀` where the quadratic shape is
  below the square-root one; see *Cieliebak–Eliashberg's Lemma 4.18 (c)
  from a point below instead of its numerical condition*.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: the definitions of $S_\lambda$,
  $Q_\lambda$ and $L_\lambda$ before Lemma 4.17, the statement of
  Lemma 4.18 and its proof.
- **Issue:** #16188, #16438.

### Cieliebak–Eliashberg's Lemma 4.18 (c) from a point below instead of its numerical condition

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], §4.5, Lemma 4.18 (c).
- **Difference:** for $\lambda, b > 0$, $a > c \ge 0$ and
  $2b^2(a+c)^2 < (a-c)^3$, the lemma says that the square-root shape
  $S_\lambda$ and the quadratic shape $Q_\lambda$ meet at exactly two
  points $r_{SQ} < r'_{SQ}$ with $0 < r_{SQ} < 4b/(a-c) < r'_{SQ}$,
  depending smoothly on $a$, $b$, $c$. That bound holds only for
  $\lambda = 1$: see *Cieliebak–Eliashberg's Lemma 4.18 (a)–(c) places
  the crossings without the factor λ*.
  `exists_crossings_quadratic_sqrt`
  (`Geometry/Manifold/Complex/JConvex/Surround/SpecialShape.lean`) takes,
  for `c > 0`, a point `r₀ > 0` where the quadratic shape is below the
  square-root one in place of the numerical condition, and gives exactly
  two crossings, one on each side of `r₀`, with the order of the two
  shapes between and outside them. It does not derive such an `r₀` from
  the numerical condition, does not bound the crossings (for the shapes of
  parameter `ℓ`, the bound that holds is `4 ℓ b / (a - c)`),
  and says nothing on their dependence on `a`, `b`, `c`. Its callers
  supply `r₀` themselves (`quadratic_lt_sqrt_of_mul_sq_le` for the
  constants of Remark 4.20).
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: the statement of Lemma 4.18.
- **Issue:** #16188.

### Cieliebak–Eliashberg's Lemma 4.23 only its convexity clause

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], §4.6, Lemma 4.23.
- **Difference:** for $\delta > 0$ and $d \ge 4$ the lemma gives a solution
  $\varphi$ of Struwe's equation (4.8) on $[\delta, 2\delta]$ with (a)
  $\varphi'(\delta) = +\infty$ and $\varphi(\delta) \ge d\delta$, (b)
  $\varphi(2\delta) = 2d\delta$ and $\varphi'(2\delta) \le d$, and (c)
  the inequality (4.9), so that it is an $i$-convex shape.
  `isConvexShapeAt_struweShape_two`
  (`Geometry/Manifold/Complex/JConvex/Surround/ShapeFamily.lean`) states
  (c) for the solution `struweShape δ 2 (2 * d * δ)`, whose value at
  `2 δ` is `2 d δ` (`struweShape_apply_mul`) and whose slope tends to
  `+∞` at `δ` (`tendsto_deriv_struweShape`). The bounds
  `φ δ ≥ d δ` and `φ' (2 δ) ≤ d` are not stated. The theorem is not on
  the route of `IsJOrthogonallyAttached.exists_surround`.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: the statement of Lemma 4.23.
- **Issue:** #16188.

### Cieliebak–Eliashberg's Lemma 4.26 with one slope on shrinking intervals

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], §4.6, Lemma 4.26.
- **Difference:** for $a = 64$, the lemma gives a smooth family of
  increasing $i$-convex shapes $\varphi_\lambda$, $\lambda \in [0,1]$,
  with $\varphi_0(r) = 8r$, with $\varphi_\lambda(r) =
  \sqrt{64r^2 + \lambda^2}$ for $r \ge \gamma$, and with
  $\varphi_\lambda(r) = \lambda + d_\lambda r$ for $r \le \beta$, where
  $\beta \in (0,\gamma)$ does not depend on $\lambda$ and the slope
  $d_\lambda$ decreases from $d_0 = 8$ to $d_1 \le 1$.
  `exists_convexShapeFamily_sqrt`
  (`Geometry/Manifold/Complex/JConvex/Surround/ShapeFamily.lean`), for any
  `a > 1`, rescales one shape: its members are linear with one slope
  `d ∈ (0, 1)` for all `ℓ > 0`, and only on `r ≤ ℓ β`, an interval that
  shrinks to a point as `ℓ → 0`. It also gives what the lemma does not
  state: the standard form already from `r ≥ ℓ γ`, and members that
  increase strictly with `ℓ`. Like the lemma, it gives a family smooth
  in `(ℓ, r)`: its clause `ContDiffAt ℝ ∞ (Function.uncurry χ)` holds at
  each point of `[0, ∞) × (0, ∞)`. The two
  statements are not comparable. The theorem is not on the route of
  `IsJOrthogonallyAttached.exists_surround` (the entry *The parameter of
  the family in Lemma 4.26 is not monotone*).
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: the statement of Lemma 4.26.
- **Issue:** #16188.

### Cieliebak–Eliashberg's Proposition 11.9 only in part (a) and at nondegenerate points

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], §11.3, Proposition 11.9 (p. 241–242
  of the authors' version).
- **Difference:** the book's proposition holds at any zero `p` of a
  Liouville field, possibly degenerate: (a) the sum `E⁻ ⊕ E⁰` of the stable
  and centre spaces at `p` is isotropic, (b) the local stable manifold is
  isotropic, (c) the local unstable manifold is coisotropic, and (d) at an
  embryonic zero the extended stable manifold is isotropic. The library has
  (a) at any zero, as the vanishing of `σ_p` on the spectral subspace of the
  linearization for real part `≤ 0`
  (`TauCeti.IsLiouvilleVectorField.apply_eq_zero_of_mem_spectralSubspace_re_nonpos`,
  `Geometry/Symplectic/Liouville/VectorField.lean`; its linear form is
  `TauCeti.SymplecticForm.isIsotropic_spectralSubspace_re_nonpos`). Citing
  (a) and (b) in `Handle/Linearization.lean` and `Handle/StableDisc.lean`, it
  also has the isotropy of the stable space `E⁻` alone
  (`TauCeti.IsLiouvilleVectorField.apply_eq_zero_of_mem_stableSubspace`),
  the index bound `IsWeinsteinStructure.two_mul_manifoldMorseIndex_le`, and
  the isotropy of the stable set of a nondegenerate critical point of a
  Weinstein structure
  (`IsWeinsteinStructure.mpullback_eq_zero_of_range_subset_stableSet`).
  Part (b) at a degenerate zero, and parts (c) and
  (d) are neither in the library nor in `design/stein-weinstein.md`, which
  leaves out the stable sets of birth–death points (see
  *Cieliebak–Eliashberg's Proposition 12.12 only at nondegenerate critical
  points*).
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: Proposition 11.9. The update for part (a)
  was compared with this entry's account of it only.
- **Issue:** #16359; part (a), #16506.

### Cieliebak–Eliashberg's Proposition 12.12 only at nondegenerate critical points

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], §12.4, Proposition 12.12, its
  embryonic case, with Lemma 9.35 (p. 193), Definition 11.10 and
  Remark 11.11 (ii) (p. 243 of the authors' version).
- **Difference:** the book proves the local normal form at a hyperbolic and
  at an embryonic (birth–death) critical point. The library has only the
  hyperbolic case
  (`IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhds_of_isManifoldNondegenerateCriticalPoint`,
  `Handle/Homotopy/CriticalPoint.lean`). The embryonic case, and the
  stable half-discs of Lemma 9.35 that its proof uses, are neither in the
  library nor in `design/stein-weinstein.md` (issue 18g of that design):
  the half-disc is a centre-stable manifold of a degenerate zero, which
  neither Mathlib nor Tau Ceti provides. That `IsWeinsteinStructure`
  allows birth–death points, which the book's Definition 11.10 excludes,
  and that the library removes them instead, is recorded in item 1 of
  *Cieliebak–Eliashberg's Theorem 13.9 without its fixed function*.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: Lemma 9.35, Definition 11.10,
  Remark 11.11, Proposition 12.12 and its proof.
- **Issue:** #16359.

### Cieliebak–Eliashberg's Proposition 12.12 without its clause on the stable manifold

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], §12.4, Proposition 12.12,
  hyperbolic case, conclusions (ii) and (iv) and the clause on a fixed
  function (p. 264 of the authors' version).
- **Difference:** besides what the library states, the book's proposition
  says (ii) that `X_t` has a unique zero in `V_loc`, at `p`, and that it is
  hyperbolic; (iv) that if `X_loc` and `X` have the same stable manifold of
  `p`, then so has every `X_t`; and that the function can be kept fixed
  whenever `φ_loc = φ`, independently of the form.
  `IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhds_of_isManifoldNondegenerateCriticalPoint`
  (`Handle/Homotopy/CriticalPoint.lean`) states that `p` is the only zero of
  each `X t` in `U`, given that it is the only zero of `X` there, but not
  that it is hyperbolic; it has no clause on stable manifolds; and it has
  no clause on a fixed function. Only its fixed-form version,
  `IsWeinsteinStructure.exists_isWeinsteinHomotopy_field_function_eq_nhds`,
  keeps the function when `f' = f` on `U`, so a local structure with
  another form and the same function is reached with the function fixed
  neither in the library nor in `design/stein-weinstein.md`. The
  fixed-form version, which `CriticalPoint.lean` also credits as the
  hyperbolic case of the proposition, likewise does not say that the zero
  stays hyperbolic and has no clause (iv). (The
  hypothesis that `p` is the only zero of `X` in `U` is implicit in the
  book: its (ii) at `t = 0` says so of `V_loc`.)
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: Proposition 12.12 and its proof.
- **Issue:** #16359.

### Cieliebak–Eliashberg's Proposition 12.14 with agreement near the critical point

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], §12.5, Proposition 12.14 (p. 265 of
  the authors' version).
- **Difference:** the book asks the local structure to coincide with
  `(ω, X, φ)` on the disc `Δ` and near `∂Δ`, and gives a homotopy that
  stays equal to `(ω, X, φ)` outside `V_loc` and on the whole region where
  the two structures agree. The library's
  `IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhdsSet_of_subset_stableSet`
  (`Handle/Homotopy/StableDisc.lean`) also asks them to agree on an open
  set `N` containing `p`, which the book does not; it keeps the homotopy
  fixed off a compact subset of `U`, near `ι '' sphere 0 1`, near `p` and
  near a given compact `L ⊆ N`, but not on the rest of the set where the
  two structures agree. The proof of Proposition 13.12 uses the
  proposition only after Corollary 12.13 has made the structure standard
  near `p`, so the extra hypothesis holds there. On the forms the library
  asks less than the book: equal pullbacks along the disc, and every form
  of the segment from `ω` to `ω_loc` nondegenerate at the points of `Δ`;
  both hold when the forms agree at the points of `Δ`. So it does without
  the isotropic neighbourhood theorem with which the book's proof begins,
  and without Lemma 12.8.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: Proposition 12.14 and its proof, and the
  proof of Proposition 13.12.
- **Issue:** #16359.

### Cieliebak–Eliashberg's Proposition 3.26 without clauses (b), (d), (e) and (f)

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], Proposition 3.26, used in
  the proof of Theorem 8.5.
- **Difference:** the proposition takes two $J$-convex functions $\varphi$,
  $\psi$ on a complex manifold whose values and differentials agree along
  a totally real submanifold $L$, a compact $K \subset L$ and a
  neighbourhood $U$ of $K$, and gives a $J$-convex $\vartheta$, equal to
  $\varphi$ outside $U$ and to $\psi$ near $K$, such that (b) $\vartheta$
  and $\varphi$ agree along $L$ with their differentials, (c)
  $\vartheta$ can be taken $C^1$-close to $\varphi$ with its modulus of
  $J$-convexity bounded below uniformly, and (d) if $\varphi$ and $\psi$
  are Morse with the conditions there on their stable and unstable spaces
  at the critical points on $K$, there is a vector field gradient-like
  for both, (e) if near $K$ in $L$ the gradient of $\psi$ for its own
  metric is a positive multiple of that of $\varphi$, then the gradient of
  $\vartheta$ is a positive multiple of that of $\varphi$ along $L$, and
  (f) if $r\partial_r\varphi \ge \varepsilon r^2$ and
  $r\partial_r\psi \ge \varepsilon r^2$ for the distance $r$ from $L$,
  then $\vartheta$ can be taken with
  $r\partial_r\vartheta \ge \varepsilon r^2/2$. `Manifold.IsSmoothEmbedding.exists_isManifoldStrictlyPlurisubharmonicAt_interpolate`
  (`Geometry/Manifold/Complex/JConvex/Interpolation.lean`) asks for less
  (the two functions strictly plurisubharmonic only at the points of
  `ι '' K`, their 1-jets equal only near `K`) and gives `θ` equal to `ψ`
  on `V`, to `φ` near each point off `W`, strictly plurisubharmonic on
  `W`, between `φ` and `ψ`, and without critical points in `W` when `φ`
  has none on `ι '' K`. It does not state (b), a lower bound on the
  modulus of convexity, (d), (e) or (f). Closeness to `φ` is not stated as such; for
  a small `U` it follows from `θ` lying between `φ` and `ψ`, which have the
  same 1-jet along `ι`, and from the bound on the differential that
  `exists_isManifoldStrictlyPlurisubharmonicAt_interpolate_norm_fderiv_comp_sub_le`
  adds. The design needs only these conclusions.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: the statement of Proposition 3.26.
- **Issue:** #16188.

### Cieliebak–Eliashberg's Proposition 3.38 without its bounds

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], Proposition 3.38.
- **Difference:** for a compact $J$-convex hypersurface $\Sigma$ in
  $\mathbb{C}^n$, possibly with boundary, the proposition gives a $J$-convex
  function $\phi$ near $\Sigma$ with $\Sigma = \{\phi = 0\}$ and, along
  $\Sigma$, $|\nabla\phi| = 1$ and lower and upper bounds on the moduli of
  $J$-convexity of $\phi$ in terms of those of $\Sigma$.
  `exists_isManifoldStrictlyPlurisubharmonicAt_exp_comp_symm_of_isCompact`
  (`Geometry/Manifold/Complex/JConvex/Hypersurface.lean`), which its file
  credits to this proposition, takes a function `ℓ` read through a partial
  diffeomorphism `Φ` whose zero level has positive Levi form on its
  complex tangencies at the points of a compact `H`, and gives `A > 0` and
  `τ > 0` with `exp (A ℓ) ∘ Φ⁻¹` strictly plurisubharmonic at `Φ p` for
  `p ∈ H` with `|ℓ p| ≤ τ`. It has the qualitative part only: no
  normalization of the gradient and none of the bounds on the moduli, and
  the design states no quantitative form of it.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: the statement of Proposition 3.38.
- **Issue:** #16188.

### Cieliebak–Eliashberg's Proposition 4.27 smooth in the parameter only on its low leaves

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], §4.6, Proposition 4.27.
- **Difference:** the proposition gives a piecewise smooth family of
  increasing $i$-convex shapes $\varphi_\lambda$ on $[\delta,\infty)$,
  $\lambda \in [-8\delta, 1]$, with the bottom member
  $\sqrt{64r^2 - 64\delta^2}$, the standard members from $r \ge \gamma$
  on, a vertical tangent at $\delta$, and $1 < \varphi_1(\delta) < 1 +
  \gamma$. `exists_convexShapeFamily_surround`
  (`Geometry/Manifold/Complex/JConvex/Surround/SurroundFamily.lean`) has
  these four clauses. On the regularity in the parameter it states joint
  continuity of every `r`-derivative on `[-8 δ, 1] × (δ, ∞)`, and joint
  smoothness only near `[-8 δ, ℓ₃] × (δ, ∞)` for some `ℓ₃ < 0`; for the
  other leaves it does not state that the family is piecewise smooth in
  `ℓ`. It adds clauses that the book does not have: a lower bound on the
  slope of the low leaves, the Struwe slope on `(δ, 3 δ]`, and that every
  leaf lies below the top one. The two statements are not comparable. The
  theorem is not on the route of `IsJOrthogonallyAttached.exists_surround`.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: the statement of Proposition 4.27.
- **Issue:** #16188.

### Cieliebak–Eliashberg's Proposition 5.55 only along the core of the model handle

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], Proposition 5.55, used in
  the proof of Theorem 8.5.
- **Difference:** the proposition takes complex manifolds $V$ of dimension
  $n$ and $\tilde V$, Stein, a totally real submanifold $L \subset V$ of
  dimension $n$ and any smooth map $f\colon L \to \tilde V$, and gives for
  each $k$ an extension $F$ of $f$ to a neighbourhood of $L$ whose
  $\bar\partial F$ vanishes along $L$ with its $k$-jet; when the
  dimensions agree and $f$ is a diffeomorphism onto a totally real
  submanifold, $F$ is a diffeomorphism near $L$ and the two complex
  structures agree along the image with their $k$-jets.
  `exists_modelChart`
  (`Geometry/Manifold/Complex/JConvex/Surround/Chart.lean`) takes for $V$
  the model space `ℂᵏ × ℂᵐ` and for $L$ its core `ℝᵏ × 0`, of dimension
  `k`, which is half the dimension only when `m = 0`; it takes a smooth
  map `ι` of the core into a complex manifold `M` of the same dimension,
  not necessarily Stein, together with complex-linear isomorphisms `A x`
  along it extending `dι`, and gives a partial diffeomorphism `Φ` with
  `Φ ∘ modelDisc k m = ι`, `dΦ = A x` on the core, and `∂̄` of its chart
  readings bounded by `C √t ^ N`, with its derivative bounded by
  `C √t ^ (N - 1)`, near each point of the core. It does not treat a
  general totally real submanifold, nor maps that are not diffeomorphisms
  onto their image. The two statements are not comparable.
  `design/stein-weinstein.md` (issue 14d13) describes the proposition as
  one for a totally real disc in an almost complex manifold; the book
  states it for complex manifolds.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: the statement of Proposition 5.55, and
  its use in the proof of Theorem 8.5.
- **Issue:** #16188.

### Cieliebak–Eliashberg's Proposition 9.19 and §11.4 inside one Weinstein manifold

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], §9.4, Proposition 9.19 (p. 198 of
  the authors' version), Definition 11.10 (Weinstein cobordisms) and the
  reading of Lemma 11.13 in §11.4 (p. 244) as a handle decomposition.
- **Difference:** the book's Weinstein cobordisms are compact manifolds
  with boundary; Proposition 9.19 gives, in a flow box, a diffeotopy that
  preserves the trajectories, is the identity near the boundary and near
  the skeleton, and pushes a regular sublevel into a given neighbourhood of
  the lower boundary and the skeleton; and §11.4 reads regular sublevels as
  a handle decomposition, with no numbered statement. The library's
  `IsWeinsteinCobordism` (`Handle/Cobordism.lean`) is the region between
  two regular levels of a Weinstein structure on a boundaryless manifold,
  so it covers only the cobordisms cut out of a Weinstein manifold: in
  positive dimension, only those whose lower boundary bounds a Weinstein
  domain. The attachment theorem,
  `IsWeinsteinCobordism.exists_diffeomorph_image_sublevel_eq`
  (`Handle/Attachment.lean`), moves along the orbits, by a diffeomorphism
  of the whole manifold that fixes `{f ≤ a}` and the stable sets pointwise
  and carries any sublevel `{g ≤ 0}` around the lower domain and the stable
  sets onto `{f ≤ b}`. It fixes the stable
  sets pointwise, where Proposition 9.19 fixes a neighbourhood of the
  skeleton, so it is not comparable with that proposition. No handle is
  glued to a domain, and no framing is taken; the converse of
  *Passage between Stein and Weinstein structures* builds no new manifold.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: Proposition 9.19, Definition 11.10,
  Lemma 11.13 and the discussion after it.
- **Issue:** #16359.

### Cieliebak–Eliashberg's Proposition 9.23 (a) only for Weinstein structures and Lyapunov functions

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], §9.5, Proposition 9.23 (p. 200 of
  the authors' version).
- **Difference:** part (a) of the book's proposition holds for any vector
  field `X` with a hyperbolic or embryonic zero `p` and for weak Lyapunov
  functions: those whose critical points are the zeros of `X` and that
  increase along `X` elsewhere. The library's
  `IsWeinsteinStructure.exists_isWeinsteinHomotopy_function_eq_nhds`
  (`Handle/Homotopy/Function.lean`) takes the field of a Weinstein
  structure and a critical point of its function, and asks `X` to be
  gradient-like, in the sense of (9.9), for the new function near `p`; it
  gives a homotopy of functions for which `X` is gradient-like. So a weak
  Lyapunov function is neither taken nor produced, and other fields are
  not covered. Part (b), for families through a birth or death point, is
  neither in the library nor in `design/stein-weinstein.md`.
  `IsWeinsteinStructure.exists_isWeinsteinHomotopy_function_eq_nhdsSet`,
  the version along a disc, follows the book's proof of part (a) and is
  not a numbered result of the book.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: §9.3, the definitions of (weak) Lyapunov
  functions, and Proposition 9.23 with its proof.
- **Issue:** #16359.

### Constants of the quadratic shape under an explicit bound on γ

- **Kind:** `difference`.
- **Where:** K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*,
  §4.5, Remark 4.20.
- **Difference:** the proof of Lemma 4.19 chooses `c ∈ (1, a)` and
  `b ∈ (0, 1)` with `2b²(a + c)² < (a - c)³` and `4b < γ(a - c)`, so that by
  Lemma 4.18 (c) the quadratic shape `1 + b r + c r²/2` meets `√(1 + a r²)`
  before `4b/(a - c) < γ`. The remark offers `c = (1 + a)/2` and
  `b = γ(a - 1)/16` for `γ` small enough, without a bound. For these,
  `4b < γ(a - c)` always holds, `b < 1` holds exactly when `γ(a - 1) < 16`,
  and the cubic one exactly when `γ²(3a + 1)² < 64(a - 1)`; so a bound is
  needed: for `a = 100` and `γ = 1/2`, `b ≈ 3.09 > 1` and
  `2b²(a + c)² ≈ 4.3·10⁵ > (a - c)³ ≈ 1.2·10⁵`. The library does not check
  these conditions. It uses another sufficient condition, that the quadratic
  shape is below `√(1 + a r²)` at `r = γ` (the hypothesis of
  `exists_isConvexShapeAt_eq_linear_eq_sqrt_of_quadratic_lt` with `r₀ = γ`),
  which `quadratic_lt_sqrt_of_mul_sq_le` proves for the remark's constants
  under `γ (a + 1)² ≤ a - 1`; this bound also implies both of the source's
  conditions above, and gives `b < 1/16`.
  `exists_isConvexShapeAt_eq_linear_eq_sqrt` applies it to
  `min γ ((a - 1)/(a + 1)²)` (all three in
  `Geometry/Manifold/Complex/JConvex/Surround/SpecialShape.lean`). The
  library's own condition needs its bound as well: for `a = 100` and
  `γ = 1/2` the quadratic shape at `γ` is about `8.86` while
  `√(1 + a γ²)` is about `5.10`, as the `example` next to
  `quadratic_lt_sqrt_of_mul_sq_le` checks. Lemma 4.19 is unaffected, since a
  smaller `γ` gives a stronger conclusion.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: Remark 4.20 and the proof of Lemma 4.19.
- **Issue:** #6628.

### Corollary 4.4 and clause (iv) of Theorems 4.1 and 4.2 fail far out

- **Kind:** `error`.
- **Where:** K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and
  Back*, §4.1: Theorem 4.1 (iv), Theorem 4.2 (iv) and Corollary 4.4, and
  §4.7: Propositions 4.33 and 4.34, from which the book proves clause (iv)
  of both theorems. In each, `J` is any complex structure on `ℂⁿ` with
  `‖J - i‖_{C²} ≤ c(a, n) γ¹²`, the bound (4.1), and the sets on which
  `J`-convexity is claimed are not bounded.
- **Error:** in Theorem 4.1, `Σ` agrees with the level `{a r² - R² = -1}`
  wherever `r ≥ γ`; in Theorem 4.2, `Ψ = a r² - R²` on `Ω_ext ∩ {r ≥ γ}`;
  in Corollary 4.4, `Ψ₀ = a r² - R²` on all of `ℂⁿ`. Each is claimed
  `J`-convex for every `J` with (4.1), and (4.1) bounds `J - i` uniformly,
  while the normalized Levi form of the levels of `Q = a r² - R²` decays
  like `1 / r` far out. A counterexample, for `n = k = 2`, so that
  `r = |x|`, `R = |y|` and `Q = a |x|² - |y|²`: let `χ` be a real smooth
  function with compact support on `ℂ`, equal to `1` near `0`, let
  `0 < η ≤ 1`, and let `F (z₁, z₂) = (z₁ + i η χ(z₂) |z₂|², z₂)` and
  `J = F_* i`.
  - `F` is a diffeomorphism, with inverse
    `(z₁, z₂) ↦ (z₁ - i η χ(z₂) |z₂|², z₂)`, so `J` is an integrable complex
    structure. Write `F = id + η G`; then `A = DG` depends on `z₂` only, has
    image in the `z₁`-line and vanishes on it, so `A² = 0` and
    `J = (1 + η A) i (1 - η A) = i + η (A i - i A) - η² A i A`. The
    derivatives of `A` up to order two are bounded, since `χ |z₂|²` has
    compact support, so `‖J - i‖_{C²} ≤ C η` on all of `ℂ²`, with `C`
    depending on `χ` only. Taking `η ≤ c(a, 2) γ¹² / C` gives (4.1).
  - `J`-convexity of `Q` or of its levels near a point is `i`-convexity of
    `Q ∘ F` or of its levels near the preimage. At `p = (T + i Y, 0)` one
    has `F p = p` and `DF_p = id`, and near `p`,
    `Q ∘ F = a (x₁² + x₂²) - (y₁ + η χ(z₂) |z₂|²)² - y₂²`, whose
    differential at `p` is `2 a T dx₁ - 2 Y dy₁`. So the complex tangency of
    the level through `p` is the `z₂`-line, and on it the Levi form
    `∂_{z₂} ∂_{z̄₂} (Q ∘ F) (p)` is `(a - 1)/2 - 2 η Y`. Equivalently, along
    the `J`-holomorphic disc `w ↦ F (T + i Y, w)`, which is tangent to the
    level at `w = 0`, `Q = Q p + a (Re w)² - (Im w)² - 2 η Y |w|² - η² |w|⁴`
    near `w = 0`.
  - Theorem 4.1 (iv): take `Y = √(1 + a T²)`, so `Q p = -1`, and `T > γ`,
    so that `Σ = {Q = -1}` near `p`, cooriented by `∇Q` as by `∇Ψ`. For
    `T` large, `2 η Y > (a - 1)/2`, and `Σ` is not `J`-convex at `p`.
  - Theorem 4.2 (iv): take `Y = √a T` and `T > γ`. Then `Q p = 0 > -1`, so
    `p` is inside `Ω_ext` and `Ψ = Q` near `p`, and for `T` large the Levi
    form above is negative, so `Ψ` is not `J`-convex at `p`.
  - Corollary 4.4: the same point shows that `Ψ₀ = Q` is not `J`-convex.
  - Proposition 4.33: its shape is `S r = √(1 + a r²)` for `r ≥ γ`, so its
    hypersurface `{R = φ(r)}` is the level `{Q = -1}` there, as `Σ` in
    Theorem 4.1, and the point chosen for Theorem 4.1 (iv) shows that it is
    not `J`-convex.
  - Proposition 4.34: here `a = 64`, and each shape `φ_τ` of the family of
    Proposition 4.27 is `S_τ r = √(64 r² + τ²)` for `τ ≥ 0` and
    `√(64 r² - τ²)` for `τ < 0` where `r ≥ γ` (Proposition 4.27 (b), with
    Lemma 4.26 (c)). So each hypersurface `{R = φ_τ(r)}` is a level
    `{64 r² - R² = v}` there, with `v = ∓τ²`. At `p = (T + i Y, 0)` with
    `Y = √(64 T² - v)` and `T > γ`, the Levi form above is
    `63/2 - 2 η Y` in the coorientation by `∇Q`, in which the level is
    `i`-convex for `J = i`, and it is negative for `T` large. So no level
    of the family is `J`-convex for all `J` with (4.1).

  For every `γ` and every positive `c(a, n)` some `η` gives (4.1), so no
  choice of the constant saves the five statements. The counterexample was
  proposed in #16139, after point 6 of the comment of 2 December on
  #13164; each step above was checked here against the source's
  statements. Nothing is claimed for bounded sets.
- **Fix:** the library claims `J`-convexity only on a bounded handle, for
  one `γ`. `exists_isLeviPosLevelMarginAt_bentHandleLevel`
  (`Geometry/Manifold/Complex/JConvex/Surround/BentHandleLeaf.lean`) gives
  the margin `c γ⁶` of the leaf where `t ≤ γ²` and `s ≤ (1 + γ)²`, with
  `(s, t) = shape p` the library's squared radii, and
  `exists_modelSurround_comp_modelChart_symm`
  (`Geometry/Manifold/Complex/JConvex/Surround/ModelMargin.lean`) carries
  it through a chart that is holomorphic to some order along the core, and
  claims strict plurisubharmonicity only at points of that handle. Through
  it, `IsJOrthogonallyAttached.exists_surround` and
  `IsJOrthogonallyAttached.exists_surround_critical`
  (`Geometry/Manifold/Complex/JConvex/Surround/Basic.lean`) use none of the
  five statements, nor the bound (4.1).
- **Compared with:** [CieliebakEliashberg2012] itself, in the
  authors' preprint deposited in the Augsburg OPUS repository
  (urn:nbn:de:bvb:384-opus4-372881) and archived at
  https://d-nb.info/1245792601/34; the
  bullets on Propositions 4.33 and 4.34 with the authors' version that
  `references.bib` links (page 81 for Lemma 4.26, 84 for Proposition 4.27,
  89–90 for Propositions 4.33 and 4.34, which are also the pages of the
  deposited preprint).
- **Issue:** #16145, #16262.

### Dieudonné's implicit function theorem over a topological parameter, without the derivative

- **Kind:** `difference`.
- **Where:** [Dieudonne1960], Chapter X, (10.2.1), the implicit function
  theorem.
- **Difference:** Dieudonné takes Banach spaces $E$, $F$, $G$ and a
  continuously differentiable $f$ on an open subset of $E\times F$ with
  values in $G$, vanishing at $(x_0,y_0)$, with $D_2f(x_0,y_0)$ a linear
  homeomorphism of $F$ onto $G$. He gets an open neighbourhood $U_0$ of
  $x_0$ such that on every connected open neighbourhood $U\subseteq U_0$ of
  $x_0$ there is exactly one continuous solution $u$ with $u(x_0)=y_0$, and
  this $u$ is continuously differentiable, with derivative
  $-(D_2f)^{-1}\circ D_1f$ along the graph.
  `SymplecticGeometry.exists_continuousOn_zero_continuation`
  (`Analysis/Calculus/ImplicitFunction/TopologicalParameter.lean`) lets the
  parameter range over any topological space, asks only for a derivative in
  the unknown, continuous at the base point, and for continuity in the
  parameter, and takes $G$ normed. It gives a solution that is continuous
  on an open neighbourhood $V$ inside any given neighbourhood of the base
  point, and the only zero of each slice in a small closed ball. It says
  nothing of the derivative of the solution, which has no meaning without a
  normed space of parameters, nor of uniqueness among continuous solutions
  on connected neighbourhoods. So neither statement contains the other. The
  continuation to manifolds that the theorem is for (#20671) needs only
  continuity and uniqueness in a ball.
- **Compared with:** what is generally known of the implicit function
  theorem in Banach spaces, which #20670 cites as standard, naming
  Dieudonné's Chapter X. [Dieudonne1960] was not read in a copy that counts
  (`AGENTS.md`). The account of (10.2.1) above, its number and the
  uniqueness on every connected open neighbourhood inside $U_0$ included,
  was first written from a scan of a later printing of a work still in
  copyright, whatever the page that hosts it says, so that copy does not
  count; the account has not been checked against a copy that counts.
- **Issue:** #20670.

### Lee's implicit function theorem for a transverse intersection point, over a topological parameter

- **Kind:** `difference`.
- **Where:** [Lee2013], Theorem C.40, the implicit function theorem, as
  [Pardon2016], §9.2, uses it to follow the intersection points of a map
  with a submanifold.
- **Difference:** Lee's theorem is for a smooth map on an open subset of
  $\mathbb{R}^n\times\mathbb{R}^k$ whose derivative in the second factor is
  invertible at a point: near that point, the level set through it is the
  graph of a smooth function of the first variable. Applied to a smooth
  family of maps meeting a submanifold transversely, with complementary
  dimensions, it makes the intersection point a smooth function of the
  parameter, and near the base point the intersection points are exactly
  those of this function. `SymplecticGeometry.exists_continuousOn_mem_range_continuation`
  (`Geometry/Manifold/Transversality/IntersectionContinuation.lean`) lets
  the parameter range over any topological space, asks of the family only
  continuity at the base point and in the parameter nearby, differentiable
  slices near the base point, and slice differentials continuous at it in
  tangent coordinates, and asks of the submanifold only an inducing map that
  is $C^1$ at the base point. It gives an intersection point that is
  continuous in the parameter on an open neighbourhood inside any given one,
  and unique in a fixed neighbourhood of the base point. It says nothing of
  smoothness of the solution, which has no meaning when the parameter has
  no smooth structure. Inside the neighbourhood $V\times W$ of the base
  point, the intersection points are still exactly the graph of the
  solution over $V$, as in Lee's theorem, but $W$ is only a neighbourhood
  of the base point and need not be open. So neither statement contains
  the other: Lee's gives a smooth solution over a smooth parameter, this
  one a continuous solution over a topological parameter. The
  later uses of the theorem (#20197, #17598) need only continuity and
  uniqueness, over parameter spaces that are not manifolds. Its form for a
  manifold of parameters and a family that is jointly $C^n$, $n\ge1$, at the
  base point, `SymplecticGeometry.exists_continuousOn_mem_range_continuation_of_contMDiffAt`
  (same file), also gives only a continuous solution. For a family that is
  jointly $C^n$, $n\ge1$, near the base point, a map $\iota$ that is $C^n$
  near its base point, and a base parameter that is an interior point of a
  manifold whose model space is complete,
  `SymplecticGeometry.exists_contMDiffOn_mem_range_continuation` (same file)
  gives a solution of class $C^n$ on the open neighbourhood, with the same
  uniqueness, as Lee's theorem does. The derivative formula is proved in the
  same file, `SymplecticGeometry.mfderiv_apply_mfderiv_add_mfderiv_mem_range`
  and `SymplecticGeometry.mfderiv_eq_neg_equivQuotientOfCodisjointRange_symm`,
  for a solution that is assumed differentiable at the base point, which the
  smooth form above gives; the first form also asks the submanifold's map to
  be an immersion at the base point in the sense of differentials
  (`IsDiffImmersionAt`: its differential there has a continuous linear left
  inverse), which transversality and the dimension count give in the second
  form. `SymplecticGeometry.exists_contMDiffOn_mem_range_continuation_mfderiv`
  (same file) gives the $C^n$ solution together with both forms of its
  derivative at the base point.
- **Compared with:** for the implicit function theorem in Banach spaces,
  what is generally known of it; [Dieudonne1960] was not read in a copy
  that counts, and the entry above says where its account of it came
  from. Issues #20729 and #20741 only cite [Lee2013], Theorem C.40, and
  [Pardon2016], §9.2, without describing them; the description of Lee's
  theorem and of its use by Pardon above is from general knowledge. No
  copy of [Lee2013] or of [Pardon2016] was read for this entry.
- **Issue:** #20741; the form for smooth families, #20730; the smooth
  solution, #20945; the derivative formula, #20946; the two together,
  #20659.

### Milnor's cellular boundary as the integral Morse boundary, up to a sign in each degree

- **Kind:** `difference`.
- **Where:** [Milnor1965], §7 (the boundary of the chain complex of the
  sublevels of a Morse function, computed as intersection numbers of the
  attaching sphere of one critical point with the belt sphere of the
  next); [BanyagaHurtubise2004], the comparison of the Morse complex with
  the cellular complex.
- **Difference:** the sources identify the boundary of the cellular
  complex of the sublevels with an intersection count of attaching and
  belt spheres. The library's
  `TauCeti.MorseOrientation.conj_singularHomologyδ_eq_neg_one_pow_smul_signedMorseBoundaryAt`
  and its self-indexing case
  (`Geometry/Manifold/Morse/SublevelBoundary/MorseBoundary.lean`) fix the
  cell orientations through `TauCeti.diskFundamentalClass` and the data
  `𝔬`, count the trajectories from $p$ to $q$ with Tau Ceti's signs, and
  find that the connecting map from degree $m + 1$ to degree $m$ is
  $(-1)^m$ times `TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryAt`.
  The sign depends only on the degree:
  `TauCeti.IsAdaptedPseudoGradient.neg_one_pow_smul_signedMorseBoundaryAt`
  (`Geometry/Manifold/Morse/Boundary/GradedIntegral.lean`)
  turns it into the boundary for the orientations reversed at the critical
  points of index $2$ or $3$ modulo $4$, so the homology is the same. The
  theorem also asks that all critical points of index $m$, and of index
  $m + 1$, lie on the single critical level of their band. Whether the
  sources' conventions give the sign $+1$ or $(-1)^m$ was not checked.
- **Compared with:** the account of the sources in #17568 and #20097; the
  sources themselves were not read.
- **Issue:** #20097.

### Milnor's rearrangement theorem in a band of a closed manifold

- **Kind:** `difference`.
- **Where:** [Milnor1965], §4, Theorem 4.1 (rearrangement of two critical
  points of a Morse function on a triad).
- **Difference:** Milnor works on a triad $(W; V, V')$ with exactly two
  critical points $p$, $q$ whose trajectory sets are disjoint, and finds a
  Morse function $g$, equal to $f$ near $V \cup V'$, with any prescribed
  values $g(p)$, $g(q)$ in $(0, 1)$, for which the same field is
  gradient-like. The library's
  `TauCeti.IsAdaptedPseudoGradient.exists_contMDiff_eventuallyEq_add_const`
  and `exists_isAdaptedPseudoGradient_eventuallyEq_add_const`
  (`Geometry/Manifold/Morse/Rearrangement/Band.lean`) work instead in a
  band $f^{-1}[a, b]$ between two regular values of a Morse function on a
  compact manifold without boundary, with two sets $P$, $Q$ of critical
  points that no trajectory joins, shifting the values on $P$ by one
  constant $s$ and those on $Q$ by one constant $t$; the field is Tau
  Ceti's adapted pseudo-gradient rather than Milnor's gradient-like field.
  For one point in each set, any values in $(a, b)$ are reached, but a
  triad that is not a band of a closed manifold is not covered, so the two
  statements are not comparable.
- **Compared with:** the account of the source in #17558 and #17709; the
  source itself was not read (the free scan found could not be rendered).
- **Issue:** #17709.

### Milnor's self-indexing theorem on a closed manifold

- **Kind:** `difference`.
- **Where:** [Milnor1965], §4, Theorem 4.8 (a self-indexing Morse function
  with a given gradient-like field that satisfies the transversality
  condition).
- **Difference:** Milnor works on a triad $(W; V, V')$ and finds a
  self-indexing Morse function, with prescribed values on $V$ and $V'$,
  for which the given field is still gradient-like. The library's
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_isMorseSmale_apply_eq_manifoldMorseIndex`
  (`Geometry/Manifold/Morse/Rearrangement/SelfIndexing.lean`) is stated
  for a Morse function on a compact manifold without boundary, with Tau
  Ceti's Morse–Smale adapted pseudo-gradient in place of Milnor's
  gradient-like field; it also keeps the function equal to the old one
  plus a constant near each critical point. A triad with nonempty
  boundary is not covered, so the two statements are not comparable. The
  more general
  `TauCeti.IsAdaptedPseudoGradient.exists_isAdaptedPseudoGradient_apply_eq`
  reaches any critical values that strictly decrease along the
  trajectories.
- **Compared with:** the account of the source in #17543 and #17559; the
  source itself was not read.
- **Issue:** #17559.

### Pardon's Definition A.6.2 with the boundary map from the relative cone

- **Kind:** `difference`.
- **Where:** [Pardon2016], Appendix A.6, Definition A.6.2: the sequence
  $0\to\mathfrak o_{M\,\mathrm{rel}\,\partial}\to\mathfrak o_M\to
  i_*\mathfrak o_{\partial M}\to 0$ of orientation sheaves of a manifold
  with boundary, exact on stalks.
- **Difference:** Pardon takes the second map to be induced by the
  connecting map of the long exact sequence of the pair $(M,\partial M)$.
  The library's `SymplecticGeometry.orientationSheaf_shortExact`
  (`AlgebraicTopology/Singular/LocalHomology/Boundary/OrientationSheaf/Basic.lean`)
  proves the sequence short exact, as sheaves and so on every stalk, with
  `SymplecticGeometry.orientationSheafBoundaryMap` as the second map. That
  map is built from the mapping cone of the singular chains of $\partial M$
  into those of $M$, the chain-level form of the pair, as
  `design/virtual-fundamental-class.md` (*The boundary map
  `orientationSheafBoundaryMap`*) explains, because the groups
  $H_*(M,(M\setminus K)\cup\partial M)$ do not obviously form a K-sheaf
  without a collar. On germs the two maps agree:
  `SymplecticGeometry.orientationSheafBoundaryMap_germ_eq_of_singularHomologyδOfSubset`
  shows that for a triple $(M,P,Q)$ that meets a neighbourhood of a
  boundary point $z$ only in $\partial M$, and $Q$ there only away from
  $z$, a section whose germs at the interior points outside $P$ come from
  a class $\alpha\in H_{n+1}(M,P)$ is sent to a section whose germ at $z$
  is the image of any class of $H_n(\partial M,B')$ that the inclusion
  sends to the connecting image of $\alpha$ in $H_n(P,Q)$, with no sign.
  The triple $(M,(M\setminus K)\cup\partial M,M\setminus K)$, for $z$ in
  the interior of a compact $K$, and the pair $(M,\partial M)$ are such
  cases. What remains different is only the construction: the library
  does not show that the classes of
  $H_{n+1}(M,(M\setminus K)\cup\partial M)$ give all sections of
  $\mathfrak o_M$ near $K$, nor the excision
  $H_n(\partial M,\partial M\setminus K)\cong
  H_n((M\setminus K)\cup\partial M,M\setminus K)$, so it does not define
  the map through these groups; the agreement is stated through a
  class $\beta$ of $\partial M$ given with $\alpha$. The
  library's statement is for a Hausdorff space charted on a half-space
  $\{f\ge 0\}$ and any ring of coefficients.
- **Compared with:** [Pardon2016], arXiv 1309.2370v6, the LaTeX source of
  the e-print, Definition A.6.2.
- **Issue:** #17804, #20393.

### Pardon's Lemma 7.4.7 only in the top degree, for complexes bounded above

- **Kind:** `difference`.
- **Where:** [Pardon2016], §7.4, Lemma 7.4.7 (homology of the colimit of a
  cofibrant module complex over a finite downward closed set of strata),
  which the lifting lemmas of `design/flow-category-diagrams.md` for
  `Cofibrant/Basic.lean` take from §7.4.
- **Difference:** Pardon's lemma is over $\mathbb Z$ and takes a cofibrant
  module complex whose homology vanishes below degree $0$. For every finite
  downward closed set of strata at a triple, it shows that the direct sum
  of the $H_i$ of the strata maps onto $H_i$ of their colimit for each
  $i\le 0$, and that both vanish for $i<0$; §7.5 uses the vanishing. The
  library's `SymplecticGeometry.FlowModule.iSup_range_homologyMap_ι_boundaryColimit`
  (`AlgebraicTopology/FlowCategory/Cofibrant/Basic.lean`), over any commutative
  ring and in cochain degrees where Pardon's $H_0$ is degree `n`, assumes
  instead that the complexes along the boundary strata are zero above `n`
  (`IsStrictlyLE n`), with no cofibrancy, and concludes only that their
  homology in degree `n` spans that of the colimit over all the boundary
  strata. The hypotheses are not comparable: Pardon bounds the homology, the
  library the complexes. The library has neither the other downward closed
  sets of strata, nor the degrees below Pardon's $H_0$, nor the vanishing.
  The bound on the complexes makes homology in degree `n` the cokernel of
  the last differential, which commutes with colimits, so no induction over
  the strata is needed.
- **Compared with:** [Pardon2016], arXiv 1309.2370v6, Lemma 7.4.7.
- **Issue:** #19982.

### Pardon's Lemma 8.1.4 through the transfer and duality in the top degree

- **Kind:** `difference`.
- **Where:** [Pardon2016], §8.1, Lemma 8.1.4 (equivariant local homology
  of an $S^1$-manifold at an orbit), which the docstrings of
  `SymplecticGeometry.circleChains_localHomology_orbit` and
  `SymplecticGeometry.circleChainsOrbitIsoCechCohomology`
  (`Topology/ImplicitAtlas/Circle/Orbit.lean`) credit.
- **Difference:** for a $d$-manifold $M$, almost free near $p$, with
  $\#(S^1)_p$ a unit of $R$, Pardon shows that
  $H^{S^1}_\bullet(M, M\setminus S^1p)$ vanishes outside degree $d-1$ and
  gives a canonical isomorphism from it in degree $d-1$ onto
  $H^1(S^1p;\mathfrak o_M)$. His proof splits the Gysin sequence and goes
  through $\pi_*: H_{d-1}(M, M\setminus S^1p)\to H^{S^1}_{d-1}$, using that
  both $\pi_*$ and $\pi^!: H^{S^1}_{d-1}\to H_d$ are isomorphisms there.
  The library asks only that the stabilizer of $p$ be finite. It proves
  the vanishing, and that the transfer `circleChains.transfer` ($\pi^!$) is
  an isomorphism onto $H_{j+1}(M, M\setminus O;R)$ for $j+2\ne d$
  (`circleChains_localHomology_orbit`). In degree $d-1$ its isomorphism
  `circleChainsOrbitIsoCechCohomology` goes onto the Čech group
  $\check H^0$ of `onePointOrientationSheaf E O R` on `OnePoint O`, through
  the transfer onto $H_d(M, M\setminus O;R)$ and duality in degree $d$
  (`localHomologyIsoCompactCoverCechCohomology_of_boundaryless_cechCohomology`).
  The two targets are isomorphic, but the maps differ: the library does not
  state that $\pi_*$ is an isomorphism in degree $d-1$, and has no form
  with $H^1$ of the orbit. The route through $\pi^!$ and $\check H^0$ is
  the one that `design/circle-implicit-atlases.md` (§`Circle/Orbit.lean`)
  names.
- **Compared with:** [Pardon2016], the LaTeX source of the arXiv e-print
  1309.2370v6, Lemma 8.1.4.
- **Issue:** #20784.

### Pardon's Lemma 8.7.10: the transfer through a triangulation of the total cells

- **Kind:** `difference`.
- **Where:** [Pardon2016], §8.7.1, Lemma 8.7.10 (in the numbering of
  arXiv 1309.2370v6), its second assertion, on the transfer; the planned
  `CircleMFSet/Chains/HomologyTransfer.lean` of
  `design/circle-implicit-atlases.md` (step 9 of the route
  *`CircleMFSet.IsSaturated.homologyIso`*).
- **Difference:** besides the isomorphism with equivariant homology,
  Pardon's lemma says that the natural map from the equivariant chains of
  a saturated $S^1$-MF-set into the chains, one degree higher, of a
  saturated MF-set $\mathcal Y'$ receiving its total cells induces the
  Gysin map on homology, read through the isomorphism of Lemma 8.7.7 for
  $\mathcal Y'$. No sign is given. The design states the transfer of a
  saturated circle MF-set `Y` instead against the triangulation map of an
  ordered triangulation of `Y.toMFSet`, the MF-set of its total cells,
  which is not saturated, and with no saturated MF-set in between:
  composed with `circleChains.transfer` and read on $H_{n+1}(X;R)$
  through the identification of the homology of a shifted complex that
  has no sign, `CircleMFSet.IsSaturated.homologyIso` is $(-1)^n$ times
  `CircleMFSet.transfer` for one generator of the orientation module of
  the model circle, followed by that triangulation map. The factor
  $(-1)^n$ comes from Mathlib's sign convention for mapping cones, which
  `circleChains` uses. Pardon's form would also need a morphism from
  `Y.toMFSet` into a saturated MF-set and a proof that
  `MFSet.IsSaturated.homologyIsoSingular` agrees on homology with the
  triangulation map along it; the design states neither.
- **Compared with:** [Pardon2016], arXiv 1309.2370v6 (its PDF), Lemma
  8.7.10.
- **Issue:** #29294.

### Rescaling in Lemma 12.1 (i) and Corollary 12.3 (i) only by factors that do not decrease

- **Kind:** `difference`.
- **Where:** [CieliebakEliashberg2012], §12.1, Lemma 12.1 (i), Remark
  12.2 (a) and Corollary 12.3 (i); the library uses the rescaling in its
  route to *Passage between Stein and Weinstein structures* in
  `atlas/constructing-symplectic-manifolds.md`, which no milestone states.
- **Difference:** for a Weinstein cobordism with Liouville form
  $\lambda$ and field $X$, Lemma 12.1 (i) says that $f\lambda$ defines a
  Weinstein structure with the same function exactly when $f > 0$ and
  $f + df(X) > 0$, with Liouville field $(f/(f + df(X)))X$; by Remark
  12.2 (a) the same holds on a Weinstein manifold when the new field is
  also complete, which is automatic when $df(X) \ge 0$. Corollary 12.3
  (i) joins $\lambda$ to $f\lambda$ by the forms $(1 - t + tf)\lambda$
  under the same condition. In `Geometry/Symplectic/Weinstein/Rescale.lean`,
  `IsWeinsteinStructure.rescale`,
  `isWeinsteinStructure_rescale_of_isCompleteVectorField` and the
  homotopy `IsWeinsteinStructure.isWeinsteinHomotopy_rescale` ask
  $dh(X) \ge 0$ of the factor $h > 0$ in place of $h + dh(X) > 0$, and
  give only the implication from the condition to a Weinstein structure;
  the converse is not stated. The library's route rescales only by
  factors that grow along the field, such as $\exp\circ f$, so it needs
  no more.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: Lemma 12.1, Remark 12.2 and Corollary
  12.3 with their proofs.
- **Issue:** #16361.

### Stability of transversality at one intersection point

- **Kind:** `difference`.
- **Where:** [GuilleminPollack1974], Chapter 1, §6, the stability theorem,
  for maps transverse to a closed submanifold.
- **Difference:** Guillemin and Pollack state that, for a compact source
  manifold, transversality to a closed submanifold of the target survives
  every smooth homotopy for small times. The library proves only a local
  form. `SymplecticGeometry.eventually_range_mfderiv_sup_range_eq_top`
  (`Geometry/Manifold/Transversality/Open.lean`) says
  that if the ranges of the differentials of `f (p₀, ·)` at `z₀` and of `ι`
  at `y₀` span the tangent space where `f (p₀, z₀) = ι y₀`, then they span at
  every nearby pair `((p, z), y)` with `f (p, z) = ι y`. It asks no
  compactness, a parameter that is only a topological space, slice
  differentials continuous at the base point in tangent coordinates, and a
  map `ι` that is $C^1$ at `y₀`, injective or not. Two corollaries,
  `SymplecticGeometry.eventually_range_mfderiv_sup_range_eq_top_of_continuousAt`
  in the same file and
  `SymplecticGeometry.exists_continuousOn_mem_range_transverse_continuation`
  (`Geometry/Manifold/Transversality/IntersectionContinuation.lean`), take
  `ι` inducing and give the spanning along a point that depends on the
  parameter continuously at `p₀`, among them the continued intersection
  point. The step from this
  local form to the global theorem, by a compactness argument over the
  source and the closedness of the submanifold, is not made. So neither
  statement contains the other. The issue (#20660) asks only for the local
  form.
- **Compared with:** #20660 cites [GuilleminPollack1974], Chapter 1, §6,
  without stating it; the description of that theorem above is from general
  knowledge. No copy of [GuilleminPollack1974] was read for this entry.
- **Issue:** #20660.

### The constant term of Q in the proof of Proposition 4.33

- **Kind:** `error`.
- **Where:** K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and
  Back*, §4.7, the first lines of the proof of Proposition 4.33, which list
  the four functions whose smoothed maximum is the shape of Proposition 4.21.
- **Error:** a misprint. The proof gives the quadratic function as
  `Q r = a + b r + c r²/2`, with the same `a > 1` as in `√(1 + a r²)`. The
  shape of Proposition 4.21 comes from Lemma 4.19, whose proof takes
  `Q r = 1 + b r + c r²/2`, the function `Q_λ = λ + b r + c r²/(2λ)` of
  §4.5 at `λ = 1`, and uses that `Q` meets `L r = 1 + d r` at
  `r_QL = 2 (d - b)/c` (Lemma 4.18 (a)). With constant term `a` this fails:
  at `r_QL`, `Q - L = a - 1 > 0`. With the choice `c = (a + 1)/2` of
  Remark 4.20 and `0 < b < d < 1`, the difference
  `Q - L = (a - 1) + (b - d) r + c r²/2` has discriminant
  `(d - b)² - (a² - 1) < 2 - a²`, so for `a ≥ √2` the two graphs do not
  meet at all. For instance, for `a = 2`, `Q - L > 0` for every `r`.
- **Fix:** read the constant term as `1`, as in the proof of Lemma 4.19,
  whose constants `b` and `c` Remark 4.20 fixes. Lemma 4.32 (b), which
  the proof applies to the `Q`-part, is stated for `Q_λ`, so the rest of
  the proof is unchanged (its bound for that part has its own entry, *The
  lower bound on the quadratic part in Lemma 4.32 (b)*). The library's
  quadratic piece, `isShapeLevelMarginAt_quadratic`
  (`Geometry/Manifold/Complex/JConvex/Surround/ConvexShape/SpecialMargin.lean`),
  is `ℓ + b r + c r²/(2 ℓ)`, which is the source's `Q_λ` at `λ = ℓ`, with
  constant term the scale `ℓ`. The profile `lineSqrtLeaf`
  (`Geometry/Manifold/Complex/JConvex/Surround/LineSqrtLeaf.lean`), from
  the line `1 + D r` to the standard shape, uses it at `ℓ = 1`. The
  library's form of Lemma 4.18 (a) is `quadratic_eq_linear_iff`
  (`Geometry/Manifold/Complex/JConvex/Surround/SpecialShape.lean`), for
  the line `ℓ + d r`.
- **Compared with:** the source itself, `CieliebakEliashberg2012`, in the
  authors' version that `references.bib` links (page 73 for `Q_λ`, 76–77
  for Lemma 4.19 and Remark 4.20, 89 for the proof of Proposition 4.33),
  and in the authors' preprint deposited in the
  Augsburg OPUS repository (urn:nbn:de:bvb:384-opus4-372881) and archived
  at https://d-nb.info/1245792601/34, which has the same text on those
  pages, under the same page numbers;
  noticed while working on #16146.
- **Issue:** #16231.

### The corner of the hypersurface in Theorem 4.2

- **Kind:** `error`.
- **Where:** K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and
  Back*, Theorem 4.2 (iii) and its proof in §4.6–4.7, for the hypersurface
  `Σ` of Theorem 4.1 built from the shape `χ` and the family of
  Proposition 4.27.
- **Error:** in the shape coordinates `R = |x|`, `r = (|y|² + |w|²)^{1/2}`,
  the hypersurface `Σ` is the graph `R = χ(r)` for `r ≥ δ` together with the
  segment `r = δ`, `R ≤ χ(δ)` of the cylinder. The graph meets the cylinder
  with a vertical tangent, so `r - δ` grows like `(R - χ(δ))²` on one side
  of the corner and is `0` on the other: `Σ` is `C^{1,1}` and not `C²`
  there, while (iii) asks for `Σ` to be a regular level of a smooth
  function. Each leaf of the family of Proposition 4.27 has the same
  corner, at its own height, and contains the part of the cylinder below
  it, so the leaves are not disjoint there and have no level function on
  the cylinder.
- **Fix:** `exists_modelHandle_exterior`
  (`Geometry/Manifold/Complex/JConvex/Surround/ModelHandle/Exterior.lean`) takes
  smooth disjoint leaves `r = ρ u R` from `exists_shapeFoliation_cylinder`,
  whose leaf `1` near the axis is a cylinder of radius `ρ 1 0 < δ`, and
  replaces `Σ` by `Σ''`: the leaf `1` up to a height `t₁ < γ²`, then the
  graph `s = G t + 1` of the interpolation `G` from `64 t` to `a t`.
  The leaf `1` itself cannot be used for `a ≠ 64`: from `t = γ²` on it is
  `s = 64 t + 1`, while the level `-1` of `a t - s` is `s = a t + 1`. In
  the proof of `exists_shapeFoliation_cylinder`, the leaf `1` is the
  smoothed top leaf of the family of `exists_convexShapeFamily_surround`
  (applied for a smaller `γ`), which is unchanged on a strip just below
  the radius where that family becomes standard and above it, and passes
  inside the corner of `Σ`. The statement exports only that the leaf `1`
  and the hypersurface of the statement's shape `χ` (the top leaf of a separate
  application of `exists_convexShapeFamily_surround`) are both the line
  `s = 64 t + 1` where `γ² ≤ t`.
- **Compared with:** [CieliebakEliashberg2012], in the authors' version at
  the `url` of `references.bib`: the statements of Theorem 4.1, Proposition
  4.21 and Proposition 4.27, and the proof of Theorem 4.1 (i)–(iii), which
  defines `Σ` as the graph together with the piece of the cylinder.
- **Issue:** #9005.

### The fibre metric in Lemma 12.8 (i) and (iii)

- **Kind:** `error`.
- **Where:** K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and
  Back*, §12.3, Lemma 12.8 (i) and (iii) and their proof (p. 259 and 260),
  for the lift `Ŷ = p ∂_p + z ∂_z / 2 + X_H`, `H = ⟨p, Y(q)⟩`, and
  `ρ = |p|² + |z|²`, the norm of `p` coming from a Riemannian metric on `L`
  that the book introduces before the lemma without tying it to `Y`.
- **Error:** the lemma assumes only that the eigenvalues of `DY` at the
  zeros of `Y` have real part `< 1`, and claims in (i) that
  `Ŷ · ρ ≥ ε ρ` near `K` for some `ε > 0`, and in (iii) that `Ŷ` is
  gradient-like for `ψ̂ = ψ + ρ` near `K` when `Y` is gradient-like for `ψ`.
  In coordinates the `p`-component of `Ŷ` is `(I - DY(q)ᵀ) p`. The proof
  passes from the eigenvalues of `I - DY(q)` having real part at least `ε`
  near `K` to `⟨p, (I - DY(q)) p⟩ ≥ ε |p|²` in normal coordinates at `q`.
  That step fails in two ways.
  1. *At a zero, for a metric not adapted to `Y`.* A lower bound on the real
     parts of the eigenvalues does not bound the quadratic form, which
     depends on the symmetric part. Take `L = ℝ²` with the Euclidean metric,
     `ℓ = 0` and `Y q = M q` with `M = [[1/2, 3], [0, 1/2]]`, whose only
     eigenvalue is `1/2`. At `q = 0` and `p = (1, 1)`,
     `⟨p, (I - Mᵀ) p⟩ = -2`, so `Ŷ · ρ = -4 s² = -2 ρ` at `(0, s p)` for
     every `s ≠ 0`, and (i) fails near `K = {0}`. With `ψ q = ⟨q, S q⟩`, `S`
     positive definite with `Mᵀ S + S M` positive definite, `Y` is
     gradient-like for `ψ`, while `Ŷ · ψ̂ = -4 s² < 0` at `(0, s p)`, where
     `Ŷ ≠ 0`, so (iii) fails too. This is the example of row 18e in
     `design/stein-weinstein.md`. It rules out reading the lemma for every
     Riemannian metric, the Euclidean one included, or for a metric fixed
     before `Y`.
  2. *Away from the zeros, for every metric.* The hypothesis concerns only
     the zeros of `Y`, but the proof uses the eigenvalue bound on all of a
     neighbourhood of `K`. Take `L = ℝ²`, `ℓ = 0`, `J` the rotation by a
     right angle and `Y q = (|q|² - 1) q + J q`. Its only zero is `0`, where
     `DY = J - I` has eigenvalues `-1 ± i`, so the hypothesis holds. The
     unit circle `K` is a periodic orbit of period `T = 2π`, and its
     multipliers are `1` and `exp ∫₀ᵀ div Y = e^{4π}`, since `div Y = 2` on
     the circle. For any metric, with `G(q)` its matrix on covectors, along
     the cotangent lift `p' = -DYᵀ p` of an orbit one has
     `Ŷ · ρ = 2 ρ + (d/dt) ρ`. If `Ŷ · ρ ≥ ε ρ` held near `K`, then
     `ρ(T) ≥ e^{(ε - 2) T} ρ(0)` along the lift of the circle. But the lift
     of the return map is `Φ(T)^{-T}`, which has the real eigenvalue
     `e^{-4π} = e^{-2T}`, and along its eigenvector
     `ρ(T) = e^{-4T} ρ(0)`. So no Riemannian metric on `L` gives (i) near
     this `K`. Here `Y` is gradient-like for no function, so (iii) is not
     affected.

  What the proof does justify is a metric adapted to `Y` at its zeros. At a
  zero `q₀` the eigenvalues of `I - DY(q₀)` have positive real part, so
  there is a scalar product `P` with `P(p, (I - DY(q₀)ᵀ) p) > 0` for
  `p ≠ 0`, a Lyapunov form of `I - DY(q₀)ᵀ`. For a metric equal to such a
  `P` at `q₀`, the book's computation gives the inequality of (i) on a
  neighbourhood of `q₀`. If `Y` is gradient-like for `ψ` and has finitely
  many zeros in `K`, (i) holds near all of `K` for the conformal metric
  `e^{C ψ} G₀`, where `G₀` is constant and Lyapunov as above near each
  zero, and `C` is large. Writing `S_G = 2 G + (d/dt) G` along the lift,
  one has `S_{e^{Cψ} G₀} = e^{C ψ} (C (Y · ψ) G₀ + S_{G₀})`. Here `Y · ψ ≥ 0`
  everywhere and `S_{G₀} > 0` near the zeros, while `Y · ψ` has a positive
  lower bound on the rest of `K`. This metric is not in the book. For (iii)
  the inequality of (i) is needed only near the zeros, since at a point of
  `L` where `Y ≠ 0` one has `Ŷ · ψ̂ = Y · ψ > 0` and that is an open
  condition. So (iii) holds for every metric that is Lyapunov in this sense
  at each zero of `Y` in `K`.
- **Fix:** on `ℝᵏ`, the library proves (iii), and the nullity and the
  stable dimension of (ii), but not (i). In place of the metric it uses a
  constant bilinear form `P`, under hypotheses that differ from result to
  result (`Geometry/Symplectic/Weinstein/Handle/Homotopy/IsotropicLift.lean`,
  row 18e of `design/stein-weinstein.md`).
  - For (iii), `exists_nhds_isGradientLike_isotropicLiftField` takes one
    symmetric `P` with `P(y, y - DY(x₀)ᵀ y) > 0` for `y ≠ 0` at every zero
    `x₀` of `Y` in `K`, and puts `P(y, y)` in place of `|p|²` in `ψ̂`.
    Without such a hypothesis the conclusion fails, as example 1 shows.
  - For (ii), the results concern one point `x` of the core, which need
    not be a zero of `Y`, with no `K`.
    `finrank_ker_fderiv_isotropicLiftField_modelDisc` takes any bilinear
    `P` with the positivity above at `x`, and
    `finrank_stableSubspace_fderiv_isotropicLiftField_modelDisc` takes a
    symmetric positive definite one.

  A symmetric positive definite `P` with that positivity at `x₀` exists
  exactly when every eigenvalue of `DY(x₀)` has real part `< 1`, the book's
  hypothesis there (Lyapunov's theorem). The "only if" needs the symmetry:
  for `k = 2`, `J` the rotation by a right angle, `DY(x₀) = I + J` and
  `P(u, v) = uᵀ(I - J)v`, one has `J y = y - DY(x₀)ᵀ y` and
  `P(y, y) = P(y, J y) = |y|²`, while the eigenvalues `1 ± i` of `DY(x₀)`
  have real part `1`. So at a single zero the hypotheses of both results for (ii) can be
  met wherever the book's hypothesis holds. The result for (iii) is not
  comparable with the corrected lemma. It says less, since a single `P`
  must serve at every zero in `K`, while a metric adapted to `Y` may change
  from zero to zero. It also says more, since it does not ask `P` to be
  positive: for `k = 1`, `DY(x₀) = 2` and `P = -1`, one has
  `P(y, y - 2 y) = y² > 0`, so it applies at a zero where the book's
  hypothesis fails. No result of the library uses the lift: row 18f does
  without it.
- **Compared with:** `CieliebakEliashberg2012`, read in both the authors'
  free version linked from `references.bib` and the authors' preprint
  deposited in the Augsburg OPUS repository (urn:nbn:de:bvb:384-opus4-372881)
  and archived at https://d-nb.info/1245792601/34, which agree here; the
  pages above are those of the deposited preprint.
- **Issue:** #16147.

### The local normal form needs forms of the same orientation

- **Kind:** `error`.
- **Where:** K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and
  Back*, Proposition 12.12 (hyperbolic case), in the form that issue 18d of
  `design/stein-weinstein.md` gave it.
- **Error:** that form asks, for any local structure `(ω', X', f')` near a
  nondegenerate critical point `p` with the same value and Morse index, for
  a Weinstein homotopy from `(ω, X, f)` ending at `(ω', X', f')` near `p`,
  with no condition relating `ω'` to `ω` at `p`. Along a Weinstein
  homotopy every `ω t` is nondegenerate at `p`, so the sign of `(ω t)ⁿ`
  relative to `ωⁿ` there, `2n` being the dimension, cannot change. On `ℝ²`
  take `ω = dx ∧ dy`, `X = ½ (x ∂ₓ + y ∂_y)`, `f = x² + y²` and `p = 0`:
  then `(-ω, X, f)` is a local structure with the same critical point,
  value and index (`L_X(-ω) = -ω`, and `X` is gradient-like for `f`), but
  `(-ω)¹ = -ω¹`, so no Weinstein homotopy from `(ω, X, f)` ends at it.
- **Fix:**
  `IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhds_of_isManifoldNondegenerateCriticalPoint`
  (`Geometry/Symplectic/Weinstein/Handle/Homotopy/CriticalPoint.lean`)
  assumes that the symplectic orientation of `ω'` at `p` is that of `ω`.
  This holds when `ω' = ω` near `p`, the case of Corollary 12.13
  (`IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_modelHandle_nhds`)
  and of `IsWeinsteinStructure.exists_isWeinsteinHomotopy_field_function_eq_nhds`.
  The counterexample is recorded in the theorem's docstring.
- **Compared with:** [CieliebakEliashberg2012] itself, in the authors'
  version at the `url` of `references.bib`: Proposition 12.12 (p. 264) and
  its proof. The book's statement has no orientation condition either: it
  asks of `ω_loc` only that it be symplectic near `p`, so the example above
  is also a counterexample to the book's hyperbolic case. The proof's first
  step, which moves `ω_loc` onto `ω` near `p` by Darboux's theorem and a
  diffeotopy, is where the condition is needed.
- **Issue:** #8720.

### The lower bound on the quadratic part in Lemma 4.32 (b)

- **Kind:** `error`.
- **Where:** K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and
  Back*, §4.7, Lemma 4.32 (b), and its use for the `Q`-part in the proof of
  Proposition 4.33.
- **Error:** the lemma states, for the family
  `Q_λ(r) = λ + b r + c r²/(2λ)` of §4.5 with `λ > 0`, `b > 0`, `c > 1`
  and `r > 0`, the bound "μ̄ ≥ min {1 - 1/c, b²/(1 - b²)}" on the
  normalized modulus of convexity. Its proof first reduces to `λ = 1`:
  `Q_λ(r) = λ Q_1(r/λ)`, so the hypersurface of `Q_λ` is the image of that
  of `Q_1` under `(r, R) ↦ (λ r, λ R)`, which preserves `μ̄`. It then only
  reaches `ε ≤ b²/(1 + b²)` in the last step, and the printed bound is
  false. The counterexample below is the case `λ = 1`, with
  `Q = Q_1 = 1 + b r + c r²/2`; by the same rescaling, the part of the
  hypersurface of `Q_λ` over `0 < r < λ δ` is the image of the part of
  that of `Q_1` over `0 < r < δ`, so the bound fails for every `λ > 0`
  with the same `b` and `c`. In the criterion of Proposition 4.30, take
  the point with `u = 0` and `s = r`: then `r L²_{ε,2}(Q)` is
  `(c - 1) r + (b + c r)³ - ε (b + c r)(1 + (b + c r)²)`, which tends to
  `b (b² - ε (1 + b²))` as `r → 0`. So the modulus near `r = 0` is at most
  `b²/(1 + b²)`. For `b = 1/2` and `c = 2` the printed bound is `1/3`, while
  every `ε > 1/5` fails for small `r`. The proof of Proposition 4.33 quotes
  the printed form for its `Q`-part, `(a - 1)² γ²/(16² - (a - 1)² γ²)`,
  which should have `+` in place of `-`. Both forms are of order `γ²`, so
  the conclusion of Proposition 4.33 is not affected.
- **Fix:** the library does not use the book's bound. The margin of the
  quadratic piece is `isShapeLevelMarginAt_quadratic`
  (`Geometry/Manifold/Complex/JConvex/Surround/ConvexShape/SpecialMargin.lean`),
  whose hypothesis `2 c ε b ≤ b³` asks `ε` of order `b²`; it is proved from
  `isShapeLevelMarginAt_shapeGraph_iff`. The leaf of the model handle that
  replaces the book's shape of Proposition 4.33 has the margin `γ²/13` at
  every point, by `isShapeLevelMarginAt_bentHandleLeaf`
  (`Geometry/Manifold/Complex/JConvex/Surround/BentHandleLeaf.lean`).
- **Compared with:** the source itself, `CieliebakEliashberg2012`, in the
  authors' version that `references.bib` links: the definition of `Q`
  in §4.5 (page 73), Lemma 4.32 (b) with the rescaling to `λ = 1` and the
  last step of its proof (pages 87–88), and the choice `b = γ (a - 1)/16` with the quoted bound
  in the proof of Proposition 4.33 (pages 89–90).
- **Issue:** #13244, #16242.

### The parameter of the family in Lemma 4.26 is not monotone

- **Kind:** `error`.
- **Where:** K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and
  Back*, §4.6, the proof of Lemma 4.26, where Steps 1–4 are joined into one
  homotopy of the shapes `ψ_{b,d,λ}`, which is then indexed by `λ`.
- **Error:** the proof takes `a = 64` and `c = 2`. Step 2 fixes
  `0 < λ* < γ/8`, and Step 3 ends at `(b, d, λ) = (1, 2, λ*)`. Step 4
  follows the curve `b_d + b_d³ = d`, `λ_d = γ (a - d²)/(2 d)` for
  `d ∈ [2, 8]`, which at `d = 2` starts at `λ₂ = γ · 60/4 = 15 γ`, not at
  `λ*`; the proof itself notes `λ₂ > λ*` and that `ψ_{1,2,λ}` is
  `i`-convex for `λ ∈ [λ*, λ₂]`. So the joined path has to raise `λ` from
  `λ* < γ/8` to `15 γ` at `(b, d) = (1, 2)` before Step 4 lowers it to
  `0`. The summary of the proof instead goes from `(1, 2, λ*)` straight to
  `(b₈, 8, 0)` and says that `λ` never increases along the homotopy; a
  path from `(1, 2, λ*)` on which `λ` falls while `d` rises leaves the
  curve of Step 4, where no `i`-convexity is argued. With `λ` rising and
  then falling, each value in `(λ*, 15 γ)` below `1` is taken more than
  once, so the perturbation to a path on which `λ` strictly decreases, and
  the indexing of the family by `λ ∈ [0, 1]`, do not follow as written.
  The statement of Lemma 4.26 is not shown false here.
- **Fix:** the library does not use the proof. The route of #13161 to
  `IsJOrthogonallyAttached.exists_surround` and
  `IsJOrthogonallyAttached.exists_surround_critical`
  (`Geometry/Manifold/Complex/JConvex/Surround/Basic.lean`) uses one leaf,
  `bentHandleLeaf` with its margin `isShapeLevelMarginAt_bentHandleLeaf`
  (`Geometry/Manifold/Complex/JConvex/Surround/BentHandleLeaf.lean`), and
  no family of shapes: neither `Surround/ShapeFamily.lean` nor
  `Surround/SurroundFamily.lean` is among the modules that `Basic.lean`
  imports, directly or not. Off that route,
  `exists_convexShapeFamily_sqrt` (`Surround/ShapeFamily.lean`), whose
  docstring credits Lemma 4.26, does not follow the book's path either: it
  rescales one shape, `ℓ ψ (r / ℓ)`, with `ψ` from
  `exists_isConvexShapeAt_eq_linear_eq_sqrt`.
- **Compared with:** [CieliebakEliashberg2012] itself, in the
  authors' preprint deposited in the Augsburg OPUS repository
  (urn:nbn:de:bvb:384-opus4-372881) and archived at
  https://d-nb.info/1245792601/34.
- **Issue:** #16145.

### The proof of Corollary 4.3 loses the tolerance at small scales

- **Kind:** `error`.
- **Where:** K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and
  Back*, §4.1, the proof of Corollary 4.3.
- **Error:** Corollary 4.3 is stated for `J` as in Theorem 4.1, that is,
  with `‖J - i‖_{C²} ≤ c(a, n) γ¹²`. Its proof applies Theorem 4.1 with
  the parameters `a` and `t γ` for every `t ∈ (0, 1]`, and takes the
  hypersurfaces `Σ_t` so obtained as levels of the function it builds.
  Theorem 4.1 (iv) at the parameter `t γ` makes `Σ_t` `J`-convex only when
  `‖J - i‖_{C²} ≤ c(a, n) (t γ)¹²`. For a fixed `J ≠ i` this fails for all
  small `t`, so the cited theorem says nothing about the `J`-convexity of
  those `Σ_t`, nor of the levels near `r = 0` that the corollary's (iii)
  describes; the proof gives no tolerance uniform in `t`. This is a step
  that does not follow; the statement is not shown false here. Separately,
  the open set the proof builds contains `Ω_ext` of Theorem 4.2, on which
  `Ψ = a r² - R²` far out, so the proof also uses Theorem 4.2 (iv) on a set
  that is not bounded (the entry *Corollary 4.4 and clause (iv) of
  Theorems 4.1 and 4.2 fail far out*).
- **Fix:** the library does not use Corollary 4.3. For a single `γ`,
  `exists_modelSurround_comp_modelChart_symm`
  (`Geometry/Manifold/Complex/JConvex/Surround/ModelMargin.lean`) gives the
  function inside the bent hypersurface, with the margin
  `c γ⁶` of `exists_isLeviPosLevelMarginAt_bentHandleLevel` on the
  handle and no family indexed by a scale. Near the core, where Corollary
  4.3 (iii) asks for a target reparametrization of `r`, its own conclusion
  gives `Ψ = e ∘ Ψst` with `e' > 0`; and the convex function of the level
  is chosen afterwards on `M`, by compactness.
  `IsJOrthogonallyAttached.exists_surround` and
  `IsJOrthogonallyAttached.exists_surround_critical`
  (`Geometry/Manifold/Complex/JConvex/Surround/Basic.lean`) are built on it.
- **Compared with:** [CieliebakEliashberg2012] itself, in the
  authors' preprint deposited in the Augsburg OPUS repository
  (urn:nbn:de:bvb:384-opus4-372881) and archived at
  https://d-nb.info/1245792601/34.
- **Issue:** #16145.

### The slope and the constant of the Struwe piece in Proposition 4.33

- **Kind:** `error`.
- **Where:** K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and
  Back*, §4.7, the proof of Proposition 4.33, where it bounds the modulus of
  convexity of the part of the shape given by the solution `φ` of Struwe's
  equation (4.8), with Lemma 4.31 and, behind it, Lemma 4.15, Lemma 4.19,
  Remark 4.20 and Proposition 4.21.
- **Error:** two steps of that bound fail; its order `γ²` survives both.
  1. *The slope.* The proof says: "By construction the function φ satisfies
     φ′ > d". In Proposition 4.21, `φ` is the solution of Lemma 4.15, with
     `φ′ r = 1/√(ln (r/δ))`, and it is used on `[δ, K δ]`, where it meets the
     line `L r = 1 + d r` (scale `λ = 1`). With `K = e^{4/d²}`, as in Lemma
     4.31, `φ′ (K δ) = d/2`, which the proof of Lemma 4.31 states, and
     `φ′ r > d` holds only for `r < δ K^{1/4}`. So `φ′ ≤ d` on
     `[δ K^{1/4}, K δ]`, a part of `[δ, K δ]` that ends at the join.
     Lemma 4.15 (b) itself only claims `φ′ (K δ) ≤ d`.
  2. *The constant.* The proof then writes
     "μ̄ > d²/32 > γ²(a − 1)²/2⁹". Remark 4.20 gives `b = γ (a - 1)/16 < d`,
     which yields `d²/32 > b²/32 = γ² (a - 1)²/2¹³` and no more: the
     printed bound needs `d > γ (a - 1)/4 = 4 b`. The proof of Lemma 4.19
     does not give that, and for small `γ` excludes it. With `c = (a + 1)/2`
     it chooses `d ∈ (b, 1)` with `r_QL = 2 (d - b)/c < r_SQ` and
     `r_QL < d³`, where `r_SQ < 4 b/(a - c)`. The first gives
     `d < b (3 a + 1)/(a - 1) = γ (3 a + 1)/16`. If `d ≥ 4 b`, then
     `d - b ≥ 3 d/4`, and the second gives `3/(a + 1) < d²`. Both together
     need `3 · 256 < γ² (a + 1)(3 a + 1)²`, which fails for small `γ`. For
     instance, for `a = 2` and `γ = 1/10` every admissible `d` is below
     `4 b`, so `d²/32 < γ² (a - 1)²/2⁹`.
- **Fix:** neither step is needed for the conclusion of Proposition 4.33.
  Lemma 4.31 already concludes `μ̄ > min (1/8, d²/32)` on the Struwe part,
  from Proposition 4.30 (iv) with `σ = d/2`, the lower bound for `φ′` that
  concavity gives up to `K δ`. As `d < 1`, this is `d²/32`, and so
  `μ̄ > γ² (a - 1)²/2¹³` there. It is still of order `γ²` for fixed `a`,
  so the common lower bound `c_a γ⁶` of the four parts stands with a smaller
  `c_a`, and so does the tolerance `c (a, n) γ¹²` on a bounded part of the
  hypersurface. On all of it no tolerance of this form holds (the entry
  *Corollary 4.4 and clause (iv) of Theorems 4.1 and 4.2 fail far out*).
  The library uses neither the bound `φ′ > d` nor the book's constant
  (`design/stein-weinstein.md`, *One bent hypersurface with a margin
  (#13191)*). Its Struwe piece is that
  of `bendLeaf` (`Geometry/Manifold/Complex/JConvex/Surround/BendLeaf.lean`),
  with `K = exp (4 / d ^ 2)`, whose slope at `K δ` is `d / 2`
  (`deriv_struweShape`), as in Lemma 4.31. `isShapeLevelMarginAt_bendLeaf`
  gives it the margin `d ^ 2 / 50` in the scale-free sense of
  `IsShapeLevelMarginAt`, and `isShapeLevelMarginAt_bentHandleLeaf`
  (`Geometry/Manifold/Complex/JConvex/Surround/BentHandleLeaf.lean`) gives
  the whole leaf of the model handle the margin `γ ^ 2 / 13`. Neither of the
  book's two moduli is used. The bound for the `Q`-part in the same proof
  has its own entry, *The lower bound on the quadratic part in Lemma 4.32
  (b)*.
- **Compared with:** the source itself, `CieliebakEliashberg2012`, in the
  authors' version that `references.bib` links (pages 71–72 for Lemma 4.15,
  76–77 for Lemma 4.19, Remark 4.20 and Proposition 4.21, 87 for Lemma 4.31,
  89–90 for Proposition 4.33); the two steps were reported in point 2 of a
  comment of 2 December 2026 on #13164.
- **Issue:** #16146.

### The surrounding domain of Theorems 8.4 and 8.5 (c) need not contain the old one

- **Kind:** `difference`.
- **Where:** K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and
  Back*, §8.2, Definition 8.2, Theorem 8.4 and Theorem 8.5 (c).
- **Difference:** in the book `W` is a cobordism whose lower boundary
  `∂₋W` is J-concave. By Definition 8.2, Theorem 8.4 gives, inside any
  neighbourhood `U` of `∂₋W ∪ Δ`, a J-convex hypersurface that bounds a
  domain lying in `U` and containing `∂₋W ∪ Δ`; Theorem 8.5 (c) gives such a
  hypersurface as a level of its function `ψ`. In the library the old
  domain is the sublevel `{φ ≤ 0}` and `∂₋W` is the level `{φ = 0}`, so the
  book's domain, together with `{φ ≤ 0}`, is a new sublevel that contains
  all of `{φ ≤ 0}` and the disc and lies in `{φ ≤ 0} ∪ U`.
  `IsJOrthogonallyAttached.exists_surround` and
  `IsJOrthogonallyAttached.exists_surround_critical`
  (`Geometry/Manifold/Complex/JConvex/Surround/Basic.lean`) give the disc
  in `{ψ < 0}` and `ψ = h ∘ φ` near every point off `U`, with `h 0 = 0`
  and `h' > 0`; so `{ψ ≤ 0}` agrees with `{φ ≤ 0}` off `U` and lies in
  `{φ ≤ 0} ∪ U`, but nothing is said at the points of `{φ ≤ 0}`, or of
  `{φ = 0}`, in `U` off the disc. The relative surrounding of rows 19h5
  and 19h6, `IsJOrthogonallyAttached.exists_surround_eqOn_steinGerm`
  (`Geometry/Manifold/Complex/JConvex/Surround/Relative/Basic.lean`), gives
  the disc and the points of `{φ ≤ 0}` off `U` in `{ψ' < c₀}`, with
  `{ψ' ≤ c₀}` compact; it also gives `ψ' = φ' = φ ≤ 0 < c₀` on a given
  compact `K ⊆ {a₀ ≤ φ ≤ 0}`. It states neither that the rest of
  `{φ ≤ 0}`, beyond `K`, lies in `{ψ' ≤ c₀}` nor that `{ψ' ≤ c₀}` lies in
  `{φ ≤ 0} ∪ U`.
  `design/stein-weinstein.md` (*Comparison with `φ`*, under issue 14d)
  looked for two sufficient conditions for `{φ ≤ 0} ⊆ {ψ ≤ 0}` near the
  boundary sphere of the disc, where `ψ = h ∘ f` and the model `Ψ` is read
  through the chart `Φ` along the disc: (P1) `Ψ ≤ Ψst` on the handle
  `H γ`, and (P2) `(1 + Ψst) ∘ Φ.symm ≤ 0` wherever `φ ≤ 0` near the
  sphere. For (P1), with the standard function `Ψst = a t - s`, the level
  `-1` of the `Ψ` that extends the collar (`exists_modelSurround`) has
  points of `H γ` with `s = 64 t₁ + 1`, where
  `Ψst = (a - 64) t₁ - 1 < -1`, so (P1) fails for every `a < 64`; the
  library's model takes the coefficient `64` (`modelHandle k m 1 64`), and
  there the statement of `exists_modelSurround_comp_modelChart_symm` does
  not give (P1), which is neither proved nor refuted. (P2) can fail for
  charts that the hypotheses allow: near `0` in `ℂ²`, the boundary
  `Re z₁ = |z₂|² + 2 Re (z₂²)` is J-convex, its Levi form on the complex
  tangent line being `|dz₂|²`, but its transverse quadratic part is
  `-|w|²` along imaginary `w`, below the model's `64 t`, and no
  complex-linear frame removes the term `Re (z₂²)`. So the containment
  argument stops there. Whether a second-order holomorphic correction of
  `Φ` along the core gives (P2) is open. No error of the book is claimed:
  it deduces Theorem 8.4 from Theorem 8.5 through Lemma 8.7, a route the
  library does not take.
- **Compared with:** [CieliebakEliashberg2012] itself, Definition 8.2 and
  Theorems 8.4 and 8.5 (pp. 156–157), in the authors' preprint
  deposited in the Augsburg OPUS repository (urn:nbn:de:bvb:384-opus4-372881)
  and archived at https://d-nb.info/1245792601/34, whose page numbers these
  are; and, for (P1) and
  (P2), the account in `design/stein-weinstein.md`, *Comparison with `φ`*
  under issue 14d and step 4 of the route of row 14d7.
- **Issue:** #16144.

### The surrounding has no homotopy from the given function (Theorem 8.5)

- **Kind:** `difference`.
- **Where:** K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and
  Back*, §8.2, Theorem 8.5, the homotopy `ψ_t`.
- **Difference:** Theorem 8.5 also gives a homotopy `ψ_t`, `t ∈ [0, 1]`,
  of J-convex functions with its properties (a) and (b), from `ψ₀ = φ` to
  `ψ₁ = ψ`. `IsJOrthogonallyAttached.exists_surround` and
  `IsJOrthogonallyAttached.exists_surround_critical` give only the end
  function. The model of Corollary 4.4 is stated without its homotopy
  too, as the entry *Cieliebak–Eliashberg's Corollary 4.4 without its
  homotopy* records. For `IsJOrthogonallyAttached.exists_surround_eqOn_steinGerm`, the
  entry *Cieliebak–Eliashberg's Theorem 8.5 in a relative form* (#16215)
  records that it gives no homotopy. `design/stein-weinstein.md` (the entry of
  `Surround/Basic.lean`) states neither Theorem 8.5 nor its homotopies.
  The Weinstein homotopy of
  `IsWeinsteinStructure.exists_isWeinsteinHomotopy_eqOn_steinSurround`
  (`Geometry/Symplectic/Weinstein/Handle/SteinSurround.lean`) is the
  deformation to the Stein germ that comes before the surrounding; it does
  not join `ψ'` to the germ through J-convex functions.
- **Compared with:** [CieliebakEliashberg2012] itself, Theorem 8.5
  (p. 157), in the authors' preprint
  deposited in the Augsburg OPUS repository (urn:nbn:de:bvb:384-opus4-372881)
  and archived at https://d-nb.info/1245792601/34, whose page numbers these
  are.
- **Issue:** #16144.

### The surrounding is not J-orthogonal to a larger totally real submanifold

- **Kind:** `difference`.
- **Where:** K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and
  Back*, §8.2, the last sentences of Theorems 8.4 and 8.5.
- **Difference:** both theorems add a conditional conclusion for a totally
  real submanifold `L ⊃ Δ` with `dim L > dim Δ`: in Theorem 8.4, if `L` is
  J-orthogonally attached to `∂₋W`, the surrounding hypersurface can be
  taken J-orthogonal to `L`; in Theorem 8.5, if `L` is J-orthogonal to
  every regular level of `φ`, so can every `ψ_t`.
  `IsJOrthogonallyAttached.exists_surround` and
  `IsJOrthogonallyAttached.exists_surround_critical` have no such `L`: they
  concern the disc `ι` alone. For
  `IsJOrthogonallyAttached.exists_surround_eqOn_steinGerm`, the entry
  *Cieliebak–Eliashberg's Theorem 8.5 in a relative form* (#16215) records
  the same.
- **Compared with:** [CieliebakEliashberg2012] itself, Theorems 8.4 and 8.5
  (pp. 156–157), in the authors' preprint
  deposited in the Augsburg OPUS repository (urn:nbn:de:bvb:384-opus4-372881)
  and archived at https://d-nb.info/1245792601/34, whose page numbers these
  are.
- **Issue:** #16144.

### The surrounding keeps the critical point and its stable disc only in part (Theorem 8.5 (b))

- **Kind:** `difference`.
- **Where:** K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and
  Back*, §8.2, Theorem 8.5 (b).
- **Difference:** in Theorem 8.5 (b), the restriction of `ψ` to the region
  `N ⊂ U` of the modification has `p` as its only critical point, and the
  stable disc of `p` for `ψ` is `Δ`. In the library,
  `IsJOrthogonallyAttached.exists_surround_critical` gives, within
  `{ψ ≤ 0}` only, that each critical point is `ι 0` or a critical point of
  `φ` near which `ψ = h ∘ φ`, which may lie in `U`; that `ι 0` is
  nondegenerate of index `dim F`; and that `ψ ∘ ι` strictly decreases along
  each radius of the disc. `IsJOrthogonallyAttached.exists_surround_eqOn_steinGerm`
  gives that `ι 0` is the only critical point of `ψ'` in
  `U ∩ {ψ' ≤ c₀}`, and that `ψ' = φ'` near the closed disc. Neither says
  anything of critical points in `U` above the sublevel, nor that the disc
  is the stable disc of `ι 0` for the gradient of the new function. Row 19n
  (`IsWeinsteinStructure.exists_isWeinsteinHomotopy_eqOn_steinSurround`)
  records only that the stable set, for the Liouville field of the end
  structure, of each critical point `q` with `ψ' q ≤ c₀` lies in the open set where
  the structure is unchanged.
- **Compared with:** [CieliebakEliashberg2012] itself, Theorem 8.5
  (p. 157), in the authors' preprint
  deposited in the Augsburg OPUS repository (urn:nbn:de:bvb:384-opus4-372881)
  and archived at https://d-nb.info/1245792601/34, whose page numbers these
  are.
- **Issue:** #16144.

### The surrounding of Theorem 8.5 starts from a germ and agrees with it in part

- **Kind:** `difference`.
- **Where:** K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and
  Back*, §8.2, Theorem 8.5, its hypotheses and (a).
- **Difference:** Theorem 8.5 starts from a J-convex Morse function `φ`
  on all of `W`, constant on `∂₋W` without critical points there, and a
  critical point `p` all of whose backward gradient trajectories reach
  `∂₋W`, with stable disc `Δ`. Its `ψ` has J-convex levels on all of `W`
  and, by (a), equals `φ` near `∂₋W` and outside a neighbourhood `N ⊂ U`
  of `Δ`, and is target equivalent to `φ` near `Δ`. In
  `IsJOrthogonallyAttached.exists_surround` and
  `IsJOrthogonallyAttached.exists_surround_critical` the function `φ` is
  smooth on all of `M` but assumed strictly plurisubharmonic only on
  `{φ ≤ 0}`, and `ψ` is not related to it near the disc; `ψ` is the convex
  reparametrization `h ∘ φ`, not `φ`, off `U`, and `ψ` is strictly
  plurisubharmonic only on `{ψ ≤ 0}`. The entry *Cieliebak–Eliashberg's
  Theorem 8.5 in a relative form* (#16215) compares
  `IsJOrthogonallyAttached.exists_surround_eqOn_steinGerm` with the same
  theorem: it starts from a second function near the disc, is a
  reparametrization of `φ` off `U`, and is strictly plurisubharmonic only
  on a sublevel. Beyond that entry: its given function `φ'` equals `φ` on
  `{φ ≤ 0}`, with `φ' (ι x) = φ' (ι 0) (1 - ‖x‖²)` and a Hessian at `ι 0`
  that splits definitely along the disc, and `ι` is not assumed to be a
  stable disc. Its `ψ'` equals `φ'` on an open set containing the closed
  disc (equality, which is more than target equivalence), the points of
  `{a₀ ≤ φ ≤ 0}` off `U` and a given compact set. At the points off `U`
  where `φ > 0`, and near the points of `{φ = 0}` in `U` off the disc and
  that compact set, nothing ties `ψ'` to `φ` or `φ'` beyond the lower
  bound `a₂ ≤ ψ'` wherever `a₂ ≤ φ`.
- **Compared with:** [CieliebakEliashberg2012] itself, Theorem 8.5
  (p. 157), in the authors' preprint
  deposited in the Augsburg OPUS repository (urn:nbn:de:bvb:384-opus4-372881)
  and archived at https://d-nb.info/1245792601/34, whose page numbers these
  are.
- **Issue:** #16144.
