# MaximalUnramified

Let K be a number field and Ω an extension of K, for example an algebraic closure. The maximal everywhere unramified extension of K in Ω is the compositum of all finite subextensions which are unramified at every finite and every infinite place. This Lean library constructs it, proves its universal property for fields and for Galois groups, and describes it by inertia groups. The compositum theorem on which the construction rests is proved for arbitrary finite extensions, normal or not. The field and Galois group characterizations also allow separate sets of exceptions at finite and infinite places.

K need not be totally real or Galois over ℚ. The construction places no abelian or prime-power restriction on the finite subextensions.

## Definitions

Unramifiedness is expressed by Mathlib's predicates. For a finite place v, that is, a nonzero prime ideal of the ring of integers 𝓞 K, the condition is `Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal`: every prime ideal of 𝓞 E over v is unramified over 𝓞 K. For infinite places it is `IsUnramifiedAtInfinitePlaces K E`: no complex place of E lies over a real place of K.

```
IsEverywhereUnramified K E : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal) ∧
    IsUnramifiedAtInfinitePlaces K E

maximalUnramified K Ω : IntermediateField K Ω :=
  ⨆ E : {E : IntermediateField K Ω // FiniteDimensional K E ∧ IsEverywhereUnramified K E}, E.1
```

`IsUnramifiedOutside S T E` and `maximalUnramifiedOutside S T Ω` are the corresponding notions in which ramification is allowed at a set S of finite places and a set T of infinite places. The sets need not be finite. For empty S and T one obtains the everywhere unramified versions (`isUnramifiedOutside_empty_iff`, `maximalUnramifiedOutside_empty`).

For finite E, two reformulations are proved: 𝓞 E is formally unramified over 𝓞 K and the infinite places are unramified (`isEverywhereUnramified_iff_formallyUnramified`), or all nonzero primes of 𝓞 E have ramification index 1 and only real places lie over real places (`isEverywhereUnramified_iff_ramificationIdx`).

## What is proved

In the following K is a number field, and E and F are intermediate fields of Ω / K which are finite over K. They are not assumed to be normal.

| Statement | Declaration |
| --- | --- |
| Let Q be a prime of 𝓞(E ⊔ F). If E and F are unramified over K at the primes below Q, then E ⊔ F is unramified over K at Q. | `isUnramifiedAt_sup` |
| The same for an infinite place of E ⊔ F. Here K may be any field, and E and F may be infinite. | `isUnramified_sup` |
| If E and F are everywhere unramified, then so is E ⊔ F. | `IsEverywhereUnramified.sup` |
| The compositum in Ω of the images of a finite everywhere unramified extension under all K-embeddings is everywhere unramified. In an algebraic closure this is the usual normal closure. | `IsEverywhereUnramified.normalClosure` |
| E is contained in `maximalUnramified K Ω` if and only if E is everywhere unramified. | `finite_le_maximalUnramified_iff` |
| If Ω is algebraic over K, an arbitrary intermediate field V is contained in `maximalUnramified K Ω` if and only if every finite subextension of V is everywhere unramified. | `le_maximalUnramified_iff` |
| If Ω / K is normal or Ω is algebraically closed, then `maximalUnramified K Ω` is a Galois extension of K. | `isGalois_maximalUnramified`, `isGalois_maximalUnramified_of_isAlgClosed` |
| For K = ℚ the maximal everywhere unramified extension is ℚ, for every Ω. | `maximalUnramified_rat` |
| For K = ℚ(√−5) it is different from K if Ω contains a square root of −1. | `maximalUnramified_ne_bot_of_sq_eq_neg_five` |

The compositum, the normal closure and the maximal extension are also treated for unramifiedness outside S and T, under names containing `Outside`.

The statement on ℚ is a consequence of Minkowski's theorem, which is in Mathlib. It remains true if ramification at the real place is allowed (`maximalUnramifiedOutside_empty_rat`, `finrank_eq_one_of_forall_isUnramifiedIn`).

The statement on ℚ(√−5) shows that the construction is not trivial. If s ∈ K satisfies s² = −5 and i ∈ Ω satisfies i² = −1, then K(i) / K is everywhere unramified (`isEverywhereUnramified_adjoin_of_sq_eq_neg_five`). The proof uses the polynomial X² + 1 of i at the primes which do not contain 2i, and the polynomial X² − X − 1 of (1 + s·i)/2 at the others. It rests on a criterion for an integer x which generates E over K: if f(x) = 0 for a polynomial f over 𝓞 K, then all primes of 𝓞 E which do not contain f′(x) are unramified over K (`isUnramifiedAt_of_derivative_notMem`).

Every intermediate field V contained in `maximalUnramified K Ω` satisfies `IsEverywhereUnramified K V` (`isEverywhereUnramified_of_le`). This includes the maximal extension itself (`isEverywhereUnramified_maximal`). Even for infinite V, the module of relative differentials of 𝓞 V over 𝓞 K vanishes (`formallyUnramified_integers_of_le`). To check an infinite place of V above a real place, it suffices to check that each element has real image. Each element belongs to a finite everywhere unramified subextension of V.

**The Galois group.** Let Ω / K be Galois with group G, for example the absolute Galois group, and let M be the maximal extension unramified outside S and T. Let ρ be a continuous homomorphism from G to a group H with a T₁ topology. No continuity of the group operations on H is required. The following conditions are equivalent.

1. ρ factors through the restriction map G → Gal(M/K) by a continuous homomorphism. The factorization is then unique.
2. Every finite subextension of the fixed field of ker ρ is unramified outside S and T.
3. ρ is trivial on the inertia groups of all primes of Ω over finite places outside S and on the stabilizers of all infinite places of Ω over infinite places outside T.

The equivalence of 1 and 2 is `existsUnique_factor_maximalUnramifiedOutside_iff`, that of 1 and 3 is `existsUnique_factor_iff_inertia`. The everywhere unramified cases are `existsUnique_factor_maximalUnramified_iff` and `existsUnique_factor_maximalUnramified_iff_inertia`.

**Inertia groups.** Continue to assume that Ω / K is Galois. The inertia group of a prime Q of 𝓞 Ω is Mathlib's `Q.inertia Gal(Ω/K)`, the group of all σ with σx − x ∈ Q for all x ∈ 𝓞 Ω.

- For finite Galois E / K, a prime of 𝓞 E is unramified if and only if its inertia group is trivial (`isUnramifiedAt_iff_inertia_eq_bot`).
- For finite or infinite Galois Ω / K and a normal subextension E, restriction maps the inertia group of Q onto the inertia group of the prime of 𝓞 E below Q (`map_inertia_eq`).
- An intermediate field V lies in `maximalUnramified K Ω` if and only if it is fixed by all inertia groups at nonzero primes of 𝓞 Ω and by the stabilizers of all infinite places of Ω (`le_maximalUnramified_iff_inertia`).
- The group Gal(Ω/M) is the closed subgroup of G generated by the inertia groups above finite places outside S and the stabilizers above infinite places outside T (`fixingSubgroup_maximalUnramifiedOutside`, `fixingSubgroup_maximalUnramified`). For K = ℚ, the inertia groups at the finite places alone generate a dense subgroup of G (`topologicalClosure_inertia_rat`).

**Dedekind domains.** The finite places are treated in a general form. Let A be a Dedekind domain, and let B₁ and B₂ be module-finite commutative A-algebras with A-algebra homomorphisms to a domain C which is integral over A. Suppose that every element of C is a fraction of elements of the subring generated by the images of A, B₁ and B₂. If B₁ and B₂ are unramified over A at the primes below a prime Q of C, then C is unramified over A at Q (`isUnramifiedAt_of_fractions`).

## The proof

*Finite places.* Let S be the subring of 𝓞(E ⊔ F) generated by 𝓞 E and 𝓞 F, and let q be the prime of S below Q. Two 𝓞 K-algebra homomorphisms from the local ring S_q which agree modulo an ideal of square zero agree on 𝓞 E and on 𝓞 F, because these rings are unramified below Q. Hence they agree on S_q, and S is unramified at q. The maximal ideal of S_q is then generated by the maximal ideal of a local ring of 𝓞 K, so it is principal. Therefore S_q is a discrete valuation ring or a field. In particular it is integrally closed, and it coincides with the local ring of 𝓞(E ⊔ F) at Q. This argument does not require equality of the two rings before localization.

*Infinite places.* If the place below w in K is real and the places below w in E and F are real, then the embedding belonging to w agrees with its complex conjugate on E and on F, hence on E ⊔ F.

*Inertia.* The surjectivity of the restriction of inertia groups uses Mathlib's theorems on profinite groups acting on rings: Gal(Ω/E) permutes the primes over a given prime transitively, and the stabilizer of Q maps onto the automorphism group of the residue extension.

## Module guide

- [UnramifiedRings](MaximalUnramified/UnramifiedRings.lean): the compositum theorem for algebras over a Dedekind domain.
- [Compositum](MaximalUnramified/Compositum.lean): the compositum theorem at one finite or infinite place of a number field.
- [Basic](MaximalUnramified/Basic.lean): the predicates `IsUnramifiedOutside` and `IsEverywhereUnramified`, subextensions, composita and normal closures.
- [Outside](MaximalUnramified/Outside.lean): the maximal extension unramified outside S and T.
- [GaloisGroup](MaximalUnramified/GaloisGroup.lean): factorization of continuous homomorphisms.
- [Inertia](MaximalUnramified/Inertia.lean): inertia groups in finite and infinite Galois extensions.
- [SqrtNegFive](MaximalUnramified/SqrtNegFive.lean): the derivative criterion and the extension K(i) / K for K containing √−5.
- [The main module](MaximalUnramified.lean): the maximal everywhere unramified extension, the case K = ℚ and the case K = ℚ(√−5).

## Example

```lean
import MaximalUnramified

open MaximalUnramified IntermediateField NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- If two finite extensions inside an algebraic closure are everywhere unramified, then so is each
extension contained in their compositum. -/
example (E F L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    [FiniteDimensional K F] [FiniteDimensional K L] (hE : IsEverywhereUnramified K E)
    (hF : IsEverywhereUnramified K F) (hL : L ≤ E ⊔ F) : IsEverywhereUnramified K L := by
  rw [← finite_le_maximalUnramified_iff] at hE hF ⊢
  exact hL.trans (sup_le hE hF)

/-- The maximal everywhere unramified extension is a Galois extension. -/
example : IsGalois K (maximalUnramified K (AlgebraicClosure K)) := inferInstance

/-- A number field other than `ℚ` is not everywhere unramified over `ℚ`. -/
example (E : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ E] (hE : E ≠ ⊥) :
    ¬ IsEverywhereUnramified ℚ E := by
  rwa [← finite_le_maximalUnramified_iff, maximalUnramified_rat, le_bot_iff]
```

## Boundary cases

- Unramified at the infinite places means that real places stay real. Taking `maximalUnramifiedOutside ∅ Set.univ Ω` permits ramification at all real places while still excluding ramification at every finite place.
- The definition makes sense for every extension Ω of K. If Ω is not algebraic over K, then `maximalUnramified K Ω` is still algebraic over K, and the statement on finite subextensions holds. The criterion for arbitrary V assumes that Ω is algebraic. For example, in a rational function field K(t) the only finite subextension is K, yet K(t) itself cannot lie in the maximal extension.
- We make no general normality assertion for an ambient Ω that is neither normal over K nor algebraically closed. If Ω is itself a finite everywhere unramified extension, then `maximalUnramified K Ω` is all of Ω.
- For infinite V, we do not prove that the predicate `IsEverywhereUnramified K V` alone implies containment. The characterization by finite subextensions avoids this converse.
- For a Galois extension Ω / K, the zero ideal of 𝓞 Ω has trivial inertia. The characterization by places quantifies over nonzero primes. The restriction theorem `map_inertia_eq` also applies to the zero ideal.

## What is not proved

There is no class field theory here. The library does not relate Gal(`maximalUnramified K Ω`/K) to the class group of K, does not construct the Hilbert class field and does not decide finiteness of the maximal everywhere unramified extension in an algebraic closure for any base other than ℚ. Nothing is proved about tame or wild ramification, higher ramification groups or Frobenius elements. The fields `maximalUnramified K Ω` for different Ω are only compared by one inclusion, for a homomorphism Ω → Ω′ over K (`map_maximalUnramifiedOutside_le`).

## Related work

For classical background on restricted ramification see Neukirch, Schmidt and Wingberg, *Cohomology of Number Fields*, Chapter X. Several Lean projects cover parts of the construction.

- TauCeti constructs [the maximal extension with restrictions at finite places](https://github.com/TauCetiProject/TauCeti/blob/4114ef75c359874e7100fe1cc28768a47068434c/TauCeti/NumberTheory/NumberField/RestrictedRamification/Basic.lean) in an arbitrary ambient field. Its [inertia and factorization theorems](https://github.com/TauCetiProject/TauCeti/blob/4114ef75c359874e7100fe1cc28768a47068434c/TauCeti/NumberTheory/NumberField/RestrictedRamification/Inertia.lean) treat the absolute Galois group, including topological generation over ℚ and unique factorization into T₁ monoids. Its [compositum criterion](https://github.com/TauCetiProject/TauCeti/blob/4114ef75c359874e7100fe1cc28768a47068434c/TauCeti/NumberTheory/NumberField/Unramified/Subextension.lean) compares all primes above a base ideal. It also treats [composita and normal closures at infinity](https://github.com/TauCetiProject/TauCeti/blob/4114ef75c359874e7100fe1cc28768a47068434c/TauCeti/NumberTheory/NumberField/InfinitePlace/NormalClosure.lean) in algebraic ambient extensions. For [ℚ(√−5)](https://github.com/TauCetiProject/TauCeti/blob/4114ef75c359874e7100fe1cc28768a47068434c/TauCeti/NumberTheory/ClassFieldTheory/ClassFields/Examples/Sqrt/NegFive.lean) TauCeti goes further and identifies the Hilbert class field. More generally, TauCeti constructs the ordinary and narrow [Hilbert class fields](https://github.com/TauCetiProject/TauCeti/blob/4114ef75c359874e7100fe1cc28768a47068434c/TauCeti/NumberTheory/ClassFieldTheory/ClassFields/RayClassField.lean) of every number field and characterizes them as the maximal abelian extensions unramified at all finite places and, in the ordinary case, at all infinite places. The present library does not identify its abelian part.
- [OpenAI's math library](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Arith/MaxUnramified.lean) uses number fields inside ℂ and describes the extension with prescribed finite ramification support by a fixed field and a quotient of the absolute Galois group. [ATLAS](https://github.com/facebookresearch/atlas-lean/blob/748a763f23e14014678ae008b62cdf7341bf2f13/library/MathlibExt/NumberTheory/RamificationInertia/MaximalUnramified.lean) takes a supremum using formal unramifiedness of integral closures over a base ring.
- Naganori Yamaguchi's NYLL gives [inertia criteria for composita](https://github.com/n-yamaguchi-0729/NYLL/blob/62bbd45d58434d117905b0afd54fd487db8dd101/Nyll/ValuedFieldTheory/Ramification/HilbertRamification/Dedekind/CompositumUnramified.lean) and constructs a [maximal everywhere unramified pro-p extension](https://github.com/n-yamaguchi-0729/NYLL/blob/62bbd45d58434d117905b0afd54fd487db8dd101/Nyll/SawinTotallyRealTowers/UnramifiedProPRelationRank/Global/MaximalEverywhereUnramifiedProP.lean). A [pro-p construction over ℚ](https://github.com/spiderduckpig/planar-unit-distances/blob/ebe024885fc9738ee557f8dbb6fa5f9f7f8aab85/UnitDistance/MaximalProPOutside.lean) also allows prescribed finite ramification support.
- The pinned Mathlib supplies the local predicates and [Minkowski's degree-one result](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/NumberField/ExistsRamified.lean). [Mathlib PR 36843 at the revision examined](https://github.com/leanprover-community/mathlib4/blob/cb5fb2483675faf38ba2ebc378e5abfac8a357cd/Mathlib/NumberTheory/RamificationInertia/HilbertTheory.lean) includes `ramificationIdx_sup_eq_one` for a compositum.

Taking `T = Set.univ` recovers the finite-place convention of TauCeti’s restricted ramification library and the OpenAI construction. Varying T independently adds stabilizers of infinite places to the inertia criterion. We work with Gal(Ω/K) for any Galois Ω / K, use group targets for continuous homomorphisms, and prove the finite-place compositum step at a single prime by localization. The links compare mathematical statements. Only the pinned Mathlib is required.

## Build and verification

Use Git, Python 3.9 or later, and elan with the pinned Lean 4.36.0 toolchain. Mathlib is locked at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in [lake-manifest.json](lake-manifest.json). Run these commands at the root of a fresh checkout.

```sh
lake exe cache get
python3 scripts/audit.py
lake env python3 scripts/audit.py --negative
```

For ordinary development run `lake build`. The audit builds the project itself. Start with no project directory at `.lake/build/lib/lean`. A populated dependency cache is allowed. The Mathlib cache is optional and building from source may take substantially longer.

[The audit](scripts/audit.py) checks the Lean version and commit, compares the sources, build inputs, audit scripts, README, workflow, license, citation and Git metadata files with [reviewed hashes](scripts/reviewed.json), checks dependency revisions and Git status, and requires all three object parts for each module. The hashes detect changes relative to this revision. Review intentional edits and update the corresponding hashes before repeating the checks.

[Inspection](scripts/Inspect.lean.in) loads the package root at the private level. It compares actual module membership with the [inventory](scripts/declarations.json), rejects local axioms and unsafe or partial constants, then visits dependencies of all local constants, including generated and private ones. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The script also prints explicit types and individual axiom reports for 82 named declarations and compiles the Lean example above.

The pinned toolchain's `replayFromImports` in `$(lean --print-prefix)/src/lean/LeanChecker.lean` runs in a separate process for each project module. It uses Lean's kernel and trusts the imported environments. The underlying replay skips unsafe and partial constants, hence the separate check. The optional `--fresh` requests a larger replay including imports. It can be expensive and is outside the default checks. Neither replay authenticates the compiler or the dependency cache.

The negative tests distinguish several checks. Removing a name from the pinned list triggers a digest mismatch. Requesting a nonexistent declaration separately exercises membership in the compiled project. Disposable source mutations cover unlisted modules, incomplete proofs, extra axioms, compilation errors, native evaluation, partial definitions and failed subprocesses. The source guard includes comments. Separate compiled controls test the object checker on native evaluation, a partial definition and a nonrecursive unsafe definition without the source guard. The two declaration flags have distinct diagnostics. Additional controls delete a private object part, add a stray object and change the citation and workflow files on disposable copies. The review hash file itself must be checked against the intended Git commit.

## Author, license and citation

This library grew out of earlier Lean proofs and was adapted for independent use with Mathlib. Many proofs were rewritten and further results were added on the way. The novelty of this formalization has not yet been established.

Claude (Anthropic) carried out the extraction, the rewritten and added Lean proofs, the documentation and the local verification. Astra (OpenAI Codex) assisted with independent review, three additional Lean declarations (`isAlgebraic_maximalUnramified`, `isEverywhereUnramified_of_le`, `isEverywhereUnramified_maximal`) and revisions of the documentation. The earlier project was developed with the assistance of other AI agents; its records mention Astra and Gemini-based agents. The contribution of each tool to individual proofs has not been determined. Local verification is described above. Human mathematical review and a hosted CI run require separate confirmation.

Copyright (c) 2026 Dingchuan Zheng. [Apache License 2.0](LICENSE). Dependencies retain their respective licenses.

Please cite Dingchuan Zheng, **MaximalUnramified**, together with the commit and Lean declaration used. See [CITATION.cff](CITATION.cff).
