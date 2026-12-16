/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.NumberTheory.NumberField.ExistsRamified
public import MaximalUnramified.Basic
public import MaximalUnramified.Compositum
public import MaximalUnramified.GaloisGroup
public import MaximalUnramified.Inertia
public import MaximalUnramified.Outside
public import MaximalUnramified.SqrtNegFive
public import MaximalUnramified.UnramifiedRings

/-!
# The maximal everywhere unramified extension of a number field

Let `K` be a number field and `Ω` an extension of `K`, for example an algebraic closure. The field
`maximalUnramified K Ω` is the compositum of all finite subextensions of `Ω / K` which are
unramified at every finite and every infinite place of `K`.

* `finite_le_maximalUnramified_iff`: a finite subextension is contained in `maximalUnramified K Ω`
  if and only if it is everywhere unramified.
* `le_maximalUnramified_iff`: for `Ω` algebraic over `K`, an arbitrary intermediate field is
  contained in it if and only if all its finite subextensions are everywhere unramified.
* `isEverywhereUnramified_of_le`: every subextension, finite or infinite, of the maximal
  everywhere unramified extension satisfies the two place conditions.
* `isGalois_maximalUnramified`, `isGalois_maximalUnramified_of_isAlgClosed`: if `Ω / K` is normal or
  `Ω` is algebraically closed, then `maximalUnramified K Ω` is a Galois extension of `K`.
* `existsUnique_factor_maximalUnramified_iff`, `existsUnique_factor_maximalUnramified_iff_inertia`:
  the universal property of its Galois group.
* `le_maximalUnramified_iff_inertia`: the description by inertia groups.
* `maximalUnramified_rat`: the maximal unramified extension of `ℚ` is `ℚ`.
* `maximalUnramified_ne_bot_of_sq_eq_neg_five`: for `K = ℚ(√-5)` it is larger than `K`
  if `Ω` contains a square root of `-1`.
-/

@[expose] public section
namespace MaximalUnramified

open Algebra IntermediateField IsDedekindDomain NumberField

section Definition

variable (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]

/-- The maximal everywhere unramified extension of `K` inside `Ω`: the compositum of all finite
subextensions of `Ω / K` which are unramified at all finite and all infinite places of `K`. -/
def maximalUnramified : IntermediateField K Ω :=
  ⨆ E : {E : IntermediateField K Ω // FiniteDimensional K E ∧ IsEverywhereUnramified K E}, E.1

/-- The maximal everywhere unramified extension is the maximal extension unramified outside the
empty set of places. -/
theorem maximalUnramifiedOutside_empty :
    maximalUnramifiedOutside (K := K) ∅ ∅ Ω = maximalUnramified K Ω := by
  simp only [maximalUnramifiedOutside, maximalUnramified, iSup_subtype,
    isUnramifiedOutside_empty_iff]

end Definition

variable {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]

/-- An element of `Ω` lies in the maximal everywhere unramified extension if and only if it lies in
a finite everywhere unramified subextension. -/
theorem mem_maximalUnramified_iff {x : Ω} :
    x ∈ maximalUnramified K Ω ↔
      ∃ E : IntermediateField K Ω, FiniteDimensional K E ∧ IsEverywhereUnramified K E ∧ x ∈ E := by
  simp only [← maximalUnramifiedOutside_empty, mem_maximalUnramifiedOutside_iff,
    isUnramifiedOutside_empty_iff]

/-- **Finite subextensions.** A finite subextension `E` of `Ω / K`, normal or not, is contained in
the maximal everywhere unramified extension if and only if `E` is everywhere unramified. -/
theorem finite_le_maximalUnramified_iff (E : IntermediateField K Ω) [FiniteDimensional K E] :
    E ≤ maximalUnramified K Ω ↔ IsEverywhereUnramified K E := by
  rw [← maximalUnramifiedOutside_empty, finite_le_maximalUnramifiedOutside_iff,
    isUnramifiedOutside_empty_iff]

/-- **The universal property.** If `Ω` is algebraic over `K`, then an arbitrary intermediate field
`V` is contained in the maximal everywhere unramified extension if and only if every finite
subextension of `V` is everywhere unramified. -/
theorem le_maximalUnramified_iff [Algebra.IsAlgebraic K Ω] (V : IntermediateField K Ω) :
    V ≤ maximalUnramified K Ω ↔
      ∀ E : IntermediateField K Ω, FiniteDimensional K E → E ≤ V → IsEverywhereUnramified K E := by
  simp only [← maximalUnramifiedOutside_empty, le_maximalUnramifiedOutside_iff,
    isUnramifiedOutside_empty_iff]

/-- If `V` is a finite or infinite extension of `K` inside the maximal everywhere unramified
extension, then the ring of integers of `V` is formally unramified over the ring of integers of `K`,
that is, it has no relative differentials. In particular this holds for the maximal everywhere
unramified extension itself. -/
theorem formallyUnramified_integers_of_le {V : IntermediateField K Ω}
    (hV : V ≤ maximalUnramified K Ω) : FormallyUnramified (𝓞 K) (𝓞 V) := by
  rw [FormallyUnramified.iff_comp_injective]
  intro A _ _ I hI f g hfg
  ext x
  -- the integer `x` lies in a finite everywhere unramified extension
  obtain ⟨F, _, hF, hxF⟩ := mem_maximalUnramified_iff.1 (hV (x : V).2)
  let E := F ⊓ V
  have : FiniteDimensional K E :=
    FiniteDimensional.of_injective (inclusion (inf_le_left : E ≤ F)).toLinearMap
      (inclusion (inf_le_left : E ≤ F)).injective
  have hE : IsEverywhereUnramified K E := hF.of_algHom (inclusion (inf_le_left : E ≤ F))
  have := (isEverywhereUnramified_iff_formallyUnramified.1 hE).1
  let j : 𝓞 E →ₐ[𝓞 K] 𝓞 V := RingOfIntegers.mapAlgHom (inclusion (inf_le_right : E ≤ V))
  have hj : f.comp j = g.comp j :=
    FormallyUnramified.ext I ⟨2, hI⟩ fun y ↦ DFunLike.congr_fun hfg (j y)
  have hx : IsIntegral ℤ (⟨(x : V), hxF, (x : V).2⟩ : E) :=
    (isIntegral_algHom_iff (E.val.toRingHom.toIntAlgHom) E.val.injective).1
      (x.isIntegral_coe.map V.val.toRingHom.toIntAlgHom)
  exact DFunLike.congr_fun hj ⟨_, hx⟩

/-- The maximal everywhere unramified extension is algebraic, even in a transcendental ambient
extension. -/
instance isAlgebraic_maximalUnramified : Algebra.IsAlgebraic K (maximalUnramified K Ω) :=
  maximalUnramifiedOutside_empty K Ω ▸ isAlgebraic_maximalUnramifiedOutside

/-- Every intermediate field contained in the maximal everywhere unramified extension satisfies
the place-by-place definition of everywhere unramifiedness, even if it is infinite over `K`. -/
theorem isEverywhereUnramified_of_le {V : IntermediateField K Ω}
    (hV : V ≤ maximalUnramified K Ω) : IsEverywhereUnramified K V := by
  refine ⟨fun _ Q hQ _ ↦ formallyUnramified_iff_forall.1
    (formallyUnramified_integers_of_le hV) ⟨Q, hQ⟩, ⟨fun w ↦ ?_⟩⟩
  rw [InfinitePlace.isUnramified_iff]
  refine or_iff_not_imp_right.2 fun h ↦ ?_
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  ext x
  -- Test conjugation on a finite subextension containing the element x.
  obtain ⟨F, _, hF, hxF⟩ := mem_maximalUnramified_iff.1 (hV x.2)
  let E := F ⊓ V
  let j : E →ₐ[K] V := inclusion (inf_le_right : E ≤ V)
  have hE : IsEverywhereUnramified K E := hF.of_algHom (inclusion (inf_le_left : E ≤ F))
  have hw := hE.2.1 (w.comap (j : E →+* V))
  rw [InfinitePlace.isUnramified_iff, ← InfinitePlace.comap_comp, AlgHom.comp_algebraMap] at hw
  have hr := hw.resolve_right h
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.comap_mk, InfinitePlace.isReal_mk_iff,
    ComplexEmbedding.isReal_iff] at hr
  exact RingHom.congr_fun hr (⟨x, hxF, x.2⟩ : E)

/-- The maximal everywhere unramified extension itself is unramified at every place. -/
theorem isEverywhereUnramified_maximal : IsEverywhereUnramified K (maximalUnramified K Ω) :=
  isEverywhereUnramified_of_le le_rfl

/-- The maximal everywhere unramified extension is normal over `K` if `Ω / K` is normal. -/
instance normal_maximalUnramified [Normal K Ω] : Normal K (maximalUnramified K Ω) :=
  maximalUnramifiedOutside_empty K Ω ▸ normal_maximalUnramifiedOutside

/-- **The maximal everywhere unramified extension is a Galois extension.** Here `Ω / K` is normal,
for example an algebraic closure of `K`. -/
instance isGalois_maximalUnramified [Normal K Ω] : IsGalois K (maximalUnramified K Ω) :=
  maximalUnramifiedOutside_empty K Ω ▸ isGalois_maximalUnramifiedOutside

/-- The maximal everywhere unramified extension of `K` inside an algebraically closed field `Ω`, for
example `Ω = ℂ`, is a Galois extension of `K`. Here `Ω` need not be algebraic over `K`. -/
instance isGalois_maximalUnramified_of_isAlgClosed [IsAlgClosed Ω] :
    IsGalois K (maximalUnramified K Ω) :=
  maximalUnramifiedOutside_empty K Ω ▸ isGalois_maximalUnramifiedOutside_of_isAlgClosed

/-- **The universal property of the Galois group.** Let `Ω / K` be a Galois extension and `ρ` a
continuous homomorphism from `Gal(Ω/K)` to a topological group in which points are closed. Then `ρ`
factors through the Galois group of the maximal everywhere unramified extension if and only if every
finite subextension of the fixed field of the kernel of `ρ` is everywhere unramified. The
factorization is continuous and unique. -/
theorem existsUnique_factor_maximalUnramified_iff [IsGalois K Ω] {H : Type*} [Group H]
    [TopologicalSpace H] [T1Space H] (ρ : Gal(Ω/K) →ₜ* H) :
    (∃! ψ : Gal(maximalUnramified K Ω/K) →ₜ* H, ∀ σ : Gal(Ω/K),
        ψ (AlgEquiv.restrictNormalHom (maximalUnramified K Ω) σ) = ρ σ) ↔
      ∀ E : IntermediateField K Ω, FiniteDimensional K E →
        E ≤ fixedField ρ.toMonoidHom.ker → IsEverywhereUnramified K E := by
  rw [existsUnique_factor_iff, fixingSubgroup_le_iff_fixedField_le, le_maximalUnramified_iff]
  exact isClosed_singleton.preimage ρ.continuous_toFun

/-- **Unramified extensions and inertia.** Let `Ω / K` be a Galois extension, for example an
algebraic closure. An intermediate field `V` is contained in the maximal everywhere unramified
extension if and only if it is fixed by the inertia groups of all nonzero prime ideals of the ring
of integers of `Ω` and by the stabilizers of all infinite places of `Ω`. -/
theorem le_maximalUnramified_iff_inertia [IsGalois K Ω] (V : IntermediateField K Ω) :
    V ≤ maximalUnramified K Ω ↔
      (∀ Q : Ideal (𝓞 Ω), Q.IsPrime → Q ≠ ⊥ → Q.inertia Gal(Ω/K) ≤ V.fixingSubgroup) ∧
        ∀ w : InfinitePlace Ω, MulAction.stabilizer Gal(Ω/K) w ≤ V.fixingSubgroup := by
  rw [← maximalUnramifiedOutside_empty, le_maximalUnramifiedOutside_iff_inertia]
  constructor
  · refine fun h ↦ ⟨fun Q _ hQ0 σ hσ ↦ h (.inl ?_), fun w σ hσ ↦ h (.inr ⟨w, by simp, hσ⟩)⟩
    exact ⟨⟨Q.under (𝓞 K), inferInstance, Q.under_ne_bot _ hQ0⟩, by simp, Q, inferInstance,
      inferInstance, hσ⟩
  · rintro ⟨h₁, h₂⟩ σ (⟨v, -, Q, hQ, hQv, hσ⟩ | ⟨w, -, hσ⟩)
    · exact h₁ Q hQ (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q) hσ
    · exact h₂ w hσ

/-- **The universal property in terms of inertia.** Let `Ω / K` be a Galois extension and `ρ` a
continuous homomorphism from `Gal(Ω/K)` to a topological group in which points are closed. Then `ρ`
factors through the Galois group of the maximal everywhere unramified extension if and only if it is
trivial on the inertia groups of all nonzero prime ideals of the ring of integers of `Ω` and on the
stabilizers of all infinite places of `Ω`. The factorization is continuous and unique. -/
theorem existsUnique_factor_maximalUnramified_iff_inertia [IsGalois K Ω] {H : Type*} [Group H]
    [TopologicalSpace H] [T1Space H] (ρ : Gal(Ω/K) →ₜ* H) :
    (∃! ψ : Gal(maximalUnramified K Ω/K) →ₜ* H, ∀ σ : Gal(Ω/K),
        ψ (AlgEquiv.restrictNormalHom (maximalUnramified K Ω) σ) = ρ σ) ↔
      (∀ Q : Ideal (𝓞 Ω), Q.IsPrime → Q ≠ ⊥ → ∀ σ ∈ Q.inertia Gal(Ω/K), ρ σ = 1) ∧
        ∀ w : InfinitePlace Ω, ∀ σ ∈ MulAction.stabilizer Gal(Ω/K) w, ρ σ = 1 := by
  have hker : IsClosed (ρ.toMonoidHom.ker : Set Gal(Ω/K)) :=
    isClosed_singleton.preimage ρ.continuous_toFun
  have hfix : (fixedField ρ.toMonoidHom.ker).fixingSubgroup = ρ.toMonoidHom.ker :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨ρ.toMonoidHom.ker, hker⟩
  rw [existsUnique_factor_iff, fixingSubgroup_le_iff_fixedField_le _ _ hker,
    le_maximalUnramified_iff_inertia, hfix]
  rfl

/-- The group of automorphisms which fix the maximal everywhere unramified extension is the closed
subgroup of `Gal(Ω/K)` generated by all inertia groups and all stabilizers of infinite places. -/
theorem fixingSubgroup_maximalUnramified [IsGalois K Ω] :
    (maximalUnramified K Ω).fixingSubgroup =
      (Subgroup.closure (ramificationElements (K := K) ∅ ∅ Ω)).topologicalClosure := by
  rw [← maximalUnramifiedOutside_empty, fixingSubgroup_maximalUnramifiedOutside]

/-! ### The rational numbers -/

/-- **Minkowski's theorem.** A finite extension of `ℚ` which is unramified at all finite places has
degree `1`. Ramification at the real place of `ℚ` is allowed. -/
theorem finrank_eq_one_of_forall_isUnramifiedIn {E : Type*} [Field E] [Algebra ℚ E]
    [FiniteDimensional ℚ E]
    (h : ∀ v : HeightOneSpectrum (𝓞 ℚ), IsUnramifiedIn (𝓞 E) v.asIdeal) :
    Module.finrank ℚ E = 1 := by
  have := NumberField.of_module_finite ℚ E
  have := forall_isUnramifiedIn_iff_formallyUnramified.1 h
  have : FormallyUnramified ℤ (𝓞 ℚ) := FormallyUnramified.of_surjective (Algebra.ofId ℤ (𝓞 ℚ))
    fun x ↦ ⟨Rat.ringOfIntegersEquiv x, Rat.ringOfIntegersEquiv.injective (by simp)⟩
  have : FormallyUnramified ℤ (𝓞 E) := FormallyUnramified.comp ℤ (𝓞 ℚ) (𝓞 E)
  have : Algebra.Unramified ℤ (𝓞 E) := ⟨inferInstance, inferInstance⟩
  convert NumberField.finrank_eq_one_of_unramified (K := E) (𝒪 := 𝓞 E)
  exact Subsingleton.elim _ _

/-- For every set `T` of infinite places of `ℚ`, the maximal extension of `ℚ` unramified at all
finite places and at the infinite places outside `T` is `ℚ` itself. -/
theorem maximalUnramifiedOutside_empty_rat {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    (T : Set (InfinitePlace ℚ)) : maximalUnramifiedOutside ∅ T Ω = ⊥ := by
  refine le_bot_iff.1 (iSup_le fun ⟨E, _, hE⟩ ↦ le_bot_iff.2 ?_)
  have h := @finrank_eq_one_of_forall_isUnramifiedIn E _ E.algebra' _ fun v ↦
    hE.1 v (Set.notMem_empty v)
  exact IntermediateField.finrank_eq_one_iff.1 h

/-- The absolute Galois group of `ℚ` is topologically generated by the inertia groups of all primes.
Here `Ω` is an arbitrary Galois extension of `ℚ`, and for `Ω = ℚ` the statement is trivial. Infinite
places are not needed. -/
theorem topologicalClosure_inertia_rat {Ω : Type*} [Field Ω] [Algebra ℚ Ω] [IsGalois ℚ Ω] :
    (Subgroup.closure (ramificationElements (K := ℚ) ∅ Set.univ Ω)).topologicalClosure = ⊤ := by
  rw [← fixingSubgroup_maximalUnramifiedOutside, maximalUnramifiedOutside_empty_rat,
    IntermediateField.fixingSubgroup_bot]

/-- **The maximal everywhere unramified extension of `ℚ` is `ℚ`.** -/
theorem maximalUnramified_rat {Ω : Type*} [Field Ω] [Algebra ℚ Ω] : maximalUnramified ℚ Ω = ⊥ := by
  rw [← maximalUnramifiedOutside_empty, maximalUnramifiedOutside_empty_rat]

/-! ### The field `ℚ(√-5)` -/

/-- Let `K` be a quadratic number field which contains a square root of `-5`, that is, `K = ℚ(√-5)`,
and let `Ω` contain a square root of `-1`. Then the maximal everywhere unramified extension of `K`
in `Ω` is different from `K`. -/
theorem maximalUnramified_ne_bot_of_sq_eq_neg_five (hK : Module.finrank ℚ K = 2) {s : K}
    (hs : s ^ 2 = -5) {i : Ω} (hi : i ^ 2 = -1) : maximalUnramified K Ω ≠ ⊥ := by
  intro h
  have hint : IsIntegral K i := IsIntegral.of_pow two_pos (hi ▸ isIntegral_one.neg)
  have := adjoin.finiteDimensional hint
  have hle := (finite_le_maximalUnramified_iff K⟮i⟯).2
    (isEverywhereUnramified_adjoin_of_sq_eq_neg_five hs hi)
  obtain ⟨j, rfl⟩ := IntermediateField.mem_bot.1 (h ▸ hle (mem_adjoin_simple_self K i))
  exact sq_ne_neg_one_of_sq_eq_neg_five hK hs j ((algebraMap K Ω).injective (by simpa using hi))

/-- There is a quadratic number field inside `ℂ` which is different from its maximal everywhere
unramified extension in `ℂ`, namely `ℚ(√-5)`. -/
theorem exists_maximalUnramified_ne_bot :
    ∃ K : IntermediateField ℚ ℂ, Module.finrank ℚ K = 2 ∧ maximalUnramified K ℂ ≠ ⊥ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-5 : ℂ) two_pos
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (-5 : ℚ)) :=
    (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).2 fun b hb ↦ by nlinarith [sq_nonneg b]
  have hmin := minpoly.eq_of_irreducible_of_monic hirr (x := z) (by simp [hz])
    (Polynomial.monic_X_pow_sub_C _ two_ne_zero)
  have hint : IsIntegral ℚ z :=
    ⟨_, Polynomial.monic_X_pow_sub_C (-5) two_ne_zero, by simp [hz]⟩
  have hK : Module.finrank ℚ ℚ⟮z⟯ = 2 := by
    rw [adjoin.finrank hint, ← hmin, Polynomial.natDegree_X_pow_sub_C]
  have := adjoin.finiteDimensional hint
  have : NumberField ℚ⟮z⟯ := NumberField.of_module_finite ℚ ℚ⟮z⟯
  have hs : (AdjoinSimple.gen ℚ z) ^ 2 = -5 := Subtype.ext hz
  refine ⟨ℚ⟮z⟯, hK, maximalUnramified_ne_bot_of_sq_eq_neg_five (by convert hK) hs Complex.I_sq⟩

end MaximalUnramified
