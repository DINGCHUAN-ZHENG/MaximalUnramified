/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.Tactic.NormNum.IsSquare
public import MaximalUnramified.Basic

/-!
# An unramified quadratic extension

Let `K` be a number field which contains a square root `s` of `-5`. Then `K(i) / K` is everywhere
unramified. Away from `2` this is seen from the polynomial `X ^ 2 + 1` of `i`, away from `5` from
the polynomial `X ^ 2 - X - 1` of `(1 + s i) / 2`. For `K = ℚ(√-5)` the extension has degree `2`, so
the maximal everywhere unramified extension is larger than `K`.
-/

@[expose] public section
namespace MaximalUnramified

open Algebra IntermediateField IsDedekindDomain NumberField Polynomial

variable {K : Type*} [Field K] [NumberField K]

/-- **The derivative criterion.** Let `E = K(x)` with an algebraic integer `x`, and let `f` be a
polynomial over the integers of `K` with `f(x) = 0`. Then `E / K` is unramified at all primes which
do not contain `f'(x)`. -/
theorem isUnramifiedAt_of_derivative_notMem {E : Type*} [Field E] [Algebra K E]
    [FiniteDimensional K E] (x : 𝓞 E) (hx : Algebra.adjoin K {(x : E)} = ⊤) (f : (𝓞 K)[X])
    (hf : aeval x f = 0) (Q : Ideal (𝓞 E)) [Q.IsPrime] (h : aeval x (derivative f) ∉ Q) :
    IsUnramifiedAt (𝓞 K) Q := by
  have := NumberField.of_module_finite K E
  rw [← not_dvd_differentIdeal_iff]
  intro hQ
  obtain ⟨g, rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral (R := 𝓞 K) x) hf
  refine h (Ideal.dvd_iff_le.1 hQ ?_)
  rw [derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  exact Ideal.mul_mem_right _ _ (aeval_derivative_mem_differentIdeal (𝓞 K) K E x hx)

variable {Ω : Type*} [Field Ω] [Algebra K Ω] {s : K} {i : Ω}

/-- **An everywhere unramified extension.** If the number field `K` contains a square root of `-5`
and `i` is a square root of `-1`, then `K(i) / K` is everywhere unramified. -/
theorem isEverywhereUnramified_adjoin_of_sq_eq_neg_five (hs : s ^ 2 = -5) (hi : i ^ 2 = -1) :
    IsEverywhereUnramified K K⟮i⟯ := by
  have hint : IsIntegral K i := IsIntegral.of_pow two_pos (hi ▸ isIntegral_one.neg)
  have := adjoin.finiteDimensional hint
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  let I : K⟮i⟯ := AdjoinSimple.gen K i
  have hI : I ^ 2 = -1 := Subtype.ext hi
  have hgen : Algebra.adjoin K {I} = ⊤ := by
    have h := (adjoin.powerBasis hint).adjoin_gen_eq_top
    rwa [adjoin.powerBasis_gen] at h
  -- two generators of the extension
  let x : 𝓞 K⟮i⟯ := ⟨I, IsIntegral.of_pow two_pos (hI ▸ isIntegral_one.neg)⟩
  let t : K⟮i⟯ := (1 + algebraMap K _ s * I) / 2
  have ht : t ^ 2 - t - 1 = 0 := by
    have h : (algebraMap K K⟮i⟯ s) ^ 2 = -5 := by
      rw [← map_pow, hs, map_neg, map_ofNat]
    have h' : (algebraMap K K⟮i⟯ s * I) ^ 2 = 5 := by rw [mul_pow, h, hI]; norm_num
    linear_combination (1 / 4 : K⟮i⟯) * h'
  let y : 𝓞 K⟮i⟯ := ⟨t, X ^ 2 - X - 1, by monicity!, by simpa using ht⟩
  have hgen' : Algebra.adjoin K {t} = ⊤ := by
    refine top_le_iff.1 (hgen ▸ Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_))
    have h : I = algebraMap K K⟮i⟯ s⁻¹ * (2 * t - 1) := by
      have h0 : algebraMap K K⟮i⟯ s ≠ 0 := (_root_.map_ne_zero _).2 hs0
      rw [map_inv₀]
      simp only [t]
      field_simp
      ring
    have ht' : t ∈ Algebra.adjoin K {t} := Algebra.self_mem_adjoin_singleton K t
    rw [h]
    exact mul_mem (algebraMap_mem _ _)
      (sub_mem (mul_mem (ofNat_mem _ 2) ht') (one_mem _))
  have hx : x ^ 2 = -1 := RingOfIntegers.ext hI
  have hy : y ^ 2 - y - 1 = 0 := RingOfIntegers.ext ht
  have hdx : aeval x (derivative (X ^ 2 + 1 : (𝓞 K)[X])) = 2 * x := by
    simp only [derivative_add, derivative_X_sq, derivative_one, add_zero, map_mul, aeval_X,
      map_ofNat]
  have hdy : aeval y (derivative (X ^ 2 - X - 1 : (𝓞 K)[X])) = 2 * y - 1 := by
    simp only [derivative_X_sq, derivative_X, derivative_one, sub_zero, map_sub, map_mul, map_one,
      aeval_X, map_ofNat]
  refine ⟨fun v Q hQ _ ↦ ?_, ⟨fun w ↦ InfinitePlace.isUnramified_iff.2 (.inr ?_)⟩⟩
  · by_cases h : (2 : 𝓞 K⟮i⟯) * x ∈ Q
    · refine isUnramifiedAt_of_derivative_notMem y hgen' (X ^ 2 - X - 1) (by simpa using hy) Q
        fun h' ↦ hQ.ne_top ((Ideal.eq_top_iff_one Q).2 ?_)
      have h'' : 2 * y - 1 ∈ Q := hdy ▸ h'
      have h1 : (1 : 𝓞 K⟮i⟯) = (2 * y - 1) * (2 * y - 1) + 2 * x * (2 * x) := by
        linear_combination (-4) * hy - 4 * hx
      rw [h1]
      exact add_mem (Ideal.mul_mem_left _ _ h'') (Ideal.mul_mem_left _ _ h)
    · refine isUnramifiedAt_of_derivative_notMem x hgen (X ^ 2 + 1) (by simp [hx]) Q ?_
      rwa [hdx]
  · rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_iff,
      ComplexEmbedding.isReal_iff]
    intro h
    set φ := (w.comap (algebraMap K K⟮i⟯)).embedding
    have hφ : (φ s) ^ 2 = -5 := by
      rw [← map_pow, hs, map_neg, map_ofNat]
    have him : (φ s).im = 0 := Complex.conj_eq_iff_im.1 (RingHom.congr_fun h s)
    have hre := congrArg Complex.re hφ
    simp [pow_two, him] at hre
    nlinarith [mul_self_nonneg (φ s).re]

/-- The quadratic field `ℚ(√-5)` contains no square root of `-1`. -/
theorem sq_ne_neg_one_of_sq_eq_neg_five (hK : Module.finrank ℚ K = 2) (hs : s ^ 2 = -5) (j : K) :
    j ^ 2 ≠ -1 := by
  intro hj
  have hli : LinearIndependent ℚ ![1, s] := by
    refine LinearIndependent.pair_iff.2 fun a b hab ↦ ?_
    simp only [Algebra.smul_def, mul_one] at hab
    have h2 : algebraMap ℚ K (a ^ 2 + 5 * b ^ 2) = 0 := by
      simp only [map_add, map_mul, map_pow, map_ofNat]
      linear_combination (algebraMap ℚ K a - algebraMap ℚ K b * s) * hab +
        (algebraMap ℚ K b) ^ 2 * hs
    have h3 : a ^ 2 + 5 * b ^ 2 = 0 := (map_eq_zero _).1 h2
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp [hK])
  have hjs : j ∈ Submodule.span ℚ (Set.range ![1, s]) := hspan ▸ Submodule.mem_top
  simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union,
    Submodule.mem_span_pair] at hjs
  obtain ⟨a, b, rfl⟩ := hjs
  have h := LinearIndependent.pair_iff.1 hli (a ^ 2 - 5 * b ^ 2 + 1) (2 * a * b) (by
    simp only [Algebra.smul_def, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] at hj ⊢
    linear_combination hj - (algebraMap ℚ K b) ^ 2 * hs)
  have hab : a = 0 ∨ b = 0 := by simpa using h.2
  rcases hab with rfl | rfl
  · have h5 : IsSquare (5 : ℚ) := ⟨5 * b, by linear_combination (5 : ℚ) * h.1⟩
    exact absurd h5 (by norm_num)
  · nlinarith [h.1, sq_nonneg a]

end MaximalUnramified
