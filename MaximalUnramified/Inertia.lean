/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Invariant.Profinite
public import MaximalUnramified.GaloisGroup

/-!
# Inertia groups

Let `Ω / K` be a Galois extension of a number field, finite or infinite, with Galois group `G`. For
a prime ideal `Q` of the ring of integers of `Ω`, the inertia group `Q.inertia G` consists of the
automorphisms which act trivially on the integers modulo `Q`. For an infinite place `w` of `Ω`, the
stabilizer of `w` has order `1` or `2`.

* `map_inertia_eq`: restriction to a normal subextension `E` maps the inertia group of `Q` onto the
  inertia group of the prime below `Q`.
* `le_maximalUnramifiedOutside_iff_inertia`: an intermediate field lies in the maximal extension
  unramified outside `S` and `T` if and only if it is fixed by all inertia groups at finite places
  outside `S` and by the stabilizers of all infinite places outside `T`.
* `fixingSubgroup_maximalUnramifiedOutside`: these groups generate a dense subgroup of the group
  of automorphisms which fix the maximal extension.
* `existsUnique_factor_iff_inertia`: the universal property in terms of inertia groups.
-/

@[expose] public section
namespace MaximalUnramified

open Algebra IntermediateField IsDedekindDomain NumberField
open scoped Pointwise

variable {K : Type*} [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]

/-! ### Finite Galois extensions -/

/-- In a finite Galois extension a prime ideal `Q` is unramified if and only if its inertia group is
trivial. -/
theorem isUnramifiedAt_iff_inertia_eq_bot [NumberField K] {E : Type*} [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E] (Q : Ideal (𝓞 E)) [Q.IsPrime] :
    IsUnramifiedAt (𝓞 K) Q ↔ Q.inertia Gal(E/K) = ⊥ := by
  have := NumberField.of_module_finite K E
  have : IsGaloisGroup Gal(E/K) (𝓞 K) (𝓞 E) := IsGaloisGroup.of_isFractionRing _ _ _ K E
  rw [← Ideal.ramificationIdx_eq_one_iff,
    ← Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under (𝓞 K)) Q Gal(E/K),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(E/K)) (Q.under (𝓞 K)) Q,
    Subgroup.card_eq_one]

/-! ### Restriction of inertia groups -/

/-- The actions of `Gal(Ω/K)` and `Gal(E/K)` on integers are compatible with restriction. -/
theorem algebraMap_restrictNormalHom_smul (E : IntermediateField K Ω) [Normal K E] (σ : Gal(Ω/K))
    (x : 𝓞 E) : algebraMap (𝓞 E) (𝓞 Ω) (AlgEquiv.restrictNormalHom E σ • x) =
      σ • algebraMap (𝓞 E) (𝓞 Ω) x := by
  ext
  exact AlgEquiv.restrictNormalHom_apply E σ _

/-- The actions of `Gal(Ω/K)` and `Gal(E/K)` on infinite places are compatible with restriction. -/
theorem restrictNormalHom_smul_comap (E : IntermediateField K Ω) [Normal K E] (σ : Gal(Ω/K))
    (w : InfinitePlace Ω) : AlgEquiv.restrictNormalHom E σ • w.comap (algebraMap E Ω) =
      (σ • w).comap (algebraMap E Ω) := by
  ext x
  change w (((AlgEquiv.restrictNormalHom E σ)⁻¹ x : E) : Ω) = w (σ⁻¹ x)
  rw [← map_inv, AlgEquiv.restrictNormalHom_apply]

/-- The action of `Gal(Ω/E)` on the integers of `Ω` is linear over the integers of `E`. -/
instance smulCommClass_integers (E Ω : Type*) [Field E] [Field Ω] [Algebra E Ω] :
    SMulCommClass Gal(Ω/E) (𝓞 E) (𝓞 Ω) := by
  refine ⟨fun σ a x ↦ ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
  congr 1
  ext
  exact σ.commutes a

/-- An integer of a Galois extension `Ω / E` which is fixed by all automorphisms is an integer of
`E`. -/
instance isInvariant_integers (E Ω : Type*) [Field E] [Field Ω] [Algebra E Ω] [IsGalois E Ω] :
    Algebra.IsInvariant (𝓞 E) (𝓞 Ω) Gal(Ω/E) := by
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := E) (x : Ω)).2 fun σ ↦
    congrArg (algebraMap (𝓞 Ω) Ω) (hx σ)
  have hint : IsIntegral ℤ y := by
    have h : IsIntegral ℤ (algebraMap E Ω y) := hy ▸ x.2
    exact (isIntegral_algHom_iff (algebraMap E Ω).toIntAlgHom (algebraMap E Ω).injective).1 h
  exact ⟨⟨y, hint⟩, RingOfIntegers.ext hy⟩

/-- Restriction to a normal subextension `E` maps the inertia group of `Q` into the inertia group of
the prime below `Q`. -/
theorem restrictNormalHom_mem_inertia (E : IntermediateField K Ω) [Normal K E]
    (Q : Ideal (𝓞 Ω)) {σ : Gal(Ω/K)} (hσ : σ ∈ Q.inertia Gal(Ω/K)) :
    AlgEquiv.restrictNormalHom E σ ∈ (Q.under (𝓞 E)).inertia Gal(E/K) := by
  rw [Ideal.mem_inertia] at hσ ⊢
  intro x
  rw [Ideal.mem_comap, map_sub, algebraMap_restrictNormalHom_smul]
  exact hσ _

/-- **Restriction of inertia groups.** Let `Ω / K` be a Galois extension, finite or infinite, `E` a
normal subextension and `Q` a prime ideal of the ring of integers of `Ω`. The restriction map sends
the inertia group of `Q` in `Gal(Ω/K)` onto the inertia group in `Gal(E/K)` of the prime below
`Q`. -/
theorem map_inertia_eq [IsGalois K Ω] (E : IntermediateField K Ω) [Normal K E] (Q : Ideal (𝓞 Ω))
    [Q.IsPrime] : (Q.inertia Gal(Ω/K)).map (AlgEquiv.restrictNormalHom E) =
      (Q.under (𝓞 E)).inertia Gal(E/K) := by
  refine le_antisymm ?_ fun τ hτ ↦ ?_
  · rintro _ ⟨σ, hσ, rfl⟩
    exact restrictNormalHom_mem_inertia E Q hσ
  -- the group `Gal(Ω/E)` acts continuously on the discrete ring of integers of `Ω`
  let : TopologicalSpace (𝓞 Ω) := ⊥
  have : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  have : ContinuousSMul Gal(Ω/E) (𝓞 Ω) := by
    refine continuousSMul_iff_stabilizer_isOpen.2 fun x ↦ ?_
    convert stabilizer_isOpen_of_isIntegral (K := E) (L := Ω) (x : Ω) using 2
    ext σ
    exact RingOfIntegers.ext_iff
  let r : Gal(Ω/E) →* Gal(Ω/K) := AlgEquiv.restrictScalarsHom K
  have hr (ν : Gal(Ω/E)) : AlgEquiv.restrictNormalHom E (r ν) = 1 := by
    ext x
    rw [AlgEquiv.restrictNormalHom_apply]
    exact ν.commutes x
  -- a lift of `τ` which maps `Q` to itself
  obtain ⟨σ₀, hσ₀⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := E) Ω τ
  have hunder : (σ₀ • Q).under (𝓞 E) = Q.under (𝓞 E) := by
    have h := Ideal.inertia_le_stabilizer (M := Gal(E/K)) (Q.under (𝓞 E)) hτ
    rw [MulAction.mem_stabilizer_iff] at h
    conv_rhs => rw [← h]
    ext x
    rw [Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
      Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap, ← hσ₀, ← map_inv,
      algebraMap_restrictNormalHom_smul]
  obtain ⟨ν, hν⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := 𝓞 E)
    (G := Gal(Ω/E)) (σ₀ • Q) Q hunder
  let σ₁ := r ν * σ₀
  have hσ₁ : σ₁ • Q = Q := (mul_smul (r ν) σ₀ Q).trans hν.symm
  have hσ₁τ : AlgEquiv.restrictNormalHom E σ₁ = τ := by rw [map_mul, hr, one_mul, hσ₀]
  -- its action on the residue ring is induced by an element of `Gal(Ω/E)`
  let e : (𝓞 Ω ⧸ Q) ≃+* (𝓞 Ω ⧸ Q) :=
    Ideal.quotientEquiv Q Q (MulSemiringAction.toRingEquiv Gal(Ω/K) (𝓞 Ω) σ₁) hσ₁.symm
  let φ : (𝓞 Ω ⧸ Q) ≃ₐ[𝓞 E ⧸ Q.under (𝓞 E)] (𝓞 Ω ⧸ Q) := AlgEquiv.ofRingEquiv (f := e) <| by
    refine Quotient.ind fun x ↦ ?_
    refine Ideal.Quotient.eq.2 ?_
    change σ₁ • algebraMap (𝓞 E) (𝓞 Ω) x - algebraMap (𝓞 E) (𝓞 Ω) x ∈ Q
    rw [← algebraMap_restrictNormalHom_smul, hσ₁τ, ← map_sub]
    exact Ideal.mem_inertia.1 hτ x
  obtain ⟨μ, hμ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal(Ω/E))
    (Q.under (𝓞 E)) Q φ
  refine ⟨(r μ)⁻¹ * σ₁, Ideal.mem_inertia.2 fun x ↦ ?_, ?_⟩
  · have h : μ.1 • x - σ₁ • x ∈ Q :=
      Ideal.Quotient.eq.1 (DFunLike.congr_fun hμ (Ideal.Quotient.mk Q x))
    have h' : (r μ)⁻¹ • (μ.1 • x - σ₁ • x) ∈ Q := by
      have hs : μ.1⁻¹ • Q = Q := inv_smul_eq_iff.2 (MulAction.mem_stabilizer_iff.1 μ.2).symm
      have h'' := Ideal.smul_mem_pointwise_smul μ.1⁻¹ _ Q h
      rwa [hs] at h''
    rw [← neg_mem_iff, neg_sub, mul_smul]
    rw [smul_sub] at h'
    rwa [show (r μ)⁻¹ • μ.1 • x = x from inv_smul_smul μ.1 x] at h'
  · rw [map_mul, map_inv, hr, inv_one, one_mul, hσ₁τ]

/-! ### The maximal unramified extension and inertia -/

variable [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))} {T : Set (InfinitePlace K)}

/-- The set of all automorphisms in `Gal(Ω/K)` which lie in the inertia group of a prime of `Ω` over
a finite place of `K` outside `S`, or which fix an infinite place of `Ω` over an infinite place of
`K` outside `T`. -/
def ramificationElements (S : Set (HeightOneSpectrum (𝓞 K))) (T : Set (InfinitePlace K))
    (Ω : Type*) [Field Ω] [Algebra K Ω] : Set Gal(Ω/K) :=
  {σ | (∃ v ∉ S, ∃ Q : Ideal (𝓞 Ω), Q.IsPrime ∧ Q.LiesOver v.asIdeal ∧ σ ∈ Q.inertia Gal(Ω/K)) ∨
    ∃ w : InfinitePlace Ω, w.comap (algebraMap K Ω) ∉ T ∧ σ ∈ MulAction.stabilizer Gal(Ω/K) w}

omit [NumberField K] in
/-- The set `ramificationElements S T Ω` is closed under conjugation. -/
theorem conj_mem_ramificationElements {σ : Gal(Ω/K)} (hσ : σ ∈ ramificationElements S T Ω)
    (g : Gal(Ω/K)) : g * σ * g⁻¹ ∈ ramificationElements S T Ω := by
  rcases hσ with ⟨v, hv, Q, _, hQv, hσ⟩ | ⟨w, hw, hσ⟩
  · refine .inl ⟨v, hv, g • Q, inferInstance, ⟨hQv.over.trans ?_⟩, ?_⟩
    · ext x
      rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      congr! 1
      ext
      exact (g⁻¹.commutes x).symm
    · rw [Ideal.inertia_smul]
      exact ⟨σ, hσ, rfl⟩
  · refine .inr ⟨g • w, ?_, ?_⟩
    · rwa [InfinitePlace.comap_smul, ← AlgEquiv.toAlgHom_toRingHom, AlgHom.comp_algebraMap]
    · rw [MulAction.mem_stabilizer_iff] at hσ ⊢
      rw [mul_smul, mul_smul, inv_smul_smul, hσ]

/-- If all elements of `ramificationElements S T Ω` fix a finite Galois subextension `E`, then `E`
is unramified outside `S` and `T`. -/
theorem isUnramifiedOutside_of_ramificationElements_fix [IsGalois K Ω] (E : IntermediateField K Ω)
    [FiniteDimensional K E] [IsGalois K E]
    (h : ∀ σ ∈ ramificationElements S T Ω, AlgEquiv.restrictNormalHom E σ = 1) :
    IsUnramifiedOutside S T E := by
  refine ⟨fun v hv P hP hPv ↦ ?_, fun v hv w hw ↦ ?_⟩
  · have := NumberField.of_module_finite K E
    have := hP.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P)
    obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Ω) P
    have := Ideal.LiesOver.trans Q P v.asIdeal
    rw [isUnramifiedAt_iff_inertia_eq_bot, hQP.over, ← map_inertia_eq E Q, eq_bot_iff]
    rintro _ ⟨σ, hσ, rfl⟩
    exact h σ (.inl ⟨v, hv, Q, hQ.isPrime, this, hσ⟩)
  · obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := Ω) w
    rw [InfinitePlace.isUnramified_iff_stabilizer_eq_bot, eq_bot_iff]
    intro τ hτ
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := E) Ω τ
    have hcomap : (σ • w).comap (algebraMap E Ω) = w.comap (algebraMap E Ω) := by
      rw [← restrictNormalHom_smul_comap]
      exact MulAction.mem_stabilizer_iff.1 hτ
    obtain ⟨ν, hν⟩ := InfinitePlace.exists_smul_eq_of_comap_eq hcomap
    have hr : AlgEquiv.restrictNormalHom E (AlgEquiv.restrictScalarsHom K ν) = 1 := by
      ext x
      rw [AlgEquiv.restrictNormalHom_apply]
      exact ν.commutes x
    have hmem := h (AlgEquiv.restrictScalarsHom K ν * σ) (.inr ⟨w, ?_, ?_⟩)
    · rwa [map_mul, hr, one_mul] at hmem
    · rwa [IsScalarTower.algebraMap_eq K E Ω, InfinitePlace.comap_comp, hw]
    · rw [MulAction.mem_stabilizer_iff, mul_smul]
      exact hν

/-- **Unramified extensions and inertia.** Let `Ω / K` be a Galois extension. An intermediate field
`V` is contained in the maximal extension unramified outside `S` and `T` if and only if it is fixed
by the inertia groups of all primes of `Ω` over finite places outside `S` and by the stabilizers of
all infinite places of `Ω` over infinite places outside `T`. -/
theorem le_maximalUnramifiedOutside_iff_inertia [IsGalois K Ω] (V : IntermediateField K Ω) :
    V ≤ maximalUnramifiedOutside S T Ω ↔
      ramificationElements S T Ω ⊆ (V.fixingSubgroup : Set Gal(Ω/K)) := by
  constructor
  · intro hV σ hσ
    refine fixingSubgroup_le hV ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx ↦ ?_)
    obtain ⟨F, _, hF, hxF⟩ := mem_maximalUnramifiedOutside_iff.1 hx
    let E := IntermediateField.normalClosure K F Ω
    have hE : IsUnramifiedOutside S T E := hF.normalClosure Ω
    have hFE : F ≤ E := le_normalClosure F
    have : FiniteDimensional K E := normalClosure.is_finiteDimensional K F Ω
    have : IsGalois K E := IsGalois.normalClosure K F Ω
    suffices h : AlgEquiv.restrictNormalHom E σ = 1 from
      (AlgEquiv.restrictNormal_eq_one_iff E σ).1 h x (hFE hxF)
    rcases hσ with ⟨v, hv, Q, _, hQv, hσ⟩ | ⟨w, hw, hσ⟩
    · have hover : (Q.under (𝓞 E)).LiesOver v.asIdeal := ⟨by rw [hQv.over, Ideal.under_under]⟩
      have h := hE.1 v hv (Q.under (𝓞 E)) inferInstance hover
      rw [isUnramifiedAt_iff_inertia_eq_bot] at h
      exact Subgroup.mem_bot.1 (h ▸ restrictNormalHom_mem_inertia E Q hσ)
    · have h := hE.2 _ hw (w.comap (algebraMap E Ω)) (by
        rw [← InfinitePlace.comap_comp, ← IsScalarTower.algebraMap_eq])
      refine Subgroup.mem_bot.1 (h.stabilizer_eq_bot ▸ MulAction.mem_stabilizer_iff.2 ?_)
      rw [restrictNormalHom_smul_comap, MulAction.mem_stabilizer_iff.1 hσ]
  · intro h x hx
    have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) x)
    let E := IntermediateField.normalClosure K K⟮x⟯ Ω
    have : FiniteDimensional K E := normalClosure.is_finiteDimensional K _ Ω
    have : IsGalois K E := IsGalois.normalClosure K _ Ω
    have hE : IsUnramifiedOutside S T E := by
      refine isUnramifiedOutside_of_ramificationElements_fix E fun σ hσ ↦ ?_
      refine (AlgEquiv.restrictNormal_eq_one_iff E σ).2 fun y hy ↦ ?_
      have hle : E ≤ FixedBy.intermediateField K Ω σ := by
        refine (normalClosure_def'' K⟮x⟯).trans_le (iSup_le fun g ↦ ?_)
        rw [adjoin_map, Set.image_singleton, adjoin_simple_le_iff]
        have hfix := (IntermediateField.mem_fixingSubgroup_iff _ _).1
          (h (conj_mem_ramificationElements hσ g⁻¹)) x hx
        rw [inv_inv] at hfix
        change σ (g x) = g x
        exact g.symm_apply_eq.1 hfix
      exact hle hy
    exact hE.le_maximal (le_normalClosure _ (mem_adjoin_simple_self K x))

/-- **The Galois group of `Ω` over the maximal unramified extension.** It is the closed subgroup
generated by the inertia groups of all primes of `Ω` over finite places outside `S` and by the
stabilizers of all infinite places of `Ω` over infinite places outside `T`. -/
theorem fixingSubgroup_maximalUnramifiedOutside [IsGalois K Ω] :
    (maximalUnramifiedOutside S T Ω).fixingSubgroup =
      (Subgroup.closure (ramificationElements S T Ω)).topologicalClosure := by
  apply le_antisymm
  · rw [fixingSubgroup_le_iff_fixedField_le _ _ (Subgroup.isClosed_topologicalClosure _),
      le_maximalUnramifiedOutside_iff_inertia]
    refine Subgroup.subset_closure.trans ((Subgroup.le_topologicalClosure _).trans ?_)
    exact (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).1 le_rfl
  · refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
      (InfiniteGalois.fixingSubgroup_isClosed _)
    exact (le_maximalUnramifiedOutside_iff_inertia _).1 le_rfl

/-- **The universal property in terms of inertia.** Let `Ω / K` be a Galois extension and `ρ` a
continuous homomorphism from `Gal(Ω/K)` to a topological group in which points are closed. Then `ρ`
factors through the Galois group of the maximal extension unramified outside `S` and `T` if and only
if it is trivial on the inertia groups of all primes over finite places outside `S` and on the
stabilizers of all infinite places over infinite places outside `T`. The factorization is continuous
and unique. -/
theorem existsUnique_factor_iff_inertia [IsGalois K Ω] {H : Type*} [Group H] [TopologicalSpace H]
    [T1Space H] (ρ : Gal(Ω/K) →ₜ* H) :
    (∃! ψ : Gal(maximalUnramifiedOutside S T Ω/K) →ₜ* H, ∀ σ : Gal(Ω/K),
        ψ (AlgEquiv.restrictNormalHom (maximalUnramifiedOutside S T Ω) σ) = ρ σ) ↔
      (∀ v ∉ S, ∀ Q : Ideal (𝓞 Ω), Q.IsPrime → Q.LiesOver v.asIdeal →
          ∀ σ ∈ Q.inertia Gal(Ω/K), ρ σ = 1) ∧
        ∀ w : InfinitePlace Ω, w.comap (algebraMap K Ω) ∉ T →
          ∀ σ ∈ MulAction.stabilizer Gal(Ω/K) w, ρ σ = 1 := by
  have hker : IsClosed (ρ.toMonoidHom.ker : Set Gal(Ω/K)) :=
    isClosed_singleton.preimage ρ.continuous_toFun
  have hfix : (fixedField ρ.toMonoidHom.ker).fixingSubgroup = ρ.toMonoidHom.ker :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨ρ.toMonoidHom.ker, hker⟩
  rw [existsUnique_factor_iff, fixingSubgroup_le_iff_fixedField_le _ _ hker,
    le_maximalUnramifiedOutside_iff_inertia, hfix]
  constructor
  · exact fun h ↦ ⟨fun v hv Q hQ hQv σ hσ ↦ h (.inl ⟨v, hv, Q, hQ, hQv, hσ⟩),
      fun w hw σ hσ ↦ h (.inr ⟨w, hw, hσ⟩)⟩
  · rintro ⟨h₁, h₂⟩ σ (⟨v, hv, Q, hQ, hQv, hσ⟩ | ⟨w, hw, hσ⟩)
    · exact h₁ v hv Q hQ hQv σ hσ
    · exact h₂ w hw σ hσ

end MaximalUnramified
