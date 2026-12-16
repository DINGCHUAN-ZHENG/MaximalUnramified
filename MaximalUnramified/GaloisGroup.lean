/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.FieldTheory.Galois.Profinite
public import MaximalUnramified.Outside

/-!
# Homomorphisms from the Galois group of the maximal unramified extension

Let `Ω / K` be a Galois extension, for example an algebraic closure of a number field.

* `existsUnique_factor_iff`: let `V` be a normal intermediate field and `ρ` a continuous
  homomorphism from `Gal(Ω/K)` to a topological group. Then `ρ` factors through `Gal(V/K)` if and
  only if it is trivial on the automorphisms which fix `V`. The factorization is continuous and
  unique.
* `existsUnique_factor_maximalUnramifiedOutside_iff`: for a Hausdorff target, `ρ` factors through
  the Galois group of the maximal extension unramified outside `S` and `T` if and only if every
  finite subextension of the fixed field of the kernel of `ρ` is unramified outside `S` and `T`.
-/

@[expose] public section
namespace MaximalUnramified

open Algebra IntermediateField IsDedekindDomain NumberField

section Factor

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
variable {H : Type*} [Group H] [TopologicalSpace H]

/-- The restriction homomorphism to a normal intermediate field is a topological quotient map. -/
theorem isQuotientMap_restrictNormalHom (V : IntermediateField K Ω) [Normal K V] :
    Topology.IsQuotientMap (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) V) :=
  (InfiniteGalois.restrictNormalHom_continuous V).isClosedMap.isQuotientMap
    (InfiniteGalois.restrictNormalHom_continuous V) (AlgEquiv.restrictNormalHom_surjective Ω)

/-- **Factorization through a normal subextension.** A continuous homomorphism `ρ` from `Gal(Ω/K)`
to a topological group factors through the restriction map to `Gal(V/K)` if and only if it is
trivial on the automorphisms which fix `V`. The factorization is then continuous and unique. -/
theorem existsUnique_factor_iff (V : IntermediateField K Ω) [Normal K V] (ρ : Gal(Ω/K) →ₜ* H) :
    (∃! ψ : Gal(V/K) →ₜ* H, ∀ σ : Gal(Ω/K), ψ (AlgEquiv.restrictNormalHom V σ) = ρ σ) ↔
      V.fixingSubgroup ≤ ρ.toMonoidHom.ker := by
  have hsurj : Function.Surjective (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) V) :=
    AlgEquiv.restrictNormalHom_surjective Ω
  constructor
  · rintro ⟨ψ, hψ, -⟩ σ hσ
    rw [← V.restrictNormalHom_ker, MonoidHom.mem_ker] at hσ
    change ρ σ = 1
    rw [← hψ, hσ, map_one]
  · intro h
    rw [← V.restrictNormalHom_ker] at h
    let ψ : Gal(V/K) →* H :=
      (AlgEquiv.restrictNormalHom V).liftOfSurjective hsurj ⟨ρ.toMonoidHom, h⟩
    have hψ (σ : Gal(Ω/K)) : ψ (AlgEquiv.restrictNormalHom V σ) = ρ σ :=
      MonoidHom.liftOfRightInverse_comp_apply _ _ (Function.rightInverse_surjInv hsurj)
        ⟨ρ.toMonoidHom, h⟩ σ
    refine ⟨⟨ψ, (isQuotientMap_restrictNormalHom V).continuous_iff.2 ?_⟩, hψ, fun ψ' h' ↦ ?_⟩
    · exact ρ.continuous_toFun.congr fun σ ↦ (hψ σ).symm
    · ext τ
      obtain ⟨σ, rfl⟩ := hsurj τ
      exact (h' σ).trans (hψ σ).symm

/-- Let `N` be a closed subgroup of `Gal(Ω/K)`. The automorphisms which fix `V` all lie in `N` if
and only if the fixed field of `N` is contained in `V`. -/
theorem fixingSubgroup_le_iff_fixedField_le (V : IntermediateField K Ω) (N : Subgroup Gal(Ω/K))
    (hN : IsClosed (N : Set Gal(Ω/K))) : V.fixingSubgroup ≤ N ↔ fixedField N ≤ V := by
  have h : (fixedField N).fixingSubgroup = N := InfiniteGalois.fixingSubgroup_fixedField ⟨N, hN⟩
  refine ⟨fun hV ↦ ?_, fun hV ↦ h ▸ fixingSubgroup_le hV⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup V]
  exact fixedField_antitone hV

end Factor

variable {K : Type*} [Field K] [NumberField K]
variable {S : Set (HeightOneSpectrum (𝓞 K))} {T : Set (InfinitePlace K)}
variable {Ω : Type*} [Field Ω] [Algebra K Ω] [IsGalois K Ω]
variable {H : Type*} [Group H] [TopologicalSpace H] [T1Space H]

/-- **The universal property of the Galois group.** Let `Ω / K` be a Galois extension and `ρ` a
continuous homomorphism from `Gal(Ω/K)` to a topological group in which points are closed. Then `ρ`
factors through the Galois group of the maximal extension unramified outside `S` and `T` if and only
if every finite subextension of the fixed field of the kernel of `ρ` is unramified outside `S` and
`T`. The factorization is continuous and unique. -/
theorem existsUnique_factor_maximalUnramifiedOutside_iff (ρ : Gal(Ω/K) →ₜ* H) :
    (∃! ψ : Gal(maximalUnramifiedOutside S T Ω/K) →ₜ* H, ∀ σ : Gal(Ω/K),
        ψ (AlgEquiv.restrictNormalHom (maximalUnramifiedOutside S T Ω) σ) = ρ σ) ↔
      ∀ E : IntermediateField K Ω, FiniteDimensional K E →
        E ≤ fixedField ρ.toMonoidHom.ker → IsUnramifiedOutside S T E := by
  rw [existsUnique_factor_iff, fixingSubgroup_le_iff_fixedField_le,
    le_maximalUnramifiedOutside_iff]
  exact isClosed_singleton.preimage ρ.continuous_toFun

end MaximalUnramified
