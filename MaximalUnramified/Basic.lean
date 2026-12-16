/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.Flat.TorsionFree
public import MaximalUnramified.Compositum

/-!
# Extensions which are unramified outside a set of places

For an extension `E` of a number field `K`, a set `S` of finite places and a set `T` of infinite
places of `K`, the predicate `IsUnramifiedOutside S T E` says that `E` is unramified over `K` at all
places which belong neither to `S` nor to `T`. It is a conjunction of Mathlib's predicates
`Algebra.IsUnramifiedIn` and `NumberField.InfinitePlace.IsUnramifiedIn`. The predicate
`IsEverywhereUnramified K E` is the case in which both sets are empty.

For finite extensions we prove closure under subextensions (`IsUnramifiedOutside.of_algHom`),
composita (`IsUnramifiedOutside.sup`) and normal closures (`IsUnramifiedOutside.normalClosure`).
-/

@[expose] public section
namespace MaximalUnramified

open Algebra IntermediateField IsDedekindDomain NumberField

variable {K : Type*} [Field K]

/-- The extension `E / K` is unramified at all finite places of `K` outside `S` and at all infinite
places of `K` outside `T`. The sets `S` and `T` need not be finite. -/
def IsUnramifiedOutside (S : Set (HeightOneSpectrum (𝓞 K))) (T : Set (InfinitePlace K)) (E : Type*)
    [Field E] [Algebra K E] : Prop :=
  (∀ v ∉ S, IsUnramifiedIn (𝓞 E) v.asIdeal) ∧ ∀ w ∉ T, w.IsUnramifiedIn E

variable (K) in
/-- The extension `E / K` is unramified at all finite and all infinite places of `K`. -/
def IsEverywhereUnramified (E : Type*) [Field E] [Algebra K E] : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 K), IsUnramifiedIn (𝓞 E) v.asIdeal) ∧
    IsUnramifiedAtInfinitePlaces K E

variable {S S' : Set (HeightOneSpectrum (𝓞 K))} {T T' : Set (InfinitePlace K)}
variable {E F : Type*} [Field E] [Field F] [Algebra K E] [Algebra K F]

/-- Unramified everywhere means unramified outside the empty set of places. -/
theorem isUnramifiedOutside_empty_iff :
    IsUnramifiedOutside (K := K) ∅ ∅ E ↔ IsEverywhereUnramified K E := by
  refine and_congr (by simp) ⟨fun h ↦ ⟨fun w ↦ h _ (by simp) w rfl⟩, fun h w _ v _ ↦ ?_⟩
  exact v.isUnramified K

/-- An extension which is unramified outside a set of places is unramified outside each larger
set. -/
theorem IsUnramifiedOutside.mono (h : IsUnramifiedOutside S T E) (hS : S ⊆ S') (hT : T ⊆ T') :
    IsUnramifiedOutside S' T' E :=
  ⟨fun v hv ↦ h.1 v fun hv' ↦ hv (hS hv'), fun w hw ↦ h.2 w fun hw' ↦ hw (hT hw')⟩

/-- The trivial extension is unramified at all places. -/
theorem isUnramifiedOutside_self : IsUnramifiedOutside S T K :=
  ⟨fun _ _ Q hQ _ ↦ formallyUnramified_iff_forall.1
      (FormallyUnramified.of_surjective (Algebra.ofId (𝓞 K) (𝓞 K)) fun x ↦ ⟨x, rfl⟩) ⟨Q, hQ⟩,
    fun _ _ w _ ↦ w.isUnramified_self⟩

/-- The trivial extension is everywhere unramified. -/
theorem isEverywhereUnramified_self : IsEverywhereUnramified K K :=
  isUnramifiedOutside_empty_iff.1 isUnramifiedOutside_self

/-- The contraction of an ideal `Q` over `p` along an algebra homomorphism lies over `p`. -/
theorem liesOver_comap_algHom {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra A C] (i : B →ₐ[A] C) (p : Ideal A) (Q : Ideal C) [hQ : Q.LiesOver p] :
    (Q.comap i).LiesOver p := by
  refine ⟨hQ.over.trans ?_⟩
  ext x
  change algebraMap A C x ∈ Q ↔ i (algebraMap A B x) ∈ Q
  rw [i.commutes]

section Finite

variable [NumberField K]

/-- A finite extension of number fields is unramified at all finite places if and only if the
extension of rings of integers is formally unramified, that is, has no relative differentials. -/
theorem forall_isUnramifiedIn_iff_formallyUnramified [FiniteDimensional K E] :
    (∀ v : HeightOneSpectrum (𝓞 K), IsUnramifiedIn (𝓞 E) v.asIdeal) ↔
      FormallyUnramified (𝓞 K) (𝓞 E) := by
  have := NumberField.of_module_finite K E
  rw [formallyUnramified_iff_forall]
  refine ⟨fun h ⟨Q, hQ⟩ ↦ ?_, fun h v Q hQ _ ↦ h ⟨Q, hQ⟩⟩
  rcases eq_or_ne Q ⊥ with rfl | hQ0
  · exact isUnramifiedAt_bot
  · exact h ⟨Q.under (𝓞 K), inferInstance, Q.under_ne_bot _ hQ0⟩ Q hQ inferInstance

/-- A finite extension is everywhere unramified if and only if the extension of rings of integers is
formally unramified and all infinite places are unramified. -/
theorem isEverywhereUnramified_iff_formallyUnramified [FiniteDimensional K E] :
    IsEverywhereUnramified K E ↔
      FormallyUnramified (𝓞 K) (𝓞 E) ∧ IsUnramifiedAtInfinitePlaces K E :=
  and_congr_left' forall_isUnramifiedIn_iff_formallyUnramified

/-- A finite extension is everywhere unramified if and only if each nonzero prime ideal of the ring
of integers of `E` has ramification index `1` and each real place of `K` has only real places above
it. -/
theorem isEverywhereUnramified_iff_ramificationIdx [FiniteDimensional K E] :
    IsEverywhereUnramified K E ↔
      (∀ Q : HeightOneSpectrum (𝓞 E), Q.asIdeal.ramificationIdx (𝓞 K) = 1) ∧
        ∀ w : InfinitePlace E, (w.comap (algebraMap K E)).IsReal → w.IsReal := by
  have := NumberField.of_module_finite K E
  refine and_congr ⟨fun h Q ↦ ?_, fun h v ↦ ?_⟩ ⟨fun h w hw ↦ ?_, fun h ↦ ⟨fun w ↦ ?_⟩⟩
  · exact (h ⟨Q.asIdeal.under (𝓞 K), inferInstance,
      Q.asIdeal.under_ne_bot _ Q.ne_bot⟩).ramificationIdx_eq_one inferInstance
  · refine isUnramifiedIn_iff_forall_ramificationIdx_eq_one.2 fun Q hQ _ ↦ ?_
    exact h ⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  · exact (InfinitePlace.isUnramified_iff.1 (h.1 w)).resolve_right
      (InfinitePlace.not_isComplex_iff_isReal.2 hw)
  · rw [InfinitePlace.isUnramified_iff, ← InfinitePlace.not_isReal_iff_isComplex]
    exact or_iff_not_imp_right.2 fun hw ↦ h w (not_not.1 hw)

/-- An extension of `K` which embeds in a finite extension unramified outside `S` and `T` is
unramified outside `S` and `T`. This covers subextensions and isomorphic extensions. -/
theorem IsUnramifiedOutside.of_algHom [FiniteDimensional K F] (h : IsUnramifiedOutside S T F)
    (f : E →ₐ[K] F) : IsUnramifiedOutside S T E := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have : FiniteDimensional K E := FiniteDimensional.of_injective f.toLinearMap f.injective
  have := NumberField.of_module_finite K E
  have := NumberField.of_module_finite K F
  refine ⟨fun v hv P hP hPv ↦ ?_, fun v hv w hw ↦ ?_⟩
  · have := hP.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P)
    obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) P
    have := Ideal.LiesOver.trans Q P v.asIdeal
    have := h.1 v hv Q hQ.isPrime this
    exact IsUnramifiedAt.of_liesOver (𝓞 K) P Q
  · obtain ⟨w', rfl⟩ := InfinitePlace.comap_surjective (K := F) w
    refine (h.2 v hv w' ?_).comap E
    rw [← hw, ← InfinitePlace.comap_comp, ← IsScalarTower.algebraMap_eq]

variable {Ω : Type*} [Field Ω] [Algebra K Ω]

/-- **The compositum theorem.** The compositum of two finite extensions which are unramified outside
given sets of places is unramified outside these sets. -/
theorem IsUnramifiedOutside.sup {E F : IntermediateField K Ω} [FiniteDimensional K E]
    [FiniteDimensional K F] (hE : IsUnramifiedOutside S T E) (hF : IsUnramifiedOutside S T F) :
    IsUnramifiedOutside S T ↥(E ⊔ F) := by
  refine ⟨fun v hv Q hQ _ ↦ ?_, fun v hv w hw ↦ isUnramified_sup E F w (hE.2 v hv _ ?_)
    (hF.2 v hv _ ?_)⟩
  · exact isUnramifiedAt_sup E F Q
      (hE.1 v hv _ inferInstance (liesOver_comap_algHom _ v.asIdeal Q))
      (hF.1 v hv _ inferInstance (liesOver_comap_algHom _ v.asIdeal Q))
  · rw [← InfinitePlace.comap_comp, AlgHom.comp_algebraMap, hw]
  · rw [← InfinitePlace.comap_comp, AlgHom.comp_algebraMap, hw]

/-- The compositum of finitely many finite extensions which are unramified outside given sets of
places is finite and unramified outside these sets. The empty compositum is `K`. -/
theorem IsUnramifiedOutside.finset_sup {ι : Type*} (s : Finset ι) (E : ι → IntermediateField K Ω)
    (h : ∀ i ∈ s, FiniteDimensional K (E i) ∧ IsUnramifiedOutside S T (E i)) :
    FiniteDimensional K ↥(s.sup E) ∧ IsUnramifiedOutside S T ↥(s.sup E) := by
  refine Finset.sup_induction (p := fun L : IntermediateField K Ω ↦
    FiniteDimensional K L ∧ IsUnramifiedOutside S T L) ?_ ?_ h
  · exact ⟨inferInstance,
      isUnramifiedOutside_self.of_algHom (IntermediateField.botEquiv K Ω).toAlgHom⟩
  · rintro L ⟨_, hL⟩ M ⟨_, hM⟩
    exact ⟨inferInstance, hL.sup hM⟩

/-- **The normal closure.** Let `E` be a finite extension which is unramified outside given sets of
places. Then the normal closure of `E` in an arbitrary extension `Ω` of `K`, that is, the compositum
of the images of all `K`-embeddings of `E` in `Ω`, is unramified outside these sets. -/
theorem IsUnramifiedOutside.normalClosure [FiniteDimensional K E] (h : IsUnramifiedOutside S T E)
    (Ω : Type*) [Field Ω] [Algebra K Ω] :
    IsUnramifiedOutside S T (normalClosure K E Ω) := by
  have := Fintype.ofFinite (E →ₐ[K] Ω)
  rw [normalClosure_def, ← Finset.sup_univ_eq_iSup]
  refine (IsUnramifiedOutside.finset_sup _ _ fun f _ ↦ ⟨?_, ?_⟩).2
  · exact Module.Finite.of_surjective (AlgEquiv.ofInjectiveField f).toLinearMap
      (AlgEquiv.ofInjectiveField f).surjective
  · exact h.of_algHom (AlgEquiv.ofInjectiveField f).symm.toAlgHom

/-! ### Everywhere unramified extensions -/

/-- An extension of `K` which embeds in a finite everywhere unramified extension is everywhere
unramified. -/
theorem IsEverywhereUnramified.of_algHom [FiniteDimensional K F] (h : IsEverywhereUnramified K F)
    (f : E →ₐ[K] F) : IsEverywhereUnramified K E :=
  isUnramifiedOutside_empty_iff.1 ((isUnramifiedOutside_empty_iff.2 h).of_algHom f)

/-- The compositum of two finite everywhere unramified extensions is everywhere unramified. -/
theorem IsEverywhereUnramified.sup {E F : IntermediateField K Ω} [FiniteDimensional K E]
    [FiniteDimensional K F] (hE : IsEverywhereUnramified K E) (hF : IsEverywhereUnramified K F) :
    IsEverywhereUnramified K ↥(E ⊔ F) :=
  isUnramifiedOutside_empty_iff.1
    ((isUnramifiedOutside_empty_iff.2 hE).sup (isUnramifiedOutside_empty_iff.2 hF))

/-- The normal closure of a finite everywhere unramified extension in an arbitrary extension `Ω` of
`K` is everywhere unramified. -/
theorem IsEverywhereUnramified.normalClosure [FiniteDimensional K E]
    (h : IsEverywhereUnramified K E) (Ω : Type*) [Field Ω] [Algebra K Ω] :
    IsEverywhereUnramified K (normalClosure K E Ω) :=
  isUnramifiedOutside_empty_iff.1 ((isUnramifiedOutside_empty_iff.2 h).normalClosure Ω)

end Finite

end MaximalUnramified
