import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

/-!
# Base change of heights: the infinite places

Blueprint `docs/blueprint/height-base-change.md`, step H1. For an extension `L/K` of number
fields, the infinite places `w` of `L` over a place `v` of `K` have `Σ mult w = [L:K]·mult v`
(`sum_mult_fiber`), so products over the infinite places of `L` of functions of `w|_K` are the
`[L:K]`-th powers of the products over `K` (`prod_infinitePlace_comap`).
-/

open Finset

namespace Matveev

namespace HeightBaseChange

open NumberField NumberField.InfinitePlace

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

lemma liesOver_iff_comap (w : InfinitePlace L) (v : InfinitePlace K) :
    w.LiesOver v ↔ w.comap (algebraMap K L) = v := by
  rw [InfinitePlace.LiesOver, AbsoluteValue.liesOver_iff]
  constructor
  · intro h; ext x
    rw [comap_apply]
    exact (congrArg (fun u : AbsoluteValue K ℝ ↦ u x) h).symm.trans rfl |>.symm
  · intro h; subst h; ext x; rfl

variable [NumberField K] [NumberField L]

open scoped Classical in
/-- `Σ_{w ∣ v} mult w = [L:K]·mult v`. -/
lemma sum_mult_fiber (v : InfinitePlace K) :
    ∑ w ∈ univ.filter (fun w : InfinitePlace L ↦ w.comap (algebraMap K L) = v), w.mult =
      Module.finrank K L * v.mult := by
  classical
  have key := unramifiedPlacesOver_ncard_add_eq_finrank L v
  set s := univ.filter (fun w : InfinitePlace L ↦ w.comap (algebraMap K L) = v)
  have hu : (unramifiedPlacesOver L v).ncard = (s.filter fun w ↦ w.IsUnramified K).card := by
    rw [← Set.ncard_coe_finset]; congr 1
    ext w; simp [s, unramifiedPlacesOver, liesOver_iff_comap]
  have hr : (ramifiedPlacesOver L v).ncard = (s.filter fun w ↦ ¬ w.IsUnramified K).card := by
    rw [← Set.ncard_coe_finset]; congr 1
    ext w; simp [s, ramifiedPlacesOver, liesOver_iff_comap, IsRamified]
  rw [hu, hr] at key
  rw [← sum_filter_add_sum_filter_not s fun w ↦ w.IsUnramified K]
  have h1 : ∑ w ∈ s.filter (fun w ↦ w.IsUnramified K), w.mult =
      (s.filter fun w ↦ w.IsUnramified K).card * v.mult := by
    rw [card_eq_sum_ones, sum_mul, one_mul]
    refine sum_congr rfl fun w hw ↦ ?_
    simp only [mem_filter, s, mem_univ, true_and] at hw
    rw [← hw.1]; exact hw.2.symm
  have h2 : ∑ w ∈ s.filter (fun w ↦ ¬ w.IsUnramified K), w.mult =
      (s.filter fun w ↦ ¬ w.IsUnramified K).card * 2 := by
    rw [card_eq_sum_ones, sum_mul, one_mul]
    refine sum_congr rfl fun w hw ↦ ?_
    simp only [mem_filter, s, mem_univ, true_and] at hw
    exact mult_isComplex ⟨w, (isRamified_iff.1 hw.2).1⟩
  rw [h1, h2]
  rcases v.isReal_or_isComplex with hv | hv
  · rw [mult, if_pos hv] at *; linarith
  · have h0 : (s.filter fun w ↦ ¬ w.IsUnramified K).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro w hw hram
      simp only [s, mem_filter, mem_univ, true_and] at hw
      have := (isRamified_iff.1 hram).2
      rw [hw] at this
      exact not_isReal_iff_isComplex.mpr hv this
    rw [h0] at key ⊢
    rw [mult, if_neg (not_isReal_iff_isComplex.mpr hv)]
    linarith

/-- `∏_w g(w|_K)^{mult w} = (∏_v g(v)^{mult v})^{[L:K]}`. -/
lemma prod_infinitePlace_comap {M : Type*} [CommMonoid M] (g : InfinitePlace K → M) :
    ∏ w : InfinitePlace L, g (w.comap (algebraMap K L)) ^ w.mult =
      (∏ v : InfinitePlace K, g v ^ v.mult) ^ Module.finrank K L := by
  classical
  rw [← prod_fiberwise univ (fun w : InfinitePlace L ↦ w.comap (algebraMap K L)), ← prod_pow]
  refine prod_congr rfl fun v _ ↦ ?_
  have : ∏ w ∈ univ.filter (fun w : InfinitePlace L ↦ w.comap (algebraMap K L) = v),
      g (w.comap (algebraMap K L)) ^ w.mult =
      ∏ w ∈ univ.filter (fun w : InfinitePlace L ↦ w.comap (algebraMap K L) = v), g v ^ w.mult :=
    prod_congr rfl fun w hw ↦ by rw [(mem_filter.1 hw).2]
  rw [this, prod_pow_eq_pow_sum, sum_mult_fiber, ← pow_mul, mul_comm]

end HeightBaseChange

end Matveev
