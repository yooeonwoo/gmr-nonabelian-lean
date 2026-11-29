module

public import GmrNonabelian.Averages

@[expose] public section
namespace GmrNonabelian.Types

open Finset
variable {Ω Y T : Type*} [Fintype Ω] [DecidableEq Y] [Fintype T]

theorem cover_entropy {q : Ω → ℝ} (hq : IsLaw q) (f : Ω → Y) (tag : Ω → T)
    (S : T → Finset Y) (hs : ∀ x, f x ∈ S (tag x)) :
    entropy q f ≤ Real.logb 2 (Fintype.card T) + expect q (fun x => Real.logb 2 (S (tag x)).card) := by
  have hΩ : Nonempty Ω := by
    by_contra! h
    simpa using hq.2
  have ht : (0 : ℝ) < Fintype.card T := by
    have : Nonempty T := hΩ.map tag
    exact_mod_cast Fintype.card_pos
  let w (y : Y) := (∑ t, if y ∈ S t then ((S t).card : ℝ)⁻¹ else 0) / Fintype.card T
  have hx (x : Ω) : ((S (tag x)).card : ℝ)⁻¹ / Fintype.card T ≤ w (f x) := by
    apply div_le_div_of_nonneg_right _ ht.le
    have h := single_le_sum (f := fun t => if f x ∈ S t then ((S t).card : ℝ)⁻¹ else 0)
      (fun t _ => by split <;> positivity) (mem_univ (tag x))
    simpa [hs x] using h
  have hpos (x : Ω) : (0 : ℝ) < (S (tag x)).card := by exact_mod_cast card_pos.mpr ⟨_,hs x⟩
  have hw (y) (hy : y ∈ univ.image f) : 0 < w y := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact (div_pos (inv_pos.mpr (hpos x)) ht).trans_le (hx x)
  have hwSum : ∑ y ∈ univ.image f, w y ≤ 1 := by
    simp only [w,← sum_div]
    rw [div_le_one₀ ht,sum_comm]
    calc
      _ ≤ ∑ _t : T, (1:ℝ) := by
        apply sum_le_sum
        intro t _
        rw [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul]
        have hc : ((univ.image f).filter (fun y => y ∈ S t)).card ≤ (S t).card :=
          card_le_card (fun y hy => (mem_filter.mp hy).2)
        rcases Nat.eq_zero_or_pos (S t).card with he | he
        · simp [he]
        · rw [← div_eq_mul_inv,div_le_one₀ (by exact_mod_cast he)]
          exact_mod_cast hc
      _ = _ := by simp
  apply (entropy_le_cross_sub hq f w (fun y hy => (hw y hy).le)
    (fun y hy he => False.elim ((hw y hy).ne' he)) hwSum).trans
  have h := expect_mono hq (f := fun x => -(Real.logb 2 (S (tag x)).card + Real.logb 2 (Fintype.card T)))
    (g := fun x => Real.logb 2 (w (f x))) (fun x _ => by
      have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (div_pos (inv_pos.mpr (hpos x)) ht) (hx x)
      rw [Real.logb_div (inv_ne_zero (hpos x).ne') ht.ne',Real.logb_inv] at hl
      linarith)
  have e : expect q (fun x => -(Real.logb 2 (S (tag x)).card + Real.logb 2 (Fintype.card T))) =
      -(expect q (fun x => Real.logb 2 (S (tag x)).card) + Real.logb 2 (Fintype.card T)) := by
    simp only [expect,mul_neg,sum_neg_distrib,mul_add,sum_add_distrib,← sum_mul,hq.2,one_mul]
  rw [e] at h
  change -expect q _ ≤ _
  linarith

end GmrNonabelian.Types
end
