module

public import GmrNonabelian.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Tactic

@[expose] public section
namespace GmrNonabelian

open Finset

variable {α β γ : Type*} [Fintype α] [DecidableEq β]

theorem mass_nonneg {q : α → ℝ} (hq : IsLaw q) (f : α → β) (b : β) :
    0 ≤ mass q f b := by
  exact sum_nonneg fun x _ => by split <;> first | exact hq.1 _ | rfl

theorem sum_mass_mul (q : α → ℝ) (f : α → β) (v : β → ℝ) :
    ∑ b ∈ univ.image f, mass q f b * v b = ∑ x, q x * v (f x) := by
  simp only [mass, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [ite_mul, eq_comm]

theorem sum_mass {q : α → ℝ} (hq : IsLaw q) (f : α → β) :
    ∑ b ∈ univ.image f, mass q f b = 1 := by
  simpa using (sum_mass_mul q f (fun _ => 1)).trans (by simpa using hq.2)

private theorem tangent {p w : ℝ} (hp : 0 ≤ p) (hw : 0 < w) :
    -(p * Real.logb 2 p) ≤ -(p * Real.logb 2 w) + (w - p)/Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases hp.eq_or_lt with rfl | hp
  · simp [div_nonneg hw.le hl.le]
  · have h := Real.log_le_sub_one_of_pos (div_pos hw hp)
    rw [Real.log_div hw.ne' hp.ne'] at h
    have hh := mul_le_mul_of_nonneg_right h hp.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne', one_mul] at hh
    unfold Real.logb
    field_simp [hl.ne']
    nlinarith

theorem entropy_le_cross {q : α → ℝ} (hq : IsLaw q) (f : α → β) (w : β → ℝ)
    (hw : ∀ b ∈ univ.image f, 0 < w b) (hs : ∑ b ∈ univ.image f, w b = 1) :
    entropy q f ≤ -(∑ x, q x * Real.logb 2 (w (f x))) := by
  calc
    _ ≤ ∑ b ∈ univ.image f,
        (-(mass q f b * Real.logb 2 (w b)) + (w b - mass q f b)/Real.log 2) :=
      sum_le_sum (fun b hb => tangent (mass_nonneg hq f b) (hw b hb))
    _ = _ := by rw [sum_add_distrib, sum_neg_distrib, ← sum_div, sum_sub_distrib,
      hs, sum_mass hq, sub_self, zero_div, add_zero, sum_mass_mul]

theorem entropy_le_cross_sub {q : α → ℝ} (hq : IsLaw q) (f : α → β) (w : β → ℝ)
    (hw : ∀ b ∈ univ.image f, 0 ≤ w b)
    (hz : ∀ b ∈ univ.image f, w b = 0 → mass q f b = 0)
    (hs : ∑ b ∈ univ.image f, w b ≤ 1) :
    entropy q f ≤ -(∑ x, q x * Real.logb 2 (w (f x))) := by
  calc
    _ ≤ ∑ b ∈ univ.image f,
        (-(mass q f b * Real.logb 2 (w b)) + (w b - mass q f b)/Real.log 2) := by
      apply sum_le_sum
      intro b hb
      rcases (hw b hb).eq_or_lt with h | h
      · simp [hz b hb h.symm,h.symm]
      · exact tangent (mass_nonneg hq f b) h
    _ ≤ _ := by
      rw [sum_add_distrib, sum_neg_distrib, ← sum_div, sum_sub_distrib, sum_mass hq,
        sum_mass_mul]
      exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs)
        (Real.log_pos (by norm_num)).le)

theorem entropy_eq_cross (q : α → ℝ) (f : α → β) (w : β → ℝ)
    (h : ∀ b ∈ univ.image f, mass q f b = w b) :
    entropy q f = -(∑ x, q x * Real.logb 2 (w (f x))) := by
  rw [← sum_mass_mul q f (fun b => Real.logb 2 (w b)), entropy, ← sum_neg_distrib]
  exact sum_congr rfl fun b hb => by rw [h b hb]

theorem weighted_split {q : α → ℝ} (hq : IsLaw q) (g : α → Bool) (v₀ v₁ : ℝ) :
    ∑ x, q x * (if g x then v₁ else v₀) =
      (1 - mass q g true) * v₀ + mass q g true * v₁ := by
  have hx (x : α) : q x * (if g x then v₁ else v₀) =
      q x * v₀ + (if g x = true then q x else 0) * (v₁ - v₀) := by
    cases g x <;> simp; ring
  simp_rw [hx]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, hq.2, ← mass]
  ring

theorem entropy_continuous (f : α → β) : Continuous (fun q : α → ℝ => entropy q f) := by
  unfold entropy
  apply continuous_finsetSum
  intro b _
  have hm : Continuous (fun q : α → ℝ => mass q f b) := by
    unfold mass
    apply continuous_finsetSum
    intro x _
    split <;> fun_prop
  have hid (p : ℝ) : -(p * Real.logb 2 p) = Real.negMulLog p / Real.log 2 := by
    simp [Real.negMulLog, Real.logb]; ring
  simpa only [hid, Function.comp_apply] using ((Real.continuous_negMulLog.comp hm).div_const (Real.log 2))

theorem binary_gap_positive (ε : ℝ) (h₀ : 0 < ε) (h₁ : ε < 1/17) :
    4*ε < binaryEntropy ε := by
  have hlog := Real.logb_lt_logb (b := 2) (by norm_num) h₀
    (show ε < ((2:ℝ)^4)⁻¹ by norm_num at *; linarith)
  rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
  have hsmall := Real.logb_neg (b := 2) (by norm_num) (show 0 < 1-ε by linarith)
    (show 1-ε < 1 by linarith)
  have hneg := mul_neg_of_pos_of_neg (show 0 < 1-ε by linarith) hsmall
  unfold binaryEntropy
  norm_num at hlog
  nlinarith [mul_lt_mul_of_pos_left hlog h₀]

end GmrNonabelian
end
