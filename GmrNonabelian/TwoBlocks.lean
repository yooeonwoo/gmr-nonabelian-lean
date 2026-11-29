module

public import GmrNonabelian.Entropy

@[expose] public section
namespace GmrNonabelian
namespace TwoBlocks

open Finset

variable {α β : Type*} [Fintype α] [DecidableEq β]

def counts (f : α → β) (tag : β → Bool) (a b : ℕ) : Prop :=
  ∀ c : Bool, ((univ.image f).filter (fun y => tag y = c)).card = 2^(if c then b else a)

noncomputable def weight (ε : ℝ) (a b : ℕ) (t : Bool) : ℝ :=
  if t then ε/2^b else (1-ε)/2^a

noncomputable def value (ε : ℝ) (a b : ℕ) := binaryEntropy ε + (1-ε)*a + ε*b

private theorem normalized {f : α → β} {tag : β → Bool} {a b : ℕ}
    (h : counts f tag a b) (ε : ℝ) :
    ∑ y ∈ univ.image f, weight ε a b (tag y) = 1 := by
  simp only [weight, sum_ite, sum_const, nsmul_eq_mul, Bool.not_eq_true]
  rw [h true, h false]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  ring

omit [DecidableEq β] in
private theorem split_cross {q : α → ℝ} (hq : IsLaw q) (f : α → β) (tag : β → Bool)
    (a b : ℕ) (ε : ℝ) (h₀ : 0 < ε) (h₁ : ε < 1) :
    -(∑ x, q x * Real.logb 2 (weight ε a b (tag (f x)))) =
      -(1-mass q (tag ∘ f) true)*(Real.logb 2 (1-ε) - a) -
        mass q (tag ∘ f) true*(Real.logb 2 ε - b) := by
  have h (x : α) : Real.logb 2 (weight ε a b (tag (f x))) =
      (if (tag ∘ f) x then Real.logb 2 ε - b else Real.logb 2 (1-ε) - a) := by
    cases hx : tag (f x) <;> simp [Function.comp_apply, hx, weight, Real.logb_div,
      ne_of_gt (sub_pos.mpr h₁), h₀.ne', Real.logb_pow]
  simp_rw [h]
  rw [weighted_split hq]
  ring

theorem upper {q : α → ℝ} (hq : IsLaw q) (f : α → β) (tag : β → Bool)
    (a b : ℕ) (hab : a ≤ b) (hc : counts f tag a b) (ε : ℝ)
    (h₀ : 0 < ε) (hhalf : ε < 1/2) (ht : mass q (tag ∘ f) true ≤ ε) :
    entropy q f ≤ value ε a b := by
  have h₁ : ε < 1 := by linarith
  have hw (y : β) : 0 < weight ε a b (tag y) := by
    unfold weight
    split <;> positivity
  apply (entropy_le_cross hq f _ (fun y _ => hw y) (normalized hc ε)).trans
  rw [split_cross hq f tag a b ε h₀ h₁]
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) h₀ (show ε ≤ 1-ε by linarith)
  have hba : (a : ℝ) ≤ b := by exact_mod_cast hab
  unfold value binaryEntropy
  nlinarith [mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ (Real.logb 2 (1-ε)-a) - (Real.logb 2 ε-b) by linarith)]

theorem attain {q : α → ℝ} (hq : IsLaw q) (f : α → β) (tag : β → Bool)
    (a b : ℕ) (ε : ℝ) (h₀ : 0 < ε) (h₁ : ε < 1)
    (ht : mass q (tag ∘ f) true = ε)
    (h : ∀ y ∈ univ.image f, mass q f y = weight ε a b (tag y)) :
    entropy q f = value ε a b := by
  rw [entropy_eq_cross q f _ h, split_cross hq f tag a b ε h₀ h₁, ht]
  unfold value binaryEntropy
  ring

end TwoBlocks
end GmrNonabelian
end
