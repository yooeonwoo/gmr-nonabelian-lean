module

public import GmrNonabelian.Support
public import GmrNonabelian.Couplings

@[expose] public section
namespace GmrNonabelian

open Finset

namespace Types

variable {α β γ : Type*} [Fintype α]

noncomputable def expect (q h : α → ℝ) := ∑ x, q x * h x

noncomputable def uniform (α : Type*) [Fintype α] (_ : α) : ℝ := (Fintype.card α : ℝ)⁻¹

theorem uniform_law [Nonempty α] : IsLaw (uniform α) := by
  have h : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  exact ⟨fun _ => inv_nonneg.mpr h.le, by simp [uniform,h.ne']⟩

theorem expect_const {q : α → ℝ} (hq : IsLaw q) (c : ℝ) : expect q (fun _ => c) = c := by
  simp [expect,← sum_mul,hq.2]

theorem expect_add (q h k : α → ℝ) :
    expect q (fun x => h x + k x) = expect q h + expect q k := by simp [expect,mul_add,sum_add_distrib]

theorem expect_sub (q h k : α → ℝ) :
    expect q (fun x => h x - k x) = expect q h - expect q k := by simp [expect,mul_sub,sum_sub_distrib]

theorem expect_scale (q h : α → ℝ) (c : ℝ) :
    expect q (fun x => c * h x) = c * expect q h := by
  simp [expect,Finset.mul_sum,mul_left_comm]

theorem expect_mono {q : α → ℝ} (hq : IsLaw q) {f g : α → ℝ}
    (h : ∀ x, 0 < q x → f x ≤ g x) : expect q f ≤ expect q g := by
  apply sum_le_sum
  intro x _
  rcases (hq.1 x).eq_or_lt with he | he
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left (h x he) he.le

theorem expect_ind [DecidableEq β] (q : α → ℝ) (f : α → β) (y : β) :
    expect q (fun x => if f x = y then 1 else 0) = mass q f y := by simp [expect,mass,mul_ite]

theorem expect_push [Fintype β] [DecidableEq β] (q : α → ℝ) (f : α → β) (h : β → ℝ) :
    expect (mass q f) h = expect q (h ∘ f) := by
  calc
    _ = ∑ y ∈ univ.image f, mass q f y * h y :=
      (sum_subset (subset_univ _) (fun y _ hy => by simp [mass_outside q f hy])).symm
    _ = _ := sum_mass_mul q f h

noncomputable def mix (q : α → ℝ) (r : α → β → ℝ) (y : β) := expect q (fun x => r x y)

theorem expect_mix [Fintype β] (q : α → ℝ) (r : α → β → ℝ) (h : β → ℝ) :
    expect (mix q r) h = expect q (fun x => expect (r x) h) := by
  simp only [expect,mix,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem mix_law [Fintype β] {q : α → ℝ} (hq : IsLaw q) {r : α → β → ℝ}
    (hr : ∀ x, IsLaw (r x)) : IsLaw (mix q r) := by
  refine ⟨fun y => sum_nonneg (fun x _ => mul_nonneg (hq.1 _) ((hr x).1 _)),?_⟩
  have h := expect_mix q r (fun _ => 1)
  simpa [expect,mix, (hr _).2,hq.2] using h

theorem mix_pos {q : α → ℝ} (hq : IsLaw q) {r : α → β → ℝ} (hr : ∀ x y, 0 ≤ r x y)
    {x : α} {y : β} (hx : 0 < q x) (hy : 0 < r x y) : 0 < mix q r y :=
  (mul_pos hx hy).trans_le (single_le_sum (f := fun a => q a * r a y)
    (fun a _ => mul_nonneg (hq.1 a) (hr a _)) (mem_univ x))

theorem entropy_as_expect [DecidableEq β] (q : α → ℝ) (f : α → β) :
    entropy q f = -expect q (fun x => Real.logb 2 (mass q f (f x))) :=
  entropy_eq_cross q f _ (fun _ _ => rfl)

noncomputable def iid {I : Type*} [Fintype I] (q : α → ℝ) (x : I → α) := ∏ j, q (x j)

theorem iid_law {I : Type*} [Fintype I] [DecidableEq I] {q : α → ℝ} (hq : IsLaw q) :
    IsLaw (iid (I := I) q) := by
  refine ⟨fun x => prod_nonneg (fun _ _ => hq.1 _),?_⟩
  simp only [iid, ← Fintype.prod_sum,hq.2,prod_const_one]

theorem iid_push {I : Type*} [Fintype I] [DecidableEq I] [DecidableEq β]
    (q : α → ℝ) (f : α → β) (y : I → β) :
    mass (iid q) (fun x j => f (x j)) y = iid (mass q f) y := by
  change (∑ x : I → α, if (fun j => f (x j)) = y then ∏ j, q (x j) else 0) =
    ∏ j, ∑ a, if f a = y j then q a else 0
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  by_cases he : (fun j => f (x j)) = y
  · simp [show ∀ j, f (x j) = y j from congrFun he]
  · have hx : ¬ ∀ j, f (x j) = y j := fun h => he (funext h)
    obtain ⟨j,hj⟩ := Classical.not_forall.mp hx
    simp only [he, ↓reduceIte]
    exact (prod_eq_zero (mem_univ j) (by simp [hj])).symm

theorem iid_coordinate {I : Type*} [Fintype I] [DecidableEq I] [DecidableEq α]
    {q : α → ℝ} (hq : IsLaw q) (j : I) (a : α) : mass (iid q) (fun x => x j) a = q a := by
  let r (i : I) (b : α) := if i = j ∧ b ≠ a then 0 else q b
  have h (x : I → α) : (if x j = a then iid q x else 0) = ∏ i, r i (x i) := by
    by_cases he : x j = a
    · simp only [he, ↓reduceIte,iid]
      apply prod_congr rfl
      intro i _
      by_cases e : i = j <;> simp [r,e,he]
    · simp only [he, ↓reduceIte]
      exact (prod_eq_zero (mem_univ j) (by simp [r,he])).symm
  simp only [mass,h,← Fintype.prod_sum]
  rw [prod_eq_single j]
  · simp [r,ite_not]
  · intro i _ he
    simpa [r,he] using hq.2
  · simp

theorem expect_sum {I : Type*} [Fintype I] (q : α → ℝ) (h : α → I → ℝ) :
    expect q (fun x => ∑ j, h x j) = ∑ j, expect q (fun x => h x j) := by
  simp only [expect,mul_sum]
  rw [sum_comm]

theorem iid_entropy {I : Type*} [Fintype I] [DecidableEq I] [DecidableEq α]
    [DecidableEq β] {q : α → ℝ} (hq : IsLaw q) (f : α → β) :
    entropy (iid (I := I) q) (fun x j => f (x j)) = Fintype.card I * entropy q f := by
  rw [entropy_as_expect,entropy_as_expect q]
  have h (x : I → α) (hx : 0 < iid q x) :
      Real.logb 2 (mass (iid q) (fun z j => f (z j)) (fun j => f (x j))) =
        ∑ j, Real.logb 2 (mass q f (f (x j))) := by
    rw [iid_push,iid,Real.logb_prod]
    intro j _
    have hqj : q (x j) ≠ 0 := fun e => hx.ne' (prod_eq_zero (mem_univ j) e)
    exact ((lt_of_le_of_ne (hq.1 _) hqj.symm).trans_le (atom_le_mass hq f _)).ne'
  have e := (expect_mono (iid_law hq) (fun x hx => (h x hx).le)).antisymm
    (expect_mono (iid_law hq) (fun x hx => (h x hx).ge))
  rw [e,expect_sum]
  have hj (j : I) : expect (iid q) (fun x => Real.logb 2 (mass q f (f (x j)))) =
      expect q (fun a => Real.logb 2 (mass q f (f a))) := by
    have ep := (expect_push (iid q) (fun x => x j) (fun a => Real.logb 2 (mass q f (f a)))).symm
    rw [show mass (iid q) (fun x => x j) = q from funext (iid_coordinate hq j)] at ep
    exact ep
  simp [hj]

end Types
end GmrNonabelian
end
