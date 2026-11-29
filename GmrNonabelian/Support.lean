module

public import GmrNonabelian.Entropy

@[expose] public section
namespace GmrNonabelian

open Finset
variable {α β γ : Type*} [Fintype α] [DecidableEq β] [DecidableEq γ]

theorem mass_outside (q : α → ℝ) (f : α → β) {b : β} (h : b ∉ univ.image f) :
    mass q f b = 0 := by
  apply sum_eq_zero
  intro x _
  simp [show f x ≠ b from fun e => h (e ▸ mem_image_of_mem f (mem_univ x))]

theorem atom_le_mass {q : α → ℝ} (hq : IsLaw q) (f : α → β) (x : α) :
    q x ≤ mass q f (f x) := by
  unfold mass
  simpa using (single_le_sum (f := fun t => if f t = f x then q t else 0)
    (fun t _ => by split <;> first | exact hq.1 _ | rfl) (mem_univ x))

theorem push_law [Fintype β] {q : α → ℝ} (hq : IsLaw q) (f : α → β) :
    IsLaw (mass q f) := by
  refine ⟨mass_nonneg hq f,?_⟩
  rw [← sum_mass hq f]
  exact (sum_subset (subset_univ _) (fun y _ hy => mass_outside q f hy)).symm

theorem mass_comp [Fintype β] (q : α → ℝ) (f : α → β) (g : β → γ) (z : γ) :
    mass (mass q f) g z = mass q (g ∘ f) z := by
  calc
    _ = ∑ y ∈ univ.image f, mass q f y * (if g y = z then 1 else 0) := by
      change (∑ y, if g y = z then mass q f y else 0) = _
      simp_rw [mul_ite, mul_one, mul_zero]
      exact (sum_subset (subset_univ _) (fun y _ hy => by simp [mass_outside q f hy])).symm
    _ = _ := by rw [sum_mass_mul]; simp [mass, mul_ite, Function.comp_apply]

theorem condEntropy_le_log_card {q : α → ℝ} (hq : IsLaw q) (f : α → β) (g : α → γ)
    (T : γ → Finset β) (hT : ∀ x, f x ∈ T (g x)) (N : ℕ) (hN : 0 < N)
    (hc : ∀ y, (T y).card ≤ N) :
    condEntropy q f g ≤ Real.logb 2 N := by
  let F (x : α) := (g x, f x)
  let S := univ.image F
  let R := univ.image g
  let w (z : γ × β) := mass q g z.1 / N
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm (z : γ × β) : mass q F z ≤ mass q g z.1 := by
    apply sum_le_sum
    intro x _
    by_cases he : F x = z
    · simp [he, show g x = z.1 from congrArg Prod.fst he]
    · simp [he]
      split <;> first | exact hq.1 _ | rfl
  have hfiber (y : γ) : (S.filter (fun z => z.1 = y)).card ≤ N := by
    apply le_trans _ (hc y)
    apply card_le_card_of_injOn Prod.snd
    · intro z hz
      obtain ⟨hm,hy⟩ := mem_filter.mp hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hm
      exact hy ▸ hT x
    · intro a ha b hb he
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he
  have hs : ∑ z ∈ S, w z ≤ 1 := by
    have hj {z} (hz : z ∈ S) : z.1 ∈ R := by
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact mem_image_of_mem _ (mem_univ x)
    rw [← sum_fiberwise_of_maps_to (fun z hz => hj hz)]
    calc
      _ ≤ ∑ y ∈ R, mass q g y := by
        apply sum_le_sum
        intro y _
        calc
          _ = (S.filter (fun z => z.1 = y)).card * (mass q g y / N) := by
            rw [← nsmul_eq_mul, ← sum_const]
            exact sum_congr rfl fun z hz => by simp [w,(mem_filter.mp hz).2]
          _ ≤ (N : ℝ) * (mass q g y / N) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber y) (div_nonneg (mass_nonneg hq g y) hn.le)
          _ = _ := by field_simp
      _ = _ := sum_mass hq g
  have h := entropy_le_cross_sub hq F w
    (fun z _ => div_nonneg (mass_nonneg hq g _) hn.le)
    (fun z _ hz => le_antisymm ((hm z).trans_eq ((div_eq_zero_iff.mp hz).resolve_right hn.ne')) (mass_nonneg hq F z)) hs
  have ht (x : α) : q x * Real.logb 2 (w (F x)) =
      q x * Real.logb 2 (mass q g (g x)) - q x * Real.logb 2 N := by
    by_cases he : mass q g (g x) = 0
    · have hx : q x = 0 := le_antisymm ((atom_le_mass hq g x).trans_eq he) (hq.1 _)
      simp [hx]
    · simp [w,F,Real.logb_div he hn.ne',mul_sub]
  simp_rw [ht] at h
  rw [sum_sub_distrib, ← sum_mul, hq.2, one_mul] at h
  have he := entropy_eq_cross q g (mass q g) (fun _ _ => rfl)
  change entropy q F - entropy q g ≤ _
  linarith

end GmrNonabelian
end
