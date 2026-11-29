module

public import GmrNonabelian.Entropy
public import Mathlib.Topology.Order.Compact

@[expose] public section
namespace GmrNonabelian

open Finset Fintype

variable {n : ℕ} {D : Fin n → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

theorem couplings_nonempty (p : ∀ i, D i → ℝ) (hp : ∀ i, IsLaw (p i)) :
    (couplings p).Nonempty := by
  refine ⟨fun x => ∏ i, p i (x i), ⟨fun x => prod_nonneg (fun i _ => (hp i).1 _), ?_⟩, ?_⟩
  · simp only [← Fintype.prod_sum, (hp _).2, prod_const_one]
  · intro i a
    let h (j : Fin n) (v : D j) : ℝ :=
      if (∀ e : j = i, e ▸ v = a) then p j v else 0
    have hx (x : ∀ i, D i) : (if x i = a then ∏ j, p j (x j) else 0) = ∏ j, h j (x j) := by
      by_cases e : x i = a
      · simp only [e, ↓reduceIte]
        apply Finset.prod_congr rfl
        intro j _
        simp [h, show ∀ t : j = i, t ▸ x j = a by rintro rfl; exact e]
      · simp only [e, ↓reduceIte]
        symm
        apply prod_eq_zero (mem_univ i)
        simp [h,e]
    simp only [mass,hx, ← Fintype.prod_sum]
    have hi : ∑ v, h i v = p i a := by simp [h]
    rw [Finset.prod_eq_single i,hi]
    · intro j _ hj
      simpa [h,hj] using (hp j).2
    · simp

theorem couplings_compact (p : ∀ i, D i → ℝ) : IsCompact (couplings p) := by
  have hc : IsClosed (couplings p) := by
    change IsClosed {q : (∀ i, D i) → ℝ | ((∀ x, 0 ≤ q x) ∧ (∑ x, q x) = 1) ∧
      ∀ i a, mass q (fun x => x i) a = p i a}
    apply IsClosed.inter
    · apply IsClosed.inter
      · change IsClosed {q : (∀ i, D i) → ℝ | ∀ x, 0 ≤ q x}
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
      · apply isClosed_eq _ continuous_const
        fun_prop
    · change IsClosed {q : (∀ i, D i) → ℝ | ∀ i a, mass q (fun x => x i) a = p i a}
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro i
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro a
      apply isClosed_eq _ continuous_const
      unfold mass
      apply continuous_finsetSum
      intro x _
      split <;> fun_prop
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : (∀ i, D i) → ℝ)) (b := 1)) hc
  intro q hq
  refine ⟨hq.1.1,fun x => ?_⟩
  exact (single_le_sum (fun y _ => hq.1.1 y) (mem_univ x)).trans_eq hq.1.2

theorem maximum_attained {p : ∀ i, D i → ℝ} (hp : ∀ i, IsLaw (p i))
    (F : ((∀ i, D i) → ℝ) → ℝ) (hF : Continuous F) :
    ∃ q ∈ couplings p, F q = maximum (couplings p) F ∧ ∀ r ∈ couplings p, F r ≤ F q := by
  obtain ⟨q,hq,h⟩ := (couplings_compact p).exists_isMaxOn (couplings_nonempty p hp) hF.continuousOn
  have hg : IsGreatest (F '' couplings p) (F q) :=
    ⟨⟨q,hq,rfl⟩,fun _ ⟨r,hr,e⟩ => e ▸ h hr⟩
  exact ⟨q,hq,hg.csSup_eq.symm,h⟩

theorem entropy_maxima_attained.{u} {n : ℕ} {G : Type u} [Group G] [DecidableEq G]
    (A : Fin n → Finset G) (p : ∀ i, A i → ℝ) (hp : ∀ i, IsLaw (p i)) :
    (∃ q ∈ couplings p, entropy q tupleProduct =
      maximum (couplings p) (fun r => entropy r tupleProduct)) ∧
    ∀ i, ∃ q ∈ couplings p, condEntropy q tupleProduct (fun x => x i) =
      maximum (couplings p) (fun r => condEntropy r tupleProduct (fun x => x i)) := by
  constructor
  · obtain ⟨q,hq,he,_⟩ := maximum_attained hp _ (entropy_continuous tupleProduct)
    exact ⟨q,hq,he⟩
  · intro i
    obtain ⟨q,hq,he,_⟩ := maximum_attained hp _ ((entropy_continuous
      (fun x : ∀ j, A j => (x i,tupleProduct x))).sub (entropy_continuous (fun x => x i)))
    exact ⟨q,hq,he⟩

end GmrNonabelian
end
