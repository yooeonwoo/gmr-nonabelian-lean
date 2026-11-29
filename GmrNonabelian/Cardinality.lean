module

public import GmrNonabelian.Counting

@[expose] public section
namespace GmrNonabelian

open scoped Pointwise
open Finset Fintype Counting

variable {m : ℕ}

private theorem marked_inj {b : Square} (hb : b ≠ .sr 2) :
    Function.Injective (markedWord m b) := by
  intro a c h
  cases a with
  | none =>
    cases c with
    | none => rfl
    | some j => exact False.elim (hb (by simpa [markedWord] using congrFun h j))
  | some i =>
    cases c with
    | none => exact False.elim (hb (by simpa [markedWord] using (congrFun h i).symm))
    | some j =>
      by_contra hn
      have hij : j ≠ i := fun e => hn (by simp [e])
      exact hb (by simpa [markedWord, hij] using (congrFun h i).symm)

theorem input_cardinalities (m : ℕ) :
    (setA m).card = 2^m ∧ (setD m).card = 2^m ∧
      (setB m).card = m+1 ∧ (setC m).card = m+1 := by
  have ha : endpointA.card = 2 := by decide
  have hd : endpointD.card = 2 := by decide
  simp [setA, setD, setB, setC, ha, hd, card_image_of_injective _ (marked_inj (by decide : (1 : Square) ≠ .sr 2)),
    card_image_of_injective _ (marked_inj (by decide : (.r 1 : Square) ≠ .sr 2))]

private theorem labels_both : image₂ (both (m := m)) univ univ = univ := by
  apply eq_univ_of_forall
  intro z
  cases z with
  | none => exact mem_image₂.mpr ⟨none, mem_univ _, none, mem_univ _, by simp [both]⟩
  | some p =>
    obtain ⟨i, ⟨⟩⟩ := p
    exact mem_image₂.mpr ⟨some i, mem_univ _, some i, mem_univ _, by simp [both]⟩

private theorem labels_first : image₂ (first (m := m)) univ univ = univ := by
  apply eq_univ_of_forall
  intro z
  cases z with
  | none => exact mem_image₂.mpr ⟨none, mem_univ _, none, mem_univ _, by simp [first]⟩
  | some p =>
    obtain ⟨i,t⟩ := p
    cases t
    · exact mem_image₂.mpr ⟨some i, mem_univ _, none, mem_univ _, by simp [first]⟩
    · exact mem_image₂.mpr ⟨some i, mem_univ _, some i, mem_univ _, by simp [first]⟩

private theorem labels_last : image₂ (last (m := m)) univ univ = univ := by
  exact (image₂_comm (fun _ _ => rfl) : image₂ last univ univ = image₂ first univ univ).trans labels_first

private theorem both_symm (u v : Pos m) : both u v = both v u := by
  by_cases h : u = v <;> simp [both, h, eq_comm]

private theorem labels_slice (u : Pos m) :
    image₂ both {u} univ = {none, u.map (·, ())} := by
  ext z
  simp only [mem_image₂, mem_singleton, exists_eq_left, mem_univ, true_and,
    mem_insert, mem_singleton]
  constructor
  · rintro ⟨v,rfl⟩
    by_cases h : u = v <;> simp [both, h]
  · rintro (rfl | rfl)
    · exact ⟨none, by cases u <;> simp [both]⟩
    · exact ⟨u, by simp [both]⟩

private theorem both_count (I J : Finset (Pos m)) :
    (setA m * I.image (markedWord m 1) * J.image (markedWord m (.r 1)) * setD m).card =
      (image₂ both I J).card * 4^m := by
  rw [setA, setD, full_expand]
  exact count_boxes _ _ (by decide) (by unfold Pairwise; decide) _

theorem product_cardinality (m : ℕ) :
    (setA m * setB m * setC m * setD m).card = (m+1)*4^m := by
  rw [setB, setC, both_count, labels_both]
  simp [Label]

private theorem end_counts (m : ℕ) :
    (setA m * setB m * setC m).card = (2*m+1)*2^m ∧
      (setB m * setC m * setD m).card = (2*m+1)*2^m := by
  have h1 : piFinset (fun _ : Fin m => (1 : Finset Square)) = 1 :=
    piFinset_singleton _
  have hf := first_expand (m := m) univ univ
  have hl := last_expand (m := m) univ univ
  rw [h1, mul_one, labels_first] at hf
  rw [h1, one_mul, labels_last] at hl
  constructor
  · rw [setA, setB, setC, hf, count_boxes firstBlocks 2 (by decide) (by unfold Pairwise; decide)]
    simp [Label, Nat.mul_comm]
  · rw [setB, setC, setD, hl, count_boxes lastBlocks 2 (by decide) (by unfold Pairwise; decide)]
    simp [Label, Nat.mul_comm]

private theorem mid_left (u : Pos m) :
    (setA m * {markedWord m 1 u} * setC m * setD m).card =
      (if u.isSome then 2 else 1) * 4^m := by
  have h := both_count (m := m) {u} univ
  rw [labels_slice] at h
  cases u <;> simpa [setC] using h

private theorem mid_right (u : Pos m) :
    (setA m * setB m * {markedWord m (.r 1) u} * setD m).card =
      (if u.isSome then 2 else 1) * 4^m := by
  have h := both_count (m := m) univ {u}
  have hs : image₂ both univ {u} = image₂ both {u} univ := by
    exact image₂_comm both_symm
  rw [hs, labels_slice] at h
  cases u <;> simpa [setB] using h

private theorem product_four {G : Type*} [Group G] [DecidableEq G] (A B C D : Finset G) :
    productSet (fourSets A B C D) = A * B * C * D := by
  simp [productSet, fourSets, List.ofFn_succ, mul_assoc]

private theorem fixed_four {G : Type*} [Group G] [DecidableEq G] (A B C D : Finset G)
    (a : G) (i : Fin 4) :
    productSet (Function.update (fourSets A B C D) i {a}) =
      (if i = 0 then {a} else A) * (if i = 1 then {a} else B) *
      (if i = 2 then {a} else C) * (if i = 3 then {a} else D) := by
  fin_cases i <;> simp [productSet, fourSets, List.ofFn_succ, Function.update, mul_assoc,
    Matrix.cons_val_fin_one]

private theorem setA_nonempty (m : ℕ) : (setA m).Nonempty := by
  apply card_pos.mp
  rw [(input_cardinalities m).1]
  positivity

private theorem setD_nonempty (m : ℕ) : (setD m).Nonempty := by
  apply card_pos.mp
  rw [(input_cardinalities m).2.1]
  positivity

theorem slice_cardinalities (m : ℕ) (hm : 1 ≤ m) :
    sliceMax (exampleSets m) 0 = (2*m+1)*2^m ∧
    sliceMax (exampleSets m) 1 = 2*4^m ∧
    sliceMax (exampleSets m) 2 = 2*4^m ∧
    sliceMax (exampleSets m) 3 = (2*m+1)*2^m := by
  have ⟨hf,hl⟩ := end_counts m
  let j : Fin m := ⟨0,hm⟩
  have hmids (f : Pos m → ℕ) (h : ∀ u, f u = (if u.isSome then 2 else 1)*4^m) :
      univ.sup f = 2*4^m := by
    apply le_antisymm
    · apply Finset.sup_le
      intro u _
      rw [h]
      split <;> omega
    · exact le_sup_of_le (mem_univ (some j)) (by rw [h]; rfl)
  have hleft (a : Fin m → Square) :
      (({a} : Finset _) * setB m * setC m * setD m).card = (2*m+1)*2^m := by
    rwa [mul_assoc, mul_assoc, card_singleton_mul, ← mul_assoc]
  simp only [sliceMax, exampleSets, fixed_four]
  norm_num [fourSets, hleft, hf, sup_const (setA_nonempty m), sup_const (setD_nonempty m)]
  constructor
  · rw [setB, sup_image]
    exact hmids _ (mid_left (m := m))
  · rw [setC, sup_image]
    exact hmids _ (mid_right (m := m))

theorem table_one (m : ℕ) (hm : 1 ≤ m) :
    (setA m).card = 2^m ∧ (setD m).card = 2^m ∧
    (setB m).card = m+1 ∧ (setC m).card = m+1 ∧
    (productSet (exampleSets m)).card = (m+1)*4^m ∧
    sliceMax (exampleSets m) 0 = (2*m+1)*2^m ∧
    sliceMax (exampleSets m) 1 = 2*4^m ∧
    sliceMax (exampleSets m) 2 = 2*4^m ∧
    sliceMax (exampleSets m) 3 = (2*m+1)*2^m := by
  obtain ⟨ha,hd,hb,hc⟩ := input_cardinalities m
  exact ⟨ha,hd,hb,hc, (congrArg Finset.card (product_four _ _ _ _)).trans (product_cardinality m),
    slice_cardinalities m hm⟩

theorem counterexample_family (m : ℕ) (hm : 14 ≤ m) :
    (∏ i, sliceMax (exampleSets m) i) < (productSet (exampleSets m)).card^3 := by
  obtain ⟨_,_,_,_,hs,h₀,h₁,h₂,h₃⟩ := table_one m (by omega)
  rw [Fin.prod_univ_four, hs, h₀, h₁, h₂, h₃]
  have h : 4*(2*m+1)^2 < (m+1)^3 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    nlinarith [Nat.zero_le (k^3), Nat.zero_le (k^2)]
  have hpow : 4^m = (2^m)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  rw [hpow]
  calc
    _ = 4*(2*m+1)^2 * (2^m)^6 := by ring
    _ < (m+1)^3 * (2^m)^6 := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = _ := by ring

private theorem exists_family (m : ℕ) (hm : 14 ≤ m) :
    ∃ A : Fin 4 → Finset (Fin m → DihedralGroup 4),
      (∀ i, (A i).Nonempty) ∧ (∏ i, sliceMax A i) < (productSet A).card^3 := by
  refine ⟨exampleSets m, ?_, counterexample_family m hm⟩
  intro i
  have ⟨ha,hd,hb,hc⟩ := input_cardinalities m
  apply card_pos.mp
  fin_cases i <;> simp [exampleSets, fourSets, ha, hb, hc, hd]

theorem disproof_nonabelian_gmr :
    ∃ A : Fin 4 → Finset (Fin 14 → DihedralGroup 4),
      (∀ i, (A i).Nonempty) ∧ (∏ i, sliceMax A i) < (productSet A).card^3 :=
  exists_family 14 (by decide)

theorem disproof_nonabelian_gmr_four :
    ∃ A B C D : Finset (Fin 14 → DihedralGroup 4),
      A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧ D.Nonempty ∧
      (∏ i, sliceMax (fourSets A B C D) i) < (A * B * C * D).card^3 := by
  obtain ⟨F,hF,h⟩ := disproof_nonabelian_gmr
  have hvec : fourSets (F 0) (F 1) (F 2) (F 3) = F := by
    funext i
    fin_cases i <;> rfl
  exact ⟨F 0,F 1,F 2,F 3,hF 0,hF 1,hF 2,hF 3,
    by rwa [← product_four, hvec]⟩

end GmrNonabelian
end
