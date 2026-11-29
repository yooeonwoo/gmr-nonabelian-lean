module

public import GmrNonabelian.EntropyToCard
public import GmrNonabelian.Averages

@[expose] public section
namespace GmrNonabelian.Types

open Finset

variable {m n : ℕ} {G : Type*} [Group G] [DecidableEq G]

abbrev WordInputs (A : Fin n → Finset G) (m : ℕ) := Fin m → (i : Fin n) → A i
abbrev MarginalTypes (A : Fin n → Finset G) (m : ℕ) := (i : Fin n) → A i → Fin (m+1)

def histogram {α : Type*} [DecidableEq α] (w : Fin m → α) (a : α) : Fin (m+1) :=
  ⟨(univ.filter (fun j => w j = a)).card,
    Nat.lt_succ_of_le (by simpa using card_le_card (filter_subset (fun j => w j = a) univ))⟩

def tag {A : Fin n → Finset G} (w : WordInputs A m) : MarginalTypes A m :=
  fun i => histogram (fun j => w j i)

def blockSets {A : Fin n → Finset G} (t : MarginalTypes A m) (i : Fin n) : Finset (Fin m → G) :=
  (univ.filter (fun v : Fin m → A i => histogram v = t i)).image (fun v j => (v j : G))

omit [Group G] in
theorem block_mem {A : Fin n → Finset G} (w : WordInputs A m) (i : Fin n) :
    (fun j => (w j i : G)) ∈ blockSets (tag w) i := by
  exact mem_image.mpr ⟨fun j => w j i,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩

theorem pointwise_mem {A : Fin n → Finset G} (w : WordInputs A m) :
    (fun j => tupleProduct (w j)) ∈ productSet (blockSets (tag w)) := by
  refine mem_prod_list_ofFn.mpr ⟨fun i => ⟨_,block_mem w i⟩,?_⟩
  funext j
  simp [Pi.list_prod_apply,tupleProduct,List.map_ofFn,Function.comp_def]

theorem histogram_indicator {α : Type*} [DecidableEq α] (w : Fin m → α) (a : α) :
    expect (uniform (Fin m)) (fun j => if w j = a then 1 else 0) =
      (histogram w a : ℝ) / m := by
  simp [expect,uniform,histogram,mul_ite,sum_ite,div_eq_mul_inv]

omit [Group G] in
theorem tag_card (A : Fin n → Finset G) (m : ℕ) :
    Fintype.card (MarginalTypes A m) = (m+1)^(∑ i, (A i).card) := by
  simp only [MarginalTypes,Fintype.card_pi,Fintype.card_fin,prod_const,card_univ,
    Fintype.card_coe]
  rw [Finset.prod_pow_eq_pow_sum]

private theorem slice_repr {H : Type*} [Group H] [DecidableEq H] (B : Fin n → Finset H)
    (i : Fin n) (a : B i) {v : H} (hv : v ∈ productSet (Function.update B i {a.val})) :
    ∃ z : ∀ k, B k, tupleProduct z = v ∧ (z i : H) = a := by
  obtain ⟨w,hw⟩ := mem_prod_list_ofFn.mp hv
  have he : (w i : H) = a := by simpa using (w i).2
  have hz (k : Fin n) : (w k : H) ∈ B k := by
    by_cases e : k = i
    · subst k; rw [he]; exact a.2
    · simpa [Function.update_of_ne e] using (w k).2
  exact ⟨fun k => ⟨w k,hz k⟩,hw,he⟩

theorem choose_slice {A : Fin n → Finset G} (w : WordInputs A m) (i : Fin n) :
    ∃ (V : Finset (Fin m → G)) (fixed : Fin m → A i) (rep : V → WordInputs A m),
      V.Nonempty ∧ V.card = sliceMax (blockSets (tag w)) i ∧
      (∀ v j, tupleProduct (rep v j) = v.1 j) ∧
      (∀ v j, rep v j i = fixed j) ∧ (∀ v, tag (rep v) = tag w) := by
  let B := blockSets (tag w)
  obtain ⟨a,ha,hN⟩ := exists_mem_eq_sup (B i) ⟨_,block_mem w i⟩
    (fun z => (productSet (Function.update B i {z})).card)
  let V := productSet (Function.update B i {a})
  obtain ⟨fixw,hfix,hval⟩ := mem_image.mp ha
  have hn : V.Nonempty := by
    have h (k : Fin n) : ((Function.update B i {a}) k).Nonempty := by
      by_cases e : k = i
      · subst k; simp
      · rw [Function.update_of_ne e]
        exact ⟨_,block_mem w k⟩
    choose u hu using h
    exact ⟨_,tupleProduct_mem _ (fun k => ⟨u k,hu k⟩)⟩
  have hr (v : V) := slice_repr B i ⟨a,ha⟩ v.2
  choose z hprod hfixeq using hr
  have hb (v : V) (k : Fin n) : ∃ b : Fin m → A k, histogram b = tag w k ∧
      (fun j => (b j : G)) = (z v k : Fin m → G) := by
    obtain ⟨b,hb,he⟩ := mem_image.mp (z v k).2
    exact ⟨b,(mem_filter.mp hb).2,he⟩
  choose b hhist hword using hb
  refine ⟨V,fixw,(fun v j k => b v k j),hn,hN.symm,?_,?_,?_⟩
  · intro v j
    have h := congrFun (hprod v) j
    simp only [tupleProduct,Pi.list_prod_apply,List.map_ofFn,Function.comp_def] at h ⊢
    have e (k : Fin n) := congrFun (hword v k) j
    simpa only [e] using h
  · intro v j
    apply Subtype.ext
    exact (congrFun (hword v i) j).trans ((congrFun (hfixeq v) j).trans (congrFun hval j).symm)
  · intro v
    exact funext (hhist v)

end GmrNonabelian.Types
end
