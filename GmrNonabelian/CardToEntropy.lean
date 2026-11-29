module

public import GmrNonabelian.MarginalTypes
public import GmrNonabelian.Recoding

@[expose] public section
namespace GmrNonabelian

open Finset
namespace Types

private theorem expect_swap {α β : Type*} [Fintype α] [Fintype β] (p : α → ℝ)
    (q : β → ℝ) (F : α → β → ℝ) :
    expect p (fun x => expect q (F x)) = expect q (fun y => expect p (fun x => F x y)) := by
  simp only [expect, mul_sum]
  rw [sum_comm]
  simp [mul_left_comm]

private theorem expected_hist {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]
    {m : ℕ} [NeZero m] {q : X → ℝ} (hq : IsLaw q) (f : X → Y) (a : Y) :
    expect (iid q) (fun w : Fin m → X => expect (uniform (Fin m)) (fun j => if f (w j) = a then 1 else 0)) =
      mass q f a := by
  rw [expect_swap]
  have h (j : Fin m) : expect (iid q) (fun w => if f (w j) = a then 1 else 0) = mass q f a := by
    rw [expect_ind _ (fun w : Fin m → X => f (w j))]
    have he := mass_comp (iid q) (fun w => w j) f a
    rw [show mass (iid q) (fun w => w j) = q from funext (iid_coordinate hq j)] at he
    exact he.symm
  simp only [h,expect_const uniform_law]

private theorem slice_rate_aux {n m : ℕ} [NeZero m] {G : Type} [Group G] [DecidableEq G]
    (A : Fin n → Finset G) (p : ∀ i, A i → ℝ) (hp : ∀ i, IsLaw (p i))
    (q : ((i : Fin n) → A i) → ℝ) (hq : q ∈ couplings p) (i : Fin n)
    (V : WordInputs A m → Finset (Fin m → G)) (fixed : WordInputs A m → Fin m → A i)
    (rep : ∀ w, V w → WordInputs A m)
    (hV : ∀ w, (V w).Nonempty) (hn : ∀ w, (V w).card = sliceMax (blockSets (tag w)) i)
    (hf : ∀ w (v : V w) j, tupleProduct (rep w v j) = v.1 j)
    (hg : ∀ w (v : V w) j, rep w v j i = fixed w j)
    (ht : ∀ w (v : V w), tag (rep w v) = tag w) :
    expect (iid q) (fun w : WordInputs A m => Real.logb 2 (sliceMax (blockSets (tag w)) i)) ≤
      m * maximum (couplings p) (fun r => condEntropy r tupleProduct (fun x => x i)) := by
  let r := rerouted (iid q) V rep
  have hr : r ∈ couplings p := by
    refine ⟨rerouted_law (iid_law hq.1) V hV rep,?_⟩
    intro k a
    rw [← expect_ind]
    change expect (rerouted (iid q) V rep) _ = _
    rw [rerouted_expect]
    have hcomp (w : WordInputs A m) (v : V w) :
        expect (uniform (Fin m)) (fun j => if rep w v j k = a then 1 else 0) =
        expect (uniform (Fin m)) (fun j => if w j k = a then 1 else 0) := by
      rw [histogram_indicator (fun j => rep w v j k),histogram_indicator (fun j => w j k)]
      exact congrArg (fun t : MarginalTypes A m => (t k a : ℝ) / m) (ht w v)
    have hne (w : WordInputs A m) : Nonempty (V w) := (hV w).to_subtype
    simp only [hcomp,expect_const uniform_law]
    exact (expected_hist (m := m) hq.1 (fun x => x k) a).trans (hq.2 k a)
  have h := conditional_code (iid_law hq.1) V hV rep tupleProduct (fun x => x i) fixed hf hg
  let F (s : ((k : Fin n) → A k) → ℝ) := condEntropy s tupleProduct (fun x => x i)
  have hF : Continuous F := (entropy_continuous (fun x : ∀ k, A k => (x i,tupleProduct x))).sub
    (entropy_continuous (fun x : ∀ k, A k => x i))
  have hm := maximum_attained hp F hF
  obtain ⟨z,_,hz,hu⟩ := hm
  have he := hu r hr
  rw [hz] at he
  apply le_trans _ (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg m))
  change _ ≤ (m : ℝ) * condEntropy (rerouted (iid q) V rep) tupleProduct (fun x => x i)
  simpa only [hn,Fintype.card_fin] using h

private theorem slice_rate {n m : ℕ} [NeZero m] {G : Type} [Group G] [DecidableEq G]
    (A : Fin n → Finset G) (p : ∀ i, A i → ℝ) (hp : ∀ i, IsLaw (p i))
    (q : ((i : Fin n) → A i) → ℝ) (hq : q ∈ couplings p) (i : Fin n) :
    expect (iid q) (fun w : WordInputs A m => Real.logb 2 (sliceMax (blockSets (tag w)) i)) ≤
      m * maximum (couplings p) (fun r => condEntropy r tupleProduct (fun x => x i)) := by
  choose V fixed rep hV hn hf hg ht using (fun w : WordInputs A m => choose_slice w i)
  exact slice_rate_aux A p hp q hq i V fixed rep hV hn hf hg ht

private theorem block_inequality {n m : ℕ} [NeZero m] (hc : cardInequality n)
    {G : Type} [Group G] [DecidableEq G] (A : Fin n → Finset G)
    (p : ∀ i, A i → ℝ) (hp : ∀ i, IsLaw (p i))
    (q : ((i : Fin n) → A i) → ℝ) (hq : q ∈ couplings p) :
    (m : ℝ) * ((n-1 : ℕ) * entropy q tupleProduct) ≤
      (n-1 : ℕ) * (∑ i, (A i).card : ℕ) * Real.logb 2 (m+1) +
      m * (∑ i, maximum (couplings p) (fun r => condEntropy r tupleProduct (fun x => x i))) := by
  let S (t : MarginalTypes A m) := productSet (blockSets t)
  have hl := cover_entropy (iid_law hq.1) (fun w : WordInputs A m => fun j => tupleProduct (w j))
    tag S pointwise_mem
  rw [iid_entropy hq.1 tupleProduct,Fintype.card_fin,tag_card,Nat.cast_pow,Real.logb_pow] at hl
  push_cast at hl
  have hcword (w : WordInputs A m) :
      (n-1 : ℕ) * Real.logb 2 (S (tag w)).card ≤
        ∑ i, Real.logb 2 (sliceMax (blockSets (tag w)) i) := by
    let B := blockSets (tag w)
    have hB (i) : (B i).Nonempty := ⟨_,block_mem w i⟩
    have hs : (0 : ℝ) < (S (tag w)).card := by exact_mod_cast card_pos.mpr ⟨_,pointwise_mem w⟩
    have hn (i) : (0 : ℝ) < sliceMax B i := by
      obtain ⟨V,_,_,hv,he,_⟩ := choose_slice w i
      exact_mod_cast he ▸ card_pos.mpr hv
    have h := hc (Fin m → G) B hB
    have hh := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos hs (n-1))
      (show ((S (tag w)).card : ℝ)^(n-1) ≤ ∏ i, ((sliceMax B i : ℕ) : ℝ) by exact_mod_cast h)
    simpa only [Real.logb_pow,Real.logb_prod _ _ (fun i _ => (hn i).ne')] using hh
  have hh := expect_mono (iid_law hq.1) (fun w _ => hcword w)
  rw [expect_scale,expect_sum] at hh
  have hu := (sum_le_sum (s := univ) (fun i _ => slice_rate (m := m) A p hp q hq i))
  rw [← mul_sum] at hu
  have nn : (0 : ℝ) ≤ (n-1 : ℕ) := Nat.cast_nonneg _
  have hscaled := mul_le_mul_of_nonneg_left hl nn
  push_cast
  linarith [hh.trans hu, hscaled]

end Types

theorem cardinality_implies_entropy (n : ℕ) (hc : cardInequality n) : entropyInequality n := by
  intro G _ _ A p hp
  obtain ⟨q,hq,he⟩ := (entropy_maxima_attained A p hp).1
  rw [← he]
  let L : ℝ := (n-1 : ℕ) * entropy q tupleProduct
  let R : ℝ := ∑ i, maximum (couplings p) (fun r => condEntropy r tupleProduct (fun x => x i))
  let d : ℝ := (n-1 : ℕ) * (∑ i, (A i).card : ℕ)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hfor (m : ℕ) (hm : 0 < m) : L ≤ d * (Real.logb 2 m / m + 1 / m) + R := by
    have : NeZero m := ⟨hm.ne'⟩
    have h := Types.block_inequality (m := m) hc A p hp q hq
    change (m : ℝ) * L ≤ d * Real.logb 2 (m+1) + m * R at h
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have he := Real.logb_le_logb_of_le (b := 2) (by norm_num) (show (0:ℝ) < m+1 by positivity)
      (show (m : ℝ)+1 ≤ 2*m by exact_mod_cast (show m+1 ≤ 2*m by omega))
    rw [Real.logb_mul (by norm_num) hm'.ne',Real.logb_self_eq_one (by norm_num)] at he
    apply (mul_le_mul_iff_right₀ hm').mp
    field_simp [hm'.ne']
    nlinarith [mul_le_mul_of_nonneg_left he hd]
  have hlog : Filter.Tendsto (fun m : ℕ => Real.logb 2 m / m) Filter.atTop (nhds 0) :=
    (Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun m : ℕ => 1/(m:ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := ((hlog.add hinv).const_mul d).add_const R
  have ht' : Filter.Tendsto (fun m : ℕ => d * (Real.logb 2 m / m + 1 / m) + R)
      Filter.atTop (nhds R) := by simpa only [zero_add,mul_zero] using ht
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht' ((Filter.eventually_gt_atTop 0).mono hfor)

theorem cardinality_iff_entropy (n : ℕ) (_hn : 2 ≤ n) : cardInequality n ↔ entropyInequality n :=
  ⟨cardinality_implies_entropy n,entropy_implies_cardinality n⟩

end GmrNonabelian
end
