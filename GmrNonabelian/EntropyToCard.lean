module

public import GmrNonabelian.Couplings
public import GmrNonabelian.Support

@[expose] public section
namespace GmrNonabelian

open Finset

variable {n : ℕ} {G : Type*} [Group G] [DecidableEq G]

theorem tupleProduct_mem (A : Fin n → Finset G) (x : ∀ i, A i) :
    tupleProduct x ∈ productSet A := mem_prod_list_ofFn.mpr ⟨x,rfl⟩

theorem tupleProduct_mem_slice (A : Fin n → Finset G) (x : ∀ i, A i) (i : Fin n) :
    tupleProduct x ∈ productSet (Function.update A i {(x i : G)}) := by
  apply mem_prod_list_ofFn.mpr
  have h (j : Fin n) : (x j : G) ∈ Function.update A i {(x i : G)} j := by
    by_cases e : j = i
    · subst j; simp
    · simp [Function.update_of_ne e]
  exact ⟨fun j => ⟨x j,h j⟩,rfl⟩

theorem entropy_implies_cardinality (n : ℕ) (he : entropyInequality n) : cardInequality n := by
  intro G _ _ A hA
  let S := productSet A
  let X := (i : Fin n) → A i
  choose t ht using hA
  let x₀ : X := fun i => ⟨t i,ht i⟩
  have hS : 0 < S.card := card_pos.mpr ⟨_,tupleProduct_mem A x₀⟩
  have hnS : (0 : ℝ) < S.card := by exact_mod_cast hS
  have hrep (s : S) : ∃ x : X, tupleProduct x = (s : G) := mem_prod_list_ofFn.mp s.2
  choose repr hrepr using hrep
  let u : S → ℝ := fun _ => (S.card : ℝ)⁻¹
  have hu : IsLaw u := by
    constructor
    · intro s
      exact inv_nonneg.mpr hnS.le
    · simp [u,hnS.ne']
  let q := mass u repr
  have hq : IsLaw q := push_law hu repr
  let p (i : Fin n) := mass q (fun x : X => x i)
  have hp (i : Fin n) : IsLaw (p i) := push_law hq _
  have hcouple : q ∈ couplings p := ⟨hq, fun _ _ => rfl⟩
  have himage : univ.image (tupleProduct (A := A)) = S := by
    ext y
    simp only [mem_image,mem_univ,true_and]
    exact ⟨fun ⟨x,e⟩ => e ▸ tupleProduct_mem A x, fun hy => ⟨repr ⟨y,hy⟩,hrepr _⟩⟩
  have hmass (y : G) (hy : y ∈ S) : mass q tupleProduct y = (S.card : ℝ)⁻¹ := by
    rw [show q = mass u repr from rfl, mass_comp]
    simp only [mass, Function.comp_apply, hrepr, u]
    let s : S := ⟨y,hy⟩
    have hn (a : S) : (a : G) = y ↔ a = s := ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
    simp [hn]
  have heq : entropy q tupleProduct = Real.logb 2 S.card := by
    unfold entropy
    rw [himage]
    calc
      _ = ∑ _ ∈ S, -((S.card : ℝ)⁻¹ * Real.logb 2 (S.card : ℝ)⁻¹) :=
        sum_congr rfl fun y hy => by rw [hmass y hy]
      _ = _ := by rw [sum_const,nsmul_eq_mul,Real.logb_inv]; field_simp
  have hN (i : Fin n) : 0 < sliceMax A i := by
    apply lt_of_lt_of_le _ (le_sup (f := fun a => (productSet (Function.update A i {a})).card) (x₀ i).2)
    exact card_pos.mpr ⟨_,tupleProduct_mem_slice A x₀ i⟩
  have hpos (i : Fin n) : (0 : ℝ) < sliceMax A i := by exact_mod_cast hN i
  obtain ⟨r,_,hr,hub⟩ := maximum_attained hp _ (entropy_continuous (tupleProduct (A := A)))
  have hlow := hub q hcouple
  rw [heq,hr] at hlow
  have hupper (i : Fin n) : maximum (couplings p) (fun r => condEntropy r tupleProduct (fun x => x i))
      ≤ Real.logb 2 (sliceMax A i) := by
    obtain ⟨r,hr,er⟩ := (entropy_maxima_attained A p hp).2 i
    rw [← er]
    exact condEntropy_le_log_card hr.1 _ _ (fun a : A i => productSet (Function.update A i {(a : G)}))
      (fun x => tupleProduct_mem_slice A x i) _ (hN i) (fun a => le_sup (f := fun z => (productSet (Function.update A i {z})).card) a.2)
  have hlog := (mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (n-1))).trans
    ((he G A p hp).trans (sum_le_sum (fun i _ => hupper i)))
  rw [← Real.logb_pow, ← Real.logb_prod _ _ (fun i _ => (hpos i).ne')] at hlog
  have hh := (Real.logb_le_logb (b := 2) (by norm_num) (pow_pos hnS _)
    (prod_pos (fun i _ => hpos i))).mp hlog
  exact_mod_cast hh

end GmrNonabelian
end
