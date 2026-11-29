module

public import GmrNonabelian.TwoBlocks

@[expose] public section
namespace GmrNonabelian

open Finset TwoBlocks

namespace SquareEntropy

def intercept (t : Bits) : ℤ := if bitY t || bitZ t then 0 else 2

def slope (diag : Bool) (t : Bits) : ℤ :=
  if diag then
    if bitY t = bitZ t then (if bitY t then 2 else -2) else 0
  else if bitY t || bitZ t then 1 else -3

noncomputable def witness (diag : Bool) (ε : ℝ) (t : Bits) : ℝ :=
  ((intercept t : ℝ) + ε * slope diag t) / 8

def fiber {β : Type*} [DecidableEq β] (f : Bits → β) (b : β) (v : Bits → ℤ) :=
  ∑ x, if f x = b then v x else 0

private theorem mass_witness {β : Type*} [DecidableEq β] (f : Bits → β)
    (b : β) (d : Bool) (ε : ℝ) :
    mass (witness d ε) f b =
      ((fiber f b intercept : ℝ) + ε * fiber f b (slope d)) / 8 := by
  unfold mass witness fiber
  push_cast
  rw [Finset.mul_sum, ← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro x _
  split <;> simp_all

theorem witness_mem (d : Bool) (ε : ℝ) (h₀ : 0 < ε) (hhalf : ε < 1/2) :
    witness d ε ∈ squareCouplings ε := by
  have hp (t : Bits) : 0 ≤ witness d ε t := by
    unfold witness intercept slope
    cases d <;> cases bitY t <;> cases bitZ t <;> norm_num <;> linarith
  have hsum : ∑ t, witness d ε t = 1 := by
    simp only [witness, ← sum_div, sum_add_distrib, ← mul_sum, ← Int.cast_sum]
    have h : ∑ t, intercept t = 8 := by decide
    have k : ∑ t, slope d t = 0 := by cases d <;> decide
    rw [h,k]; norm_num
  refine ⟨⟨hp,hsum⟩, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [mass_witness]
    first
    | rw [show fiber _ true intercept = 4 by decide, show fiber _ true (slope d) = 0 by cases d <;> decide]
    | rw [show fiber _ true intercept = 0 by decide, show fiber _ true (slope d) = 8 by cases d <;> decide]
  all_goals norm_num

def exceptional (u : Square) : Bool := decide (u ∈ ({1,.sr 0,.sr 1,.r 3} : Finset Square))
def leftTag (u : Square) : Bool := decide (u ∉ ({.r 1,.sr 2} : Finset Square))
def rightTag (u : Square) : Bool := decide (u ∉ ({.r 1,.sr 3} : Finset Square))
def givenY (x : Bits) := (bitY x, fullProduct x)
def givenZ (x : Bits) := (bitZ x, fullProduct x)

private theorem exception_event : exceptional ∘ fullProduct = fun t => bitY t && bitZ t := by
  funext t
  decide +revert

private theorem event_le {q : Bits → ℝ} {ε : ℝ} (hq : q ∈ squareCouplings ε) :
    mass q (exceptional ∘ fullProduct) true ≤ ε := by
  rw [← hq.2.2.1, exception_event]
  apply sum_le_sum
  intro x _
  cases hy : bitY x <;> cases hz : bitZ x <;> simp [hy, hz, hq.1.1]

private theorem event_diag (ε : ℝ) :
    mass (witness true ε) (exceptional ∘ fullProduct) true = ε := by
  rw [mass_witness, show fiber (exceptional ∘ fullProduct) true intercept = 0 by decide,
    show fiber (exceptional ∘ fullProduct) true (slope true) = 8 by decide]
  push_cast
  ring

private theorem left_event : leftTag ∘ leftTriple = bitY := by funext t; decide +revert
private theorem right_event : rightTag ∘ rightTriple = bitZ := by funext t; decide +revert

private def certificate {β : Type*} [DecidableEq β] (f : Bits → β) (tag : β → Bool)
    (a b : ℕ) (d : Bool) : Prop :=
  ∀ y ∈ univ.image f,
    fiber f y intercept * (2:ℤ)^(if tag y then b else a) = (if tag y then 0 else 8) ∧
    fiber f y (slope d) * (2:ℤ)^(if tag y then b else a) = (if tag y then 8 else -8)

private theorem certified {β : Type*} [DecidableEq β] (f : Bits → β) (tag : β → Bool)
    (a b : ℕ) (d : Bool) (h : certificate f tag a b d) (ε : ℝ) :
    ∀ y ∈ univ.image f, mass (witness d ε) f y = weight ε a b (tag y) := by
  intro y hy
  obtain ⟨hp,hs⟩ := h y hy
  rw [mass_witness]
  unfold weight
  cases ht : tag y <;> simp [ht] at hp hs ⊢ <;>
    apply_fun (Int.cast : ℤ → ℝ) at hp hs <;> push_cast at hp hs <;>
    field_simp
  · rw [add_mul,mul_assoc,hp,hs]; ring
  · rw [hp,zero_add,mul_assoc,hs]

private theorem greatest {β : Type*} [DecidableEq β] (f : Bits → β) (tag : β → Bool)
    (a b : ℕ) (hab : a ≤ b) (d : Bool) (hc : counts f tag a b)
    (hk : certificate f tag a b d) (ε : ℝ) (h₀ : 0 < ε) (hhalf : ε < 1/2)
    (hU : ∀ q ∈ squareCouplings ε, mass q (tag ∘ f) true ≤ ε)
    (hE : mass (witness d ε) (tag ∘ f) true = ε) :
    IsGreatest ((fun q => entropy q f) '' squareCouplings ε) (value ε a b) := by
  have hd := witness_mem d ε h₀ hhalf
  refine ⟨⟨witness d ε,hd,attain hd.1 f tag a b ε h₀ (by linarith) hE
    (certified f tag a b d hk ε)⟩, ?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact upper hq.1 f tag a b hab hc ε h₀ hhalf (hU q hq)

private theorem bit_entropy (g : Bits → Bool) {q : Bits → ℝ} (hq : IsLaw q)
    {ε : ℝ} (h : mass q g true = ε) : entropy q g = binaryEntropy ε := by
  have hf : mass q g false = 1-ε := by
    have htot (t : Bits) : (if g t = false then q t else 0) + (if g t = true then q t else 0) = q t := by
      cases g t <;> simp
    have he : mass q g false + mass q g true = 1 := by
      simpa only [mass, ← sum_add_distrib, htot] using hq.2
    linarith
  have he (b : Bool) (hb : b ∉ univ.image g) : mass q g b = 0 := by
    apply sum_eq_zero
    intro t _
    have hn : g t ≠ b := fun e => hb (e ▸ mem_image_of_mem g (mem_univ t))
    simp [hn]
  have heq : entropy q g = ∑ b : Bool, -(mass q g b * Real.logb 2 (mass q g b)) := by
    apply sum_subset (subset_univ _)
    intro b _ hb
    simp [he b hb]
  rw [heq, Fintype.sum_bool, h, hf, binaryEntropy]
  ring

private theorem subtract_entropy {ε c : ℝ} (g : Bits → Bool)
    (hg : ∀ q ∈ squareCouplings ε, mass q g true = ε)
    (h : IsGreatest ((fun q => entropy q (fun t => (g t,fullProduct t))) '' squareCouplings ε) c) :
    IsGreatest ((fun q => condEntropy q fullProduct g) '' squareCouplings ε) (c - binaryEntropy ε) := by
  obtain ⟨⟨q,hq,he⟩,hu⟩ := h
  change entropy q _ = c at he
  refine ⟨⟨q,hq,by change entropy q _ - entropy q g = _; rw [he,bit_entropy g hq.1 (hg q hq)]⟩,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  change entropy p _ - entropy p g ≤ _
  rw [bit_entropy g hp.1 (hg p hp)]
  exact sub_le_sub_right (hu ⟨p,hp,rfl⟩) _

end SquareEntropy

open SquareEntropy in
theorem table_two (ε : ℝ) (h₀ : 0 < ε) (hhalf : ε < 1/2) :
    IsGreatest ((fun q => entropy q fullProduct) '' squareCouplings ε) (2+binaryEntropy ε) ∧
    IsGreatest ((fun q => entropy q rightTriple) '' squareCouplings ε) (1+binaryEntropy ε+ε) ∧
    IsGreatest ((fun q => entropy q leftTriple) '' squareCouplings ε) (1+binaryEntropy ε+ε) ∧
    IsGreatest ((fun q => condEntropy q fullProduct bitY) '' squareCouplings ε) (2+ε) ∧
    IsGreatest ((fun q => condEntropy q fullProduct bitZ) '' squareCouplings ε) (2+ε) := by
  have hd := witness_mem false ε h₀ hhalf
  have hy (q) (hq : q ∈ squareCouplings ε) := hq.2.2.1
  have hz (q) (hq : q ∈ squareCouplings ε) := hq.2.2.2.1
  have full := greatest fullProduct exceptional 2 2 (by decide) true (by unfold counts; decide)
    (by unfold certificate; decide) ε h₀ hhalf (fun _ h => event_le h) (event_diag ε)
  have tr := greatest rightTriple rightTag 1 2 (by decide) false (by unfold counts; decide)
    (by unfold certificate; decide) ε h₀ hhalf (fun q h => by rw [right_event, hz q h])
    (by rw [right_event, hz _ hd])
  have tl := greatest leftTriple leftTag 1 2 (by decide) false (by unfold counts; decide)
    (by unfold certificate; decide) ε h₀ hhalf (fun q h => by rw [left_event, hy q h])
    (by rw [left_event, hy _ hd])
  have cy := greatest givenY Prod.fst 2 3 (by decide) false (by unfold counts; decide)
    (by unfold certificate; decide) ε h₀ hhalf (fun q h => (hy q h).le) (hy _ hd)
  have cz := greatest givenZ Prod.fst 2 3 (by decide) false (by unfold counts; decide)
    (by unfold certificate; decide) ε h₀ hhalf (fun q h => (hz q h).le) (hz _ hd)
  have sy := subtract_entropy bitY hy cy
  have sz := subtract_entropy bitZ hz cz
  have e₂ : value ε 2 2 = 2+binaryEntropy ε := by unfold value; norm_num; ring
  have e₁ : value ε 1 2 = 1+binaryEntropy ε+ε := by unfold value; norm_num; ring
  have e₃ : value ε 2 3 - binaryEntropy ε = 2+ε := by unfold value; norm_num; ring
  exact ⟨e₂ ▸ full,e₁ ▸ tr,e₁ ▸ tl,e₃ ▸ sy,e₃ ▸ sz⟩

open SquareEntropy in
theorem table_two_witnesses (ε : ℝ) (h₀ : 0 < ε) (hhalf : ε < 1/2) :
    diagonalLaw ε ∈ squareCouplings ε ∧ balancedLaw ε ∈ squareCouplings ε ∧
    entropy (diagonalLaw ε) fullProduct = 2+binaryEntropy ε ∧
    entropy (balancedLaw ε) rightTriple = 1+binaryEntropy ε+ε ∧
    entropy (balancedLaw ε) leftTriple = 1+binaryEntropy ε+ε ∧
    condEntropy (balancedLaw ε) fullProduct bitY = 2+ε ∧
    condEntropy (balancedLaw ε) fullProduct bitZ = 2+ε := by
  have hd : diagonalLaw ε = witness true ε := by
    funext t
    unfold diagonalLaw witness intercept SquareEntropy.slope
    cases bitY t <;> cases bitZ t <;> norm_num <;> ring
  have hb : balancedLaw ε = witness false ε := by
    funext t
    unfold balancedLaw witness intercept SquareEntropy.slope
    cases bitY t <;> cases bitZ t <;> norm_num; ring
  rw [hd,hb]
  have d := witness_mem true ε h₀ hhalf
  have b := witness_mem false ε h₀ hhalf
  have h₁ : ε < 1 := by linarith
  have hu := attain d.1 fullProduct exceptional 2 2 ε h₀ h₁ (event_diag ε)
    (certified _ _ _ _ _ (by unfold certificate; decide) ε)
  have hr := attain b.1 rightTriple rightTag 1 2 ε h₀ h₁ (by rw [right_event]; exact b.2.2.2.1)
    (certified _ _ _ _ _ (by unfold certificate; decide) ε)
  have hl := attain b.1 leftTriple leftTag 1 2 ε h₀ h₁ (by rw [left_event]; exact b.2.2.1)
    (certified _ _ _ _ _ (by unfold certificate; decide) ε)
  have hy := attain b.1 givenY Prod.fst 2 3 ε h₀ h₁ b.2.2.1
    (certified _ _ _ _ _ (by unfold certificate; decide) ε)
  have hz := attain b.1 givenZ Prod.fst 2 3 ε h₀ h₁ b.2.2.2.1
    (certified _ _ _ _ _ (by unfold certificate; decide) ε)
  refine ⟨d,b,?_,?_,?_,?_,?_⟩
  · rw [hu,value]; push_cast; ring
  · rw [hr,value]; push_cast; ring
  · rw [hl,value]; push_cast; ring
  · change entropy _ givenY - entropy _ bitY = _
    rw [hy,bit_entropy _ b.1 b.2.2.1,value]; push_cast; ring
  · change entropy _ givenZ - entropy _ bitZ = _
    rw [hz,bit_entropy _ b.1 b.2.2.2.1,value]; push_cast; ring

theorem entropy_gap_exact (ε : ℝ) (h₀ : 0 < ε) (hhalf : ε < 1/2) :
    entropyGap ε = binaryEntropy ε - 4*ε := by
  obtain ⟨hu,hr,hl,hy,hz⟩ := table_two ε h₀ hhalf
  rw [entropyGap, maximum, maximum, maximum, maximum, maximum, hu.csSup_eq, hr.csSup_eq,
    hl.csSup_eq, hy.csSup_eq, hz.csSup_eq]
  ring

theorem disproof_nonabelian_gmr_entropy (ε : ℝ) (h₀ : 0 < ε) (h₁ : ε < 1/17) :
    0 < entropyGap ε := by
  rw [entropy_gap_exact ε h₀ (by linarith)]
  exact sub_pos.mpr (binary_gap_positive ε h₀ h₁)

end GmrNonabelian
end
