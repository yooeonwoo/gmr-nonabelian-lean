module

public import GmrNonabelian.Coding

@[expose] public section
namespace GmrNonabelian.Types

open Finset

variable {Ω I X Y Z : Type*}
  [Fintype Ω] [Fintype I] [Fintype X] [DecidableEq X]

noncomputable def rerouted (q : Ω → ℝ) (V : Ω → Finset (I → Y))
    (rep : ∀ o, V o → I → X) : X → ℝ :=
  mix q (fun o => mix (uniform (V o)) (fun v => mass (uniform I) (rep o v)))

theorem rerouted_law [Nonempty I] {q : Ω → ℝ} (hq : IsLaw q) (V : Ω → Finset (I → Y))
    (hV : ∀ o, (V o).Nonempty) (rep : ∀ o, V o → I → X) : IsLaw (rerouted q V rep) := by
  have h (o) : Nonempty (V o) := (hV o).to_subtype
  exact mix_law hq fun o => mix_law uniform_law fun v => push_law uniform_law (rep o v)

theorem rerouted_expect (q : Ω → ℝ) (V : Ω → Finset (I → Y)) (rep : ∀ o, V o → I → X)
    (h : X → ℝ) :
    expect (rerouted q V rep) h =
      expect q (fun o => expect (uniform (V o)) (fun v => expect (uniform I) (fun j => h (rep o v j)))) := by
  simp only [rerouted,expect_mix,expect_push,Function.comp_def]

private theorem uniform_pos {A : Type*} [Fintype A] (x : A) : 0 < uniform A x := by
  have : Nonempty A := ⟨x⟩
  exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos (α := A))

theorem rerouted_pos [Nonempty I] {q : Ω → ℝ} (hq : IsLaw q) (V : Ω → Finset (I → Y))
    (hV : ∀ o, (V o).Nonempty) (rep : ∀ o, V o → I → X)
    (o : Ω) (ho : 0 < q o) (v : V o) (j : I) : 0 < rerouted q V rep (rep o v j) := by
  have h (o) : Nonempty (V o) := (hV o).to_subtype
  apply mix_pos hq (fun o => (mix_law (uniform_law (α := V o)) (fun v => push_law uniform_law (rep o v))).1) ho
  apply mix_pos uniform_law (fun v => mass_nonneg uniform_law (rep o v)) (uniform_pos v)
  exact (uniform_pos j).trans_le (atom_le_mass uniform_law _ j)

private theorem uniform_code {A : Type*} [DecidableEq A] (V : Finset A) (hV : V.Nonempty)
    (w : A → ℝ) (hpos : ∀ a ∈ V, 0 < w a) (hn : ∑ a ∈ V, w a ≤ 1) :
    Real.logb 2 V.card ≤ -expect (uniform V) (fun a => Real.logb 2 (w a.1)) := by
  have : Nonempty V := hV.to_subtype
  have he : univ.image (Subtype.val : V → A) = V := by ext; simp
  have hm (v : V) : mass (uniform V) Subtype.val (v : A) = (V.card : ℝ)⁻¹ := by
    simp [mass,uniform]
  have hu := entropy_le_cross_sub (uniform_law (α := V)) Subtype.val w
    (fun a ha => (hpos a (he ▸ ha)).le) (fun a ha h => False.elim ((hpos a (he ▸ ha)).ne' h)) (by rw [he]; exact hn)
  rw [entropy_as_expect] at hu
  simp only [hm,expect_const uniform_law,Real.logb_inv,neg_neg] at hu
  exact hu

variable [DecidableEq Y] [DecidableEq Z]

omit [DecidableEq X] in
private theorem joint_sum {q : X → ℝ} (f : X → Y) (g : X → Z) (z : Z) :
    ∑ y ∈ univ.image f, mass q (fun x => (g x,f x)) (z,y) = mass q g z := by
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases he : g x = z <;> simp [he]

theorem conditional_code [DecidableEq I] [Nonempty I] {q : Ω → ℝ} (hq : IsLaw q)
    (V : Ω → Finset (I → Y)) (hV : ∀ o, (V o).Nonempty) (rep : ∀ o, V o → I → X)
    (f : X → Y) (g : X → Z) (fixed : Ω → I → Z)
    (hf : ∀ o (v : V o) j, f (rep o v j) = v.1 j)
    (hg : ∀ o (v : V o) j, g (rep o v j) = fixed o j) :
    expect q (fun o => Real.logb 2 (V o).card) ≤
      Fintype.card I * condEntropy (rerouted q V rep) f g := by
  let r := rerouted q V rep
  let joint (x : X) := (g x,f x)
  let score (x : X) := Real.logb 2 (mass r g (g x)) - Real.logb 2 (mass r joint (joint x))
  have hr : IsLaw r := rerouted_law hq V hV rep
  have hEq : expect r score = condEntropy r f g := by
    rw [condEntropy,entropy_as_expect,entropy_as_expect]
    unfold score joint
    rw [expect_sub]
    ring
  have h (o : Ω) (ho : 0 < q o) : Real.logb 2 (V o).card ≤
      expect (uniform (V o)) (fun v => ∑ j, score (rep o v j)) := by
    let w (j : I) (y : Y) := mass r joint (fixed o j,y) / mass r g (fixed o j)
    have hw (j : I) (y : Y) : 0 ≤ w j y := div_nonneg (mass_nonneg hr _ _) (mass_nonneg hr _ _)
    have hj (j : I) : ∑ y ∈ univ.image f, w j y ≤ 1 := by
      simp only [w,← sum_div,joint,joint_sum]
      exact div_self_le_one _
    have hs : ∑ v ∈ V o, ∏ j, w j (v j) ≤ 1 := by
      have hsub : V o ⊆ Fintype.piFinset (fun _ : I => univ.image f) := by
        intro v hv
        exact Fintype.mem_piFinset.mpr (fun j => ⟨rep o ⟨v,hv⟩ j,mem_univ _,hf o ⟨v,hv⟩ j⟩ |> mem_image.mpr)
      apply (sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => prod_nonneg (fun j _ => hw j (v j)))).trans
      rw [sum_prod_piFinset]
      exact prod_le_one₀ (fun j _ => sum_nonneg fun y _ => hw j y) (fun j _ => hj j)
    have hp (v : V o) (j : I) : 0 < mass r joint (fixed o j,v.1 j) ∧ 0 < mass r g (fixed o j) := by
      have hh := rerouted_pos hq V hV rep o ho v j
      have ej : joint (rep o v j) = (fixed o j,v.1 j) := Prod.ext (hg o v j) (hf o v j)
      exact ⟨ej ▸ hh.trans_le (atom_le_mass hr joint _), hg o v j ▸ hh.trans_le (atom_le_mass hr g _)⟩
    have hlog (v : V o) : Real.logb 2 (∏ j, w j (v.1 j)) = -(∑ j, score (rep o v j)) := by
      rw [Real.logb_prod,← sum_neg_distrib]
      · apply sum_congr rfl
        intro j _
        dsimp only [w]
        rw [Real.logb_div (hp v j).1.ne' (hp v j).2.ne']
        simp [score,joint,hg,hf]
      · exact fun j _ => (div_pos (hp v j).1 (hp v j).2).ne'
    have hh := uniform_code (V o) (hV o) (fun v => ∏ j, w j (v j))
      (fun v hv => prod_pos fun j _ => div_pos (hp ⟨v,hv⟩ j).1 (hp ⟨v,hv⟩ j).2) hs
    simpa only [hlog,expect,mul_neg,sum_neg_distrib,neg_neg] using hh
  have hsize : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have havg (F : I → ℝ) : ∑ j, F j = (Fintype.card I : ℝ) * expect (uniform I) F := by
    simp [expect,uniform,← mul_sum,hsize.ne']
  calc
    _ ≤ _ := expect_mono hq h
    _ = (Fintype.card I : ℝ) * expect r score := by
      have he (o : Ω) (v : V o) := havg (fun j => score (rep o v j))
      simp_rw [he,expect_scale]
      dsimp only [r]
      rw [rerouted_expect]
    _ = _ := by rw [hEq]

end GmrNonabelian.Types
end
