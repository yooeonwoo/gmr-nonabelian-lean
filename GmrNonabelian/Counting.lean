module

public import GmrNonabelian.Defs
public import Mathlib.Tactic

@[expose] public section
namespace GmrNonabelian

open scoped Pointwise
open Finset Fintype

namespace Counting

variable {m : ℕ} {K : Type*} [DecidableEq K]
abbrev Pos (m : ℕ) := Option (Fin m)
abbrev Label (m : ℕ) (K : Type*) := Option (Fin m × K)

def symbol (z : Label m K) (j : Fin m) : Option K :=
  match z with
  | none => none
  | some (i, k) => if i = j then some k else none

omit [DecidableEq K] in
theorem symbol_injective : Function.Injective (symbol (m := m) (K := K)) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => simpa [symbol] using congrFun h b.1
  | some a =>
    cases b with
    | none => simpa [symbol] using congrFun h a.1
    | some b =>
      obtain ⟨i,k⟩ := a
      obtain ⟨j,l⟩ := b
      have h' := congrFun h i
      by_cases hij : j = i
      · subst j
        simpa [symbol] using h'
      · simp [symbol, hij] at h'

def box (T : Option K → Finset Square) (z : Label m K) :=
  piFinset (fun j => T (symbol z j))

omit [DecidableEq K] in
theorem count_boxes (T : Option K → Finset Square) (d : ℕ)
    (hs : ∀ k, (T k).card = d) (hd : Pairwise (fun i j => Disjoint (T i) (T j)))
    (L : Finset (Label m K)) :
    (L.biUnion (box T)).card = L.card * d^m := by
  have hbox (z : Label m K) : (box T z).card = d^m := by
    simp [box, card_piFinset, hs]
  rw [card_biUnion]
  · simp [hbox]
  · intro a _ b _ hab
    have hn : ¬ ∀ j, symbol a j = symbol b j :=
      fun h => hab (symbol_injective (funext h))
    obtain ⟨j,hj⟩ := Classical.not_forall.mp hn
    exact piFinset_disjoint_of_disjoint _ _ (hd hj)

def localSet (P R : Finset Square) (b c : Square) :=
  P * {b} * {c} * R

theorem box_mul (P Q : Fin m → Finset Square) :
    piFinset P * piFinset Q = piFinset (fun j => P j * Q j) :=
  (piFinset_image₂ (fun _ => (· * ·)) P Q).symm

theorem expand (P R : Finset Square) (I J : Finset (Pos m))
    (T : Option K → Finset Square) (label : Pos m → Pos m → Label m K)
    (ht : ∀ u v j, localSet P R (markedWord m 1 u j) (markedWord m (.r 1) v j) =
      T (symbol (label u v) j)) :
    piFinset (fun _ : Fin m => P) * I.image (markedWord m 1) *
      J.image (markedWord m (.r 1)) * piFinset (fun _ : Fin m => R) =
      (image₂ label I J).biUnion (box T) := by
  have hf (u v : Pos m) :
      piFinset (fun _ : Fin m => P) * {markedWord m 1 u} * {markedWord m (.r 1) v} *
        piFinset (fun _ : Fin m => R) = box T (label u v) := by
    rw [← piFinset_singleton (markedWord m 1 u), ← piFinset_singleton (markedWord m (.r 1) v),
      box_mul, box_mul, box_mul]
    exact congrArg piFinset (funext (ht u v))
  ext x
  simp only [mem_biUnion, exists_mem_image₂, ← hf, mem_mul, mem_image, mem_singleton]
  aesop

def both (u v : Pos m) : Label m Unit :=
  if u = v then u.map (·, ()) else none

def first (u v : Pos m) : Label m Bool :=
  u.map (fun i => (i, decide (u = v)))

def last (u v : Pos m) : Label m Bool := first v u

def bothBlocks : Option Unit → Finset Square
  | none => {.r 1, .sr 3, .sr 2, .r 2}
  | some _ => {1, .sr 0, .sr 1, .r 3}

def firstBlocks : Option Bool → Finset Square
  | none => {.r 1, .sr 2}
  | some false => {.sr 3, .r 2}
  | some true => {1, .sr 1}

def lastBlocks : Option Bool → Finset Square
  | none => {.r 1, .sr 3}
  | some false => {.sr 2, .r 2}
  | some true => {1, .sr 0}

private theorem both_local (b c : Bool) :
    localSet endpointA endpointD (if b then .sr 2 else 1) (if c then .sr 2 else .r 1) =
      bothBlocks (if b && c then some () else none) := by decide +revert

private theorem first_local (b c : Bool) :
    localSet endpointA 1 (if b then .sr 2 else 1) (if c then .sr 2 else .r 1) =
      firstBlocks (if b then some c else none) := by decide +revert

private theorem last_local (b c : Bool) :
    localSet 1 endpointD (if b then .sr 2 else 1) (if c then .sr 2 else .r 1) =
      lastBlocks (if c then some b else none) := by decide +revert

private theorem symbol_both (u v : Pos m) (j : Fin m) :
    symbol (both u v) j = if u = some j ∧ v = some j then some () else none := by
  cases u <;> cases v <;> simp [both, symbol]; split_ifs <;> simp_all

private theorem symbol_first (u v : Pos m) (j : Fin m) :
    symbol (first u v) j = if u = some j then some (decide (v = some j)) else none := by
  cases u <;> simp [first, symbol]; split_ifs <;> simp_all [eq_comm]

theorem full_expand (I J : Finset (Pos m)) :
    piFinset ((fun _ : Fin m => endpointA) : Fin m → Finset Square) * I.image (markedWord m 1) *
      J.image (markedWord m (.r 1)) * piFinset ((fun _ : Fin m => endpointD) : Fin m → Finset Square) =
      (image₂ both I J).biUnion (box bothBlocks) :=
  expand (m := m) endpointA endpointD I J bothBlocks both (by
    intro u v j
    simpa [markedWord, symbol_both] using
      both_local (decide (u = some j)) (decide (v = some j)))

theorem first_expand (I J : Finset (Pos m)) :
    piFinset ((fun _ : Fin m => endpointA) : Fin m → Finset Square) * I.image (markedWord m 1) *
      J.image (markedWord m (.r 1)) * piFinset ((fun _ : Fin m => 1) : Fin m → Finset Square) =
      (image₂ first I J).biUnion (box firstBlocks) :=
  expand (m := m) endpointA 1 I J firstBlocks first (by
    intro u v j
    simpa [markedWord, symbol_first] using
      first_local (decide (u = some j)) (decide (v = some j)))

theorem last_expand (I J : Finset (Pos m)) :
    piFinset ((fun _ : Fin m => 1) : Fin m → Finset Square) * I.image (markedWord m 1) *
      J.image (markedWord m (.r 1)) * piFinset ((fun _ : Fin m => endpointD) : Fin m → Finset Square) =
      (image₂ last I J).biUnion (box lastBlocks) :=
  expand (m := m) 1 endpointD I J lastBlocks last (by
    intro u v j
    simpa [markedWord, last, symbol_first] using
      last_local (decide (u = some j)) (decide (v = some j)))

end Counting
end GmrNonabelian
end
