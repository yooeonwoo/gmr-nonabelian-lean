module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
namespace GmrNonabelian

open scoped Pointwise

def productSet {G : Type*} [Group G] [DecidableEq G] {n : ℕ}
    (A : Fin n → Finset G) : Finset G :=
  (List.ofFn A).prod

def sliceMax {G : Type*} [Group G] [DecidableEq G] {n : ℕ}
    (A : Fin n → Finset G) (i : Fin n) : ℕ :=
  (A i).sup fun a => (productSet (Function.update A i {a})).card

def fourSets {G : Type*} (A B C D : Finset G) : Fin 4 → Finset G :=
  ![A, B, C, D]

abbrev Square := DihedralGroup 4

def endpointA : Finset Square := {1, .sr 1}

def endpointD : Finset Square := {1, .sr 0}

def markedWord (m : ℕ) (base : Square) (p : Option (Fin m)) : Fin m → Square :=
  fun j => if p = some j then .sr 2 else base

def setA (m : ℕ) := Fintype.piFinset (fun _ : Fin m => endpointA)

def setD (m : ℕ) := Fintype.piFinset (fun _ : Fin m => endpointD)

def setB (m : ℕ) := Finset.univ.image (markedWord m 1)

def setC (m : ℕ) := Finset.univ.image (markedWord m (.r 1))

def exampleSets (m : ℕ) := fourSets (setA m) (setB m) (setC m) (setD m)

noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p))

def IsLaw {α : Type*} [Fintype α] (q : α → ℝ) : Prop :=
  (∀ x, 0 ≤ q x) ∧ ∑ x, q x = 1

noncomputable def mass {α β : Type*} [Fintype α] [DecidableEq β]
    (q : α → ℝ) (f : α → β) (b : β) : ℝ :=
  ∑ x, if f x = b then q x else 0

noncomputable def entropy {α β : Type*} [Fintype α] [DecidableEq β]
    (q : α → ℝ) (f : α → β) : ℝ :=
  ∑ b ∈ Finset.univ.image f, -(mass q f b * Real.logb 2 (mass q f b))

noncomputable def condEntropy {α β γ : Type*} [Fintype α] [DecidableEq β] [DecidableEq γ]
    (q : α → ℝ) (f : α → β) (g : α → γ) : ℝ :=
  entropy q (fun x => (g x, f x)) - entropy q g

def couplings {n : ℕ} {D : Fin n → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (p : ∀ i, D i → ℝ) : Set ((∀ i, D i) → ℝ) :=
  {q | IsLaw q ∧ ∀ i a, mass q (fun x => x i) a = p i a}

noncomputable def maximum {α : Type*} (feasible : Set α) (F : α → ℝ) : ℝ :=
  sSup (F '' feasible)

def cardInequality (n : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (A : Fin n → Finset G),
    (∀ i, (A i).Nonempty) → (productSet A).card ^ (n - 1) ≤ ∏ i, sliceMax A i

def tupleProduct {n : ℕ} {G : Type*} [Group G] {A : Fin n → Finset G}
    (x : ∀ i, A i) : G :=
  (List.ofFn (fun i => (x i : G))).prod

def entropyInequality (n : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (A : Fin n → Finset G)
    (p : ∀ i, A i → ℝ), (∀ i, IsLaw (p i)) →
      (n - 1 : ℕ) * maximum (couplings p) (fun q => entropy q tupleProduct) ≤
        ∑ i, maximum (couplings p) (fun q => condEntropy q tupleProduct (fun x => x i))

abbrev Bits := Bool × Bool × Bool × Bool

def bitX (t : Bits) := t.1
def bitY (t : Bits) := t.2.1
def bitZ (t : Bits) := t.2.2.1
def bitW (t : Bits) := t.2.2.2

def factorX (t : Bits) : Square := if bitX t then .sr 1 else 1
def factorY (t : Bits) : Square := if bitY t then .sr 2 else 1
def factorZ (t : Bits) : Square := if bitZ t then .sr 2 else .r 1
def factorW (t : Bits) : Square := if bitW t then .sr 0 else 1

def fullProduct (t : Bits) := factorX t * factorY t * factorZ t * factorW t
def leftTriple (t : Bits) := factorX t * factorY t * factorZ t
def rightTriple (t : Bits) := factorY t * factorZ t * factorW t

def squareCouplings (ε : ℝ) : Set (Bits → ℝ) :=
  {q | IsLaw q ∧ mass q bitX true = 1/2 ∧ mass q bitY true = ε ∧
    mass q bitZ true = ε ∧ mass q bitW true = 1/2}

noncomputable def diagonalLaw (ε : ℝ) (t : Bits) : ℝ :=
  if bitY t = bitZ t then (if bitY t then ε/4 else (1-ε)/4) else 0

noncomputable def balancedLaw (ε : ℝ) (t : Bits) : ℝ :=
  if bitY t || bitZ t then ε/8 else (2-3*ε)/8

noncomputable def entropyGap (ε : ℝ) : ℝ :=
  3 * maximum (squareCouplings ε) (fun q => entropy q fullProduct) -
    (maximum (squareCouplings ε) (fun q => entropy q rightTriple) +
     maximum (squareCouplings ε) (fun q => condEntropy q fullProduct bitY) +
     maximum (squareCouplings ε) (fun q => condEntropy q fullProduct bitZ) +
     maximum (squareCouplings ε) (fun q => entropy q leftTriple))

end GmrNonabelian
end
