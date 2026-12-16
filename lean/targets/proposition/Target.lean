import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic

abbrev Cell37448 (h w : ℕ) := Fin h × Fin w
abbrev Image37448 (h w a : ℕ) := Cell37448 h w → Fin a
abbrev Shape37448 := ℕ → ℕ → Prop

-- The two indices count the available set variables and cell variables.
inductive Matrix37448 (a sets : ℕ) : ℕ → Type
  | same {r} (i j : Fin r) : Matrix37448 a sets r
  | right {r} (i j : Fin r) : Matrix37448 a sets r
  | down {r} (i j : Fin r) : Matrix37448 a sets r
  | ink {r} (i : Fin r) (letter : Fin a) : Matrix37448 a sets r
  | marked {r} (i : Fin r) (predicate : Fin sets) : Matrix37448 a sets r
  | neg {r} (p : Matrix37448 a sets r) : Matrix37448 a sets r
  | conj {r} (p q : Matrix37448 a sets r) : Matrix37448 a sets r
  | someCell {r} (p : Matrix37448 a sets (r+1)) : Matrix37448 a sets r

def interpret37448 {h w a sets : ℕ} (P : Image37448 h w a) (U : Fin sets → Set (Cell37448 h w)) :
    {r : ℕ} → Matrix37448 a sets r → (Fin r → Cell37448 h w) → Prop
  | _, .same i j, e => e i = e j
  | _, .right i j, e => (e i).1 = (e j).1 ∧ (e i).2.val + 1 = (e j).2.val
  | _, .down i j, e => (e i).2 = (e j).2 ∧ (e i).1.val + 1 = (e j).1.val
  | _, .ink i c, e => P (e i) = c
  | _, .marked i s, e => e i ∈ U s
  | _, .neg p, e => ¬ interpret37448 P U p e
  | _, .conj p q, e => interpret37448 P U p e ∧ interpret37448 P U q e
  | _, .someCell p, e => ∃ x, interpret37448 P U p (Fin.cases x e)

-- A prefix is a sequence of alternating monadic blocks. Block lengths can be zero.
inductive Sentence37448 (a : ℕ) : Bool → ℕ → ℕ → Type
  | body {b s} (p : Matrix37448 a s 0) : Sentence37448 a b 0 s
  | block {b k s} (n : ℕ) (p : Sentence37448 a (!b) k (n+s)) : Sentence37448 a b (k+1) s

def holds37448 {h w a : ℕ} (P : Image37448 h w a) :
    {b : Bool} → {k s : ℕ} → Sentence37448 a b k s → (Fin s → Set (Cell37448 h w)) → Prop
  | _, _, _, .body p, U => interpret37448 P U p Fin.elim0
  | b, _, _, .block n p, U =>
      let test := fun V : Fin n → Set (Cell37448 h w) => holds37448 P p (Fin.addCases V U)
      if b then ∃ V, test V else ∀ V, test V

def separates37448 (D : Shape37448) (k : ℕ) : Prop :=
  ∃ a : ℕ, 0 < a ∧ ∃ p : Sentence37448 a true (k+1) 0, ∀ q : Sentence37448 a true k 0,
    ∃ h w : ℕ, 0 < h ∧ 0 < w ∧ D h w ∧
      ∃ P : Image37448 h w a, ¬ (holds37448 P p Fin.elim0 ↔ holds37448 P q Fin.elim0)

def bounded37448 (c d : ℕ) : Shape37448 := fun h w => w ≤ c * h ^ d ∧ h ≤ c * w ^ d

def wishpool_target_prop : Prop :=
  ∀ c d : ℕ, 1 ≤ c → 1 ≤ d → ∀ k : ℕ, separates37448 (bounded37448 c d) k