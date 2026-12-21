import Address

namespace SquarePictures

/-- A first-order matrix can be used under additional monadic variables
without inspecting their assignments. -/
def weakenFirstOrder {a s : ℕ} : {r : ℕ} → Matrix37448 a 0 r → Matrix37448 a s r
  | _, .same i j => .same i j
  | _, .right i j => .right i j
  | _, .down i j => .down i j
  | _, .ink i c => .ink i c
  | _, .marked _ s => Fin.elim0 s
  | _, .neg p => .neg (weakenFirstOrder p)
  | _, .conj p q => .conj (weakenFirstOrder p) (weakenFirstOrder q)
  | _, .someCell p => .someCell (weakenFirstOrder p)

theorem interpret_weakenFirstOrder {h w a s : ℕ} (P : Image37448 h w a)
    (U : Fin s → Set (Cell37448 h w)) {r : ℕ} (m : Matrix37448 a 0 r)
    (env : Fin r → Cell37448 h w) :
    interpret37448 P U (weakenFirstOrder m) env ↔ interpret37448 P Fin.elim0 m env := by
  induction m with
  | marked _ impossible => exact Fin.elim0 impossible
  | neg p ih => simp [weakenFirstOrder, interpret37448, ih]
  | conj p q ihp ihq => simp [weakenFirstOrder, interpret37448, ihp, ihq]
  | someCell p ih => simp [weakenFirstOrder, interpret37448, ih]
  | _ => rfl

def matrixOr {a s r : ℕ} (p q : Matrix37448 a s r) : Matrix37448 a s r :=
  .neg (.conj (.neg p) (.neg q))

theorem interpret_matrixOr {h w a s r : ℕ} (P : Image37448 h w a)
    (U : Fin s → Set (Cell37448 h w)) (p q : Matrix37448 a s r)
    (env : Fin r → Cell37448 h w) :
    interpret37448 P U (matrixOr p q) env ↔
      interpret37448 P U p env ∨ interpret37448 P U q env := by
  classical
  simp only [matrixOr, interpret37448]
  tauto

/-- Replace the behavior of a sentence on structures meeting a first-order
guard, while preserving all its monadic quantifier blocks. -/
def splicePrefix {a : ℕ} (guard repair : Matrix37448 a 0 0) :
    {b : Bool} → {k s : ℕ} → Sentence37448 a b k s → Sentence37448 a b k s
  | _, _, _, .body m => .body (matrixOr (.conj (weakenFirstOrder guard) (weakenFirstOrder repair))
      (.conj (.neg (weakenFirstOrder guard)) m))
  | _, _, _, .block n q => .block n (splicePrefix guard repair q)

theorem holds_splicePrefix {h w a : ℕ} (P : Image37448 h w a)
    (guard repair : Matrix37448 a 0 0) {b : Bool} {k s : ℕ}
    (q : Sentence37448 a b k s) (U : Fin s → Set (Cell37448 h w)) :
    holds37448 P (splicePrefix guard repair q) U ↔
      (interpret37448 P Fin.elim0 guard Fin.elim0 ∧
          interpret37448 P Fin.elim0 repair Fin.elim0) ∨
        (¬ interpret37448 P Fin.elim0 guard Fin.elim0 ∧ holds37448 P q U) := by
  classical
  induction q with
  | body m =>
    simp [splicePrefix, holds37448, interpret_matrixOr, interpret37448, interpret_weakenFirstOrder]
  | @block b k s n q ih =>
    by_cases useRepair : interpret37448 P Fin.elim0 guard Fin.elim0
    · cases b <;> simp [splicePrefix, holds37448, ih, useRepair]
    · cases b <;> simp [splicePrefix, holds37448, ih, useRepair]

end SquarePictures

#print axioms SquarePictures.holds_splicePrefix
