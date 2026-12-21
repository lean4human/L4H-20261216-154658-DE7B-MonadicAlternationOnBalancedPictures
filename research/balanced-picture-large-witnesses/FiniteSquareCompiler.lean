import PrefixSplice

namespace SquarePictures

def existsRow (a row : ℕ) : Matrix37448 a 0 0 :=
  .someCell (rowAddress a row 0)

theorem interpret_existsRow {n a : ℕ} (P : Image37448 n n a) (row : ℕ) :
    interpret37448 P Fin.elim0 (existsRow a row) Fin.elim0 ↔ row < n := by
  simp only [existsRow, interpret37448, interpret_rowAddress, Fin.cases_zero]
  constructor
  · rintro ⟨x, rfl⟩
    exact x.1.isLt
  · intro within
    exact ⟨(⟨row, within⟩, ⟨0, by omega⟩), rfl⟩

def sideMatrix (a k : ℕ) : Matrix37448 a 0 0 :=
  .conj (existsRow a k) (.neg (existsRow a (k + 1)))

theorem interpret_sideMatrix {n a : ℕ} (P : Image37448 n n a) (k : ℕ) :
    interpret37448 P Fin.elim0 (sideMatrix a k) Fin.elim0 ↔ n = k + 1 := by
  simp only [sideMatrix, interpret37448, interpret_existsRow]
  omega

def contradictionMatrix (a : ℕ) : Matrix37448 a 0 0 :=
  let p : Matrix37448 a 0 0 := .someCell (.same 0 0)
  .conj p (.neg p)

@[simp] theorem interpret_contradictionMatrix {n a : ℕ} (P : Image37448 n n a) :
    ¬ interpret37448 P Fin.elim0 (contradictionMatrix a) Fin.elim0 := by
  intro valid
  exact valid.2 valid.1

def conjunction {a : ℕ} : List (Matrix37448 a 0 0) → Matrix37448 a 0 0
  | [] => .neg (contradictionMatrix a)
  | item :: rest => .conj item (conjunction rest)

theorem interpret_conjunction {n a : ℕ} (P : Image37448 n n a)
    (items : List (Matrix37448 a 0 0)) :
    interpret37448 P Fin.elim0 (conjunction items) Fin.elim0 ↔
      ∀ item ∈ items, interpret37448 P Fin.elim0 item Fin.elim0 := by
  induction items with
  | nil => simp [conjunction, interpret37448]
  | cons item rest ih => simp [conjunction, interpret37448, ih]

noncomputable def imageMatrix {a : ℕ} (k : ℕ) (picture : Image37448 (k+1) (k+1) a) :
    Matrix37448 a 0 0 :=
  .conj (sideMatrix a k)
    (conjunction ((Finset.univ : Finset (Cell37448 (k+1) (k+1))).toList.map
      (fun x => letterAt x.1.val x.2.val (picture x))))

theorem interpret_imageMatrix_at_size {a : ℕ} (k : ℕ)
    (picture input : Image37448 (k+1) (k+1) a) :
    interpret37448 input Fin.elim0 (imageMatrix k picture) Fin.elim0 ↔ input = picture := by
  simp only [imageMatrix, interpret37448, interpret_sideMatrix, interpret_conjunction,
    List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const, true_and,
    interpret_letterAt]
  constructor
  · intro check
    funext x
    obtain ⟨y, row, col, ink⟩ := check x
    have same : y = x := Prod.ext (Fin.ext row) (Fin.ext col)
    simpa only [same] using ink
  · rintro rfl x
    exact ⟨x, rfl, rfl, rfl⟩

theorem interpret_imageMatrix_wrong_size {a n : ℕ} (k : ℕ)
    (picture : Image37448 (k+1) (k+1) a) (input : Image37448 n n a) (hne : n ≠ k+1) :
    ¬ interpret37448 input Fin.elim0 (imageMatrix k picture) Fin.elim0 := by
  intro valid
  exact hne ((interpret_sideMatrix input k).mp valid.1)

def matrixUnion {a : ℕ} : List (Matrix37448 a 0 0) → Matrix37448 a 0 0
  | [] => contradictionMatrix a
  | p :: ps => matrixOr p (matrixUnion ps)

theorem interpret_matrixUnion {a n : ℕ} (P : Image37448 n n a)
    (items : List (Matrix37448 a 0 0)) :
    interpret37448 P Fin.elim0 (matrixUnion items) Fin.elim0 ↔
      ∃ item ∈ items, interpret37448 P Fin.elim0 item Fin.elim0 := by
  induction items with
  | nil => simp [matrixUnion]
  | cons item rest ih => simp [matrixUnion, interpret_matrixOr, ih]

noncomputable def compileSquare {a : ℕ} (k : ℕ) (f : Image37448 (k+1) (k+1) a → Prop) :
    Matrix37448 a 0 0 := by
  classical
  exact matrixUnion ((Finset.univ.filter f).toList.map (imageMatrix k))

theorem interpret_compileSquare {a : ℕ} (k : ℕ) (f : Image37448 (k+1) (k+1) a → Prop)
    (input : Image37448 (k+1) (k+1) a) :
    interpret37448 input Fin.elim0 (compileSquare k f) Fin.elim0 ↔ f input := by
  classical
  rw [compileSquare, interpret_matrixUnion]
  constructor
  · rintro ⟨item, member, valid⟩
    obtain ⟨picture, selected, rfl⟩ := List.mem_map.mp member
    rw [(interpret_imageMatrix_at_size k picture input).mp valid]
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp selected)).2
  · intro accepts
    exact ⟨imageMatrix k input,
      List.mem_map.mpr ⟨input, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, accepts⟩), rfl⟩,
      (interpret_imageMatrix_at_size k input input).mpr rfl⟩

theorem interpret_compileSquare_other_size {a n : ℕ} (k : ℕ)
    (f : Image37448 (k+1) (k+1) a → Prop) (input : Image37448 n n a) (hne : n ≠ k+1) :
    ¬ interpret37448 input Fin.elim0 (compileSquare k f) Fin.elim0 := by
  classical
  rw [compileSquare, interpret_matrixUnion]
  rintro ⟨item, member, valid⟩
  obtain ⟨picture, _, rfl⟩ := List.mem_map.mp member
  exact interpret_imageMatrix_wrong_size k picture input hne valid

/-- For any finite list of positive sizes, one first-order matrix agrees
with the given language at those sizes. -/
theorem compile_small_squares {a : ℕ} (f : ∀ n : ℕ, Image37448 n n a → Prop) (bound : ℕ) :
    ∃ repair : Matrix37448 a 0 0, ∀ n : ℕ, 0 < n → n ≤ bound →
      ∀ P : Image37448 n n a, interpret37448 P Fin.elim0 repair Fin.elim0 ↔ f n P := by
  induction bound with
  | zero =>
      exact ⟨matrixUnion [], fun n pos within => (by omega : False).elim⟩
  | succ bound ih =>
      obtain ⟨previous, agrees⟩ := ih
      let atBound := compileSquare bound (f (bound + 1))
      let smaller := Matrix37448.conj previous (.neg (sideMatrix a bound))
      refine ⟨matrixOr smaller atBound, fun n positive within P => ?_⟩
      rw [interpret_matrixOr]
      simp only [smaller, interpret37448, interpret_sideMatrix]
      by_cases exactSize : n = bound + 1
      · subst n
        simpa only [not_true_eq_false, and_false, false_or] using
          interpret_compileSquare bound (f (bound + 1)) P
      · have absent : ¬ interpret37448 P Fin.elim0 atBound Fin.elim0 :=
          interpret_compileSquare_other_size bound (f (bound + 1)) P exactSize
        simp only [exactSize, not_false_eq_true, and_true, absent, or_false]
        exact agrees n positive (by omega) P

end SquarePictures

#print axioms SquarePictures.compile_small_squares
