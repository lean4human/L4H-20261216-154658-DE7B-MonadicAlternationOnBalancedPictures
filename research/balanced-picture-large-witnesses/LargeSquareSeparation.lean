import FiniteSquareCompiler

namespace SquarePictures

theorem repair_sentence_on_small_squares {a j k : ℕ}
    (p : Sentence37448 a true j 0) (q : Sentence37448 a true k 0) (bound : ℕ)
    (large : ∀ n : ℕ, bound < n → ∀ P : Image37448 n n a,
      holds37448 P p Fin.elim0 ↔ holds37448 P q Fin.elim0) :
    ∃ r : Sentence37448 a true k 0, ∀ n : ℕ, 0 < n → ∀ P : Image37448 n n a,
      holds37448 P p Fin.elim0 ↔ holds37448 P r Fin.elim0 := by
  obtain ⟨repair, agrees⟩ :=
    compile_small_squares (fun _ P => holds37448 P p Fin.elim0) bound
  let guard := Matrix37448.neg (existsRow a bound)
  refine ⟨splicePrefix guard repair q, fun n positive P => ?_⟩
  rw [holds_splicePrefix]
  have test : interpret37448 P Fin.elim0 guard Fin.elim0 ↔ ¬ bound < n :=
    not_congr (interpret_existsRow P bound)
  rw [test]
  by_cases above : bound < n
  · simpa [above] using large n above P
  · simpa [above] using (agrees n positive (Nat.le_of_not_gt above) P).symm

def separatesLargeSquares (k : ℕ) : Prop :=
  ∃ a : ℕ, 0 < a ∧ ∃ p : Sentence37448 a true (k + 1) 0,
    ∀ (q : Sentence37448 a true k 0) (bound : ℕ),
      ∃ n : ℕ, bound < n ∧ ∃ P : Image37448 n n a,
        ¬ (holds37448 P p Fin.elim0 ↔ holds37448 P q Fin.elim0)

/-- Any separating sentence on square pictures has counterexamples to
each proposed lower-level equivalent at arbitrarily large sizes. -/
theorem separates_squares_iff_arbitrarily_large (k : ℕ) :
    separates37448 (fun h w => h = w) k ↔ separatesLargeSquares k := by
  classical
  constructor
  · rintro ⟨a, positive, p, separates⟩
    refine ⟨a, positive, p, fun q bound => ?_⟩
    by_contra! eventual
    obtain ⟨r, repaired⟩ := repair_sentence_on_small_squares p q bound eventual
    obtain ⟨n, w, hn, _, same, P, fails⟩ := separates r
    subst w
    exact fails (repaired n hn P)
  · rintro ⟨a, positive, p, separates⟩
    refine ⟨a, positive, p, fun q => ?_⟩
    obtain ⟨n, hn, P, fails⟩ := separates q 0
    exact ⟨n, n, hn, hn, rfl, P, fails⟩

/-- The balanced-picture problem is equivalent to finding a separating
sentence at every level whose witnesses can have arbitrary square sizes. -/
theorem target_iff_arbitrarily_large_square_separation :
    wishpool_target_prop ↔ ∀ k : ℕ, separatesLargeSquares k := by
  constructor
  · intro target k
    apply (separates_squares_iff_arbitrarily_large k).mp
    obtain ⟨a, positive, p, separates⟩ := target 1 1 le_rfl le_rfl k
    refine ⟨a, positive, p, fun q => ?_⟩
    obtain ⟨h, w, hp, wp, bounds, P, fails⟩ := separates q
    have simplified : w ≤ h ∧ h ≤ w := by simpa [bounded37448] using bounds
    exact ⟨h, w, hp, wp, Nat.le_antisymm simplified.2 simplified.1, P, fails⟩
  · intro target c d hc hd k
    obtain ⟨a, positive, p, separates⟩ := target k
    refine ⟨a, positive, p, fun q => ?_⟩
    obtain ⟨n, hn, P, fails⟩ := separates q 0
    have power : n ≤ n ^ d := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < n) hd
    have bound : n ≤ c * n ^ d := power.trans (by
      simpa using Nat.mul_le_mul_right (n ^ d) hc)
    exact ⟨n, n, hn, hn, ⟨bound, bound⟩, P, fails⟩

end SquarePictures

#print axioms SquarePictures.target_iff_arbitrarily_large_square_separation
