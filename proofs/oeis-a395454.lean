import OMAStatements.S_oeis_a395454
import Mathlib

open Polynomial

namespace OMA.S_oeis_a395454

lemma tri : triangle 1 0 = 0 ∧ triangle 1 1 = 0 ∧ triangle 2 0 = 0 ∧
    triangle 2 1 = 2 ∧ triangle 2 2 = 0 := by
  decide

lemma row_one : rowPolynomial 1 = 0 := by
  unfold rowPolynomial
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp [tri.1, tri.2.1]

lemma row_two_coeff : (rowPolynomial 2).coeff 1 = 2 := by
  unfold rowPolynomial
  simp [Finset.sum_range_succ, tri.2.2.1, tri.2.2.2.1, tri.2.2.2.2]

lemma rhs_two : recurrenceRHS 2 = 0 := by
  unfold recurrenceRHS
  rw [row_one]
  simp
  exact Or.inl (by norm_num)

end OMA.S_oeis_a395454

open OMA.S_oeis_a395454 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a395454.main) := by
  intro h
  have h2 := congrArg (fun p => Polynomial.coeff p 1) (h 2 le_rfl)
  simp only [rhs_two, row_two_coeff, Polynomial.coeff_zero] at h2
  norm_num at h2
