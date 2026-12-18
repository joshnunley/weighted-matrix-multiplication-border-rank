import WShort
noncomputable section
namespace Corner
open Module Matrix

variable {R K : Type*} [CommRing R] [Field K]

def minor (a b : Vec R) (i j : I) := a i * b j - a j * b i

/-- Coordinate s is the coefficient of the triple wedge omitting s.
    The last index is the coordinate of the third input. -/
def wedge (a b : Vec R) : Matrix I I R :=
  let d := minor a b
  !![0, d 2 3, d 3 1, d 1 2;
     d 2 3, 0, d 3 0, d 0 2;
     d 1 3, d 3 0, 0, d 0 1;
     d 1 2, d 2 0, d 0 1, 0]

theorem wedge_zero (a : Vec R) : wedge a a = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wedge,minor,mul_comm]

theorem wedge_total_zero {a b : Vec R} (h : ∀ i j, minor a b i j = 0) :
    wedge a b = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wedge,h]

def twoCols (a b : Vec R) : Matrix I (Fin 2) R := Matrix.of fun i => ![a i,b i]

theorem wedge_kills (a b : Vec R) : wedge a b * twoCols a b = 0 := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [wedge,twoCols,minor] <;> ring

theorem wedge_rank (a b : Vec K) : (wedge a b).rank ≤ 2 := by
  by_cases h : ∀ i j, minor a b i j = 0
  · rw [wedge_total_zero h,Matrix.rank_zero]; decide
  push Not at h
  obtain ⟨i,j,h⟩ := h
  have hdet : ((twoCols a b).submatrix ![i,j] id).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simpa [twoCols,minor,mul_comm] using h
  have hw := Matrix.rank_submatrix_le (twoCols a b) ![i,j] id
  rw [Matrix.rank_of_det_ne_zero hdet,Fintype.card_fin] at hw
  have hk := Matrix.rank_add_rank_le_card_of_mul_eq_zero (wedge_kills a b)
  change _ ≤ Fintype.card (Fin 4) at hk
  rw [Fintype.card_fin] at hk
  omega

end Corner
end

#print axioms Corner.wedge_kills
#print axioms Corner.wedge_rank
