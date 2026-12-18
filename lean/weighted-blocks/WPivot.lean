import WSingular
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K]

theorem absorb_weights {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix I n K) (Q : Matrix n I K) {F : n → K} (h : ∀ i, F i ≠ 0) (D : n → K) :
    P * Matrix.diagonal F * Matrix.diagonal (fun i => D i / F i) * Q =
    P * Matrix.diagonal D * Q := by
  rw [Matrix.mul_assoc P,diagonal_mul_diagonal]
  simp only [mul_div_cancel₀ _ (h _)]

theorem drop_weight (P : Matrix I Five K) (Q : Matrix Five I K) (F : Five → K) (u : Five) :
    P.submatrix id u.succAbove * Matrix.diagonal (F ∘ u.succAbove) * Q.submatrix u.succAbove id =
    P * Matrix.diagonal F * Q - F u • vecMulVec (fun i => P i u) (Q u) := by
  ext i j
  rw [Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply,
    Fin.sum_univ_succAbove (fun k => (P * Matrix.diagonal F) i k * Q k j) u]
  simp only [Matrix.mul_diagonal,Matrix.submatrix_apply,id_eq,Function.comp_apply,
    Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
  ring

/-- Any five-term factorization of the identity either has five active
    coefficients or leaves a common rank-one correction of two commuting slices. -/
theorem pivot_impossible {P : Matrix I Five K} {Q : Matrix Five I K} {F D E : Five → K}
    {p x q : K}
    (hi : P * Matrix.diagonal F * Q = 1)
    (hu : P * Matrix.diagonal D * Q = flagU p x q)
    (hv : P * Matrix.diagonal E * Q = flagV) : False := by
  by_cases h : ∀ i, F i ≠ 0
  · exact active_pivot hi ((absorb_weights P Q h D).trans hu) ((absorb_weights P Q h E).trans hv)
  push Not at h
  obtain ⟨u,hz⟩ := h
  let L : Four K := P.submatrix id u.succAbove
  let R : Four K := Q.submatrix u.succAbove id
  have he : L * Matrix.diagonal (F ∘ u.succAbove) * R = 1 := by
    rw [show L * Matrix.diagonal (F ∘ u.succAbove) * R = _ from drop_weight P Q F u]
    simp [hi,hz]
  have hn (i) : (F ∘ u.succAbove) i ≠ 0 := by
    rw [Matrix.mul_assoc] at he
    have hf := mul_eq_one_comm.mp he
    rw [Matrix.mul_assoc] at hf
    have ha := congrFun (congrFun hf i) i
    rw [Matrix.diagonal_mul,Matrix.one_apply_eq] at ha
    exact left_ne_zero_of_mul (ha ▸ one_ne_zero : _ ≠ (0 : K))
  have hd := (absorb_weights L R hn (D ∘ u.succAbove)).trans (drop_weight P Q D u)
  have ht := (absorb_weights L R hn (E ∘ u.succAbove)).trans (drop_weight P Q E u)
  rw [hu] at hd
  rw [hv] at ht
  exact singular_pivot he hd ht

end Corner
end

#print axioms Corner.drop_weight
#print axioms Corner.pivot_impossible
