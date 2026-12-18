import WDefect
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K]

theorem defect_restrict {P : Matrix I Five K} {Q : Matrix Five I K}
    {z f : Five → K} (h : 1 - Q * P = vecMulVec z f) (D : Five → K) :
    Matrix.diagonal D * Q = Q * (P * Matrix.diagonal D * Q) +
      vecMulVec z (f ᵥ* (Matrix.diagonal D * Q)) ∧
    ∃ t : K, ∀ i, D i * z i = (Q *ᵥ ((P * Matrix.diagonal D) *ᵥ z)) i + z i * t := by
  have e : Q * P + vecMulVec z f = 1 := by rw [← h,add_sub_cancel]
  constructor
  · rw [← Matrix.vecMulVec_mul,Matrix.mul_assoc P,← Matrix.mul_assoc Q,
        ← Matrix.add_mul,e,Matrix.one_mul]
  let w := Matrix.diagonal D *ᵥ z
  refine ⟨f ⬝ᵥ w, fun i => ?_⟩
  have he := congrFun (congrArg (fun M => M *ᵥ w) e) i
  simp only [Matrix.add_mulVec,Matrix.one_mulVec,Pi.add_apply,
    Matrix.vecMulVec_mulVec,Pi.smul_apply] at he
  rw [← Matrix.mulVec_mulVec z P,Matrix.mulVec_mulVec _ Q]
  rw [← Matrix.mulVec_diagonal D z i]
  exact he.symm

/-- Every row of the two right columns satisfies the same linear equation.
    Nonzero rows have diagonal weight t. -/
theorem row_constraint {Q : Matrix Five I K} {D z : Five → K} {b c : Vec K}
    {p q t : K}
    (h : Matrix.diagonal D * Q = Q * flagU p 0 q + vecMulVec z b)
    (e : ∀ i, D i * z i = (Q *ᵥ c) i + z i * t)
    (hb : b 0 = 0) (hb' : b 1 = 0) (hc : c 2 = 0) (hc' : c 3 = 0) (i : Five) :
    (D i * Q i 2 ≠ 0 → t * b 2 ≠ 0) ∧
    (D i * Q i 3) * (t * b 2) = (D i * Q i 2) * (t * b 3 + q * b 2) := by
  have a (j : I) := congrFun (congrFun h i) j
  simp only [Matrix.diagonal_mul] at a
  simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_four,
    vecMulVec_apply] at a
  by_cases hw : D i = 0
  · simp [hw]
  have h0 : Q i 0 = 0 := (mul_eq_zero.mp (by simpa [flagU,hb] using a 0 :
      D i * Q i 0 = 0)).resolve_left hw
  have h1 : Q i 1 = 0 := (mul_eq_zero.mp (by simpa [flagU,hb',h0] using a 1 :
      D i * Q i 1 = 0)).resolve_left hw
  have h2 : D i * Q i 2 = z i * b 2 := by simpa [flagU,h0] using a 2
  have h3 : D i * Q i 3 = Q i 2 * q + z i * b 3 := by simpa [flagU,h1] using a 3
  have ht : D i * z i = z i * t := by
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,h0,h1,hc,hc'] using e i
  by_cases hz : z i = 0
  · have he : Q i 2 = 0 := (mul_eq_zero.mp (by simpa [hz] using h2 :
        D i * Q i 2 = 0)).resolve_left hw
    simp [h3,hz,he]
  have hd : t = D i := mul_left_cancel₀ hz (ht.symm.trans (mul_comm _ _))
  constructor
  · rw [h2,hd]
    exact fun h' => mul_ne_zero hw (right_ne_zero_of_mul h')
  rw [hd,h3,h2]
  calc
    _ = (D i * Q i 2) * (q * b 2) + (z i * b 2) * (D i * b 3) := by ring
    _ = _ := by rw [h2]; ring

end Corner
end

#print axioms Corner.defect_restrict
#print axioms Corner.row_constraint
