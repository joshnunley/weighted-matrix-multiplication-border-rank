import WActive
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K]

theorem repair_comm {U V R : Four K} {s t : K}
    (h : (U - s • R) * (V - t • R) = (V - t • R) * (U - s • R)) :
    U * V - V * U = R * (s • V - t • U) - (s • V - t • U) * R := by
  apply sub_eq_zero.mp
  calc
    _ = (U - s • R) * (V - t • R) - (V - t • R) * (U - s • R) := by
      simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
        smul_sub,smul_smul,mul_comm s t]
      abel
    _ = 0 := sub_eq_zero.mpr h

theorem repaired_zero {P Q : Four K} {a b D : Vec K} {p q s : K}
    (hi : P * Q = 1) (hu : P * Matrix.diagonal D * Q = flagU p 0 q - s • vecMulVec a b)
    (ha : a 2 = 0) (ha' : a 3 = 0) (hb : b 0 = 0) (hb' : b 1 = 0) :
    flagU p 0 q = s • vecMulVec a b := by
  have hi' : Q * P = 1 := mul_eq_one_comm.mp hi
  have e : P * Matrix.diagonal D = (flagU p 0 q - s • vecMulVec a b) * P := by
    rw [← hu,Matrix.mul_assoc _ Q P,hi',Matrix.mul_one]
  have hz : P * Matrix.diagonal D = 0 := by
    ext i j
    by_cases hj : D j = 0
    · simp [Matrix.mul_diagonal,hj]
    have step (r : I) : ((flagU p 0 q - s • vecMulVec a b) * P) r j = 0 → P r j = 0 := by
      rw [← e,Matrix.mul_diagonal]
      exact fun he => (mul_eq_zero.mp he).resolve_right hj
    have e3 : P 3 j = 0 := by
      apply step
      simp [Matrix.mul_apply,Fin.sum_univ_four,vecMulVec_apply,flagU,ha']
    have e2 : P 2 j = 0 := by
      apply step
      simp [Matrix.mul_apply,Fin.sum_univ_four,vecMulVec_apply,flagU,ha,e3]
    have e1 : P 1 j = 0 := by
      apply step
      simp [Matrix.mul_apply,Fin.sum_univ_four,vecMulVec_apply,flagU,hb,hb',e2,e3]
    have e0 : P 0 j = 0 := by
      apply step
      simp [Matrix.mul_apply,Fin.sum_univ_four,vecMulVec_apply,flagU,hb,hb',e1,e2,e3]
    rw [Matrix.mul_diagonal]
    fin_cases i <;> simp [e0,e1,e2,e3]
  rw [hz,Matrix.zero_mul] at hu
  exact sub_eq_zero.mp hu.symm

theorem singular_pivot {P Q : Four K} {a b D E : Vec K} {p x q s t : K}
    (hi : P * Q = 1) (hu : P * Matrix.diagonal D * Q = flagU p x q - s • vecMulVec a b)
    (hv : P * Matrix.diagonal E * Q = flagV - t • vecMulVec a b) : False := by
  have hi' : Q * P = 1 := mul_eq_one_comm.mp hi
  have h : (flagU p x q - s • vecMulVec a b) * (flagV - t • vecMulVec a b) =
      (flagV - t • vecMulVec a b) * (flagU p x q - s • vecMulVec a b) := by
    rw [← hu,← hv]
    have e (A B : Vec K) : P * Matrix.diagonal A * Q * (P * Matrix.diagonal B * Q) =
        P * Matrix.diagonal A * (Matrix.diagonal B * Q) := by
      rw [Matrix.mul_assoc P (Matrix.diagonal B),← Matrix.mul_assoc _ P,
        Matrix.mul_assoc _ Q P,hi',Matrix.mul_one]
    rw [e,e,diagonal_exchange P Q D E]
  have hc := repair_comm h
  rw [flag_comm,Matrix.vecMulVec_mul,Matrix.mul_vecMulVec] at hc
  obtain ⟨ha,ha',_,_,_,_,hb,hb',rfl⟩ := flag_support hc
  have he := repaired_zero hi hu ha ha' hb hb'
  have en (i j) := congrFun (congrFun he i) j
  have hm : flagU p 0 q 0 2 * flagU p 0 q 1 3 = flagU p 0 q 0 3 * flagU p 0 q 1 2 := by
    simp only [en,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
    ring
  simp [flagU] at hm

end Corner
end

#print axioms Corner.repair_comm
#print axioms Corner.repaired_zero
#print axioms Corner.singular_pivot
