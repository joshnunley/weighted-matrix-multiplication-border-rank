import WFlag
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K]

abbrev Five := Fin 5

/-- A codimension-one split injection leaves a rank-one defect. -/
theorem defect_one {P : Matrix I Five K} {Q : Matrix Five I K} (h : P * Q = 1) :
    ∃ z f : Five → K, 1 - Q * P = vecMulVec z f := by
  let M := 1 - Q * P
  have hr : M.rank ≤ 1 := by
    have hz : P * M = 0 := by
      rw [show M = 1 - Q * P from rfl,Matrix.mul_sub,← Matrix.mul_assoc,h,
          Matrix.mul_one,Matrix.one_mul,sub_self]
    have hw := Matrix.rank_add_rank_le_card_of_mul_eq_zero hz
    have hp := Matrix.rank_mul_le_left P Q
    rw [h,Matrix.rank_one] at hp
    change Fintype.card (Fin 4) ≤ _ at hp
    change _ ≤ Fintype.card (Fin 5) at hw
    rw [Fintype.card_fin] at hw hp
    omega
  by_cases hh : ∀ i j, M i j = 0
  · refine ⟨0,0,?_⟩
    change M = _
    ext i j
    simp [hh]
  push Not at hh
  obtain ⟨i,j,hij⟩ := hh
  refine ⟨fun u => M u j, fun v => M i v / M i j,?_⟩
  change M = _
  ext u v
  have hd : (M.submatrix ![u,i] ![v,j]).det = 0 := by
    by_contra hc
    have hl := Matrix.rank_submatrix_le M ![u,i] ![v,j]
    rw [Matrix.rank_of_det_ne_zero hc,Fintype.card_fin] at hl
    omega
  rw [Matrix.det_fin_two] at hd
  rw [vecMulVec_apply,← mul_div_assoc,eq_div_iff hij]
  simpa using sub_eq_zero.mp hd

theorem diagonal_exchange {m : Type*} [Fintype m] [DecidableEq m]
    (P : Matrix I m K) (Q : Matrix m I K) (D E : m → K) :
    P * Matrix.diagonal D * (Matrix.diagonal E * Q) = P * Matrix.diagonal E * (Matrix.diagonal D * Q) := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc (P * Matrix.diagonal E),
    Matrix.mul_assoc P (Matrix.diagonal D),Matrix.mul_assoc P (Matrix.diagonal E),
    diagonal_mul_diagonal,diagonal_mul_diagonal]
  simp [mul_comm]

theorem defect_comm {P : Matrix I Five K} {Q : Matrix Five I K}
    {z f : Five → K} (h : 1 - Q * P = vecMulVec z f) (D E : Five → K) :
    P * Matrix.diagonal D * Q * (P * Matrix.diagonal E * Q) -
        P * Matrix.diagonal E * Q * (P * Matrix.diagonal D * Q) =
    vecMulVec ((P * Matrix.diagonal E) *ᵥ z) (f ᵥ* (Matrix.diagonal D * Q)) -
    vecMulVec ((P * Matrix.diagonal D) *ᵥ z) (f ᵥ* (Matrix.diagonal E * Q)) := by
  rw [← Matrix.vecMulVec_mul,← Matrix.mul_vecMulVec,
    ← Matrix.vecMulVec_mul,← Matrix.mul_vecMulVec,← h,
    Matrix.mul_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,
    Matrix.mul_one,Matrix.mul_one,diagonal_exchange P Q E D]
  simp only [Matrix.mul_assoc,sub_sub_sub_cancel_left]

end Corner
end

#print axioms Corner.defect_one
#print axioms Corner.defect_comm
