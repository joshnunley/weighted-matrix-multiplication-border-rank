import WFlag
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K]

private theorem vanishPair (a b c d e f g h i j : K)
    (ha : a*g - d*i = -1) (hb : b*g - e*i = 0)
    (hc : a*h - d*j = 0) (hd : b*h - e*j = -1)
    (hz : c*g - f*i = 0) (hw : c*h - f*j = 0) : c = 0 ∧ f = 0 := by
  have step (s t u : K) (hu : u = s * ((c*g-f*i)*(b*h-e*j)-(c*h-f*j)*(b*g-e*i)) +
      t * ((a*g-d*i)*(c*h-f*j)-(a*h-d*j)*(c*g-f*i))) : u = 0 := by
    simp [hz,hw] at hu
    exact hu
  constructor
  · apply step a b
    calc
      c = c * ((a*g-d*i)*(b*h-e*j)-(a*h-d*j)*(b*g-e*i)) := by simp [ha,hb,hc,hd]
      _ = _ := by ring
  · apply step d e
    calc
      f = f * ((a*g-d*i)*(b*h-e*j)-(a*h-d*j)*(b*g-e*i)) := by simp [ha,hb,hc,hd]
      _ = _ := by ring

theorem flag_support {a b c d : Vec K} {x : K}
    (h : bracket x = vecMulVec a b - vecMulVec c d) :
    a 2 = 0 ∧ a 3 = 0 ∧ b 0 = 0 ∧ b 1 = 0 ∧
    c 2 = 0 ∧ c 3 = 0 ∧ d 0 = 0 ∧ d 1 = 0 ∧ x = 0 := by
  have he (i j) : a i * b j - c i * d j = bracket x i j := congrFun (congrFun h.symm i) j
  have ht (i j) : b j * a i - d j * c i = bracket x i j := by rw [mul_comm, mul_comm (d j), he]
  have l (i : I) (h2 : bracket x i 2 = 0) (h3 : bracket x i 3 = 0) :=
    vanishPair _ _ _ _ _ _ _ _ _ _ (he 0 2) (he 1 2) (he 0 3) (he 1 3)
      ((he i 2).trans h2) ((he i 3).trans h3)
  have r (j : I) (h0 : bracket x 0 j = 0) (h1 : bracket x 1 j = 0) :=
    vanishPair _ _ _ _ _ _ _ _ _ _ (ht 0 2) (ht 0 3) (ht 1 2) (ht 1 3)
      ((ht 0 j).trans h0) ((ht 1 j).trans h1)
  obtain ⟨ha,hc⟩ := l 2 rfl rfl
  obtain ⟨ha',hc'⟩ := l 3 rfl rfl
  obtain ⟨hb,hd⟩ := r 0 rfl rfl
  obtain ⟨hb',hd'⟩ := r 1 rfl rfl
  refine ⟨ha,ha',hb,hb',hc,hc',hd,hd',?_⟩
  simpa [bracket,ha,hc] using (he 2 1).symm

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
#print axioms Corner.flag_support
