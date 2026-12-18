import WSmall
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K] {a b : K}

def column (a b : K) : Mat K := !![0,a;0,b]

abbrev Eleven := (Line × Line) ⊕ Bit

def pick : Eleven → Two
  | .inl (i,j) => (i.castSucc,j.castSucc)
  | .inr b => (3,![0,1] b)

def sample (a b : K) := (small (corner (column a b))).submatrix id pick

set_option maxHeartbeats 4000000 in
theorem rows {x : Eleven → K} (h : (sample a b).mulVec x = 0) :
    (a+b) * x (.inr 0) = 0 ∧ (a+b) * x (.inr 1) = 0 ∧
    (x (.inr 0) = 0 → x (.inr 1) = 0 → x = 0) := by
  have h0 := congrFun h (0,0)
  have h1 := congrFun h (0,1)
  have h2 := congrFun h (0,2)
  have h3 := congrFun h (1,0)
  have h4 := congrFun h (1,1)
  have h5 := congrFun h (1,2)
  have h6 := congrFun h (2,0)
  have h7 := congrFun h (2,1)
  have h8 := congrFun h (2,2)
  have h9 := congrFun h (3,0)
  have h10 := congrFun h (3,1)
  have h11 := congrFun h (3,2)
  simp [sample,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fin.sum_univ_three,Fin.sum_univ_two,pick,small,wall,compress,sl,corner,table,shape,
    top,bot,column,wedge,minor,Matrix.one_apply] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11

  refine ⟨mul_eq_zero.mpr h10,by simpa only [h4,neg_zero,zero_add] using h9,?_⟩
  intro e0 e1
  simp [e0] at h11
  simp [h7] at h1 h2
  simp [h1] at h6
  simp [h6] at h0
  funext v
  rcases v with ⟨i,j⟩|k
  · fin_cases i <;> fin_cases j <;> assumption
  · fin_cases k <;> assumption

end Corner
end
#print axioms Corner.rows
