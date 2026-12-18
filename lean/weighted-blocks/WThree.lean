import WPivot
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K]

/-- The last output lets us add arbitrary multiples of ch to the first three. -/
def correctedA (x : K) : Four K := !![1,0,0,0;0,1,0,0;0,0,0,x;0,0,0,0]
def correctedB (y : K) : Four K := !![0,0,1,0;0,0,0,1;0,0,0,y;0,0,0,0]
def correctedC (z : K) : Four K := !![0,0,0,0;0,0,0,0;1,0,0,z;0,1,0,0]

def shearL (y : K) : Four K := !![1,0,0,0;0,1,0,0;0,-y,1,0;0,0,0,1]
def shearR (z : K) : Four K := !![0,-z,1,0;0,0,0,1;1,0,0,0;0,1,0,0]

theorem shear_triple (x y z : K) :
    shearL y * correctedA x * shearR z = flagU (-z) x (-y) ∧
    shearL y * correctedB y * shearR z = flagV ∧
    shearL y * correctedC z * shearR z = 1 - flagV := by
  refine ⟨?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shearL,shearR,correctedA,flagU,Matrix.mul_apply,Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shearL,shearR,correctedB,flagV,Matrix.mul_apply,Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shearL,shearR,correctedC,flagV,Matrix.mul_apply,Fin.sum_univ_four]

theorem three_obstruction {P : Matrix I Five K} {Q : Matrix Five I K} {D E F : Five → K}
    {x y z : K}
    (ha : P * Matrix.diagonal D * Q = correctedA x)
    (hb : P * Matrix.diagonal E * Q = correctedB y)
    (hc : P * Matrix.diagonal F * Q = correctedC z) : False := by
  obtain ⟨hu,hv,hw⟩ := shear_triple x y z
  have h (G : Five → K) :
      shearL y * P * Matrix.diagonal G * (Q * shearR z) =
      shearL y * (P * Matrix.diagonal G * Q) * shearR z := by
    simp only [Matrix.mul_assoc]
  rw [← ha,← h] at hu
  rw [← hb,← h] at hv
  rw [← hc,← h] at hw
  have he : shearL y * P * Matrix.diagonal (fun i => E i + F i) * (Q * shearR z) = 1 := by
    rw [← Matrix.diagonal_add,Matrix.mul_add,Matrix.add_mul,hv,hw,add_sub_cancel]
  exact pivot_impossible he hu hv

end Corner
end

#print axioms Corner.shear_triple
#print axioms Corner.three_obstruction
