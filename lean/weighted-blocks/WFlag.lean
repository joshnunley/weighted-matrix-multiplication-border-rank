import WBase
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K]

abbrev Five := Fin 5
abbrev Four (R : Type*) := Matrix I I R

/-- After the fixed pivot B+C and a shear. -/
def flagU (p x q : K) : Four K := !![0,p,1,0;0,0,0,1;0,x,0,q;0,0,0,0]
def flagV : Four K := !![1,0,0,0;0,1,0,0;0,0,0,0;0,0,0,0]
def bracket (x : K) : Four K := !![0,0,-1,0;0,0,0,-1;0,x,0,0;0,0,0,0]

theorem flag_comm (p x q : K) :
    flagU p x q * flagV - flagV * flagU p x q = bracket x := by
  ext i j
  simp only [Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [flagU,flagV,bracket]

end Corner
end

#print axioms Corner.flag_comm
