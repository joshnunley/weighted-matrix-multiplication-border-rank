import WBini
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K]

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

end Corner
end

#print axioms Corner.flag_comm
#print axioms Corner.flag_support
