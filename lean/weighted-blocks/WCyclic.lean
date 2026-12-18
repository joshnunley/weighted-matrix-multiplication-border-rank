import WLimit
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K] {X Y : Mat K}

def twin (a : K) : Mat K := !![a,0;0,a]
def companion (a b : K) : Mat K := !![a,1;-b,0]
def frame (X : Mat K) (a b : K) : Mat K :=
  !![X 0 0 * a + X 0 1 * b,a; X 1 0 * a + X 1 1 * b,b]

theorem cyclic_id (X : Mat K) (a b : K) :
    X * frame X a b = frame X a b * companion X.trace X.det := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [frame,companion,Matrix.trace_fin_two,Matrix.det_fin_two] <;> ring

theorem frame_choice (X : Mat K) :
    (∃ a, X = twin a) ∨ ∃ a b, (frame X a b).det ≠ 0 := by
  by_cases hc : X 1 0 = 0
  · by_cases hb : X 0 1 = 0
    · by_cases he : X 0 0 = X 1 1
      · left
        refine ⟨X 0 0,?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [twin,hb,hc,he]
      · exact .inr ⟨1,1,by simp [Matrix.det_fin_two,frame,hb,hc,sub_ne_zero.mpr he]⟩
    · exact .inr ⟨0,1,by simp [Matrix.det_fin_two,frame,hb]⟩
  · exact .inr ⟨1,0,by simp [Matrix.det_fin_two,frame,hc]⟩

def Same (X Y : Mat K) := MapsTo (corner X) (corner Y) ∧ MapsTo (corner Y) (corner X)

theorem similar {P : Mat K} (hu : P.det ≠ 0) (he : X * P = P * Y) : Same X Y := by
  have hl := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hu)
  have hr := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hu)
  have h : P⁻¹ * X * P = Y := by rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,hl,Matrix.one_mul]
  rw [← h]
  exact ⟨conjugate _ _ hl X,reverse _ _ hr X⟩

theorem normal_form (X : Mat K) :
    (∃ a, X = twin a) ∨ Same X (companion X.trace X.det) := by
  rcases frame_choice X with h|⟨a,b,h⟩
  · exact .inl h
  exact .inr (similar h (cyclic_id X a b))

def triangular (a b : K) : Mat K := !![a,1;0,b]

theorem tri [IsAlgClosed K] (a b : K) :
    ∃ u v : K, u * v = b ∧ Same (companion a b) (triangular u v) := by
  obtain ⟨v,hv⟩ := quadratic_root a b
  refine ⟨a-v,v,by linear_combination -hv,?_⟩
  apply similar (P:=!![1,0;-v,1]) (by simp [Matrix.det_fin_two])
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [companion,triangular]
  all_goals grind

end Corner
end

#print axioms Corner.normal_form
#print axioms Corner.tri
