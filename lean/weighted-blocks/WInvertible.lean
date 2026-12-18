import WCyclic
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K] {X : Mat K}

def diag (a b : K) : Mat K := !![a,0;0,b]
def off : Mat K := !![0,1;0,0]

theorem diag_lower {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬BorderLE (corner (diag a b)) 6 := by
  let t : Weights K := fun i j k => if i = 1 ∧ k = 1 then ![a,b] j else 1
  have ht : full t := by
    intro i j k
    unfold t
    split
    · fin_cases j <;> simp [ha,hb]
    · exact one_ne_zero
  have eg : diagGrid t = shape (diag a b) := by
    funext i k
    ext u v
    by_cases he : i = 1 ∧ k = 1
    · fin_cases u <;> fin_cases v <;> simp [diagGrid,shape,t,diag,he]
    · simp [diagGrid,shape,t,he,Matrix.diagonal_apply,Matrix.one_apply]
  have h := exclude_six ht
  rw [weighted_table,eg] at h
  exact h

theorem tri_lower [Infinite K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬BorderLE (corner (triangular a b)) 6 := by
  intro h
  apply diag_lower ha hb
  apply corner_line _ off
  intro s hs
  let G := diag s 1
  let H := diag s⁻¹ 1
  have hg : G*H = 1 := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [G,H,diag,hs]
  have he : G * triangular a b * H = diag a b + s • off := by
    ext i j
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [G,H,triangular,diag,off]
    rw [mul_comm s a,mul_assoc,mul_inv_cancel₀ hs,mul_one]
  rw [← he]
  exact (conjugate G H hg _).closure h

theorem invertible_lower [IsAlgClosed K] (h : X.det ≠ 0) : ¬BorderLE (corner X) 6 := by
  rcases normal_form X with ⟨a,rfl⟩|hc
  · have ha : a ≠ 0 := by
      intro e
      simp [twin,e,Matrix.det_fin_two] at h
    exact diag_lower ha ha
  obtain ⟨a,b,he,ht⟩ := tri X.trace X.det
  have hp := mul_ne_zero_iff.mp (he ▸ h : a*b ≠ 0)
  exact fun hr => tri_lower hp.1 hp.2 (ht.1.closure (hc.1.closure hr))

theorem invertible_geometric (h : X.det ≠ 0) : ¬GeomLE (corner X) 6 := by
  unfold GeomLE
  rw [change_corner]
  apply invertible_lower
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
  simpa using h

end Corner
end

#print axioms Corner.tri_lower
#print axioms Corner.invertible_geometric
