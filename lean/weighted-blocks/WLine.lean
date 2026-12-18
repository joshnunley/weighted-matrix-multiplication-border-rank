import WInvertible
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K] {X : Mat K}

theorem scalar_det {a : K} (h : (twin a).det = 0) : twin a = 0 := by
  have ha : a = 0 := by simpa [twin,Matrix.det_fin_two] using h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twin,ha]

theorem singular_normal (h : X.det = 0) (hn : X ≠ 0) :
    Same X (companion X.trace 0) := by
  rcases normal_form X with ⟨a,rfl⟩|he
  · exact (hn (scalar_det h)).elim
  rwa [h] at he

theorem simple_upper {a : K} (ha : a ≠ 0) : RankLE (corner (companion a 0)) 6 := by
  let P : Mat K := !![1,1;-a,0]
  have hd : P.det ≠ 0 := by simp [P,Matrix.det_fin_two,ha]
  have he : companion a 0 * P = P * (a • pivotBlock) := by
    ext i j
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [P,companion,pivotBlock]
  exact (similar hd he).2.exactRank (six_products.last a)

theorem off_same (h : X.det = 0) (hn : X ≠ 0) (ht : X.trace = 0) : Same X off := by
  have hs := singular_normal h hn
  rw [ht] at hs
  simpa [companion,off] using hs

theorem line_upper (h : X.det = 0) (ht : X.trace ≠ 0) : RankLE (corner X) 6 := by
  have hn : X ≠ 0 := by
    intro he
    simp [he] at ht
  exact (singular_normal h hn).2.exactRank (simple_upper ht)

theorem off_border [Infinite K] : BorderLE (corner (off : Mat K)) 6 := by
  apply corner_line _ (diag 1 0)
  intro s hs
  have he : off + s • diag 1 0 = companion s 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [off,diag,companion]
  rw [he]
  exact (simple_upper hs).border

theorem off_geometric : GeomLE (corner (off : Mat K)) 6 := by
  unfold GeomLE
  rw [change_corner]
  have he : (off : Mat K).map (algebraMap K (AlgebraicClosure K)) = off := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [off]
  rw [he]
  exact off_border

end Corner
end

#print axioms Corner.off_same
#print axioms Corner.line_upper
#print axioms Corner.off_geometric
