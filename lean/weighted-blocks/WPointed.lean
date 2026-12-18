import WNormalize
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K] {X : Mat K}

theorem zero_upper : RankLE (corner (0 : Mat K)) 6 := by
  simpa using (six_products.last (0 : K))

theorem nonzero_pivot (h : X 0 0 ≠ 0) : RankLE (corner X) 7 := by
  let r := X 1 1 - X 1 0 * (X 0 1 / X 0 0)
  apply (six_products.last r).correct ![X 0 0,X 1 0] ![1,X 0 1 / X 0 0]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [r,pivotBlock,mul_div_cancel₀ _ h]

/-- Works without any splitting assumption on the characteristic polynomial. -/
theorem seven_upper (X : Mat K) : RankLE (corner X) 7 := by
  by_cases e : X 0 0 = 0
  · by_cases f : X 0 1 = 0
    · apply zero_upper.correct ![0,1] (fun j => X 1 j)
      intro i j
      fin_cases i <;> fin_cases j <;> simp [e,f]
    · let G : Mat K := !![1,0;-1,1]
      let H : Mat K := !![1,0;1,1]
      have h : H * G = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [G,H,Matrix.mul_apply,Fin.sum_univ_two]
      apply (reverse G H h X).exactRank
      apply nonzero_pivot
      simp [G,H,Matrix.mul_apply,Fin.sum_univ_two,vecMul,dotProduct,e,f]
  · exact nonzero_pivot e

end Corner
end

#print axioms Corner.zero_upper
#print axioms Corner.seven_upper
