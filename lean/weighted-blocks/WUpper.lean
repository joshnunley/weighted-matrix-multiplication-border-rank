import WChange
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K] {t : Weights K}

def ratio (t : Weights K) (j : Bit) :=
  t 1 j 1 / (t 1 j 0 * (t 0 j 1 / t 0 j 0))

theorem factor (ht : full t) (i j k : Bit) :
    t i j k = (t i j 0 * (t 0 j k / t 0 j 0)) *
      (if i = 1 ∧ k = 1 then ratio t j else 1) := by
  unfold full at ht
  fin_cases i <;> fin_cases k <;>
    simp [ratio,ht,mul_div_cancel₀]

theorem gauge (ht : full t) :
    weighted t =
      scale (corner (Matrix.diagonal (ratio t)))
        (fun a => t (top a) (bot a) 0)
        (fun b => t 0 (top b) (bot b) / t 0 (top b) 0) 1 := by
  rw [weighted_table]
  funext a b c
  simp only [corner,scale,table,diagGrid,shape,Pi.one_apply,mul_one]
  by_cases e : bot c = top a ∧ top c = bot b
  · simp only [e.1,e.2]
    by_cases g : bot a = top b
    · rw [g]
      by_cases h : top a = 1 ∧ bot b = 1
      · simpa [h] using factor ht (top a) (top b) (bot b)
      · simpa [h] using factor ht (top a) (top b) (bot b)
    · by_cases h : top a = 1 ∧ bot b = 1 <;>
        simp [h,g]
  · simp [e]

theorem upper (ht : full t) : RankLE (weighted t) 7 := by
  rw [gauge ht]
  exact (diagonal _).scale _ _ _

end Corner
end

#print axioms Corner.gauge
#print axioms Corner.upper
