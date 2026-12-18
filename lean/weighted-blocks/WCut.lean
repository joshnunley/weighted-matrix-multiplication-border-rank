import WThree
import WBini
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K]

/-- Put the second input into order e,g,f,h and retain a single output. -/
def readSlice (T : Cube K) (k : I) : Four K :=
  Matrix.of fun i j => T i (![0,2,1,3] j) k

theorem three_cuts (X : Mat K) :
    readSlice (corner X) 0 = correctedA 0 ∧
    readSlice (corner X) 2 = correctedB 0 ∧
    readSlice (corner X) 1 = correctedC 0 := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [readSlice,corner,table,top,bot,shape,correctedA,correctedB,correctedC,Matrix.one_apply]

theorem off_cuts (x y z : K) :
    readSlice (corner (off : Mat K)) 0 + x • readSlice (corner (off : Mat K)) 3 = correctedA x ∧
    readSlice (corner (off : Mat K)) 2 + y • readSlice (corner (off : Mat K)) 3 = correctedB y ∧
    readSlice (corner (off : Mat K)) 1 + z • readSlice (corner (off : Mat K)) 3 = correctedC z := by
  obtain ⟨ha,hb,hc⟩ := three_cuts (off : Mat K)
  rw [ha,hb,hc]
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [readSlice,corner,table,top,bot,shape,off,correctedA,correctedB,correctedC]

theorem rep_cuts {n : ℕ} {T : Cube K} (h : RankLE T n) :
    ∃ (P : Matrix I (Fin n) K) (Q : Matrix (Fin n) I K) (D : I → Fin n → K),
      ∀ k, P * Matrix.diagonal (D k) * Q = readSlice T k := by
  obtain ⟨a,b,c,hc⟩ := h
  refine ⟨Matrix.of fun i u => a u i, Matrix.of fun u j => b u (![0,2,1,3] j),
    fun k u => c u k, fun k => ?_⟩
  ext i j
  rw [Matrix.mul_apply,readSlice,Matrix.of_apply,hc]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Matrix.mul_diagonal,Matrix.of_apply]
  ring

theorem general_five (X : Mat K) : ¬RankLE (corner X) 5 := by
  intro h
  obtain ⟨_,_,_,e⟩ := rep_cuts h
  obtain ⟨ha,hb,hc⟩ := three_cuts X
  exact three_obstruction ((e 0).trans ha) ((e 2).trans hb) ((e 1).trans hc)

end Corner
end

#print axioms Corner.off_cuts
#print axioms Corner.rep_cuts
#print axioms Corner.general_five
