import WTable
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K]

/- The flattened input and output indices are (i,j), (j,k), (k,i).
   Thus e,f,g,h index B and 00,10,01,11 index the four answers. -/
def sixA : Fin 6 → Vec K :=
  !![1,1,0,1;1,1,1,1;1,0,0,0;0,1,0,1;1,1,0,0;0,0,0,-1]

def sixB : Fin 6 → Vec K :=
  !![1,0,-1,1;1,0,0,0;-1,1,1,-1;-1,0,1,0;0,0,-1,1;0,0,0,1]

def sixC : Fin 6 → Vec K :=
  !![1,-1,1,0;0,1,0,0;0,0,1,0;1,0,1,0;-1,1,0,0;1,-1,1,-1]

set_option maxHeartbeats 8000000 in
theorem six_products : RankLE (corner (pivotBlock : Mat K)) 6 := by
  refine ⟨sixA,sixB,sixC,?_⟩
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_six,corner,table,shape,pivotBlock,top,bot,Matrix.one_apply,
      sixA,sixB,sixC]

end Corner
end

#print axioms Corner.six_products
