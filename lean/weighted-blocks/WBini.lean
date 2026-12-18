import WLow

/- BCLR degeneration of the three dot products, in the coordinates of
   Section 3 of the accompanying paper. Compare Landsberg and Ryder, section 6. -/
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K]

def biniA (t : K) : Fin 5 → Vec K :=
  !![1,0,0,t;1,0,-t,t;1,1,0,0;0,1,0,0;1,0,0,0]

def biniB (t : K) : Fin 5 → Vec K :=
  !![1,0,1,0;1,0,0,0;0,t,1,0;0,-t,-1,t;0,0,1,0]

def biniC (t : K) : Fin 5 → Vec K :=
  !![0,1,0,0;t,-1,0,0;0,0,1,0;-t,0,1,0;0,-1,-1,0]

def errorTerm : Cube K := fun i j k =>
  (![0,0,-1,1] i * ![1,0,0,0] j + ![0,1,0,0] i * ![0,1,0,-1] j) * ![1,0,0,0] k

def limitPath (t : K) : Cube K := fun i j k => corner 0 i j k + t * errorTerm i j k

set_option maxHeartbeats 10000000 in
theorem bini_product (t : K) (i j k : I) :
    t * limitPath t i j k = ∑ l, biniA t l i * biniB t l j * biniC t l k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [limitPath,errorTerm,corner,table,shape,top,bot,Fin.sum_univ_five,biniA,biniB,biniC,
      Matrix.one_apply]

theorem bini {t : K} (ht : t ≠ 0) : RankLE (limitPath t) 5 := by
  refine ⟨biniA t,biniB t,fun l k => biniC t l k / t,?_⟩
  intro i j k
  apply mul_left_cancel₀ ht
  rw [bini_product,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [← mul_div_assoc,mul_div_cancel₀ _ ht]

theorem zero_border [Infinite K] : BorderLE (corner (0 : Mat K)) 5 := by
  let P : Cube (Polynomial K) := fun i j k =>
    Polynomial.C (corner 0 i j k) + Polynomial.X * Polynomial.C (errorTerm i j k)
  have he (s : K) (i j k : I) : Polynomial.eval s (P i j k) = limitPath s i j k := by
    simp [P,limitPath]
    ring
  have hz : limitPath (0:K) = corner 0 := by funext i j k; simp [limitPath]
  rw [← hz]
  exact specialize limitPath P he fun _ h => (bini h).border

theorem zero_geometric : GeomLE (corner (0 : Mat K)) 5 := by
  unfold GeomLE
  rw [change_corner]
  have he : (0 : Mat K).map (algebraMap K (AlgebraicClosure K)) = 0 := by ext; simp
  rw [he]
  exact zero_border

end Corner
end

#print axioms Corner.bini_product
#print axioms Corner.zero_geometric
