import WCut
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K]

/-- Substitution for exact rank. Keep any chosen slice as the pivot. -/
theorem eliminate_output {n : ℕ} {T : Cube K} (h : RankLE T (n+1)) {j : I}
    (hj : readSlice T j ≠ 0) :
    ∃ (P : Matrix I (Fin n) K) (Q : Matrix (Fin n) I K) (D : I → Fin n → K) (m : Vec K),
      ∀ k, P * Matrix.diagonal (D k) * Q = readSlice T k + m k • readSlice T j := by
  obtain ⟨P,Q,D,e⟩ := rep_cuts h
  obtain ⟨u,hu⟩ : ∃ i, D j i ≠ 0 := by
    by_contra! hc
    apply hj
    rw [← e,show D j = fun _ => 0 from funext hc,Matrix.diagonal_zero,Matrix.mul_zero,
      Matrix.zero_mul]
  let m := fun k => -(D k u / D j u)
  let G (k : I) (i : Fin (n+1)) := D k i + (m k • D j) i
  refine ⟨P.submatrix id u.succAbove,Q.submatrix u.succAbove id,
    fun k => G k ∘ u.succAbove,m,fun k => ?_⟩
  have hz : G k u = 0 := by simp [G,m,div_mul_cancel₀ _ hu]
  have he : P * Matrix.diagonal (G k) * Q = readSlice T k + m k • readSlice T j := by
    unfold G
    rw [← Matrix.diagonal_add,Matrix.diagonal_smul,Matrix.mul_add,Matrix.mul_smul,
      Matrix.add_mul,Matrix.smul_mul,e,e]
  rw [← he]
  ext a b
  rw [Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_succAbove
    (fun i => (P * Matrix.diagonal (G k)) a i * Q i b) u]
  simp only [Matrix.mul_diagonal,Matrix.submatrix_apply,id_eq,Function.comp_apply,
    hz,mul_zero,zero_mul,zero_add]

theorem off_six : ¬RankLE (corner (off : Mat K)) 6 := by
  intro h
  have hj : readSlice (corner (off : Mat K)) 3 ≠ 0 := by
    intro hc
    have he := congrFun (congrFun hc 2) 3
    simp [readSlice,corner,table,shape,top,bot,off] at he
  obtain ⟨_,_,_,m,e⟩ := eliminate_output h hj
  obtain ⟨ha,hb,hc⟩ := off_cuts (m 0) (m 2) (m 1)
  exact three_obstruction ((e 0).trans ha) ((e 2).trans hb) ((e 1).trans hc)

end Corner
end

#print axioms Corner.eliminate_output
#print axioms Corner.off_six
