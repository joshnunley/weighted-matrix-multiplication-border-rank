import WRestrict
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K]

theorem rows_impossible {P : Matrix I Five K} {Q : Matrix Five I K}
    {D : Five → K} {p q α β : K}
    (h : P * Matrix.diagonal D * Q = flagU p 0 q)
    (e : ∀ i, (D i * Q i 2 ≠ 0 → α ≠ 0) ∧
       (D i * Q i 3) * α = (D i * Q i 2) * β) : False := by
  have hu (i j : I) : (∑ k, P i k * (D k * Q k j)) = flagU p 0 q i j := by
    rw [← h, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.diagonal_mul]
  have hz : α = 0 := by
    have he : flagU p 0 q 1 3 * α = flagU p 0 q 1 2 * β := by
      rw [← hu,← hu,Finset.sum_mul,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc,mul_assoc (P 1 i) _ β,(e i).2]
    simpa [flagU] using he
  have hn : (∑ k, P 0 k * (D k * Q k 2)) ≠ 0 := by rw [hu]; exact one_ne_zero
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  exact (e i).1 (right_ne_zero_of_mul hi) hz

theorem active_pivot {P : Matrix I Five K} {Q : Matrix Five I K}
    {D E : Five → K} {p x q : K}
    (h : P * Q = 1)
    (hu : P * Matrix.diagonal D * Q = flagU p x q)
    (hv : P * Matrix.diagonal E * Q = flagV) : False := by
  obtain ⟨z,f,hf⟩ := defect_one h
  have he := defect_comm hf D E
  rw [hu,hv,flag_comm] at he
  obtain ⟨_,_,hb,hb',hc,hc',_,_,rfl⟩ := flag_support he
  obtain ⟨hr,t,ht⟩ := defect_restrict hf D
  rw [hu] at hr
  exact rows_impossible hu (row_constraint hr ht hb hb' hc hc')

end Corner
end

#print axioms Corner.active_pivot
