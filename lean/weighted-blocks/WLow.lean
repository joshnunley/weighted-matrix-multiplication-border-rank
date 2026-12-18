import WColumn
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K] {a b : K} {X : Mat K}

theorem eleven (h : a+b ≠ 0) : (sample a b).rank = 11 := by
  have hk : (sample a b).mulVecLin.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨ha,hb,he⟩ := rows hx
    exact he ((mul_eq_zero.mp ha).resolve_left h) ((mul_eq_zero.mp hb).resolve_left h)
  change finrank K ↥(LinearMap.range (sample a b).mulVecLin) = _
  rw [LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hk)]
  simp [Eleven,Line,Bit]

theorem nine (a b : K) : 9 ≤ (sample a b).rank := by
  let f := (sample a b).mulVecLin
  let g : f.ker →ₗ[K] (Bit → K) :=
    { toFun := fun x t => x.val (.inr t)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : g.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    exact (rows x.property).2.2 (congrFun hx 0) (congrFun hx 1)
  have hb := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hi)
  have hd := f.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hb hd
  change 9 ≤ finrank K ↥(LinearMap.range f)
  have h₁ : Fintype.card Eleven = 11 := by simp [Eleven,Line,Bit]
  have h₂ : Fintype.card Bit = 2 := Fintype.card_fin _
  omega

theorem column_low (h : a+b ≠ 0) : ¬BorderLE (corner (column a b)) 5 := by
  intro h₅
  have he := (Matrix.rank_submatrix_le _ id pick).trans (small_limit h₅)
  change (sample a b).rank ≤ 2*5 at he
  rw [eleven h] at he
  omega

theorem zero_low : ¬GeomLE (corner (0 : Mat K)) 4 := by
  unfold GeomLE
  rw [change_corner]
  let L := AlgebraicClosure K
  have eq : (0 : Mat K).map (algebraMap K L) = column 0 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [column]
  rw [eq]
  intro h
  have he := (Matrix.rank_submatrix_le _ id pick).trans (small_limit h)
  exact (show ¬ 9 ≤ 2*4 by decide) ((nine _ _).trans he)

theorem line_low (hd : X.det = 0) (hn : X ≠ 0) : ¬GeomLE (corner X) 5 := by
  unfold GeomLE
  let f := algebraMap K (AlgebraicClosure K)
  have he : (X.map f).det = 0 := by rw [← RingHom.mapMatrix_apply,← RingHom.map_det,hd,map_zero]
  have hz : X.map f ≠ 0 := by
    intro h
    apply hn
    ext i j
    have hu := congrArg (fun M : Mat (AlgebraicClosure K) => M i j) h
    simpa [f] using hu
  rw [change_corner]
  intro h
  have hs := (singular_normal he hz).1.closure h
  let t := (X.map f).trace
  by_cases ht : t = 0
  · have hu : companion t 0 = column 1 0 := by rw [ht]; simp [companion,column]
    rw [hu] at hs
    exact column_low (by simp) hs
  · let P : Mat (AlgebraicClosure K) := !![1,1;-t,0]
    have hp : P.det ≠ 0 := by simp [P,Matrix.det_fin_two,ht]
    have e : companion t 0 * P = P * column 0 t := by
      ext i j
      simp only [Matrix.mul_apply,Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [P,companion,column]
    exact column_low (show 0+t ≠ 0 by simpa) ((similar hp e).1.closure hs)

end Corner
end

#print axioms Corner.zero_low
#print axioms Corner.line_low
