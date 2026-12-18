import WSeparate
import WFlag
noncomputable section
namespace Corner
open Module Matrix
variable {K : Type*} [Field K]

def firstTwo (K : Type*) [Field K] : (Fin 2 → K) →ₗ[K] Vec K where
  toFun z := ![z 0,z 1,0,0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' a x := by ext i; fin_cases i <;> simp

theorem firstTwo_fixed (x : Vec K) :
    x ∈ (firstTwo K).range ↔ flagV *ᵥ x = x := by
  constructor
  · rintro ⟨u,rfl⟩
    funext i
    fin_cases i <;> simp [firstTwo,flagV,mulVec,dotProduct,Fin.sum_univ_four]
  · intro e
    refine ⟨![x 0,x 1],Eq.trans ?_ e⟩
    funext i
    fin_cases i <;> simp [firstTwo,flagV,mulVec,dotProduct,Fin.sum_univ_four]

theorem firstTwo_dim (K : Type*) [Field K] : finrank K (firstTwo K).range = 2 := by
  have inj : Function.Injective (firstTwo K) := by
    intro a b h
    funext i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_pi,Fintype.card_fin]

theorem fixed_cost {P : Matrix I Five K} {Q : Matrix Five I K} {F D E : Five → K}
    {p x q : K}
    (hi : P * Matrix.diagonal F * Q = 1)
    (hu : P * Matrix.diagonal D * Q = flagU p x q)
    (hv : P * Matrix.diagonal E * Q = flagV) : False := by
  suffices b : Fintype.card I + finrank K (firstTwo K).range ≤ Fintype.card Five by
    rw [firstTwo_dim] at b
    exact (by decide : ¬Fintype.card I + 2 ≤ Fintype.card Five) b
  apply saturation_cost hi hu hv _ _ firstTwo_fixed
  · intro y hy e
    obtain ⟨u,rfl⟩ := hy
    have h := congrFun ((firstTwo_fixed _).mp e) 2
    simp [flagV,flagU,firstTwo,mulVec,dotProduct,Fin.sum_univ_four] at h
    refine ⟨2,?_⟩
    rw [sq,← Matrix.mulVec_mulVec]
    funext i
    fin_cases i <;> simp [flagU,firstTwo,mulVec,dotProduct,Fin.sum_univ_four,h]
  · intro z
    refine ⟨![0,0,z 0,z 1], ![0,0,z 2-q*z 1,z 3],?_⟩
    funext i
    rw [Matrix.sub_mulVec,Matrix.one_mulVec]
    simp only [Pi.add_apply,Pi.sub_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
    fin_cases i <;> simp [flagU,flagV]
  · rw [firstTwo_dim]
    decide
  · intro y h
    rw [flag_comm] at h
    have a := congrFun h 0
    have b := congrFun h 1
    simp [bracket,mulVec,dotProduct,Fin.sum_univ_four] at a b
    refine ⟨![y 0,y 1],?_⟩
    funext i
    fin_cases i <;> simp [firstTwo,a,b]

#print axioms fixed_cost

end Corner
end
