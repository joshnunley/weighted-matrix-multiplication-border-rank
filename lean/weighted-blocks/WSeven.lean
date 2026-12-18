import WHit
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K] {t : Weights K}

theorem trivial_kernel (ht : full t) (X : Pos → K) (H : (test (weighted t)).mulVec X = 0) :
    X = 0 := by
  have hs := sparse H ht
  have every (l : Line) (p q : Bit) (u : I) (h g : Bit) : x X l p q u h g = 0 := by
    obtain ⟨ha,hb,hc,hd⟩ := core H ht l p q (pivot H ht hs l p q)
    fin_cases u <;> fin_cases h <;> fin_cases g
    · exact hs.s000 l p q
    · exact hs.s001 l p q
    · exact hs.s010 l p q
    · exact ha
    · exact hs.s100 l p q
    · exact hb
    · exact hs.s110 l p q
    · exact hs.s111 l p q
    · exact hs.s200 l p q
    · exact hs.s201 l p q
    · exact hc
    · exact hs.s211 l p q
    · exact hd
    · exact hs.s301 l p q
    · exact hs.s310 l p q
    · exact hs.s311 l p q
  funext v
  obtain ⟨l,u,y,z⟩ := v
  rw [← addr_parts y,← addr_parts z]
  exact every l (bot y) (top z) u (top y) (bot z)

theorem rank192 (ht : full t) : (test (weighted t)).rank = 192 := by
  have hk : (test (weighted t)).mulVecLin.ker = ⊥ := LinearMap.ker_eq_bot'.mpr
    (trivial_kernel ht)
  change finrank K ↥(LinearMap.range (test (weighted t)).mulVecLin) = _
  rw [LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hk)]
  simp [Pos,Line,Ix,I]

theorem exclude_six (ht : full t) : ¬BorderLE (weighted t) 6 := by
  intro h
  have hle := secant h
  rw [rank192 ht] at hle
  omega

def extend {L : Type*} (f : K → L) (t : Weights K) : Weights L := fun i j k => f (t i j k)

theorem change_weighted {L : Type*} [Field L] (f : K →+* L) (t : Weights K) :
    change f (weighted t) = weighted (extend f t) := by
  funext i j k
  simp [change,weighted,extend,apply_ite f]

/-- Every full weighting excludes six even on the Zariski closure over
    the algebraic closure of the coefficient field. -/
theorem lower (ht : full t) : ¬GeomLE (weighted t) 6 := by
  unfold GeomLE
  rw [change_weighted]
  apply exclude_six
  intro i j k
  simp [extend,ht i j k]

end Corner
end

#print axioms Corner.rank192
#print axioms Corner.lower
