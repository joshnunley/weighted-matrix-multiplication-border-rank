import WSparse
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K] {t : Weights K} {X : Pos → K}

/- The twelve added linear rows selected in the paper, two per case. -/
set_option maxHeartbeats 5000000 in
theorem pivot (H : (test (weighted t)).mulVec X = 0) (ht : full t)
    (hs : Sparse X) (l : Line) (p q : Bit) : hit X l p q := by
  unfold full at ht
  unfold hit
  fin_cases q <;> fin_cases l
  · have e := second_eq H 3 (addr 0 p)
    have h0 := hs.s100 0 p 1
    have h1 := hs.s200 1 p 0
    have h2 := hs.s000 1 p 1
    simp [x,addr] at h0 h1 h2
    refine Or.inr (Or.inl ?_)
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,Fin.sum_univ_two,lineEq,piece,first,last,
      top,bot,axis,edge,wedge,minor,strip,x,addr,h0,h1,h2,ht] using e
  · have e := second_eq H 3 (addr 1 p)
    have h0 := hs.s110 0 p 1
    have h1 := hs.s010 1 p 1
    have h2 := hs.s111 0 p 0
    simp [x,addr] at h0 h1 h2
    refine Or.inr (Or.inr (Or.inl ?_))
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,Fin.sum_univ_two,lineEq,piece,first,last,
      top,bot,axis,edge,wedge,minor,strip,x,addr,h0,h1,h2,ht] using e
  · have e := second_eq H 2 (addr 1 p)
    have h0 := hs.s310 1 p 0
    have h1 := hs.s010 2 p 1
    have h2 := hs.s111 1 p 0
    simp [x,addr] at h0 h1 h2
    refine Or.inl ?_
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,Fin.sum_univ_two,lineEq,piece,first,last,
      top,bot,axis,edge,wedge,minor,strip,x,addr,h0,h1,h2,ht] using e
  · have e := second_eq H 1 (addr 0 p)
    have h0 := hs.s301 0 p 0
    have h1 := hs.s201 1 p 0
    have h2 := hs.s001 1 p 1
    simp [x,addr] at h0 h1 h2
    refine Or.inr (Or.inr (Or.inr ?_))
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,Fin.sum_univ_two,lineEq,piece,first,last,
      top,bot,axis,edge,wedge,minor,strip,x,addr,h0,h1,h2,ht] using e
  · have e := second_eq H 1 (addr 1 p)
    have h0 := hs.s310 0 p 1
    have h1 := hs.s311 0 p 0
    have h2 := hs.s211 1 p 0
    simp [x,addr] at h0 h1 h2
    refine Or.inl ?_
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,Fin.sum_univ_two,lineEq,piece,first,last,
      top,bot,axis,edge,wedge,minor,strip,x,addr,h0,h1,h2,ht] using e
  · have e := second_eq H 0 (addr 1 p)
    have h0 := hs.s310 1 p 1
    have h1 := hs.s211 2 p 0
    have h2 := hs.s111 1 p 1
    simp [x,addr] at h0 h1 h2
    refine Or.inr (Or.inr (Or.inl ?_))
    simpa [Fin.sum_univ_three,Fin.sum_univ_four,Fin.sum_univ_two,lineEq,piece,first,last,
      top,bot,axis,edge,wedge,minor,strip,x,addr,h0,h1,h2,ht] using e

end Corner
end

#print axioms Corner.pivot
