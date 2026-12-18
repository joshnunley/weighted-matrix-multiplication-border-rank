import WCore
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K] {t : Weights K} {X : Pos → K}

/-- Twelve singleton equations for each of four (p,q) and each of three l. -/
structure Sparse (X : Pos → K) : Prop where
  s100 : ∀ l p q, x X l p q 1 0 0 = 0
  s200 : ∀ l p q, x X l p q 2 0 0 = 0
  s000 : ∀ l p q, x X l p q 0 0 0 = 0
  s310 : ∀ l p q, x X l p q 3 1 0 = 0
  s110 : ∀ l p q, x X l p q 1 1 0 = 0
  s010 : ∀ l p q, x X l p q 0 1 0 = 0
  s301 : ∀ l p q, x X l p q 3 0 1 = 0
  s201 : ∀ l p q, x X l p q 2 0 1 = 0
  s001 : ∀ l p q, x X l p q 0 0 1 = 0
  s311 : ∀ l p q, x X l p q 3 1 1 = 0
  s111 : ∀ l p q, x X l p q 1 1 1 = 0
  s211 : ∀ l p q, x X l p q 2 1 1 = 0

set_option maxHeartbeats 4000000 in
theorem sparse (H : (test (weighted t)).mulVec X = 0) (ht : full t) : Sparse X := by
  unfold full at ht
  constructor
  · intro l p q
    have e := first_eq H l p q 3 0 1
    simpa [block,Fin.sum_univ_four,Fin.sum_univ_two,wedge,minor,edge,axis,addr,strip,x,ht] using e
  · intro l p q
    have e := first_eq H l p q 3 1 0
    simpa [block,Fin.sum_univ_four,Fin.sum_univ_two,wedge,minor,edge,axis,addr,strip,x,ht] using e
  · intro l p q
    have e := first_eq H l p q 3 1 1
    simpa [block,Fin.sum_univ_four,Fin.sum_univ_two,wedge,minor,edge,axis,addr,strip,x,ht] using e
  · intro l p q
    have e := first_eq H l p q 2 0 0
    simpa [block,Fin.sum_univ_four,Fin.sum_univ_two,wedge,minor,edge,axis,addr,strip,x,ht] using e
  · intro l p q
    have e := first_eq H l p q 2 0 1
    simpa [block,Fin.sum_univ_four,Fin.sum_univ_two,wedge,minor,edge,axis,addr,strip,x,ht] using e
  · intro l p q
    have e := first_eq H l p q 2 1 1
    simpa [block,Fin.sum_univ_four,Fin.sum_univ_two,wedge,minor,edge,axis,addr,strip,x,ht] using e
  · intro l p q
    have e := first_eq H l p q 1 0 0
    simpa [block,Fin.sum_univ_four,Fin.sum_univ_two,wedge,minor,edge,axis,addr,strip,x,ht] using e
  · intro l p q
    have e := first_eq H l p q 1 1 0
    simpa [block,Fin.sum_univ_four,Fin.sum_univ_two,wedge,minor,edge,axis,addr,strip,x,ht] using e
  · intro l p q
    have e := first_eq H l p q 1 1 1
    simpa [block,Fin.sum_univ_four,Fin.sum_univ_two,wedge,minor,edge,axis,addr,strip,x,ht] using e
  · intro l p q
    have e := first_eq H l p q 0 0 0
    simpa [block,Fin.sum_univ_four,Fin.sum_univ_two,wedge,minor,edge,axis,addr,strip,x,ht] using e
  · intro l p q
    have e := first_eq H l p q 0 0 1
    simpa [block,Fin.sum_univ_four,Fin.sum_univ_two,wedge,minor,edge,axis,addr,strip,x,ht] using e
  · intro l p q
    have e := first_eq H l p q 0 1 0
    simpa [block,Fin.sum_univ_four,Fin.sum_univ_two,wedge,minor,edge,axis,addr,strip,x,ht] using e

end Corner
end

#print axioms Corner.sparse
