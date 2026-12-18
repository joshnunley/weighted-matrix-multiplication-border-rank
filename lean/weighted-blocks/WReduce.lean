import WGrid
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K]

def block (t : Weights K) (X : Row K) (p q : Bit) (s : I) (j i : Bit) :=
  ∑ x : I, ∑ h : Bit, ∑ g : Bit, wedge (edge t i h p) (edge t g j q) s x *
    X (x,addr h p,addr q g)

theorem reduce_regular (t : Weights K) (X : Row K) (p q : Bit) (s : I) (j i : Bit) :
    ∑ v, regular (weighted t) (s,addr j q,addr p i) v * X v = block t X p q s j i := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type,grid_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_eq_single p]
  · rw [grid_sum,Finset.sum_eq_single q]
    · simp [regular,cells]
    · intro u _ hu
      simp [regular,cells,Ne.symm hu,zero_right]
    · simp
  · intro u _ hu
    simp [regular,cells,hu,zero_left]
  · simp

def piece (t : Weights K) (X : Row K) (r v : I) (s : I) (j q : Bit) :=
  ∑ x : I, ∑ g : Bit, wedge (axis r 1) (edge t g j q) s x * X (x,v,addr q g)

theorem reduce_measure (t : Weights K) (X : Row K) (r v : I) (s : I) (j q : Bit) :
    ∑ u, measured (weighted t) (unit (r,v)) s (addr j q) u * X u =
      piece t X r v s j q := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type,Finset.sum_eq_single v]
  · rw [grid_sum,Finset.sum_eq_single q]
    · simp [measured,unit,cells]; rfl
    · intro u _ hu
      simp [measured,cells,Ne.symm hu,zero_right]
    · simp
  · intro u _ hu
    have he : (fun a => (unit (r,v) (a,u) : K)) = 0 := by
      funext a
      simp [unit,hu]
    simp only [measured,he,zero_left,zero_mul,Finset.sum_const_zero]
  · simp

def strip (X : Pos → K) (l : Line) (u : Ix) := X (l,u)

theorem first_eq {t : Weights K} {X : Pos → K} (h : (test (weighted t)).mulVec X = 0)
    (l : Line) (p q : Bit) (s : I) (j i : Bit) : block t (strip X l) p q s j i = 0 := by
  rw [← reduce_regular]
  have e := congrFun h (Sum.inl (l,s,addr j q,addr p i))
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,test,Matrix.of_apply,Pi.zero_apply,
    ite_mul,zero_mul] at e
  rw [Finset.sum_eq_single l] at e
  · simpa only [if_true,Fintype.sum_prod_type,strip] using e
  · intro u _ hu
    simp [Ne.symm hu]
  · simp

def lineEq (t : Weights K) (X : Row K) (r v : I) (w : Two) :=
  piece t X r v w.1 (top w.2) (bot w.2)

theorem second_eq {t : Weights K} {X : Pos → K} (h : (test (weighted t)).mulVec X = 0)
    (r v : I) :
    ∑ l, (lineEq t (strip X l) r v (first l) + lineEq t (strip X l) r v (last l)) = 0 := by
  have e := congrFun h (Sum.inr (r,v))
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type] at e
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro l _
  change _ = ∑ u, extra (weighted t) (unit (r,v)) l u * strip X l u
  simp only [lineEq,← reduce_measure,addr_parts,extra,Pi.add_apply,add_mul,
    Finset.sum_add_distrib]

end Corner
end
#print axioms Corner.second_eq

#print axioms Corner.reduce_regular
#print axioms Corner.reduce_measure
#print axioms Corner.first_eq
