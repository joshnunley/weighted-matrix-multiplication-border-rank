import WReduce
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K] {t : Weights K} {X : Pos → K}

def x (X : Pos → K) (l : Line) (p q : Bit) (u : I) (h g : Bit) :=
  X (l,u,addr h p,addr q g)

theorem four {A B C D E F G H a b c d : K}
    (A' : A ≠ 0) (B' : B ≠ 0) (C' : C ≠ 0) (D' : D ≠ 0)
    (E' : E ≠ 0) (F' : F ≠ 0) (G' : G ≠ 0) (H' : H ≠ 0)
    (e0 : B*F*a + -(A*F*b) + -(B*E*c) = 0)
    (e1 : B*H*a + -(A*H*b) + A*G*d = 0)
    (e2 : -(D*F*a) + D*E*c + -(C*E*d) = 0)
    (e3 : C*H*b + D*G*c + -(C*G*d) = 0)
    (z : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have ab : G*D*F*a + E*C*H*b = 0 := by linear_combination E*e3 - G*e2
  have cd : H*B*E*c + F*A*G*d = 0 := by linear_combination F*e1 - H*e0
  have h₁ : a = 0 ↔ b = 0 := by
    constructor
    · intro h; simpa [h,E',C',H'] using ab
    · intro h; simpa [h,G',D',F'] using ab
  have h₂ : c = 0 ↔ d = 0 := by
    constructor
    · intro h; simpa [h,F',A',G'] using cd
    · intro h; simpa [h,H',B',E'] using cd
  have hc : c = 0 := by
    rcases z with h|h|h|h
    · simpa [h,h₁.mp h,B',E'] using e0
    · simpa [h,h₁.mpr h,B',E'] using e0
    · exact h
    · exact h₂.mpr h
  have hd := h₂.mp hc
  have ha : a = 0 := by simpa [hc,hd,D',F'] using e2
  exact ⟨ha,h₁.mp ha,hc,hd⟩

def hit (X : Pos → K) (l : Line) (p q : Bit) :=
  x X l p q 0 1 1 = 0 ∨ x X l p q 1 0 1 = 0 ∨
  x X l p q 2 1 0 = 0 ∨ x X l p q 3 0 0 = 0

def cleared (X : Pos → K) (l : Line) (p q : Bit) :=
  x X l p q 0 1 1 = 0 ∧ x X l p q 1 0 1 = 0 ∧
  x X l p q 2 1 0 = 0 ∧ x X l p q 3 0 0 = 0

set_option maxHeartbeats 2000000 in
theorem core (H : (test (weighted t)).mulVec X = 0) (ht : full t)
    (l : Line) (p q : Bit) (h : hit X l p q) : cleared X l p q := by
  have e0 := first_eq H l p q 3 0 0
  have e1 := first_eq H l p q 2 1 0
  have e2 := first_eq H l p q 1 0 1
  have e3 := first_eq H l p q 0 1 1
  simp [block,Fin.sum_univ_four,Fin.sum_univ_two,wedge,minor,edge,axis,addr,strip] at e0 e1 e2 e3
  simp [hit,x,addr] at h
  simp [cleared,x,addr]
  exact four (ht 0 0 p) (ht 0 1 p) (ht 1 0 p) (ht 1 1 p)
    (ht 0 0 q) (ht 1 0 q) (ht 0 1 q) (ht 1 1 q) e0 e1 e2 e3 h

end Corner
end

#print axioms Corner.four
#print axioms Corner.core
