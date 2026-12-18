import WBound
import WClosed
noncomputable section
namespace Corner
open Module Matrix

variable {R S : Type*} [CommRing R] [CommRing S]

theorem measured_hom (f : R →+* S) (T : Cube R) (u : Two) (s j : I) (v : Ix) :
    f (measured T (unit u) s j v) = measured (change f T) (unit u) s j v := by
  simp [measured,wedge_hom,sl,unit,apply_ite f]
  rfl

theorem test_hom (f : R →+* S) (T : Cube R) :
    (test T).map f = test (change f T) := by
  ext r v
  cases r with
  | inl u => simp [test,regular,wedge_hom,apply_ite f,sl]; rfl
  | inr u => simp [test,extra,measured_hom]

variable {K : Type*} [Field K]
def symbols : Cube (MvPolynomial Ix K) := cube MvPolynomial.X

theorem at_test (T : Cube K) : atCube T (test symbols) = test T := by
  rw [atCube,test_hom]
  have e : change (MvPolynomial.eval (entries T)) symbols = T := by
    funext i j k
    simp [change,symbols,cube,entries]
  rw [e]

/-- The actual 208 by 192 matrix, including the linear rows and all
    quadratic entries, has rank at most 190 on the sixth secant closure. -/
theorem secant {T : Cube K} (h : BorderLE T 6) : (test T).rank ≤ 190 := by
  rw [← at_test]
  exact h.test _ fun S hs => by rw [at_test]; exact exact_bound hs

end Corner
end

#print axioms Corner.test_hom
#print axioms Corner.secant
