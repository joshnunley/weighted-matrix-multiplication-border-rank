import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- The base field and its algebraic closure are separate. The polynomial
   definition of Zariski closure quantifies over all polynomials in the 64
   coordinates. There is no topology on the ground field in this definition. -/
noncomputable section
namespace Corner
open Module Matrix

abbrev I := Fin 4
abbrev Ix := I × I × I
abbrev Vec (R : Type*) := I → R
abbrev Cube (R : Type*) := I → I → I → R

variable {K R : Type*}

def entries (T : Cube R) (i : Ix) := T i.1 i.2.1 i.2.2

def cube (f : Ix → R) : Cube R := fun i j k => f (i,j,k)

def change (h : K → R) (T : Cube K) : Cube R := fun i j k => h (T i j k)

def Rep [CommRing K] {n : ℕ} (T : Cube K) (a b c : Fin n → Vec K) : Prop :=
  ∀ i j k, T i j k = ∑ u, a u i * b u j * c u k

def RankLE [CommRing K] (T : Cube K) (n : ℕ) : Prop :=
  ∃ a b c : Fin n → Vec K, Rep T a b c

def BorderLE [Field K] (T : Cube K) (n : ℕ) : Prop :=
  ∀ p : MvPolynomial Ix K,
    (∀ S : Cube K, RankLE S n → MvPolynomial.eval (entries S) p = 0) →
    MvPolynomial.eval (entries T) p = 0

def GeomLE [Field K] (T : Cube K) (n : ℕ) : Prop :=
  BorderLE (change (algebraMap K (AlgebraicClosure K)) T) n

theorem RankLE.changeField [Field K] [Field R] {T : Cube K} {n : ℕ}
    (H : RankLE T n) (f : K →+* R) : RankLE (change f T) n := by
  obtain ⟨a,b,c,h⟩ := H
  refine ⟨fun i j => f (a i j),fun i j => f (b i j),fun i j => f (c i j),?_⟩
  intro i j k
  simp only [change,h i j k,map_sum,map_mul]

theorem RankLE.border [Field K] {T : Cube K} {n : ℕ} (h : RankLE T n) :
    BorderLE T n := fun _ hx => hx T h

theorem RankLE.geometric [Field K] {T : Cube K} {n : ℕ} (h : RankLE T n) :
    GeomLE T n := (h.changeField (algebraMap K (AlgebraicClosure K))).border

end Corner
end

#print axioms Corner.RankLE.geometric
