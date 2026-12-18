import WLinear
noncomputable section
namespace Corner
open Module Matrix

abbrev Line := Fin 3
abbrev Pos := Line × Ix
abbrev Addr := Pos ⊕ Two
abbrev Row (R : Type*) := Ix → R

variable {R : Type*} [CommRing R]

def sl (T : Cube R) (y z : I) : Vec R := fun x => T x y z

/-- Fixed coordinate of the linear measurement of a paired direction. -/
def measured (T : Cube R) (z : Two → R) (s j : I) : Row R := fun v =>
  wedge (fun x => z (x,v.2.1)) (sl T j v.2.2) s v.1

/-- One row of the ordinary quadratic matrix. -/
def regular (T : Cube R) (u : Ix) : Row R := fun v =>
  wedge (sl T v.2.1 u.2.2) (sl T u.2.1 v.2.2) u.1 v.1

/-- Contribution for an ordered pair. -/
def term (a b a' c' : Vec R) (s : I) : Row R := fun v =>
  wedge a a' s v.1 * b v.2.1 * c' v.2.2

def first : Line → Two := ![(0,0),(0,2),(1,2)]
def last : Line → Two := ![(2,1),(2,3),(3,3)]

def extra (T : Cube R) (z : Two → R) (l : Line) : Row R :=
  measured T z (first l).1 (first l).2 + measured T z (last l).1 (last l).2

def unit (u : Two) : Two → R := fun v => if v = u then 1 else 0

/-- Three copies of the quadratic matrix and sixteen additional linear rows.
    This is the transpose of the displayed augmented matrix in the paper. -/
def test (T : Cube R) : Matrix Addr Pos R := Matrix.of fun r p =>
  match r with
  | .inl (l,u) => if l = p.1 then regular T u p.2 else 0
  | .inr u => extra T (unit u) p.1 p.2

variable {K : Type*} [Field K] {n : ℕ}
variable {T : Cube K} {a b c : Fin n → Vec K}

theorem Rep.column (h : Rep T a b c) (j k : I) :
    sl T j k = (fun x => ∑ i, a i x * (b i j * c i k)) := by
  funext x
  simp only [sl,h x j k,mul_assoc]

theorem Rep.linear (h : Rep T a b c) (i : Fin n) (s j : I) :
    measured T (pair (a i) (b i)) s j =
      ∑ t, b t j • term (a i) (b i) (a t) (c t) s := by
  funext v
  simp only [measured,pair,wedge_scale,h.column,wedge_sum',
    Finset.sum_apply,Pi.smul_apply,term,smul_eq_mul]
  apply Finset.sum_congr rfl
  intros
  ring

theorem Rep.quadratic (h : Rep T a b c) (u : Ix) :
    regular T u = ∑ t, c t u.2.2 • measured T (pair (a t) (b t)) u.1 u.2.1 := by
  funext v
  simp only [regular,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,measured,pair,wedge_scale]
  rw [h.column v.2.1,wedge_sum]
  apply Finset.sum_congr rfl
  intros
  ring

end Corner
end

#print axioms Corner.Rep.linear
#print axioms Corner.Rep.quadratic
