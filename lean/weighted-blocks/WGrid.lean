import WSecant
noncomputable section
namespace Corner
open Module Matrix

abbrev Bit := Fin 2
abbrev Weights (R : Type*) := Bit → Bit → Bit → R
def addr (i j : Bit) : I := ![![0,1],![2,3]] i j
def top (x : I) : Bit := ![0,0,1,1] x
def bot (x : I) : Bit := ![0,1,0,1] x

@[simp] theorem top_addr (i j : Bit) : top (addr i j) = i := by
  fin_cases i <;> fin_cases j <;> rfl
@[simp] theorem bot_addr (i j : Bit) : bot (addr i j) = j := by
  fin_cases i <;> fin_cases j <;> rfl
@[simp] theorem addr_parts (x : I) : addr (top x) (bot x) = x := by
  fin_cases x <;> rfl

theorem addr_eq {x : I} {i j : Bit} :
    x = addr i j ↔ top x = i ∧ bot x = j := by
  constructor
  · rintro rfl; simp
  · rintro ⟨rfl,rfl⟩; simp

variable {R : Type*} [CommRing R]

def full (t : Weights R) : Prop := ∀ i j k, t i j k ≠ 0

def weighted (t : Weights R) : Cube R := fun a b c =>
  if bot a = top b ∧ bot b = top c ∧ bot c = top a then t (top a) (top b) (top c) else 0

theorem weight_at (t : Weights R) (i j j' k k' i' : Bit) :
    weighted t (addr i j) (addr j' k) (addr k' i') =
    if j = j' ∧ k = k' ∧ i' = i then t i j k else 0 := by
  simp only [weighted,top_addr,bot_addr]
  split
  · rename_i h
    rw [h.1,h.2.1]
  · rfl

def axis (i : I) (t : R) : Vec R := fun x => if x = i then t else 0
def edge (t : Weights R) (i j k : Bit) := axis (addr i j) (t i j k)

theorem cells (t : Weights R) (j k k' i : Bit) :
    sl (weighted t) (addr j k) (addr k' i) = if k = k' then edge t i j k else 0 := by
  funext x
  rw [← addr_parts x,sl,weight_at]
  by_cases h : k = k'
  · subst k'
    simp only [if_true,edge,axis,addr_parts,addr_eq,true_and]
    split <;> split <;> simp_all [eq_comm]
  · simp [h]

theorem grid_sum (f : I → R) :
    ∑ i, f i = ∑ u : Bit, ∑ v : Bit, f (addr u v) := by
  simp [Fin.sum_univ_four,Fin.sum_univ_two,addr,add_assoc]

theorem zero_left (b : Vec R) (s x : I) : wedge 0 b s x = 0 := by
  change wedge (fun _ => (0:R)) b s x = 0
  simpa using wedge_scale (0:R) 0 b s x

theorem zero_right (a : Vec R) (s x : I) : wedge a 0 s x = 0 := by
  rw [wedge_flip,zero_left,neg_zero]

end Corner
end

#print axioms Corner.weight_at
#print axioms Corner.cells
