import WSeven
noncomputable section
namespace Corner
open Module Matrix

abbrev Mat (R : Type*) := Matrix Bit Bit R
abbrev Grid (R : Type*) := Bit → Bit → Mat R

variable {K : Type*} [Field K]

def table (m : Grid K) : Cube K := fun a b c =>
  if bot c = top a ∧ top c = bot b then m (top a) (bot b) (bot a) (top b) else 0

def shape (X : Mat K) : Grid K := fun i k => if i = 1 ∧ k = 1 then X else 1

def corner (X : Mat K) : Cube K := table (shape X)

def pivotBlock : Mat K := !![0,0;0,1]

def diagGrid (t : Weights K) : Grid K := fun i k => Matrix.diagonal (fun j => t i j k)

theorem weighted_table (t : Weights K) : weighted t = table (diagGrid t) := by
  funext a b c
  simp only [weighted,table,diagGrid,Matrix.diagonal_apply]
  split_ifs <;> grind

theorem on_grid (m : Grid K) (i j j' k k' i' : Bit) :
    table m (addr i j) (addr j' k) (addr k' i') =
      if i' = i ∧ k' = k then m i k j j' else 0 := by
  simp [table]

theorem RankLE.add_one {T S : Cube K} {n : ℕ} (h : RankLE T n)
    (a b c : Vec K) (he : ∀ i j k, S i j k = T i j k + a i * b j * c k) :
    RankLE S (n+1) := by
  obtain ⟨x,y,z,h⟩ := h
  refine ⟨Fin.snoc x a,Fin.snoc y b,Fin.snoc z c,?_⟩
  intro i j k
  rw [Fin.sum_univ_castSucc,he,h]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]

theorem RankLE.mono {T : Cube K} {m n : ℕ} (h : RankLE T m) (hn : m ≤ n) :
    RankLE T n := by
  induction hn with
  | refl => exact h
  | step _ ih => exact ih.add_one 0 0 0 (by simp)

theorem BorderLE.mono {T : Cube K} {m n : ℕ} (h : BorderLE T m) (hn : m ≤ n) :
    BorderLE T n := fun f p => h f fun S hs => p S (hs.mono hn)

theorem GeomLE.mono {T : Cube K} {m n : ℕ} (h : GeomLE T m) (hn : m ≤ n) :
    GeomLE T n := BorderLE.mono h hn

end Corner
end

#print axioms Corner.weighted_table
#print axioms Corner.RankLE.add_one
#print axioms Corner.GeomLE.mono
