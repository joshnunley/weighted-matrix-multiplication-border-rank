import WRows
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K]

theorem sup_dim {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (D : ι → Submodule K (Row K)) :
    finrank K ↥(s.sup D) ≤ ∑ i ∈ s, finrank K (D i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert,Finset.sum_insert hi]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (D i) (s.sup D)
    omega

def place (b c : Vec K) : Vec K →ₗ[K] Row K where
  toFun x v := x v.1 * b v.2.1 * c v.2.2
  map_add' := by intros; ext; simp only [Pi.add_apply,add_mul]
  map_smul' := by intros; ext; simp [mul_assoc]

variable {n : ℕ} (a b c : Fin n → Vec K)

def cell (i j : Fin n) : Submodule K (Row K) :=
  (Submodule.span K (Set.range (wedge (a i) (a j)).row)).map (place (b i) (c j))

theorem cell_dim (i j : Fin n) :
    finrank K (cell a b c i j) ≤ if i = j then 0 else 2 := by
  have h := Submodule.finrank_map_le (place (b i) (c j))
    (Submodule.span K (Set.range (wedge (a i) (a j)).row))
  rw [← Matrix.rank_eq_finrank_span_row] at h
  apply h.trans
  split
  · subst j; rw [wedge_zero,Matrix.rank_zero]
  · exact wedge_rank _ _

def space : Submodule K (Row K) :=
  Finset.univ.sup fun i => Finset.univ.sup (cell a b c i)

theorem space_dim : finrank K (space a b c) ≤ 2 * n * (n-1) := by
  apply (sup_dim _ _).trans
  have hi (i : Fin n) : finrank K ↥(Finset.univ.sup (cell a b c i)) ≤ 2 * (n-1) := by
    apply (sup_dim _ _).trans
    apply (Finset.sum_le_sum fun j _ => cell_dim a b c i j).trans
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),if_pos rfl,zero_add]
    have he (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
        (if i = j then (0:ℕ) else 2) = 2 :=
      if_neg (Finset.mem_erase.mp hj).1.symm
    rw [Finset.sum_congr rfl he]
    simp [Nat.mul_comm]
  apply (Finset.sum_le_sum fun i _ => hi i).trans
  simp [Nat.mul_comm,Nat.mul_left_comm]

theorem part (i j : Fin n) (s : I) :
    term (a i) (b i) (a j) (c j) s ∈ space a b c := by
  let D := fun i => Finset.univ.sup (cell a b c i)
  have hi : D i ≤ space a b c := Finset.le_sup (f:=D) (Finset.mem_univ i)
  have hj : cell a b c i j ≤ D i := Finset.le_sup (f:=cell a b c i) (Finset.mem_univ j)
  apply hi
  apply hj
  exact Submodule.mem_map_of_mem (f:=place (b i) (c j))
    (Submodule.subset_span (Set.mem_range_self (f:=(wedge (a i) (a j)).row) s))

variable {a b c} {T : Cube K}

theorem Rep.measured_mem (h : Rep T a b c) (i : Fin n) (s j : I) :
    measured T (pair (a i) (b i)) s j ∈ space a b c := by
  rw [h.linear]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (part a b c i t s)

theorem Rep.regular_mem (h : Rep T a b c) (u : Ix) :
    regular T u ∈ space a b c := by
  rw [h.quadratic]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (h.measured_mem t _ _)

end Corner
end

#print axioms Corner.space_dim
#print axioms Corner.Rep.regular_mem
