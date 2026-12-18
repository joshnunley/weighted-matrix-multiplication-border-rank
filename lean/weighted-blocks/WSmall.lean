import WLine
noncomputable section
namespace Corner
open Module Matrix

variable {R K : Type*} [CommRing R] [Field K]

/-- Degree-one Koszul map, embedded with a fourth axis unused. -/
def compress (x : Vec R) : Vec R := ![x 0,x 1+x 2,x 2+x 3,0]
def wall (x : Vec R) := wedge (compress x) ![0,0,0,1]
def small (T : Cube R) : Matrix Two Two R := Matrix.of fun u v =>
  wall (sl T u.1 v.1) u.2 v.2

theorem compress_sum {n : ℕ} (a : Fin n → Vec K) (g : Fin n → K) :
    compress (fun x => ∑ i, a i x * g i) = (fun x => ∑ i, compress (a i) x * g i) := by
  funext i
  fin_cases i <;> simp [compress,add_mul,Finset.sum_add_distrib]

def stretch (c : Vec K) : Vec K →ₗ[K] (Two → K) where
  toFun a v := c v.1 * a v.2
  map_add' := by intros; funext v; simp [mul_add]
  map_smul' := by intros; funext v; simp; ring

theorem small_bound {n : ℕ} {T : Cube K} (h : RankLE T n) : (small T).rank ≤ 2*n := by
  obtain ⟨a,b,c,hr⟩ := h
  let V := fun i => (Submodule.span K (Set.range (wall (a i)).row)).map (stretch (c i))
  have hV (i) : finrank K (V i) ≤ 2 := by
    apply (Submodule.finrank_map_le _ _).trans
    rw [← Matrix.rank_eq_finrank_span_row]
    exact wedge_rank _ _
  have hS (s : Finset (Fin n)) : finrank K ↥(s.sup V) ≤ 2 * s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sup_insert,Finset.card_insert_of_notMem hi]
      have hh := Submodule.finrank_sup_add_finrank_inf_eq (V i) (s.sup V)
      have := hV i
      omega
  have hrow (u : Two) :
      (small T).row u = ∑ i, b i u.1 • stretch (c i) ((wall (a i)).row u.2) := by
    funext v
    simp only [Matrix.row_apply,small,Matrix.of_apply,hr.column,wall,compress_sum,wedge_sum,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_assoc _ _ _
  rw [Matrix.rank_eq_finrank_span_row]
  have hb := hS Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at hb
  apply le_trans _ hb
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  rintro _ ⟨u,rfl⟩
  rw [hrow]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  have hv : V i ≤ Finset.univ.sup V := Finset.le_sup (f:=V) hi
  apply hv
  exact Submodule.mem_map_of_mem (f:=stretch (c i))
    (Submodule.subset_span (Set.mem_range_self (f:=(wall (a i)).row) u.2))

theorem small_at (T : Cube K) : atCube T (small symbols) = small T := by
  ext u v
  unfold atCube small
  rw [Matrix.map_apply,Matrix.of_apply,Matrix.of_apply,wall,wedge_hom,wall]
  congr 1
  · funext i
    fin_cases i <;> simp [compress,sl,symbols,cube,entries]
  · funext i
    fin_cases i <;> simp

theorem small_limit {n : ℕ} {T : Cube K} (h : BorderLE T n) : (small T).rank ≤ 2*n := by
  rw [← small_at]
  exact h.test _ fun S hs => by rw [small_at]; exact small_bound hs

end Corner
end

#print axioms Corner.small_limit
