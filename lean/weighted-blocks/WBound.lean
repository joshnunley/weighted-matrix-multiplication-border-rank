import WSpace
import TangentKernel
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K]

theorem wedge_add (a b c : Vec K) (s x : I) :
    wedge (fun i => a i + b i) c s x = wedge a c s x + wedge b c s x := by
  simpa [Fin.sum_univ_two] using wedge_sum ![a,b] (fun _ => 1) c s x

def measure (T : Cube K) : (Two → K) →ₗ[K] (Line → Row K) where
  toFun := extra T
  map_add' := by
    intro a b
    funext l v
    simp only [extra,Pi.add_apply,measured,wedge_add]
    abel
  map_smul' := by
    intro k a
    funext l v
    simp only [RingHom.id_apply,extra,Pi.add_apply,measured,Pi.smul_apply,smul_eq_mul,
      mul_add,show ∀ (i j : I), k * a (i,j) = a (i,j) * k from fun _ _ => mul_comm _ _,
      wedge_scale]

def repeatRows (L : Submodule K (Row K)) : (Line → L) →ₗ[K] (Line → Row K) where
  toFun x l := x l
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def unpack : (Line → Row K) →ₗ[K] (Pos → K) where
  toFun x p := x p.1 p.2
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

variable {T : Cube K} {n : ℕ} {a b c : Fin n → Vec K}

theorem Rep.inside (h : Rep T a b c) :
    Submodule.span K (Set.range (test T).row) ≤
      (LinearMap.range ((repeatRows (space a b c)).coprod (measure T))).map unpack := by
  rw [Submodule.span_le]
  rintro _ ⟨r,rfl⟩
  let M := (repeatRows (space a b c)).coprod (measure T)
  change (test T).row r ∈ M.range.map unpack
  cases r with
  | inl p =>
    let x : Line → ↥(space a b c) := fun l =>
      if p.1 = l then ⟨regular T p.2,h.regular_mem p.2⟩ else 0
    refine ⟨M (x,0),⟨(x,0),rfl⟩,?_⟩
    simp only [M,LinearMap.coprod_apply,map_zero,add_zero]
    funext q
    change (x q.1).val q.2 = if p.1 = q.1 then regular T p.2 q.2 else 0
    unfold x
    split <;> rfl
  | inr u =>
    refine ⟨M (0,unit u),⟨(0,unit u),rfl⟩,?_⟩
    simp only [M,LinearMap.coprod_apply,map_zero,zero_add]
    rfl

theorem exact_bound (h : RankLE T 6) : (test T).rank ≤ 190 := by
  obtain ⟨m,hm,a,b,c,hr,hi⟩ := h.shortest
  let L := space a b c
  have hb (i : Fin m) (l : Line) : measure T (pair (a i) (b i)) l ∈ L :=
    Submodule.add_mem _ (hr.measured_mem _ _ _) (hr.measured_mem _ _ _)
  have hd : finrank K (Two → K) = 16 := by simp [Two,I]
  have hle := TangentKernel.six (repeatRows L) (measure T) L (fun i => pair (a i) (b i))
    hi (fun x j => (x j).property) hb hm (space_dim a b c) hd
  rw [Matrix.rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono hr.inside).trans ((Submodule.finrank_map_le _ _).trans hle)

end Corner
end

#print axioms Corner.exact_bound
