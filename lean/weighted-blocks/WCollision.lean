import WBase
noncomputable section
namespace Corner
open Module Matrix
variable {K : Type*} [Field K]

variable {ι σ : Type*} [Fintype ι]
open scoped Classical

abbrev Triple (ι K : Type*) := (ι → K) × (ι → K) × (ι → K)

/-- Two scalar tests suffice for the three exterior coordinates.
When the first weight vanishes, asking for the first input value to
vanish also covers the case of a wholly unused product. -/
def probes (Q : Matrix σ ι K) (F D E : σ → K) :
    Triple ι K →ₗ[K] (σ → K × K) where
  toFun t i :=
    let x := (Q *ᵥ t.1) i
    let y := (Q *ᵥ t.2.1) i
    let z := (Q *ᵥ t.2.2) i
    if F i = 0 then (x,D i * z - E i * y)
    else (D i * x - F i * y, E i * x - F i * z)
  map_add' t s := by
    funext i
    simp only [Prod.fst_add,Prod.snd_add,Matrix.mulVec_add,Pi.add_apply]
    split <;> apply Prod.ext <;> simp <;> ring
  map_smul' c t := by
    funext i
    simp only [Prod.smul_fst,Prod.smul_snd,Matrix.mulVec_smul,Pi.smul_apply]
    split <;> apply Prod.ext <;> simp <;> ring

variable {P : Matrix ι σ K} {Q : Matrix σ ι K} {F D E : σ → K}
  {U V : Matrix ι ι K} {t : Triple ι K}

theorem recover (h : t ∈ (probes Q F D E).ker) (i : σ) :
    D i * (Q *ᵥ t.1) i = F i * (Q *ᵥ t.2.1) i ∧
    E i * (Q *ᵥ t.1) i = F i * (Q *ᵥ t.2.2) i ∧
    D i * (Q *ᵥ t.2.2) i = E i * (Q *ᵥ t.2.1) i := by
  have e := congrFun (LinearMap.mem_ker.mp h) i
  by_cases f : F i = 0
  · simp [probes,f,sub_eq_zero] at e
    simp [f,e]
  simp [probes,f,sub_eq_zero] at e
  refine ⟨e.1,e.2,mul_left_cancel₀ f ?_⟩
  rw [mul_left_comm,← e.2,mul_left_comm (F i),← e.1,mul_left_comm]

#print axioms recover

variable [DecidableEq ι] [Fintype σ] [DecidableEq σ]

omit [DecidableEq ι] in
theorem slice_value (R S : σ → K) (x y : ι → K)
    (h : ∀ i, R i * (Q *ᵥ x) i = S i * (Q *ᵥ y) i) :
    (P * diagonal R * Q) *ᵥ x = (P * diagonal S * Q) *ᵥ y := by
  simp only [← Matrix.mulVec_mulVec]
  congr 1
  funext i
  simpa only [Matrix.mulVec_diagonal] using h i

theorem solved (hi : P * diagonal F * Q = 1)
    (hu : P * diagonal D * Q = U) (hv : P * diagonal E * Q = V)
    (h : t ∈ (probes Q F D E).ker) :
    t.2.1 = U *ᵥ t.1 ∧ t.2.2 = V *ᵥ t.1 ∧
    (U * V - V * U) *ᵥ t.1 = 0 := by
  have a := slice_value (P:=P) D F t.1 t.2.1 fun i => (recover h i).1
  have b := slice_value (P:=P) E F t.1 t.2.2 fun i => (recover h i).2.1
  have c := slice_value (P:=P) D E t.2.2 t.2.1 fun i => (recover h i).2.2
  rw [hi,hu,Matrix.one_mulVec] at a
  rw [hi,hv,Matrix.one_mulVec] at b
  rw [hu,hv,← a,← b] at c
  refine ⟨a.symm,b.symm,?_⟩
  rw [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,c,sub_self]

#print axioms solved

/-- If the commutator kernel fits the dimension left by two constraints
per term, every vector in that space satisfies the constraints termwise. -/
theorem saturated (hi : P * diagonal F * Q = 1)
    (hu : P * diagonal D * Q = U) (hv : P * diagonal E * Q = V)
    (L : Submodule K (ι → K))
    (inside : ∀ x, (U * V - V * U) *ᵥ x = 0 → x ∈ L)
    (tight : 2 * Fintype.card σ + finrank K L ≤ 3 * Fintype.card ι) :
    ∀ x ∈ L, (U * V - V * U) *ᵥ x = 0 ∧ ∀ i,
      D i * (Q *ᵥ x) i = F i * (Q *ᵥ (U *ᵥ x)) i ∧
      E i * (Q *ᵥ x) i = F i * (Q *ᵥ (V *ᵥ x)) i := by
  let A := probes Q F D E
  let f : A.ker →ₗ[K] (ι → K) :=
    (LinearMap.fst K (ι → K) ((ι → K) × (ι → K))).comp A.ker.subtype
  have eq : f.range = L := by
    have inj : Function.Injective f := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      obtain ⟨a,b,_⟩ := solved hi hu hv x.property
      change x.val.1 = 0 at hx
      apply Subtype.ext
      apply Prod.ext hx
      exact Prod.ext (a.trans (by rw [hx,Matrix.mulVec_zero]; rfl)) (b.trans (by rw [hx,Matrix.mulVec_zero]; rfl))
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨x,rfl⟩
      exact inside _ (solved hi hu hv x.property).2.2
    rw [LinearMap.finrank_range_of_inj inj]
    have sz := A.finrank_range_add_finrank_ker
    have bd := A.range.finrank_le
    rw [Module.finrank_pi_fintype] at bd
    simp [Module.finrank_prod] at bd
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_pi] at sz
    change finrank K L ≤ finrank K A.ker
    omega
  intro x hx
  rw [← eq] at hx
  obtain ⟨t,rfl⟩ := hx
  obtain ⟨a,b,c⟩ := solved hi hu hv t.property
  refine ⟨c,fun i => ?_⟩
  have g := recover t.property i
  rw [a,b] at g
  exact ⟨g.1,g.2.1⟩

#print axioms saturated

end Corner
end
