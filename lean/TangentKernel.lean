import Mathlib.LinearAlgebra.Matrix.Rank

/-! The common row-space argument of Section 2 of the accompanying paper. -/

namespace TangentKernel

open Module LinearMap Submodule

variable {K U V Z : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
  {h r : ℕ}

/-- Appending a linear measurement costs at most the codimension of the independent
summand directions that are already accounted for in the common row space. -/
theorem augmented (A : U →ₗ[K] (Fin h → V)) (B : Z →ₗ[K] (Fin h → V))
    (L : Submodule K V) (z : Fin r → Z) (indep : LinearIndependent K z)
    (base : ∀ x j, A x j ∈ L)
    (extra : ∀ i j, B (z i) j ∈ L) :
    finrank K (LinearMap.range (A.coprod B)) + r ≤
      h * finrank K L + finrank K Z := by
  let S : Submodule K (Fin h → V) := Submodule.pi Set.univ (fun _ => L)
  let J : S →ₗ[K] (Fin h → L) :=
    { toFun := fun x j => ⟨x.val j, Submodule.mem_pi.mp x.property j (Set.mem_univ _)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective J := by
    intro x y eq
    apply Subtype.ext
    funext j
    exact congrArg Subtype.val (congrFun eq j)
  have hS : finrank K S ≤ h * finrank K L := by
    have hJ := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi_fintype] at hJ
    simpa using hJ
  let P := Submodule.span K (Set.range z)
  have hP : P ≤ S.comap B := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_pi.mpr fun j _ => extra i j
  obtain ⟨D, hc⟩ := P.exists_isCompl
  have hD := Submodule.finrank_add_eq_of_isCompl hc
  have hr : finrank K P = r := by
    rw [finrank_span_eq_card indep, Fintype.card_fin]
  have hs : LinearMap.range (A.coprod B) ≤ S ⊔ D.map B := by
    rintro _ ⟨⟨x,y⟩,rfl⟩
    have hy : y ∈ P ⊔ D := by rw [hc.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨p,hp,d,hd,rfl⟩ := Submodule.mem_sup.mp hy
    change A x + B (p+d) ∈ _
    rw [map_add, ← add_assoc]
    apply Submodule.mem_sup.mpr
    refine ⟨A x + B p, ?_, B d, Submodule.mem_map_of_mem hd, rfl⟩
    exact S.add_mem (Submodule.mem_pi.mpr fun j _ => base x j) (hP hp)
  have h1 := Submodule.finrank_mono hs
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq S (D.map B)
  have h3 := Submodule.finrank_map_le B D
  omega

/-- The numerical obstruction after a two-copy alternating test on six terms. -/
theorem six (A : U →ₗ[K] (Fin 3 → V)) (B : Z →ₗ[K] (Fin 3 → V))
    (L : Submodule K V) (z : Fin r → Z) (indep : LinearIndependent K z)
    (base : ∀ x j, A x j ∈ L)
    (extra : ∀ i j, B (z i) j ∈ L) (hr : r ≤ 6)
    (small : finrank K L ≤ 2 * r * (r-1)) (dim : finrank K Z = 16) :
    finrank K (LinearMap.range (A.coprod B)) ≤ 190 := by
  have h := augmented A B L z indep base extra
  by_cases he : r = 6
  · subst r
    omega
  have hle : r ≤ 5 := by omega
  have hmul : 2 * r * (r-1) ≤ 2 * 5 * 4 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hle) (by omega)
  omega

end TangentKernel

#print axioms TangentKernel.augmented
#print axioms TangentKernel.six
