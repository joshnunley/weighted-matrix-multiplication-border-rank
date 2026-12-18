import WBase
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- An identity of size exactly the rank can be cut out by fixed linear maps. -/
theorem cut (M : Matrix ι κ K) :
    ∃ (P : Matrix (Fin M.rank) ι K) (Q : Matrix κ (Fin M.rank) K), P * M * Q = 1 := by
  classical
  let f := M.mulVecLin
  let E : LinearMap.range f ≃ₗ[K] (Fin M.rank → K) := (finBasis K (LinearMap.range f)).equivFun
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    (LinearMap.range_rangeRestrict f)
  obtain ⟨h,hh⟩ := LinearMap.exists_leftInverse_of_injective f.range.subtype
    (Submodule.ker_subtype _)
  refine ⟨LinearMap.toMatrix' (E.toLinearMap ∘ₗ h),
    LinearMap.toMatrix' (g ∘ₗ E.symm.toLinearMap),?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul,Matrix.toLin'_one,
    Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  change E (h (f.range.subtype (f.rangeRestrict (g (E.symm x))))) = x
  rw [show f.rangeRestrict (g (E.symm x)) = E.symm x from DFunLike.congr_fun hg _,
      show h (f.range.subtype (E.symm x)) = E.symm x from DFunLike.congr_fun hh _]
  exact E.apply_symm_apply _

def atCube (T : Cube K) (P : Matrix ι κ (MvPolynomial Ix K)) :
    Matrix ι κ K := P.map (MvPolynomial.eval (entries T))

omit [Fintype ι] [Fintype κ] in
theorem const_at (T : Cube K) (P : Matrix ι κ K) :
    atCube T (P.map MvPolynomial.C) = P := by
  ext i j
  exact MvPolynomial.eval_C _

/-- Rank ceilings on polynomial matrices persist everywhere on the secant
    closure. We use a determinant after arbitrary constant row and column maps. -/
theorem BorderLE.test {T : Cube K} {r d : ℕ} (h : BorderLE T r)
    (P : Matrix ι κ (MvPolynomial Ix K))
    (bound : ∀ S : Cube K, RankLE S r → (atCube S P).rank ≤ d) :
    (atCube T P).rank ≤ d := by
  obtain ⟨A,B,hcut⟩ := cut (atCube T P)
  let p := (A.map MvPolynomial.C * P * B.map MvPolynomial.C).det
  have ev (S : Cube K) :
      MvPolynomial.eval (entries S) p = (A * atCube S P * B).det := by
    rw [show p = _ from rfl,RingHom.map_det,RingHom.mapMatrix_apply,
      Matrix.map_mul,Matrix.map_mul]
    change (atCube S (A.map MvPolynomial.C) * atCube S P *
      atCube S (B.map MvPolynomial.C)).det = _
    rw [const_at,const_at]
  by_contra! hl
  have hz : MvPolynomial.eval (entries T) p = 0 := by
    apply h
    intro S hs
    rw [ev]
    by_contra hn
    have he := Matrix.rank_of_det_ne_zero hn
    rw [Fintype.card_fin] at he
    have h1 := Matrix.rank_mul_le_left (A * atCube S P) B
    have h2 := Matrix.rank_mul_le_right A (atCube S P)
    exact (Nat.not_le_of_lt hl) (he ▸ h1.trans (h2.trans (bound S hs)))
  rw [ev,hcut,Matrix.det_one] at hz
  exact one_ne_zero hz

end Corner
end

#print axioms Corner.cut
#print axioms Corner.BorderLE.test
