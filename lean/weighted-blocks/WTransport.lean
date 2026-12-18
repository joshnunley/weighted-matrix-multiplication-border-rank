import WAlgebra
noncomputable section
namespace Corner
open Module Matrix

variable {K L : Type*} [Field K] [Field L] {n : ℕ}
variable {T : Cube K} {X Y : Mat K}

def transport (f : K →+* L) (G : Bit → Mat K) (j : Bit) := (G j).map f

theorem change_mix (f : K →+* L) (G H : Bit → Mat K) (T : Cube K) :
    change f (mix G H T) = mix (transport f G) (transport f H) (change f T) := by
  funext i j k
  simp only [change,mix,map_sum,map_mul,transport,Matrix.map_apply]

theorem change_corner (f : K →+* L) (X : Mat K) :
    change f (corner X) = corner (X.map f) := by
  funext i j k
  simp only [change,corner,table,shape]
  split_ifs <;> simp [Matrix.one_apply,apply_ite f]

theorem GeomLE.mix (h : GeomLE T n) (G H : Bit → Mat K) :
    GeomLE (Corner.mix G H T) n := by
  unfold GeomLE
  rw [change_mix]
  exact BorderLE.mix h _ _

/-- Rank consequences of a coordinate transformation. No invertibility needed. -/
structure MapsTo (T S : Cube K) : Prop where
  exactRank : ∀ {r}, RankLE T r → RankLE S r
  closure : ∀ {r}, BorderLE T r → BorderLE S r
  geometric : ∀ {r}, GeomLE T r → GeomLE S r

theorem move (G H : Bit → Mat K) (M : Grid K) :
    MapsTo (table M) (table fun i j => G i * M i j * H j) := by
  rw [← mix_grid]
  exact ⟨fun h => h.mix G H,fun h => h.mix G H,fun h => h.mix G H⟩

theorem conjugate (G H : Mat K) (gh : G * H = 1) (X : Mat K) :
    MapsTo (corner X) (corner (G * X * H)) := by
  have he : shape (G * X * H) = (fun i j => G * shape X i j * H) := by
    funext i j
    unfold shape
    split <;> simp [gh]
  unfold corner
  rw [he]
  exact move (fun _ => G) (fun _ => H) _

theorem reverse (G H : Mat K) (hg : H * G = 1) (X : Mat K) :
    MapsTo (corner (G * X * H)) (corner X) := by
  have h := conjugate H G hg (G * X * H)
  rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,hg,Matrix.one_mul,
       Matrix.mul_assoc X H G,hg,Matrix.mul_one] at h

end Corner
end

#print axioms Corner.move
#print axioms Corner.conjugate
#print axioms Corner.reverse
