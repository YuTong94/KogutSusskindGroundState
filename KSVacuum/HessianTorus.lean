import KSVacuum.HessianCycle

/-!
# Rectangular tori with arbitrary spatial and temporal periods
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable {R : ℝ} {w : J → I → ℝ}

namespace Grid
variable {n m l r : ℕ} [NeZero n] [NeZero m] [NeZero l]
variable {F : Grid J}

def box (G : Grid I) (F : Grid J) : Grid (I × J) where
  dist i j := max (G.dist i.1 j.1) (F.dist i.2 j.2)
  self i := by simp [G.self,F.self]
  sym i j := by rw [G.sym,F.sym]
  triangle i j k := by
    have := G.triangle i.1 j.1 k.1
    have := F.triangle i.2 j.2 k.2
    omega

theorem box_count (G : Grid I) (F : Grid J) (R : ℝ) (i : I × J) :
    (G.box F).count R i = G.count R i.1 * F.count R i.2 := by
  have e : (G.box F).ball R i = G.ball R i.1 ×ˢ F.ball R i.2 := by
    apply Finset.ext
    intro j
    unfold ball
    rw [Finset.mem_product,Finset.mem_filter,Finset.mem_filter,Finset.mem_filter]
    simp [d,box,Nat.cast_max,max_lt_iff]
  rw [count,e,card_product,Nat.cast_mul]
  rfl

theorem count_nonneg (G : Grid I) (R : ℝ) (i : I) : 0 ≤ G.count R i := Nat.cast_nonneg _

theorem Doubling.box (h : G.Doubling R C) (q : F.Doubling R B) (hc : 0 ≤ C) :
    (G.box F).Doubling R (C*B) := by
  intro i
  rw [box_count,box_count,mul_mul_mul_comm]
  exact mul_le_mul (h _) (q _) (F.count_nonneg _ _) (mul_nonneg hc (G.count_nonneg _ _))

def Volume (G : Grid I) (V : ℝ) (k : ℕ) :=
  ∀ i (m : ℕ), G.count (m+1) i ≤ V*(1+(m:ℝ))^k

theorem Volume.growth (h : G.Volume V k) : G.Growth V k := by
  intro i m
  apply le_trans _ (h i m)
  rw [count,Nat.cast_le]
  refine card_le_card (fun j h => mem_filter.mpr ⟨mem_univ _,?_⟩)
  rw [G.flip,d,(mem_filter.mp h).2]
  linarith

theorem Volume.box (h : G.Volume V k) (q : F.Volume B r) (hv : 0 ≤ V) :
    (G.box F).Volume (V*B) (k+r) := by
  intro i m
  rw [box_count,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (h _ _) (q _ _) (F.count_nonneg _ _) (by positivity)

theorem cycle_volume (n : ℕ) [NeZero n] : (cycle n).Volume 2 1 := by
  intro i m
  have u := (cycle_upper i (m+1)).trans (min_le_right _ _)
  rw [count,pow_one,add_comm 1]
  exact_mod_cast u

def torus (n m l : ℕ) := (cycle n).box ((cycle m).box (cycle l))

theorem torus_volume (n m l : ℕ) [NeZero n] [NeZero m] [NeZero l] :
    (torus n m l).Volume 8 3 := by
  convert (cycle_volume n).box ((cycle_volume m).box (cycle_volume l)
    (by norm_num)) (by norm_num) using 1 <;> norm_num [torus]

theorem torus_doubling (n m l : ℕ) [NeZero n] [NeZero m] [NeZero l] (r : ℕ) :
    (torus n m l).Doubling (2*(r:ℝ)) 64 := by
  convert (cycle_doubling n r).box ((cycle_doubling m r).box (cycle_doubling l r)
    (by norm_num)) (by norm_num) using 1 <;> norm_num [torus]

end Grid
end KSVacuum.Hessian
