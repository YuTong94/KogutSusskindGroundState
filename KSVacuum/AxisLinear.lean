import KSVacuum.AxisSobolev

/-!
# Linear extension and averaging operators on the two finite cycles
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

namespace AxisMap
variable (g : AxisMap k)

def read (e : Bool) (N m : ℕ) : (ZMod N → ℝ) →ₗ[ℝ] (ZMod m → ℝ) where
  toFun u j := g.sample e (cycle u) j.val
  map_add' u v := by
    ext j
    cases e
    · simp only [sample,Bool.false_eq_true,↓reduceIte,M,cycle,Pi.add_apply,avg_add]
    simp only [sample,↓reduceIte,L,segment,cycle,Pi.add_apply,sum_add_distrib,mul_add,avg_add]
  map_smul' a u := by
    ext j
    cases e
    · simp only [sample,Bool.false_eq_true,↓reduceIte,M,cycle,Pi.smul_apply,smul_eq_mul,
        RingHom.id_apply,avg_scale]
    simp only [sample,↓reduceIte,L,segment,cycle,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      ← mul_sum,mul_left_comm _ a,avg_scale]

def write (e : Bool) (m N : ℕ) [NeZero m] :
    (ZMod m → ℝ) →ₗ[ℝ] (ZMod N → ℝ) where
  toFun u i := g.solve e u i.val
  map_add' u v := by
    ext j
    cases e <;> simp only [solve,lift,Bool.false_eq_true,↓reduceIte,edge,node,cycle,delta,
      map_add,Pi.add_apply] <;> ring
  map_smul' a u := by
    ext j
    cases e <;> simp only [solve,lift,Bool.false_eq_true,↓reduceIte,edge,node,cycle,delta,
      map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply] <;> ring

namespace Repeats
variable {g} (h : g.Repeats m N) [NeZero m] [NeZero N]

include h in
theorem value (e : Bool) (u : ZMod m → ℝ) :
    cycle (g.write e m N u) = g.solve e u := by
  funext i
  exact reduce_cycle (h.periodic e u) i

include h in
theorem inverse (e : Bool) (u : ZMod m → ℝ) :
    g.read e N m (g.write e m N u) = u := by
  funext i
  change g.sample e (cycle (g.write e m N u)) i.val = _
  rw [h.value,h.exact]
  simp [cycle]

include h in
theorem estimate (e : Bool) (u : ZMod m → ℝ) :
    let w := g.write e m N u
    ∑ i, (w i ^ 2 + (k * (w (i+1) - w i))^2) ≤ 40000000*k*∑ j, u j^2 := by
  have a := h.sobolev e u
  rw [← h.value] at a
  simpa only [cost,delta,cycle,Int.cast_add,Int.cast_one,Int.cast_natCast,
    ZMod.natCast_zmod_val] using a

end Repeats
end AxisMap
end KSVacuum.Uneven
