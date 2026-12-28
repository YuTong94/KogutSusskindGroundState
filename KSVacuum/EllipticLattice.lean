import KSVacuum.SlabRealInverse
import KSVacuum.SlabProfile

/-!
# Pointwise equation for the massive lattice resolvent
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}

abbrev Site (N : ℕ) := ZMod N × ZMod N

def east (N : ℕ) : Site N := (1,0)
def north (N : ℕ) : Site N := (0,1)

def diff2 {A : Type} [AddCommGroup A] (u : Site N → A) (e x : Site N) :=
  (u (x+e) - u x) + (u (x-e) - u x)

def lap {A : Type} [AddCommGroup A] (u : Site N → A) (e f x : Site N) :=
  diff2 u e x + diff2 u f x

omit [NeZero N] in
theorem lap_swap {A : Type} [AddCommGroup A] (u : Site N → A) (e f x : Site N) :
    lap u e f x = lap u f e x := add_comm _ _

theorem parts (k : ℕ) (u v : Nodes N) (e : Site N) :
    ∑ x, conj ((k:ℂ) * (u (x+e) - u x)) * ((k:ℂ) * (v (x+e) - v x)) =
      ∑ x, conj (u x) * (-(k:ℂ)^2 * diff2 v e x) := by
  let w : Site N → ℂ := fun x => conj (u x) * ((k:ℂ)^2 * (v x - v (x-e)))
  have a : (∑ x, w (x+e)) = ∑ x, w x := Equiv.sum_comp (Equiv.addRight e) w
  apply eq_of_sub_eq_zero
  rw [← sum_sub_distrib]
  apply Eq.trans _ (sub_eq_zero.mpr a)
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [w,add_sub_cancel_right,map_mul,map_sub,map_natCast,diff2]
  ring

theorem grad_pair (k : ℕ) (u v : Nodes N) :
    ⟪G k 0 N u,G k 0 N v⟫_ℂ =
      ∑ x, conj (u x) * (-(k:ℂ)^2 * lap v (east N) (north N) x) := by
  have d (w : Nodes N) (i : Site N) :
      G k 0 N w (0,i) = k*(w (i+east N)-w i) ∧
      G k 0 N w (1,i) = k*(w (i+north N)-w i) ∧ G k 0 N w (2,i) = 0 := by
    rw [show i+east N = (i.1+1,i.2) by ext <;> simp [east],
      show i+north N = (i.1,i.2+1) by ext <;> simp [north]]
    exact ⟨rfl,rfl,zero_mul _⟩
  rw [PiLp.inner_apply,Fintype.sum_prod_type,Fin.sum_univ_three]
  simp only [RCLike.inner_apply,(d u _).1,(d v _).1,(d u _).2.1,(d v _).2.1,
    (d u _).2.2,(d v _).2.2,zero_mul,sum_const_zero,add_zero]
  simp_rw [mul_comm _ (conj _),parts]
  simp only [lap,mul_add,sum_add_distrib]

theorem equation (ha : 0 < a) (k : ℕ) (v : Nodes N) (x : Site N) :
    let u := massiveInv k N a v
    (a:ℂ)^2 * u x - (k:ℂ)^2 * lap u (east N) (north N) x = v x := by
  let y : Nodes N := EuclideanSpace.single x 1
  have z := spatial_solves ha k N y v
  rw [massive,grad_pair] at z
  unfold y at z
  rw [EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_left,
    map_one,one_mul,one_mul,sum_eq_single x] at z
  · simpa [EuclideanSpace.single,sub_eq_neg_add] using z
  · intro j _ hj
    simp [EuclideanSpace.single,hj]
  · simp

end KSVacuum.Uneven.Slab.Elliptic
