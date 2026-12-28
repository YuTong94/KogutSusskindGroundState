import KSVacuum.EllipticTrialLocal

/-!
# Linear integrals along spatial connector paths at one retained time
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}
variable {P Q U V : Slice N} {i : Fin 3}
variable {Q' U' : Slice N}
open MeasureTheory
variable {Z : Finset (Site N)}
open Filter
variable {F D' : ℝ → Fields N}

structure Route (k : ℕ) (x y : Site N) where
  integral : Fields N →ₗ[ℂ] ℂ
  exact_integral : ∀ v w : Nodes N, integral (gradientPair k v w) = v y - v x

namespace Route
variable {x y z : Site N}

def stay (k : ℕ) (x : Site N) : Route k x x where
  integral := 0
  exact_integral _ _ := (sub_self _).symm

def reverse (p : Route k x y) : Route k y x where
  integral := -p.integral
  exact_integral u v := by rw [LinearMap.neg_apply,p.exact_integral,neg_sub]

def join (p : Route k x y) (q : Route k y z) : Route k x z where
  integral := p.integral + q.integral
  exact_integral u v := by rw [LinearMap.add_apply,p.exact_integral,q.exact_integral]; abel

def stepMap (k : ℕ) (a : Fin 3) (x : Site N) :=
  (k:ℂ)⁻¹ • ((Readback.evaluate x).comp (component a N))

omit [NeZero N] in
theorem step_formula (hk : 0 < k) (x : Site N) {a : Fin 3} (p : a ≠ 2) (v w : Nodes N) :
    stepMap k a x (gradientPair k v w) = difference 1 a N v x := by
  rw [stepMap,LinearMap.smul_apply,comp_apply,spatial_gradient k v w p]
  have b : Level k 1 (k:ℝ)⁻¹ := ⟨one_pos,hk,by rw [Nat.cast_one,mul_inv_cancel₀ (by positivity)]⟩
  rw [b.difference a v,PiLp.smul_apply,Complex.ofReal_inv,Complex.ofReal_natCast]
  rfl

def eastStep (hk : 0 < k) (x : Site N) : Route k x (x+east N) where
  integral := stepMap k 0 x
  exact_integral v w := (step_formula hk x (by decide : (0:Fin 3) ≠ 2) v w).trans (forward_east ..)

def northStep (hk : 0 < k) (x : Site N) : Route k x (x+north N) where
  integral := stepMap k 1 x
  exact_integral v w := (step_formula hk x (by decide : (1:Fin 3) ≠ 2) v w).trans (forward_north ..)

omit [NeZero N] in
theorem along {s : Site N} (h : ∀ x, Route k x (x+s)) (x : Site N) (n : ℕ) :
    Nonempty (Route k x (x+n•s)) := by
  induction n with
  | zero => simpa using (show Nonempty (Route k x x) from ⟨stay k x⟩)
  | succ n ih =>
    rw [succ_nsmul,← add_assoc]
    exact ⟨ih.some.join (h _)⟩

theorem connected (hk : 0 < k) (x y : Site N) : Nonempty (Route k x y) := by
  let i := (y.1-x.1).val
  let j := (y.2-x.2).val
  have b : (x+i•east N)+j•north N = y := by
    ext <;> simp [i,j,east,north,nsmul_eq_mul]
  exact b ▸ (show Nonempty (Route k x (x+i•east N+j•north N)) from
    ⟨(along (eastStep hk) x i).some.join (along (northStep hk) _ j).some⟩)

end Route

end KSVacuum.Uneven.Slab.Elliptic
