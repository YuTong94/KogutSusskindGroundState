import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NthRewrite

/-!
# Projection identities for a relative adiabatic estimate

A denotes H with the ground energy subtracted. Its reduced inverse R
vanishes on the ground projection P. The commutator solution below is
already expressed using the bounded part V of H′. It needs only one
derivative of V.
-/

noncomputable section
namespace KSVacuum.Adiabatic

variable {B : Type*} [Ring B]

structure Reduced (A P R : B) : Prop where
  pp : P * P = P
  ap : A * P = 0
  pa : P * A = 0
  pr : P * R = 0
  rp : R * P = 0
  ar : A * R = 1 - P
  ra : R * A = 1 - P

def dProj (P R V : B) := -(R * V * P) - P * V * R

def Y (P R V : B) := P * V * R * R - R * R * V * P

namespace Reduced

variable {A P R : B} (h : Reduced A P R)
include h

theorem rar : R * A * R = R := by rw [h.ra,sub_mul,one_mul,h.pr,sub_zero]

theorem commutator (V : B) : A * Y P R V - Y P R V * A = dProj P R V := by
  rw [Y,dProj,mul_sub,sub_mul]
  have a : A * (P*V*R*R) = 0 := by simp only [← mul_assoc,h.ap,zero_mul]
  have b : A * (R*R*V*P) = R*V*P := by
    simp only [← mul_assoc,h.ar,sub_mul,h.pr,one_mul,sub_zero]
  have c : P*V*R*R*A = P*V*R := by
    rw [mul_assoc _ R A,h.ra,mul_sub,mul_one,mul_assoc _ R P,h.rp,mul_zero,sub_zero]
  have d : R*R*V*P*A = 0 := by rw [mul_assoc _ P A,h.pa,mul_zero]
  rw [a,b,c,d,zero_sub,sub_zero]

theorem projection_formula {D A' : B}
    (h₁ : D * P + P * D = D)
    (h₂ : A' * P + A * D = 0) (h₃ : D * A + P * A' = 0) :
    D = dProj P R A' := by
  have a := congrArg (R * ·) h₂
  have b := congrArg (· * R) h₃
  simp only [mul_add,← mul_assoc,h.ra,sub_mul,one_mul,mul_zero] at a
  simp only [add_mul,mul_assoc,h.ar,mul_sub,mul_one,zero_mul] at b
  have e : R*A'*P = -(D-P*D) := eq_neg_of_add_eq_zero_left a
  have f : P*A'*R = -(D-D*P) := by rw [mul_assoc]; exact eq_neg_of_add_eq_zero_right b
  rw [dProj,e,f]
  nth_rw 1 [show D = D+D - (D*P + P*D) by rw [h₁,add_sub_cancel_right]]
  abel

theorem inverse_formula {D F A' : B} (h₁ : A' * R + A * F = -D)
    (h₂ : D * R + P * F = 0) :
    F = -(R*A'*R) - R*D - D*R := by
  have a := congrArg (R * ·) h₁
  simp only [mul_add,← mul_assoc,h.ra,sub_mul,one_mul,mul_neg] at a
  rw [eq_neg_of_add_eq_zero_left h₂,sub_neg_eq_add]
  have k : F - P*F = -(R*D) - R*A'*R := eq_sub_of_add_eq' a
  nth_rw 1 [show F = (F-P*F)+P*F from (sub_add_cancel _ _).symm]
  rw [k]
  abel

end Reduced

end KSVacuum.Adiabatic
