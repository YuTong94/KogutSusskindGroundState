import KSVacuum.GraphDescent

/-!
# Constant and first harmonics in the temporal angle
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p' : f.Regular m N)

open scoped InnerProductSpace
open LinearMap

variable {D : ℂ} {B : ℝ} (a : Parameters D c t B)

variable {D' : ℂ} {t' : ℝ} (a' : Parameters D' c t' B) {τ σ : ℝ}

variable {r s : ℝ → ℂ}

def wave (τ : ℝ) := Complex.exp ((τ:ℂ)*Complex.I)

theorem wave_norm (τ : ℝ) : ‖wave τ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem wave_unit (τ : ℝ) : conj (wave τ) * wave τ = 1 := by
  rw [Complex.conj_mul',wave_norm,Complex.ofReal_one,one_pow]

theorem wave_cos (τ : ℝ) : (cos τ : ℂ) = (wave τ + conj (wave τ))/2 := by
  rw [wave,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    map_add,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.conj_ofReal]
  ring

def Harmonic (r : ℝ → ℂ) : Prop :=
  ∃ x y z : ℂ, ∀ τ, r τ = x + wave τ * y + conj (wave τ) * z

namespace Harmonic

theorem constant (b : ℂ) : Harmonic (fun _ => b) := ⟨b,0,0,by simp⟩

theorem add (a : Harmonic r) (b : Harmonic s) : Harmonic (fun τ => r τ + s τ) := by
  obtain ⟨x,y,z,e⟩ := a
  obtain ⟨u,v,w,d⟩ := b
  exact ⟨x+u,y+v,z+w,fun τ => by simp only [e,d]; ring⟩

theorem scale (a : Harmonic r) (b : ℂ) : Harmonic (fun τ => b*r τ) := by
  obtain ⟨x,y,z,e⟩ := a
  exact ⟨b*x,b*y,b*z,fun τ => by simp only [e]; ring⟩

theorem sum {α : Type} [Fintype α] (f : ℝ → α → ℂ) (e : ∀ i, Harmonic fun τ => f τ i) :
    Harmonic (fun τ => ∑ i, f τ i) := by
  unfold Harmonic at e
  choose x y z h using e
  refine ⟨∑ i, x i, ∑ i, y i, ∑ i, z i,?_⟩
  intro τ
  simp only [h,sum_add_distrib,← mul_sum]

theorem affine (x y : ℂ) :
    Harmonic (fun τ => x + (cos τ : ℂ)*y) :=
  ⟨x,y/2,y/2,fun τ => by simp only [wave_cos]; ring⟩

theorem cross (x y z w : ℂ) :
    Harmonic (fun τ => conj (x + wave τ * y) * (z + wave τ * w)) := by
  refine ⟨conj x * z + conj y * w,conj x * w,conj y * z,?_⟩
  intro τ
  simp only [map_add,map_mul]
  linear_combination (conj y * w) * wave_unit τ

theorem inner_back {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y z w : E) :
    Harmonic (fun τ => ⟪x + conj (wave τ) • y,z + conj (wave τ) • w⟫_ℂ) := by
  refine ⟨⟪x,z⟫_ℂ + ⟪y,w⟫_ℂ,⟪y,z⟫_ℂ,⟪x,w⟫_ℂ,?_⟩
  intro τ
  simp only [inner_add_right,inner_add_left,inner_smul_right,inner_smul_left,starRingEnd_self_apply]
  linear_combination ⟪y,w⟫_ℂ * wave_unit τ

end Harmonic
end KSVacuum.Uneven.Slab
