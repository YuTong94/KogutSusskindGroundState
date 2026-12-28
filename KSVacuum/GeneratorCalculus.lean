import KSVacuum.OrbitCalculus

/-!
# Product rules and the strong Casimir on continuous test functions

Differentiability here is uniform in the configuration. It implies the
strong L² differentiability used in the energy definition.
-/

noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace
namespace KSVacuum.Physical
open Haar
namespace Test

variable {N : ℕ} {hn : 0 < N} {i : Generator N} {f g : Functions N}

def D (hn : 0 < N) (i : Generator N) (f : Functions N) :=
  deriv (translate hn i f) 0

def Reg (hn : 0 < N) (i : Generator N) (f : Functions N) :=
  DifferentiableAt ℝ (translate hn i f) 0

theorem Reg.deriv (h : Reg hn i f) :
    HasDerivAt (translate hn i f) (D hn i f) 0 := h.hasDerivAt

theorem Reg.mul (a : Reg hn i f) (b : Reg hn i g) : Reg hn i (f*g) := by
  have e : translate hn i (f*g) = translate hn i f * translate hn i g := rfl
  unfold Reg
  rw [e]
  exact DifferentiableAt.mul a b

theorem Reg.add (a : Reg hn i f) (b : Reg hn i g) : Reg hn i (f+g) := by
  have e : translate hn i (f+g) = translate hn i f + translate hn i g := rfl
  unfold Reg
  rw [e]
  exact DifferentiableAt.add a b

theorem D_mul (a : Reg hn i f) (b : Reg hn i g) :
    D hn i (f*g) = D hn i f*g + f*D hn i g := by
  have e := a.deriv.mul b.deriv
  rw [translate_zero,translate_zero] at e
  exact e.deriv

theorem D_add (a : Reg hn i f) (b : Reg hn i g) :
    D hn i (f+g) = D hn i f + D hn i g := (a.deriv.add b.deriv).deriv

structure Smooth (hn : 0 < N) (f : Functions N) : Prop where
  first : ∀ i, Reg hn i f
  second : ∀ i, Reg hn i (D hn i f)

theorem Smooth.mul (a : Smooth hn f) (b : Smooth hn g) : Smooth hn (f*g) := by
  refine ⟨fun i => (a.first i).mul (b.first i),?_⟩
  intro i
  rw [D_mul (a.first i) (b.first i)]
  exact ((a.second i).mul (b.first i)).add ((a.first i).mul (b.second i))

theorem D_sq_mul (a : Smooth hn f) (b : Smooth hn g) (i : Generator N) :
    D hn i (D hn i (f*g)) =
      D hn i (D hn i f)*g + f*D hn i (D hn i g) + 2*(D hn i f*D hn i g) := by
  rw [D_mul (a.first i) (b.first i),D_add ((a.second i).mul (b.first i))
    ((a.first i).mul (b.second i)),D_mul (a.second i) (b.first i),D_mul (a.first i) (b.second i)]
  ring

def laplace (hn : 0 < N) (f : Functions N) := -∑ i, D hn i (D hn i f)

def cross (hn : 0 < N) (f g : Functions N) := ∑ i, D hn i f * D hn i g

theorem laplace_mul (a : Smooth hn f) (b : Smooth hn g) :
    laplace hn (f*g) = laplace hn f * g + f * laplace hn g - 2*cross hn f g := by
  unfold laplace cross
  simp_rw [D_sq_mul a b]
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum,← mul_sum]
  ring

theorem cross_mul (hn : 0 < N) (f : Functions N) (a : Smooth hn g) {k : Functions N}
    (b : Smooth hn k) : cross hn f (g*k) = cross hn f g * k + g * cross hn f k := by
  unfold cross
  rw [sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [D_mul (a.first i) (b.first i)]
  ring

theorem Smooth.sobolev (a : Smooth hn f) : wave N f ∈ Physical.sobolev hn :=
  fun i => (wave_derivative hn i (a.first i).deriv).differentiableAt

theorem Smooth.pair {j : Sector} (a : Smooth hn f) (v : States hn j) :
    ∑ i, ⟪partialD hn j i v,wave N (D hn i f)⟫_ℂ =
      ⟪v.val,wave N (laplace hn f)⟫_ℂ := by
  rw [laplace,map_neg,map_sum,inner_neg_right,inner_sum,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => skew_derivative hn i (smooth v i).hasDerivAt
    (wave_derivative hn i (a.second i).deriv)

@[simp] theorem translate_one (hn : 0 < N) (i : Generator N) :
    translate hn i 1 = fun _ => 1 := rfl

@[simp] theorem translate_const_zero (hn : 0 < N) (i : Generator N) :
    translate hn i 0 = fun _ => 0 := rfl

theorem smooth_one (hn : 0 < N) : Smooth hn 1 := by
  have h : ∀ i, D hn i 1 = 0 := fun _ => by simp [D]
  exact ⟨fun _ => by simp [Reg],fun i => by simp [h, Reg]⟩

@[simp] theorem D_one (hn : 0 < N) (i : Generator N) : D hn i 1 = 0 := by simp [D]

@[simp] theorem laplace_one (hn : 0 < N) : laplace hn 1 = 0 := by
  have h (i : Generator N) : D hn i 0 = 0 := by simp [D]
  simp [laplace,h]

@[simp] theorem cross_one (hn : 0 < N) (f : Functions N) : cross hn f 1 = 0 := by
  simp [cross]

end Test
end KSVacuum.Physical
