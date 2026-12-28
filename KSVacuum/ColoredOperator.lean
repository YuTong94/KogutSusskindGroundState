import KSVacuum.ColorBasis

/-!
# Decomposition of the real periodized Hessian into twisted scalar channels
-/

noncomputable section
open Finset Matrix
namespace KSVacuum.CircleLog
open Uneven.Slab _root_.Unitary
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {T : ℕ} {α M a b r : ℝ}

variable {O : Rotation J} {U : unitary (Square J)} {θ : J → ℝ} {z : ℤ → ℝ}
abbrev Kernel (I : Type) := ℤ → Matrix I I ℝ
def complexKernel (H : Kernel I) (n : ℤ) := cx (H n)
variable {H : Kernel I}

def spatial (T : ℕ) (O : Rotation J) (H : Kernel I) :
    Matrix (Space I T × J) (Space I T × J) ℝ :=
  Matrix.of fun i j => colors T O (fun m => H m i.1.1 j.1.1)
    ((i.1.2.val:ℤ)-j.1.2.val) i.2 j.2

def channels (T : ℕ) (θ : J → ℝ) (H : Kernel I) :=
  blockDiagonal (fun j => twisted T (θ j/T) (complexKernel H))

theorem BasisOf.diagonalize (h : BasisOf O U θ) (ht : 0 < T) (ha : 0 ≤ α)
    (l : Localized α M (complexKernel H)) :
    cx (spatial T O H) = frame (Space I T) U.val * channels T θ H *
      (frame (Space I T) U.val)ᴴ := by
  have e : cx (spatial T O H) * frame (Space I T) U.val =
      frame (Space I T) U.val * channels T θ H := by
    ext i j
    rw [right_frame,left_frame,eq_comm,sum_eq_single j.2,eq_comm]
    · simp only [cx_apply,spatial,channels,blockDiagonal_apply,Matrix.of_apply,↓reduceIte]
      exact h.series ht ha (z:=fun m => H m i.1.1 j.1.1) (l.entry _ _) _ _ _
    · intro k _ q
      simp [channels,blockDiagonal_apply,q]
    simp
  rw [← e,Matrix.mul_assoc,← star_eq_conjTranspose,(frame_unitary _ U).2,mul_one]

theorem BasisOf.determinant (h : BasisOf O U θ) (ht : 0 < T) (ha : 0 ≤ α)
    (l : Localized α M (complexKernel H)) :
    ((spatial T O H).det:ℂ) = ∏ j, (twisted T (θ j/T) (complexKernel H)).det := by
  change Complex.ofRealHom _ = _
  rw [RingHom.map_det]
  change (cx (spatial T O H)).det = _
  rw [h.diagonalize ht ha l,det_mul,det_mul,mul_right_comm,← det_mul,
    ← star_eq_conjTranspose,(frame_unitary _ U).2,det_one,one_mul,channels,det_blockDiagonal]

theorem BasisOf.logdet (h : BasisOf O U θ) (ht : 0 < T)
    (l : Fiber α M a b (complexKernel H)) :
    Real.log |(spatial T O H).det| =
      ∑ j, Real.log ‖(twisted T (θ j/T) (complexKernel H)).det‖ := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,h.determinant ht l.decay.le l.localize,
    norm_prod,Real.log_prod (fun _ _ => norm_ne_zero_iff.mpr (l.nonzero ht _))]

end KSVacuum.CircleLog
