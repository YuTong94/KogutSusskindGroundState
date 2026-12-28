import KSVacuum.UnitaryPhases

/-!
# Simultaneous diagonalization of every image of a real orthogonal twist
-/

noncomputable section
open Finset Matrix
namespace KSVacuum.CircleLog
open Uneven.Slab _root_.Unitary
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {T : ℕ} {α M a b r : ℝ}

abbrev Rotation (J : Type) [Fintype J] [DecidableEq J] := unitary (Matrix J J ℝ)

def cx : Matrix J J ℝ →+* Square J := Complex.ofRealHom.mapMatrix

theorem cx_apply (A : Matrix J J ℝ) (i j : J) : cx A i j = (A i j:ℂ) := rfl

theorem cx_star (A : Matrix J J ℝ) : cx (star A) = star (cx A) := by
  ext i j
  simp [star_eq_conjTranspose,cx_apply]

def complexRotation (O : Rotation J) : unitary (Square J) :=
  ⟨cx O.val,by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [← cx_star,← map_mul,O.property.2,map_one]⟩

def modes (θ : J → ℝ) (m : ℤ) : Square J := diagonal (fun j => character m (θ j))

theorem modes_add (θ : J → ℝ) (m n : ℤ) : modes θ m * modes θ n = modes θ (m+n) := by
  rw [modes,modes,modes,diagonal_mul_diagonal]
  simp [char_mul]

omit [Fintype J] in
theorem modes_zero (θ : J → ℝ) : modes θ 0 = 1 := by simp [modes,character,wave]

theorem oriented (O : Rotation J) :
    ∃ (U : unitary (Square J)) (θ : J → ℝ), ∀ m : ℤ,
      cx (O^m).val * U.val = U.val * modes θ m := by
  obtain ⟨U,θ,h⟩ := phases (complexRotation O)
  have q : cx O.val * U.val = U.val * modes θ 1 := by
    change cx O.val = _ at h
    rw [h,Matrix.mul_assoc,coe_star_mul_self,mul_one]
    simp [modes,character]
  have step (m : ℤ) : cx (O^(m+1)).val * U.val = U.val * modes θ (m+1) ↔
      cx (O^m).val * U.val = U.val * modes θ m := by
    rw [_root_.zpow_add, _root_.zpow_one]
    change cx ((O^m).val * O.val) * U.val = _ ↔ _
    rw [map_mul,Matrix.mul_assoc,q,← Matrix.mul_assoc,← modes_add,← Matrix.mul_assoc]
    constructor
    · intro e
      have t := congrArg (fun B => B * modes θ (-1)) e
      rw [Matrix.mul_assoc _ (modes θ 1),Matrix.mul_assoc _ (modes θ 1),
        modes_add,add_neg_cancel,modes_zero,mul_one,mul_one] at t
      exact t
    intro e
    rw [e]
  refine ⟨U,θ,fun m => ?_⟩
  induction m using Int.induction_on with
  | zero => rw [zpow_zero]; change cx 1 * _ = _; rw [map_one,modes_zero,one_mul,mul_one]
  | succ n ih => exact (step _).mpr ih
  | pred n ih => exact (step _).mp (by simpa using ih)

end KSVacuum.CircleLog
