import KSVacuum.WeakMaxwellPath
import KSVacuum.RectTreePeriodic

/-!
# Lifting finite link fields to the cover with a prescribed closing rotation
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}

def slotAt (u : Energy.Lattice) (i : Fin 3) : Index := (u.1,i,u.2)

def periodize (A : Edge N M T → ℍ) (e : Index) :=
  A (project N M T (origin e),e.2.1)

def restrictField (N M T : ℕ) (W : Index → ℍ) (e : Edge N M T) :=
  W (slotAt (root e.1) e.2)

def unfoldField (Ω : GroupQ) (A : Edge N M T → ℍ) (e : Index) :=
  turn (sheet T Ω e.1) (periodize A e)

/-- The two spatial directions remain periodic. Time acts by the prescribed
rotation raised to the signed winding number. -/
def Winding (N M T : ℕ) (Ω : GroupQ) (W : Index → ℍ) : Prop :=
  ∀ d : Energy.Lattice, ∀ e, W (Energy.offset (Energy.stride T N M d) e) =
    turn (Ω ^ d.1) (W e)

variable (A : Edge N M T → ℍ) (Ω : GroupQ) (W : Index → ℍ)

theorem turn_comp (g h : GroupQ) (q : ℍ) :
    turn (g*h) q = turn g (turn h q) := by
  change reprQ (g*h) * q * star (reprQ (g*h)) =
    reprQ g * (reprQ h * q * star (reprQ h)) * star (reprQ g)
  rw [map_mul,star_mul]
  simp only [mul_assoc]

theorem offset_origin (e : Index) (d : Energy.Lattice) :
    origin (Energy.offset d e) = origin e + d := rfl

theorem unwind_first : unfoldField 1 A = periodize A := by
  funext e
  rw [unfoldField,sheet,one_zpow,turn_one]

theorem periodize_shift (d : Energy.Lattice) (e : Index) :
    periodize A (Energy.offset (Energy.stride T N M d) e) = periodize A e := by
  rw [periodize,offset_origin,project_period]
  rfl

variable [NeZero T]

theorem sheet_period (t d : ℤ) :
    sheet T Ω (t + d*T) = (Ω ^ d) * sheet T Ω t := by
  have h : (T:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne T
  rw [sheet,sheet,Int.add_mul_ediv_right _ _ h,add_comm,zpow_add]

theorem winding : Winding N M T Ω (unfoldField Ω A) := by
  intro d e
  rw [unfoldField,periodize_shift,unfoldField]
  change turn (sheet T Ω (e.1+d.1*T)) _ = _
  rw [sheet_period,turn_comp]

variable [NeZero N] [NeZero M]

theorem restrict_unfold : restrictField N M T (unfoldField Ω A) = A := by
  funext e
  change turn (sheet T Ω (root e.1).1) (A (project N M T (root e.1),e.2)) = _
  have t := sheet_first (n := T) Ω ⟨e.1.2.2.val,ZMod.val_lt _⟩
  rw [show sheet T Ω (root e.1).1 = 1 from t,turn_one,root_projects]

theorem Winding.recover (w : Winding N M T Ω W) :
    unfoldField Ω (restrictField N M T W) = W := by
  funext e
  obtain ⟨d,s⟩ := chosen_root (N := N) (M := M) (T := T) (origin e)
  let x := project N M T (origin e)
  have r : (root x).1 + d.1*T = e.1 := congrArg Prod.fst s
  have j : Energy.offset (Energy.stride T N M d) (slotAt (root x) e.2.1) = e := by
    change ((root x + Energy.stride T N M d).1,e.2.1,(root x + Energy.stride T N M d).2) = e
    rw [show root x + Energy.stride T N M d = origin e from s]
    rfl
  change turn (sheet T Ω e.1) (W (slotAt (root x) e.2.1)) = W e
  have t : sheet T Ω (root x).1 = 1 :=
    sheet_first (n := T) Ω ⟨x.2.2.val,ZMod.val_lt _⟩
  rw [← r,sheet_period,t,mul_one,← w d,j]

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
