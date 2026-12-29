import KSVacuum.RootedJetSuccessor

/-!
# Folding one-dimensional sums over all copies of a periodic axis
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Linearized.Span

open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid PeriodicGrid.Forms
open Mesh
variable {m N a r : ℕ} [NeZero m] [NeZero N] [NeZero a] {g : AxisMap r}

private theorem range_group (m a : ℕ) (f : ℤ → ℝ) :
    ∑ j ∈ range (m*a), f j =
      ∑ p ∈ range a, ∑ j ∈ range m, f (j+(m:ℤ)*p) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    simp only [Nat.cast_add,Nat.cast_mul,add_comm ((m:ℤ)*a)]

theorem group_copies (f : ℤ → ℝ) :
    ∑ j : ZMod (m*a), f j.val =
      ∑ j : ZMod m, ∑ p : ZMod a, f (j.val+(m:ℤ)*p.val) := by
  rw [zsum,range_group,sum_comm (s := (univ : Finset (ZMod m)))]
  rw [zsum (N := a) (fun p => ∑ j : ZMod m, f (j.val+(m:ℤ)*p))]
  exact sum_congr rfl fun p _ => (zsum (N := m) (fun j => f (j+(m:ℤ)*p))).symm

def sheets (N a : ℕ) [NeZero a] (u : ZMod (N*a) → ℝ) (i : ℤ) :=
  ∑ p : ZMod a, cycle u (i+(N:ℤ)*p.val)

omit [NeZero N] in
theorem sheets_period (u : ZMod (N*a) → ℝ) :
    Function.Periodic (sheets N a u) (N:ℤ) := by
  intro i
  let f (p : ℕ) := cycle u (i+(N:ℤ)*p)
  have last : f a = f 0 := by
    simpa only [f,Nat.cast_mul,Nat.cast_zero,mul_zero,add_zero] using cycle_period u i
  have q := (sum_range_succ' f a).symm.trans (sum_range_succ f a)
  rw [last] at q
  unfold sheets
  rw [zsum (N := a) (fun p => cycle u (i+N+(N:ℤ)*p)),
    zsum (N := a) (fun p => cycle u (i+(N:ℤ)*p))]
  refine Eq.trans ?_ (add_right_cancel q)
  apply sum_congr rfl
  intro p _
  simp only [f,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  rw [add_right_comm,add_assoc]

def folded (N a : ℕ) [NeZero a] (u : ZMod (N*a) → ℝ) (i : ZMod N) :=
  sheets N a u i.val

theorem folded_cycle (u : ZMod (N*a) → ℝ) (i : ℤ) :
    cycle (folded N a u) i = sheets N a u i :=
  reduce_cycle (sheets_period u) i

theorem folded_sum (u : ZMod (N*a) → ℝ) :
    ∑ i, folded N a u i = ∑ i, u i := by
  simpa only [folded,sheets,cycle,Int.cast_natCast,ZMod.natCast_zmod_val] using
    (group_copies (m := N) (a := a) (cycle u)).symm

end KSVacuum.Haar.Forest.Rect.Linearized.Span
