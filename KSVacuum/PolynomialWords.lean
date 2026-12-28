import KSVacuum.CoordinateEnergy

/-!
# Polynomial words and the per-link degree filtration

A word records the link and an arbitrary real linear coefficient on
quaternion space at each occurrence. Its order is irrelevant for the
function it represents. Keeping the list simplifies inductions.
-/

noncomputable section
open Finset
open scoped Quaternion
namespace KSVacuum.Physical.Test
open Haar

abbrev Letter (N : ℕ) := Edge N × ℍ
abbrev Word (N : ℕ) := List (Letter N)

variable {N : ℕ} (p q : Letter N) (w : Word N) (e : Edge N)

def atom := coord p.1 p.2

def word : Word N → Functions N
  | [] => 1
  | p :: w => atom p * word w

def degree : Word N → Edge N → ℕ
  | [], _ => 0
  | p :: w, e => (if p.1 = e then 1 else 0) + degree w e

def Fits (w : Word N) (n : ℕ) : Prop := ∀ e, degree w e ≤ n

def weight (n : ℕ) : ℝ := (n:ℝ)*((n:ℝ)+2)/4

def value : ℝ := ∑ e, weight (degree w e)

theorem degree_mono : degree w ≤ degree (p::w) :=
  fun e => by simp only [degree]; exact Nat.le_add_left _ _

theorem degree_swap : degree (p::q::w) = degree (q::p::w) := by
  funext e
  simp only [degree]
  omega

theorem degree_append (v : Word N) : degree (w++v) e = degree w e + degree v e := by
  induction w with
  | nil => simp [degree]
  | cons p w ih => simp [degree,ih,add_assoc]

theorem word_append (v : Word N) : word (w++v) = word w * word v := by
  induction w with
  | nil => simp [word]
  | cons p w ih => simp [word,ih,mul_assoc]

theorem length_eq : w.length = ∑ e, degree w e := by
  induction w with
  | nil => simp [degree]
  | cons p w ih =>
    simp only [List.length_cons,degree,sum_add_distrib,ih]
    simp [add_comm]

theorem value_cons : value (p::w) = value w + 3/4 + (degree w p.1:ℝ)/2 := by
  have e (a : Edge N) : weight (degree (p::w) a) = weight (degree w a) +
      if p.1 = a then 3/4 + (degree w p.1:ℝ)/2 else 0 := by
    by_cases h : p.1 = a
    · subst a
      simp [weight,degree]
      ring
    simp [degree,h]
  unfold value
  simp_rw [e]
  rw [sum_add_distrib]
  simp [add_assoc]

theorem word_smooth (hn : 0 < N) (w : Word N) : Smooth hn (word w) := by
  induction w with
  | nil => exact smooth_one hn
  | cons p w ih => exact (coord_smooth hn _ _).mul ih

def lower (w : Word N) : Submodule ℂ (Functions N) :=
  Submodule.span ℂ {f | ∃ v : Word N, f = word v ∧ degree v ≤ degree w ∧ v.length < w.length}

theorem lower_word : word w ∈ lower (p::q::w) :=
  Submodule.subset_span ⟨w,rfl,(degree_mono q w).trans (degree_mono p _),by simp⟩

theorem lower_mul {f : Functions N} (h : f ∈ lower w) :
    atom p * f ∈ lower (p::w) := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v,rfl,hv,hl⟩ := hy
    apply Submodule.subset_span
    refine ⟨p::v,rfl,fun e => ?_,by simpa using hl⟩
    rw [degree,degree]
    exact Nat.add_le_add_left (hv e) _
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha

theorem lower_swap : lower (p::q::w) = lower (q::p::w) := by
  simp only [lower,degree_swap p q w,List.length_cons]

end KSVacuum.Physical.Test
