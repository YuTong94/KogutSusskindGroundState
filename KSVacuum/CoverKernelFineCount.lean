import KSVacuum.CoverKernelFineSpatial
import KSVacuum.CoverKernelRunChoose

/-!
# The pitch and count of every selected manuscript plane
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open Mesh Mesh.RunPlan
variable {N K M m j i q n : ℕ} (hm : 1 < m)

theorem read_later (room : 32*m ≤ N) (g : KSVacuum.Grid M K)
    (h : i < Plan.levels m N) (x : M = 32*m^(i+1)) (y : K = 32*m^i) (U : Links) :
    (Plan.manuscript m hm N).2.atSize U K =
      g.block Profile.exactRule ((Plan.manuscript m hm N).2.atSize U M) := by
  subst M K
  have t := count_lt hm room
  let s : KSVacuum.Grid N (32*m^Plan.levels m N) := ⟨by positivity,t.le⟩
  let r := Plan.regular m hm (Plan.levels m N)
  have a := (strict_count hm h).trans t
  have b := (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right (by omega : 0 < m)
    (show i+1 ≤ Plan.levels m N from h))).trans_lt t
  rw [Plan.manuscript,dite_eq_left room]
  change (Plan.step s r).atSize U _ = g.block _ ((Plan.step s r).atSize U _)
  rw [Plan.atSize,ite_eq_right a.ne,Plan.atSize,ite_eq_right b.ne]
  exact read_regular hm h g _

theorem factor_label (room : 32*m ≤ N)
    (h : K ∈ (Plan.manuscript m hm N).2.inputs) (d : K ≠ N) :
    ∃ i < Plan.levels m N, K = 32*m^(Plan.levels m N-i) ∧
      (Plan.manuscript m hm N).2.factor K = firstPitch m N * m^i := by
  let J := Plan.levels m N
  let g : KSVacuum.Grid N (32*m^J) := ⟨by positivity,(count_lt hm room).le⟩
  rw [Plan.manuscript,dite_eq_left room] at h ⊢
  change K ∈ (Plan.step g (Plan.regular m hm J)).inputs at h
  rw [Plan.inputs,Finset.mem_insert] at h
  obtain ⟨i,hi,ei,f⟩ := regular_label (h.resolve_left d)
  refine ⟨i,hi,ei,?_⟩
  change (Plan.step g (Plan.regular m hm J)).factor K = _
  rw [Plan.factor,ite_eq_right d,f]
  rfl

/-- The run stops at the specified spatial count after the given
number of exact further subdivisions. -/
structure Schedule (N q m n j : ℕ) : Prop where
  large : 1 < m
  room : 32*m ≤ N
  pitch : n = firstPitch m N
  depth : j < Plan.levels m N
  count : q*m^j = 32*m^Plan.levels m N

theorem schedule (room : 32*m ≤ N) (h : q ∈ (Plan.manuscript m hm N).2.inputs)
    (d : q < N) (e : (Plan.manuscript m hm N).2.factor q = firstPitch m N * m^j) :
    Schedule N q m (firstPitch m N) j := by
  obtain ⟨i,hi,a,b⟩ := factor_label hm room h d.ne
  have pos : 0 < firstPitch m N := lt_of_lt_of_le (by omega : 0 < m)
    (Plan.first_pitch m hm room).1
  have r := Nat.eq_of_mul_eq_mul_left pos (b.symm.trans e)
  have u : i = j := by
    rcases lt_trichotomy i j with t|t|t
    · exact ((Nat.pow_lt_pow_right hm t).ne r).elim
    · exact t
    exact ((Nat.pow_lt_pow_right hm t).ne r.symm).elim
  subst j
  exact ⟨hm,room,rfl,hi,by rw [a,mul_assoc,← pow_add,Nat.sub_add_cancel hi.le]⟩

end KSVacuum.Haar.Forest.Rect.Slices
