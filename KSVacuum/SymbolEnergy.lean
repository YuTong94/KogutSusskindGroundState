import KSVacuum.FormCommutator

/-!
# The double commutator in the actual energy basis
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion

variable {N m : ℕ} (p : Problem N m)
open Scalar
namespace Problem
variable (s : Symbol p.pos)

def entries (f : Scalar N) : Entries :=
  fun i j => (⟪(p.vector i).val,action f (p.vector j).val⟫_ℂ).re

def energyEntries : Entries :=
  fun i j => (pair p.hm p.x p.u (s.apply (p.vector i)) (s.apply (p.vector j))).re

theorem entries_symm (f : Scalar N) (i j : ℕ) : p.entries f i j = p.entries f j i := by
  rw [entries,entries,← Scalar.symm,← inner_conj_symm,Complex.conj_re]

theorem square_entries (i j : ℕ) :
    p.entries (s.f^2) i j = (⟪s.apply (p.vector i),s.apply (p.vector j)⟫_ℂ).re := by
  rw [entries,sq,action_mul,← Scalar.symm]
  rfl

theorem norm_product :
    Product (p.entries s.f) (fun _ => 1) (p.entries (s.f^2)) := by
  constructor
  intro i j
  rw [p.square_entries]
  apply (p.mixed_norm (s.real (p.real_vector i)) (s.real (p.real_vector j))).congr_fun
  intro k
  rw [p.entries_symm s.f i k]
  rfl

theorem energy_product :
    Product (p.entries s.f) p.level (p.energyEntries s) := by
  constructor
  intro i j
  apply (p.mixed_form (s.real (p.real_vector i)) (s.real (p.real_vector j))).congr_fun
  intro k
  rw [p.entries_symm s.f i k]
  rfl

theorem double_entries (i j : ℕ) :
    2 * p.energyEntries s i j = (p.level i+p.level j)*p.entries (s.f^2) i j +
      p.x * p.entries s.gradient i j := by
  have h := congrArg Complex.re (s.double_form (p.vector i) (p.vector j) p.hm p.x p.u)
  rw [p.eigen,← pair_flip _ _ _ (s.apply (s.apply (p.vector j))),p.eigen,
    ← inner_conj_symm (s.apply (s.apply (p.vector i))) (p.vector j),
    ← inner_conj_symm (s.apply (s.apply (p.vector j))) (p.vector i)] at h
  simp only [Complex.add_re,Complex.re_ofReal_mul,Complex.conj_re,two_mul] at h
  have eq (a b : ℕ) :
      (⟪p.vector a,s.apply (s.apply (p.vector b))⟫_ℂ).re = p.entries (s.f^2) a b := by
    rw [entries,sq,action_mul]
    rfl
  rw [eq,eq,p.entries_symm _ j i] at h
  unfold energyEntries
  unfold entries at *
  linarith

theorem bracket_entries :
    bracket p.level (p.entries (s.f^2)) (p.energyEntries s) =
      fun i j => -(p.x/2)*p.entries s.gradient i j := by
  funext i j
  unfold bracket
  linarith only [p.double_entries s i j]

end Problem
end KSVacuum.Physical
