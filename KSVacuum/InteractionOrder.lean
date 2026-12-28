import KSVacuum.LogThreshold

/-!
# The finite list and connected power counting in Appendix A

Each attached derivative and each Gaussian pair consumes two degrees in w.
There are m−1 tree attachments, and s further Gaussian pairs.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Local

variable {i j k m n r : ℕ} {p α C : ℝ}

def Listed (j k : ℕ) := 2 ≤ k ∧ 2*j+k ≤ 10

def rank (j k : ℕ) := 11*j+k

theorem Listed.orders (h : Listed j k) : j ≤ 4 ∧ k ≤ 10 := by unfold Listed at h; omega

theorem Listed.first (h : Listed j k) (q : (j,k) ≠ (0,2)) : 5 ≤ j + 2*k := by
  unfold Listed at h
  by_cases t : j = 0
  · have f : k ≠ 2 := fun w => q (by rw [t,w])
    omega
  omega

theorem Listed.earlier (h : Listed i r) (q : i < j ∨ i = j ∧ r < k) :
    rank i r < rank j k := by
  unfold rank
  obtain ⟨_,_⟩ := h.orders
  omega

structure Connected (m j : ℕ) where
  order : Fin m → ℕ
  degree : Fin m → ℕ
  pairs : ℕ
  vertices : 0 < m
  positive : ∀ a, 1 ≤ order a
  contracted : (∑ a, degree a) = 2 * (m-1+pairs)
  count : j = 1 + (∑ a, (order a-1)) + (m-1+pairs)

namespace Connected

variable (d : Connected m j)

theorem sum_orders : j = (∑ a, d.order a) + d.pairs := by
  have h : (∑ a, (d.order a-1)) + m = ∑ a, d.order a := by
    calc
      _ = ∑ a, ((d.order a-1)+1) := by rw [sum_add_distrib]; simp
      _ = _ := sum_congr rfl fun a _ => Nat.sub_add_cancel (d.positive a)
  have := d.vertices
  have := d.count
  omega

theorem attachments (a : Fin m) : d.order a + (m-1+d.pairs) ≤ j := by
  have q : d.order a - 1 ≤ ∑ b, (d.order b-1) :=
    single_le_sum (f := fun b => d.order b-1) (fun _ _ => Nat.zero_le _) (mem_univ a)
  have := d.positive a
  have := d.count
  omega

theorem same (a : Fin m) (h : d.order a = j) :
    m = 1 ∧ d.pairs = 0 ∧ ∀ b, d.degree b = 0 := by
  have := d.attachments a
  have := d.vertices
  refine ⟨by omega,by omega,fun b => ?_⟩
  have e : d.degree b ≤ ∑ i, d.degree i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ b)
  have := d.contracted
  omega

theorem derivatives (a : Fin m) {r : ℕ} (h : r ≤ k + d.degree a) :
    r ≤ k + 2*(j-d.order a) := by
  have := d.attachments a
  have e : d.degree a ≤ ∑ i, d.degree i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
  have := d.contracted
  omega

theorem closed (a : Fin m) (l : Listed j k) {r : ℕ} (h : r ≤ k + d.degree a) (q : 2 ≤ r) :
    Listed (d.order a) r ∧ rank (d.order a) r ≤ rank j k := by
  have := d.derivatives a h
  have := d.attachments a
  unfold Listed rank at *
  omega

theorem jacobian (a : Fin m) (l : Listed j k) {r : ℕ} (h : r ≤ k + d.degree a + 2) :
    r ≤ 10 := by
  have := d.attachments a
  have := d.positive a
  have e : d.degree a ≤ ∑ i, d.degree i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
  have := d.contracted
  unfold Listed at l
  omega

end Connected

end KSVacuum.Local
