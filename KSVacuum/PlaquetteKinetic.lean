import KSVacuum.PlaquetteWave

/-!
# Electric energy of the elementary trace

Only the twelve generators on the boundary contribute. Each is a
spin-1/2 orbit. No character expansion or spin decomposition is needed.
-/

noncomputable section
open Real MeasureTheory Finset
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical
open Haar

variable {N : ℕ} {hn : 0 < N} (hN : 2 ≤ N)

include hN in
theorem face_spin (i : Generator N) (h : edgeOf i ∈ boundary hn) :
    HalfSpin hn i (wave N (face hn)) := by
  apply half_wave
  intro t U
  change ((plaquette (field hn (shift hn i t U)) 0).re:ℂ) =
    cos (t/2) • ((plaquette (field hn U) 0).re:ℂ) +
    sin (t/2) • ((plaquette (field hn (shift hn i π U)) 0).re:ℂ)
  simp only [plaquette_word]
  have a := link_active hn i (edgeOf i) rfl t U
  rw [boundary,mem_insert,mem_insert,mem_insert,mem_singleton] at h
  rcases h with h|h|h|h
  all_goals
    rw [h] at a
    rw [a]
    have e : ∀ j : Edge N, edgeOf i ≠ j → ∀ r : ℝ, reprQ (shift hn i r U j) = reprQ (U j) :=
      fun j hj r => link_inactive hn i j hj r U
  · simp only [e (east hn) (by rw [h]; simp [south,east]),
      e (west hn) (by rw [h]; simp [south,west]),
      e (north hn) (by rw [h]; exact fun h => top_ne hn hN (congrArg Prod.fst h)) ]
    simp [add_mul,mul_add,Complex.real_smul]
  · simp only [e (south hn) (by rw [h]; simp [east,south]),
      e (west hn) (by rw [h]; exact fun h => right_ne hn hN (congrArg Prod.fst h.symm)),
      e (north hn) (by rw [h]; simp [east,north]) ]
    simp [add_mul,mul_add,Complex.real_smul]
  · simp only [e (south hn) (by rw [h]; simp [west,south]),
      e (east hn) (by rw [h]; exact fun h => right_ne hn hN (congrArg Prod.fst h)),
      e (north hn) (by rw [h]; simp [west,north]) ]
    simp [add_mul,mul_add,Complex.real_smul]
  · simp only [e (south hn) (by rw [h]; exact fun h => top_ne hn hN (congrArg Prod.fst h.symm)),
      e (east hn) (by rw [h]; simp [north,east]),
      e (west hn) (by rw [h]; simp [north,west]) ]
    simp [add_mul,mul_add,Complex.real_smul]


def loop (hn : 0 < N) (hN : 2 ≤ N) : States hn .physical :=
  ⟨wave N (face hn),by
    intro i
    by_cases h : edgeOf i ∈ boundary hn
    · exact (face_spin hN i h).derivative.differentiableAt
    · rw [face_stationary hn i h]
      exact differentiableAt_const _,face_fixed hn⟩

theorem loop_nonzero : loop hn hN ≠ 0 := by
  intro h
  exact face_nonzero hn (congrArg Subtype.val h)

theorem loop_orthogonal : ⟪constant hn,loop hn hN⟫_ℂ = 0 := by
  let i : Generator N := ((south hn).2,(south hn).1,0)
  exact (face_spin hN i (show edgeOf i ∈ boundary hn from mem_insert_self _ _)).orthogonal

theorem loop_derivative (i : Generator N) : ‖partialD hn .physical i (loop hn hN)‖^2 =
    if edgeOf i ∈ boundary hn then ‖loop hn hN‖^2/4 else 0 := by
  change ‖deriv (orbit hn i (wave N (face hn))) 0‖^2 = _
  split
  · exact (face_spin hN i ‹_›).variation
  · rw [face_stationary hn i ‹_›]
    simp

theorem loop_energy : casimir (loop hn hN) = 3*‖loop hn hN‖^2 := by
  unfold casimir
  simp_rw [loop_derivative hN]
  rw [← sum_filter,sum_const,edge_count,boundary_card hn hN,nsmul_eq_mul]
  push_cast
  ring

end KSVacuum.Physical
