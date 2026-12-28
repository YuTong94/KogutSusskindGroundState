import KSVacuum.EndpointBits

/-!
# Applying endpoint truncation to the unrestricted Hamiltonian

Only the scalar gap bound is needed. The uncompressed minimizing
state and its energy are constructed by finite-volume diagonalization.
-/

noncomputable section
namespace KSVacuum.Physical.Poly

variable {N m n p c : ℕ} {hm : 1 < m} {g x ε : ℝ}

theorem endpoint_gap (hn : 0 < N) (hN : 2 ≤ N) (j : Sector) (hx : 0 < x)
    (hg : 0 < g) (hl : g ≤ Variational.gap (form hn hm j x 0))
    (hc : Offset x g c) (he : (1/2:ℝ)^p ≤ ε) (he' : ε ≤ 1)
    (hk : start N x + extra N p c ≤ n) :
    ∃ v : States hn j, ‖v‖ = 1 ∧ form hn hm j x 0 v = Variational.first (form hn hm j x 0) ∧
      EndpointResult hm x (Variational.first (form hn hm j x 0)) g ε v n := by
  obtain ⟨S,⟨d⟩⟩ := diagonal_exists hn hN hm j hx (le_refl 0)
  obtain ⟨a,_,b⟩ := Variational.spectrum d
  rw [a]
  rw [b] at hl
  exact ⟨d.discrete.ground,d.discrete.unit,d.discrete.ground_energy,
    logarithmic_cutoff (h := d.discrete) hN hx rfl hg hl hc he he' hk⟩

end KSVacuum.Physical.Poly
