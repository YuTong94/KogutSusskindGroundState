import KSVacuum.Candidate

/-!
# A successful candidate from the uncut pinned state to the uncut vacuum

The seed is any full-band vector close, up to phase, to the uncut
pinned vacuum. Normalizing the successful output costs a constant
factor in the error. Nothing about gauge invariance is required of the
individual implemented gates.
-/

noncomputable section
open Module
namespace KSVacuum.Simulation
open Physical Physical.Poly Physical.Ramp Quadrature
attribute [local instance] Physical.complete
set_option maxRecDepth 8000

variable {N m S : ℕ} {hm : 1 < m} {X e g : ℝ}

def tolerance (S : ℕ) := 1/(S:ℝ)^5

def loss (X g e : ℝ) (S : ℕ) :=
  totalLoss X S (e+tolerance S) (rampConstant X (g/2)/(S:ℝ)^10)

def success (s : Size N) (hm : 1 < m) (X : ℝ) (S : ℕ) (e p q : ℝ) :=
  ∀ {A B : HeatSpectrum}
    (d : Diagonal s.pos hm .physical (initial X S) 1 A)
    (v : Diagonal s.pos hm .physical X 0 B)
    (c : Candidate s.pos hm X S) {w : Register s.pos S},
    PhaseClose w.val (d.v 0).val e →
    p ≤ ‖c.run w‖^2 ∧ c.run w ≠ 0 ∧
      pureDistance (v.v 0).val (unitVector (c.run w)).val ≤ q

theorem success_mono {s : Size N} {a b p q : ℝ}
    (h : success s hm X S e a b) (hp : p ≤ a) (hq : b ≤ q) :
    success s hm X S e p q := by
  intro A B d v c w hw
  obtain ⟨r,k,t⟩ := h d v c hw
  exact ⟨hp.trans r,k,t.trans hq⟩

theorem candidate_accuracy (s : Size N) (hX : 0 < X) (p : PathBound hm X g)
    (hS : 2 ≤ S) (hN : N ≤ S) (hc : 34816*D X ≤ (S:ℝ)^4)
    (hJ : budget N (initial X S) + 3*X/2 ≤ threshold N (initial X S)
      (((twiceSpin S:ℕ):ℝ)/2) (compressionError g (tolerance S)))
    (l : loss X g e S < 1) :
    success s hm X S e (1-2*loss X g e S) (tolerance S+4*loss X g e S) := by
  intro A B d v c w hw
  have s' : 2 ≤ N := by have := s.four; omega
  have n := twiceSpin_pos hS
  have hd := two_dim s.pos s' .physical n
  have t : 1 ≤ (S:ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
  have ht := zero_lt_one.trans_le t
  have ht' : 0 < tolerance S := by unfold tolerance; positivity
  have hu : tolerance S ≤ 1 := div_le_self zero_le_one (one_le_pow₀ t)
  obtain ⟨ha,h⟩ := initial_range hX hS
  have hx := h.trans (half_le_self hX.le)
  have f := (physical_path s p n ha hx ht' hu hJ).scheduled hd hS hN
  have k := target_close (hd := hd) s' n ha le_rfl hx zero_le_one le_rfl
    p.positive ht' hJ d (p.first s ha hx)
  have j := target_close (hd := hd) s' n ha hx le_rfl le_rfl zero_le_one
    p.positive ht' hJ v (p.second s le_rfl zero_le_one)
  obtain ⟨pr,ne,close⟩ := c.accuracy hX hS hN hc f (seed_close d hw k) l
  refine ⟨pr,ne,(output_close v j (unitVector_unit ne) close).trans_eq ?_⟩
  unfold loss
  ring

end KSVacuum.Simulation
