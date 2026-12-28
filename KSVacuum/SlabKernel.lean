import KSVacuum.SlabGradient

/-!
# A uniform bound modulo fine gradients preserving the constraint

The comparison uses a genuine right inverse commuting with gradients.
It does not require spatial smoothness of the actual adjoint tent.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p' : f.Regular m N)

def constant (c : ℝ) := (2+18*liftCost)*30000*scale c

theorem constant_pos (hc : 0 < c) : 0 < constant c := by
  have := liftCost_pos
  have := scale_pos hc
  unfold constant
  positivity

include h p'

theorem admissible (D : ℂ) (T : Channels N) (v : CPlane N)
    (a : readout g f N m (T + gradient k D v) = 0) :
    ∃ w : CPlane N, complexify (average g f false false N m) w = 0 ∧
      T + gradient k D v - gradient k D w = T - extension g f m N (readout g f N m T) := by
  let M := complexify (average g f false false N m)
  let R := complexify (extend g f false false m N)
  let u := R (M v)
  have z : M u = M v := complex_inverse h.toRepeats p'.toRepeats false false _
  have d : readout g f N m T = -gradient 1 D (M v) := by
    rw [map_add,read_gradient h.toRepeats p'.toRepeats] at a
    exact eq_neg_of_add_eq_zero_left a
  have b : extension g f m N (readout g f N m T) = -gradient k D u := by
    rw [d,map_neg,write_gradient h.toRepeats p'.toRepeats]
  refine ⟨v-u,show M (v-u) = 0 by rw [map_sub,z,sub_self],?_⟩
  rw [b,show gradient k D (v-u) = gradient k D v - gradient k D u from
    map_sub (grad k D N) v u]
  abel

theorem kernel_distance (hc : 0 < c) (ht : t ∈ Set.Icc (-1:ℝ) 1) (D : ℂ)
    (Y : Channels N) (a : readout g f N m Y = 0) :
    ∃ w : CPlane N, complexify (average g f false false N m) w = 0 ∧
      volume (Y - gradient k D w) ≤ constant c * volume (factor k D c t N Y) := by
  obtain ⟨v,T,e,b⟩ := transverse_control h p' hc ht D Y a
  rw [e] at a
  obtain ⟨w,r,s⟩ := admissible h p' D T v a
  refine ⟨w,r,?_⟩
  rw [show Y - gradient k D w = T - extension g f m N (readout g f N m T) by rw [e,s]]
  apply (volume_sub _ _).trans
  have q : 0 ≤ 2+18*liftCost := by have := liftCost_pos; positivity
  unfold constant
  linarith only [read_write h p' T,mul_le_mul_of_nonneg_left b q]

end KSVacuum.Uneven.Slab
