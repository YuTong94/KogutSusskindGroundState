import KSVacuum.EllipticCoverEnergyMinimum

/-!
# The operator series recover the exact cover kernels pointwise
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p < ∞)]
  {a c : ℝ} {u v : Signal G p} {e : Frame G}

abbrev Lattice := ℤ × ℤ × ℤ

def axes : Frame Lattice := ⟨(0,1,0),(0,0,1),(1,0,0)⟩

def image (P : G →+ H) (e : Frame G) : Frame H := ⟨P e.x,P e.y,P e.time⟩

def flat (X : VectorField Lattice p) : Coeff := fun z => X z.2.1 (z.1,z.2.2)

def inflate (P : Lattice →+ G) (Y : VectorField G p) : Coeff :=
  fun z => Y z.2.1 (P (z.1,z.2.2))

variable (P : Lattice →+ G)

def slice (u : Signal G p) (t : ℤ) : PlaneC := fun x y => u (P (t,x,y))

theorem slice_bound (u : Signal G p) (t : ℤ) : Bounded (slice P u t) ‖u‖ :=
  fun x y => lp.norm_apply_le_norm (ENNReal.toReal_pos_iff.mp (expo p)).1.ne' u (P (t,x,y))

theorem hop_slice (u : Signal G p) (t : ℤ) :
    slice P (hop (image P axes) u) t = Walk.step (slice P u t) := by
  funext x y
  simp [hop_apply,Walk.step,image,axes,slice,← map_neg,← map_add,move_at,sub_eq_add_neg,mul_add]

theorem power_slice (u : Signal G p) (t : ℤ) (n : ℕ) :
    slice P (hops (image P axes) n u) t = Walk.iter n (slice P u t) := by
  induction n with
  | zero => rw [hops_zero,Walk.iter]
  | succ n ih => rw [hops_succ,hop_slice,ih,Walk.iter]

theorem invMass_slice (k : ℕ) (ha : 0 < a) (u : Signal G p) (t : ℤ) :
    slice P (invMass (image P axes) k a u) t = Walk.resolvent k a (slice P u t) := by
  funext x y
  symm
  apply HasSum.tsum_eq
  let E := lp.evalCLM ℂ (fun _ : G => ℂ) p (P (t,x,y))
  refine (E.hasSum (invMass_sum (image P axes) k ha u)).congr_fun fun n => ?_
  rw [map_smul,Walk.term,← power_slice P]
  rfl

theorem lift_slice (k : ℕ) (hc : 0 < c) {A : ℕ → ℝ} (h : ∀ n, |A n| ≤ 2)
    (u : Signal G p) (t : ℤ) :
    slice P (lift (image P axes) k c A u) t = Spectrum.apply k c A (slice P u t) := by
  funext x y
  symm
  apply HasSum.tsum_eq
  let E := lp.evalCLM ℂ (fun _ : G => ℂ) p (P (t,x,y))
  refine (E.hasSum (lift_sum (image P axes) k hc h u)).congr_fun fun n => ?_
  rw [map_smul,Spectrum.term,← invMass_slice P k (Slab.mass_pos hc n)]
  rfl

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
