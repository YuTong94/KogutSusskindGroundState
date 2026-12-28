import KSVacuum.Cycle
import KSVacuum.StepEnergy

/-!
# The square-torus Hodge identity

The Euclidean orthogonal complement of all vertex gradients is
characterized by vanishing backward divergence. On that space the full
first-difference energy equals the face-circulation energy.
-/

noncomputable section
namespace KSVacuum
open Axis

namespace Hodge
variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def fwd (i : Axis) (f : Site → E) (v : Site) := f (move v i 1) - f v
def back (i : Axis) (f : Site → E) (v : Site) := f v - f (move v i (-1))

def component (A : Cochain E) (i : Axis) (v : Site) := A v i

def curl (A : Cochain E) (v : Site) :=
  fwd x (component A y) v - fwd y (component A x) v

def divergence (A : Cochain E) (v : Site) :=
  back x (component A x) v + back y (component A y) v

def mass (N : ℕ) (f : Site → E) := siteSum N (fun v => ‖f v‖^2)

def pairing (N : ℕ) (f g : Site → E) := siteSum N (fun v => inner ℝ (f v) (g v))

def gradientEnergy (N : ℕ) (f : Site → E) :=
  mass N (fwd x f) + mass N (fwd y f)

def totalMass (N : ℕ) (A : Cochain E) :=
  mass N (component A x) + mass N (component A y)

def Orthogonal (N : ℕ) (A : Cochain E) : Prop :=
  ∀ φ : Site → E, Periodic N φ →
    pairing N (component (Linear.gradient φ) x) (component A x) +
    pairing N (component (Linear.gradient φ) y) (component A y) = 0

variable {f g : Site → E} {A : Cochain E}

omit [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
theorem periodic_component (h : Periodic N A) (i : Axis) :
    Periodic N (component A i) := fun v j => congrFun (h v j) i

omit [InnerProductSpace ℝ E] in
theorem periodic_fwd (h : Periodic N f) (i : Axis) : Periodic N (fwd i f) := by
  intro v j
  rw [fwd, fwd, move_swap v j i, h, h]

omit [InnerProductSpace ℝ E] in
theorem periodic_back (h : Periodic N f) (i : Axis) : Periodic N (back i f) := by
  intro v j
  rw [back, back, move_swap v j i, h, h]

omit [InnerProductSpace ℝ E] in
theorem periodic_divergence (h : Periodic N A) : Periodic N (divergence A) := by
  intro v i
  rw [divergence, divergence, periodic_back (periodic_component h x),
    periodic_back (periodic_component h y)]

omit [InnerProductSpace ℝ E] in
theorem fwd_back (f : Site → E) (i j : Axis) : fwd i (back j f) = back j (fwd i f) := by
  funext v
  unfold fwd back
  rw [move_swap v i j]
  exact sub_sub_sub_comm _ _ _ _

omit [InnerProductSpace ℝ E] in
theorem mass_nonneg (N : ℕ) (f : Site → E) : 0 ≤ mass N f :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

omit [InnerProductSpace ℝ E] in
theorem mass_zero {N : ℕ} (hn : 0 < N) (h : Periodic N f) :
    mass N f = 0 ↔ ∀ v, f v = 0 := by
  rw [mass, siteSum, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [sq_eq_zero_iff, norm_eq_zero, Finset.mem_univ, forall_true_left]
  constructor
  · intro hz v
    rw [← h.restrict hn v, hz]
  · intro hz v
    exact hz _

theorem pairing_self (N : ℕ) (f : Site → E) : pairing N f f = mass N f := by
  simp only [pairing, mass, real_inner_self_eq_norm_sq]

theorem pairing_comm (N : ℕ) (f g : Site → E) : pairing N f g = pairing N g f := by
  simp only [pairing, real_inner_comm (g _) (f _)]

theorem pairing_parts (hn : 0 < N) (hf : Periodic N f) (hg : Periodic N g) (i : Axis) :
    pairing N (fwd i f) g = -pairing N f (back i g) := by
  have hp : Periodic N (fun v => inner ℝ (f v) (g (move v i (-1)))) := by
    intro v j
    simp only [hf v j, move_swap v j i (N:ℤ) (-1), hg _ j]
  have e := hp.sum_move hn i 1
  simp only [move_move, add_neg_cancel, move_zero] at e
  simp only [pairing, fwd, back, inner_sub_left, inner_sub_right, siteSum,
    Finset.sum_sub_distrib]
  rw [neg_sub]
  exact congrArg (· - _) e

theorem gauge_pairing (hn : 0 < N) (h : Periodic N A) (hf : Periodic N f) :
    pairing N (component (Linear.gradient f) x) (component A x) +
    pairing N (component (Linear.gradient f) y) (component A y) =
    -pairing N f (divergence A) := by
  change pairing N (fwd x f) (component A x) + pairing N (fwd y f) (component A y) = _
  rw [pairing_parts hn hf (periodic_component h x), pairing_parts hn hf (periodic_component h y)]
  simp only [pairing, divergence, inner_add_right, siteSum_add, neg_add]

theorem orthogonal_iff (hn : 0 < N) (h : Periodic N A) :
    Orthogonal N A ↔ ∀ v, divergence A v = 0 := by
  constructor
  · intro ho
    have e := ho _ (periodic_divergence h)
    rw [gauge_pairing hn h (periodic_divergence h), pairing_self, neg_eq_zero] at e
    exact (mass_zero hn (periodic_divergence h)).mp e
  · intro hz φ hφ
    rw [gauge_pairing hn h hφ]
    simp [pairing, siteSum, hz]

theorem cross (hn : 0 < N) (hf : Periodic N f) (hg : Periodic N g) (i j : Axis) :
    pairing N (fwd i g) (fwd j f) = pairing N (back i f) (back j g) := by
  rw [pairing_parts hn hg (periodic_fwd hf j), ← fwd_back, pairing_comm N g,
    pairing_parts hn (periodic_back hf i) hg, neg_neg]

omit [InnerProductSpace ℝ E] in
theorem mass_back (hn : 0 < N) (hf : Periodic N f) (i : Axis) :
    mass N (back i f) = mass N (fwd i f) := by
  have hp : Periodic N (fun v => ‖back i f v‖^2) := by
    intro v j
    simp only [periodic_back hf i v j]
  have e := hp.sum_move hn i 1
  simp only [back, move_move, add_neg_cancel, move_zero] at e
  exact e.symm

theorem mass_add (N : ℕ) (f g : Site → E) :
    mass N (fun v => f v + g v) = mass N f + 2*pairing N f g + mass N g := by
  simp only [mass, pairing, norm_add_sq_real, siteSum_add, siteSum_mul]

theorem mass_sub (N : ℕ) (f g : Site → E) :
    mass N (fun v => f v - g v) = mass N f - 2*pairing N f g + mass N g := by
  simp only [mass, pairing, norm_sub_sq_real, siteSum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum]

theorem identity (hn : 0 < N) (h : Periodic N A) :
    mass N (curl A) + mass N (divergence A) =
      gradientEnergy N (component A x) + gradientEnergy N (component A y) := by
  have hx := periodic_component h x
  have hy := periodic_component h y
  unfold curl divergence gradientEnergy
  rw [mass_add, mass_sub, cross hn hx hy, mass_back hn hx, mass_back hn hy]
  ring

theorem orthogonal_energy (hn : 0 < N) (h : Periodic N A) (ho : Orthogonal N A) :
    gradientEnergy N (component A x) + gradientEnergy N (component A y) = mass N (curl A) := by
  have he := (mass_zero hn (periodic_divergence h)).mpr ((orthogonal_iff hn h).mp ho)
  rw [← identity hn h, he, add_zero]

end Hodge
end KSVacuum
