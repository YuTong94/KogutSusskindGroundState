import KSVacuum.EllipticTelescope

/-!
# Both differentiated quotients in the electric traces and the interior
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}
variable {R α : ℝ} {z : Site N} {v : Nodes N}
variable {c p B : ℝ}
variable {A D : Nodes N →ₗ[ℂ] Nodes N} {C L : ℝ}
variable {s : ℕ → ℝ} {t : ℝ}
open Filter
open scoped Topology

def derivativeBound (B : ℝ) := massCost B * derivativeCost B

theorem derivativeBound_nonneg (p : 0 < B) : 0 ≤ derivativeBound B :=
  mul_nonneg (massCost_nonneg _) (derivativeCost_pos p).le

theorem quotient_rows (r : Rate B α) (hk : 0 < k) (hc : 0 < c) (l : scale c ≤ B)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (i : Fin 3) :
    DiffRows k N i α (derivativeBound B) (quotient c t) := by
  let F := fun n => (difference k i N).comp (radial k N (telescoped c t n))
  refine limit_rows (F := F) ?_ (Eventually.of_forall (finite_quotient r hk hc l ht i))
  intro x
  have g := limit_radial (u := telescoped c t) (fun _ p => quotient_limit hc ht.1 p) k x
  exact ((difference k i N).continuous_of_finiteDimensional.tendsto _).comp g

def slopeDamp (c : ℝ) := quotient c 0
def slopeBridge (c t p : ℝ) := t * quotient c t p

theorem slopeDamp_rows (r : Rate B α) (hk : 0 < k) (hc : 0 < c) (l : scale c ≤ B)
    (i : Fin 3) : DiffRows k N i α (derivativeBound B) (slopeDamp c) :=
  quotient_rows r hk hc l ⟨le_rfl,zero_le_one⟩ i

theorem slopeBridge_rows (r : Rate B α) (hk : 0 < k) (hc : 0 < c) (l : scale c ≤ B)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (i : Fin 3) :
    DiffRows k N i α (derivativeBound B) (slopeBridge c t) :=
  ((quotient_rows r hk hc l ht i).scaled ht.1).mono
    (mul_le_of_le_one_left (derivativeBound_nonneg r.positive) ht.2)

theorem slopeDamp_eq (hp : p ≠ 0) (c : ℝ) :
    slopeDamp c p = (1-damp (c*p))/p^2 := by
  rw [slopeDamp,quotient,ite_eq_right hp,zero_mul,show damp 0 = 1 by simp [damp],div_one]

theorem slopeBridge_eq (hc : 0 < c) (hp : 0 < p) (ht : 0 ≤ t) :
    slopeBridge c t p = (t-bridge t (c*p))/p^2 := by
  rw [slopeBridge,quotient,ite_eq_right hp.ne',← bridge_eq (mul_pos hc hp).le ht]
  ring

theorem slopeDamp_zero (c : ℝ) : slopeDamp c 0 = c^2/6 := by
  simp [slopeDamp,quotient]

theorem slopeBridge_zero (c t : ℝ) : slopeBridge c t 0 = t*(1-t^2)*c^2/6 := by
  simp [slopeBridge,quotient]
  ring

end KSVacuum.Uneven.Slab.Elliptic
