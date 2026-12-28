import KSVacuum.Configurations

/-!
# Gauge invariance and the kinetic form

The electric derivatives are strong L² derivatives of left translations
in the three angular directions per link. We use the ambient norm on
the form domain, as required by the variational comparisons.
-/

noncomputable section
open MeasureTheory
namespace KSVacuum.Physical

variable {N : ℕ} (hn : 0 < N)

def invariant : Submodule ℂ (Hilbert N) where
  carrier := {v | ∀ g, pull hn g v = v}
  zero_mem' _ := map_zero _
  add_mem' {v w} hv hw g := by rw [map_add,hv g,hw g]
  smul_mem' c v hv g := by rw [map_smul,hv g]

theorem invariant_closed : IsClosed (invariant hn : Set (Hilbert N)) := by
  change IsClosed {v : Hilbert N | ∀ g, pull hn g v = v}
  rw [Set.ofPred_forall]
  exact isClosed_iInter (fun g => isClosed_eq (pull hn g).continuous continuous_id)

def orbit (i : Generator N) (v : Hilbert N) (t : ℝ) := flow hn i t v

theorem orbit_add (i : Generator N) (v w : Hilbert N) :
    orbit hn i (v+w) = orbit hn i v + orbit hn i w := by
  funext t
  exact map_add (flow hn i t) _ _

theorem orbit_smul (i : Generator N) (c : ℂ) (v : Hilbert N) :
    orbit hn i (c • v) = c • orbit hn i v := by
  funext t
  exact map_smul (flow hn i t) _ _

def sobolev : Submodule ℂ (Hilbert N) where
  carrier := {v | ∀ i, DifferentiableAt ℝ (orbit hn i v) 0}
  zero_mem' i := by
    have e : orbit hn i 0 = fun _ => 0 := funext fun _ => map_zero _
    rw [e]
    exact differentiableAt_const _
  add_mem' {v w} hv hw i := by rw [orbit_add]; exact (hv i).add (hw i)
  smul_mem' c v hv i := by rw [orbit_smul]; exact (hv i).const_smul c

inductive Sector where
  | full
  | physical

def domain : Sector → Submodule ℂ (Hilbert N)
  | .full => sobolev hn
  | .physical => sobolev hn ⊓ invariant hn

abbrev States (j : Sector) := ↥(domain hn j)

variable {hn} {j : Sector}

theorem smooth (v : States hn j) (i : Generator N) :
    DifferentiableAt ℝ (orbit hn i v.val) 0 := by
  cases j with
  | full => exact v.property i
  | physical => exact v.property.1 i

theorem fixed (v : States hn .physical) (g : Gauge N) : pull hn g v.val = v.val :=
  v.property.2 g

def partialD (hn : 0 < N) (j : Sector) (i : Generator N) : States hn j →ₗ[ℂ] Hilbert N where
  toFun v := deriv (orbit hn i v.val) 0
  map_add' v w := by
    rw [Submodule.coe_add,orbit_add,deriv_add (smooth v i) (smooth w i)]
  map_smul' c v := by
    rw [Submodule.coe_smul_of_tower,orbit_smul,deriv_const_smul c (smooth v i)]
    rfl

def casimir (v : States hn j) : ℝ := ∑ i, ‖partialD hn j i v‖^2

theorem casimir_nonneg (v : States hn j) : 0 ≤ casimir v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

def forget (hn : 0 < N) : States hn .physical →ₗᵢ[ℂ] States hn .full where
  toFun v := ⟨v.val,v.property.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

theorem casimir_forget (v : States hn .physical) : casimir (forget hn v) = casimir v := rfl

theorem amplitude_integrable (v : Hilbert N) : Integrable (fun U => ‖v U‖^2) (law N) := by
  simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) v v

theorem amplitude_mass (v : Hilbert N) : (∫ U, ‖v U‖^2 ∂law N) = ‖v‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using (L2.inner_def (𝕜 := ℝ) v v).symm

end KSVacuum.Physical
