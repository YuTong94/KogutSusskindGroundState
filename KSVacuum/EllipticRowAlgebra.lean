import KSVacuum.EllipticLimit

/-!
# Rules for differentiated multipliers with absolutely summable rows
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
open LinearMap
variable {i : Fin 3} {F G : ℝ → ℝ}

theorem Rows.add (h : Rows k α C A) (u : Rows k α L D) :
    Rows k α (C+L) (A+D) := by
  intro z
  apply le_trans _ (add_le_add (h z) (u z))
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact norm_add_le _ _

theorem Rows.zero (k N : ℕ) [NeZero N] (α : ℝ) :
    Rows k α 0 (0 : Nodes N →ₗ[ℂ] Nodes N) := by
  intro z
  simp [entry]

theorem Rows.scaled (h : Rows k α C A) (p : 0 ≤ t) :
    Rows k α (t*C) ((t:ℂ) • A) := by
  have u := h.smul (t:ℂ)
  rwa [Complex.norm_real,norm_of_nonneg p] at u

theorem radial_add (k N : ℕ) [NeZero N] (f g : ℝ → ℝ) :
    radial k N (fun p => f p + g p) = radial k N f + radial k N g := by
  refine LinearMap.ext fun x => (freq N).injective ?_
  funext i j
  rw [LinearMap.add_apply,map_add,Pi.add_apply,Pi.add_apply,radial_freq,radial_freq,radial_freq,
    Complex.ofReal_add,add_mul]

theorem radial_zero (k N : ℕ) [NeZero N] : radial k N (fun _ => 0) = 0 := by
  refine LinearMap.ext fun x => (freq N).injective ?_
  funext i j
  rw [radial_freq,Complex.ofReal_zero,zero_mul,LinearMap.zero_apply,map_zero]
  rfl

def DiffRows (k N : ℕ) [NeZero N] (i : Fin 3) (α C : ℝ) (F : ℝ → ℝ) :=
  Rows k α C ((difference k i N).comp (radial k N F))

theorem DiffRows.mono (h : DiffRows k N i α C F) (b : C ≤ L) : DiffRows k N i α L F :=
  Rows.mono h b

theorem DiffRows.scaled (h : DiffRows k N i α C F) (p : 0 ≤ t) :
    DiffRows k N i α (t*C) (fun x => t*F x) := by
  unfold DiffRows
  rw [radial_smul,comp_smul]
  exact Rows.scaled h p

theorem DiffRows.add (h : DiffRows k N i α C F) (v : DiffRows k N i α L G) :
    DiffRows k N i α (C+L) (fun x => F x + G x) := by
  unfold DiffRows
  rw [radial_add,comp_add]
  exact Rows.add h v

theorem DiffRows.mul (p : 0 ≤ α) (h : DiffRows k N i α C F)
    (g : Rows k α L (radial k N G)) (l : 0 ≤ L) :
    DiffRows k N i α (C*L) (fun x => F x * G x) := by
  unfold DiffRows
  rw [radial_comp,← comp_assoc]
  exact Rows.comp p h g l

theorem DiffRows.zero (k N : ℕ) [NeZero N] (i : Fin 3) (α : ℝ) :
    DiffRows k N i α 0 (fun _ => 0) := by
  unfold DiffRows
  rw [radial_zero,comp_zero]
  exact Rows.zero k N α

end KSVacuum.Uneven.Slab.Elliptic
