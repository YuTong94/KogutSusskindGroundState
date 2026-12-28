import KSVacuum.EllipticRow

/-!
# Weighted bounds for normalized massive inverses and their convex mixtures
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

variable {t : ℝ}

def Shielded (k : ℕ) (α C : ℝ) (A : Nodes N →ₗ[ℂ] Nodes N) :=
  ∀ (z : Site N) (v : Nodes N) (H : ℝ), 0 ≤ H →
    (∀ y, ‖v y‖ ≤ H*shield (α/k) z y) →
    ∀ y, ‖A v y‖ ≤ C*H*shield (α/k) z y

omit [NeZero N] in
theorem Shielded.id (k : ℕ) (α : ℝ) :
    Shielded k α 1 (LinearMap.id : Nodes N →ₗ[ℂ] Nodes N) := by
  intro z v H _ l y
  rw [one_mul]
  exact l y

omit [NeZero N] in
theorem Shielded.comp (h : Shielded k α C A) (u : Shielded k α L D) (p : 0 ≤ L) :
    Shielded k α (C*L) (A.comp D) := by
  intro z v H q l y
  rw [mul_assoc C]
  exact h z _ _ (mul_nonneg p q) (u z v H q l) y

theorem Shielded.rows (h : Shielded k α C A) : Rows k α (4*C) A := by
  apply rows_of_test
  intro z v g
  have a : ∀ y, ‖v y‖ ≤ 2*shield (α/k) z y := by
    intro y
    have b := g y
    rw [one_mul,profile,Hessian.Grid.flip] at b
    exact b.trans (shield_lower ..)
  have d := h z v 2 (by norm_num) a z
  rw [shield_center] at d
  exact d.trans_eq (by ring)

theorem shield_coefficient (ha : 0 < a) (p : 0 ≤ α) (l : 2*α ≤ a) :
    a^2 / (a^2 - 2*α^2) ≤ exp (4*α^2/a^2) := by
  have q : 4*α^2 ≤ a^2 := by nlinarith only [pow_le_pow_left₀ (by positivity) l 2]
  have d : 0 < a^2-2*α^2 := by nlinarith only [q,sq_pos_of_pos ha]
  apply le_trans _ (add_one_le_exp _)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left q (sq_nonneg α)]

def normalizedOp (k N : ℕ) [NeZero N] (a : ℝ) :=
  ((a^2:ℝ):ℂ) • massiveInv k N a

theorem normalized_shield (hk : 0 < k) (ha : 0 < a) (p : 0 ≤ α) (q : α ≤ 1) (l : 2*α ≤ a) :
    Shielded k α (exp (4*α^2/a^2)) (normalizedOp k N a) := by
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have t : 4*α^2 ≤ a^2 := by nlinarith only [pow_le_pow_left₀ (by positivity) l 2]
  have d : 2*α^2 < a^2 := by nlinarith only [t,sq_pos_of_pos ha]
  have u : 2*(k:ℝ)^2*(α/k)^2 = 2*α^2 := by field_simp
  intro z v H w r y
  have h : Frame (east N) (north N) := Or.inl ⟨rfl,rfl⟩
  have b := h.barrier (by positivity : 0 ≤ α/k) ((div_le_one (by positivity)).mpr (q.trans kp)) z
  have e := sup_bound (solved ha k v) ha b w (u.le.trans_lt d) r y
  rw [u] at e
  rw [normalizedOp,LinearMap.smul_apply,PiLp.smul_apply,smul_eq_mul,norm_mul,
    Complex.norm_real,norm_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_left e (sq_nonneg a)).trans
  have j := (shield_pos (α/k) z y).le
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (shield_coefficient ha p l) w) j)
  exact le_of_eq (by ring)

def mixedOp (k N : ℕ) [NeZero N] (t a : ℝ) :=
  ((t^2:ℝ):ℂ) • (LinearMap.id : Nodes N →ₗ[ℂ] Nodes N) +
    ((1-t^2:ℝ):ℂ) • normalizedOp k N a

theorem mixed_shield (hk : 0 < k) (ha : 0 < a) (p : 0 ≤ α) (q : α ≤ 1)
    (l : 2*α ≤ a) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Shielded k α (exp (4*α^2/a^2)) (mixedOp k N t a) := by
  have hp : 0 ≤ 1-t^2 := sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)
  intro z v H w r y
  rw [mixedOp,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
    LinearMap.smul_apply,PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,norm_of_nonneg (sq_nonneg _),
    norm_of_nonneg hp]
  have d := normalized_shield hk ha p q l z v H w r y
  have g := (r y).trans (le_mul_of_one_le_left (mul_nonneg w (shield_pos _ z y).le)
    (one_le_exp (by positivity : 0 ≤ 4*α^2/a^2)))
  exact (add_le_add (mul_le_mul_of_nonneg_left g (sq_nonneg _))
    (mul_le_mul_of_nonneg_left d hp)).trans_eq (by ring)

end KSVacuum.Uneven.Slab.Elliptic
