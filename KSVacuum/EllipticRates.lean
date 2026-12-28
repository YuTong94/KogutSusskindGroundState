import KSVacuum.EllipticGreen
import KSVacuum.SlabRows

/-!
# A common weight for the two sequences of slab masses
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}
variable {R α : ℝ} {z : Site N} {v : Nodes N}
variable {c p B : ℝ}

structure Rate (B α : ℝ) : Prop where
  positive : 0 < B
  pos : 0 < α
  small : 128*α ≤ 1
  scale : 128*α*length B ≤ 1

theorem rate_exists (hB : 0 < B) {t : ℝ} (ht : 0 < t) :
    ∃ α, Rate B α ∧ α ≤ t := by
  have l := length_pos hB
  let q := min t (1/(128*(1+length B)))
  have p : 0 < q := lt_min ht (by positivity)
  have r : q * (128*(1+length B)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact ⟨q,⟨hB,p,by linarith [mul_pos p l],by linarith⟩,min_le_left _ _⟩

theorem Rate.smaller (r : Rate B α) (p : 0 < δ) (l : δ ≤ α) : Rate B δ :=
  ⟨r.positive,p,by linarith [r.small],by
    linarith [r.scale,mul_le_mul_of_nonneg_right l (length_pos r.positive).le]⟩

def Admissible (B a : ℝ) := 0 < a ∧ 1 ≤ length B * a

theorem Rate.mass (r : Rate B α) (m : Admissible B a) : 128*α ≤ a := by
  have := r.pos
  linarith only [mul_le_mul_of_nonneg_left m.2 (by positivity : 0 ≤ 128*α),
    mul_le_mul_of_nonneg_right r.scale m.1.le]

theorem pole_admissible (hc : 0 < c) (l : c ≤ B) (n : ℕ) : Admissible B (pole c n) :=
  ⟨pole_pos hc n,(le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (pole_lower hc l n)⟩

theorem ordinary_lower (hc : 0 < c) (l : c ≤ B) (n : ℕ) :
    (n:ℝ)+1 ≤ length B * mass c n := by
  unfold length mass
  field_simp
  linarith only [l,hc,mul_nonneg (show 0 ≤ (n:ℝ) by positivity) hc.le,
    mul_le_mul_of_nonneg_left l (show 0 ≤ (n:ℝ) by positivity)]

theorem ordinary_admissible (hc : 0 < c) (l : c ≤ B) (n : ℕ) : Admissible B (mass c n) :=
  ⟨mass_pos hc n,(le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (ordinary_lower hc l n)⟩

theorem difference_away (hk : 0 < k) (ha : 0 < a) (l : 64*α ≤ 1) (s : 64*α ≤ a)
    (hR : 0 ≤ R) (hp : 0 ≤ H) (b : Growth v k α H z) (d : Away v k z R)
    (i : Fin 3) :
    let g := ‖difference k i N (massiveInv k N a v) z‖
    a*g ≤ 128*H ∧ R*a^2*g ≤ 8192*H := by
  let w := massiveInv k N a v
  have aux {e f : Site N} (j : Fin 3) (p : Frame e f)
      (q : difference k j N w z = k*(w (z+e) - w z)) :
      a*‖difference k j N w z‖ ≤ 128*H ∧ R*a^2*‖difference k j N w z‖ ≤ 8192*H := by
    rw [q,norm_mul,Complex.norm_natCast]
    exact p.away ha hk l s hR hp b d
  fin_cases i
  · apply aux (e := east N) (f := north N) 0 (Or.inl ⟨rfl,rfl⟩)
    rw [show z+east N = (z.1+1,z.2) by ext <;> simp [east]]
    rfl
  · apply aux (e := north N) (f := east N) 1 (Or.inr ⟨rfl,rfl⟩)
    rw [show z+north N = (z.1,z.2+1) by ext <;> simp [north]]
    rfl
  have e : difference k 2 N w z = 0 := zero_mul _
  change a*‖difference k 2 N w z‖ ≤ 128*H ∧ R*a^2*‖difference k 2 N w z‖ ≤ 8192*H
  rw [e,norm_zero,mul_zero,mul_zero]
  constructor <;> positivity

end KSVacuum.Uneven.Slab.Elliptic
