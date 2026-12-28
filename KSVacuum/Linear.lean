import KSVacuum.Blocking

/-!
# Linear transports and exact response to gradients and constants

These formulas work with scalar or vector link components. The next module
identifies them with derivatives of the nonlinear products at the identity.
-/

noncomputable section
namespace KSVacuum

abbrev Cochain (E : Type*) := Site → Axis → E

namespace Linear
open Axis

section
variable {E : Type*} [AddCommGroup E]

def segment (A : Cochain E) (v : Site) (i : Axis) : ℕ → E
  | 0 => 0
  | n+1 => segment A v i n + A (move v i n) i

theorem segment_sum (A : Cochain E) (v : Site) (i : Axis) (n : ℕ) :
    segment A v i n = ∑ k ∈ Finset.range n, A (move v i k) i := by
  induction n with
  | zero => simp [segment]
  | succ n ih => rw [segment, ih, Finset.sum_range_succ]

def line (A : Cochain E) (v : Site) (i : Axis) (k : ℤ) :=
  if 0 ≤ k then segment A v i k.toNat
  else -segment A (move v i k) i (-k).toNat

def connector (A : Cochain E) (v s : Site) :=
  line A v x s.1 + line A (move v x s.1) y s.2

def detour (A : Cochain E) (v : Site) (i : Axis) (k : ℤ) (s : Site) :=
  connector A v s + line A (v+s) i k - connector A (move v i k) s

def gradient (φ : Site → E) : Cochain E := fun v i => φ (move v i 1) - φ v

theorem segment_gradient (φ : Site → E) (v : Site) (i : Axis) (n : ℕ) :
    segment (gradient φ) v i n = φ (move v i n) - φ v := by
  induction n with
  | zero => simp [segment]
  | succ n ih => rw [segment, ih, gradient, move_move, Nat.cast_succ]; abel

theorem line_gradient (φ : Site → E) (v : Site) (i : Axis) (k : ℤ) :
    line (gradient φ) v i k = φ (move v i k) - φ v := by
  unfold line
  split
  · rename_i h
    rw [segment_gradient, Int.toNat_of_nonneg h]
  · rw [segment_gradient, move_move, Int.toNat_of_nonneg (by omega : 0 ≤ -k), add_neg_cancel,
      move_zero, neg_sub]

theorem connector_gradient (φ : Site → E) (v s : Site) :
    connector (gradient φ) v s = φ (v+s) - φ v := by
  rw [connector, line_gradient, line_gradient]
  change φ (move v x s.1) - φ v + (φ (v+s) - φ (move v x s.1)) = _
  abel

theorem detour_gradient (φ : Site → E) (v : Site) (i : Axis) (k : ℤ) (s : Site) :
    detour (gradient φ) v i k s = φ (move v i k) - φ v := by
  rw [detour, connector_gradient, line_gradient, connector_gradient, move_add]
  abel

theorem segment_add (A B : Cochain E) (v : Site) (i : Axis) (n : ℕ) :
    segment (A+B) v i n = segment A v i n + segment B v i n := by
  simp only [segment_sum, Pi.add_apply, Finset.sum_add_distrib]

theorem line_add (A B : Cochain E) (v : Site) (i : Axis) (k : ℤ) :
    line (A+B) v i k = line A v i k + line B v i k := by
  unfold line
  split <;> rw [segment_add]; abel

theorem detour_add (A B : Cochain E) (v : Site) (i : Axis) (k : ℤ) (s : Site) :
    detour (A+B) v i k s = detour A v i k s + detour B v i k s := by
  simp only [detour, connector, line_add]
  abel

end

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {N K M : ℕ}

def block (s : Grid N K) (A : Cochain E) : Cochain E :=
  fun v i => avg (fun t : Sample s.pitch =>
    detour A (s.anchor v) i (s.span v i) (offset t))

def reduce {N M : ℕ} (r : Plan N M) (A : Cochain E) : Cochain E :=
  match r with
  | .done => A
  | .step s tail => reduce tail (block s A)

def B (r : Plan N M) (A : Cochain E) (i : Axis) := segment (reduce r A) 0 i M

theorem block_gradient (s : Grid N K) (φ : Site → E) :
    block s (gradient φ) = gradient (φ ∘ s.anchor) := by
  have : NeZero s.pitch := ⟨s.pitch_pos.ne'⟩
  funext v i
  simp only [block, detour_gradient, s.anchor_step, avg_const]
  rfl

theorem B_gradient_cover (r : Plan N M) (φ : Site → E) (i : Axis) :
    B r (gradient φ) i = φ (move 0 i N) - φ 0 := by
  induction r generalizing φ with
  | done => exact segment_gradient φ _ _ _
  | step s tail ih =>
    change B tail (block s (gradient φ)) i = _
    rw [block_gradient, ih, Function.comp_apply, Function.comp_apply, s.anchor_period, s.anchor_zero]

theorem B_gradient (r : Plan N M) {φ : Site → E} (h : Periodic N φ) (i : Axis) :
    B r (gradient φ) i = 0 := by
  rw [B_gradient_cover, h, sub_self]

theorem B_const (r : Plan N M) (z : Axis → E) (i : Axis) :
    B r (fun _ => z) i = N • z i := by
  let φ : Site → E := fun v => v.1 • z x + v.2 • z y
  have h : (fun _ : Site => z) = gradient φ := by
    funext v j
    cases j <;> simp [gradient, move, φ, add_smul]
  rw [h, B_gradient_cover]
  cases i <;> simp [φ, move]

theorem B_period_units (r : Plan N M) (hn : 0 < N) (z : Axis → E) (i : Axis) :
    B r (fun _ j => (N : ℝ)⁻¹ • z j) i = z i := by
  have hp : (N : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [B_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hp, one_smul]

theorem block_add (s : Grid N K) (A D : Cochain E) :
    block s (A+D) = block s A + block s D := by
  funext v i
  simp only [block, detour_add, avg_add, Pi.add_apply]

theorem B_add (r : Plan N M) (A D : Cochain E) (i : Axis) :
    B r (A+D) i = B r A i + B r D i := by
  induction r generalizing A D with
  | done => exact segment_add A D 0 i _
  | step s tail ih =>
    change B tail (block s (A+D)) i = B tail (block s A) i + B tail (block s D) i
    rw [block_add, ih]

theorem B_mod_gradient (r : Plan N M) {φ : Site → E} (h : Periodic N φ)
    (A : Cochain E) (i : Axis) : B r (A + gradient φ) i = B r A i := by
  rw [B_add, B_gradient r h, add_zero]

theorem segment_smul (c : ℝ) (A : Cochain E) (v : Site) (i : Axis) (n : ℕ) :
    segment (c • A) v i n = c • segment A v i n := by
  simp only [segment_sum, Pi.smul_apply, Finset.smul_sum]

theorem line_smul (c : ℝ) (A : Cochain E) (v : Site) (i : Axis) (k : ℤ) :
    line (c • A) v i k = c • line A v i k := by
  unfold line
  split <;> simp only [segment_smul, smul_neg]

theorem block_smul (s : Grid N K) (c : ℝ) (A : Cochain E) :
    block s (c • A) = c • block s A := by
  funext v i
  simp only [block, detour, connector, line_smul, avg, Pi.smul_apply, ← smul_add,
    ← smul_sub, ← Finset.smul_sum]
  rw [smul_comm c]

theorem B_smul (r : Plan N M) (c : ℝ) (A : Cochain E) (i : Axis) :
    B r (c • A) i = c • B r A i := by
  induction r generalizing A with
  | done => exact segment_smul c A 0 i _
  | step s tail ih =>
    change B tail (block s (c • A)) i = c • B tail (block s A) i
    rw [block_smul, ih]

def periodMap (r : Plan N M) : Cochain E →ₗ[ℝ] (Axis → E) where
  toFun := B r
  map_add' A D := funext (B_add r A D)
  map_smul' c A := funext (B_smul r c A)

end Linear
end KSVacuum
