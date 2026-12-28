import KSVacuum.InfiniteTrials

/-!
# Restriction to a circle inside a single link

At the sample configurations, multiplication by z^n clears every
negative power of the circle parameter for a cutoff-n polynomial.
The top power of the plaquette trace has a nonzero constant term
after this multiplication.
-/

noncomputable section
open Polynomial
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Poly
open Haar Test

variable {N n : ℕ} (hn : 0 < N)

def circleNode (k : ℕ) : ℂ := ⟨(rotor k).re,(rotor k).imI⟩

theorem node_injective : Function.Injective circleNode := fun _ _ e =>
  traceNode_inj (congrArg Complex.re e)

theorem rotor_plane (k : ℕ) : (rotor k).re^2 + (rotor k).imI^2 = 1 := by
  have h := congrArg (· ^ 2) (rotor_unit k)
  rw [sq,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def'] at h
  simpa [rotor] using h

def realPoly : ℂ[X] := C (1/2) * (X^2+1)
def imagPoly : ℂ[X] := C (-Complex.I/2) * (X^2-1)

theorem real_eval (k : ℕ) : realPoly.eval (circleNode k) = circleNode k * (traceNode k:ℂ) := by
  have h := rotor_plane k
  change _ = circleNode k * ((rotor k).re:ℂ)
  apply Complex.ext <;> simp [realPoly,circleNode,pow_two] <;> nlinarith

theorem imag_eval (k : ℕ) : imagPoly.eval (circleNode k) = circleNode k * ((rotor k).imI:ℂ) := by
  have h := rotor_plane k
  apply Complex.ext <;> simp [imagPoly,circleNode,pow_two] <;> nlinarith

def Clears (n : ℕ) (f : Functions N) : Prop := ∃ P : ℂ[X],
  ∀ k, P.eval (circleNode k) = circleNode k ^ n * f (sample hn k)

theorem atom_clears (p : Letter N) : Clears hn (if p.1 = south hn then 1 else 0) (atom p) := by
  by_cases h : p.1 = south hn
  · refine ⟨C (p.2.re:ℂ) * realPoly + C (p.2.imI:ℂ) * imagPoly,fun k => ?_⟩
    simp only [eval_add,eval_mul,eval_C,real_eval,imag_eval,ite_eq_left h,pow_one,atom,coord_eval]
    have e : reprQ (sample hn k p.1) = rotor k := by rw [sample,ite_eq_left h]; rfl
    rw [e,Quaternion.inner_def,Quaternion.re_mul]
    simp [rotor]
    ring
  · refine ⟨C (⟪p.2,1⟫_ℝ:ℂ),fun k => ?_⟩
    simp [h,atom,coord_eval,sample]

theorem word_clears (w : Word N) : Clears hn (Test.degree w (south hn)) (word w) := by
  induction w with
  | nil => exact ⟨1,by simp [Test.degree,word]⟩
  | cons p w ih =>
    obtain ⟨P,h⟩ := atom_clears hn p
    obtain ⟨Q,l⟩ := ih
    refine ⟨P*Q,fun k => ?_⟩
    rw [eval_mul,h,l,Test.degree,word,pow_add,mul_apply]
    ring

theorem cut_clears {f : Functions N} (h : f ∈ cut N n) : Clears hn n f := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w,hw,rfl⟩ := hy
    obtain ⟨P,l⟩ := word_clears hn w
    refine ⟨X^(n-Test.degree w (south hn))*P,fun k => ?_⟩
    rw [eval_mul,eval_pow,eval_X,l,← mul_assoc,← pow_add,Nat.sub_add_cancel (hw _)]
  | zero => exact ⟨0,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨P,l⟩ := ha
    obtain ⟨Q,r⟩ := hb
    exact ⟨P+Q,fun k => by rw [eval_add,l,r,add_apply,mul_add]⟩
  | smul c a _ ha =>
    obtain ⟨P,l⟩ := ha
    exact ⟨C c*P,fun k => by rw [eval_mul,eval_C,l,smul_apply,smul_eq_mul,mul_left_comm]⟩

theorem face_power_new (hN : 2 ≤ N) (n : ℕ) : face hn ^ (n+1) ∉ cut N n := by
  intro h
  obtain ⟨P,hp⟩ := cut_clears hn h
  have e : realPoly ^ (n+1) = X*P := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective node_injective).mono
    rintro _ ⟨k,rfl⟩
    change eval _ _ = eval _ _
    rw [eval_pow,real_eval,eval_mul,eval_X,hp,pow_apply,sample_face hn hN,
      mul_pow,pow_succ]
    ring
  have eq := congrArg (eval (0:ℂ)) e
  simp [realPoly] at eq

end KSVacuum.Physical.Poly
