import KSVacuum.RelativeResolvent
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Propagating norm and derivative bounds through the commutator

The estimate for Y′ is quadratic in the bounded term V. It contains
no operator norm of H or of the kinetic contribution to H′.
-/

noncomputable section
namespace KSVacuum.Adiabatic

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
  {f g A P R V : ℝ → B} {S : Set ℝ} {t x x' y y' L M b W : ℝ}

structure Speed (f : ℝ → B) (S : Set ℝ) (t x x' : ℝ) : Prop where
  norm : ‖f t‖ ≤ x
  slope : ∃ D, HasDerivWithinAt f D S t ∧ ‖D‖ ≤ x'

theorem Speed.mul (a : Speed f S t x x') (b : Speed g S t y y') :
    Speed (fun s => f s * g s) S t (x*y) (x'*y+x*y') := by
  obtain ⟨D,hD,hd⟩ := a.slope
  obtain ⟨F,hF,hf⟩ := b.slope
  exact ⟨prod_bound a.norm b.norm,_,hD.fun_mul hF,(norm_add_le _ _).trans
    (add_le_add (prod_bound hd b.norm) (prod_bound a.norm hf))⟩

theorem Speed.sub (a : Speed f S t x x') (b : Speed g S t y y') :
    Speed (fun s => f s - g s) S t (x+y) (x'+y') := by
  obtain ⟨D,hD,hd⟩ := a.slope
  obtain ⟨F,hF,hf⟩ := b.slope
  exact ⟨(norm_sub_le _ _).trans (add_le_add a.norm b.norm),_,hD.sub hF,
    (norm_sub_le _ _).trans (add_le_add hd hf)⟩

def cost (L b M W : ℝ) := 28*M^2*L^3 + 4*M*b*L^2 + 2*W*L^2

theorem Y_speed (p : Speed P S t 1 (2*M*L)) (r : Speed R S t L (b*L + 6*M*L^2))
    (v : Speed V S t M W) :
    Speed (fun s => Y (P s) (R s) (V s)) S t (2*M*L^2) (cost L b M W) := by
  have h := (((p.mul v).mul r).mul r).sub (((r.mul r).mul v).mul p)
  convert h using 1
  · rfl
  · ring
  · unfold cost
    ring

theorem differentiated {D F G : B} (h : ∀ s ∈ S, Reduced (A s) (P s) (R s))
    (ht : t ∈ S) (hd : UniqueDiffWithinAt ℝ S t)
    (ha : HasDerivWithinAt A G S t)
    (hp : HasDerivWithinAt P D S t) (hr : HasDerivWithinAt R F S t) :
    D = dProj (P t) (R t) G ∧ F = -(R t * G * R t) - R t * D - D * R t := by
  have eq {p q : ℝ → B} {u v : B} (dp : HasDerivWithinAt p u S t)
      (dq : HasDerivWithinAt q v S t) (e : ∀ s ∈ S, p s = q s) : u = v :=
    hd.eq_deriv S dp (dq.congr e (e t ht))
  have z := hasDerivWithinAt_const t S (0:B)
  exact ⟨(h t ht).projection_formula
    (eq (hp.fun_mul hp) hp (fun s hs => (h s hs).pp))
    (eq (ha.fun_mul hp) z (fun s hs => (h s hs).ap))
    (eq (hp.fun_mul ha) z (fun s hs => (h s hs).pa)),
    (h t ht).inverse_formula
      (eq (ha.fun_mul hr) (hp.const_sub 1) (fun s hs => (h s hs).ar))
      (eq (hp.fun_mul hr) z (fun s hs => (h s hs).pr))⟩

theorem relative_speed {r s : ℝ} (h : ∀ z ∈ S, Reduced (A z) (P z) (R z))
    (ht : t ∈ S) (hd : UniqueDiffWithinAt ℝ S t)
    (ha : HasDerivWithinAt A (relative (A t) (V t) r s) S t)
    (hp : DifferentiableWithinAt ℝ P S t) (hr : DifferentiableWithinAt ℝ R S t)
    (p : ‖P t‖ ≤ 1) (q : ‖R t‖ ≤ L) (u : ‖r‖ ≤ b) (w : ‖s‖ ≤ M)
    (v : Speed V S t M W) :
    HasDerivWithinAt P (dProj (P t) (R t) (V t)) S t ∧
    Speed (fun z => Y (P z) (R z) (V z)) S t (2*M*L^2) (cost L b M W) := by
  obtain ⟨a,c⟩ := differentiated h ht hd ha hp.hasDerivWithinAt hr.hasDerivWithinAt
  rw [(h t ht).cancel] at a
  rw [a] at c
  have e := hp.hasDerivWithinAt
  rw [a] at e
  exact ⟨e,Y_speed ⟨p,_,e,dProj_bound p q v.norm⟩
    ⟨q,_,hr.hasDerivWithinAt,(h t ht).inverse_bound p q v.norm u w c⟩ v⟩

end KSVacuum.Adiabatic
