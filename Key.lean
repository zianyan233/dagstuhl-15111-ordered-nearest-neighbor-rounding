import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
open scoped RealInnerProductSpace
open Set MeasureTheory
noncomputable section
namespace Rounding
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Walks on sites, with the Dagstuhl factor of one quarter. -/
inductive Walk (P : Set E) (p : E) : E → ℝ → Prop
  | start (hp : p ∈ P) : Walk P p p 0
  | push {a : E} {c : ℝ} (w : Walk P p a c) (b : E) (hb : b ∈ P) :
      Walk P p b (c + dist a b ^ 2 / 4)

def Test (W : E → ℝ → Prop) (x : E) (C : ℝ) : Prop :=
  ∀ y : E, ∃ a c, W a c ∧ c + dist a y ^ 2 / 4 ≤ C + dist x y ^ 2 / 2

def Cert (P : Set E) (p x : E) (C : ℝ) := Test (Walk P p) x C

variable {P : Set E} {p q x x' : E} {C : ℝ}

omit [InnerProductSpace ℝ E] in
lemma initial (hp : p ∈ P) : Cert P p p 0 := by
  intro y
  exact ⟨p, 0, .start hp, by nlinarith [sq_nonneg (dist p y)]⟩

omit [InnerProductSpace ℝ E] in
lemma Cert.weaken (h : Cert P p x C) {B : ℝ} (le : C ≤ B) : Cert P p x B := by
  intro y
  obtain ⟨a,c,w,e⟩ := h y
  exact ⟨a,c,w,by linarith⟩

lemma interp (a b y : E) (l : ℝ) :
    dist a (b + l • (y-b)) ^ 2 =
      l * dist a y ^ 2 + (1-l) * dist a b ^ 2 - l*(1-l)*dist b y ^ 2 := by
  rw [dist_comm b y, dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show a - (b + l • (y-b)) = (a-b) - l • (y-b) by abel,
    show a-y = (a-b) - (y-b) by abel,
    norm_sub_sq_real, norm_sub_sq_real (a-b) (y-b), real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma charge (r s t : ℝ) (hs : 0 < r+s) :
    let l := r/(r+s)
    (1-l)^2/4 * (t+s+r)^2 + l/2 * (t+s)^2 + (1-l)/2 * r^2
      = r*s + s^2/2 + t^2/2 - (1-l^2)/4 * (t-r-s)^2 := by
  dsimp
  field_simp
  ring

set_option maxHeartbeats 800000 in
lemma advance {F G : E → ℝ → Prop} (h : Test F x C) (b : E)
    (keep : ∀ a c, F a c → G a c)
    (push : ∀ a c, F a c → G b (c + dist a b ^ 2 / 4))
    (s : ℝ) (step : dist x x' ≤ s) (pos : 0 < s) :
    Test G x' (C + (dist x b * s + s^2/2)) := by
  intro y
  let r := dist x b
  let t := dist x' y
  have hr : 0 ≤ r := dist_nonneg
  have ht : 0 ≤ t := dist_nonneg
  have hp : 0 < r+s := by linarith
  let l := r/(r+s)
  have l0 : 0 ≤ l := div_nonneg hr hp.le
  have l1 : l ≤ 1 := (div_le_one hp).mpr (by linarith)
  have u : dist x y ≤ t+s := by linarith [dist_triangle x x' y]
  have v : dist b y ≤ t+s+r := by
    dsimp only [r]; rw [dist_comm x b]
    linarith [dist_triangle b x y]
  have U := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg u 2)
    (show 0 ≤ l/2 by positivity)
  have V := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg v 2)
    (show 0 ≤ (1-l)^2/4 by positivity)
  have W := mul_nonneg (show 0 ≤ (1-l^2)/4 by nlinarith) (sq_nonneg (t-r-s))
  have I := charge r s t hp
  change (1-l)^2/4 * (t+s+r)^2 + l/2 * (t+s)^2 + (1-l)/2 * r^2 =
    r*s + s^2/2 + t^2/2 - (1-l^2)/4 * (t-r-s)^2 at I
  obtain ⟨a,c,w,e⟩ := h (b + l • (y-b))
  rw [interp, interp] at e
  let A := c + dist a y ^ 2 / 4
  let B := c + dist a b ^ 2 / 4 + dist b y ^ 2 / 4
  let T := C + (r*s + s^2/2) + t^2/2
  have avg : l*A + (1-l)*B ≤ T := by
    dsimp only [A,B,T]
    change _ ≤ C + (l * dist x y ^ 2 + (1-l)*r^2 - l*(1-l)*dist b y ^ 2) / 2 at e
    linarith only [e, U, V, W, I]
  by_cases choose : A ≤ T
  · exact ⟨a,c,keep a c w,choose⟩
  · refine ⟨b,_,push a c w,?_⟩
    change B ≤ T
    by_contra! bad
    nlinarith only [avg, lt_of_not_ge choose, bad,
      mul_nonneg l0 (sub_nonneg.mpr (le_of_not_ge choose)),
      mul_nonneg (sub_nonneg.mpr l1) (sub_nonneg.mpr bad.le),
      mul_pos (show 0 < 1-l by dsimp [l]; rw [sub_pos, div_lt_one hp]; linarith)
        (sub_pos.mpr bad)]

lemma transfer (h : Cert P p x C) (b : E) (hb : b ∈ P)
    (s : ℝ) (step : dist x x' ≤ s) (pos : 0 < s) :
    Cert P p x' (C + (dist x b * s + s^2/2)) :=
  advance (F := Walk P p) (G := Walk P p) h b (fun _ _ w => w)
    (fun _ _ w => w.push b hb) s step pos

/-- Offers are stored newest first. Each may be used at most once, in time order. -/
inductive Pick (p : E) : List E → E → ℝ → Prop
  | empty : Pick p [] p 0
  | skip {bs a c} (b : E) (w : Pick p bs a c) : Pick p (b :: bs) a c
  | take {bs a c} (b : E) (w : Pick p bs a c) :
      Pick p (b :: bs) b (c + dist a b ^ 2 / 4)

/-- At each step offer a site at the left endpoint and charge an upper sum. -/
inductive Mesh (p : E) : List E → E → ℝ → Prop
  | empty : Mesh p [] p 0
  | step {bs x c} (prev : Mesh p bs x c) (b z : E) (s : ℝ)
      (len : dist x z ≤ s) (pos : 0 < s) :
      Mesh p (b :: bs) z (c + (dist x b * s + s^2/2))

lemma orderedTest {bs : List E} (h : Mesh p bs x C) : Test (Pick p bs) x C := by
  induction h with
  | empty => exact fun y => ⟨p,0,.empty,by nlinarith [sq_nonneg (dist p y)]⟩
  | step _ b _ s len pos ih =>
    exact advance ih b (fun _ _ w => .skip b w) (fun _ _ w => .take b w) s len pos

theorem ordered {bs : List E} (h : Mesh p bs q C) :
    ∃ a c, Pick p bs a c ∧ c + dist a q ^ 2 / 4 ≤ C := by
  obtain ⟨a,c,w,e⟩ := orderedTest h q
  rw [dist_self] at e
  exact ⟨a,c,w,by linarith⟩

def weight (P : Set E) (g : ℝ → E) (a b : ℝ) :=
  ∫ t in a..b, Metric.infDist (g t) P

def Slow (g : ℝ → E) := ∀ u v : ℝ, u ≤ v → dist (g u) (g v) ≤ v-u

/-- Finite concatenations of time-parametrized pieces, speed at most one. -/
inductive Route (P : Set E) (p : E) : E → ℝ → Prop
  | start : Route P p p 0
  | follow {g : ℝ → E} {a b c : ℝ} (w : Route P p (g a) c)
      (slow : Slow g) (ab : a ≤ b) : Route P p (g b) (c + weight P g a b)

variable {g : ℝ → E} {a b : ℝ}

omit [InnerProductSpace ℝ E] in
lemma Slow.cont (h : Slow g) : Continuous g := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total u v with e|e
  · rw [abs_of_nonpos (sub_nonpos.mpr e), neg_sub]
    exact h u v e
  · rw [abs_of_nonneg (sub_nonneg.mpr e), dist_comm]
    exact h v u e

omit [InnerProductSpace ℝ E] in
lemma Slow.int (h : Slow g) (P : Set E) (u v : ℝ) :
    IntervalIntegrable (fun t => Metric.infDist (g t) P) volume u v :=
  ((Metric.continuous_infDist_pt P).comp h.cont).intervalIntegrable _ _

omit [InnerProductSpace ℝ E] in
lemma Slow.lower (h : Slow g) (P : Set E) (ab : a ≤ b) :
    (b-a)*(Metric.infDist (g a) P - (b-a)) ≤ weight P g a b := by
  let k := Metric.infDist (g a) P - (b-a)
  have e : ∀ t ∈ Icc a b, k ≤ Metric.infDist (g t) P := by
    intro t ht
    dsimp only [k]
    linarith [Metric.infDist_le_infDist_add_dist (s := P) (x := g a) (y := g t),
      h a t ht.1, ht.2]
  have z := intervalIntegral.integral_mono_on ab
    (intervalIntegrable_const (c := k)) (h.int P a b) e
  rw [intervalIntegral.integral_const, smul_eq_mul] at z
  exact z

lemma subdivide (ne : P.Nonempty) (h : Slow g) (n : ℕ)
    (ab : a ≤ b) (start : Cert P p (g a) C) :
    Cert P p (g b) (C + weight P g a b + 2*(b-a)^2 / ((n:ℝ)+1)) := by
  induction n generalizing a b C with
  | zero =>
    simp only [Nat.cast_zero, zero_add, div_one]
    rcases ab.eq_or_lt with eq|lt
    · subst b
      simpa [weight] using start
    obtain ⟨u,hu,he⟩ := (Metric.infDist_lt_iff ne).mp
      (show Metric.infDist (g a) P < Metric.infDist (g a) P + (b-a)/2 by linarith)
    apply (transfer start u hu (b-a) (h a b ab) (sub_pos.mpr lt)).weaken
    have gap := mul_le_mul_of_nonneg_right he.le (sub_nonneg.mpr ab)
    nlinarith [h.lower P ab, sq_nonneg (b-a)]
  | succ n ih =>
    let m := (a+b)/2
    have am : a ≤ m := by dsimp [m]; linarith
    have mb : m ≤ b := by dsimp [m]; linarith
    apply (ih mb (ih am start)).weaken
    have e : weight P g a m + weight P g m b = weight P g a b :=
      intervalIntegral.integral_add_adjacent_intervals (h.int P a m) (h.int P m b)
    have r : 2*(m-a)^2 / ((n:ℝ)+1) + 2*(b-m)^2 / ((n:ℝ)+1) ≤
        2*(b-a)^2 / (((n+1:ℕ):ℝ)+1) := by
      rw [← add_div, Nat.cast_succ]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      dsimp [m]
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (b-a))]
    linarith only [e,r]

lemma near (hp : p ∈ P) (w : Route P p q C)
    (ε : ℝ) (pos : 0 < ε) : Cert P p q (C+ε) := by
  induction w generalizing ε with
  | start => exact (initial hp).weaken (by linarith)
  | @follow g a b c _ slow ab ih =>
    obtain ⟨n,hn⟩ := exists_nat_gt (4*(b-a)^2 / ε)
    apply (subdivide ⟨p,hp⟩ slow n ab (ih (ε/2) (by positivity))).weaken
    have small : 2*(b-a)^2 / ((n:ℝ)+1) ≤ ε/2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith [(div_lt_iff₀ pos).mp hn]
    linarith only [small]

lemma round (hp : p ∈ P) (hq : q ∈ P) (w : Route P p q C)
    (ε : ℝ) (pos : 0 < ε) : ∃ c, Walk P p q c ∧ c ≤ C+ε := by
  obtain ⟨u,d,path,e⟩ := near hp w ε pos q
  rw [dist_self] at e
  exact ⟨_, path.push q hq, by linarith⟩

lemma segment (hp : p ∈ P) (hq : q ∈ P) (w : Route P x p C) :
    ∃ c, Route P x q c ∧ c ≤ C + dist p q ^ 2 / 4 := by
  by_cases same : p = q
  · subst q; exact ⟨_,w,by simp⟩
  let L := dist p q
  have pos : 0 < L := dist_pos.mpr same
  let f := fun t : ℝ => p + (t/L) • (q-p)
  have f0 : f 0 = p := by simp [f]
  have fL : f L = q := by simp [f, div_self pos.ne']
  have slow : Slow f := by
    intro u v h
    dsimp only [f]
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
      ← sub_div, abs_div, abs_of_pos pos, abs_of_nonpos (sub_nonpos.mpr h),
      ← dist_eq_norm, dist_comm q p]
    change -(u-v) / L * L ≤ v-u
    rw [div_mul_cancel₀ _ pos.ne']
    linarith
  have e : Route P x (f 0) C := f0.symm ▸ w
  have route := Route.follow e slow pos.le
  rw [fL] at route
  refine ⟨_,route,add_le_add_right ?_ C⟩
  let m := L/2
  have m0 : 0 ≤ m := by dsimp [m]; linarith
  have mL : m ≤ L := by dsimp [m]; linarith
  have i₁ : weight P f 0 m ≤ ∫ t in (0:ℝ)..m, t := by
    apply intervalIntegral.integral_mono_on m0 (slow.int P _ _) (continuous_id.intervalIntegrable _ _)
    intro t ht
    have z := slow 0 t ht.1
    rw [f0, dist_comm] at z
    exact (Metric.infDist_le_dist_of_mem hp).trans (by simpa using z)
  have i₂ : weight P f m L ≤ ∫ t in m..L, L-t := by
    apply intervalIntegral.integral_mono_on mL (slow.int P _ _)
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)
    intro t ht
    have z := slow t L ht.2
    rw [fL] at z
    exact (Metric.infDist_le_dist_of_mem hq).trans z
  have add : weight P f 0 m + weight P f m L = weight P f 0 L :=
    intervalIntegral.integral_add_adjacent_intervals (slow.int P 0 m) (slow.int P m L)
  rw [integral_id] at i₁
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      (show IntervalIntegrable (fun t : ℝ => t) volume m L from continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, integral_id] at i₂
  change weight P f 0 L ≤ L^2/4
  dsimp only [m] at *
  linarith

lemma realize (w : Walk P p q C) : q ∈ P ∧ ∃ c, Route P p q c ∧ c ≤ C := by
  induction w with
  | start hp => exact ⟨hp,0,.start,le_rfl⟩
  | push _ b hb ih =>
    obtain ⟨ha,c,v,le⟩ := ih
    obtain ⟨d,u,bd⟩ := segment ha hb v
    exact ⟨hb,d,u,by linarith⟩

def network (P : Set E) (p q : E) := sInf {c | Walk P p q c}
def continuum (P : Set E) (p q : E) := sInf {c | Route P p q c}

theorem equality (hp : p ∈ P) (hq : q ∈ P) : continuum P p q = network P p q := by
  have direct := (Walk.start hp).push q hq
  obtain ⟨_,d,v,_⟩ := realize direct
  have wb : BddBelow {c | Walk P p q c} := by
    refine ⟨0,?_⟩
    intro c w
    change Walk P p q c at w
    clear * - w
    induction w with
    | start => exact le_rfl
    | push _ b _ ih => exact add_nonneg ih (by positivity)
  have rb : BddBelow {c | Route P p q c} := by
    refine ⟨0,?_⟩
    intro c w
    change Route P p q c at w
    clear * - w
    induction w with
    | start => exact le_rfl
    | follow _ _ ab ih =>
      exact add_nonneg ih (intervalIntegral.integral_nonneg ab fun _ _ => Metric.infDist_nonneg)
  unfold continuum network
  apply le_antisymm
  · apply le_csInf ⟨_,direct⟩
    intro c w
    obtain ⟨_,e,u,bound⟩ := realize (show Walk P p q c from w)
    exact (csInf_le rb u).trans bound
  · apply le_csInf ⟨_,v⟩
    intro c w
    apply le_of_forall_pos_le_add
    intro ε pos
    obtain ⟨e,u,bound⟩ := round hp hq (show Route P p q c from w) ε pos
    exact (csInf_le wb u).trans bound

#print axioms Rounding.interp
#print axioms Rounding.charge
#print axioms Rounding.advance
#print axioms Rounding.ordered
#print axioms Rounding.transfer
#print axioms Rounding.subdivide
#print axioms Rounding.round
#print axioms Rounding.segment
#print axioms Rounding.equality
end Rounding
