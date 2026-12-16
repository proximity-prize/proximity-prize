import ProximityPrize.SubmissionBinaryLower.FourthJetBase49
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.ComputeDegree
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L : Type} [Field L] [CharP L 2]

structure Factors (g : Curve L) (m : Measure L) where
  θ : Fin 4 → Ext L
  V : ℝ
  zero : 0 ≤ V
  cap : V ≤ if g.a = 0 then 0 else (g.a.rootMultiplicity 0 : ℝ)
  root : ∀ j, (g.h.map (emb L)).eval (θ j) = 0
  fn : ∀ j, (g.f.map (emb L)).eval (θ j) ≠ 0
  many : ((resultant g.f g.h 5 4).rootMultiplicity 0 : ℝ) =
    5*V + ∑ j, (m.val ((g.f.map (emb L)).eval (θ j)) - 5*min 0 (m.val (θ j)))
  val : ∀ P : L[X], g.h.eval P ≠ 0 →
    ((g.h.eval P).rootMultiplicity 0 : ℝ) = V + ∑ j, max 0 (m.val (emb L P + θ j))

omit [CharP L 2] in
private theorem emb_ne {p : L[X]} (hp : p ≠ 0) : emb L p ≠ 0 := by
  intro e
  apply hp
  apply IsFractionRing.injective L[X] (FractionRing L[X])
  apply (algebraMap (FractionRing L[X]) (Ext L)).injective
  rw [map_zero,map_zero]
  exact e

theorem measure_zero_exists (L : Type) [Field L] [CharP L 2] : ∃ m : Measure L, m.val 0 = 0 := by
  obtain ⟨m⟩ := measure_exists L
  let v : Ext L → ℝ := fun u => if u = 0 then 0 else m.val u
  have vn {u : Ext L} (h : u ≠ 0) : v u = m.val u := ite_eq_right h
  refine ⟨⟨v, ?_, ?_, ?_⟩, ite_eq_left rfl⟩
  · intro u z hu hz
    rw [vn (mul_ne_zero hu hz), vn hu, vn hz, m.prod hu hz]
  · intro u z s hu hz
    by_cases hn : u+z = 0
    · exact Or.inl hn
    rw [vn hn]
    apply m.add
    · by_cases he : u = 0
      · exact Or.inl he
      rwa [vn he] at hu
    · by_cases he : z = 0
      · exact Or.inl he
      rwa [vn he] at hz
  · intro p hp
    rw [vn (emb_ne hp), m.pol hp]

private theorem split4 {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    (a b c : K) (ha : a ≠ 0) :
    ∃ x y : K, b = a * (x^2 + y^2) ∧ c = a * x^2 * y^2 := by
  let q : K[X] := C a * X^4 + (C b * X^2 + C c)
  have dn : q.natDegree = 4 := by
    have d : (C a * X^4).natDegree = 4 := by rw [natDegree_C_mul ha,natDegree_X_pow]
    unfold q
    rw [natDegree_add_eq_left_of_natDegree_lt, d]
    rw [d]
    exact lt_of_le_of_lt (show (C b * X^2 + C c).natDegree ≤ 2 by compute_degree) (by decide)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root q (by
    intro h
    have hz : q.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h)
    omega)
  change q.eval x = 0 at hx
  simp only [q,eval_add,eval_mul,eval_C,eval_pow,eval_X] at hx
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (b/a + x^2) (n:=2) (by decide)
  refine ⟨x,y,?_,?_⟩
  · rw [hy, add_left_comm, CharTwo.add_self_eq_zero, add_zero, mul_div_cancel₀ _ ha]
  · have zz : a*x^4 + b*x^2 = c := by
      rw [← add_assoc] at hx
      exact (add_eq_zero_iff_eq_neg.mp hx).trans (CharTwo.neg_eq _)
    rw [← zz,hy]
    calc
      _ = a*x^2*x^2 + x^2*(a*(b/a)) := by rw [mul_div_cancel₀ _ ha];ring
      _ = _ := by ring

private theorem factor4 {K : Type} [Field K] [CharP K 2] (a b c x y : K)
    (hb : b = a * (x^2 + y^2)) (hc : c = a * x^2 * y^2) :
    C a*X^4+C b*X^2+C c = C a*((X-C x)^2*(X-C y)^2) := by
  rw [hb,hc,sub_eq_add_neg,sub_eq_add_neg,CharTwo.neg_eq,CharTwo.neg_eq,CharTwo.add_sq,CharTwo.add_sq]
  simp only [map_mul,map_add,map_pow]
  ring

private theorem res4 {K : Type} [Field K] (a x y : K)
    (F : K[X]) (hf : F.natDegree ≤ 5) :
    resultant F (C a*((X-C x)^2*(X-C y)^2)) 5 4 =
      a^5 * (F.eval x)^2 * (F.eval y)^2 := by
  have he := resultant_mul_right F ((X-C x)^2) ((X-C y)^2) 5 hf
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one] at he
  rw [resultant_C_mul_right, he, resultant_X_sub_C_pow_right F x 5 2 hf,
    resultant_X_sub_C_pow_right F y 5 2 hf]
  ring

omit [CharP L 2] in
private theorem emb_nonnegative (m : Measure L) (mz : m.val 0 = 0) (p : L[X]) :
    0 ≤ m.val (emb L p) := by
  by_cases z : p = 0
  · rw [z,map_zero,mz]
  rw [m.pol z]
  positivity

omit [CharP L 2] in
private theorem sq_m (m : Measure L) {x : Ext L} (h : x ≠ 0) :
    m.val (x^2) = 2 * m.val x := by rw [sq,m.prod h h,two_mul]

private theorem five_m (m : Measure L) {x : Ext L} (h : x ≠ 0) :
    m.val (x^5) = 5 * m.val x := by
  have h2 := pow_ne_zero 2 h
  rw [show x^5 = x^2*x^2*x by ring,m.prod (mul_ne_zero h2 h2) h,m.prod h2 h2,sq_m m h]
  ring

private theorem strict_add_m (m : Measure L)
    {x y : Ext L} (xn : x ≠ 0) (h : m.val x < m.val y) :
    x + y ≠ 0 ∧ m.val (x + y) = m.val x := by
  have hn : x + y ≠ 0 := by
    intro he
    have e := add_eq_zero_iff_eq_neg.mp he
    rw [CharTwo.neg_eq] at e
    exact h.ne (congrArg m.val e)
  refine ⟨hn, le_antisymm ?_ ((m.add (u:=x) (v:=y) (s:=m.val x) (Or.inr le_rfl) (Or.inr h.le)).resolve_left hn)⟩
  by_contra! h'
  have d := m.add (u:=x+y) (v:=y) (s:=min (m.val (x+y)) (m.val y))
    (Or.inr (min_le_left _ _)) (Or.inr (min_le_right _ _))
  rw [add_assoc,CharTwo.add_self_eq_zero,add_zero] at d
  exact (not_le_of_gt (lt_min h' h)) (d.resolve_left xn)

private theorem add_order (m : Measure L) (mz : m.val 0 = 0) (p : L[X])
    (x : Ext L) (h : emb L p + x ≠ 0) :
    m.val (emb L p + x) = min 0 (m.val x) + max 0 (m.val (emb L p + x)) := by
  have hp := emb_nonnegative m mz p
  rcases le_or_gt 0 (m.val x) with hx|hx
  · have u := (m.add (u:=emb L p) (v:=x) (s:=0) (Or.inr hp) (Or.inr hx)).resolve_left h
    rw [min_eq_left hx,max_eq_right u,zero_add]
  · have xn : x ≠ 0 := by
      intro he
      rw [he,mz] at hx
      exact lt_irrefl _ hx
    rw [add_comm, (strict_add_m m xn (hx.trans_le hp)).2, min_eq_right hx.le, max_eq_left hx.le, add_zero]

private theorem mixed_nonnegative (m : Measure L) (mz : m.val 0 = 0)
    {a b : L[X]} {x y : Ext L}
    (ha : a ≠ 0) (hb : emb L b = emb L a * (x^2 + y^2))
    (hx : m.val x < 0) (hy : 0 ≤ m.val y) : 0 ≤ m.val (emb L a) + 2*m.val x := by
  have xn : x ≠ 0 := by
    intro he
    rw [he,mz] at hx
    exact (lt_irrefl _) hx
  obtain ⟨n,d⟩ := strict_add_m m xn (hx.trans_le hy)
  have hc := emb_nonnegative m mz b
  rw [hb,← CharTwo.add_sq,m.prod (emb_ne ha) (pow_ne_zero _ n),sq_m m n,d] at hc
  exact hc

private theorem scale_nonnegative (m : Measure L) (mz : m.val 0 = 0)
    {a b c : L[X]} {x y : Ext L}
    (ha : a ≠ 0) (hb : emb L b = emb L a * (x^2 + y^2))
    (hc : emb L c = emb L a * x^2 * y^2) :
    0 ≤ m.val (emb L a) + 2*min 0 (m.val x) + 2*min 0 (m.val y) := by
  rcases le_or_gt 0 (m.val x) with hx|hx <;> rcases le_or_gt 0 (m.val y) with hy|hy
  · rw [min_eq_left hx,min_eq_left hy,mul_zero,add_zero,add_zero]
    exact emb_nonnegative m mz a
  · rw [min_eq_left hx,min_eq_right hy.le,mul_zero,add_zero]
    rw [add_comm (x^2)] at hb
    exact mixed_nonnegative m mz ha hb hy hx
  · rw [min_eq_right hx.le,min_eq_left hy,mul_zero,add_zero]
    exact mixed_nonnegative m mz ha hb hx hy
  · have xn : x ≠ 0 := by
      intro he
      rw [he,mz] at hx
      exact (lt_irrefl _) hx
    have yn : y ≠ 0 := by
      intro he
      rw [he,mz] at hy
      exact (lt_irrefl _) hy
    rw [min_eq_right hx.le,min_eq_right hy.le]
    have h := emb_nonnegative m mz c
    rw [hc,m.prod (mul_ne_zero (emb_ne ha) (pow_ne_zero _ xn)) (pow_ne_zero _ yn),
      m.prod (emb_ne ha) (pow_ne_zero _ xn),sq_m m xn,sq_m m yn] at h
    exact h

theorem factors_exists (g : Curve L) (m : Measure L) (mz : m.val 0 = 0)
    (ha : g.a ≠ 0) (rn : resultant g.f g.h 5 4 ≠ 0) : Nonempty (Factors g m) := by
  let a := emb L g.a
  let F := g.f.map (emb L)
  have an : a ≠ 0 := emb_ne ha
  obtain ⟨x,y,hb,hc⟩ := split4 a (emb L g.b) (emb L g.c) an
  have hh : g.h.map (emb L) = C a*((X-C x)^2*(X-C y)^2) := by
    simp only [Curve.h,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_C,Polynomial.map_X]
    exact factor4 _ _ _ _ _ hb hc
  have fd : F.natDegree ≤ 5 := by
    apply natDegree_map_le.trans
    unfold Curve.f
    compute_degree
  have er : emb L (resultant g.f g.h 5 4) = a^5 * (F.eval x)^2 * (F.eval y)^2 := by
    rw [← resultant_map_map,hh]
    exact res4 a x y F fd
  have nn := emb_ne rn
  rw [er] at nn
  have fx : F.eval x ≠ 0 := by intro e; rw [e,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul] at nn; contradiction
  have fy : F.eval y ≠ 0 := by intro e; rw [e,zero_pow (by decide : 2 ≠ 0),mul_zero] at nn; contradiction
  let V := m.val a + 2*min 0 (m.val x) + 2*min 0 (m.val y)
  let t : Fin 4 → Ext L := ![x,x,y,y]
  have cases' (j : Fin 4) : t j = x ∨ t j = y := by
    fin_cases j <;> simp [t]
  have sumt (f : Ext L → ℝ) : ∑ j, f (t j) = 2*f x + 2*f y := by
    rw [Fin.sum_univ_four]
    change f x + f x + f y + f y = _
    ring
  refine ⟨⟨t,V,scale_nonnegative m mz ha hb hc,?_,?_,?_,?_,?_⟩⟩
  · rw [ite_eq_right ha,← m.pol ha]
    change V ≤ m.val a
    unfold V
    linarith [min_le_left (0:ℝ) (m.val x),min_le_left (0:ℝ) (m.val y)]
  · intro j
    rw [hh]
    rcases cases' j with e|e <;> rw [e] <;> simp
  · intro j
    change F.eval (t j) ≠ 0
    rcases cases' j with e|e
    · rwa [e]
    · rwa [e]
  · rw [← m.pol rn,er,m.prod (mul_ne_zero (pow_ne_zero _ an) (pow_ne_zero _ fx)) (pow_ne_zero _ fy),
      m.prod (pow_ne_zero _ an) (pow_ne_zero _ fx), five_m m an,sq_m m fx,sq_m m fy,
      sumt (fun z => m.val ((g.f.map (emb L)).eval z) - 5*min 0 (m.val z))]
    unfold V F
    ring
  · intro p hp
    have e : emb L (g.h.eval p) = a * ((emb L p+x)^2 * (emb L p+y)^2) := by
      rw [← eval_map_apply,hh]
      simp only [eval_mul,eval_C,eval_pow,eval_add,eval_X,sub_eq_add_neg,CharTwo.neg_eq]
    have hn := emb_ne hp
    rw [e] at hn
    have nx : emb L p+x ≠ 0 := by intro z; simp [z] at hn
    have ny : emb L p+y ≠ 0 := by intro z; simp [z] at hn
    rw [← m.pol hp,e,m.prod an (mul_ne_zero (pow_ne_zero _ nx) (pow_ne_zero _ ny)),
      m.prod (pow_ne_zero _ nx) (pow_ne_zero _ ny),sq_m m nx,sq_m m ny,
      sumt (fun z => max 0 (m.val (emb L p + z)))]
    unfold V
    linarith [add_order m mz p x nx,add_order m mz p y ny]

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end

