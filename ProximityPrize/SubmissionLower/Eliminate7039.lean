import ProximityPrize.SubmissionLower.Exceptions7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7039.Projection
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob
open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff)
open Koala7014.Bezout4Cap
open Koala7034
open scoped Classical BigOperators

noncomputable section

/-! Clear the leading coefficient of an equation linear in the second jet.
The congruence is taken before evaluating and never divides by a value at a mark. -/

def ePart (r : ℕ) (f : Poly4) : Poly4 :=
  ∑ m ∈ f.support.filter (fun m => m 2 = r),
    MvPolynomial.monomial (m - Finsupp.single 2 r) (f.coeff m)

lemma sum_ePart_eq (f : Poly4) :
    ∑ r ∈ Finset.range (f.degreeOf 2 + 1), ePart r f * MvPolynomial.X 2 ^ r = f := by
  classical
  have hterm : ∀ r : ℕ,
      ePart r f * MvPolynomial.X 2 ^ r =
        ∑ m ∈ f.support.filter (fun m => m 2 = r), MvPolynomial.monomial m (f.coeff m) := by
    intro r
    rw [ePart, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm2 := (Finset.mem_filter.mp hm).2
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun e => MvPolynomial.monomial e (f.coeff m)) ?_
    ext i
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hi : 2 = i
    · subst hi; simp [hm2]
    · simp [hi]
  simp_rw [hterm]
  rw [← Finset.sum_biUnion]
  · conv_rhs => rw [← f.support_sum_monomial_coeff]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hm, _⟩; exact hm
    · intro hm
      refine ⟨m 2, Nat.lt_succ_of_le ?_, hm, rfl⟩
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hm
  · intro r1 _ r2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    exact hne ((Finset.mem_filter.mp hm1).2.symm.trans (Finset.mem_filter.mp hm2).2)


lemma ePart_cap {d t u w a : ℕ} {q : Poly4} (h : HasCap4 q ((d,t,u,w),a)) (i : ℕ) :
    HasCap4 (ePart i q) (planeCap (d-i) (w-2*i),a) := by
  intro m hm
  rw [ePart, mem_support_iff, coeff_sum] at hm
  obtain ⟨l,hl,hn⟩ := exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨hs,he⟩ := mem_filter.mp hl
  rw [coeff_monomial] at hn
  split_ifs at hn with heq
  · rw [← heq]
    have hc := h l hs
    simp only [Support4Cap, Set.mem_ofPred_eq, planeCap] at hc ⊢
    simp only [Finsupp.tsub_apply,Finsupp.single_apply]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [he] <;> omega
  · exact (hn rfl).elim

lemma deg_cap {q : Poly4} {c : Class4} (h : HasCap4 q c) :
    q.degreeOf 2 ≤ c.1.2.2.1 := by
  rw [degreeOf_eq_sup]
  exact Finset.sup_le fun m hm => (h m hm).2.1

structure Pencil (p : Poly4) (d a : ℕ) : Prop where
  irr : Irreducible p
  deg : p.degreeOf 2 = 1
  cap : HasCap4 p ((d,2,1,2),a)
  pos : 1 ≤ d

variable {p : Poly4} {d a : ℕ}

abbrev leadE (p : Poly4) := ePart 1 p
abbrev rhsE (p : Poly4) := -ePart 0 p

lemma Pencil.expand (h : Pencil p d a) :
    p = leadE p * MvPolynomial.X 2 - rhsE p := by
  have hs := sum_ePart_eq p
  rw [h.deg] at hs
  simpa [sum_range_succ, leadE, rhsE, add_comm] using hs.symm

lemma Pencil.free (h : Pencil p d a) : ¬ p ∣ leadE p := by
  have hc := deg_cap (ePart_cap h.cap 1)
  have hb := deg_cap (ePart_cap h.cap 0)
  change (leadE p).degreeOf 2 ≤ 0 at hc
  change (ePart 0 p).degreeOf 2 ≤ 0 at hb
  have ha : leadE p ≠ 0 := by
    intro he
    have hpb := h.expand
    rw [he,zero_mul,rhsE,zero_sub,neg_neg] at hpb
    rw [← hpb,h.deg] at hb
    omega
  intro hd
  have := degree_le_div 2 ha hd
  rw [h.deg] at this
  omega

def clearE (p : Poly4) (u : ℕ) (q : Poly4) : Poly4 :=
  ∑ i ∈ range (q.degreeOf 2 + 1), ePart i q * rhsE p ^ i * leadE p ^ (u-i)

lemma Pencil.clear_cap (h : Pencil p d a) {D t u w A : ℕ} {q : Poly4}
    (hq : HasCap4 q ((D,t,u,w),A)) :
    HasCap4 (clearE p u q) (planeCap (D+u*(d-1)) w,A+u*a) := by
  apply hasCap4_sum
  intro i hi
  have hi' : i ≤ q.degreeOf 2 := Nat.le_of_lt_succ (mem_range.mp hi)
  have hu : i ≤ u := hi'.trans (deg_cap hq)
  have hm : i ≤ D ∧ 2*i ≤ w := by
    have h1 : q.degreeOf 2 ≤ D := by
      rw [degreeOf_eq_sup]
      exact Finset.sup_le fun m hm => le_trans (Nat.le_add_left _ _) (hq m hm).2.2.2.2
    refine ⟨hi'.trans h1,?_⟩
    have h2 : q.degreeOf 2 ≤ w / 2 := by
      rw [degreeOf_eq_sup]
      apply Finset.sup_le
      intro m hm
      have ht : m 1 + 2*m 2 ≤ w := (hq m hm).2.2.2.1
      omega
    omega
  refine hasCap4_mono ?_ (hasCap4_mul
    (hasCap4_mul (ePart_cap hq i) (hasCap4_pow (hasCap4_neg (ePart_cap h.cap 0)) i))
    (hasCap4_pow (ePart_cap h.cap 1) (u-i)))
  have hd := h.pos
  simp only [leClass4, leCap4, addClass4, addCap4, scaleClass4,scaleCap4,planeCap,
    Nat.sub_zero, Nat.mul_zero, Nat.mul_one, Nat.sub_self, Nat.add_zero, Nat.zero_add]
  have h1 : (u-i)*(d-1) + i*(d-1) = u*(d-1) := by rw [← add_mul,Nat.sub_add_cancel hu]
  have h2 : i*(d-1) + i = i*d := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
  have h3 : (u-i)*a + i*a = u*a := by rw [← add_mul,Nat.sub_add_cancel hu]
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩ <;> omega

lemma Pencil.clear_map (h : Pencil p d a) {R : Type*} [CommRing R] (f : Poly4 →+* R)
    (hf : f p = 0) {u : ℕ} {q : Poly4} (hu : q.degreeOf 2 ≤ u) :
    f (clearE p u q) = f (leadE p)^u * f q := by
  have hr : f (rhsE p) = f (leadE p) * f (MvPolynomial.X 2) := by
    have hx := congrArg f h.expand
    rw [hf,map_sub,map_mul] at hx
    exact (sub_eq_zero.mp hx.symm).symm
  have hsum := congrArg f (sum_ePart_eq q)
  rw [map_sum] at hsum
  rw [clearE,map_sum,← hsum,Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hle := (Nat.le_of_lt_succ (mem_range.mp hi)).trans hu
  simp only [map_mul,map_pow,hr,mul_pow]
  conv_rhs => lhs; rw [← Nat.add_sub_of_le hle,pow_add]
  ring

lemma Pencil.clear_ne (h : Pencil p d a) {u : ℕ} {q : Poly4} (hu : q.degreeOf 2 ≤ u)
    (hnd : ¬p ∣ q) : clearE p u q ≠ 0 := by
  let I : Ideal Poly4 := Ideal.span {p}
  let f := Ideal.Quotient.mk I
  have hf : f p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  intro h0
  have he := @Pencil.clear_map p d a h (Poly4 ⧸ I) _ f hf u q hu
  rw [h0,map_zero,← map_pow,← map_mul] at he
  have hd : p ∣ leadE p ^ u * q := Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp he.symm)
  exact h.free (h.irr.prime.dvd_of_dvd_pow ((h.irr.prime.dvd_or_dvd hd).resolve_right hnd))

end
end Koala7039.Projection
