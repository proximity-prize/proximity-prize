import ProximityPrize.SubmissionLower.TwoSeeds7039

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

structure WidePole (p : Poly4) (d a : ℕ) : Prop where
  irr : Irreducible p
  deg : p.degreeOf 2 = 1
  cap : HasCap4 p ((d,3,1,3),a)
  pos : 1 ≤ d

structure Triad (p : Poly4) (d a : ℕ) : Prop extends WidePole p d a where
  slope : (exactClass4 p).1.2.2.2 = 3

lemma Pencil.wide {p : Poly4} {d a : ℕ} (h : Pencil p d a) : WidePole p d a :=
  ⟨h.irr,h.deg,hasCap4_mono (c1 := ((d,2,1,2),a)) ⟨⟨le_rfl,by exact Nat.le_succ 2,le_rfl,by exact Nat.le_succ 2⟩,le_rfl⟩ h.cap,h.pos⟩

variable {p : Poly4} {d a : ℕ}

lemma WidePole.expand (h : WidePole p d a) :
    p = leadE p * MvPolynomial.X 2 - rhsE p := by
  have hs := sum_ePart_eq p
  rw [h.deg] at hs
  simpa [sum_range_succ, leadE, rhsE, add_comm] using hs.symm

lemma WidePole.free (h : WidePole p d a) : ¬ p ∣ leadE p := by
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

lemma WidePole.clear_cap (h : WidePole p d a) {D t u w A : ℕ} {q : Poly4}
    (hq : HasCap4 q ((D,t,u,w),A)) :
    HasCap4 (clearE p u q) (planeCap (D+u*(d-1)) (w+u),A+u*a) := by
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
    Nat.sub_zero, Nat.mul_zero, Nat.mul_one, Nat.sub_self, show (3:ℕ)-2*1 = 1 by decide, show (3:ℕ)-2*0 = 3 by decide, Nat.add_zero, Nat.zero_add]
  have h1 : (u-i)*(d-1) + i*(d-1) = u*(d-1) := by rw [← add_mul,Nat.sub_add_cancel hu]
  have h2 : i*(d-1) + i = i*d := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
  have h3 : (u-i)*a + i*a = u*a := by rw [← add_mul,Nat.sub_add_cancel hu]
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩ <;> omega

lemma WidePole.clear_map (h : WidePole p d a) {R : Type*} [CommRing R] (f : Poly4 →+* R)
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

lemma WidePole.clear_ne (h : WidePole p d a) {u : ℕ} {q : Poly4} (hu : q.degreeOf 2 ≤ u)
    (hnd : ¬p ∣ q) : clearE p u q ≠ 0 := by
  let I : Ideal Poly4 := Ideal.span {p}
  let f := Ideal.Quotient.mk I
  have hf : f p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  intro h0
  have he := @WidePole.clear_map p d a h (Poly4 ⧸ I) _ f hf u q hu
  rw [h0,map_zero,← map_pow,← map_mul] at he
  have hd : p ∣ leadE p ^ u * q := Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp he.symm)
  exact h.free (h.irr.prime.dvd_of_dvd_pow ((h.irr.prime.dvd_or_dvd hd).resolve_right hnd))

variable {D t u w A B m g : ℕ}

lemma Triad.project (h : Triad p d a) {H : Poly5} (hB : H.natDegree ≤ B)
    (hc : ∀ i, HasCap4 (H.coeff i) ((D,t,u,w),A))
    (hn : ∃ i, ¬p ∣ H.coeff i) :
    ∃ Q : Poly4, Q ≠ 0 ∧ box Q ≤ ⟨D+u*(d-1),w+u,B,A+u*a⟩ ∧
      ∀ (J : Fin 4 → BaseField), eval J p = 0 → ∀ r : ℕ,
        eval J (specFrob (Polynomial.hasseDeriv r H)) = 0 →
        eval (spin J) (hasseZ4 r Q) = 0 := by
  let f := planes p u H
  let Q := assemble B f
  have hf (i : ℕ) : box (f i) ≤ ⟨D+u*(d-1),w+u,0,A+u*a⟩ :=
    turn_bound (h.clear_cap (hc i))
  have hfree (i : ℕ) : IsZFree (f i) := fun m hm =>
    Nat.eq_zero_of_le_zero ((box_mem hm).2.2.1.trans (hf i).2.2.1)
  have hz (i : ℕ) (hi : B < i) : f i = 0 := by
    simp [f,planes,Polynomial.coeff_eq_zero_of_natDegree_lt (hB.trans_lt hi),clearE,ePart]
  have he (i : ℕ) : zCoeff i Q = f i := assembled hfree hz i
  refine ⟨Q,?_,assemble_box hf hz,?_⟩
  · obtain ⟨i,hi⟩ := hn
    have hk : (H.coeff i).degreeOf 2 ≤ u := deg_cap (hc i)
    intro h0
    have h1 : f i = 0 := by rw [← he i,h0];simp [zCoeff]
    exact h.clear_ne hk hi (rename_injective _ turn.injective (h1.trans (map_zero _).symm))
  intro J hp r hv
  have hc' (i : ℕ) : eval (spin J) (f i) = eval J (leadE p) ^ u * eval J (H.coeff i) :=
    (spin_eval (deg_cap (h.clear_cap (hc i))) J).trans
      (h.clear_map (eval J) hp (deg_cap (hc i)))
  exact emitAt (q := Q) (H := H) J p7000 (eval J (leadE p)^u) r
    (fun i => (congrArg (eval (spin J)) (he i)).trans (hc' i)) hv

lemma Triad.equation (h : Triad p d a) (ha : 1 ≤ p.degreeOf 3) {h0 k : ℕ}
    {u del} (M : P1.ModelAt h0 u del) {Γ : Finset K} (F : P1.FamilyAt k M Γ) :
    ∃ P : Poly4, P ≠ 0 ∧ box P ≤ ⟨d+(d-1),4,a,a⟩ ∧
      ∀ γ ∈ Γ, eval (jetPoint M F γ) p = 0 →
        eval (spin (jetPoint M F γ)) P = 0 := by
  obtain ⟨hd,hc⟩ := swapZVConj_hasCap4 h.cap
  obtain ⟨i,hi⟩ := Koala7000.StaticDiff.exists_zCoeff_ne_zero h.irr.ne_zero
  have hn : (swapZVConj p).coeff i ≠ 0 := by
    rw [coeff_swapZVConj]
    exact fun he => hi (MvPolynomial.map_injective _ σB.injective (he.trans (map_zero _).symm))
  have hnd : ¬ p ∣ (swapZVConj p).coeff i := by
    intro hdv
    have hs : p.degreeOf 3 ≤ 0 :=
      (degree_le_div 3 hn hdv).trans (leClass4_exactClass4_of_hasCap4 (hc i)).2
    omega
  obtain ⟨P,hP,hc',hv⟩ := h.project hd hc ⟨i,hnd⟩
  refine ⟨P,hP,by simpa only [one_mul,zero_add] using hc',?_⟩
  intro γ hγ hp
  have h1 := aeval_jetPoint_specFrob_swapZVConj M F hγ p
  change eval (jetPoint M F γ) (specFrob (swapZVConj p)) = σB (eval (jetPoint M F γ) p) at h1
  rw [hp,map_zero] at h1
  have he := hv _ hp 0 (by simpa only [Polynomial.hasseDeriv_zero'] using h1)
  rwa [hasseZ4_zero] at he

lemma Triad.partner (h : Triad p d a) (ha : p.degreeOf 3 = a)
    (hp : 1 ≤ a) (hlt : a < p7000)
    {pts : (Fin 4 → BaseField) → Prop} (src : Supply D t u w A B m g pts)
    (hfirst : u ≤ m ∨ 3*(m+1) > w ∨ A < (m+1)*a) :
    ∃ Q : Poly4, Q ≠ 0 ∧ box Q ≤ ⟨D+u*(d-1),w+u,B,A+u*a⟩ ∧
      ∀ J, pts J → eval J p = 0 → ∀ j ≤ g, eval (spin J) (hasseZ4 j Q) = 0 := by
  obtain ⟨H,hH,hB,hc,hv⟩ := src.witness
  obtain ⟨i,hi⟩ : ∃ i, H.coeff i ≠ 0 := by
    by_contra! hb
    exact hH (Polynomial.ext fun i => by rw [hb,Polynomial.coeff_zero])
  have hnd : ¬p^(m+1) ∣ H.coeff i := by
    intro hz
    rcases hfirst with hu|hw|he
    · have hs := (degree_le_div 2 hi hz).trans (deg_cap (hc i))
      rw [degreeOf_pow_eq _ _ _ h.irr.ne_zero, h.deg, mul_one] at hs
      change m+1 ≤ u at hs
      omega
    · have hs := (leClass4_trans (exactClass4_le_of_dvd hi hz)
        (leClass4_exactClass4_of_hasCap4 (hc i))).1.2.2.2
      rw [exactClass4_pow h.irr.ne_zero] at hs
      change (m+1)*(exactClass4 p).1.2.2.2 ≤ w at hs
      rw [h.slope] at hs
      omega
    · have hs := (degree_le_div 3 hi hz).trans
        (leClass4_exactClass4_of_hasCap4 (hc i)).2
      rw [degreeOf_pow_eq _ _ _ h.irr.ne_zero,ha] at hs
      exact he.not_ge hs
  obtain ⟨l,hl,hn⟩ := escape hi h.irr (ha.symm ▸ hp) (ha.symm ▸ hlt) hnd
  have hd : (hasseZ5 l H).natDegree ≤ B := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_hasseZ5, Polynomial.coeff_eq_zero_of_natDegree_lt (hB.trans_lt hj),map_zero]
  have hca (j : ℕ) : HasCap4 ((hasseZ5 l H).coeff j) ((D,t,u,w),A) := by
    rw [coeff_hasseZ5]
    exact hasCap4_mono (c1 := ((D,t,u,w),A-l)) ⟨leCap4_refl _,Nat.sub_le _ _⟩ (hasCap4_hasseZ4 l (hc j))
  obtain ⟨Q,hQ,hcQ,he⟩ := h.project hd hca ⟨i,by rwa [coeff_hasseZ5]⟩
  exact ⟨Q,hQ,hcQ,fun J hJ hp j hj => he J hp j (hv J hJ l hl j hj)⟩

end
end Koala7039.Projection
