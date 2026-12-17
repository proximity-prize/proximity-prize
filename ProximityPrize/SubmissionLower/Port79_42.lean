import ProximityPrize.SubmissionLower.Pack_K1_14_3_2_7Proof
import ProximityPrize.SubmissionLower.Assemble

/-!
Allocation 01, §9. A derivative or a single companion for many retained
surfaces. All orders below are symbolic powers in the native coefficient
field. The proper mixed cut is a separate input. No old message predicate
is used.
-/

namespace Koala6979.Part42

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6977.HigherDetect (Sym pderiv_sym sym_iff PrimeCases curved_of_cases)

abbrev supportSize:ℕ:=1911342284634230
abbrev sourceMass:ℕ:=512981794743002842
abbrev bank:Shape:= ⟨32160,13920,4320⟩

/-- Positive layers only. -/
def mass (d:ℕ → ℕ) (k:ℕ):= ∑ i ∈ range k,d (i+1)

private theorem mass_succ (d:ℕ → ℕ) (k:ℕ) :
    mass d (k+1) = mass d k + d (k+1):=by
  unfold mass
  rw [Finset.sum_range_succ]

/-- Cross-multiplied adjacent loss comparison for two transverse variables.
At index i+1 this says (i+1) times the next loss is at most (i+2)
times the previous loss. -/
def TwoLoss (d:ℕ → ℕ) (k:ℕ):Prop:=
  ∀ i:ℕ,i+1 < k →
    (i+1)*d (i+1) + (i+2)*d (i+1) ≤ (i+1)*d (i+2) + (i+2)*d i

/-- Summation without a rational Hilbert function or division by k. -/
theorem head_bound {d:ℕ → ℕ} {k s:ℕ} (h0:d 0 = s) (hl:TwoLoss d k) :
    3 * mass d k + (k+2)*s ≤ 3*k*s + (k+2)*d k:=by
  have step: ∀ i:ℕ,i < k → (i+2)*d i ≤ 2*s + i*d (i+1):=by
    intro i
    induction i with
    | zero => intro _; simpa using Nat.mul_le_mul_left 2 h0.le
    | succ i ih =>
      intro hi
      nlinarith only [ih (by omega),hl i hi]
  suffices h: ∀ j:ℕ,j ≤ k →
      3 * mass d j + (j+2)*s ≤ 3*j*s + (j+2)*d j from h k le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    simp [mass,h0]
  | succ j ih =>
    intro hj
    rw [mass_succ]
    nlinarith only [ih (by omega),step j hj]

/-- Both choices of simultaneous order in allocation 01. -/
def OrderCase (loss r:ℕ):Prop:=
  (loss = 3 ∧ r = 399) ∨ (loss = 14 ∧ r = 382)

theorem force_order {d:ℕ → ℕ} {loss r:ℕ} (hc:OrderCase loss r)
    (h0:d 0 = supportSize) (hmono:Antitone d) (hl:TwoLoss d r)
    (hs:sourceMass ≤ loss * supportSize + mass d 32160) :
    0 < d r:=by
  have hr:r ≤ 32160:=by unfold OrderCase at hc; omega
  have hh:=head_bound h0 hl
  by_contra hn
  have hz:d r = 0:=by omega
  have he: ∀ j:ℕ,mass d (r+j) = mass d r:=by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have:d (r+j+1) ≤ d r:=hmono (by omega)
      rw [Nat.add_succ,mass_succ,ih,show d (r+j+1) = 0 by omega,add_zero]
  obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le hr
  have heq:mass d 32160 = mass d r:=by rw [hj,he]
  rw [heq] at hs
  rw [hz,mul_zero] at hh
  unfold OrderCase at hc
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num [supportSize,sourceMass] at hh hs <;> omega

/-- Threshold, layer for the companion, and end of the prefix. -/
def Regime (m u k:ℕ):Prop:=
  (m = 355 ∧ u = 256 ∧ k = 352) ∨ (m = 320 ∧ u = 244 ∧ k = 344)

abbrev denom:ℕ:=2 * 131^3
def width (m u i:ℕ):ℕ:=101794 - (i+1-u)*m

private theorem fifth_step {m x y:ℕ} (h:x = 0 ∨ x + m ≤ y) :
    5*m*x^4 + x^5 ≤ y^5:=by
  rcases h with rfl | h
  · simp
  · refine le_trans ?_ (Nat.pow_le_pow_left h 5)
    ring_nf
    omega

/-- Bound the tail by a telescoping fifth difference. -/
private theorem tail_bound {d:ℕ → ℕ} {m u k:ℕ} (hu:u ≤ k)
    (hcap: ∀ i,u ≤ i → i ≤ 32160 → denom * d i ≤ 81 * (width m u i)^4)
    (j:ℕ) (hj:k+j ≤ 32160) :
    5*m*denom * mass d (k+j) + 81 * (width m u (k+j))^5 ≤
    5*m*denom * mass d k + 81 * (width m u k)^5:=by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have hw:width m u (k+j+1) = 0 ∨ width m u (k+j+1) + m ≤ width m u (k+j):=by
      unfold width
      rw [show k+j+1+1-u = (k+j+1-u)+1 by omega,Nat.add_mul,Nat.one_mul]
      omega
    have hs:5*m*denom * d (k+j+1) + 81 * (width m u (k+j+1))^5 ≤
        81 * (width m u (k+j))^5:=by
      rw [mul_assoc (5*m) denom]
      refine (Nat.add_le_add (Nat.mul_le_mul_left (5*m) (hcap (k+j+1) (by omega) hj))
        le_rfl).trans ?_
      calc
        _ = 81 * (5*m*(width m u (k+j+1))^4 + (width m u (k+j+1))^5):=by ring
        _ ≤ _:=Nat.mul_le_mul_left _ (fifth_step hw)
    rw [Nat.add_succ,mass_succ,Nat.mul_add (5*m*denom),add_assoc]
    exact (Nat.add_le_add le_rfl hs).trans (ih (by omega))

/-- Volume alone would allow too much mass. Invoke the loss bound through
k once and the separate quartic bounds strictly after k. -/
theorem companion_gap {d:ℕ → ℕ} {m u k:ℕ} (hc:Regime m u k)
    (h0:d 0 = supportSize) (hl:TwoLoss d k)
    (hs:sourceMass ≤ 3*supportSize + mass d 32160)
    (hcap: ∀ i,u ≤ i → i ≤ 32160 → denom * d i ≤ 81 * (width m u i)^4) :
    False:=by
  unfold Regime at hc
  have hu:u ≤ k:=by omega
  have hk:k ≤ 32160:=by omega
  have hh:=head_bound h0 hl
  have hq:=hcap k hu hk
  have ht:=tail_bound hu hcap (32160-k) (by omega)
  rw [Nat.add_sub_of_le hk] at ht
  have ht' := (Nat.le_add_right _ _).trans ht
  clear ht
  rcases hc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    norm_num [width,denom,supportSize,sourceMass] at hh hs hq ht' <;> omega

section Algebra

abbrev Jets (F:Type) [Field F]:=MvPolynomial (Fin 4) F

variable {F:Type} [Field F]

/-- Same coordinates as the generic shape in Subcase2bCore. -/
def caps (g:Jets F):Shape:= ⟨g.totalDegree,g.weightedTotalDegree Fin.val,g.degreeOf 3⟩

def weight (g:Jets F):ℕ:= (caps g).b + 5 * (caps g).j

def residual (b c:Shape):Shape:= ⟨b.b-c.b,b.j-c.j,b.t-c.t⟩

theorem caps_mul {g h:Jets F} (hg:g ≠ 0) (hh:h ≠ 0) :
    caps (g*h) = (caps g).plus (caps h):=by
  unfold caps K1_13.Shape.plus
  rw [totalDegree_mul_of_isDomain hg hh,weightedTotalDegree_mul _ _ _ hg hh,
    degreeOf_mul_eq hg hh]

private theorem caps_pderiv (g:Jets F) (i:Fin 4) :
    InBox (caps (pderiv i g)) (caps g):=by
  have b:=weightedTotalDegree_pderiv_le (1:Fin 4 → ℕ) i g
  rw [weightedTotalDegree_one,weightedTotalDegree_one] at b
  have t:=weightedTotalDegree_pderiv_le (Pi.single (3:Fin 4) (1:ℕ)) i g
  rw [weightedTotalDegree_piSingle,weightedTotalDegree_piSingle] at t
  exact ⟨b,weightedTotalDegree_pderiv_le Fin.val i g,t⟩

/-- One derivative at a time, dropping at most one unit of local order.
The polynomial may even be zero at intermediate stages. -/
theorem iter_sym {P:Ideal (Jets F)} [P.IsPrime] (i:Fin 4)
    {g:Jets F} {r a:ℕ} (h:Sym P (r+a) g) :
    Sym P r ((pderiv i)^[a] g):=by
  induction a generalizing g with
  | zero => exact h
  | succ a ih =>
    rw [Function.iterate_succ_apply]
    exact ih (pderiv_sym i h)

theorem cancel_unit {P:Ideal (Jets F)} [P.IsPrime] {E g:Jets F} {r:ℕ}
    (hE:E ∉ P) (h:Sym P r (E*g)):Sym P r g:=by
  obtain ⟨s,hs,he⟩:=sym_iff.mp h
  exact sym_iff.mpr ⟨s*E,P.primeCompl.mul_mem hs hE,by rwa [mul_assoc]⟩

private theorem iter_box (i:Fin 4) (g:Jets F) (a:ℕ) :
    InBox (caps ((pderiv i)^[a] g)) (caps g):=by
  induction a with
  | zero => exact ⟨le_rfl,le_rfl,le_rfl⟩
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    have h:=caps_pderiv ((pderiv i)^[a] g) i
    exact ⟨h.1.trans ih.1,h.2.1.trans ih.2.1,h.2.2.trans ih.2.2⟩

variable [CharP F K1.p]

private theorem cast_small {a:ℕ} (ha:0 < a) (hp:a < K1.p) :
    (a:F) ≠ 0:=by
  intro h
  exact (not_le_of_gt hp) (Nat.le_of_dvd ha ((CharP.cast_eq_zero_iff F K1.p a).mp h))

theorem good_partial {f:Jets F} (hf:Prime f) {i:Fin 4}
    (hi:0 < f.degreeOf i) (hp:f.degreeOf i < K1.p) :
    ¬ f ∣ pderiv i f:=by
  have hn:=pderiv_ne_zero_of_natCast_ne_zero i f (cast_small (F:=F) hi hp)
  rintro ⟨g,hg⟩
  have hg0:g ≠ 0:=fun h => hn (by rw [hg,h,mul_zero])
  have h:=degreeOf_pderiv_le_sub_one i f
  rw [hg,degreeOf_mul_eq hf.ne_zero hg0] at h
  omega

/-- Lower the exponent exactly, keeping the new cofactor outside (f).
No condition on the gradient modulo a retained surface is needed. -/
private theorem lower_once {f z:Jets F} {i:Fin 4} {a:ℕ} (hf:Prime f)
    (hi: ¬ f ∣ pderiv i f) (hp:a+1 < K1.p) (hz: ¬ f ∣ z) :
    ∃ y,pderiv i (f^(a+1)*z) = f^a*y ∧ ¬ f ∣ y:=by
  refine ⟨((a+1:ℕ):Jets F) * (pderiv i f * z) + f * pderiv i z,?_,?_⟩
  · rw [pderiv_mul,pderiv_pow,Nat.add_sub_cancel,pow_succ f a]
    ring
  · have hu:IsUnit ((a+1:ℕ):Jets F):=by
      rw [← map_natCast (C:F →+* Jets F)]
      exact (isUnit_iff_ne_zero.mpr (cast_small (F:=F) (Nat.succ_pos a) hp)).map C
    intro hd
    have hm:= (dvd_add_left (dvd_mul_right f (pderiv i z))).mp hd
    exact (hf.dvd_or_dvd (hu.dvd_mul_left.mp hm)).elim hi hz

theorem exact_derivative {f z:Jets F} {i:Fin 4} {a:ℕ} (hf:Prime f)
    (hi: ¬ f ∣ pderiv i f) (hp:a < K1.p) (hz: ¬ f ∣ z) :
    ¬ f ∣ (pderiv i)^[a] (f^a*z):=by
  induction a generalizing z with
  | zero => simpa using hz
  | succ a ih =>
    obtain ⟨y,hy,hn⟩:=lower_once hf hi hp hz
    rw [Function.iterate_succ_apply,hy]
    exact ih (Nat.lt_of_succ_lt hp) hn

/-- E is the whole optional early power (take 1 for the undivided case).
The same Q works for every P outside E. A factor can have order greater
than one along P, so dividing out its power at P would be insufficient. -/
theorem derivative_partner {f E g:Jets F} {a:ℕ}
    (hf:Prime f) (ht:0 < f.degreeOf 3) (htp:f.degreeOf 3 < K1.p)
    (hp:a < K1.p) (hE: ¬ f ∣ E)
    (hd:f^a ∣ E*g) (hn: ¬ f^(a+1) ∣ E*g) (hb:InBox (caps (E*g)) bank) :
    ∃ Q:Jets F,Q ≠ 0 ∧ IsRelPrime f Q ∧ InBox (caps Q) (residual bank (caps E)) ∧
      ∀ (P:Ideal (Jets F)) [P.IsPrime] (r:ℕ),E ∉ P →
        Sym P (r+a) (E*g) → Sym P r Q:=by
  have hr:=hf.irreducible.isRelPrime_iff_not_dvd.mpr hE
  have hdg:f^a ∣ g:=hr.pow_left.dvd_of_dvd_mul_left hd
  have hgood: ¬ f ∣ (pderiv 3)^[a] g:=by
    obtain ⟨z,hz⟩:=hdg
    have hzn: ¬ f ∣ z:=by
      rintro ⟨y,hy⟩
      apply hn
      refine ⟨E*y,?_⟩
      rw [hz,hy,pow_succ]
      ring
    rw [hz]
    exact exact_derivative hf (good_partial hf ht htp) hp hzn
  refine ⟨(pderiv 3)^[a] g,fun h => hgood (by rw [h]; exact dvd_zero f),
    hf.irreducible.isRelPrime_iff_not_dvd.mpr hgood,?_,?_⟩
  · have h0:E*g ≠ 0:=fun h => hn (by rw [h]; exact dvd_zero _)
    rw [caps_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)] at hb
    have hq:=iter_box 3 g a
    simp only [InBox,K1_13.Shape.plus,residual] at hb hq ⊢
    omega
  · intro P hP r he h
    exact iter_sym 3 (cancel_unit he h)

end Algebra

section Volume

variable {F:Type} [Field F]

theorem caps_pow {f:Jets F} (hf:f ≠ 0) (n:ℕ) :
    caps (f^n) = (caps f).scale n:=by
  induction n with
  | zero =>
    rw [pow_zero,← MvPolynomial.C_1]
    simp only [caps,totalDegree_C,weightedTotalDegree_C,degreeOf_C,K1_13.Shape.scale,zero_mul]
  | succ n ih =>
    rw [pow_succ,caps_mul (pow_ne_zero n hf) hf,ih]
    simp only [K1_13.Shape.scale,K1_13.Shape.plus,Nat.succ_mul]

/-- Purely monomial estimate independent of all vanishing conditions. -/
def BoxBound (F:Type) [Field F]:Prop:=
  ∀ (U:Submodule F (Jets F)) (x y:ℕ),x ≤ 32160 → y ≤ 13920 →
    (∀ g ∈ U,g.totalDegree ≤ x ∧ g.weightedTotalDegree Fin.val ≤ y) →
      denom * Module.finrank F U ≤ 81 * (x + 5*y + 34)^4

/-- Discrete slicing. The polynomials below are scaled by 864. -/
private def v0 (m _y:ℤ):=864*m
private def v1 (m y:ℤ):=432*y*(2*m-y)
private def v2 (m y:ℤ):=108*y^2*(2*m-y)
private def v3 (m y:ℤ):=y^3*(24*m-11*y)

private def Slice (k:ℤ) (V U:ℤ → ℤ → ℤ):Prop:=
  (∀ m y,0 ≤ y → y ≤ m → 0 ≤ V m y) ∧
  ∀ m y,k ≤ y → y ≤ m → U (m-1) (y-k) + V (m-1) (y-k) ≤ V m y

private theorem first_slice:Slice 1 v1 v0:=by
  constructor
  · intro m y hy hm
    have h:0 ≤ 2*m-y:=by omega
    unfold v1
    positivity
  · intro m y _ _
    unfold v0 v1
    linarith

private theorem second_slice:Slice 2 v2 v1:=by
  constructor
  · intro m y hy hm
    have h:0 ≤ 2*m-y:=by omega
    unfold v2
    positivity
  · intro m y hy hm
    unfold v1 v2
    linarith only [hy,hm]

private theorem third_slice:Slice 3 v3 v2:=by
  constructor
  · intro m y hy hm
    have h:0 ≤ 24*m-11*y:=by omega
    unfold v3
    positivity
  · intro m y hy hm
    have h:=mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ y-2 by omega)
    unfold v2 v3
    linarith only [h,sq_nonneg (y-3),hy]

/-- Pay one coordinate by differencing the potential across its slices. -/
private theorem slices {α:Type} [DecidableEq α] {k:ℤ} {V U:ℤ → ℤ → ℤ}
    (step:Slice k V U) (hk:1 ≤ k)
    {m y x cost:ℤ} (hx:0 ≤ x) (hc:0 ≤ cost) (hm:y ≤ m)
    {r:ℕ} (hy:k*r ≤ y) {A:ℕ → Finset α}
    (ha: ∀ i < r,cost * ((A i).card:ℤ) ≤ x * U (m-i-1) (y-k*i-k)) :
    cost * (((range r).biUnion A).card:ℤ) ≤ x * V m y:=by
  have hdom (i:ℕ):y-k*i ≤ m-i:=by
    refine sub_le_sub hm ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk (Int.natCast_nonneg i)
  have bound: ∀ n:ℕ,n ≤ r →
      cost * (∑ i ∈ range n,((A i).card:ℤ)) + x * V (m-n) (y-k*n) ≤ x * V m y:=by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hkn:k*((n:ℤ)+1) ≤ y:=
        (mul_le_mul_of_nonneg_left (show (n:ℤ)+1 ≤ r by omega)
          (show 0 ≤ k by omega)).trans hy
      rw [mul_add,mul_one] at hkn
      have h:=step.2 (m-n) (y-k*n) (by omega) (hdom n)
      have hs:=mul_le_mul_of_nonneg_left h hx
      rw [mul_add] at hs
      rw [Finset.sum_range_succ,Nat.cast_succ,show m-((n:ℤ)+1) = m-n-1 by omega,
        show y-k*((n:ℤ)+1) = y-k*n-k by ring,mul_add cost,add_assoc]
      refine le_trans (add_le_add le_rfl ?_) (ih (by omega))
      exact (add_le_add (ha n hn) le_rfl).trans hs
  have hend:=step.1 (m-r) (y-k*r) (sub_nonneg.mpr hy) (hdom r)
  have hcard: (((range r).biUnion A).card:ℤ) ≤ ∑ i ∈ range r,((A i).card:ℤ):=by
    exact_mod_cast (Finset.card_biUnion_le :
      ((range r).biUnion A).card ≤ ∑ i ∈ range r,(A i).card)
  exact (mul_le_mul_of_nonneg_left hcard hc).trans
    ((le_add_of_nonneg_right (mul_nonneg hx hend)).trans (bound r le_rfl))

private def columns (x y:ℕ):Finset (Fin 4 →₀ ℕ):=
  (range (y/3+1)).biUnion fun c =>
    (range ((y-3*c)/2+1)).biUnion fun b =>
      (range (y-3*c-2*b+1)).biUnion fun a =>
        (range (x+1-(a+b+c))).image fun z =>
          Finsupp.equivFunOnFinite.symm ![z,a,b,c]

/-- A linear upper bound on the count of choices of exponent zero,
valid even when x is smaller than y. -/
private theorem columns_volume (x y:ℕ) (M:ℤ)
    (hx: (x:ℤ)+4 ≤ M) (hy: (y:ℤ)+6 ≤ M) :
    864*M * ((columns x y).card:ℤ) ≤ ((x:ℤ)+4) * v3 M ((y:ℤ)+6):=by
  have hX:0 ≤ (x:ℤ)+4:=by omega
  have hC:0 ≤ 864*M:=by omega
  unfold columns
  refine slices (r:=y/3+1) third_slice (by decide) hX hC hy (by omega) ?_
  intro c hc
  refine slices (m:=M-c-1) (y:= (y:ℤ)+6-3*(c:ℤ)-3) (r:= (y-3*c)/2+1)
    second_slice (by decide) hX hC (by omega) (by omega) ?_
  intro b hb
  refine slices (m:=M-c-1-b-1) (y:= (y:ℤ)+6-3*(c:ℤ)-3-2*(b:ℤ)-2)
    (r:=y-3*c-2*b+1) first_slice (by decide) hX hC (by omega) (by omega) ?_
  intro a ha
  have hcard: (((range (x+1-(a+b+c))).image fun z =>
      (Finsupp.equivFunOnFinite.symm ![z,a,b,c]:Fin 4 →₀ ℕ)).card:ℤ) ≤
      ((x+1-(a+b+c):ℕ):ℤ):=
    Int.ofNat_le.mpr (Finset.card_image_le.trans_eq (Finset.card_range _))
  refine (mul_le_mul_of_nonneg_left hcard hC).trans ?_
  unfold v0
  by_cases h:a+b+c ≤ x+1
  · rw [Nat.cast_sub h]
    push_cast
    have hpos:=mul_nonneg (sub_nonneg.mpr hx)
      (show (0:ℤ) ≤ (a:ℤ) + b + c + 3 by omega)
    linarith only [hpos]
  · rw [Nat.sub_eq_zero_of_le (by omega:x+1 ≤ a+b+c),Nat.cast_zero,mul_zero]
    exact mul_nonneg hX (by omega)

/-- Tangency at index = 18*(total + 5*index)/131. -/
private theorem quartic_am (a b:ℤ) (ha:0 ≤ a) (hb:0 ≤ b) :
    256*a*b^3 ≤ 27*(a+b)^4:=by
  have h:=mul_nonneg (sq_nonneg (3*a-b))
    (show 0 ≤ 3*a^2 + 14*a*b + 27*b^2 by positivity)
  linarith only [h]

private theorem volume_optimum (x y n:ℤ) (hx:0 < x) (hy:0 < y)
    (h:864 * max x y * n ≤ x * v3 (max x y) y) :
    2*131^3*n ≤ 81*(x+5*y)^4:=by
  unfold v3 at h
  rcases le_total y x with hxy | hxy
  · rw [max_eq_left hxy] at h
    have h1:864*n ≤ y^3*(24*x-11*y):=by
      refine le_of_mul_le_mul_left ?_ hx
      linarith only [h]
    have h2:=quartic_am (24*x-11*y) (131*y) (by omega) (by omega)
    linarith only [h1,h2]
  · rw [max_eq_right hxy] at h
    have h1:864*n ≤ 13*x*y^3:=by
      refine le_of_mul_le_mul_left ?_ hy
      linarith only [h]
    have h2:=quartic_am (24*x) (120*y) (by omega) (by omega)
    have h3:0 ≤ x*y^3:=by positivity
    linarith only [h1,h2,h3]

private theorem index_lower {g:Jets F} {m:Fin 4 →₀ ℕ} (hm:m ∈ g.support) :
    m 1 + 2*m 2 + 3*m 3 ≤ (caps g).j:=by
  have ht:Finsupp.weight (fun i:Fin 4 => i.val) m ≤ (caps g).j:=
    Finset.le_sup (f:=fun v => Finsupp.weight (fun i:Fin 4 => i.val) v) hm
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (fun _ => by simp),Fin.sum_univ_four] at ht
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,smul_eq_mul,mul_zero,zero_add] at ht
  change m 1 * 1 + m 2 * 2 + m 3 * 3 ≤ (caps g).j at ht
  omega

private theorem supported_columns {x y:ℕ} {g:Jets F}
    (h:g.totalDegree ≤ x ∧ g.weightedTotalDegree Fin.val ≤ y) :
    g.support ⊆ columns x y:=by
  intro m hm
  have hb:m 0 + m 1 + m 2 + m 3 ≤ x:=by
    have ht:= (MvPolynomial.le_totalDegree hm).trans h.1
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_four] at ht
    exact ht
  have hj:m 1 + 2*m 2 + 3*m 3 ≤ y:= (index_lower hm).trans h.2
  simp only [columns,mem_biUnion,mem_range,mem_image]
  refine ⟨m 3,by omega,m 2,by omega,m 1,by omega,m 0,by omega,?_⟩
  ext i
  fin_cases i <;> simp

/-- The box estimate follows by coefficient injection, three discrete
slices and a quartic inequality. This works also for x < y. -/
theorem unrestricted_box_bound (F:Type) [Field F] (U:Submodule F (Jets F)) (x y:ℕ)
    (hb : ∀ g ∈ U,g.totalDegree ≤ x ∧ g.weightedTotalDegree Fin.val ≤ y) :
    denom * Module.finrank F U ≤ 81 * (x + 5*y + 34)^4 := by
  classical
  let D:=columns x y
  let A:U →ₗ[F] (↥D → F):=
    { toFun:=fun g m => g.val.coeff m.val
      map_add' :=by intro g h; funext m; simp
      map_smul' :=by intro c g; funext m; simp }
  have hi:Function.Injective A:=by
    intro g h he
    apply Subtype.ext
    ext m
    by_cases hm:m ∈ D
    · exact congrFun he ⟨m,hm⟩
    · have hz (f:U):f.val.coeff m = 0:=
        MvPolynomial.notMem_support_iff.mp fun hmf =>
          hm (supported_columns (hb _ f.property) hmf)
      exact (hz g).trans (hz h).symm
  have hd:=LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hd
  refine (Nat.mul_le_mul_left denom hd).trans ?_
  have h:=volume_optimum ((x:ℤ)+4) ((y:ℤ)+6) (D.card:ℤ)
    (by omega) (by omega) (columns_volume x y _ (le_max_left _ _) (le_max_right _ _))
  rw [show (x:ℤ)+4 + 5*((y:ℤ)+6) = (x:ℤ) + 5*(y:ℤ)+34 by ring] at h
  unfold denom
  exact_mod_cast h

theorem box_bound (F:Type) [Field F]:BoxBound F :=
  fun U x y _ _ hb => unrestricted_box_bound F U x y hb

theorem divided_rank (U:Submodule F (Jets F))
    (hb: ∀ g ∈ U,InBox (caps g) bank) {D:Jets F} (hn:D ≠ 0)
    (hd: ∀ g ∈ U,D ∣ g) :
    denom * Module.finrank F U ≤ 81 * (101794 - weight D)^4:=by
  by_cases hbot:U = ⊥
  · rw [hbot,finrank_bot,Nat.mul_zero]
    exact Nat.zero_le _
  let L:=LinearMap.mulLeft F D
  let W:=U.comap L
  let M:W →ₗ[F] U:= (L.domRestrict W).codRestrict U (fun g => g.property)
  have hi:Function.Injective M:=by
    intro g h he
    have eq:D*g.val = D*h.val:=congrArg Subtype.val he
    exact Subtype.ext (mul_left_cancel₀ hn eq)
  have hs:Function.Surjective M:=by
    rintro ⟨g,hg⟩
    obtain ⟨q,hq⟩:=hd g hg
    exact ⟨⟨q,by change D*q ∈ U; rwa [← hq]⟩,Subtype.ext hq.symm⟩
  have box (q:Jets F) (hq:q ∈ W) (hne:q ≠ 0) :
      (caps D).b + (caps q).b ≤ 32160 ∧ (caps D).j + (caps q).j ≤ 13920:=by
    have h:=hb (D*q) hq
    rw [caps_mul hn hne] at h
    exact ⟨h.1,h.2.1⟩
  have he: (32160 - (caps D).b) + 5*(13920 - (caps D).j) + 34 =
      101794 - weight D:=by
    obtain ⟨g,hg,hgn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨q,hq⟩:=hd g hg
    have h:=box q (by change D*q ∈ U; rwa [← hq])
      (fun h => hgn (by rw [hq,h,mul_zero]))
    unfold weight
    omega
  rw [← (LinearEquiv.ofBijective M ⟨hi,hs⟩).finrank_eq,← he]
  refine box_bound F W _ _ (Nat.sub_le _ _) (Nat.sub_le _ _) ?_
  intro q hq
  by_cases hne:q = 0
  · simp [hne,MvPolynomial.weightedTotalDegree_zero]
  have h:=box q hq hne
  change (caps q).b ≤ _ ∧ (caps q).j ≤ _
  omega

end Volume

section Layers

variable {F:Type} [Field F] {ι:Type*}
variable {T:Finset ι} {P:ι → Ideal (Jets F)} [∀ i,(P i).IsPrime]

def ranks (V:ℕ → Submodule F (Jets F)) (r:ℕ):=Module.finrank F (V r)

/-- The full vanishing spaces on the retained family. The chosen row
kernel alone need not be closed under coordinate differentiation. -/
structure Layers (T:Finset ι) (P:ι → Ideal (Jets F)) [∀ i,(P i).IsPrime] where
  J:Finset (Fin 4 →₀ ℕ)
  down: ∀ x ∈ J,∀ y,y ≤ x → y ∈ J
  box: ∀ g:Jets F,g.support ⊆ J → InBox (caps g) bank
  V:ℕ → Submodule F (Jets F)
  finite: ∀ i,FiniteDimensional F (V i)
  mem: ∀ g r,g ∈ V r ↔ g.support ⊆ J ∧ ∀ i ∈ T,Sym (P i) r g
  start:ranks V 0 = supportSize
  supply:sourceMass ≤ 3*supportSize + mass (ranks V) 32160

theorem Layers.anti (L:Layers T P):Antitone L.V:=by
  intro a b hab g hg
  obtain ⟨hs,hp⟩:= (L.mem g b).mp hg
  exact (L.mem g a).mpr ⟨hs,fun i hi => Ideal.pow_le_pow_right hab (hp i hi)⟩

theorem Layers.drop (L:Layers T P) (j:Fin 4) {r:ℕ} {g:Jets F}
    (hg:g ∈ L.V (r+1)):pderiv j g ∈ L.V r:=by
  obtain ⟨hs,hp⟩:= (L.mem g (r+1)).mp hg
  refine (L.mem _ _).mpr ⟨?_,fun i hi => pderiv_sym j (hp i hi)⟩
  intro x hx
  refine L.down (x + Finsupp.single j 1) (hs ?_) x le_self_add
  rw [MvPolynomial.mem_support_iff] at hx ⊢
  intro he
  exact hx (by rw [coeff_pderiv,he,zero_mul])

theorem Layers.iter_drop (L:Layers T P) (j:Fin 4) {r a:ℕ} {g:Jets F}
    (hg:g ∈ L.V (r+a)): (pderiv j)^[a] g ∈ L.V r:=by
  induction a generalizing g with
  | zero => exact hg
  | succ a ih =>
    rw [Function.iterate_succ_apply]
    exact ih (L.drop j hg)

/-- A common divisor of layer u propagates with exponent 1+t. -/
theorem Layers.propagate [CharP F K1.p] (L:Layers T P) {u:ℕ}
    {f:Jets F} (hf:Prime f) {j:Fin 4} (hj: ¬ f ∣ pderiv j f)
    (hc: ∀ g ∈ L.V u,f ∣ g) {t:ℕ} (ht:t < K1.p) :
    ∀ g ∈ L.V (u+t),f^(t+1) ∣ g:=by
  induction t with
  | zero => simpa using hc
  | succ t ih =>
    intro g hg
    obtain ⟨z,hz⟩:=ih (Nat.lt_of_succ_lt ht) g (L.anti (Nat.le_succ (u+t)) hg)
    have hdz:f ∣ z:=by
      by_contra h
      have hd:=hc _ (L.iter_drop j (r:=u) (a:=t+1) hg)
      rw [hz] at hd
      exact exact_derivative hf hj ht h hd
    rw [hz,pow_succ f (t+1)]
    exact mul_dvd_mul_left _ hdz

/-- Translation of the public two-direction theorem into natural numbers. -/
theorem loss_of_curved {d:ℕ → ℕ}
    (h:Koala6977.Shadow.Curved (fun n => (d n:ℤ)) 0 766)
    {k:ℕ} (hk:k ≤ 766):TwoLoss d k:=by
  intro i hi
  have hh:=h (i+1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hh
  apply Int.ofNat_le.mp
  push_cast at hh ⊢
  linarith only [hh]

theorem Layers.loss [Infinite F] [CharP F K1.p] (L:Layers T P)
    (hh: ∀ i ∈ T,(P i).height = 2) (hc: ∀ i ∈ T,PrimeCases (P i))
    {k:ℕ} (hk:k ≤ 766):TwoLoss (ranks L.V) k:=by
  let: ∀ i,FiniteDimensional F (L.V i):=L.finite
  refine loss_of_curved ?_ hk
  exact curved_of_cases (p:=K1.p) T P L.J L.down (fun x hx => (L.box x hx).1)
    L.V L.mem hh hc (by decide)

/-- A common full-window equation before any partition into charts. -/
theorem Layers.common_row [Infinite F] [CharP F K1.p] (L:Layers T P)
    (hh: ∀ i ∈ T,(P i).height = 2) (hc: ∀ i ∈ T,PrimeCases (P i)) :
    ∃ H ∈ L.V 399,H ≠ 0:=by
  let: ∀ i,FiniteDimensional F (L.V i):=L.finite
  have hpos:=force_order (d:=ranks L.V) (r:=399) (loss:=3)
    (Or.inl ⟨rfl,rfl⟩) L.start (by intro i j h; exact Submodule.finrank_mono (L.anti h))
    (L.loss hh hc (by decide)) L.supply
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro hz
  rw [ranks,hz,finrank_bot] at hpos
  exact (Nat.lt_irrefl 0) hpos

end Layers

section Companion

open UniqueFactorizationMonoid
variable {F:Type} [Field F] {ι:Type*}
variable {T:Finset ι} {P:ι → Ideal (Jets F)} [∀ i,(P i).IsPrime]

theorem Layers.large_proper [CharP F K1.p] (L:Layers T P)
    {m u k:ℕ} (mode:Regime m u k) (hl:TwoLoss (ranks L.V) k)
    {f:Jets F} (hf:Prime f) (hdeg:f.totalDegree ≤ 32160) (hw:m ≤ weight f) :
    ∃ g ∈ L.V u,¬ f ∣ g:=by
  have hvars:f.vars.Nonempty:=by
    by_contra! he
    have h:=vars_eq_empty_iff_eq_C.mp he
    rw [h] at hw
    simp only [weight,caps,totalDegree_C,weightedTotalDegree_C,mul_zero,add_zero] at hw
    unfold Regime at mode
    omega
  obtain ⟨j,hj⟩:=hvars
  have hsep:=good_partial hf (Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hj))
    ((degreeOf_le_totalDegree f j).trans_lt (hdeg.trans_lt (by decide)))
  by_contra! hall
  apply companion_gap mode L.start hl L.supply
  intro i hi himax
  have hpow:=L.propagate hf hsep hall (t:=i-u)
    ((Nat.sub_le _ _).trans_lt (himax.trans_lt (by decide)))
  rw [Nat.add_sub_of_le hi,show i-u+1 = i+1-u by omega] at hpow
  have hd:=divided_rank (L.V i)
    (fun g hg => L.box g ((L.mem g i).mp hg).1) (pow_ne_zero (i+1-u) hf.ne_zero) hpow
  have hw' :weight (f^(i+1-u)) = (i+1-u)*weight f:=by
    unfold weight
    rw [caps_pow hf.ne_zero]
    simp only [K1_13.Shape.scale]
    ring
  rw [hw'] at hd
  exact hd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.sub_le_sub_left (Nat.mul_le_mul_left (i+1-u) hw) 101794) 4))

/-- Only exclude the prime factors of G. Other common factors of V are
harmless. The zero test includes the case when G is a unit. -/
private theorem avoid_factors [Infinite F] (V:Submodule F (Jets F))
    (hne:V ≠ ⊥) {G:Jets F} (hn:G ≠ 0)
    (h: ∀ f,Prime f → f ∣ G → ∃ g ∈ V,¬ f ∣ g) :
    ∃ Q ∈ V,Q ≠ 0 ∧ IsRelPrime G Q:=by
  classical
  let:StrongNormalizationMonoid (Jets F):=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let S:= (normalizedFactors G).toFinset
  let bad:Option ↥S → Submodule F V
    | none => ⊥
    | some f => ((Ideal.span {f.val}).restrictScalars F).comap V.subtype
  have hproper: ∀ j,bad j ≠ ⊤ :=by
    intro j he
    cases j with
    | none =>
      obtain ⟨g,hg,hg0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hm: (⟨g,hg⟩:V) ∈ bad none:=by rw [he]; trivial
      exact hg0 (congrArg Subtype.val ((Submodule.mem_bot F).mp hm))
    | some f =>
      have hm:f.val ∈ normalizedFactors G:=Multiset.mem_toFinset.mp f.property
      obtain ⟨g,hg,hnd⟩:=h _ (prime_of_normalized_factor f.val hm)
        (dvd_of_mem_normalizedFactors hm)
      have hmem: (⟨g,hg⟩:V) ∈ bad (some f):=by rw [he]; trivial
      exact hnd (Ideal.mem_span_singleton.mp hmem)
  obtain ⟨Q,hQ⟩:=Submodule.exists_forall_notMem_of_forall_ne_top
    (K:=F) (M:=V) bad hproper
  refine ⟨Q.val,Q.property,fun hz => hQ none ((Submodule.mem_bot F).mpr
    (Subtype.ext hz)),(isRelPrime_iff_no_prime_factors hn).mpr ?_⟩
  intro f hfg hfq hf
  obtain ⟨g,hg,ha⟩:=exists_mem_normalizedFactors_of_dvd hn hf.irreducible hfg
  exact hQ (some ⟨g,Multiset.mem_toFinset.mpr hg⟩)
    (Ideal.mem_span_singleton.mpr (ha.dvd_iff_dvd_left.mp hfq))

/-- A single companion against the entire large-factor product, including
all its multiplicities. L uses retained primes only, in both regimes. -/
theorem companion [Infinite F] [CharP F K1.p] (L:Layers T P)
    (hh: ∀ i ∈ T,(P i).height = 2) (hc: ∀ i ∈ T,PrimeCases (P i))
    {m u k:ℕ} (mode:Regime m u k)
    {G:Jets F} (hn:G ≠ 0) (hb:G.totalDegree ≤ 32160)
    (hw: ∀ f,Prime f → f ∣ G → m ≤ weight f) :
    ∃ Q:Jets F,Q ≠ 0 ∧ IsRelPrime G Q ∧ InBox (caps Q) bank ∧
      ∀ i ∈ T,Sym (P i) u Q:=by
  have hk:k ≤ 766:=by unfold Regime at mode; omega
  have hu:u ≤ 399:=by unfold Regime at mode; omega
  obtain ⟨H,hH,hH0⟩:=L.common_row hh hc
  have hne:L.V u ≠ ⊥ :=by
    intro he
    have h:H ∈ L.V u:=L.anti hu hH
    rw [he] at h
    exact hH0 ((Submodule.mem_bot F).mp h)
  obtain ⟨Q,hQ,hQ0,hr⟩:=avoid_factors (L.V u) hne hn
    (fun f hf hd => L.large_proper mode (L.loss hh hc hk) hf
      ((totalDegree_le_of_dvd_of_isDomain hd hn).trans hb) (hw f hf hd))
  obtain ⟨hs,ho⟩:= (L.mem Q u).mp hQ
  exact ⟨Q,hQ0,hr,L.box Q hs,ho⟩

end Companion

section Prices

variable {F:Type} [Field F] {ι:Type*}
variable {T:Finset ι} {P:ι → Ideal (Jets F)} [∀ i,(P i).IsPrime]

/-- Chamber completion for the two equation slots. -/
def slot (x:Shape):Shape:= ⟨max x.b x.j,x.j,min x.t (x.j/3)⟩

theorem top_le_index (f:Jets F):3*(caps f).t ≤ (caps f).j:=by
  have h: (caps f).t ≤ (caps f).j / 3:=by
    change f.degreeOf 3 ≤ _
    rw [MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun m hm => ?_
    have:=index_lower hm
    omega
  omega

private theorem chamber_le_slot {f:Jets F} {x:Shape} (h:InBox (caps f) x) :
    InBox (caps f).chamber (slot x):=by
  have:=top_le_index f
  simp only [InBox,K1_13.Shape.chamber,slot] at h ⊢
  omega

/-- Interface to the independent proper-intersection result (9.1) for
one fixed common chart. Instantiate bill with B_A at that chart. Both
arguments of bill are equation boxes. The two order functions need only
be lower bounds, so we can use localized membership directly. -/
def MixedCut (T:Finset ι) (P:ι → Ideal (Jets F)) [∀ i,(P i).IsPrime]
    (w:ι → ℕ) (bill:Shape → Shape → ℕ):Prop:=
  ∀ f g:Jets F,f ≠ 0 → g ≠ 0 → IsRelPrime f g →
    ∀ x y:Shape,InBox (caps f) x → InBox (caps g) y →
    ∀ a b:ι → ℕ,(∀ i ∈ T,Sym (P i) (a i) f) → (∀ i ∈ T,Sym (P i) (b i) g) →
      1920 * (∑ i ∈ T,a i * b i * w i) ≤ bill (slot x) (slot y)

/-- Adapter for a proof using actual orders and the equation-slot
monotonicity of B_A. Each chart is fixed before varying the pair. -/
theorem mixed_of_orders {w:ι → ℕ} {bill:Shape → Shape → ℕ}
    (ord:ι → Jets F → ℕ)
    (hord: ∀ i ∈ T,∀ f:Jets F,f ≠ 0 → ∀ n,Sym (P i) n f → n ≤ ord i f)
    (pair: ∀ f g:Jets F,f ≠ 0 → g ≠ 0 → IsRelPrime f g →
      1920 * (∑ i ∈ T,ord i f * ord i g * w i) ≤
        bill (caps f).chamber (caps g).chamber)
    (mono: ∀ p p' q q' :Shape,q.j ≤ q.b ∧ 3*q.t ≤ q.j →
      p'.j ≤ p'.b ∧ 3*p'.t ≤ p'.j → InBox p p' → InBox q q' → bill p q ≤ bill p' q') :
    MixedCut T P w bill:=by
  intro f g hf hg hr x y hx hy a b ha hb
  refine le_trans ?_ ((pair f g hf hg hr).trans
    (mono (caps f).chamber (slot x) (caps g).chamber (slot y) ⟨le_max_right _ _,top_le_index g⟩
      (by simp only [slot]; omega) (chamber_le_slot hx) (chamber_le_slot hy)))
  exact Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i hi =>
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (hord i hi f hf _ (ha i hi))
      (hord i hi g hg _ (hb i hi))))

theorem MixedCut.charge {w:ι → ℕ} {bill:Shape → Shape → ℕ}
    (cut:MixedCut T P w bill) {f g:Jets F}
    (hf:f ≠ 0) (hg:g ≠ 0) (hr:IsRelPrime f g)
    {y:Shape} (hy:InBox (caps g) y)
    {a:ι → ℕ} {u:ℕ} (ha: ∀ i ∈ T,Sym (P i) (a i) f)
    (hu: ∀ i ∈ T,Sym (P i) u g) :
    1920*u * (∑ i ∈ T,a i * w i) ≤ bill (slot (caps f)) (slot y):=by
  have h:=cut f g hf hg hr (caps f) y ⟨le_rfl,le_rfl,le_rfl⟩ hy a (fun _ => u) ha hu
  rw [mul_assoc,Finset.mul_sum]
  refine le_trans (le_of_eq ?_) h
  refine congrArg (fun n:ℕ => 1920*n) (Finset.sum_congr rfl fun i _ => ?_)
  ring

/-- Direct price, also after dividing the attaining row by an early power.
Here e is any certified lower bound on layer minus factor exponent. -/
theorem derivative_price [CharP F K1.p] {w:ι → ℕ} {bill:Shape → Shape → ℕ}
    (cut:MixedCut T P w bill)
    {f E g:Jets F} {a e layer:ℕ} {v:ι → ℕ}
    (hf:Prime f) (ht:0 < f.degreeOf 3) (htp:f.degreeOf 3 < K1.p)
    (hp:a < K1.p) (hE: ¬ f ∣ E)
    (hd:f^a ∣ E*g) (hn: ¬ f^(a+1) ∣ E*g) (hb:InBox (caps (E*g)) bank)
    (he:10 < e) (hl:e+a ≤ layer)
    (hunit: ∀ i ∈ T,E ∉ P i)
    (hret: ∀ i ∈ T,Sym (P i) (layer-3) (E*g))
    (hord: ∀ i ∈ T,Sym (P i) (v i) f) :
    1920*(e-3) * (∑ i ∈ T,v i * w i) ≤
      bill (slot (caps f)) (slot (residual bank (caps E))):=by
  obtain ⟨Q,hQ,hr,hbox,hlocal⟩:=derivative_partner hf ht htp hp hE hd hn hb
  refine cut.charge hf.ne_zero hQ hr hbox hord ?_
  intro i hi
  exact hlocal (P i) (e-3) (hunit i hi)
    (Ideal.pow_le_pow_right (show e-3+a ≤ layer-3 by omega) (hret i hi))

/-- Simultaneous price. The partition into charts is arbitrary, and the
same Q is used on every fibre. -/
theorem companion_price [Infinite F] [CharP F K1.p] (L:Layers T P)
    (hh: ∀ i ∈ T,(P i).height = 2) (hc: ∀ i ∈ T,PrimeCases (P i))
    {m u k:ℕ} (mode:Regime m u k)
    {G:Jets F} (hn:G ≠ 0) (hb:G.totalDegree ≤ 32160)
    (hw: ∀ f,Prime f → f ∣ G → m ≤ weight f)
    {v w:ι → ℕ} (hord: ∀ i ∈ T,Sym (P i) (v i) G)
    {β:Type*} [DecidableEq β] (charts:Finset β) (c:ι → β)
    (bill:β → Shape → Shape → ℕ) (hmap: ∀ i ∈ T,c i ∈ charts)
    (cut: ∀ b ∈ charts,MixedCut (T.filter fun i => c i = b) P w (bill b)) :
    1920*u * (∑ i ∈ T,v i * w i) ≤
      ∑ b ∈ charts,bill b (slot (caps G)) (slot bank):=by
  obtain ⟨Q,hQ,hr,hbox,hs⟩:=companion L hh hc mode hn hb hw
  rw [← Finset.sum_fiberwise_of_maps_to hmap,Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb' => ?_
  exact (cut b hb').charge hn hQ hr hbox (fun i hi => hord i (mem_filter.mp hi).1)
    (fun i hi => hs i (mem_filter.mp hi).1)

/-- Sum the big and individual prices using occurrences, so repeated
small factors need no separate multiplicity convention. -/
theorem retained_total {β:Type*} (S:Finset β) (T:Finset ι)
    (v w:ι → ℕ) (a:β → ι → ℕ) (cost:β → ℕ) {big budget r u:ℕ}
    (hr:0 < r) (hu:0 < u)
    (cover: ∀ i ∈ T,r ≤ v i + ∑ j ∈ S,a j i)
    (large:1920*u * (∑ i ∈ T,v i*w i) ≤ big)
    (small: ∀ j ∈ S,1920*u * (∑ i ∈ T,a j i*w i) ≤ cost j)
    (fit:big + ∑ j ∈ S,cost j ≤ budget) :
    (∑ i ∈ T,w i) ≤ budget / (1920*u*r):=by
  apply (Nat.le_div_iff_mul_le (by positivity:0 < 1920*u*r)).mpr
  calc
    _ = 1920*u * (∑ i ∈ T,r*w i):=by rw [← Finset.mul_sum]; ring
    _ ≤ 1920*u * (∑ i ∈ T,(v i + ∑ j ∈ S,a j i)*w i):=
      Nat.mul_le_mul_left _ (sum_le_sum fun i hi => Nat.mul_le_mul_right _ (cover i hi))
    _ = 1920*u * (∑ i ∈ T,v i*w i) + ∑ j ∈ S,1920*u * (∑ i ∈ T,a j i*w i):=by
      simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul]
      rw [mul_add,Finset.sum_comm]
      exact congrArg (fun z => 1920*u * (∑ i ∈ T,v i*w i) + z) (Finset.mul_sum ..)
    _ ≤ _:= (Nat.add_le_add large (Finset.sum_le_sum small)).trans fit

end Prices

section Occupancy

/-- Replacement for both occupancy calls in the common chart comparison.
Fix one label b. Each other label has at least 46018 hits among b's
at most 82628 misses. Every such site is automatically a proper test. -/
theorem piece_capacity {α I:Type*} [DecidableEq α] [Fintype I] [DecidableEq I]
    (Γ:Finset α) (hits:α → Finset I) {u:ℕ}
    (hN:Fintype.card I = 262144) (hu:0 < u)
    (ha: ∀ a ∈ Γ,179497 ≤ (hits a).card)
    (hd: ∀ a ∈ Γ,∀ b ∈ Γ,a ≠ b → (hits a ∩ hits b).card ≤ 133474)
    (ht: ∀ i,(∃ b ∈ Γ,i ∉ hits b) → (Γ.filter fun a => i ∈ hits a).card ≤ u) :
    Γ.card ≤ 2*u:=by
  by_cases h:Γ.Nonempty
  · obtain ⟨b,hb⟩:=h
    let M:=univ \ hits b
    have hM:M.card ≤ 82647:=by
      dsimp only [M]
      rw [card_sdiff_of_subset (subset_univ _),card_univ,hN]
      have:=ha b hb
      omega
    have hlo (a:α) (haa:a ∈ Γ.erase b) :
        46023 ≤ (M.filter fun i => i ∈ hits a).card:=by
      have eq: (M.filter fun i => i ∈ hits a) = hits a \ hits b:=by
        ext i
        simp [M,and_comm]
      rw [eq]
      obtain ⟨hne,ham⟩:=mem_erase.mp haa
      have:=card_sdiff_add_card_inter (hits a) (hits b)
      have:=ha a ham
      have:=hd a ham b hb hne
      omega
    have hhi (i:I) (hi:i ∈ M): ((Γ.erase b).filter fun a => i ∈ hits a).card ≤ u:=
      (card_le_card (filter_subset_filter _ (erase_subset b Γ))).trans
        (ht i ⟨b,hb,(mem_sdiff.mp hi).2⟩)
    have hcount: (Γ.card-1)*46023 ≤ 82647*u:=by
      calc
        _ = ∑ _a ∈ Γ.erase b,(46023:ℕ):=by
          rw [sum_const,card_erase_of_mem hb,smul_eq_mul]
        _ ≤ ∑ a ∈ Γ.erase b,(M.filter fun i => i ∈ hits a).card:=sum_le_sum hlo
        _ = ∑ i ∈ M,((Γ.erase b).filter fun a => i ∈ hits a).card:=by
          simp only [card_filter]
          rw [sum_comm]
        _ ≤ ∑ _i ∈ M,u:=sum_le_sum hhi
        _ ≤ _:=by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right u hM
    omega
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

open ProximityPrize.Benchmark
open scoped Classical

/-- Actual benchmark nodes. In particular the number of hits at a site
with a miss is bounded on this piece, not just on a larger family. -/
theorem message_capacity {α:Type} [DecidableEq α] (Γ:Finset α)
    (s:α → Polynomial K1.K) (w:K1.I → K1.K) {u:ℕ} (hu:0 < u)
    (hdeg: ∀ a ∈ Γ,(s a).natDegree ≤ 133474)
    (hinj:Set.InjOn s (Γ:Set α))
    (hhit: ∀ a ∈ Γ,∃ A:Finset K1.I,179497 ≤ A.card ∧
      ∀ i ∈ A,(s a).eval (K1.node i) = w i)
    (ht: ∀ i,(∃ b ∈ Γ,(s b).eval (K1.node i) ≠ w i) →
      (Γ.filter fun a => (s a).eval (K1.node i) = w i).card ≤ u) :
    Γ.card ≤ 2*u:=by
  classical
  let H (a:α):=univ.filter fun i => (s a).eval (K1.node i) = w i
  apply piece_capacity Γ H IRSProfile.card_index hu
  · intro a ha
    obtain ⟨A,hA,hhitA⟩:=hhit a ha
    exact hA.trans (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,hhitA i hi⟩)
  · intro a ha b hb hne
    have hn:s a - s b ≠ 0:=sub_ne_zero.mpr fun eq => hne (hinj ha hb eq)
    refine (FrobeniusLocator.Strata.root_nodes_card_le K1.node IRSProfile.domain.injective
      (s a - s b) hn (H a ∩ H b) ?_).trans ((Polynomial.natDegree_sub_le _ _).trans
        (max_le (hdeg a ha) (hdeg b hb)))
    intro i hi
    rw [Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).1).2,
      (mem_filter.mp (mem_inter.mp hi).2).2,sub_self]
  · intro i hi
    obtain ⟨b,hb,hm⟩:=hi
    have hn: (s b).eval (K1.node i) ≠ w i:=
      fun he => hm (mem_filter.mpr ⟨mem_univ _,he⟩)
    refine (card_le_card ?_).trans (ht i ⟨b,hb,hn⟩)
    intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp (mem_filter.mp ha).2).2⟩

end Occupancy


end
end Koala6979.Part42
