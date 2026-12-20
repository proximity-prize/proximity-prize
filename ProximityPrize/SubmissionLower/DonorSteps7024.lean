import ProximityPrize.SubmissionLower.LatePay7024

/-! Each factor surviving a row uses at least g+1 copies of its class.
An exceptional factor is removed from each row's available class. -/

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7024
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (Poly4 p7000)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.MiddleBanks (WindowCert)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024.Contact
open scoped Classical

noncomputable section

structure Donors (W : WindowCert) (A : Finset K) (J : K → Ideal Poly4) where
  G : Fin 10 → Poly4
  ne : ∀ i, G i ≠ 0
  cap : ∀ i, HasCap4 (G i) (rowClass4 (W.ones i))
  van : ∀ i r, r ≤ (W.ones i).g → ∀ γ ∈ A, hasseZ4 r (G i) ∈ J γ
  slope : ∀ p, Irreducible p → 1 ≤ (exactClass4 p).1.2.1 →
    (exactClass4 p).1.2.1 < p7000 → (exactClass4 p).1.2.2.1 = 0 →
    ∃ q : Poly4, ¬p ∣ q ∧
      HasCap4 q (((exactClass4 p).1.1,(exactClass4 p).1.2.1+1,1,(exactClass4 p).1.2.2.2+1),
        (exactClass4 p).2) ∧ ∀ γ ∈ A, p ∈ J γ → q ∈ J γ
  good : common W

variable {W : WindowCert} {A : Finset K} {J : K → Ideal Poly4} (D : Donors W A J)
variable (f : Factors (D.G 4))

def heavy (W : WindowCert) {P : Poly4} (F : Factors P) := F.s.filter fun p =>
  1 ≤ p.degreeOf 3 ∧ 1 ≤ (exactClass4 p).1.2.1 ∧ order W ≤ F.m p

def through : ℕ → Finset Poly4
  | 0 => heavy W f
  | j+1 => (through j).filter fun p =>
      1 ≤ (exactClass4 p).1.2.2.1 ∧ ∀ r ≤ (W.ones (later j)).g, p ∣ hasseZ4 r (D.G (later j))

lemma through_mono : Antitone (through D f) := by
  refine antitone_nat_of_succ_le fun j => ?_
  rw [through]
  exact Finset.filter_subset _ _

lemma through_sub (j : ℕ) : through D f j ⊆ heavy W f :=
  through_mono D f (Nat.zero_le j)

lemma through_f (j : ℕ) : through D f j ⊆ f.s :=
  (through_sub D f j).trans (Finset.filter_subset _ _)

lemma through_ne (j : ℕ) : ∀ p ∈ through D f j, p ≠ 0 :=
  fun p hp => (f.irr p (through_f D f j hp)).ne_zero

lemma base_class {p : Poly4} (hp : p ∈ f.s) :
    leClass4 (exactClass4 p) (base W) :=
  leClass4_trans (exactClass4_le_of_dvd (D.ne 4) (f.dvd hp))
    (leClass4_exactClass4_of_hasCap4 (D.cap 4))

lemma seed_lt {p : Poly4} (hp : p ∈ f.s) : p.degreeOf 3 < p7000 :=
  lt_of_le_of_lt (base_class D f hp).2 D.good.2.2.2.2.1

lemma slope_lt {p : Poly4} (hp : p ∈ f.s) : (exactClass4 p).1.2.1 < p7000 :=
  lt_of_le_of_lt ((chamber4_exactClass4 p).2.1.trans (base_class D f hp).1.1)
    (D.good.2.2.1 4).2.2.2.2

lemma inherits {j : ℕ} {p : Poly4} (hp : p ∈ through D f (j+1)) :
    p ^ ((W.ones (later j)).g+1) ∣ D.G (later j) := by
  have hf := through_f D f _ hp
  have ha := (Finset.mem_filter.mp (through_sub D f _ hp)).2.1
  rw [through] at hp
  exact pow_dvd_of_forall_hasseZ4_dvd (f.irr p hf) ha (seed_lt D f hf) _ _
    (Finset.mem_filter.mp hp).2.2

lemma full_pow {p : Poly4} (hp : p ∈ heavy W f) : p ^ order W ∣ D.G 4 := by
  obtain ⟨hs,_,_,hm⟩ := Finset.mem_filter.mp hp
  exact (pow_dvd_pow _ hm).trans (f.power hs)

lemma vol_div {S : Finset Poly4} (hs : S ⊆ f.s) (i : Fin 10) (n : ℕ)
    (hn : 0 < n) (hd : ∀ p ∈ S, p ^ n ∣ D.G i) :
    leClass4 (volume S) (divClass (rowClass4 (W.ones i)) n) := by
  refine of_coord_le fun k => ?_
  rw [coord_div,coord_vol _ (fun p hp => (f.irr p (hs hp)).ne_zero),
    Nat.le_div_iff_mul_le hn,mul_comm]
  exact mass_dvd f hs (D.ne i) (D.cap i) n hd k

lemma start_bound :
    leClass4 (volume (heavy W f)) (trim (divClass (base W) (order W))) :=
  trim_upper (vol_ch _) (vol_div D f (Finset.filter_subset _ _) 4 (order W) (Nat.succ_pos _)
    (fun _ hp => full_pow D f hp))

lemma start_remaining {e : Reserve} {E : Finset Poly4} (he : E ⊆ heavy W f)
    (hl : leClass4 (debit W e) (volume E)) :
    leClass4 (volume (heavy W f \ E)) (remaining W e 0) := by
  rw [remaining]
  refine trim_upper (vol_ch _) (of_coord_le fun i => ?_)
  have hd := vol_diff (through_ne D f 0) he i
  have ha := coord_le (start_bound D f) i
  have hb := coord_le hl i
  rw [coord_sub]
  change coord5 (volume (heavy W f \ E)) i + _ = coord5 (volume (heavy W f)) i at hd
  omega

lemma remainder_bound {e : Reserve} {E : Finset Poly4} (he : E ⊆ through D f 5)
    (hloss : leClass4 (debit W e) (volume E)) :
    ∀ j ≤ 5, leClass4 (volume (through D f j \ E)) (remaining W e j) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact start_remaining D f (he.trans (through_sub D f 5)) hloss
  | succ j ih =>
    intro hj
    have hpre := ih (by omega)
    have hsub : through D f (j+1) \ E ⊆ through D f j \ E := by
      intro p hp
      exact Finset.mem_sdiff.mpr ⟨through_mono D f (Nat.le_succ _) (Finset.mem_sdiff.mp hp).1,
        (Finset.mem_sdiff.mp hp).2⟩
    have hstep := leClass4_trans (vol_mono
      (fun p hp => through_ne D f j p (Finset.mem_sdiff.mp hp).1) hsub) hpre
    have hcap := vol_div D f (through_f D f (j+1)) (later j) ((W.ones (later j)).g+1)
      (Nat.succ_pos _) (fun _ hp => inherits D f hp)
    rw [remaining]
    refine trim_upper (vol_ch _) (of_coord_le fun i => ?_)
    rw [coord_min,coord_sub]
    refine le_min (coord_le hstep i) ?_
    have hdiff := vol_diff (through_ne D f (j+1)) (he.trans (through_mono D f hj)) i
    have hlow := coord_le hloss i
    have hhigh := coord_le hcap i
    omega

/-- Away from the reserved primes, their product has order zero at the mark.
Dividing it out preserves
the vanishing of all coefficients through the prescribed index. -/
lemma strip_vanishing {S : Ideal Poly4} (hS : S.IsPrime) {facZ Q : Poly4}
    (hn : facZ ∉ S) {g : ℕ} (h : ∀ i ≤ g, hasseZ4 i (facZ * Q) ∈ S) :
    ∀ i ≤ g, hasseZ4 i Q ∈ S := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_contra he
    have hq : Leading hasseZ4 S Q i :=
      ⟨fun j hj => ih j hj (hj.le.trans hi),he⟩
    have hz := leading_zero hasseZ4 hasseZ4_zero hn
    have hprod := leading_mul hasseZ4 hasseZ4_mul hS hz hq
    exact hprod.2 (h _ (by omega))

/-- The quotient of donor j by the reserved product raised to order g+1. -/
lemma cut_row {j : ℕ} (hj : j < 5) {e : Reserve} {E : Finset Poly4}
    (hE : E ⊆ through D f 5) (hl : leClass4 e.loss (volume E)) (hr : W.residual = false) :
    ∃ facZ Q : Poly4, D.G (later j) = facZ * Q ∧ HasCap4 Q (laterCap W e j) ∧
      ∀ S : Ideal Poly4, S.IsPrime → (∀ p ∈ E, p ∉ S) → facZ ∉ S := by
  let m := (W.ones (later j)).g+1
  let facZ := ∏ p ∈ E, p ^ m
  have hsub := hE.trans (through_f D f 5)
  have hn : ∀ p ∈ E, p ≠ 0 := fun p hp => (f.irr p (hsub hp)).ne_zero
  have hd : facZ ∣ D.G (later j) := f.prod_dvd hsub (fun _ => m)
    (fun p hp => inherits D f (through_mono D f hj (hE hp)))
  obtain ⟨Q,hq⟩ := hd
  have hne : facZ * Q ≠ 0 := hq ▸ D.ne (later j)
  have hz : leClass4 (scaleClass4 m e.loss) (exactClass4 facZ) := by
    refine of_coord_le fun i => ?_
    change _ ≤ coord5 (mass E (fun _ => m)) i
    rw [coord_scale,coord_mass _ _ hn,← Finset.mul_sum,← coord_vol E hn]
    exact Nat.mul_le_mul_left _ (coord_le hl i)
  have hcap := leClass4_exactClass4_of_hasCap4 (D.cap (later j))
  rw [hq,exactClass4_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)] at hcap
  refine ⟨facZ,Q,hq,hasCap4_mono ?_ (hasCap4_exactClass4 Q),?_⟩
  · refine trim_upper (chamber4_exactClass4 _) (of_coord_le fun i => ?_)
    have h1 := coord_le hcap i
    have h2 := coord_le hz i
    rw [coord_add] at h1
    rw [coord_sub]
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
    change _ ≤ _ - coord5 (scaleClass4 m e.loss) i
    omega
  · intro S hS hp
    have h0 := leading_prod hasseZ4 hasseZ4_zero hasseZ4_mul hS E
      (fun _ => m) (fun _ => 0) (fun p he => leading_zero hasseZ4 hasseZ4_zero (hp p he))
    simpa only [facZ,mul_zero,Finset.sum_const_zero,hasseZ4_zero] using h0.2

/-- In the residual pass, a prime from the original chain can be
removed from every later row. One copy must still vanish on its marks. -/
def Discount (e : Reserve) (E : Finset Poly4) : Prop :=
  W.residual = true → ∃ z : Poly4, z ≠ 0 ∧ leClass4 e.loss (exactClass4 z) ∧
    (∀ p ∈ heavy W f, p ∉ E → ¬ p ∣ z) ∧
    ∀ j < 5, z ^ ((W.ones (later j)).g+1) ∣ D.G (later j)

lemma discount_plain (E : Finset Poly4) : Discount D f .plain E := by
  intro _
  refine ⟨1, one_ne_zero, ?_, ?_, fun _ _ => by simp⟩
  · exact ⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, Nat.zero_le _⟩
  · intro p hp _ hd
    exact (f.irr p (Finset.mem_filter.mp hp).1).not_isUnit (isUnit_of_dvd_one hd)

lemma cut_partner {j : ℕ} (hj : j < 5) {e : Reserve} {E : Finset Poly4}
    (hE : E ⊆ through D f 5) (hl : leClass4 (debit W e) (volume E)) (hr : Discount D f e E)
    {p : Poly4} (hp : p ∈ heavy W f) (hne : p ∉ E) :
    ∃ facZ Q B : Poly4, D.G (later j) = facZ * Q ∧ ¬p ∣ B ∧
      HasCap4 (B * Q) (laterCap W e j) ∧
      ∀ S : Ideal Poly4, S.IsPrime → (∀ p ∈ E, p ∉ S) → B ∈ S ∨ facZ ∉ S := by
  cases h : W.residual with
  | false =>
    rw [debit, ite_eq_right (by simp [h])] at hl
    obtain ⟨facZ,Q,hq,hc,hs⟩ := cut_row D f hj hE hl h
    exact ⟨facZ,Q,1,hq,fun h' => (f.irr p (Finset.mem_filter.mp hp).1).not_isUnit
      (isUnit_of_dvd_one h'),by rwa [one_mul],fun S hS ho => Or.inr (hs S hS ho)⟩
  | true =>
    obtain ⟨z,hz,he,hp',hpow⟩ := hr h
    let g := (W.ones (later j)).g
    obtain ⟨Q,hq⟩ := hpow j hj
    refine ⟨z^(g+1),Q,z,hq,hp' p hp hne,?_,?_⟩
    · have hc := leClass4_exactClass4_of_hasCap4 (D.cap (later j))
      have hq' : D.G (later j) = z^g * (z*Q) := by rw [hq, pow_succ, mul_assoc]
      have hn : z^g * (z*Q) ≠ 0 := hq' ▸ D.ne (later j)
      rw [hq',exactClass4_mul (pow_ne_zero _ hz) (right_ne_zero_of_mul hn),exactClass4_pow hz] at hc
      refine hasCap4_mono (trim_upper (chamber4_exactClass4 _) (of_coord_le fun i => ?_))
        (hasCap4_exactClass4 (z*Q))
      have h1 := coord_le hc i
      rw [coord_add,coord_scale] at h1
      have h2 := Nat.mul_le_mul_left g (coord_le he i)
      rw [coord_sub,coord_scale]
      simp only [h, ↓reduceIte]
      change _ ≤ _ - g * _
      omega
    · intro S hS _
      by_cases hmem : z ∈ S
      · exact Or.inl hmem
      · exact Or.inr (fun hv => hmem (hS.mem_of_pow_mem _ hv))

lemma leaves_partner {j : ℕ} (hj : j < 5) {e : Reserve} {E : Finset Poly4}
    (hE : E ⊆ through D f 5) (hl : leClass4 (debit W e) (volume E)) (hr' : Discount D f e E)
    (hsl : slopeOK (remaining W e 0) (laterCap W e 0))
    {p : Poly4} (hp : p ∈ through D f j) (hne : p ∉ E) (hout : p ∉ through D f (j+1)) :
    ∃ q : Poly4, ¬p ∣ q ∧ HasCap4 q (laterCap W e j) ∧
      ∀ γ ∈ A, (J γ).IsPrime → (∀ a ∈ E, a ∉ J γ) → p ∈ J γ → q ∈ J γ := by
  have hf := through_f D f j hp
  by_cases hu : (exactClass4 p).1.2.2.1 = 0
  · have ht := (Finset.mem_filter.mp (through_sub D f j hp)).2.2.1
    obtain ⟨q,hn,hcap,hvan⟩ := D.slope _ (f.irr p hf) ht (slope_lt D f hf) hu
    have hzero : j = 0 := by
      cases j with
      | zero => rfl
      | succ j =>
        rw [through] at hp
        have := (Finset.mem_filter.mp hp).2.1
        omega
    subst j
    have hle := leClass4_trans (vol_single
      (fun p h => through_ne D f 0 p (Finset.mem_sdiff.mp h).1)
      (Finset.mem_sdiff.mpr ⟨hp,hne⟩)) (start_remaining D f (hE.trans (through_sub D f 5)) hl)
    refine ⟨q,hn,hasCap4_mono ?_ hcap,fun γ hγ _ _ => hvan γ hγ⟩
    exact ⟨⟨hle.1.1.trans hsl.1,(Nat.succ_le_succ hle.1.2.1).trans hsl.2.1,
      hsl.2.2.1,(Nat.succ_le_succ hle.1.2.2.2).trans hsl.2.2.2.1⟩,hle.2.trans hsl.2.2.2.2⟩
  · have hn : ¬ ∀ r ≤ (W.ones (later j)).g, p ∣ hasseZ4 r (D.G (later j)) := by
      intro h
      apply hout
      rw [through]
      exact Finset.mem_filter.mpr ⟨hp,by omega,h⟩
    obtain ⟨facZ,Q,B,hcut,hndB,hcap,haway⟩ := cut_partner D f hj hE hl hr' (through_sub D f j hp) hne
    have hdetect : ¬ ∀ r ≤ (W.ones (later j)).g, p ∣ hasseZ4 r Q := by
      intro hall
      apply hn
      intro r hr
      rw [hcut,hasseZ4_mul]
      refine Finset.dvd_sum fun ij hij => dvd_mul_of_dvd_right (hall ij.2 ?_) _
      have := Finset.mem_antidiagonal.mp hij
      omega
    push Not at hdetect
    obtain ⟨r,hr,hnd⟩ := hdetect
    have hprod : ¬ p ∣ B * hasseZ4 r Q := fun h =>
      ((f.irr p hf).prime.dvd_or_dvd h).elim hndB hnd
    have hn : facZ * Q ≠ 0 := hcut ▸ D.ne (later j)
    have hB : B ≠ 0 := fun h => hndB (h ▸ dvd_zero p)
    have hq : HasCap4 (hasseZ4 r Q) (exactClass4 Q) := hasCap4_mono
      (c1 := ((exactClass4 Q).1,(exactClass4 Q).2-r)) ⟨leCap4_refl _,Nat.sub_le _ _⟩
      (hasCap4_hasseZ4 r (hasCap4_exactClass4 Q))
    have hh := leClass4_exactClass4_of_hasCap4 hcap
    rw [exactClass4_mul hB (right_ne_zero_of_mul hn)] at hh
    refine ⟨_,hprod,hasCap4_mono hh (hasCap4_mul (hasCap4_exactClass4 B) hq),?_⟩
    intro γ hγ hprime houtside _
    rcases haway _ hprime houtside with hmem | hz
    · exact (J γ).mul_mem_right _ hmem
    · apply (J γ).mul_mem_left
      refine strip_vanishing hprime hz ?_ r hr
      intro i hi
      rw [← hcut]
      exact D.van _ _ hi γ hγ

end
end Koala7024
