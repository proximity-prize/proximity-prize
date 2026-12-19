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
open Koala7000.FloorBeforeFrob (hasseZ4 hasCap4_hasseZ4)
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

def heavy {P : Poly4} (F : Factors P) := F.s.filter fun p =>
  1 ≤ p.degreeOf 3 ∧ 1 ≤ (exactClass4 p).1.2.1 ∧ 5 ≤ F.m p

def through : ℕ → Finset Poly4
  | 0 => heavy f
  | j+1 => (through j).filter fun p =>
      1 ≤ (exactClass4 p).1.2.2.1 ∧ ∀ r ≤ (W.ones (later j)).g, p ∣ hasseZ4 r (D.G (later j))

lemma through_mono : Antitone (through D f) := by
  refine antitone_nat_of_succ_le fun j => ?_
  rw [through]
  exact Finset.filter_subset _ _

lemma through_sub (j : ℕ) : through D f j ⊆ heavy f :=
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

lemma fifth {p : Poly4} (hp : p ∈ heavy f) : p ^ 5 ∣ D.G 4 := by
  obtain ⟨hs,_,_,hm⟩ := Finset.mem_filter.mp hp
  exact (pow_dvd_pow _ hm).trans (f.power hs)

lemma vol_div {S : Finset Poly4} (hs : S ⊆ f.s) (i : Fin 10) (n : ℕ)
    (hn : 0 < n) (hd : ∀ p ∈ S, p ^ n ∣ D.G i) :
    leClass4 (volume S) (divClass (rowClass4 (W.ones i)) n) := by
  refine of_coord_le fun k => ?_
  rw [coord_div,coord_vol _ (fun p hp => (f.irr p (hs hp)).ne_zero),
    Nat.le_div_iff_mul_le hn,mul_comm]
  exact mass_dvd f hs (D.ne i) (D.cap i) n hd k

lemma start_bound : leClass4 (volume (heavy f)) (remaining W .plain 0) :=
  trim_upper (vol_ch _) (vol_div D f (Finset.filter_subset _ _) 4 5 (by decide)
    (fun _ hp => fifth D f hp))

lemma remainder_bound {e : Reserve} {E : Finset Poly4} (he : E ⊆ through D f 5)
    (hloss : leClass4 e.loss (volume E)) :
    ∀ j ≤ 5, leClass4 (volume (through D f j \ E)) (remaining W e j) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact leClass4_trans (vol_mono (through_ne D f 0) Finset.sdiff_subset) (start_bound D f)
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

lemma leaves_partner {j : ℕ} {p : Poly4} (hp : p ∈ through D f j)
    (hout : p ∉ through D f (j+1)) :
    ∃ q : Poly4, ¬p ∣ q ∧ HasCap4 q (rowClass4 (W.ones (later j))) ∧
      ∀ γ ∈ A, p ∈ J γ → q ∈ J γ := by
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
    have hle := leClass4_trans (vol_single (through_ne D f 0) hp) (start_bound D f)
    have hsl : slopeOK (remaining W .plain 0) (rowClass4 (W.ones (later 0))) :=
      D.good.2.2.2.2.2.2.1
    refine ⟨q,hn,hasCap4_mono ?_ hcap,hvan⟩
    exact ⟨⟨hle.1.1.trans hsl.1,(Nat.succ_le_succ hle.1.2.1).trans hsl.2.1,
      hsl.2.2.1,(Nat.succ_le_succ hle.1.2.2.2).trans hsl.2.2.2.1⟩,hle.2.trans hsl.2.2.2.2⟩
  · have hn : ¬ ∀ r ≤ (W.ones (later j)).g, p ∣ hasseZ4 r (D.G (later j)) := by
      intro h
      apply hout
      rw [through]
      exact Finset.mem_filter.mpr ⟨hp,by omega,h⟩
    push Not at hn
    obtain ⟨r,hr,hnd⟩ := hn
    exact ⟨_,hnd,hasCap4_mono (c1 := ((rowClass4 (W.ones (later j))).1,(rowClass4 (W.ones (later j))).2 - r)) ⟨leCap4_refl _,Nat.sub_le _ _⟩
      (hasCap4_hasseZ4 r (D.cap (later j))),fun γ hγ _ => D.van _ _ hr γ hγ⟩

end
end Koala7024
