import ProximityPrize.SubmissionLower.Passes7029

/-! If the exceptional divisor occurs to full order in the first helper,
separate the points on that divisor from those away from it. -/

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7024
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (Poly4 p7000)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.MiddleBanks (BankRow WindowCert)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024.Contact
open scoped Classical

noncomputable section

variable {A B : Finset K} {J : Marks} {W : WindowCert} {p : Poly4}

lemma volume_single (p : Poly4) : volume {p} = exactClass4 p := by
  rw [volume, mass, Finset.prod_singleton, pow_one]

lemma locus_empty_off (hoff : ∀ γ ∈ B, p ∉ J γ) : locus B J p = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  exact fun γ hγ => hoff γ (Finset.mem_filter.mp hγ).1 (Finset.mem_filter.mp hγ).2

variable (a : PassData W A J)

theorem away_count (hs : B ⊆ A) (hI : Fails W.mI a.i.q B J)
    (hg : common (iPlan W)) {e : Reserve} (hc : slopeChecks (iPlan W) e)
    (hi : Irreducible p) (hp : Terminal a.D p) (hd : p^(W.mI+1) ∣ a.i.q)
    (hl : leClass4 e.loss (exactClass4 p)) (hoff : ∀ γ ∈ B, p ∉ J γ) :
    B.card ≤ slopeCost (iPlan W) e := by
  let D : Donors (iPlan W) B J := useHelper a.D a.i W.h0 false hs hI hg
  have hinit : D.G 4 = a.i.q := useHelper_first a.D a.i W.h0 false hs hI hg
  obtain ⟨g⟩ := factors_exist (D.ne 4)
  obtain ⟨hcheap,hfixed⟩ := a.priceI (iPlan W) rfl rfl B hs D hinit g
  have hpow : p ^ order (iPlan W) ∣ D.G 4 := by rw [hinit]; exact hd
  obtain ⟨q,hq,hpq,hqp⟩ := represented_heavy g hi hp.a hp.u hpow
  have hr : Reserved D g e {q} := by
    refine ⟨Finset.singleton_subset_iff.mpr hq, ?_⟩
    rw [volume_single]
    exact leClass4_trans hl (exactClass4_le_of_dvd (g.irr q (Finset.mem_filter.mp hq).1).ne_zero hpq)
  have hz : locus B J q = ∅ :=
    locus_empty_off fun γ hγ h => hoff γ hγ ((J γ).mem_of_dvd hqp h)
  have hbound := clean_slope D g (a.symI B hs) hcheap hfixed hr hc
  simpa only [Finset.sum_singleton, hz, Finset.card_empty, add_zero] using hbound

theorem last_pair (hs : B ⊆ A) (hU : Fails W.mU a.u.q B J)
    (hu : W.skU.u ≤ W.mU) (hup : common (uPlan W)) {e : Reserve}
    (hguard : (pricing (iPlan W)).guards e.upper (uCap W) = true)
    (hi : Irreducible p) (hp : Terminal a.D p)
    (heupper : leClass4 (exactClass4 p) e.upper) (hon : ∀ γ ∈ B, p ∈ J γ) :
    B.card ≤ uPair W e := by
  have hnd : ¬ p^(W.mU+1) ∣ a.u.q := by
    intro hd
    have hll := leClass4_trans (exactClass4_le_of_dvd a.u.ne hd)
      (leClass4_exactClass4_of_hasCap4 a.u.cap)
    rw [exactClass4_pow hp.ne] at hll
    have hh := hll.1.2.2.1
    change (W.mU+1)*(exactClass4 p).1.2.2.1 ≤ W.skU.u at hh
    have hpos := Nat.le_mul_of_pos_right (W.mU+1) hp.u
    omega
  have hn : ¬ ∀ r ≤ W.mU, p ∣ hasseZ4 r a.u.q :=
    fun h => hnd (pow_dvd_of_forall_hasseZ4_dvd hi hp.a
      (lt_of_le_of_lt hp.maxA (by decide : 398 < p7000)) _ _ h)
  push Not at hn
  obtain ⟨r,hr,hn⟩ := hn
  have hcap : HasCap4 (hasseZ4 r a.u.q) (uCap W) :=
    hasCap4_mono (c1 := ((uCap W).1,(uCap W).2-r)) ⟨leCap4_refl _,Nat.sub_le _ _⟩
      (hasCap4_hasseZ4 r a.u.cap)
  have hbd := (a.symI B hs).simple (yCap := uCap W) hi hn (e.ch W).1 (ch_row hup.2.1)
    heupper hcap hguard (Finset.Subset.refl B) hon (fun γ hγ => hU γ hγ r hr)
  exact hbd.trans (fee_mono (fun _ => le_rfl) heupper)

end
end Koala7024
