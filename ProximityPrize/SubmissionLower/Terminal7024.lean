import ProximityPrize.SubmissionLower.LateCount7024

/-! Terminal selection. The quotient lemma works on products of two
different terminal primes. Their product avoids the expensive tiers, so
at least one of the two primes has an ordinary certificate. -/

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

def bonus (x : Class4) (n : ℕ) : Prop := x.1.2.2.2 = 2 ∧ x.1.2.2.1 = 1 ∧ x.1.1 ≤ n

instance (x : Class4) (n : ℕ) : Decidable (bonus x n) := by unfold bonus; infer_instance

def tier (x : Class4) : Reserve :=
  if bonus x 5 then .small else if bonus x 7 then .large else .plain

variable {W : WindowCert} {A : Finset K} {J : Marks}
variable (D : Donors W A J)

structure Terminal (p : Poly4) : Prop where
  ne : p ≠ 0
  can : CancelZ p
  u : 1 ≤ (exactClass4 p).1.2.2.1
  a : 1 ≤ (exactClass4 p).2
  div8 : p ^ 11 ∣ D.G 8
  div9 : p ^ 2 ∣ D.G 9

structure Oracle : Prop where
  partner : ∀ p, Terminal D p →
    ∃ (Vs : Finset Poly4) (U V : Poly4),
      Vs.card ≤ (if bonus (exactClass4 p) 5 then 2 else 0) ∧
      (∀ q ∈ Vs, q ≠ 0 ∧ HasCap4 q (((exactClass4 p).1.1,0,0,0),(exactClass4 p).2)) ∧
      ¬p ∣ U*V ∧ HasCap4 U (tier (exactClass4 p)).bank ∧ HasCap4 V (exactClass4 p) ∧
      ∀ γ ∈ A, p ∈ J γ → (∃ q ∈ Vs, q ∈ J γ) ∨ U*V ∈ J γ
  value : ∀ q, q ≠ 0 → HasCap4 q ((7,0,0,0),398) → (locus A J q).card ≤ 398 + 7 * p7000

include D in
lemma anchor_info : anchorsOK W := D.good.2.2.2.2.2.2.2.1

variable (f : Factors (D.G 4))

lemma terminal_of_mem {p : Poly4} (hp : p ∈ through D f 5) : Terminal D p := by
  have hs := through_f D f 5 hp
  have ha := (Finset.mem_filter.mp (through_sub D f _ hp)).2.1
  have h8 := inherits D f (j := 3) (p := p) (through_mono D f (by decide : 4 ≤ 5) hp)
  have h9 := inherits D f (j := 4) hp
  change p ^ ((W.ones 8).g + 1) ∣ D.G 8 at h8
  change p ^ ((W.ones 9).g + 1) ∣ D.G 9 at h9
  rw [(anchor_info D).1] at h8
  rw [(anchor_info D).2.1] at h9
  refine ⟨(f.irr p hs).ne_zero, cancelZ_prime (f.irr p hs) ha (seed_lt D f hs),?_,ha,h8,h9⟩
  change p ∈ through D f (4+1) at hp
  rw [through] at hp
  exact (Finset.mem_filter.mp hp).2.1

variable {D} {p q : Poly4}

lemma Terminal.pair (hp : Terminal D p) (hq : Terminal D q)
    (hi : Irreducible p) (hj : Irreducible q) (hc : IsRelPrime p q)
    (hpq : ¬p ∣ q) (hqp : ¬q ∣ p) : Terminal D (p*q) := by
  refine ⟨mul_ne_zero hp.ne hq.ne, cancelZ_pair hi hj hpq hqp hp.can hq.can, ?_, ?_, ?_, ?_⟩
  · rw [exactClass4_mul hp.ne hq.ne]
    exact hp.u.trans (Nat.le_add_right _ _)
  · rw [exactClass4_mul hp.ne hq.ne]
    exact hp.a.trans (Nat.le_add_right _ _)
  · rw [mul_pow]
    exact hc.pow.mul_dvd hp.div8 hq.div8
  · rw [mul_pow]
    exact hc.pow.mul_dvd hp.div9 hq.div9

lemma Terminal.bound (hp : Terminal D p) : leClass4 (exactClass4 p) (partnerCap W) := by
  have h8 := leClass4_trans (exactClass4_le_of_dvd (D.ne 8) hp.div8)
    (leClass4_exactClass4_of_hasCap4 (D.cap 8))
  have h9 := leClass4_trans (exactClass4_le_of_dvd (D.ne 9) hp.div9)
    (leClass4_exactClass4_of_hasCap4 (D.cap 9))
  rw [exactClass4_pow hp.ne] at h8 h9
  have hdiv : leClass4 (exactClass4 p) (divClass (rowClass4 (W.ones 8)) 11) := by
    refine of_coord_le fun i => ?_
    rw [coord_div,Nat.le_div_iff_mul_le (by decide : 0 < 11),mul_comm,← coord_scale]
    exact coord_le h8 i
  refine trim_upper (chamber4_exactClass4 _) ⟨hdiv.1,?_⟩
  have ha := h9.2
  change 2 * (exactClass4 p).2 ≤ (W.ones 9).A at ha
  have hb := (anchor_info D).2.2.1
  change (exactClass4 p).2 ≤ 398
  omega

lemma Terminal.maxA (hp : Terminal D p) : (exactClass4 p).2 ≤ 398 := hp.bound.2

lemma Oracle.ordinary (o : Oracle D) (hp : Terminal D p) (hn : ¬bonus (exactClass4 p) 7) :
    ordinaryCert W A J p := by
  have h5 : ¬bonus (exactClass4 p) 5 := fun h => hn ⟨h.1,h.2.1,h.2.2.trans (by decide)⟩
  obtain ⟨Vs,U,V,hc,_,hnd,hU,hV,hvan⟩ := o.partner p hp
  rw [if_neg h5] at hc
  have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
  rw [tier,if_neg h5,if_neg hn] at hU
  refine ⟨U,V,hnd,hU,hasCap4_mono hp.bound hV,?_⟩
  intro γ hγ hv
  rcases hvan γ hγ hv with ⟨v,hv,_⟩ | hg
  · rw [he] at hv
    exact False.elim (Finset.notMem_empty _ hv)
  · exact hg

lemma at_most_one (o : Oracle D) (hp : p ∈ through D f 5) (hq : q ∈ through D f 5)
    (hne : p ≠ q) (hbad : ¬ordinaryCert W A J p) : ordinaryCert W A J q := by
  have hs := through_f D f _ hp
  have ht := through_f D f _ hq
  have hc := f.cop hs ht hne
  have hp' := terminal_of_mem D f hp
  have hq' := terminal_of_mem D f hq
  have hpq := hp'.pair hq' (f.irr p hs) (f.irr q ht) hc
    (f.not_dvd hs ht hne) (f.not_dvd ht hs hne.symm)
  have hn : ¬bonus (exactClass4 (p*q)) 7 := by
    rw [exactClass4_mul hp'.ne hq'.ne]
    intro h
    have he : (exactClass4 p).1.2.2.1 + (exactClass4 q).1.2.2.1 = 1 := h.2.1
    have := hp'.u
    have := hq'.u
    omega
  obtain ⟨U,V,hnd,hU,hV,hvan⟩ := o.ordinary hpq hn
  have hdiv : p ∣ U*V := by
    by_contra hn'
    exact hbad ⟨U,V,hn',hU,hV,fun γ hγ hv => hvan γ hγ ((J γ).mul_mem_right q hv)⟩
  exact ⟨U,V,fun hd => hnd (hc.mul_dvd hdiv hd),hU,hV,
    fun γ hγ hv => hvan γ hγ ((J γ).mul_mem_left p hv)⟩

end
end Koala7024
