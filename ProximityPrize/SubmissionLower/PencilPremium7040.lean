import ProximityPrize.SubmissionLower.ScaledFund7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7039.Projection
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob
open Koala7014.Bezout4Cap
open Koala7034
open scoped Classical BigOperators

noncomputable section

def pencilDirect (q : Device) (a0 : ℕ) : Prop :=
  q.r.u ≤ q.m ∨ q.A < (q.m+1)*a0

def pencilOpens (q : Device) (a0 r l : ℕ) : Prop :=
  pencilDirect q a0 ∧ (q.r.w < (q.r.g+1)*r ∨ q.r.A < (q.r.g+1)*l)

def pencilMeets (q : Device) (c : Tariff) (k d r l h e : ℕ) : Prop :=
  let y := q.target d
  let s := totalD q d
  let t := slopeD q
  1 ≤ s ∧ t ≤ s ∧ s ≤ 620 ∧ t ≤ 150 ∧ Scale.allowed k s t ∧
  y.d*398+spanD d*y.a < p7000 ∧ excess k c y s t (spanD d) r l h ≤ e

instance (q : Device) (a0 : ℕ) : Decidable (pencilDirect q a0) := by
  unfold pencilDirect
  infer_instance

instance (q : Device) (a0 r l : ℕ) : Decidable (pencilOpens q a0 r l) := by
  unfold pencilOpens
  infer_instance

instance (q : Device) (c : Tariff) (k d r l h e : ℕ) :
    Decidable (pencilMeets q c k d r l h e) := by
  unfold pencilMeets
  dsimp only
  infer_instance

def pencilSource (q : Device) (p : Poly4) (d a : ℕ)
    (pts : (Fin 4 → BaseField) → Prop) (Q : Poly4) : Prop :=
  Q ≠ 0 ∧ box Q ≤ ⟨q.r.D+q.r.u*(d-1),q.r.w,q.r.A,q.A+q.r.u*a⟩ ∧
  ∀ J, pts J → eval J p = 0 → ∀ j ≤ q.r.g, eval (spin J) (hasseZ4 j Q) = 0

variable {q : Device} {p f Q : Poly4} {c : Tariff}
    {d a a0 r l h k e : ℕ} {u del} {M : P1.ModelAt 35115 u del}
    {Γ : Finset K} {F : P1.FamilyAt 179050 M Γ}

theorem obtain_pencil_source (hp : Pencil p d a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a)
    (hmin : a0 ≤ a) (hmax : a ≤ 398) (hsup : seen q (sample M F))
    (hfirst : pencilDirect q a0) : ∃ Q, pencilSource q p d a (sample M F) Q := by
  exact hp.partner ha hp0 (hmax.trans_lt (by decide)) hsup
    (Or.imp_right (fun h => h.trans_le (Nat.mul_le_mul_left _ hmin)) hfirst)

theorem pencil_count (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hsup : pencilSource q p d a (sample M F) Q) (hmax : a ≤ 398)
    (hcheck : pencilMeets q c k d r l h e)
    (hi : Irreducible f) (hsize : box f ≤ ⟨spanD d,2,398,398⟩)
    (hr : (box f).r = r) (hb : 1 ≤ (box f).a) (hl : l ≤ (box f).a) (hh : (box f).a ≤ h)
    (hnd : ¬f^(q.r.g+1) ∣ Q)
    {Δ : Finset K} (hs : Δ ⊆ Γ)
    (hv : ∀ γ ∈ Δ, eval (spin (jetPoint M F γ)) f = 0)
    (hv' : ∀ γ ∈ Δ, eval (jetPoint M F γ) p = 0) :
    10 * (Δ.card : ℤ) ≤ bill c (box f) + e := by
  obtain ⟨hpos,ht,hs1,ht1,hallow,hsep,hcost⟩ := hcheck
  obtain ⟨hQ,hcq,hvQ⟩ := hsup
  have hsm : (box f).a < p7000 := hsize.2.2.1.trans_lt (by decide : 398 < p7000)
  obtain ⟨i,hei,hnd'⟩ := escape hQ hi hb hsm hnd
  have hg := (box_hasse i Q).trans hcq
  have hcg : box (reflectSeed (hasseZ4 i Q)) ≤ q.target d := by
    rw [box_reflect]
    exact ⟨hg.1,hg.2.1,hg.2.2.2.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hmax) _),hg.2.2.1⟩
  refine le_trans ?_ (affordable hcost (Box.rd f) hsize.1 hr hl hh hsize.2.2.2)
  refine Scale.pairEstimate k M F hlo (by omega) (reflect_irr hi) (reflect_nd hnd')
    (reflect_bound f) hcg (Box.rd f) ht hs1 ht1 hallow hpos ?_ ?_
    (hsize.2.2.2.trans_lt (by decide : 398 < p7000)) ?_ hs ?_ ?_
  · have hle : (box f).d ≤ spanD d := hsize.1
    simp only [rev,totalD]
    omega
  · have hle : (box f).r ≤ 2 := hsize.2.1
    simp only [rev,Device.target,slopeD]
    omega
  · exact (Nat.add_le_add (Nat.mul_le_mul_left _ hsize.2.2.2)
      (Nat.mul_le_mul_right _ hsize.1)).trans_lt hsep
  · intro γ hγ
    rw [reflect_eval]
    exact hv γ hγ
  · intro γ hγ
    rw [reflect_eval]
    exact hvQ _ ⟨γ,hs hγ,rfl⟩ (hv' γ hγ) i hei

def pencilBand (lo hi d a0 a1 L e : ℕ) (c : Tariff) : Prop :=
  ∀ r, 1 ≤ r → r ≤ 2 → ∀ b, 1 ≤ b → b ≤ a1 →
    ∃ q k l h, l ≤ b ∧ b ≤ h ∧ proved lo hi q ∧ pencilOpens q a0 r l ∧
      pencilMeets q c k d r l h (if r = 1 ∧ b ≤ L then e else 0)

def pencilSchedule (lo hi d a0 a1 goal : ℕ) (c : Tariff) (e L : ℕ) (q : Device) (k : ℕ) : Prop :=
  d ≤ 8 ∧ a1 ≤ 398 ∧ goodPrice c ∧
  bill c ⟨spanD d,2,a1,398⟩ + e ≤ 10 * (goal : ℤ) ∧
  proved lo hi q ∧ pencilDirect q a0 ∧ q.r.w < 2*(q.r.g+1) ∧
  pencilMeets q c k d 1 1 L 0 ∧ pencilBand lo hi d a0 a1 L e c

theorem pencil_schedule_count {lo hi a1 goal L : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : lo ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ hi)
    (h : pencilSchedule lo hi d a0 a1 goal c e L q k)
    (hp : Pencil p d a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a)
    (hmin : a0 ≤ a) (hmax : a ≤ a1)
    {Δ : Finset K} (hs : Δ ⊆ Γ) (hz : ∀ γ ∈ Δ, eval (jetPoint M F γ) p = 0) :
    Δ.card ≤ goal := by
  obtain ⟨hd,ha1,hc,hfee,hproved,hfirst,hdeg,hprice,hrows⟩ := h
  have hw : spanD d ≤ 15 := by unfold spanD; omega
  obtain ⟨P,hP,hcap,hvan⟩ := hp.equation (by omega) M F
  have hsub : box P ≤ ⟨spanD d,2,a1,398⟩ :=
    hcap.trans ⟨le_rfl,le_rfl,hmax,hmax.trans ha1⟩
  have hsrc := collectDevice (F:=F) hlo hhi hl hh hproved
  obtain ⟨Q,hQ⟩ := obtain_pencil_source hp ha hp0 hmin (hmax.trans ha1) hsrc hfirst
  have hval (γ : K) (hγ : γ ∈ Δ) : eval (spin (jetPoint M F γ)) P = 0 :=
    hvan γ (hs hγ) (hz γ hγ)
  suffices hbound : 10 * (Δ.card : ℤ) ≤ bill c (box P) + e by
    have := bill_mono c hsub
    omega
  refine charge_once (fun γ => spin (jetPoint M F γ)) (fun γ => eval (jetPoint M F γ) p = 0)
    c e hP hQ.1 (hQ.2.1.2.1.trans_lt hdeg) ?_ hs hval hz
  intro f hf hdiv S hS hv hv'
  have hsm : box f ≤ ⟨spanD d,2,a1,398⟩ := (box_dvd hP hdiv).trans hsub
  have hsmall : box f ≤ ⟨spanD d,2,398,398⟩ := hsm.trans ⟨le_rfl,le_rfl,ha1,le_rfl⟩
  have hnr : (0:ℤ) ≤ if needs Q (q.r.g+1) f then (e:ℤ) else 0 := by split <;> omega
  by_cases h0 : (box f).r = 0 ∨ (box f).a = 0
  · exact le_add_of_le_of_nonneg (boundary M F hlo (by omega) hc hf
      (hsmall.trans ⟨hw,le_rfl,le_rfl,le_rfl⟩) h0 hS hv) hnr
  push Not at h0
  have hr : 1 ≤ (box f).r := Nat.one_le_iff_ne_zero.mpr h0.1
  have hb : 1 ≤ (box f).a := Nat.one_le_iff_ne_zero.mpr h0.2
  obtain ⟨q',k',l',h',hle,hge,hproved',hop,hm⟩ := hrows _ hr hsm.2.1 _ hb hsm.2.2.1
  have hsrc' := collectDevice (F:=F) hlo hhi hl hh hproved'
  obtain ⟨G,hG⟩ := obtain_pencil_source hp ha hp0 hmin (hmax.trans ha1) hsrc' hop.1
  have hnd : ¬ f^(q'.r.g+1) ∣ G := by
    intro hdiv
    have hs := (box_dvd hG.1 hdiv).trans hG.2.1
    rw [box_pow hf.ne_zero] at hs
    exact hop.2.elim (fun h => h.not_ge hs.2.1)
      (fun h => h.not_ge ((Nat.mul_le_mul_left _ hle).trans hs.2.2.1))
  have hpay := pencil_count hlo hhi hG (hmax.trans ha1) hm hf hsmall rfl hb hle hge hnd hS hv hv'
  by_cases hneeds : needs Q (q.r.g+1) f
  · rw [if_pos hneeds]
    split at hpay <;> omega
  rw [if_neg hneeds]
  by_cases htest : (box f).r = 1 ∧ (box f).a ≤ L
  · have hm0 := pencil_count hlo hhi hQ (hmax.trans ha1) hprice hf hsmall htest.1 hb hb htest.2
      (fun h => hneeds ⟨hr,h⟩) hS hv hv'
    simpa only [Nat.cast_zero] using hm0
  · rw [if_neg htest,Nat.cast_zero] at hpay
    exact hpay

end
end Koala7039.Projection
