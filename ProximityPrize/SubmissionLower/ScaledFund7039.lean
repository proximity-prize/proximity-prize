import ProximityPrize.SubmissionLower.ScaledPrice7039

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


variable {q : Device} {p f Q : Poly4} {c : Tariff}
    {d a a0 r l h k e : ℕ} {u del} {M : P1.ModelAt 35211 u del}
    {Γ : Finset K} {F : P1.FamilyAt 179002 M Γ}

theorem scaled_count (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3429)
    (hsup : sourceOf q p d a (sample M F) Q) (hmax : a ≤ 490)
    (hcheck : meets q c k d r l h e)
    (hi : Irreducible f) (hsize : box f ≤ ⟨spanD d,4,490,490⟩)
    (hr : (box f).r = r) (hb : 1 ≤ (box f).a) (hl : l ≤ (box f).a) (hh : (box f).a ≤ h)
    (hnd : ¬f^(q.r.g+1) ∣ Q)
    {Δ : Finset K} (hs : Δ ⊆ Γ)
    (hv : ∀ γ ∈ Δ, eval (spin (jetPoint M F γ)) f = 0)
    (hv' : ∀ γ ∈ Δ, eval (jetPoint M F γ) p = 0) :
    10 * (Δ.card : ℤ) ≤ bill c (box f) + e := by
  obtain ⟨hpos,ht,hs1,ht1,hallow,hsep,hcost⟩ := hcheck
  obtain ⟨hQ,hcq,hvQ⟩ := hsup
  have hsm : (box f).a < p7000 := hsize.2.2.1.trans_lt (by decide : 490 < p7000)
  obtain ⟨i,hei,hnd'⟩ := escape hQ hi hb hsm hnd
  have hg := (box_hasse i Q).trans hcq
  have hcg : box (reflectSeed (hasseZ4 i Q)) ≤ q.large d := by
    rw [box_reflect]
    exact ⟨hg.1,hg.2.1,hg.2.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hmax) _),hg.2.2.1⟩
  refine le_trans ?_ (affordable hcost (Box.rd f) hsize.1 hr hl hh hsize.2.2.2)
  refine Scale.pairEstimate k M F hlo (by omega) (reflect_irr hi) (reflect_nd hnd')
    (reflect_bound f) hcg (Box.rd f) ht hs1 ht1 hallow hpos ?_ ?_
    (hsize.2.2.2.trans_lt (by decide : 490 < p7000)) ?_ hs ?_ ?_
  · have hle : (box f).d ≤ spanD d := hsize.1
    simp only [rev,capD];omega
  · simp only [rev,Device.large,capR];omega
  · exact (Nat.add_le_add (Nat.mul_le_mul_left _ hsize.2.2.2)
      (Nat.mul_le_mul_right _ hsize.1)).trans_lt hsep
  · intro γ hγ;rw [reflect_eval];exact hv γ hγ
  · intro γ hγ;rw [reflect_eval];exact hvQ _ ⟨γ,hs hγ,rfl⟩ (hv' γ hγ) i hei

/-- There is a common inexpensive section on the range where the first
slope can need a premium. Everywhere else use the appropriate regular row. -/
def band (lo hi d a0 a1 L e : ℕ) (c : Tariff) : Prop :=
  ∀ r, 1 ≤ r → r ≤ 4 → ∀ b, 1 ≤ b → b ≤ a1 →
    ∃ q k l h, l ≤ b ∧ b ≤ h ∧ proved lo hi q ∧ opens q a0 r l ∧
      meets q c k d r l h (if r = 1 ∧ b ≤ L then e else 0)

def schedule (lo hi d a0 a1 goal : ℕ) (c : Tariff) (e L : ℕ) (q : Device) (k : ℕ) : Prop :=
  d ≤ 11 ∧ a1 ≤ 490 ∧ goodPrice c ∧
  bill c ⟨spanD d,4,a1,490⟩ + e ≤ 10 * (goal : ℤ) ∧
  proved lo hi q ∧ direct q a0 ∧ q.r.w + q.r.u < 2*(q.r.g+1) ∧
  meets q c k d 1 1 L 0 ∧ band lo hi d a0 a1 L e c


theorem schedule_count {lo hi a1 goal L : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3429)
    (hl : lo ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ hi)
    (h : schedule lo hi d a0 a1 goal c e L q k)
    (hp : Triad p d a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a)
    (hmin : a0 ≤ a) (hmax : a ≤ a1)
    {Δ : Finset K} (hs : Δ ⊆ Γ) (hz : ∀ γ ∈ Δ, eval (jetPoint M F γ) p = 0) :
    Δ.card ≤ goal := by
  obtain ⟨hd,ha1,hc,hfee,hproved,hfirst,hdeg,hprice,hrows⟩ := h
  have hw : spanD d ≤ 21 := by unfold spanD;omega
  obtain ⟨P,hP,hcap,hvan⟩ := hp.equation (by omega) M F
  have hsub : box P ≤ ⟨spanD d,4,a1,490⟩ :=
    hcap.trans ⟨le_rfl,le_rfl,hmax,hmax.trans ha1⟩
  have hsrc := collectDevice (F:=F) hlo hhi hl hh hproved
  obtain ⟨Q,hQ⟩ := obtain_source hp ha hp0 hmin (hmax.trans ha1) hsrc hfirst
  have hval (γ : K) (hγ : γ ∈ Δ) : eval (spin (jetPoint M F γ)) P = 0 :=
    hvan γ (hs hγ) (hz γ hγ)
  suffices hbound : 10 * (Δ.card : ℤ) ≤ bill c (box P) + e by
    have := bill_mono c hsub
    omega
  refine charge_once (fun γ => spin (jetPoint M F γ)) (fun γ => eval (jetPoint M F γ) p = 0)
    c e hP hQ.1 (hQ.2.1.2.1.trans_lt hdeg) ?_ hs hval hz
  intro f hf hdiv S hS hv hv'
  have hsm : box f ≤ ⟨spanD d,4,a1,490⟩ := (box_dvd hP hdiv).trans hsub
  have hsmall : box f ≤ ⟨spanD d,4,490,490⟩ := hsm.trans ⟨le_rfl,le_rfl,ha1,le_rfl⟩
  have hnr : (0:ℤ) ≤ if needs Q (q.r.g+1) f then (e:ℤ) else 0 := by split <;> omega
  by_cases h0 : (box f).r = 0 ∨ (box f).a = 0
  · exact le_add_of_le_of_nonneg (larger_boundary M F hlo (by omega) hc hf
      (hsmall.trans ⟨hw,le_rfl,le_rfl,le_rfl⟩) h0 hS hv) hnr
  push Not at h0
  have hr : 1 ≤ (box f).r := Nat.one_le_iff_ne_zero.mpr h0.1
  have hb : 1 ≤ (box f).a := Nat.one_le_iff_ne_zero.mpr h0.2
  by_cases hz0 : (box f).b = 0
  · exact le_add_of_le_of_nonneg (reverse_boundary M F hlo (by omega) hc hf
      (hsmall.trans ⟨hw,le_rfl,le_rfl,le_rfl⟩) hr hb hz0 hS hv) hnr
  obtain ⟨q',k',l',h',hle,hge,hproved',hop,hm⟩ := hrows _ hr hsm.2.1 _ hb hsm.2.2.1
  have hsrc' := collectDevice (F:=F) hlo hhi hl hh hproved'
  obtain ⟨G,hG,hnd⟩ := usable hp ha hp0 hmin (hmax.trans ha1) hsrc' hop rfl hr hle hb hf (by omega)
    (hsmall.2.2.2.trans_lt (by decide : 490 < p7000))
  have hpay := scaled_count hlo hhi hG (hmax.trans ha1) hm hf hsmall rfl hb hle hge hnd hS hv hv'
  by_cases hneeds : needs Q (q.r.g+1) f
  · rw [if_pos hneeds]
    split at hpay <;> omega
  rw [if_neg hneeds]
  by_cases htest : (box f).r = 1 ∧ (box f).a ≤ L
  · have hm0 := scaled_count hlo hhi hQ (hmax.trans ha1) hprice hf hsmall htest.1 hb hb htest.2
      (fun h => hneeds ⟨hr,h⟩) hS hv hv'
    simpa only [Nat.cast_zero] using hm0
  · rw [if_neg htest,Nat.cast_zero] at hpay
    exact hpay


end
end Koala7039.Projection
