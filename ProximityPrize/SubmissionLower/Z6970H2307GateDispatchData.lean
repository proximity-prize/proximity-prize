import ProximityPrize.SubmissionLower.Z6969Pack0837
import ProximityPrize.SubmissionLower.Z6969Pack0850
import ProximityPrize.SubmissionLower.Z6970ExpandedRankBudget
import ProximityPrize.SubmissionLower.Z6970H2307Inventory
import ProximityPrize.SubmissionLower.Gate6966Tail
import ProximityPrize.SubmissionLower.Low48BentSupport
import ProximityPrize.SubmissionLower.Final50SurfaceLinearFive
import ProximityPrize.SubmissionLower.R6960Front6960Rank2
import ProximityPrize.SubmissionLower.Fast063
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import ProximityPrize.SubmissionLower.Shared50OrderDivision
import ProximityPrize.SubmissionLower.Z6969Pack0838
import ProximityPrize.SubmissionLower.RingHomShortcuts
import ProximityPrize.SubmissionLower.Z6969Pack0832
import ProximityPrize.SubmissionLower.FrontBranch3
set_option Elab.async false

-- merge9 module CP_LowJoinCuts
section Merged_CP_LowJoinCuts

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace LowJoinBank
noncomputable section
open KoalaRetainedCut (orderAt_off_quotient)
open MvPolynomial
open K1_13 (Row Geom Shape shape InBox OrderAt atJet extend embed indexDegree)
open Low6969Prices (ActiveFits)
open LowJoinOrder (primaryBox primaryCutoff TrueWeightLE physicalDegree)
open Low6969RetainedCut (residualBox)
open P0_9_3_2 (translateTop topHasse topHasse_zero topHasse_coeff source_support sum_add_top total_add_top apply_add_top erase_top_add topHasse_order exact_hasse_not_dvd)
open scoped Polynomial BigOperators
private theorem wdegree_pow (w : Fin 4 → ℕ) {H : Row 4} (hn : H ≠ 0) (k : ℕ) :
    (H^k).weightedTotalDegree w = k*H.weightedTotalDegree w := by
  induction k with
  | zero => rw [pow_zero,zero_mul,← MvPolynomial.C_1,weightedTotalDegree_C]
  | succ k ih => rw [pow_succ,weightedTotalDegree_mul _ _ _ (pow_ne_zero k hn) hn,ih,Nat.succ_mul]
theorem residual_box {H G : Row 4} {v l : ℕ} (hv : l ≤ v)
    (hH : H ≠ 0) (hG : G ≠ 0) (hb : InBox (shape (H^v*G)) primaryBox) :
    InBox (shape G) (residualBox (shape H) l) := by
  have bound (w : Fin 4 → ℕ) {cap : ℕ} (hc : (H^v*G).weightedTotalDegree w ≤ cap) :
      G.weightedTotalDegree w ≤ cap - l*H.weightedTotalDegree w := by
    rw [weightedTotalDegree_mul _ _ _ (pow_ne_zero v hH) hG,wdegree_pow _ hH] at hc
    have hs := Nat.mul_le_mul_right (H.weightedTotalDegree w) hv
    omega
  have hb₁ : (H^v*G).totalDegree ≤ primaryBox.b := hb.1
  have hb₂ : indexDegree (H^v*G) ≤ primaryBox.j := hb.2.1
  have hb₃ : (H^v*G).degreeOf 3 ≤ primaryBox.t := hb.2.2
  rw [← weightedTotalDegree_one] at hb₁
  rw [K1_13_1.indexDegree_eq] at hb₂
  rw [← weightedTotalDegree_piSingle] at hb₃
  refine ⟨?_, ?_, ?_⟩
  · change G.totalDegree ≤ primaryBox.b-l*H.totalDegree
    simpa only [weightedTotalDegree_one] using bound (1 : Fin 4 → ℕ) hb₁
  · change indexDegree G ≤ primaryBox.j-l*indexDegree H
    simpa only [← K1_13_1.indexDegree_eq] using bound Fin.val hb₂
  · change G.degreeOf 3 ≤ primaryBox.t-l*H.degreeOf 3
    simpa only [weightedTotalDegree_piSingle] using bound (Pi.single (3 : Fin 4) 1) hb₃
private theorem weight_of_factor {P G : Row 4} {D : ℕ} (hP : P ≠ 0) (hG : G ∣ P)
    (hw : TrueWeightLE P D) : TrueWeightLE G D := by
  let e := MvPolynomial.optionEquivRight Geom (Fin 4)
  have hd := map_dvd e.symm.toRingHom hG
  have hn : e.symm P ≠ 0 := fun h => hP (e.symm.injective (h.trans (map_zero _).symm))
  exact (LowJoinWeight.trueWeight_iff G).mpr <|
    (weightedTotalDegree_le_of_dvd _ hd hn).trans ((LowJoinWeight.trueWeight_iff P).mp hw)
private theorem topHasse_bounds (box : Shape) (T a : ℕ) (P : Row 4)
    (hb : InBox (shape P) box) (hw : TrueWeightLE P T) :
    InBox (shape (topHasse a P)) box ∧ TrueWeightLE (topHasse a P) T := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · change (topHasse a P).totalDegree ≤ box.b
    apply Finset.sup_le
    intro m hm
    have hp := (MvPolynomial.le_totalDegree (source_support hm)).trans hb.1
    rw [total_add_top] at hp
    exact (Nat.le_add_right _ _).trans hp
  · change indexDegree (topHasse a P) ≤ box.j
    apply Finset.sup_le
    intro m hm
    have hp := (Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum (fun i k => i.val * k))
      (source_support hm)).trans hb.2.1
    rw [sum_add_top Fin.val] at hp
    exact (Nat.le_add_right _ _).trans hp
  · change (topHasse a P).degreeOf 3 ≤ box.t
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro m hm
    have hp := (MvPolynomial.le_degreeOf_of_mem_support 3 (source_support hm)).trans hb.2.2
    rw [apply_add_top] at hp
    exact (Nat.le_add_right _ _).trans hp
  · intro m hm
    have hp := hw _ (source_support hm)
    rw [sum_add_top (fun i => physicalDegree - i.val)] at hp
    rw [topHasse_coeff]
    have hc := Polynomial.natDegree_mul_le
      (p := (↑((m 3 + a).choose a) : (Polynomial Geom))) (q := P.coeff (m + Finsupp.single 3 a))
    rw [Polynomial.natDegree_natCast, zero_add] at hc
    exact (Nat.add_le_add_right hc _).trans ((Nat.add_le_add_left (Nat.le_add_right _ _) _).trans hp)
private theorem topHasse_one_not_dvd (f : Row 4) (hf : Irreducible f)
    (hpos : 0 < f.degreeOf 3) (hsmall : f.degreeOf 3 < K1.p) : ¬ f ∣ topHasse 1 f := by
  classical
  have hdeg : (topHasse 1 f).degreeOf 3 ≤ f.degreeOf 3 - 1 := by
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro m hm
    have h := MvPolynomial.le_degreeOf_of_mem_support 3 (source_support hm)
    rw [apply_add_top] at h
    omega
  have hnz : topHasse 1 f ≠ 0 := by
    have hsup : 0 < f.support.sup (fun m => m (3 : Fin 4)) := by
      rwa [← MvPolynomial.degreeOf_eq_sup]
    obtain ⟨u, hu, htop⟩ := (Finset.le_sup_iff hsup).mp (le_refl _)
    rw [← MvPolynomial.degreeOf_eq_sup] at htop
    have hupos : 0 < u 3 := hpos.trans_le htop
    have hult : u 3 < K1.p := (MvPolynomial.le_degreeOf_of_mem_support 3 hu).trans_lt hsmall
    let m := u.erase 3 + Finsupp.single 3 (u 3 - 1)
    have hsum : m + Finsupp.single 3 1 = u := by
      dsimp [m]
      rw [add_assoc, ← Finsupp.single_add, Nat.sub_add_cancel hupos, erase_top_add]
    have hm : m 3 + 1 = u 3 := by
      rw [← apply_add_top, hsum]
    have hc : (↑(u 3) : (Polynomial Geom)) ≠ 0 := by
      have : CharP Geom K1.p :=
        charP_of_injective_ringHom (RingHom.injective embed) K1.p
      intro hz
      have hz' : (↑(u 3) : Geom) = 0 := by
        simpa only [map_natCast, map_zero] using congrArg (Polynomial.evalRingHom (0 : Geom)) hz
      exact (not_le_of_gt hult)
        (Nat.le_of_dvd hupos ((CharP.cast_eq_zero_iff Geom K1.p _).mp hz'))
    have hcoeff : (topHasse 1 f).coeff m ≠ 0 := by
      rw [topHasse_coeff, hm, hsum, Nat.choose_one_right]
      exact mul_ne_zero hc (MvPolynomial.mem_support_iff.mp hu)
    intro hz
    exact hcoeff (by rw [hz]; rfl)
  rintro ⟨g, hg⟩
  have hg0 : g ≠ 0 := by
    intro h
    exact hnz (by rw [hg, h, mul_zero])
  have h := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hf.ne_zero hg0
  rw [hg, h] at hdeg
  omega
theorem exists_divided_cut {P H f : Row 4} {k a l A : ℕ} (hP : P ≠ 0) (hH : H ≠ 0)
    (hf : Irreducible f) (htop : 0 < f.degreeOf 3) (hchar : f.degreeOf 3 < K1.p)
    (hc : IsRelPrime f H) (hl : l ≤ k-a)
    (hb : InBox (shape P) primaryBox) (hw : TrueWeightLE P primaryCutoff)
    (hactive : ActiveFits P A) (divH : H^k ∣ P) (divF : f^a ∣ P) (exactF : ¬ f^(a+1) ∣ P) :
    ∃ Q : Row 4, (¬ f ∣ Q) ∧ InBox (shape Q) (residualBox (shape H) l) ∧
      TrueWeightLE Q primaryCutoff ∧ ActiveFits Q A ∧
      ∀ S : (Polynomial Geom), atJet H S ≠ 0 → OrderAt P S k → OrderAt Q S l := by
  obtain ⟨G,rfl⟩ := divH
  have hn : G ≠ 0 := right_ne_zero_of_mul hP
  have hGb := residual_box (hl.trans (Nat.sub_le k a)) hH hn hb
  have hGw := weight_of_factor hP (dvd_mul_left G (H^k)) hw
  have hdiv : f^a ∣ G := hc.pow.dvd_of_dvd_mul_left divF
  have hnext : ¬ f^(a+1) ∣ G := fun hd => exactF (hd.trans (dvd_mul_left G _))
  have hnd := exact_hasse_not_dvd translateTop topHasse_zero f G a
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hf)
    (topHasse_one_not_dvd f hf htop hchar) hdiv hnext
  obtain ⟨boxQ,weightQ⟩ := topHasse_bounds _ _ a G hGb hGw
  have hactiveG : ActiveFits G A := (Final50GeoCover.activeFits_iff G A).mpr
    ((weightedTotalDegree_le_of_dvd _ (dvd_mul_left G (H^k)) hP).trans
      ((Final50GeoCover.activeFits_iff _ A).mp hactive))
  have hactiveQ : ActiveFits (topHasse a G) A := by
    intro m hm
    have hh := hactiveG _ (source_support hm)
    simp [Finsupp.add_apply] at hh
    omega
  refine ⟨topHasse a G,hnd,boxQ,weightQ,hactiveQ,?_⟩
  intro S hS hPS m hm
  have hor := orderAt_off_quotient hS hPS
  exact hl.trans (topHasse_order a k G S hor m hm)
theorem retained_power_dvd {ι : Type*} [Fintype ι] [DecidableEq ι] (z : Finset ι)
    (f : ι → Row 4) (hfi : ∀ i, Irreducible (f i))
    (hdis : ∀ i j, i ≠ j → ¬ Associated (f i) (f j))
    {P : Row 4} {k : ℕ} (hdiv : ∀ i ∈ z, f i ^ k ∣ P) : (∏ i ∈ z, f i)^k ∣ P := by
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_of_isRelPrime
  · intro i _ j _ hij
    exact ((hfi i).isRelPrime_iff_not_dvd.mpr
      (fun hd => hdis i j hij ((hfi i).associated_of_dvd (hfi j) hd))).pow
  · exact hdiv
theorem prime_off_product {ι : Type*} [DecidableEq ι] (z : Finset ι)
    (f : ι → Row 4) (hfi : ∀ i, Irreducible (f i))
    (hdis : ∀ i j, i ≠ j → ¬ Associated (f i) (f j))
    {i : ι} (hi : i ∉ z) : IsRelPrime (f i) (∏ j ∈ z, f j) := by
  apply IsRelPrime.prod_right
  intro j hj
  exact (hfi i).isRelPrime_iff_not_dvd.mpr
    (fun hd => hdis i j (fun eq => hi (eq ▸ hj)) ((hfi i).associated_of_dvd (hfi j) hd))

open P3 (I K)
open LowJoinWeight (SmallFactor)
variable {Γ : Finset K} {s : K → Polynomial K}

def ProperCut (f : Row 4) (Γ : Finset K) (s : K → Polynomial K) (l : ℕ) : Prop :=
  ∃ Q : Row 4, (¬ f ∣ Q) ∧ InBox (shape Q) primaryBox ∧
    TrueWeightLE Q primaryCutoff ∧ ActiveFits Q 5192 ∧ ∀ γ ∈ Γ, OrderAt Q (extend (s γ)) l

theorem Bank.proper_cut (D : Bank Γ s) {f : Row 4} (hf : SmallFactor f)
    (hchar : f.degreeOf 3 < K1.p) {l : ℕ} (hp : 0 < l) (hl : l ≤ D.availability f) :
    ProperCut f Γ s l := by
  obtain ⟨T,hT,P,hrow,hk,divF,exactF⟩ := D.extremal f (hp.trans_le hl)
  obtain ⟨hb,hw,ht⟩ := D.bounds T hT P hrow
  have hP : P ≠ 0 := fun he => exactF (he ▸ dvd_zero _)
  obtain ⟨Q,hproper,hbQ,hwQ,haQ,hord⟩ := exists_divided_cut (H := 1) (k := levelOrder T) (l := l) hP one_ne_zero
    hf.1 hf.2.1 hchar isRelPrime_one_right (by omega) hb hw ht (by simp) divF exactF
  refine ⟨Q,hproper,⟨hbQ.1.trans (Nat.sub_le _ _),hbQ.2.1.trans (Nat.sub_le _ _),
    hbQ.2.2.trans (Nat.sub_le _ _)⟩,hwQ,haQ,?_⟩
  intro γ hγ
  exact hord _ (by simp [atJet]) (D.order T hT _ hrow γ hγ)
end
end LowJoinBank

#print axioms LowJoinBank.Bank.proper_cut

end Merged_CP_LowJoinCuts

-- merge9 module Z6969Pack0851
section Merged_Z6969Pack0851
set_option Elab.async false

-- merged module Z6970H2307CountCore
section Merged_Z6970H2307CountCore

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

namespace Height2307Count6970
noncomputable section
open P3 (I K)
open K1_13 (Geom Row Shape shape InBox extend atJet OnFactor)
open Low6969Prices (Messages activeFitsPrice ActiveFits SmallFactor Fits Holds FatEquations
  ProperCut lowerCap fullCap TrueWeightLE anchorCutoff)
open Final50GeoCover (activeDegree)
open K1_13_1 (anchorLead indexDegree_eq)
open LowProfile6969 (factor_small lower_of_anchor)
open KoalaRetainedCut (anchor_factors priority_pieces)
open K1_13_1 (index_bounds)
open MvPolynomial
open scoped Polynomial BigOperators
open Low6969RetainedCut (Bank sumShape shape_of_product contractedPrice)
open Height2307Inventory (LayerBudget layerNeed layerWidth)

def GateProof (G : Shape → ℕ) (Gated : ℕ → Shape → Prop) : Prop :=
  ∀ {w Γ s f l}, Messages w Γ s → SmallFactor f →
    (∀ γ∈Γ, OnFactor f (extend (s γ))) → 0<l → ProperCut f Γ s l →
    f.degreeOf 3 < K1.p → ∀ id, Gated id (shape f) → Γ.card ≤ gatePrice G (shape f) l

structure AllocationData (Γ : Finset K) (s : K → (Polynomial K)) (E : FatEquations) (top anchorK : ℕ)
    (G : Shape → ℕ) (Gated : ℕ → Shape → Prop) where
  n : ℕ
  f : Fin n → Row 4
  pieces : Fin n → Finset K
  orders : Fin n → ℕ
  zeros : Finset (Fin n)
  zero_iff : ∀ i, i∈zeros ↔ orders i=0
  small : ∀ i, SmallFactor (f i)
  different : ∀ i j, i ≠ j → ¬ Associated (f i) (f j)
  fits : Fits top (fun i => shape (f i))
  active_budget : (∑ i, activeDegree (f i)) ≤ anchorK
  layers : LayerBudget (fun i => shape (f i)) orders
  subset : ∀ i, pieces i ⊆ Γ
  on_factor : ∀ i γ, γ ∈ pieces i → OnFactor (f i) (extend (s γ))
  fat : ∀ i γ, γ ∈ pieces i → Holds E (extend (s γ))
  proper : ∀ i, 0 < orders i → ProperCut (f i) Γ s (orders i)
  contracted : ∀ i ∉ zeros, ∀ l, 0 < l → l ≤ orders i →
    ∀ active, ActiveFits (f i) active →
    ∀ h, InBox h (sumShape zeros (fun j => shape (f j))) →
      (pieces i).card ≤ contractedPrice (shape (f i)) h l active
  gated : ∀ i ∉ zeros, ∀ l, 0 < l → l ≤ orders i →
    ∀ active, ActiveFits (f i) active →
    ∀ id, Gated id (shape (f i)) → (pieces i).card ≤ gatePrice G (shape (f i)) l

def Allocation (budget anchorK : ℕ) (G : Shape → ℕ) (Gated : ℕ → Shape → Prop) : Prop :=
  ∀ {w Γ s}, Messages w Γ s → ∀ top, top ≤ 16 → ∀ E,
    ∀ (d : AllocationData Γ s E top anchorK G Gated) (lowCost : ℕ), lowCost ≤ lowerCap top →
      lowCost + (∑ i, (d.pieces i).card) ≤ budget

theorem count_of_data {budget anchorK : ℕ} {G : Shape → ℕ} {Gated : ℕ → Shape → Prop} (gate : GateProof G Gated)
    (allocate : Allocation budget anchorK G Gated)
    {w : I → K} {Γ : Finset K} {s : K → (Polynomial K)} (hm : Messages w Γ s)
    (hceil : layerWidth*(layerNeed-1) < ExpandedOrderH2307.sourceRank) (P : Row 4) (hP : P ≠ 0)
    (hbox : InBox (shape P) (fullCap 16)) (hw : TrueWeightLE P anchorCutoff)
    (ha : ActiveFits P anchorK) (hz : ∀ γ∈Γ, atJet P (extend (s γ))=0)
    (lower : ∀ top ≤ 16, Low6969Prices.c5 top)
    (book : Finset K) (E : FatEquations) (booked : book.card ≤ 59600)
    (hE : ∀ γ∈Γ, γ∉book → Holds E (extend (s γ))) : Γ.card ≤ 59600+budget := by
  classical
  let bank := Height2307Inventory.bank hm
  obtain ⟨n,f,factors,different,prodDvd,covers⟩ := anchor_factors hP
  let top := (shape P).t
  have htop : top ≤ 16 := hbox.2.2
  have small (i : Fin n) : SmallFactor (f i) := factor_small hP hbox hw
    (factors i).1 (factors i).2.1 (factors i).2.2
  have fits : Fits top (fun i => shape (f i)) := by
    refine ⟨fun i => ⟨(factors i).2.1,index_bounds (f i)⟩,?_,?_,?_⟩
    · have h := sum_weightedTotalDegree_le_of_prod_dvd (1 : Fin 4 → ℕ) Finset.univ f hP prodDvd
      simp only [weightedTotalDegree_one] at h
      exact h.trans hbox.1
    · have h := sum_weightedTotalDegree_le_of_prod_dvd Fin.val Finset.univ f hP prodDvd
      simp only [← indexDegree_eq] at h
      exact h.trans hbox.2.1
    · have h := sum_weightedTotalDegree_le_of_prod_dvd (Pi.single (3 : Fin 4) 1) Finset.univ f hP prodDvd
      change (∑ i, (f i).degreeOf 3) ≤ P.degreeOf 3
      simpa only [weightedTotalDegree_piSingle] using h
  have active : (∑ i, activeDegree (f i)) ≤ anchorK :=
    (sum_weightedTotalDegree_le_of_prod_dvd (![1,2,2,2] : Fin 4 → ℕ) Finset.univ f hP prodDvd).trans
      ((Final50GeoCover.activeFits_iff P anchorK).mp ha)
  let orders i := bank.availability (f i)
  let z := Finset.univ.filter fun i => orders i=0
  have hzero (i) : i∈z ↔ orders i=0 := by simp [z]
  obtain ⟨low,pieces,lowSub,lowOn,sub,on,off,total⟩ := priority_pieces
    (fun i => (factors i).2.2) s book z (fun γ hγ => covers _ (hz γ hγ))
  have lbound := lower top htop _ _ _ (hm.mono lowSub) _ (lower_of_anchor P hP hbox hw) lowOn
  have hchar (i) : (f i).degreeOf 3 < K1.p := (small i).2.2.1.2.2.trans_lt (by decide : 16<K1.p)
  let data : AllocationData Γ s E top anchorK G Gated := {
    n := n, f := f, pieces := pieces, orders := orders, zeros := z, zero_iff := hzero
    small := small, different := different, fits := fits, active_budget := active
    layers := Height2307Inventory.layer_budget hm hceil f (fun i => (factors i).1) different, subset := sub
    on_factor := fun i γ h => (on i γ h).2
    fat := fun i γ h => hE γ (sub i h) (on i γ h).1
    proper := fun i hp => bank.proper_cut (small i) (hchar i) hp le_rfl
    contracted := by
      intro i hi l hp hl K hK h hfloor
      apply bank.companion_price_floor hm f small different z (fun j hj => (hzero j).mp hj) hi
        hp hl hK (hchar i) (pieces i) (sub i) (fun γ hγ => (on i γ hγ).2) (off i hi) h
      rwa [shape_of_product z f (fun i _ => (factors i).1.ne_zero)]
    gated := by
      intro i hi l hp hl K hK id hg
      obtain ⟨Q,hpQ,hboxQ,hwQ,haQ,hcutQ⟩ := bank.proper_cut (small i) (hchar i) hp hl
      exact gate (hm.mono (sub i)) (small i) (fun γ hγ => (on i γ hγ).2) hp
        ⟨Q,hpQ,hboxQ,hwQ,haQ,fun γ hγ e he => hcutQ γ (sub i hγ) e he⟩ (hchar i) id hg
  }
  have counts := allocate hm top htop E data low.card lbound
  change low.card + (∑ i, (pieces i).card) ≤ budget at counts
  exact total.trans (by omega)

end
end Height2307Count6970

end Merged_Z6970H2307CountCore

-- merged module Z6970ExpandedGateTail
section Merged_Z6970ExpandedGateTail

section Merged_Gate6966Tail
set_option Elab.async false

set_option autoImplicit false

namespace ExpandedGate6970
open Gate6966Cell
open Gate6966FreeCard (mx mn mx_eq mn_eq)

theorem hullP (l : Bool) : hB l 4024 1679 = 4024 ∧ hJ l 1679 = 1679 ∧ hT l 1679 500 = 500 := by
  cases l <;> simp [hB, hJ, hT, mx_eq, mn_eq]

theorem hull_le (l : Bool) {yb yj yt : ℕ} (h0 : yb ≤ 4024) (h1 : yj ≤ 1679) (h2 : yt ≤ 500) :
    hB l yb yj ≤ 4024 ∧ hJ l yj ≤ 1679 ∧ hT l yj yt ≤ 500 := by
  cases l <;> simp only [hB, hJ, hT, Bool.cond_true, Bool.cond_false, mx_eq, mn_eq] <;> omega

theorem tail_ok (G : Gt) (hG : G.Ok) (hx : 3 * G.xt ≤ G.xj) (ρ cn vn a amax ρ0 : ℕ)
    (hρ0 : ρ0 ≤ ρ) (hρ1 : 0 < ρ0) (hcn : cn ≤ 2 * ρ) (hvn : vn * (ρ * ρ) ≤ VD * (amax * amax) + ρ * ρ)
    (ha : a ≤ amax)
    (hS0 : G.tsep ≤ G.sc * G.A * VD)
    (hS1 : 2 * VD * TT G (mx G.xb G.xj) G.xj G.xt 4024 1679 500 ≤ (G.sc * G.A * VD - G.tsep) * ρ0)
    (hS2 : 2 * VD * TT G (mx G.xb G.xj) G.xj G.xt 4024 1679 500 * ρ0 +
        VD * (2 * TT G 4024 1679 500 4024 1679 500 + amax * amax * G.tsep) ≤ (G.sc * G.A * VD - G.tsep) * (ρ0 * ρ0))
    {yb yj yt hb hj ht : ℕ} (a0 : yb ≤ 4024) (a1 : yj ≤ 1679) (a2 : yt ≤ 500)
    (b0 : hb ≤ 4024) (b1 : hj ≤ 1679) (b2 : ht ≤ 500) :
    LS G ρ cn vn yb yj yt hb hj ht ≤ G.sc * G.A * (2 * ρ * ρ * ρ) * VD := by
  have hP := hullP G.lift
  have m := LS_mono G hG hx ρ cn vn (yb := yb) (yj := yj) (yt := yt) (hb := hb) (hj := hj) (ht := ht)
    (yb' := 4024) (yj' := 1679) (yt' := 500) (hb' := 4024) (hj' := 1679) (ht' := 500) a0 a1 a2 b0 b1 b2
  refine m.trans ?_
  unfold LS
  rw [hP.1, hP.2.1, hP.2.2]
  set TPP := TT G 4024 1679 500 4024 1679 500
  set TXP := TT G (mx G.xb G.xj) G.xj G.xt 4024 1679 500
  have hρ : 0 < ρ := lt_of_lt_of_le hρ1 hρ0
  have e1 : (2 * ρ - cn) * VD * TPP ≤ 2 * ρ * VD * TPP := by
    have := Nat.sub_le (2 * ρ) cn; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
  have e2 : cn * ρ * VD * TXP ≤ 2 * ρ * ρ * VD * TXP := by
    have : cn * ρ ≤ 2 * ρ * ρ := by nlinarith
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
  have e3 : 2 * vn * ρ * ρ * ρ * G.tsep ≤ 2 * ρ * (VD * (amax * amax) + ρ * ρ) * G.tsep := by
    have : 2 * vn * ρ * ρ * ρ = 2 * ρ * (vn * (ρ * ρ)) := by ring
    rw [this]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hvn)
  have hamax : a * a ≤ amax * amax := Nat.mul_le_mul ha ha
  have key : 2 * VD * TXP * ρ + VD * (2 * TPP + amax * amax * G.tsep) ≤ (G.sc * G.A * VD - G.tsep) * (ρ * ρ) :=
    quad _ _ _ ρ0 ρ hρ0 hS1 hS2
  have hX : 2 * VD * TXP * ρ + VD * (2 * TPP + amax * amax * G.tsep) + G.tsep * (ρ * ρ) ≤
      G.sc * G.A * VD * (ρ * ρ) := by
    have h3 : (G.sc * G.A * VD - G.tsep) * (ρ * ρ) + G.tsep * (ρ * ρ) = G.sc * G.A * VD * (ρ * ρ) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hS0]
    linarith [key, h3]
  have h2 := Nat.mul_le_mul_left (2 * ρ) hX
  calc (2 * ρ - cn) * VD * TPP + 2 * ρ * VD * TPP + 2 * ρ * ρ * VD * TXP + cn * ρ * VD * TXP +
        2 * vn * ρ * ρ * ρ * G.tsep
      ≤ 2 * ρ * VD * TPP + 2 * ρ * VD * TPP + 2 * ρ * ρ * VD * TXP + 2 * ρ * ρ * VD * TXP +
        2 * ρ * (VD * (amax * amax) + ρ * ρ) * G.tsep := by
        linarith [e1, e2, e3]
    _ = 2 * ρ * (2 * VD * TXP * ρ + VD * (2 * TPP + amax * amax * G.tsep) + G.tsep * (ρ * ρ)) := by ring
    _ ≤ 2 * ρ * (G.sc * G.A * VD * (ρ * ρ)) := h2
    _ = G.sc * G.A * (2 * ρ * ρ * ρ) * VD := by ring

end ExpandedGate6970

end Merged_Gate6966Tail

end Merged_Z6970ExpandedGateTail

-- merged module Z6970H2307SharedSurface
section Merged_Z6970H2307SharedSurface

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

namespace Low6969SharedPrice

open K1_13 (Shape)
open K1_13_8 (Valid)
open Low6969Prices (BentCap addBent bentIntegral bentGraph bentLift taylorLength tiltedFits)
open Low48BentLattice (Chamber)

open Final50SharedPrice (signedFive signed_five_linear signed_five_nonneg)

/-- The tilted signed surface is linear in the cutter shape. Chamber positivity
also certifies the exact natural-number coefficients in the price ledger. -/
theorem surface_tilted_eq_weights {f : Shape} (hf : Valid f) (ht : tiltedFits f) (q : Shape) :
    surface .tilted f q = (weights .tilted f).b*q.b + (weights .tilted f).j*q.j +
      (weights .tilted f).t*q.t := by
  let p := f.chamber
  let g := bentGraph p
  let l := bentLift (taylorLength-4) p
  let r := bentLift (taylorLength-3) p
  have hb : p.j ≤ p.b := le_max_right _ _
  have hp : Chamber (p,0) := ⟨hb,hf.2.1,Nat.zero_le _⟩
  have hg : Chamber g := Low48BentSupport.graph_chamber hf.1 ht.1
  have hl : Chamber l := Low48BentSupport.lifted_chamber hb ht.1 (by decide : 3 ≤ taylorLength-4)
  have hr : Chamber r := Low48BentSupport.lifted_chamber hb ht.1 (by decide : 3 ≤ taylorLength-3)
  have hnonneg (u : Shape) : 0 ≤ signedFive (p,0) (u,0) g l r :=
    signed_five_nonneg u _ _ _ _ hp hg hl hr
  refine surface_eq_weights_of_signed .tilted f _ _ _ (hnonneg ⟨1,0,0⟩)
    (hnonneg ⟨0,1,0⟩) (hnonneg ⟨0,0,1⟩) (fun u => ?_) q
  change (↑(signedFive (p,0) (u,0) g l r).toNat : ℤ) = _
  rw [Int.toNat_of_nonneg (hnonneg u)]
  exact signed_five_linear u _ _ _ _

end Low6969SharedPrice

end Merged_Z6970H2307SharedSurface

-- merged module Z6969Pack0851
section Merged_Z6969Pack0851

set_option Elab.async false

-- Source: ProximityPrize.SubmissionLower.Low6969SharedTallyNew
section Z6969Source2405
set_option autoImplicit true
set_option Elab.async false





-- merged module R6960Low6969SharedChooseCut
section Merged_R6960Low6969SharedChooseCut
set_option Elab.async false
set_option linter.style.haveILetI false
set_option maxRecDepth 12000

namespace Low6969SharedChooseCut
noncomputable section

open K1_13 (Geom Row Shape shape InBox indexDegree)
open K1_13_6 (GeoJets toGeneric cycleLength intersectionIdeal)
open K1_13_6_1_2 (VanishesTo pair_height cycleLength_ge_order)
open MvPolynomial
open Low6969SharedPrice (slope coord)

theorem weighted_pow (w : Fin 4 → ℕ) {P : Row 4} (h : P ≠ 0) (a : ℕ) :
    (P^a).weightedTotalDegree w = a * P.weightedTotalDegree w := by
  induction a with
  | zero => rw [pow_zero,zero_mul,← MvPolynomial.C_1,weightedTotalDegree_C]
  | succ a ih =>
    rw [pow_succ,weightedTotalDegree_mul _ _ _ (pow_ne_zero _ h) h,ih,Nat.succ_mul]

theorem valuation_factorization {f P : Row 4} (hf : f ≠ 0)
    (hpos : 0 < f.totalDegree) (hP : P ≠ 0) :
    ∃ a : ℕ, ∃ G : Row 4, P=f^a*G ∧ G≠0 ∧ ¬ f ∣ G := by
  have hm : FiniteMultiplicity f P := by
    refine ⟨P.totalDegree, ?_⟩
    intro hd
    have hle := weightedTotalDegree_le_of_dvd (1 : Fin 4→ℕ) hd hP
    rw [weighted_pow _ hf,weightedTotalDegree_one,weightedTotalDegree_one] at hle
    have ht := Nat.mul_le_mul_left (P.totalDegree+1) hpos
    simp only [Nat.mul_one] at ht
    omega
  obtain ⟨G,hG,hd⟩ := hm.exists_eq_pow_mul_and_not_dvd
  exact ⟨_,G,hG,fun h0 => hP (by rw [hG,h0,mul_zero]),hd⟩

theorem weight_coord (i : Fin 3) (P : Row 4) :
    coord (shape P) i =
      P.weightedTotalDegree (![fun _ : Fin 4 => 1,Fin.val,Pi.single 3 1] i) := by
  fin_cases i
  · exact (weightedTotalDegree_one P).symm
  · exact K1_13_1.indexDegree_eq P
  · exact (weightedTotalDegree_piSingle (3 : Fin 4) P).symm

theorem shape_product {f Q G : Row 4} (hf : f ≠ 0) (hG : G ≠ 0)
    {a : ℕ} (he : Q=f^a*G) (i : Fin 3) :
    coord (shape Q) i = a*coord (shape f) i+coord (shape G) i := by
  simp only [weight_coord,he,weightedTotalDegree_mul _ _ _ (pow_ne_zero _ hf) hG,weighted_pow _ hf]

private theorem cap_coords {Q : Row 4} {r : ℕ}
    (hQ : ∀ m ∈ Q.support, Low6969ShapeGate.fits r m) (i : Fin 3) :
    coord (shape Q) i ≤ r*coord slope i := by
  rw [weight_coord]
  apply Finset.sup_le
  intro m hm
  have hs := hQ m hm
  fin_cases i
  · exact hs.1
  · exact hs.2.1
  · simpa [Finsupp.weight_eq_sum, Finsupp.sum_fintype, Low6969SharedPrice.coord,
      Low6969SharedPrice.slope, Pi.single_apply] using hs.2.2

theorem minimal_pair {f G : Row 4} {P : Ideal GeoJets} [P.IsPrime]
    (hf : Irreducible f) (hproper : ¬f∣G) (hP : P.height=2)
    (hF : toGeneric f∈P) (hG : toGeneric G∈P) :
    (intersectionIdeal f G).IsMinimalPrime P := by
  have hsub : intersectionIdeal f G ≤ P := by
    unfold intersectionIdeal
    apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact hF
    · exact hG
  obtain ⟨P',hmin,hle⟩ := Ideal.exists_minimalPrimes_le hsub
  have hzero := K1_13_6_3_6.toGeneric_ne_zero hf.ne_zero
  have hrel := K1_13_7_1.proper_generic f G hf hproper
  have hht : P'.height=2 := pair_height hzero hrel hmin
  letI : P'.IsPrime := hmin.isPrime
  have heq : P'=P := by
    by_contra hne
    have hs := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hle hne)
    rw [hht,hP] at hs
    exact (by decide : ¬(2:ℕ∞)+1≤2) hs
  exact heq ▸ hmin

theorem mem_of_order {P : Ideal GeoJets} [P.IsPrime] {Q : GeoJets} {n : ℕ}
    (hn : 0<n) (hQ : VanishesTo P Q n) : Q∈P := by
  let L := Localization.AtPrime P
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L P _).mp
    ((Ideal.pow_le_self (Nat.ne_of_gt hn)) hQ)

structure SuitableSurface (f : Row 4) (s : ℕ) (P : Ideal GeoJets) : Prop where
  prime : P.IsPrime
  height : P.height = 2
  contains : toGeneric f ∈ P
  low : ¬ @VanishesTo _ _ P prime (toGeneric f) (s+1)


def Selector : Prop :=
  ∀ {w Γ s}, Low6969Prices.Messages w Γ s →
  ∀ surfaces : Finset (Ideal GeoJets),
  (∀ P ∈ surfaces, Low6969SharedPersistent.Persistent Γ s P) →
  ∃ r : ℕ, 0<r ∧ ∃ Q : Row 4, Q ≠ 0 ∧
    (∀ m ∈ Q.support, Low6969ShapeGate.fits r m) ∧
    ∀ P ∈ surfaces, ∀ a : Fin 4 →₀ ℕ,
      K1_13_6_1_2.multiOrder a < r →
      K1_13_6_1_2.hassePartial a (toGeneric Q) ∈ P

/-- The same independent cut has positive residual order at every selected surface. -/
theorem exists_cut (select : Selector) {w Γ s} (hm : Low6969Prices.Messages w Γ s)
    (f : Row 4) (hf : Irreducible f) (hpos : 0<f.totalDegree)
    (multiplicityCap : ℕ) (pivot : Fin 3)
    (hguard : multiplicityCap*coord slope pivot < coord (shape f) pivot)
    (surfaces : Finset (Ideal GeoJets))
    (hp : ∀ P ∈ surfaces, Low6969SharedPersistent.Persistent Γ s P)
    (hh : ∀ P ∈ surfaces, SuitableSurface f multiplicityCap P) :
    ∃ r a : ℕ, 0<r ∧ 0<r-multiplicityCap*a ∧ ∃ G : Row 4, G≠0 ∧ ¬f∣G ∧
      (∀ i, a*coord (shape f) i + coord (shape G) i ≤ r*coord slope i) ∧
      ∀ P ∈ surfaces, ∃ h : (intersectionIdeal f G).IsMinimalPrime P,
        @VanishesTo _ _ P h.isPrime (toGeneric G) (r-multiplicityCap*a) ∧
        ((r-multiplicityCap*a : ℕ) : ℕ∞) ≤ cycleLength (intersectionIdeal f G) P h.isPrime := by
  obtain ⟨r,hr,Q,hQ,hs,ho⟩ := select hm surfaces hp
  obtain ⟨a,G,hfac,hG,hind⟩ := valuation_factorization hf.ne_zero hpos hQ
  have hbound (i : Fin 3) : a*coord (shape f) i+coord (shape G) i ≤ r*coord slope i := by
    rw [← shape_product hf.ne_zero hG hfac i]
    exact cap_coords hs i
  have hres : 0<r-multiplicityCap*a := Shared50ShapeRankBase.residual_order_pos hr hguard
    ((Nat.le_add_right _ _).trans (hbound pivot))
  refine ⟨r,a,hr,hres,G,hG,hind,hbound,?_⟩
  intro P hP
  have hdata := hh P hP
  letI := hdata.prime
  have hmap : toGeneric Q = (toGeneric f)^a*toGeneric G := by
    simp [hfac,toGeneric,map_mul,map_pow]
  have hGo : VanishesTo P (toGeneric G) (r-multiplicityCap*a) := by
    apply Shared50OrderDivision.vanishesTo_of_pow_mul_hasse P hdata.low
    rw [← hmap]
    exact ho P hP
  have hmin := minimal_pair hf hind hdata.height hdata.contains (mem_of_order hres hGo)
  exact ⟨hmin,hGo,cycleLength_ge_order hdata.height hdata.contains hGo⟩

end
end Low6969SharedChooseCut

end Merged_R6960Low6969SharedChooseCut

-- merged module R6960Low6969SharedTallyNew
section Merged_R6960Low6969SharedTallyNew

set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
namespace Low6969SharedTallyNew
noncomputable section
open P3 (K)
open K1_13 (Row Shape shape InBox chart)
open K1_13_6 (GeoJets toGeneric cycleLength intersectionIdeal)
open K1_13_6_2_4 (oldEmbedding)
open K1_13_6_1_2 (VanishesTo cycleLength_ge_order pair_height)
open Low6969GeometryCut (CutInput)
open Low6969GeometryCut_2 (Branch)
open Low6969Prices (taylorLength)
open Low6969SharedPrice (Rate RateFits coord slope deficit weights surface surfaceScale)
open Low6969SharedTally (Data)
open MvPolynomial Finset
open scoped Polynomial BigOperators
open Low6969SharedChooseCut (minimal_pair mem_of_order)

variable {Γ : Finset K} {s : K→(Polynomial K)} {f Q : Row 4} {l : ℕ} {S : Set (Ideal GeoJets)}

def tally (D : Data Γ s f Q l S) (F : Finset (Branch f Q l)) : ℕ :=
  ∑ b∈F,b.weight*(D.points b).card

private theorem scale_limit {x y e : ℕ} (h : ∀ N>0, N*x ≤ N*y+e) : x≤y := by
  by_contra! hh
  have hb := h (e+1) (by omega)
  have hc := Nat.mul_le_mul_left (e+1) (show y+1≤x by omega)
  rw [Nat.mul_add,Nat.mul_one] at hc
  omega

private theorem power_box (G : Row 4) (N : ℕ) :
    InBox (shape (G^N)) ⟨N*(shape G).chamber.b+3,N*(shape G).j+3,N*(shape G).t+1⟩ := by
  refine ⟨?_,?_,?_⟩
  · have h := weightedTotalDegree_pow_le (1 : Fin 4→ℕ) G N
    rw [weightedTotalDegree_one,weightedTotalDegree_one] at h
    exact (h.trans (Nat.mul_le_mul_left _ (le_max_left _ _))).trans (Nat.le_add_right _ _)
  · have h := weightedTotalDegree_pow_le (Fin.val : Fin 4→ℕ) G N
    rw [← K1_13_1.indexDegree_eq,← K1_13_1.indexDegree_eq] at h
    exact h.trans (Nat.le_add_right _ _)
  · have h := weightedTotalDegree_pow_le (Pi.single (3 : Fin 4) 1) G N
    simp only [weightedTotalDegree_piSingle] at h
    exact h.trans (Nat.le_add_right _ _)

private theorem power_order {P : Ideal GeoJets} [P.IsPrime] {G : Row 4} {n : ℕ}
    (h : VanishesTo P (toGeneric G) n) (N : ℕ) : VanishesTo P (toGeneric (G^N)) (N*n) := by
  let L := Localization.AtPrime P
  change algebraMap GeoJets L (toGeneric (G^N)) ∈ IsLocalRing.maximalIdeal L^(N*n)
  unfold toGeneric
  rw [map_pow,map_pow,Nat.mul_comm N n,pow_mul]
  exact Ideal.pow_mem_pow h _

private theorem four_count (D : Data Γ s f Q l S) (input : CutInput Γ s f Q l)
    (F : Finset (Branch f Q l)) (hF : F⊆D.branches) (G : Row 4) (hproper : ¬ f∣G)
    (n amount : ℕ) (hn : 0<n) (hv : K1_13_8.Valid (shape f))
    (hcut : ∀ b∈F, ∃ h : (intersectionIdeal f G).IsMinimalPrime b.surface,
      @VanishesTo _ _ b.surface h.isPrime (toGeneric G) n)
    (hrate : surface .ordinary (shape f) (shape G).chamber ≤ 32*amount*n) :
    tally D F ≤ amount := by
  let W := weights .ordinary (shape f)
  have hbase : W.b*(shape G).chamber.b+W.j*(shape G).j+W.t*(shape G).t ≤ 32*amount*n := by
    rw [Low6969SharedPrice.surface_ordinary_eq_weights hv] at hrate
    change _ ≤ _ at hrate
    exact hrate
  have hall (N : ℕ) (hN : 0<N) :
      N*(32*n*tally D F) ≤ N*(32*n*amount)+(W.b*3+W.j*3+W.t) := by
    let q : Shape := ⟨N*(shape G).chamber.b+3,N*(shape G).j+3,N*(shape G).t+1⟩
    have hCh : K1_13_6_2_3.ChamberBox q := by
      have ht := (K1_13_7_1.shape_chamber G).2
      have hj := Nat.mul_le_mul_left N ht
      have hb := Nat.mul_le_mul_left N (le_max_right (shape G).b (shape G).j)
      refine ⟨?_,?_,?_⟩
      · change N*(shape G).j+3 ≤ N*max (shape G).b (shape G).j+3
        exact Nat.add_le_add_right hb _
      · change 3*(N*(shape G).t+1) ≤ N*(shape G).j+3
        rw [show 3*(N*(shape G).t+1)=N*(3*(shape G).t)+3 by ring]
        exact Nat.add_le_add_right hj _
      · dsimp [q]; omega
    have hp' : ¬ f∣G^N := fun h => hproper (input.small.1.prime.dvd_of_dvd_pow h)
    have hdata (b : Branch f Q l) (hb : b∈F) :
        ∃ h : (intersectionIdeal f (G^N)).IsMinimalPrime b.surface,
          ((N*n : ℕ) : ℕ∞) ≤ cycleLength (intersectionIdeal f (G^N)) b.surface h.isPrime := by
      obtain ⟨hP,horder⟩ := hcut b hb
      letI := hP.isPrime
      have hheight := pair_height (K1_13_6_3_6.toGeneric_ne_zero input.small.1.ne_zero)
        (K1_13_7_1.proper_generic f G input.small.1 hproper) hP
      have hmem : toGeneric f∈b.surface := hP.le (Ideal.subset_span (by simp))
      have ho := power_order horder N
      have hmin := minimal_pair input.small.1 hp' hheight hmem
        (mem_of_order (Nat.mul_pos hN hn) ho)
      exact ⟨hmin,cycleLength_ge_order hheight hmem ho⟩
    have hbound := Low6969SharedCycleFour.bound_with_cut K1_13_6_2_3_1.proof
      (K1_13_6_2_3_2.of_children
        K1_13_6_2_3_2_1.proof K1_13_6_2_3_2_2.proof K1_13_6_2_3_2_3.proof
        K1_13_6_2_3_2_4.proof K1_13_6_2_3_2_5.proof K1_13_6_2_3_2_6.proof)
      (K1_13_6_2_3_3.of_children K1_13_6_2_3_3_1.proof
        (K1_13_6_2_3_3_2.of_children K1_13_6_2_3_3_2_1.proof K1_13_6_2_3_3_2_2.proof))
      f Q (G^N) l input.small hp' q hCh (power_box G N) (fun _ => N*n) F D.points
      (fun b hb => D.four input b (hF hb)) hdata
    have hnum : N*(32*n*tally D F) ≤ surface .ordinary (shape f) q := by
      have h := (le_div_iff₀ (by norm_num : (0:ℚ)<32)).mp hbound
      apply (Nat.cast_le (α := ℚ)).mp
      simpa only [tally,Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat,← Finset.mul_sum,
        mul_comm,mul_left_comm,mul_assoc, surface] using h
    have hlin : surface .ordinary (shape f) q =
        N*(W.b*(shape G).chamber.b+W.j*(shape G).j+W.t*(shape G).t)+(W.b*3+W.j*3+W.t) := by
      rw [Low6969SharedPrice.surface_ordinary_eq_weights hv]
      unfold q W
      ring
    rw [hlin] at hnum
    exact hnum.trans (by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      Nat.add_le_add_right (Nat.mul_le_mul_left N hbase) (W.b*3+W.j*3+W.t))
  have hh := scale_limit hall
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0<32) hn)
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh

theorem tilted_count (D : Data Γ s f Q l S) (input : CutInput Γ s f Q l)
    (F : Finset (Branch f Q l)) (hF : F⊆D.branches) (G : Row 4) (hproper : ¬ f∣G)
    (n amount : ℕ) (hn : 0<n) (htilt : Low6969Prices.tiltedFits (shape f))
    (hcut : ∀ b∈F, ∃ h : (intersectionIdeal f G).IsMinimalPrime b.surface,
      (n : ℕ∞) ≤ cycleLength (intersectionIdeal f G) b.surface h.isPrime)
    (hrate : surface .tilted (shape f) (shape G).chamber ≤ 1920*amount*n) :
    tally D F ≤ amount := by
  let p := (shape f).chamber
  let q := (shape G).chamber
  have ht : 1≤p.t := input.small.2.1
  have hq : Low48BentLattice.Chamber (q,0) :=
    ⟨(K1_13_7_1.shape_chamber G).1,(K1_13_7_1.shape_chamber G).2,Nat.zero_le _⟩
  have hfamily := Low6969SharedBentCaps.caps_chamber (K1_13_7_1.shape_chamber f).1 ht htilt.1 hq
  let R := Low48BentCycle.rawFamily (Low6969SharedBentCaps.caps p q)
  let B := Low48BentCycle.capFamily (Low6969SharedBentCaps.caps p q)
  have h := Low6969SharedCycleBound.bound_with_cut (R := R) (B := B)
    Low6969SharedBentCaps.ordinary_doubled f Q G l input.small hproper (fun _ => n)
    (Low48BentCycle.old_section ⟨le_max_left _ _,le_rfl,le_rfl⟩)
    (Low48BentCycle.old_section ⟨le_max_left _ _,le_rfl,le_rfl⟩)
    F D.points (fun b hb => D.bent input (Low6969SharedBentCaps.chart q ht) b (hF hb)) hcut
  have hh := (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℚ)≤60*32)).trans
    (Low6969SharedBentCaps.ordinary_budget hfamily)
  have hnum : 1920*n*tally D F ≤ surface .tilted (shape f) (shape G).chamber := by
    norm_num only [show (60 : ℚ) * 32 = 1920 by norm_num] at hh
    apply (Nat.cast_le (α := ℚ)).mp
    simpa only [tally,Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat,← Finset.mul_sum, mul_comm,mul_left_comm,mul_assoc, surface] using hh
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0<1920) hn)
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hnum.trans hrate

theorem count (D : Data Γ s f Q l S) (input : CutInput Γ s f Q l)
    (F : Finset (Branch f Q l)) (hF : F⊆D.branches) (G : Row 4) (hproper : ¬ f∣G)
    (u : Rate) (hu : RateFits (shape f) u) (r a : ℕ) (hn : 0<r-u.split*a)
    (hv : K1_13_8.Valid (shape f))
    (hbound : ∀ i, a*coord (shape f) i+coord (shape G) i≤r*coord slope i)
    (hcut : ∀ b∈F, ∃ h : (intersectionIdeal f G).IsMinimalPrime b.surface,
      @VanishesTo _ _ b.surface h.isPrime (toGeneric G) (r-u.split*a) ∧
      ((r-u.split*a : ℕ) : ℕ∞) ≤ cycleLength (intersectionIdeal f G) b.surface h.isPrime) :
    tally D F ≤ u.amount := by
  have hfit i := (Nat.le_add_right _ _).trans (hbound i)
  have hb (i : Fin 3) : coord (shape G) i≤r*coord slope i-a*coord (shape f) i :=
    Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using hbound i)
  have hbox : InBox (shape G) (deficit r a (shape f)) := ⟨hb 0,hb 1,hb 2⟩
  have hc := Low6969SharedPrice.chamber_bound hu r a hfit (shape G) hbox (K1_13_7_1.shape_chamber G).2
  have hcap : (weights u.kind (shape f)).b*(shape G).chamber.b +
      (weights u.kind (shape f)).j*(shape G).j + (weights u.kind (shape f)).t*(shape G).t ≤
      surfaceScale u.kind*u.amount*(r-u.split*a) :=
    Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_assoc] using hc) (by decide : 0<3)
  cases hkind : u.kind
  · apply four_count D input F hF G hproper _ _ hn hv
    · intro b hb
      obtain ⟨h,ho,_⟩ := hcut b hb
      exact ⟨h,ho⟩
    · rw [Low6969SharedPrice.surface_ordinary_eq_weights hv]
      rw [hkind] at hcap
      exact hcap
  · have ht := hu.1 hkind
    apply tilted_count D input F hF G hproper _ _ hn ht
    · intro b hb
      obtain ⟨h,_,hl⟩ := hcut b hb
      exact ⟨h,hl⟩
    · rw [Low6969SharedPrice.surface_tilted_eq_weights hv ht]
      rw [hkind] at hcap
      exact hcap

end
end Low6969SharedTallyNew

end Merged_R6960Low6969SharedTallyNew
end Z6969Source2405

-- Source: ProximityPrize.SubmissionLower.Low6969WeightedTally
section Z6969Source2406
set_option autoImplicit true
set_option Elab.async false

-- merged module R6960Low6969SharedThirdCut
section Merged_R6960Low6969SharedThirdCut

set_option Elab.async false
set_option autoImplicit false

namespace Low6969SharedThirdCut
noncomputable section

open Finset Polynomial MvPolynomial
open P3 (I K)

local instance (p : Prop) : Decidable p := Classical.propDecidable p
open scoped BigOperators ENat Polynomial
open K1_13 (Row Geom Shape shape InBox chart atJet extend embed)
open K1_13_6 (GeoJets GeoField HighChart markIdeal evalGeneric toGeneric intersectionIdeal
  cycleLength divisorIdeal separant CurveSections Pieces)
open K1_13_6_1 (mem_markIdeal mark_curve)
open K1_13_6_2 (JetPoint actualPoint actualPoint_injective)
open K1_13_6_3 (dimension cycleWeight)
open K1_13_7_1 (derivative_in_box shape_chamber)
open P0_9_6_1_2 (exists_value_cut)
open Low6969Prices (taylorLength primaryBox Messages)
open Low6969GeometryCut (CutInput)
open Low6969GeometryCut_3 (cutCycle)
open P0_9_6_3 (canonical_unique cycleWeight_ge)
open K1_14_6 (curve_degree_nat)

abbrev chartWidth (f : Row 4) : ℕ := (chart (taylorLength+2) (shape f).chamber).b

def Marked (f Q : Row 4) (l : ℕ) (surfaces : Finset (Ideal GeoJets)) (S : (Polynomial Geom)) : Prop :=
  ∃ P ∈ surfaces, ∃ r, HighChart f Q l S P r

private theorem points_of_value {Γ : Finset K} {s : K → (Polynomial K)} {C : Ideal GeoJets}
    (prime : C.IsPrime) (hdim : dimension C = 1)
    (hinj : Set.InjOn s (Γ : Set K))
    (hC : ∀ γ ∈ Γ, C ≤ markIdeal (extend (s γ)))
    (d : ℕ) (cuts : ∀ x a : K, ∃ D : GeoJets, D.totalDegree ≤ d ∧
      ∀ γ ∈ Γ, (evalGeneric (extend (s γ)) D = 0 ↔ (s γ).eval x = a)) :
    CurveSections Γ s ⌊(d : ℚ) * affineDegree C⌋₊ := by
  classical
  let := prime
  intro x a hmiss
  obtain ⟨D, hD, hvalue⟩ := cuts x a
  have hproper : D ∉ C := by
    obtain ⟨γ, hγ, hne⟩ := hmiss
    exact fun hm => hne ((hvalue γ hγ).mp (hC γ hγ hm))
  let J := C ⊔ Ideal.span {D}
  obtain ⟨hJdim, hJdeg⟩ :=
    principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime prime hproper hD
  have hJzero : (affineHilbertPolynomial J).natDegree = 0 := by
    change (affineHilbertPolynomial J).natDegree ≤ dimension C - 1 at hJdim
    omega
  have hdeg : affineDegree J ≤ (d : ℚ) * affineDegree C := by
    have hd : (affineHilbertPolynomial C).natDegree = 1 := hdim
    simpa [J, affineDegree, hd, hJzero, Polynomial.leadingCoeff] using hJdeg
  let T := Γ.filter fun γ => (s γ).eval x = a
  let point (γ : K) := actualPoint (extend (s γ))
  have hpoint : Set.InjOn point (Γ : Set K) := fun _ hγ _ hη he =>
    hinj hγ hη (Polynomial.map_injective embed embed.injective (actualPoint_injective he))
  have hinto : (T.image point : Set JetPoint) ⊆ zeroLocus GeoField J := by
    intro y hy
    obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hy
    obtain ⟨hΓ, hv⟩ := mem_filter.mp hγ
    exact mem_zeroLocus_sup_span_singleton_iff.mpr ⟨hC γ hΓ, (hvalue γ hΓ).mpr hv⟩
  obtain ⟨hfinite, hcount⟩ := finite_zeroLocus_and_ncard_le_affineDegree (K := GeoField) J hJzero
  have hcard := Set.ncard_le_ncard hinto hfinite
  rw [Set.ncard_coe_finset, card_image_of_injOn (hpoint.mono (filter_subset _ _))] at hcard
  exact Nat.le_floor ((Nat.cast_le.mpr hcard).trans (hcount.trans hdeg))

private theorem curve_family {Γ : Finset K} {s : K → (Polynomial K)} {f Q R : Row 4} {l : ℕ}
    (input : CutInput Γ s f Q l) {P C : Ideal GeoJets}
    (hP : (intersectionIdeal f Q).IsMinimalPrime P) (hR : toGeneric R ∉ P)
    (hC : (divisorIdeal P R).IsMinimalPrime C) :
    let part := Γ.filter fun γ => C ≤ markIdeal (extend (s γ)) ∧
      ∃ r, HighChart f Q l (extend (s γ)) P r
    CurveSections part s ⌊(chartWidth f : ℚ) * affineDegree C⌋₊ ∧
      0 < ⌊(chartWidth f : ℚ) * affineDegree C⌋₊ := by
  classical
  let := hP.isPrime
  have hd := principalCut_natDegree_affineHilbertPolynomial_add_one hR hC
  change dimension C + 1 = dimension P at hd
  rw [(cutCycle input.small input.proper input.box).local_bound P hP |>.1] at hd
  have hdim : dimension C = 1 := by omega
  let part := Γ.filter fun γ => C ≤ markIdeal (extend (s γ)) ∧
    ∃ r, HighChart f Q l (extend (s γ)) P r
  have hsub : part ⊆ Γ := filter_subset _ _
  have hposW : 1 ≤ chartWidth f := le_max_of_le_left (Nat.le_add_right 1 _)
  obtain ⟨δ, hδ, hδeq⟩ := K1_14_6.curve_degree_nat C hC.isPrime hdim
  have hdpos : 0 < ⌊(chartWidth f : ℚ) * affineDegree C⌋₊ := by
    change 1 ≤ _
    apply Nat.le_floor
    rw [hδeq]
    exact_mod_cast (Nat.mul_le_mul hposW (Nat.succ_le_of_lt hδ))
  refine ⟨?_, hdpos⟩
  change CurveSections part s _
  by_cases hempty : part = ∅
  · rw [hempty]
    intro x a h
    simpa using h
  obtain ⟨γ₀, hγ₀⟩ := nonempty_iff_ne_empty.mpr hempty
  obtain ⟨r, hγchart⟩ := (mem_filter.mp hγ₀).2.2
  let p := (shape f).chamber
  let g := (separant^[r]) f
  have hgbox : InBox (shape g) p :=
    let hb := derivative_in_box f r
    ⟨hb.1.trans (le_max_left _ _), hb.2.1, hb.2.2⟩
  apply points_of_value hC.isPrime hdim (input.distinct.mono hsub)
    (fun γ hγ => (mem_filter.mp hγ).2.1)
  intro x a
  obtain ⟨D, hD, hv⟩ := exists_value_cut (by decide : taylorLength+2 ≤ K1.p) hgbox
    (shape_chamber f) input.small.2.1 x a
  refine ⟨D, hD.1, fun γ hγ => ?_⟩
  obtain ⟨r', hh⟩ := (mem_filter.mp hγ).2.2
  have heq := P0_9_6_3.canonical_unique hh.chart hγchart.chart
  subst r'
  have hvan := mem_markIdeal.mp (hh.point (hh.chart.2.1 r le_rfl))
  exact hv (s γ) ((input.degree γ (hsub hγ)).trans_lt (by decide)) hvan hh.regular

private theorem cut_degree {f Q R : Row 4} {l : ℕ} {Γ : Finset K} {s : K → (Polynomial K)}
    (input : CutInput Γ s f Q l) (surfaces : Finset (Ideal GeoJets))
    (origin : ∀ P ∈ surfaces, ∃ h : (intersectionIdeal f Q).IsMinimalPrime P,
      (l : ℕ∞) ≤ cycleLength (intersectionIdeal f Q) P h.isPrime)
    (hR : ∀ P ∈ surfaces, toGeneric R ∉ P) (hwidth : (shape R).b ≤ primaryBox.b) :
    (l : ℚ) * (∑ P ∈ surfaces, ∑ C ∈ (divisorIdeal P R).minimalPrimesFinset, affineDegree C) ≤
      ((shape f).b * primaryBox.b * primaryBox.b : ℕ) := by
  let pair := intersectionIdeal f Q
  let w := cycleWeight pair
  let B := primaryBox.b
  have hc := cutCycle input.small input.proper input.box
  have sub : surfaces ⊆ pair.minimalPrimesFinset := fun P hP =>
    Ideal.mem_minimalPrimesFinset.mpr (origin P hP).choose
  have hwidth' : (toGeneric R).totalDegree ≤ B :=
    (K1_13_6_3_6.totalDegree_toGeneric R).le.trans hwidth
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ P ∈ surfaces, (B : ℚ) * ((w P : ℚ) * affineDegree P) := by
      apply sum_le_sum
      intro P hP
      obtain ⟨hp, hl⟩ := origin P hP
      let := hp.isPrime
      have hl' : (l : ℚ) ≤ w P := by exact_mod_cast Height2307CutEnvelope.cycleWeight_ge hc hp hl
      have hdeg := principalCut_sum_affineDegree_minimalPrimes_le (hR P hP) hwidth'
      exact (mul_le_mul_of_nonneg_left hdeg (by positivity)).trans (by
        rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hl' (affineDegree_nonneg P))
    _ = (B : ℚ) * ∑ P ∈ surfaces, (w P : ℚ) * affineDegree P := (Finset.mul_sum ..).symm
    _ ≤ (B : ℚ) * (((shape f).b * B : ℕ) : ℚ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg sub
        (fun P _ _ => mul_nonneg (by positivity) (affineDegree_nonneg P))).trans hc.weighted_degree
    _ = _ := by push_cast; ring

/-- Assign third-cut curves using the old surface and one regular value section. -/
theorem cover_precise {Γ : Finset K} {s : K → (Polynomial K)} {f Q : Row 4} {l : ℕ}
    (input : CutInput Γ s f Q l) (surfaces : Finset (Ideal GeoJets)) (R : Row 4)
    (origin : ∀ P ∈ surfaces, ∃ h : (intersectionIdeal f Q).IsMinimalPrime P,
      (l : ℕ∞) ≤ cycleLength (intersectionIdeal f Q) P h.isPrime)
    (hwidth : (shape R).b ≤ primaryBox.b)
    (hproper : ∀ P ∈ surfaces, toGeneric R ∉ P)
    (hzero : ∀ γ ∈ Γ, atJet R (extend (s γ)) = 0) :
    ∃ C : Pieces Γ, C.curves s ∧ (∀ i, 0 < C.degree i) ∧
      (∀ γ ∈ Γ, Marked f Q l surfaces (extend (s γ)) → γ ∈ C.union) ∧
      l * C.total ≤ (shape f).b * primaryBox.b * primaryBox.b * chartWidth f ∧
      l * C.n ≤ (shape f).b * primaryBox.b * primaryBox.b := by
  classical
  let T := surfaces.sigma fun P => (divisorIdeal P R).minimalPrimesFinset
  let e := T.equivFin.symm
  let marks (P C : Ideal GeoJets) := Γ.filter fun γ => C ≤ markIdeal (extend (s γ)) ∧
    ∃ r, HighChart f Q l (extend (s γ)) P r
  let d (C : Ideal GeoJets) := ⌊(chartWidth f : ℚ) * affineDegree C⌋₊
  let blocks : Pieces Γ := ⟨T.card, fun i => marks (e i).val.1 (e i).val.2,
    fun _ => filter_subset _ _, fun i => d (e i).val.2⟩
  have square (i : Fin T.card) : CurveSections (blocks.piece i) s (blocks.degree i) ∧
      0 < blocks.degree i := by
    let a := e i
    obtain ⟨hP,hC⟩ := mem_sigma.mp a.property
    exact curve_family input (origin a.val.1 hP).choose (hproper a.val.1 hP)
      (Ideal.mem_minimalPrimesFinset.mp hC)
  refine ⟨blocks, fun i => (square i).1, fun i => (square i).2, ?_, ?_, ?_⟩
  · intro γ hγ hm
    obtain ⟨P, hP, r, hh⟩ := hm
    obtain ⟨C, hC, hγC⟩ := mark_curve hh.point (hzero γ hγ)
    let a : T := ⟨⟨P,C⟩, mem_sigma.mpr ⟨hP, Ideal.mem_minimalPrimesFinset.mpr hC⟩⟩
    apply mem_biUnion.mpr
    refine ⟨T.equivFin a, mem_univ _, ?_⟩
    change γ ∈ marks (e (T.equivFin a)).val.1 (e (T.equivFin a)).val.2
    rw [show e (T.equivFin a) = a from T.equivFin.symm_apply_apply a]
    exact mem_filter.mpr ⟨hγ,hγC,⟨r,hh⟩⟩
  · have htotal : ((blocks.total : ℕ) : ℚ) ≤
        (chartWidth f : ℚ) * ∑ P ∈ surfaces, ∑ C ∈ (divisorIdeal P R).minimalPrimesFinset,
          affineDegree C := by
      unfold Pieces.total
      rw [Nat.cast_sum]
      change (∑ i : Fin T.card, ((d (e i).val.2 : ℕ) : ℚ)) ≤ _
      let value (a : Σ _ : Ideal GeoJets, Ideal GeoJets) : ℚ := (d a.2 : ℚ)
      have eq : (∑ i : Fin T.card, ((d (e i).val.2 : ℕ) : ℚ)) = ∑ a ∈ T, value a := by
        calc
          _ = ∑ a : T, value a.val := Fintype.sum_equiv e _ _ (fun _ => rfl)
          _ = _ := Finset.sum_attach T value
      rw [eq, show T = surfaces.sigma (fun P => (divisorIdeal P R).minimalPrimesFinset) from rfl,
        Finset.sum_sigma, Finset.mul_sum]
      refine sum_le_sum fun P _ => ?_
      rw [Finset.mul_sum]
      exact sum_le_sum fun C _ => Nat.floor_le (mul_nonneg (by positivity) (affineDegree_nonneg C))
    apply (Nat.cast_le (α := ℚ)).mp
    push_cast
    calc
      _ ≤ (l : ℚ) * ((chartWidth f : ℚ) * ∑ P ∈ surfaces,
          ∑ C ∈ (divisorIdeal P R).minimalPrimesFinset, affineDegree C) :=
        mul_le_mul_of_nonneg_left htotal (by positivity)
      _ ≤ _ := by
        rw [mul_left_comm]
        have hc := mul_le_mul_of_nonneg_left
          (cut_degree input surfaces origin hproper hwidth) (by positivity : 0 ≤ (chartWidth f : ℚ))
        push_cast at hc
        exact hc.trans_eq (by ring)

  · have degOne (a : Σ _ : Ideal GeoJets, Ideal GeoJets) (ha : a ∈ T) :
        (1 : ℚ) ≤ affineDegree a.2 := by
      obtain ⟨hP,hC⟩ := mem_sigma.mp ha
      have hp := (origin a.1 hP).choose
      let := hp.isPrime
      have hc := Ideal.mem_minimalPrimesFinset.mp hC
      have hd := principalCut_natDegree_affineHilbertPolynomial_add_one (hproper a.1 hP) hc
      change dimension a.2 + 1 = dimension a.1 at hd
      rw [(cutCycle input.small input.proper input.box).local_bound a.1 hp |>.1] at hd
      have hdim : dimension a.2 = 1 := by omega
      obtain ⟨d, positive, defEq⟩ := curve_degree_nat a.2 hc.isPrime hdim
      rw [defEq]
      exact_mod_cast Nat.succ_le_of_lt positive
    have hnum : (T.card : ℚ) ≤ ∑ a ∈ T, affineDegree a.2 := by
      calc
        _ = ∑ _a ∈ T, (1 : ℚ) := by simp
        _ ≤ _ := Finset.sum_le_sum degOne
    rw [show T = surfaces.sigma (fun P => (divisorIdeal P R).minimalPrimesFinset) from rfl,
      Finset.sum_sigma] at hnum
    apply (Nat.cast_le (α := ℚ)).mp
    push_cast
    have hdeg := cut_degree input surfaces origin hproper hwidth
    push_cast at hdeg
    exact (mul_le_mul_of_nonneg_left hnum (by positivity)).trans hdeg

theorem cover {Γ : Finset K} {s : K → (Polynomial K)} {f Q : Row 4} {l : ℕ}
    (input : CutInput Γ s f Q l) (surfaces : Finset (Ideal GeoJets)) (R : Row 4)
    (origin : ∀ P ∈ surfaces, ∃ h : (intersectionIdeal f Q).IsMinimalPrime P,
      (l : ℕ∞) ≤ cycleLength (intersectionIdeal f Q) P h.isPrime)
    (hwidth : (shape R).b ≤ primaryBox.b)
    (hproper : ∀ P ∈ surfaces, toGeneric R ∉ P)
    (hzero : ∀ γ ∈ Γ, atJet R (extend (s γ)) = 0) :
    ∃ C : Pieces Γ, C.curves s ∧ (∀ i, 0 < C.degree i) ∧
      (∀ γ ∈ Γ, Marked f Q l surfaces (extend (s γ)) → γ ∈ C.union) ∧
      l * C.total ≤ (shape f).b * primaryBox.b * primaryBox.b * chartWidth f := by
  obtain ⟨C,hc,hp,hcover,hcost,_⟩ :=
    cover_precise input surfaces R origin hwidth hproper hzero
  exact ⟨C,hc,hp,hcover,hcost⟩

/-- The charged nonpersistent labels use the third-cut fee alone. -/
theorem count {Γ : Finset K} {s : K → (Polynomial K)} {w : I → K} {f Q : Row 4} {l : ℕ}
    (hmsg : Messages w Γ s) (input : CutInput Γ s f Q l)
    (surfaces : Finset (Ideal GeoJets)) (R : Row 4)
    (origin : ∀ P ∈ surfaces, ∃ h : (intersectionIdeal f Q).IsMinimalPrime P,
      (l : ℕ∞) ≤ cycleLength (intersectionIdeal f Q) P h.isPrime)
    (hwidth : (shape R).b ≤ primaryBox.b)
    (hproper : ∀ P ∈ surfaces, toGeneric R ∉ P)
    (hzero : ∀ γ ∈ Γ, atJet R (extend (s γ)) = 0) :
    let assigned := Γ.filter fun γ => Marked f Q l surfaces (extend (s γ))
    assigned.card ≤ Low6969SharedPrice.nonsharedFee (shape f) l := by
  classical
  obtain ⟨C,hC,hpos,hcover,hdegree⟩ := cover input surfaces R origin hwidth hproper hzero
  have hsub : (Γ.filter fun γ => Marked f Q l surfaces (extend (s γ))) ⊆ C.union :=
    fun γ hγ => hcover _ (mem_filter.mp hγ).1 (mem_filter.mp hγ).2
  apply (card_le_card hsub).trans ((Low6969FatPad.pieces_curve_capacity_integral C hmsg hC hpos).trans ?_)
  unfold Low6969SharedPrice.nonsharedFee K1_13.ceilDiv
  apply (Nat.le_div_iff_mul_le input.positive).mpr
  let numerator := 2 * (shape f).b * primaryBox.b^2 * chartWidth f
  change (2*C.total)*l ≤ numerator+l-1
  have hc : (2*C.total)*l ≤ numerator := by
    simpa only [numerator, pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      using Nat.mul_le_mul_left 2 hdegree
  have hl := input.positive
  omega

theorem count_precise {Γ : Finset K} {s : K → (Polynomial K)} {w : I → K} {f Q : Row 4} {l : ℕ}
    (hmsg : Messages w Γ s) (input : CutInput Γ s f Q l)
    (surfaces : Finset (Ideal GeoJets)) (R : Row 4)
    (origin : ∀ P ∈ surfaces, ∃ h : (intersectionIdeal f Q).IsMinimalPrime P,
      (l : ℕ∞) ≤ cycleLength (intersectionIdeal f Q) P h.isPrime)
    (hwidth : (shape R).b ≤ primaryBox.b)
    (hproper : ∀ P ∈ surfaces, toGeneric R ∉ P)
    (hzero : ∀ γ ∈ Γ, atJet R (extend (s γ)) = 0) :
    let assigned := Γ.filter fun γ => Marked f Q l surfaces (extend (s γ))
    assigned.card ≤ preciseFee (shape f) l := by
  classical
  obtain ⟨C,hC,hpos,hcover,hdegree,hnum⟩ := cover_precise input surfaces R origin hwidth hproper hzero
  have hsub : (Γ.filter fun γ => Marked f Q l surfaces (extend (s γ))) ⊆ C.union :=
    fun γ hγ => hcover _ (mem_filter.mp hγ).1 (mem_filter.mp hγ).2
  have hraw : Low6969Prices.incidenceGap * C.union.card ≤
      Low6969Prices.errors * C.total + Low6969Prices.incidenceGap * C.n :=
    Low6969GeometryCut.pieces_curve_capacity C hmsg hC
  have hgap : 0 < Low6969Prices.incidenceGap := by decide
  have hden : 0 < Low6969Prices.incidenceGap * l := Nat.mul_pos hgap input.positive
  have hc := Nat.mul_le_mul_left l hraw
  have htotal := Nat.mul_le_mul_left Low6969Prices.errors hdegree
  have hparts := Nat.mul_le_mul_left Low6969Prices.incidenceGap hnum
  have hbound : (Low6969Prices.incidenceGap * l) * C.union.card ≤
      (Low6969Prices.errors * chartWidth f + Low6969Prices.incidenceGap) *
        ((shape f).b * primaryBox.b * primaryBox.b) := by
    have step := Nat.add_le_add htotal hparts
    calc
      _ = l * (Low6969Prices.incidenceGap * C.union.card) := by ring
      _ ≤ l * (Low6969Prices.errors * C.total + Low6969Prices.incidenceGap * C.n) := hc
      _ = Low6969Prices.errors * (l * C.total) + Low6969Prices.incidenceGap * (l * C.n) := by ring
      _ ≤ _ := step.trans_eq (by ring)
  have quick := count hmsg input surfaces R origin hwidth hproper hzero
  dsimp only at quick ⊢
  unfold preciseFee
  refine le_min quick ((card_le_card hsub).trans ?_)
  unfold K1_13.ceilDiv
  apply (Nat.le_div_iff_mul_le hden).mpr
  rw [Nat.mul_comm C.union.card]
  change (Low6969Prices.incidenceGap * l) * C.union.card ≤
    (Low6969Prices.errors * chartWidth f + Low6969Prices.incidenceGap) *
      ((shape f).b * primaryBox.b * primaryBox.b) + Low6969Prices.incidenceGap * l - 1
  exact hbound.trans (by omega)

end
end Low6969SharedThirdCut

end Merged_R6960Low6969SharedThirdCut

-- merged module R6960Low6969SharedCount
section Merged_R6960Low6969SharedCount

set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000
namespace Low6969SharedCount
noncomputable section

open P3 (K)
open K1_13 (Row Shape shape chart extend ceilDiv)
open K1_13_6 (GeoJets HighChart HighMark toGeneric intersectionIdeal cycleLength separant)
open K1_13_6_1_2 (VanishesTo pair_height)
open K1_13_6_2 (actualPoint)
open Low6969Prices (Messages SmallFactor ActiveFits physicalDegree primaryBox ProperCut)
open Low6969GeometryCut (CutInput MixedMark highMark_cases)
open Low6969GeometryCut_2 (Branch)
open Low6969SharedPrice (Rate RateFits slope coord)
open Low6969SharedTally (Data hasBranch)
open Low6969SharedTallyNew (tally)
open Low6969SharedTallyNew (tilted_count)
open Low6969SharedTallyOld (orderCost auxiliaryCap continuedCap surfaceCap)
open Low6969SharedPersistent (Persistent)
open Finset
open scoped Polynomial BigOperators
attribute [local instance] Classical.propDecidable
open Low6969GeometryCut (continued_bound le_ceil)
open Low6969GeometryCut_2 (eval_actualPoint genericCoeffs_injective)

theorem shape_valid {f : Row 4} (hf : SmallFactor f) : K1_13_8.Valid (shape f) := by
  refine ⟨hf.2.1,(K1_13_7_1.shape_chamber f).2,?_⟩
  change K1_13.indexDegree f ≤ 3*f.totalDegree
  rw [K1_13_1.indexDegree_eq]
  apply Finset.sup_le
  intro m hm
  have hdeg : (∑ i ∈ m.support,m i)≤f.totalDegree := MvPolynomial.le_totalDegree hm
  have hw : ∀ i : Fin 4, m i*i.val≤3*m i := fun i => by
    rw [Nat.mul_comm (m i)]
    exact Nat.mul_le_mul_right _ (by omega)
  change (∑ i ∈ m.support,m i*i.val) ≤ _
  exact (Finset.sum_le_sum (fun i _ => hw i)).trans
    (by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hdeg)

private def HighOrder (f : Row 4) (k : ℕ) (P : Ideal GeoJets) : Prop :=
  ∃ h : P.IsPrime, @VanishesTo _ _ P h (toGeneric f) (k+1)

private theorem hasBranch_of_mixed {f Q l g S} (h : MixedMark f Q l g)
    (hs : ∀ P, (∃ r, HighChart f Q l g P r) → P∈S) : hasBranch f Q l S g := by
  obtain ⟨surf,r,hz,hE,C,hC,hP,hterminal⟩ := h
  have hr : MvPolynomial.eval (actualPoint g) (toGeneric (separant ((separant^[r]) f))) ≠ 0 := by
    rw [eval_actualPoint]
    exact fun hzero => hz.regular (genericCoeffs_injective (by simpa using hzero))
  have hc : toGeneric (separant ((separant^[r]) f)) ∉ C := fun hmem => hr (hP hmem)
  let b : Branch f Q l := ⟨surf,r,hz.base,hz.high,hz.chart,hz.invariant,hE,C,hC,hc,hterminal⟩
  exact ⟨b,hs surf ⟨r,hz⟩,hP,hr⟩

private theorem high_weight {Γ s f Q l}
    (data : Data Γ s f Q l {P | Persistent Γ s P}) (input : CutInput Γ s f Q l)
    (k : ℕ) :
    ∀ b ∈ data.branches,
      ((if HighOrder f k b.surface then (k+1)*l else l : ℕ) : ℕ∞) ≤
      cycleLength (intersectionIdeal f Q) b.surface b.base.isPrime := by
  classical
  intro b hb
  split_ifs with hh
  · obtain ⟨hP,hf⟩ := hh
    letI := b.base.isPrime
    have hQ := Low6969SharedPersistent.local_order (data.allowed b hb) input.box input.order
    exact Shared50Multiplicity.cycleLength_ge_product_of_minimal b.base
      (K1_13_6_3_6.toGeneric_ne_zero input.small.1.ne_zero)
      (K1_13_7_1.proper_generic f Q input.small.1 input.proper) hf hQ
  · exact b.high

private theorem sum_weights {Γ s f Q l S} (data : Data Γ s f Q l S) (k : ℕ) :
    let high := data.branches.filter (fun b => HighOrder f k b.surface)
    let low := data.branches.filter (fun b => ¬HighOrder f k b.surface)
    orderCost data (fun P => if HighOrder f k P then (k+1)*l else l) =
      l*(tally data low+(k+1)*tally data high) := by
  classical
  let p (b : Branch f Q l) := HighOrder f k b.surface
  let w (b : Branch f Q l) := (if p b then (k+1)*l else l)*(b.weight*(data.points b).card)
  change ∑ b∈data.branches,w b = _
  rw [← Finset.sum_filter_add_sum_filter_not data.branches p w]
  rw [Nat.mul_add,← Nat.mul_assoc]
  unfold tally
  rw [Finset.mul_sum,Finset.mul_sum]
  have hh : ∑ b ∈ data.branches.filter p,w b =
      ∑ b ∈ data.branches.filter p,(l*(k+1))*(b.weight*(data.points b).card) := by
    apply Finset.sum_congr rfl
    intro b hb
    simp only [w,if_pos (Finset.mem_filter.mp hb).2,Nat.mul_comm l (k+1)]
  have hl : ∑ b ∈ data.branches.filter (fun b=>¬p b),w b =
      ∑ b ∈ data.branches.filter (fun b=>¬p b),l*(b.weight*(data.points b).card) := by
    apply Finset.sum_congr rfl
    intro b hb
    simp only [w,if_neg (Finset.mem_filter.mp hb).2]
  rw [hh,hl,Nat.add_comm]

private theorem count_low (select : Low6969SharedChooseCut.Selector) {w Γ s f Q l}
    (hm : Messages w Γ s) (data : Data Γ s f Q l {P | Persistent Γ s P})
    (input : CutInput Γ s f Q l) (u : Rate) (hu : RateFits (shape f) u) :
    tally data (data.branches.filter (fun b => ¬HighOrder f u.split b.surface)) ≤ u.amount := by
  classical
  let F := data.branches.filter (fun b => ¬HighOrder f u.split b.surface)
  let P := F.image Branch.surface
  have memP (b : Branch f Q l) (hb : b∈F) : b.surface∈P := Finset.mem_image.mpr ⟨b,hb,rfl⟩
  have hp : ∀ p∈P, Persistent Γ s p := by
    intro p hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hp
    exact data.allowed b (Finset.mem_filter.mp hb).1
  have hs : ∀ p∈P, Low6969SharedChooseCut.SuitableSurface f u.split p := by
    intro p hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hp
    refine ⟨b.base.isPrime, ?_, b.base.le (Ideal.subset_span (by simp)), ?_⟩
    · exact pair_height (K1_13_6_3_6.toGeneric_ne_zero input.small.1.ne_zero)
        (K1_13_7_1.proper_generic f Q input.small.1 input.proper) b.base
    · exact fun hh => (Finset.mem_filter.mp hb).2 ⟨b.base.isPrime,hh⟩
  have hfpos : 0<f.totalDegree := lt_of_lt_of_le input.small.2.1
    (MvPolynomial.degreeOf_le_totalDegree _ _)
  obtain ⟨r,a,hr,hn,G,hG,hproper,hbox,hcut⟩ :=
    Low6969SharedChooseCut.exists_cut select hm f input.small.1 hfpos u.split u.pivot hu.2.2.1 P hp hs
  exact Low6969SharedTallyNew.count data input F (Finset.filter_subset _ _) G hproper u hu r a hn
    (shape_valid input.small) hbox (fun b hb=>hcut _ (memP b hb))

/-- A proper cut of all persistent surfaces of the indicated anchor order. -/
def TiltedCut {Γ : Finset K} {s : K → (Polynomial K)} (f : Row 4) (u : Rate) : Prop :=
  ∀ (P : Finset (Ideal GeoJets)), (∀ p ∈ P, Persistent Γ s p) →
    (∀ p ∈ P, Low6969SharedChooseCut.SuitableSurface f u.split p) →
    ∃ (n : ℕ) (G : Row 4), 0 < n ∧ (¬ f ∣ G) ∧
      (∀ p ∈ P, ∃ h : (intersectionIdeal f G).IsMinimalPrime p,
        (n : ℕ∞) ≤ cycleLength (intersectionIdeal f G) p h.isPrime) ∧
      Low6969SharedPrice.surface .tilted (shape f) (shape G).chamber ≤ 1920 * u.amount * n

private theorem count_low_tilted {Γ s f Q l}
    (data : Data Γ s f Q l {P | Persistent Γ s P}) (input : CutInput Γ s f Q l)
    (u : Rate) (ht : Low6969Prices.tiltedFits (shape f)) (cut : TiltedCut (Γ := Γ) (s := s) f u) :
    tally data (data.branches.filter (fun b => ¬ HighOrder f u.split b.surface)) ≤ u.amount := by
  classical
  let F := data.branches.filter (fun b => ¬ HighOrder f u.split b.surface)
  let P := F.image Branch.surface
  have hp : ∀ p ∈ P, Persistent Γ s p := by
    intro p hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hp
    exact data.allowed b (Finset.mem_filter.mp hb).1
  have hs : ∀ p ∈ P, Low6969SharedChooseCut.SuitableSurface f u.split p := by
    intro p hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hp
    refine ⟨b.base.isPrime, ?_, b.base.le (Ideal.subset_span (by simp)), ?_⟩
    · exact pair_height (K1_13_6_3_6.toGeneric_ne_zero input.small.1.ne_zero)
        (K1_13_7_1.proper_generic f Q input.small.1 input.proper) b.base
    · exact fun hh => (Finset.mem_filter.mp hb).2 ⟨b.base.isPrime,hh⟩
  obtain ⟨n,G,hn,hproper,horder,hrate⟩ := cut P hp hs
  exact tilted_count data input F (Finset.filter_subset _ _) G hproper n u.amount hn ht
    (fun b hb => horder b.surface (Finset.mem_image.mpr ⟨b,hb,rfl⟩)) hrate

private theorem cover_split {w Γ s f Q l}
    (hm : Messages w Γ s) (input : CutInput Γ s f Q l) :
    ∃ U : Finset K, U.card ≤ Low6969SharedPrice.nonsharedFee (shape f) l ∧
      ∀ γ∈Γ, MixedMark f Q l (extend (s γ)) → γ∈U ∨
        hasBranch f Q l {P | Persistent Γ s P} (extend (s γ)) := by
  classical
  let mins := (intersectionIdeal f Q).finite_minimalPrimes_of_isNoetherianRing
  let S := mins.toFinset.filter (fun P => ¬Persistent Γ s P ∧
    ∃ h : (intersectionIdeal f Q).IsMinimalPrime P,
      (l : ℕ∞)≤cycleLength (intersectionIdeal f Q) P h.isPrime)
  obtain ⟨R,hR,hAvoid⟩ := Low6969SharedPersistent.common_avoider Γ s S
    (fun P hP => (Finset.mem_filter.mp hP).2.1)
  let U := Γ.filter (fun γ => Low6969SharedThirdCut.Marked f Q l S (extend (s γ)))
  have hU : U.card≤Low6969SharedPrice.nonsharedFee (shape f) l :=
    Low6969SharedThirdCut.count hm input S R (fun P hP=>(Finset.mem_filter.mp hP).2.2)
      hR.1 hAvoid hR.2
  refine ⟨U,hU,?_⟩
  intro γ hγ hMixed
  by_cases h : γ∈U
  · exact Or.inl h
  · refine Or.inr (hasBranch_of_mixed hMixed ?_)
    intro P hP
    obtain ⟨r,hchart⟩ := hP
    by_contra hn
    have hP' : P∈S := Finset.mem_filter.mpr
      ⟨mins.mem_toFinset.mpr hchart.base,hn,hchart.base,hchart.high⟩
    exact h (Finset.mem_filter.mpr ⟨hγ,P,hP',r,hchart⟩)

private theorem cover_split_precise {w Γ s f Q l}
    (hm : Messages w Γ s) (input : CutInput Γ s f Q l) :
    ∃ U : Finset K, U.card ≤ Low6969SharedThirdCut.preciseFee (shape f) l ∧
      ∀ γ∈Γ, MixedMark f Q l (extend (s γ)) → γ∈U ∨
        hasBranch f Q l {P | Persistent Γ s P} (extend (s γ)) := by
  classical
  let mins := (intersectionIdeal f Q).finite_minimalPrimes_of_isNoetherianRing
  let S := mins.toFinset.filter (fun P => ¬Persistent Γ s P ∧
    ∃ h : (intersectionIdeal f Q).IsMinimalPrime P,
      (l : ℕ∞)≤cycleLength (intersectionIdeal f Q) P h.isPrime)
  obtain ⟨R,hR,hAvoid⟩ := Low6969SharedPersistent.common_avoider Γ s S
    (fun P hP => (Finset.mem_filter.mp hP).2.1)
  let U := Γ.filter (fun γ => Low6969SharedThirdCut.Marked f Q l S (extend (s γ)))
  have hU : U.card≤Low6969SharedThirdCut.preciseFee (shape f) l :=
    Low6969SharedThirdCut.count_precise hm input S R (fun P hP=>(Finset.mem_filter.mp hP).2.2)
      hR.1 hAvoid hR.2
  refine ⟨U,hU,?_⟩
  intro γ hγ hMixed
  by_cases h : γ∈U
  · exact Or.inl h
  · refine Or.inr (hasBranch_of_mixed hMixed ?_)
    intro P hP
    obtain ⟨r,hchart⟩ := hP
    by_contra hn
    have hP' : P∈S := Finset.mem_filter.mpr
      ⟨mins.mem_toFinset.mpr hchart.base,hn,hchart.base,hchart.high⟩
    exact h (Finset.mem_filter.mpr ⟨hγ,P,hP',r,hchart⟩)

private theorem final_fee {x : Shape} {l K aux curves surfaces L H : ℕ}
    (u : Rate)
    (hold : aux+curves+surfaces+(L+(u.split+1)*H)≤Low6969Prices.physicalPrice x l K)
    (hbase : aux+curves+surfaces≤Low6969SharedPrice.additiveBase x l)
    (hlow : L≤u.amount) :
    aux+curves+surfaces+(L+H)+Low6969SharedPrice.nonsharedFee x l ≤
      Low6969SharedPrice.price x l K u := by
  unfold Low6969SharedPrice.price
  apply Nat.add_le_add_right
  apply le_ceil (by omega)
  calc
    _ = (aux+curves+surfaces+(L+(u.split+1)*H)) +
        u.split*(aux+curves+surfaces)+u.split*L := by ring
    _ ≤ Low6969Prices.physicalPrice x l K + u.split*Low6969SharedPrice.additiveBase x l +
        u.split*u.amount := Nat.add_le_add
          (Nat.add_le_add hold (Nat.mul_le_mul_left _ hbase)) (Nat.mul_le_mul_left _ hlow)
    _ ≤ _ := Nat.le_add_right _ _

theorem cover_counts_precise {w Γ s f Q l} (hm : Messages w Γ s)
    (input : CutInput Γ s f Q l) (data : Data Γ s f Q l {P | Persistent Γ s P}) :
    ∃ a c d : ℕ,
      Γ.card ≤ a+c+d+tally data data.branches+Low6969SharedThirdCut.preciseFee (shape f) l ∧
      a ≤ auxiliaryCap (shape f) ∧ l*c ≤ continuedCap (shape f) ∧ d ≤ surfaceCap (shape f) := by
  classical
  obtain ⟨U,hU,hUC⟩ := cover_split_precise hm input
  obtain ⟨A,B,hA,hAC,hAB,hAB'⟩ := Low6969GeometryCut_1.proof Γ s f Q l input
  obtain ⟨C,E,hC,hEC,hCP,hCB⟩ := data.pieces input
  obtain ⟨D,F,hD,hF,hDP,hFP,hDF,hDB,hFB⟩ := continued_bound Γ s f Q l input
  let a := A.union.card+B.card
  let c := D.union.card
  let d := F.union.card
  have hCover : Γ ⊆ ((A.union ∪ B) ∪ (C.union ∪ E)) ∪ (D.union ∪ F.union) ∪ U := by
    intro γ hγ
    by_cases hh : HighMark f Q l (extend (s γ))
    · have hdeg : (extend (s γ)).natDegree ≤ physicalDegree := by
        rw [Polynomial.natDegree_map]
        exact hm.degree γ hγ
      rcases highMark_cases hdeg hh with h | h
      · rcases hUC γ hγ h with hU | hP
        · exact Finset.mem_union_right _ hU
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (hCP γ hγ hP)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hDF γ hγ h))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (hAC γ hγ hh)))
  have hM : C.union.card+E.card ≤ tally data data.branches := by
    have hCC := Low6969GeometryCut.pieces_curve_capacity_integral C hm hC hEC
    change 2*C.total+E.card≤tally data data.branches at hCB
    omega
  have hCard : Γ.card ≤ a+c+d+tally data data.branches+Low6969SharedThirdCut.preciseFee (shape f) l := by
    have h0 := Finset.card_le_card hCover
    have h1 := Finset.card_union_le (((A.union∪B)∪(C.union∪E))∪(D.union∪F.union)) U
    have h2 := Finset.card_union_le ((A.union∪B)∪(C.union∪E)) (D.union∪F.union)
    have h3 := Finset.card_union_le (A.union∪B) (C.union∪E)
    have h4 := Finset.card_union_le A.union B
    have h5 := Finset.card_union_le C.union E
    have h6 := Finset.card_union_le D.union F.union
    dsimp only [a,c,d]
    omega
  have hAux : a≤auxiliaryCap (shape f) := by
    unfold auxiliaryCap
    apply le_ceil (by decide)
    have hA' := Low6969GeometryCut.pieces_curve_capacity A hm hA
    dsimp only [a]
    omega
  have hCurve : l*c≤continuedCap (shape f) := by
    unfold continuedCap
    apply le_ceil (by decide)
    have hD' := Nat.mul_le_mul_left l (Low6969GeometryCut.pieces_curve_capacity_integral D hm hD hDP)
    change l*D.total ≤ Low6969GeometryCut.membershipDegree (shape f) at hDB
    have hD'' : l*c ≤ 2*Low6969GeometryCut.membershipDegree (shape f) := by
      rw [Nat.mul_left_comm] at hD'
      dsimp only [c]
      omega
    omega
  have hSurface : d≤surfaceCap (shape f) := by
    change F.union.card≤2*(133378*(shape f).b*primaryBox.b)
    have hF' := Low6969GeometryCut.pieces_surface_capacity F hm hF hFP
    change 2*F.total ≤ 133378*(shape f).b*primaryBox.b at hFB
    exact hF'.trans ((show 4*F.total=2*(2*F.total) by ring).le.trans
      (Nat.mul_le_mul_left 2 hFB))
  exact ⟨a,c,d,hCard,hAux,hCurve,hSurface⟩

theorem cover_counts {w Γ s f Q l} (hm : Messages w Γ s)
    (input : CutInput Γ s f Q l) (data : Data Γ s f Q l {P | Persistent Γ s P}) :
    ∃ a c d : ℕ,
      Γ.card ≤ a+c+d+tally data data.branches+Low6969SharedPrice.nonsharedFee (shape f) l ∧
      a ≤ auxiliaryCap (shape f) ∧ l*c ≤ continuedCap (shape f) ∧ d ≤ surfaceCap (shape f) := by
  classical
  obtain ⟨U,hU,hUC⟩ := cover_split hm input
  obtain ⟨A,B,hA,hAC,hAB,hAB'⟩ := Low6969GeometryCut_1.proof Γ s f Q l input
  obtain ⟨C,E,hC,hEC,hCP,hCB⟩ := data.pieces input
  obtain ⟨D,F,hD,hF,hDP,hFP,hDF,hDB,hFB⟩ := continued_bound Γ s f Q l input
  let a := A.union.card+B.card
  let c := D.union.card
  let d := F.union.card
  have hCover : Γ ⊆ ((A.union ∪ B) ∪ (C.union ∪ E)) ∪ (D.union ∪ F.union) ∪ U := by
    intro γ hγ
    by_cases hh : HighMark f Q l (extend (s γ))
    · have hdeg : (extend (s γ)).natDegree ≤ physicalDegree := by
        rw [Polynomial.natDegree_map]
        exact hm.degree γ hγ
      rcases highMark_cases hdeg hh with h | h
      · rcases hUC γ hγ h with hU | hP
        · exact Finset.mem_union_right _ hU
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (hCP γ hγ hP)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hDF γ hγ h))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (hAC γ hγ hh)))
  have hM : C.union.card+E.card ≤ tally data data.branches := by
    have hCC := Low6969GeometryCut.pieces_curve_capacity_integral C hm hC hEC
    change 2*C.total+E.card≤tally data data.branches at hCB
    omega
  have hCard : Γ.card ≤ a+c+d+tally data data.branches+Low6969SharedPrice.nonsharedFee (shape f) l := by
    have h0 := Finset.card_le_card hCover
    have h1 := Finset.card_union_le (((A.union∪B)∪(C.union∪E))∪(D.union∪F.union)) U
    have h2 := Finset.card_union_le ((A.union∪B)∪(C.union∪E)) (D.union∪F.union)
    have h3 := Finset.card_union_le (A.union∪B) (C.union∪E)
    have h4 := Finset.card_union_le A.union B
    have h5 := Finset.card_union_le C.union E
    have h6 := Finset.card_union_le D.union F.union
    dsimp only [a,c,d]
    omega
  have hAux : a≤auxiliaryCap (shape f) := by
    unfold auxiliaryCap
    apply le_ceil (by decide)
    have hA' := Low6969GeometryCut.pieces_curve_capacity A hm hA
    dsimp only [a]
    omega
  have hCurve : l*c≤continuedCap (shape f) := by
    unfold continuedCap
    apply le_ceil (by decide)
    have hD' := Nat.mul_le_mul_left l (Low6969GeometryCut.pieces_curve_capacity_integral D hm hD hDP)
    change l*D.total ≤ Low6969GeometryCut.membershipDegree (shape f) at hDB
    have hD'' : l*c ≤ 2*Low6969GeometryCut.membershipDegree (shape f) := by
      rw [Nat.mul_left_comm] at hD'
      dsimp only [c]
      omega
    omega
  have hSurface : d≤surfaceCap (shape f) := by
    change F.union.card≤2*(133378*(shape f).b*primaryBox.b)
    have hF' := Low6969GeometryCut.pieces_surface_capacity F hm hF hFP
    change 2*F.total ≤ 133378*(shape f).b*primaryBox.b at hFB
    exact hF'.trans ((show 4*F.total=2*(2*F.total) by ring).le.trans
      (Nat.mul_le_mul_left 2 hFB))
  exact ⟨a,c,d,hCard,hAux,hCurve,hSurface⟩

private theorem count_of_low {w Γ s} (hm : Messages w Γ s) (f : Row 4)
    (hf : SmallFactor f) (cap : ℕ) (hcap : ActiveFits f cap)
    (hOn : ∀ γ ∈ Γ, K1_13.OnFactor f (extend (s γ)))
    (l : ℕ) (hl : 0 < l) (hCut : ProperCut f Γ s l) (u : Rate)
    (bound : ∀ Q, CutInput Γ s f Q l → ∀ data : Data Γ s f Q l {P | Persistent Γ s P},
      tally data (data.branches.filter (fun b => ¬ HighOrder f u.split b.surface)) ≤ u.amount) :
    Γ.card ≤ Low6969SharedPrice.price (shape f) l cap u := by
  classical
  obtain ⟨Q,hproper,hbox,hweight,hQ,horder⟩ := hCut
  have input : CutInput Γ s f Q l :=
    ⟨hm.distinct,hm.degree,hf,hOn,hl,hproper,hbox,hweight,horder⟩
  let data : Data Γ s f Q l {P | Persistent Γ s P} := Low6969SharedTally.build _
  let low := data.branches.filter (fun b => ¬HighOrder f u.split b.surface)
  let high := data.branches.filter (fun b => HighOrder f u.split b.surface)
  let L := tally data low
  let H := tally data high
  have hLow : L≤u.amount := bound Q input data
  have hSum : tally data data.branches = L+H := by
    unfold L H low high tally
    rw [Nat.add_comm]
    exact (Finset.sum_filter_add_sum_filter_not data.branches
      (fun b => HighOrder f u.split b.surface) _).symm
  obtain ⟨a,c,d,hCard,hAux,hCurve,hSurface⟩ := cover_counts hm input data
  rw [hSum] at hCard
  let weight (P : Ideal GeoJets) := if HighOrder f u.split P then (u.split+1)*l else l
  have hW : l*(L+(u.split+1)*H) ≤ orderCost data weight := (sum_weights data u.split).ge
  have hold := Low6969SharedTallyOld.physical_bound data input cap hcap hQ weight
    (high_weight data input u.split) hAux hCurve hSurface hW
  have hbase := Low6969SharedTallyOld.additive_le hl hAux hCurve hSurface
  exact hCard.trans (final_fee u hold hbase hLow)

/-- Count marks using a separate construction for the common tilted surface cut. -/
theorem tilted_proof {w Γ s} (hm : Messages w Γ s) (f : Row 4) (hf : SmallFactor f)
    (cap : ℕ) (hcap : ActiveFits f cap) (hOn : ∀ γ ∈ Γ, K1_13.OnFactor f (extend (s γ)))
    (l : ℕ) (hl : 0 < l) (hCut : ProperCut f Γ s l) (u : Rate)
    (ht : Low6969Prices.tiltedFits (shape f)) (cut : TiltedCut (Γ := Γ) (s := s) f u) :
    Γ.card ≤ Low6969SharedPrice.price (shape f) l cap u :=
  count_of_low hm f hf cap hcap hOn l hl hCut u (fun _ input data => count_low_tilted data input u ht cut)

theorem proof_of_selector (select : Low6969SharedChooseCut.Selector) : Low6969SharedPrice.cShared := by
  intro w Γ s hm f hf cap hcap hOn l hl hCut u hu
  exact count_of_low hm f hf cap hcap hOn l hl hCut u (fun _ input data => count_low select hm data input u hu)

end
end Low6969SharedCount

end Merged_R6960Low6969SharedCount

-- merged module R6960Low6969WeightedTally
section Merged_R6960Low6969WeightedTally

set_option Elab.async false
set_option maxHeartbeats 1500000

namespace Low6969WeightedTally
noncomputable section

open P3 (K)
open K1_13 (Row shape ceilDiv)
open K1_13_6 (GeoJets toGeneric intersectionIdeal cycleLength)
open K1_13_6_1_2 (VanishesTo pair_height)
open Low6969Prices (Messages SmallFactor ActiveFits ProperCut)
open Low6969GeometryCut (CutInput)
open Low6969GeometryCut_2 (Branch)
open Low6969SharedPrice (Rate surface surfaceScale)
open Low6969SharedTally (Data)
open Low6969SharedTallyNew (tally)
open Low6969SharedTallyOld (orderCost auxiliaryCap continuedCap surfaceCap)
open Low6969SharedPersistent (Persistent)
open Low6969GeometryCut (le_ceil)
open scoped Polynomial BigOperators ENat

variable {Γ : Finset K} {s : K → (Polynomial K)} {f Q : Row 4} {l : ℕ}
  {S : Set (Ideal GeoJets)}

def weighted (D : Data Γ s f Q l S) (F : Finset (Branch f Q l))
    (w : Ideal GeoJets → ℕ) : ℕ :=
  ∑ b ∈ F, w b.surface * (b.weight * (D.points b).card)

theorem tilted (D : Data Γ s f Q l S) (input : CutInput Γ s f Q l)
    (F : Finset (Branch f Q l)) (hF : F ⊆ D.branches) (G : Row 4) (hproper : ¬ f ∣ G)
    (w : Ideal GeoJets → ℕ) (n limit : ℕ) (hn : 0 < n) (htilt : Low6969Prices.tiltedFits (shape f))
    (hcut : ∀ b ∈ F, ∃ h : (intersectionIdeal f G).IsMinimalPrime b.surface,
      ((n * w b.surface : ℕ) : ℕ∞) ≤ cycleLength (intersectionIdeal f G) b.surface h.isPrime)
    (hsize : surface .tilted (shape f) (shape G).chamber ≤ 1920 * limit * n) :
    weighted D F w ≤ limit := by
  let p := (shape f).chamber
  let q := (shape G).chamber
  have ht : 1 ≤ p.t := input.small.2.1
  have hq : Low48BentLattice.Chamber (q,0) :=
    ⟨(K1_13_7_1.shape_chamber G).1, (K1_13_7_1.shape_chamber G).2, Nat.zero_le _⟩
  have hfamily := Low6969SharedBentCaps.caps_chamber (K1_13_7_1.shape_chamber f).1 ht htilt.1 hq
  let R := Low48BentCycle.rawFamily (Low6969SharedBentCaps.caps p q)
  let B := Low48BentCycle.capFamily (Low6969SharedBentCaps.caps p q)
  have h := Low6969SharedCycleBound.bound_with_cut (R := R) (B := B)
    Low6969SharedBentCaps.ordinary_doubled f Q G l input.small hproper (fun P => n * w P)
    (Low48BentCycle.old_section ⟨le_max_left _ _, le_rfl, le_rfl⟩)
    (Low48BentCycle.old_section ⟨le_max_left _ _, le_rfl, le_rfl⟩)
    F D.points (fun b hb => D.bent input (Low6969SharedBentCaps.chart q ht) b (hF hb)) hcut
  have hh := (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℚ) ≤ 60 * 32)).trans
    (Low6969SharedBentCaps.ordinary_budget hfamily)
  have hnum : 1920 * n * weighted D F w ≤ surface .tilted (shape f) (shape G).chamber := by
    norm_num only [show (60 : ℚ) * 32 = 1920 by norm_num] at hh
    apply (Nat.cast_le (α := ℚ)).mp
    simpa only [weighted, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, ← Finset.mul_sum,
      mul_comm, mul_left_comm, mul_assoc, surface] using hh
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 1920) hn)
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hnum.trans hsize

def Relevant (f : Row 4) (u : Rate) (order : Ideal GeoJets → ℕ) (P : Ideal GeoJets) : Prop :=
  P.IsPrime ∧ P.height = 2 ∧ toGeneric f ∈ P ∧ order P ≤ u.split

def Cut {Γ : Finset K} {s : K → (Polynomial K)} (f : Row 4) (u : Rate)
    (order : Ideal GeoJets → ℕ) : Prop :=
  ∀ (P : Finset (Ideal GeoJets)), (∀ p ∈ P, Persistent Γ s p) →
    (∀ p ∈ P, Relevant f u order p) →
    ∃ (n : ℕ) (G : Row 4), 0 < n ∧ (¬ f ∣ G) ∧
      (∀ N > 0, ∀ p ∈ P, ∃ h : (intersectionIdeal f (G^N)).IsMinimalPrime p,
        ((N * n * (u.split + 1 - order p) : ℕ) : ℕ∞) ≤
          cycleLength (intersectionIdeal f (G^N)) p h.isPrime) ∧
      surface u.kind (shape f) (shape G).chamber ≤ surfaceScale u.kind * (u.split * u.amount) * n

private theorem deficit_bound (data : Data Γ s f Q l {P | Persistent Γ s P})
    (input : CutInput Γ s f Q l) (u : Rate)
    (hk : u.kind = .tilted) (ht : Low6969Prices.tiltedFits (shape f))
    (order : Ideal GeoJets → ℕ) (cut : Cut (Γ := Γ) (s := s) f u order) :
    weighted data data.branches (fun p => u.split + 1 - order p) ≤ u.split * u.amount := by
  classical
  let F := data.branches.filter (fun b => order b.surface ≤ u.split)
  let P := F.image Branch.surface
  have hp : ∀ p ∈ P, Persistent Γ s p := by
    intro p hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
    exact data.allowed b (Finset.mem_filter.mp hb).1
  have hs : ∀ p ∈ P, Relevant f u order p := by
    intro p hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨b.base.isPrime,
      pair_height (K1_13_6_3_6.toGeneric_ne_zero input.small.1.ne_zero)
        (K1_13_7_1.proper_generic f Q input.small.1 input.proper) b.base,
      b.base.le (Ideal.subset_span (by simp)), (Finset.mem_filter.mp hb).2⟩
  obtain ⟨n, G, hn, hproper, hlength, hsize⟩ := cut P hp hs
  let w (p : Ideal GeoJets) := u.split + 1 - order p
  have cutLength (N : ℕ) (hN : 0 < N) (b : Branch f Q l) (hb : b ∈ F) :=
    hlength N hN b.surface (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
  have hF : weighted data F w ≤ u.split * u.amount := by
    exact tilted data input F (Finset.filter_subset _ _) G hproper w n (u.split * u.amount) hn ht
      (fun b hb => by simpa only [pow_one, one_mul] using cutLength 1 (by decide) b hb)
      (by simpa only [hk, surfaceScale] using hsize)
  refine le_trans ?_ hF
  unfold weighted F
  rw [Finset.sum_filter]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : order b.surface ≤ u.split
  · simp only [if_pos hb, w]
  · have hz : u.split + 1 - order b.surface = 0 := Nat.sub_eq_zero_of_le (by omega)
    simp only [if_neg hb, hz, Nat.zero_mul]

theorem count {w} (hm : Messages w Γ s) (f : Row 4) (hf : SmallFactor f)
    (cap : ℕ) (hcap : ActiveFits f cap) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (l : ℕ) (hl : 0 < l) (hproper : ProperCut f Γ s l) (u : Rate)
    (hk : u.kind = .tilted) (ht : Low6969Prices.tiltedFits (shape f)) (order : Ideal GeoJets → ℕ)
    (horder : ∀ p (hp : p.IsPrime), toGeneric f ∈ p → order p ≤ u.split + 1 ∧
      @VanishesTo _ _ p hp (toGeneric f) (order p))
    (cut : Cut (Γ := Γ) (s := s) f u order) :
    Γ.card ≤ Low6969SharedPrice.price (shape f) l cap u := by
  classical
  obtain ⟨Q, hQprop, hbox, hweight, hQ, hcontact⟩ := hproper
  have input : CutInput Γ s f Q l := ⟨hm.distinct, hm.degree, hf, hon, hl, hQprop, hbox, hweight, hcontact⟩
  let data : Data Γ s f Q l {P | Persistent Γ s P} := Low6969SharedTally.build _
  obtain ⟨a, c, d, hCard, ha, hc, hd⟩ := Low6969SharedCount.cover_counts hm input data
  let G := tally data data.branches
  let W := weighted data data.branches order
  let E := weighted data data.branches (fun p => u.split + 1 - order p)
  have hs : ∀ b ∈ data.branches, order b.surface ≤ u.split + 1 ∧
      @VanishesTo _ _ b.surface b.base.isPrime (toGeneric f) (order b.surface) := by
    intro b _
    exact horder _ _ (b.base.le (Ideal.subset_span (by simp)))
  have hsum : (u.split + 1) * G = W + E := by
    unfold G W E tally weighted
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    rw [← Nat.add_mul, Nat.add_sub_of_le ((hs b hb).1)]
  let weight (p : Ideal GeoJets) := l * order p
  have hweightCharge : l * W ≤ orderCost data weight := by
    unfold W weighted orderCost weight
    rw [Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl (fun _ _ => by ring))
  have hlength : ∀ b ∈ data.branches, (weight b.surface : ℕ∞) ≤
      cycleLength (intersectionIdeal f Q) b.surface b.base.isPrime := by
    intro b hb
    letI := b.base.isPrime
    rw [show weight b.surface = order b.surface * l by simp [weight, Nat.mul_comm]]
    exact Shared50Multiplicity.cycleLength_ge_product_of_minimal b.base
      (K1_13_6_3_6.toGeneric_ne_zero hf.1.ne_zero)
      (K1_13_7_1.proper_generic f Q hf.1 hQprop) (hs b hb).2
      (Low6969SharedPersistent.local_order (data.allowed b hb) input.box input.order)
  have hphys := Low6969SharedTallyOld.physical_bound data input cap hcap hQ weight
    hlength ha hc hd hweightCharge
  have hbase := Low6969SharedTallyOld.additive_le hl ha hc hd
  have hgap : E ≤ u.split * u.amount := deficit_bound data input u hk ht order cut
  refine hCard.trans (Nat.add_le_add_right ?_ _)
  apply le_ceil (by omega)
  calc
    (a + c + d + G) * (u.split + 1) =
        (a + c + d + W) + u.split * (a + c + d) + E := by
      calc
        _ = (a + c + d) + u.split * (a + c + d) + (u.split + 1) * G := by ring
        _ = _ := by rw [hsum]; ring
    _ ≤ Low6969Prices.physicalPrice (shape f) l cap + u.split * Low6969SharedPrice.additiveBase (shape f) l
        + u.split * u.amount := Nat.add_le_add (Nat.add_le_add hphys (Nat.mul_le_mul_left _ hbase)) hgap
    _ ≤ _ := Nat.le_add_right _ _

end
end Low6969WeightedTally

end Merged_R6960Low6969WeightedTally
end Z6969Source2406

-- Source: ProximityPrize.SubmissionLower.Low6969RetainedPrimary
section Z6969Source2407
set_option autoImplicit true
set_option Elab.async false

-- merged module R6960Low6969RetainedPhysicalBank
section Merged_R6960Low6969RetainedPhysicalBank

set_option autoImplicit false
set_option Elab.async false
namespace Low6969RetainedCut
noncomputable section
open P3 (I K node)
open K1_13 (Geom Row shape InBox extend embed Contact OrderAt)
open Low6969Prices (Messages physicalDegree TrueWeightLE ActiveFits primaryBox primaryCutoff
  agreement layerWidth layerNeed)
open K1_13_3 (symbolAt)
open Polynomial
open scoped Polynomial BigOperators

/-- The accepted Low6969OrderProof.BankRow, abstracting only the published taper predicate. -/
def physicalRow (jets : Row 4 → Prop) (w : I → K) (T : ℕ) (P : Row 4) : Prop :=
  InBox (shape P) primaryBox ∧ TrueWeightLE P T ∧ jets P ∧ Contact w P




/-- The published floor-plus-one layer identity, with the nonzero remainder required for strict rank. -/
theorem sufficient_rank {rank width need : ℕ} (h : rank/width+1=need)
    (positive_remainder : 0 < rank%width) : width*(need-1)<rank := by
  rw [← h,Nat.add_sub_cancel]
  have total := Nat.mod_add_div rank width
  omega

end
end Low6969RetainedCut

end Merged_R6960Low6969RetainedPhysicalBank

end Z6969Source2407

end Merged_Z6969Pack0851

end Merged_Z6969Pack0851

-- merge9 module Z6970H2307GateDispatchData
section Merged_Z6970H2307GateDispatchData
set_option Elab.async false

-- merged module Z6970H2307GateRay
section Merged_Z6970H2307GateRay

set_option autoImplicit false
set_option Elab.async false

namespace Low6969GateBilinear
open K1_13

def Nt (B1 J2 t k h1 h2 x1 x2 x3 y1 y2 y3 : ℤ) : ℤ :=
  (-960*(2*J2*h1*h2 - 2*J2*h1*k*t + J2*h1*k - 2*J2*h1*t - J2*h1 - 2*J2*h2*k*t + J2*h2*k - 2*J2*h2 - 2*J2*k^2*t - 2*J2*k*t - 4*J2*k - 2*J2 - 2*h1*h2*t + 3*h1*k*t^2 - 2*h1*k*t + 3*h1*t^2 + 3*h2*k*t^2 - 2*h2*k*t + 2*h2*t + 3*k^2*t^2 + 3*k*t^2 + 4*k*t + 2*t - 4)) * x1 * y2
  + (960*(J2^2*h1*k + J2^2*h1 + J2^2*h2*k + J2^2*k^2 + J2^2*k + 2*J2*h1*h2 - 6*J2*h1*k*t + 2*J2*h1*k - 6*J2*h1*t - 6*J2*h2*k*t + 2*J2*h2*k - 2*J2*h2 - 6*J2*k^2*t - 6*J2*k*t - 4*J2*k - 2*J2 - 6*h1*h2*t + 4*h1*h2 + 9*h1*k*t^2 - 6*h1*k*t + 9*h1*t^2 - 4*h1 + 9*h2*k*t^2 - 6*h2*k*t + 6*h2*t - 4*h2 + 9*k^2*t^2 + 9*k*t^2 + 12*k*t + 6*t + 4)) * x1 * y3
  + (-960*(2*J2*h1*h2 - 2*J2*h1*k*t + J2*h1*k - 2*J2*h1*t - J2*h1 - 2*J2*h2*k*t + J2*h2*k - 2*J2*h2 - 2*J2*k^2*t - 2*J2*k*t - 4*J2*k - 2*J2 - 2*h1*h2*t + 3*h1*k*t^2 - 2*h1*k*t + 3*h1*t^2 + 3*h2*k*t^2 - 2*h2*k*t + 2*h2*t + 3*k^2*t^2 + 3*k*t^2 + 4*k*t + 2*t - 4)) * x2 * y1
  + (480*(-4*B1*h1*h2 + 4*B1*h1*k*t - 2*B1*h1*k + 4*B1*h1*t + 2*B1*h1 + 4*B1*h2*k*t - 2*B1*h2*k + 4*B1*h2 + 4*B1*k^2*t + 4*B1*k*t + 8*B1*k + 4*B1 + 6*J2*h1*h2 - 6*J2*h1*k*t + 3*J2*h1*k - 6*J2*h1*t - 3*J2*h1 - 6*J2*h2*k*t + 3*J2*h2*k - 6*J2*h2 - 6*J2*k^2*t - 6*J2*k*t - 12*J2*k - 6*J2 - 4*h1*h2*t - 2*h1*h2 + 7*h1*k*t^2 - 4*h1*k*t + 7*h1*t^2 + 2*h1 + 7*h2*k*t^2 - 4*h2*k*t + 4*h2*t + 2*h2 + 7*k^2*t^2 + 7*k*t^2 + 8*k*t + 4*t - 12)) * x2 * y2
  + (-480*(-4*B1*J2*h1*k - 4*B1*J2*h1 - 4*B1*J2*h2*k - 4*B1*J2*k^2 - 4*B1*J2*k - 4*B1*h1*h2 + 12*B1*h1*k*t - 4*B1*h1*k + 12*B1*h1*t + 12*B1*h2*k*t - 4*B1*h2*k + 4*B1*h2 + 12*B1*k^2*t + 12*B1*k*t + 8*B1*k + 4*B1 + 3*J2^2*h1*k + 3*J2^2*h1 + 3*J2^2*h2*k + 3*J2^2*k^2 + 3*J2^2*k + 4*J2*h1*h2 - 14*J2*h1*k*t + 4*J2*h1*k - 14*J2*h1*t - 14*J2*h2*k*t + 4*J2*h2*k - 4*J2*h2 - 14*J2*k^2*t - 14*J2*k*t - 8*J2*k - 4*J2 - 8*h1*h2*t + 4*h1*h2 + 15*h1*k*t^2 - 8*h1*k*t + 15*h1*t^2 - 4*h1 + 15*h2*k*t^2 - 8*h2*k*t + 8*h2*t - 4*h2 + 15*k^2*t^2 + 15*k*t^2 + 16*k*t + 8*t + 4)) * x2 * y3
  + (960*(J2^2*h1*k + J2^2*h1 + J2^2*h2*k + J2^2*k^2 + J2^2*k + 2*J2*h1*h2 - 6*J2*h1*k*t + 2*J2*h1*k - 6*J2*h1*t - 6*J2*h2*k*t + 2*J2*h2*k - 2*J2*h2 - 6*J2*k^2*t - 6*J2*k*t - 4*J2*k - 2*J2 - 6*h1*h2*t + 4*h1*h2 + 9*h1*k*t^2 - 6*h1*k*t + 9*h1*t^2 - 4*h1 + 9*h2*k*t^2 - 6*h2*k*t + 6*h2*t - 4*h2 + 9*k^2*t^2 + 9*k*t^2 + 12*k*t + 6*t + 4)) * x3 * y1
  + (-480*(-4*B1*J2*h1*k - 4*B1*J2*h1 - 4*B1*J2*h2*k - 4*B1*J2*k^2 - 4*B1*J2*k - 4*B1*h1*h2 + 12*B1*h1*k*t - 4*B1*h1*k + 12*B1*h1*t + 12*B1*h2*k*t - 4*B1*h2*k + 4*B1*h2 + 12*B1*k^2*t + 12*B1*k*t + 8*B1*k + 4*B1 + 3*J2^2*h1*k + 3*J2^2*h1 + 3*J2^2*h2*k + 3*J2^2*k^2 + 3*J2^2*k + 4*J2*h1*h2 - 14*J2*h1*k*t + 4*J2*h1*k - 14*J2*h1*t - 14*J2*h2*k*t + 4*J2*h2*k - 4*J2*h2 - 14*J2*k^2*t - 14*J2*k*t - 8*J2*k - 4*J2 - 8*h1*h2*t + 4*h1*h2 + 15*h1*k*t^2 - 8*h1*k*t + 15*h1*t^2 - 4*h1 + 15*h2*k*t^2 - 8*h2*k*t + 8*h2*t - 4*h2 + 15*k^2*t^2 + 15*k*t^2 + 16*k*t + 8*t + 4)) * x3 * y2
  + (480*(-12*B1*J2*h1*k - 12*B1*J2*h1 - 12*B1*J2*h2*k - 12*B1*J2*k^2 - 12*B1*J2*k - 12*B1*h1*h2 + 36*B1*h1*k*t - 12*B1*h1*k + 36*B1*h1*t + 36*B1*h2*k*t - 12*B1*h2*k + 12*B1*h2 + 36*B1*k^2*t + 36*B1*k*t + 24*B1*k + 12*B1 + 7*J2^2*h1*k + 7*J2^2*h1 + 7*J2^2*h2*k + 7*J2^2*k^2 + 7*J2^2*k + 8*J2*h1*h2 - 30*J2*h1*k*t + 8*J2*h1*k - 30*J2*h1*t - 30*J2*h2*k*t + 8*J2*h2*k - 8*J2*h2 - 30*J2*k^2*t - 30*J2*k*t - 16*J2*k - 8*J2 - 12*h1*h2*t + 4*h1*h2 + 27*h1*k*t^2 - 12*h1*k*t + 27*h1*t^2 - 4*h1 + 27*h2*k*t^2 - 12*h2*k*t + 12*h2*t - 4*h2 + 27*k^2*t^2 + 27*k*t^2 + 24*k*t + 12*t + 4)) * x3 * y3

structure TP where
  B1 : ℤ
  J2 : ℤ
  t : ℤ
  k : ℤ
  h1 : ℤ
  h2 : ℤ

def TP.eval (P : TP) (x1 x2 x3 y1 y2 y3 : ℤ) : ℤ :=
  Nt P.B1 P.J2 P.t P.k P.h1 P.h2 x1 x2 x3 y1 y2 y3

def TP.cone (P : TP) (c1 c2 c3 d1 d2 d3 : ℤ) : ℤ :=
  P.eval (c1 + c2 + 3*c3) (c2 + 3*c3) c3 (d1 + d2 + 3*d3) (d2 + 3*d3) d3

def TP.ray (P : TP) (i k : Fin 3) : ℤ :=
  P.cone (if i = 0 then 1 else 0) (if i = 1 then 1 else 0) (if i = 2 then 1 else 0)
    (if k = 0 then 1 else 0) (if k = 1 then 1 else 0) (if k = 2 then 1 else 0)

def tpOf (p : Shape) (k h1 h2 : ℕ) : TP :=
  ⟨((p.b - 1 : ℕ) : ℤ), ((p.j - 2 : ℕ) : ℤ), p.t, k, h1, h2⟩

def No (z1 z2 z3 w1 w2 w3 x1 x2 x3 y1 y2 y3 : ℤ) : ℤ :=
  (0) * x1 * y1
  + (16*(w2*z3 + w3*z2 - 3*w3*z3)) * x1 * y2
  + (16*(w2 - 3*w3)*(z2 - 3*z3)) * x1 * y3
  + (16*(w2*z3 + w3*z2 - 3*w3*z3)) * x2 * y1
  + (8*(2*w1*z3 - 3*w2*z3 + 2*w3*z1 - 3*w3*z2 + 7*w3*z3)) * x2 * y2
  + (8*(2*w1*z2 - 6*w1*z3 + 2*w2*z1 - 3*w2*z2 + 7*w2*z3 - 6*w3*z1 + 7*w3*z2 - 15*w3*z3)) * x2 * y3
  + (16*(w2 - 3*w3)*(z2 - 3*z3)) * x3 * y1
  + (8*(2*w1*z2 - 6*w1*z3 + 2*w2*z1 - 3*w2*z2 + 7*w2*z3 - 6*w3*z1 + 7*w3*z2 - 15*w3*z3)) * x3 * y2
  + (-8*(6*w1*z2 - 18*w1*z3 + 6*w2*z1 - 7*w2*z2 + 15*w2*z3 - 18*w3*z1 + 15*w3*z2 - 27*w3*z3)) * x3 * y3

structure OP where
  z1 : ℤ
  z2 : ℤ
  z3 : ℤ
  w1 : ℤ
  w2 : ℤ
  w3 : ℤ

def OP.cone (P : OP) (c1 c2 c3 d1 d2 d3 : ℤ) : ℤ :=
  No P.z1 P.z2 P.z3 P.w1 P.w2 P.w3 (c1 + c2 + 3*c3) (c2 + 3*c3) c3 (d1 + d2 + 3*d3) (d2 + 3*d3) d3

def OP.ray (P : OP) (i k : Fin 3) : ℤ :=
  P.cone (if i = 0 then 1 else 0) (if i = 1 then 1 else 0) (if i = 2 then 1 else 0)
    (if k = 0 then 1 else 0) (if k = 1 then 1 else 0) (if k = 2 then 1 else 0)

def opOf (z w : Shape) : OP := ⟨z.b, z.j, z.t, w.b, w.j, w.t⟩

end Low6969GateBilinear

namespace Low6969GateCell
export Gate6966Cell (Gt)

def Gt.mat (G : Gt) (i k : Fin 3) : ℤ :=
  ![![(G.m00 : ℤ), G.m01, G.m02], ![(G.m01 : ℤ), G.m11, G.m12], ![(G.m02 : ℤ), G.m12, G.m22]] i k

end Low6969GateCell

end Merged_Z6970H2307GateRay

-- merged module Z6970H2307GateNumeric
section Merged_Z6970H2307GateNumeric

set_option autoImplicit false
set_option Elab.async false

namespace ExpandedGate6970.Numeric
open K1_13 (Shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)

def DEN : ℕ := 10000000
def kT : ℕ := Low6969Prices.taylorLength - 4
def rayT (p : Shape) : Fin 3 → Fin 3 → ℤ :=
  (tpOf p kT (Low6969Prices.bentLift kT p).2 (Low6969Prices.bentLift (kT + 1) p).2).ray
def rayO (p : Shape) : Fin 3 → Fin 3 → ℤ :=
  (opOf (K1_13.chart (Low6969Prices.taylorLength + 1) p.chamber)
    (K1_13.chart (Low6969Prices.taylorLength + 2) p.chamber)).ray


def cd (x y : ℤ) : ℕ := if y ≤ 0 then 0 else (((DEN : ℤ) * x).toNat + y.toNat - 1) / y.toNat

def thNum (rx rh : Fin 3 → Fin 3 → ℤ) : ℕ :=
  ((List.finRange 3).flatMap fun i => (List.finRange 3).map fun k => cd (rx i k) (rh i k)).foldl max 0

def thOK (rx rh : Fin 3 → Fin 3 → ℤ) : Bool :=
  decide (∀ i k : Fin 3, (DEN : ℤ) * rx i k ≤ (thNum rx rh : ℤ) * rh i k)

theorem thOK_spec {rx rh : Fin 3 → Fin 3 → ℤ} (h : thOK rx rh = true) :
    ∀ i k : Fin 3, (DEN : ℤ) * rx i k ≤ (thNum rx rh : ℤ) * rh i k := of_decide_eq_true h

def hiS (G : Gt) : Shape := ⟨G.xb, G.xj, G.xt⟩
def inR (G : Gt) (x : Shape) : Bool :=
  Nat.ble G.lb x.b && Nat.ble G.lj x.j && Nat.ble G.lt x.t && Nat.ble x.b G.xb && Nat.ble x.j G.xj && Nat.ble x.t G.xt
def tfB (x : Shape) : Bool := Nat.ble (3 * x.t + 3) x.j && Nat.ble (x.j + 1) x.b

def numT (G : Gt) (x : Shape) : ℕ := thNum (rayT x) (Gt.mat G)
def numO (G : Gt) (x : Shape) : ℕ := thNum (rayO x) (Gt.mat G)
def Ax (num A : ℕ) : ℕ := (num * A + DEN - 1) / DEN

def valid (x : Shape) : Bool := Nat.ble x.j (2 * x.b + x.t)


theorem ceil_le (N D : ℕ) (hD : 0 < D) : N ≤ D * ((N + D - 1) / D) := by
  have hd := Nat.div_add_mod (N+D-1) D
  have hr := Nat.mod_lt (N+D-1) hD
  omega

theorem inR_props {G : Gt} {x : Shape} (h : inR G x = true) :
    G.lb ≤ x.b ∧ G.lj ≤ x.j ∧ G.lt ≤ x.t ∧ x.b ≤ G.xb ∧ x.j ≤ G.xj ∧ x.t ≤ G.xt := by
  simp only [inR, Bool.and_eq_true, Nat.ble_eq] at h
  tauto

theorem tfB_true {x : Shape} (h : tfB x = true) : 3 * x.t + 3 ≤ x.j ∧ x.j + 1 ≤ x.b := by
  simpa [tfB, Nat.ble_eq] using h

def quote (G : Gt) (x : Shape) : ℕ :=
  Ax (if G.lift then numO G x else numT G x) G.A

end ExpandedGate6970.Numeric

end Merged_Z6970H2307GateNumeric

-- merged module Z6970H2307GateDispatchData
section Merged_Z6970H2307GateDispatchData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000

namespace Height2307GateDispatch
open K1_13 (Shape)
open Low6969GateCell
open ExpandedGate6970.Numeric

abbrev Packet := Fin 93

def data : Packet → Gt
  | ⟨0, _⟩ => { m00 := 0, m01 := 856841584508032, m02 := 2571664548906624, m11 := 5171965438297168, m12 := 15803694648979824, m22 := 47413363537704528, xb := 143, xj := 50, xt := 16, lb := 143, lj := 50, lt := 16, A := 264354565666078909, sc := 32, lift := true }
  | ⟨1, _⟩ => { m00 := 0, m01 := 38961201748571520, m02 := 118182878716874880, m11 := 214525921809024000, m12 := 707310601405768320, m22 := 2124530351159625600, xb := 141, xj := 51, xt := 15, lb := 141, lj := 51, lt := 15, A := 247176275845599545, sc := 1920, lift := false }
  | ⟨2, _⟩ => { m00 := 0, m01 := 856841584508032, m02 := 2571664548906624, m11 := 5030630776700112, m12 := 15370572301128432, m22 := 46113996494150352, xb := 139, xj := 50, xt := 16, lb := 119, lj := 50, lt := 16, A := 264683438079143555, sc := 32, lift := true }
  | ⟨3, _⟩ => { m00 := 0, m01 := 45337917236032320, m02 := 160853843608663680, m11 := 179795940615436320, m12 := 819219294463435200, m22 := 2507338067191439040, xb := 142, xj := 59, xt := 12, lb := 116, lj := 59, lt := 7, A := 250530000000000000, sc := 1920, lift := false }
  | ⟨4, _⟩ => { m00 := 0, m01 := 39251835991215360, m02 := 155160962561491200, m11 := 106899700256581440, m12 := 541575953159373120, m22 := 1699538768653809600, xb := 97, xj := 58, xt := 10, lb := 91, lj := 58, lt := 8, A := 256120000000000000, sc := 1920, lift := false }
  | ⟨5, _⟩ => { m00 := 0, m01 := 45337917236032320, m02 := 160853843608663680, m11 := 182120961775646880, m12 := 830707630967979840, m22 := 2541803076705072960, xb := 144, xj := 59, xt := 12, lb := 116, lj := 59, lt := 10, A := 255770000000000000, sc := 1920, lift := false }
  | ⟨6, _⟩ => { m00 := 0, m01 := 12565397789162880, m02 := 160853843608663680, m11 := 40183626273768000, m12 := 765162592074240960, m22 := 2541803076705072960, xb := 144, xj := 59, xt := 3, lb := 116, lj := 59, lt := 2, A := 237690000000000000, sc := 1920, lift := false }
  | ⟨7, _⟩ => { m00 := 0, m01 := 26259080013510720, m02 := 160853843608663680, m11 := 89803995670553760, m12 := 792549956522936640, m22 := 2541803076705072960, xb := 144, xj := 59, xt := 6, lb := 116, lj := 59, lt := 2, A := 237690000000000000, sc := 1920, lift := false }
  | ⟨8, _⟩ => { m00 := 0, m01 := 37183253162467200, m02 := 160853843608663680, m11 := 137116440837846720, m12 := 814398302820849600, m22 := 2541803076705072960, xb := 144, xj := 59, xt := 9, lb := 116, lj := 59, lt := 7, A := 250100000000000000, sc := 1920, lift := false }
  | ⟨9, _⟩ => { m00 := 0, m01 := 50723072234206080, m02 := 160853843608663680, m11 := 224817558483954240, m12 := 841477940964327360, m22 := 2541803076705072960, xb := 144, xj := 59, xt := 15, lb := 130, lj := 59, lt := 13, A := 260040000000000000, sc := 1920, lift := false }
  | ⟨10, _⟩ => { m00 := 0, m01 := 29558555764655040, m02 := 155160962561491200, m11 := 74973416619240480, m12 := 522189392706252480, m22 := 1699538768653809600, xb := 97, xj := 58, xt := 7, lb := 88, lj := 58, lt := 3, A := 244220000000000000, sc := 1920, lift := false }
  | ⟨11, _⟩ => { m00 := 0, m01 := 52193306044910400, m02 := 166649299066035840, m11 := 219671740146489120, m12 := 832784755472306880, m22 := 2518493028279529920, xb := 140, xj := 60, xt := 15, lb := 140, lj := 60, lt := 15, A := 262030000000000000, sc := 1920, lift := false }
  | ⟨12, _⟩ => { m00 := 0, m01 := 50603403199251840, m02 := 166649299066035840, m11 := 207422647105422720, m12 := 835451692443461760, m22 := 2536033256266945920, xb := 141, xj := 60, xt := 14, lb := 141, lj := 60, lt := 14, A := 260980000000000000, sc := 1920, lift := false }
  | ⟨13, _⟩ => { m00 := 0, m01 := 48705777122994240, m02 := 166649299066035840, m11 := 193446884228152800, m12 := 831656440290946560, m22 := 2536033256266945920, xb := 141, xj := 60, xt := 13, lb := 141, lj := 60, lt := 13, A := 259840000000000000, sc := 1920, lift := false }
  | ⟨14, _⟩ => { m00 := 0, m01 := 821507919108768, m02 := 2464523757326304, m11 := 3952953982022560, m12 := 11858861946067680, m22 := 35576585838203040, xb := 109, xj := 49, xt := 16, lb := 101, lj := 49, lt := 16, A := 267070000000000000, sc := 32, lift := true }
  | ⟨15, _⟩ => { m00 := 0, m01 := 39320211671833920, m02 := 118182878716874880, m11 := 232245652452108960, m12 := 722799340164317760, m22 := 2168842507895699520, xb := 144, xj := 51, xt := 16, lb := 101, lj := 51, lt := 16, A := 264100000000000000, sc := 1920, lift := false }
  | ⟨16, _⟩ => { m00 := 0, m01 := 48757060997257920, m02 := 149570655924518400, m11 := 192925446929508960, m12 := 658792877709770880, m22 := 1982977578994801920, xb := 116, xj := 57, xt := 16, lb := 101, lj := 57, lt := 16, A := 265410000000000000, sc := 1920, lift := false }
  | ⟨17, _⟩ => { m00 := 0, m01 := 50329869218161920, m02 := 155160962561491200, m11 := 193711851039960960, m12 := 670922302612646400, m22 := 2021109617651950080, xb := 116, xj := 58, xt := 16, lb := 101, lj := 58, lt := 16, A := 265260000000000000, sc := 1920, lift := false }
  | ⟨18, _⟩ => { m00 := 0, m01 := 786554185503680, m02 := 2359662556511040, m11 := 3865062825071792, m12 := 11595189268098192, m22 := 34785567804294576, xb := 109, xj := 48, xt := 16, lb := 106, lj := 48, lt := 16, A := 267140000000000000, sc := 32, lift := true }
  | ⟨19, _⟩ => { m00 := 0, m01 := 786554185503680, m02 := 2359662556511040, m11 := 5075145788809552, m12 := 15225438458243952, m22 := 45676315374731856, xb := 144, xj := 48, xt := 16, lb := 110, lj := 48, lt := 16, A := 264570000000000000, sc := 32, lift := true }
  | ⟨20, _⟩ => { m00 := 0, m01 := 48757060997257920, m02 := 149570655924518400, m11 := 213371953801260960, m12 := 730800130324119360, m22 := 2198999336837847360, xb := 129, xj := 57, xt := 16, lb := 117, lj := 57, lt := 16, A := 264450000000000000, sc := 1920, lift := false }
  | ⟨21, _⟩ => { m00 := 0, m01 := 50329869218161920, m02 := 155160962561491200, m11 := 214158357911712960, m12 := 744263022559590720, m22 := 2241131777492783040, xb := 129, xj := 58, xt := 16, lb := 117, lj := 58, lt := 16, A := 264290000000000000, sc := 1920, lift := false }
  | ⟨22, _⟩ => { m00 := 0, m01 := 48757060997257920, m02 := 149570655924518400, m11 := 236964077114820960, m12 := 813885421802213760, m22 := 2448255211272130560, xb := 144, xj := 57, xt := 16, lb := 130, lj := 57, lt := 16, A := 263190000000000000, sc := 1920, lift := false }
  | ⟨23, _⟩ => { m00 := 0, m01 := 50329869218161920, m02 := 155160962561491200, m11 := 237750481225272960, m12 := 828886930190680320, m22 := 2495003500386051840, xb := 144, xj := 58, xt := 16, lb := 130, lj := 58, lt := 16, A := 263020000000000000, sc := 1920, lift := false }
  | ⟨24, _⟩ => { m00 := 0, m01 := 51902677439065920, m02 := 160853843608663680, m11 := 238536885335724960, m12 := 843837151374047040, m22 := 2541803076705072960, xb := 144, xj := 59, xt := 16, lb := 130, lj := 59, lt := 16, A := 262840000000000000, sc := 1920, lift := false }
  | ⟨25, _⟩ => { m00 := 0, m01 := 48757060997257920, m02 := 149570655924518400, m11 := 167760515395044960, m12 := 570168566799803520, m22 := 1717104646264899840, xb := 100, xj := 57, xt := 16, lb := 72, lj := 57, lt := 16, A := 266590000000000000, sc := 1920, lift := false }
  | ⟨26, _⟩ => { m00 := 0, m01 := 50329869218161920, m02 := 155160962561491200, m11 := 168546919505496960, m12 := 580656801139484160, m22 := 1750313113232463360, xb := 100, xj := 58, xt := 16, lb := 72, lj := 58, lt := 16, A := 266450000000000000, sc := 1920, lift := false }
  | ⟨27, _⟩ => { m00 := 0, m01 := 47184252776353920, m02 := 144082923697745280, m11 := 236177673004368960, m12 := 798832626208647360, m22 := 2401558209363309120, xb := 144, xj := 56, xt := 16, lb := 81, lj := 56, lt := 16, A := 263360000000000000, sc := 1920, lift := false }
  | ⟨28, _⟩ => { m00 := 0, m01 := 45611444555449920, m02 := 138697765881171840, m11 := 235391268893916960, m12 := 783728543409981120, m22 := 2354912494659587520, xb := 144, xj := 55, xt := 16, lb := 84, lj := 55, lt := 16, A := 263530000000000000, sc := 1920, lift := false }
  | ⟨29, _⟩ => { m00 := 0, m01 := 44038636334545920, m02 := 133415182474798080, m11 := 234604864783464960, m12 := 768573173406215040, m22 := 2308318067160965760, xb := 144, xj := 54, xt := 16, lb := 88, lj := 54, lt := 16, A := 263700000000000000, sc := 1920, lift := false }
  | ⟨30, _⟩ => { m00 := 0, m01 := 42465828113641920, m02 := 128235173478624000, m11 := 233818460673012960, m12 := 753366516197349120, m22 := 2261774926867443840, xb := 144, xj := 53, xt := 16, lb := 92, lj := 53, lt := 16, A := 263770000000000000, sc := 1920, lift := false }
  | ⟨31, _⟩ => { m00 := 0, m01 := 40893019892737920, m02 := 123157738892649600, m11 := 233032056562560960, m12 := 738108571783383360, m22 := 2215283073779021760, xb := 144, xj := 52, xt := 16, lb := 97, lj := 52, lt := 16, A := 263940000000000000, sc := 1920, lift := false }
  | ⟨32, _⟩ => { m00 := 0, m01 := 47440692132689280, m02 := 160853843608663680, m11 := 197874681694220160, m12 := 840657349013566080, m22 := 2559035581461889920, xb := 145, xj := 59, xt := 13, lb := 130, lj := 59, lt := 13, A := 259900000000000000, sc := 1920, lift := false }
  | ⟨33, _⟩ => { m00 := 0, m01 := 33097372404107520, m02 := 155160962561491200, m11 := 85871947190520000, m12 := 529267025985157440, m22 := 1699538768653809600, xb := 97, xj := 58, xt := 8, lb := 96, lj := 58, lt := 8, A := 255800646205111787, sc := 1920, lift := false }
  | ⟨34, _⟩ => { m00 := 0, m01 := 26327455950348480, m02 := 108540881595924480, m11 := 118593210050355360, m12 := 677051160901807680, m22 := 2090270510195181120, xb := 145, xj := 49, xt := 8, lb := 133, lj := 45, lt := 2, A := 217578065273914969, sc := 1920, lift := false }
  | ⟨35, _⟩ => { m00 := 0, m01 := 33712811434979520, m02 := 108540881595924480, m11 := 177470919455225760, m12 := 691821871871069760, m22 := 2090270510195181120, xb := 145, xj := 49, xt := 12, lb := 134, lj := 45, lt := 9, A := 234160824283690174, sc := 1920, lift := false }
  | ⟨36, _⟩ => { m00 := 0, m01 := 36020734127162880, m02 := 108540881595924480, m11 := 218936623241136960, m12 := 696437717255436480, m22 := 2090270510195181120, xb := 145, xj := 49, xt := 15, lb := 135, lj := 45, lt := 13, A := 240270640330156348, sc := 1920, lift := false }
  | ⟨37, _⟩ => { m00 := 0, m01 := 30088520646881280, m02 := 133415182474798080, m11 := 120473742398621760, m12 := 745904238232159680, m22 := 2324011955764787520, xb := 145, xj := 54, xt := 8, lb := 143, lj := 50, lt := 2, A := 235446062483911192, sc := 1920, lift := false }
  | ⟨38, _⟩ => { m00 := 0, m01 := 39525364335505920, m02 := 133415182474798080, m11 := 180377195905488960, m12 := 764777925609408960, m22 := 2324011955764787520, xb := 145, xj := 54, xt := 12, lb := 141, lj := 50, lt := 9, A := 247696851644552099, sc := 1920, lift := false }
  | ⟨39, _⟩ => { m00 := 0, m01 := 31592946525494400, m02 := 144082923697745280, m11 := 121225955337928320, m12 := 773086458728601600, m22 := 2417867544428328960, xb := 145, xj := 56, xt := 8, lb := 143, lj := 55, lt := 2, A := 237786749827354255, sc := 1920, lift := false }
  | ⟨40, _⟩ => { m00 := 0, m01 := 33849585343414080, m02 := 160853843608663680, m11 := 122354274746888160, m12 := 813475135435015680, m22 := 2559035581461889920, xb := 145, xj := 59, xt := 8, lb := 140, lj := 57, lt := 2, A := 237377687263614244, sc := 1920, lift := false }
  | ⟨41, _⟩ => { m00 := 0, m01 := 39525364335505920, m02 := 133415182474798080, m11 := 178052174745278400, m12 := 754315333206861120, m22 := 2292624178557144000, xb := 143, xj := 54, xt := 12, lb := 143, lj := 54, lt := 9, A := 239635907587509758, sc := 1920, lift := false }
  | ⟨42, _⟩ => { m00 := 0, m01 := 42397446796224000, m02 := 133415182474798080, m11 := 206054987704918080, m12 := 760059498128297280, m22 := 2292624178557144000, xb := 143, xj := 54, xt := 14, lb := 143, lj := 54, lt := 13, A := 245074060023469275, sc := 1920, lift := false }
  | ⟨43, _⟩ => { m00 := 0, m01 := 686252166218528, m02 := 2058756498655584, m11 := 4732447294804480, m12 := 14197342984769664, m22 := 42592028954308992, xb := 144, xj := 45, xt := 15, lb := 133, lj := 41, lt := 13, A := 248164036699930793, sc := 32, lift := true }
  | ⟨44, _⟩ => { m00 := 0, m01 := 751980383692768, m02 := 2257080946460832, m11 := 4863080885361632, m12 := 14881600171703328, m22 := 44647080105875040, xb := 144, xj := 47, xt := 15, lb := 133, lj := 46, lt := 15, A := 247870535668345105, sc := 32, lift := true }
  | ⟨45, _⟩ => { m00 := 0, m01 := 33097372404107520, m02 := 155160962561491200, m11 := 85871947190520000, m12 := 529267025985157440, m22 := 1699538768653809600, xb := 97, xj := 58, xt := 8, lb := 94, lj := 58, lt := 8, A := 255900949515625948, sc := 1920, lift := false }
  | ⟨46, _⟩ => { m00 := 0, m01 := 43371903180684480, m02 := 133415182474798080, m11 := 218201506335784800, m12 := 756777114695944320, m22 := 2276930289953322240, xb := 142, xj := 54, xt := 15, lb := 140, lj := 54, lt := 13, A := 245070112090812611, sc := 1920, lift := false }
  | ⟨47, _⟩ => { m00 := 0, m01 := 36020734127162880, m02 := 108540881595924480, m11 := 217466389430432640, m12 := 691719293105160960, m22 := 2076115237744354560, xb := 144, xj := 49, xt := 15, lb := 133, lj := 46, lt := 13, A := 240381298060503063, sc := 1920, lift := false }
  | ⟨48, _⟩ => { m00 := 0, m01 := 30088520646881280, m02 := 133415182474798080, m11 := 119721529459315200, m12 := 740672942030885760, m22 := 2308318067160965760, xb := 144, xj := 54, xt := 8, lb := 133, lj := 50, lt := 2, A := 238403478068046023, sc := 1920, lift := false }
  | ⟨49, _⟩ => { m00 := 0, m01 := 43371903180684480, m02 := 133415182474798080, m11 := 221141973957193440, m12 := 767239707098492160, m22 := 2308318067160965760, xb := 144, xj := 54, xt := 15, lb := 133, lj := 50, lt := 13, A := 255158700049897414, sc := 1920, lift := false }
  | ⟨50, _⟩ => { m00 := 0, m01 := 41850385495716480, m02 := 144082923697745280, m11 := 180377195905488960, m12 := 788164891647372480, m22 := 2401558209363309120, xb := 144, xj := 56, xt := 12, lb := 133, lj := 55, lt := 9, A := 253622811396499032, sc := 1920, lift := false }
  | ⟨51, _⟩ => { m00 := 0, m01 := 46312370802093120, m02 := 144082923697745280, m11 := 222612207767897760, m12 := 797088862260125760, m22 := 2401558209363309120, xb := 144, xj := 56, xt := 15, lb := 133, lj := 55, lt := 13, A := 259004639784497322, sc := 1920, lift := false }
  | ⟨52, _⟩ => { m00 := 0, m01 := 44175406655927040, m02 := 155160962561491200, m11 := 181539706485594240, m12 := 816578005066210560, m22 := 2495003500386051840, xb := 144, xj := 58, xt := 12, lb := 133, lj := 57, lt := 9, A := 254204412338256127, sc := 1920, lift := false }
  | ⟨53, _⟩ => { m00 := 0, m01 := 49252838423501760, m02 := 155160962561491200, m11 := 224082441578602080, m12 := 826732868601360000, m22 := 2495003500386051840, xb := 144, xj := 58, xt := 15, lb := 133, lj := 57, lt := 13, A := 260216721000897739, sc := 1920, lift := false }
  | ⟨54, _⟩ => { m00 := 0, m01 := 856841584508032, m02 := 2571664548906624, m11 := 5171965438297168, m12 := 15803694648979824, m22 := 47413363537704528, xb := 143, xj := 50, xt := 16, lb := 140, lj := 50, lt := 16, A := 264354566666082513, sc := 32, lift := true }
  | ⟨55, _⟩ => { m00 := 0, m01 := 856841584508032, m02 := 2571664548906624, m11 := 4323957468714832, m12 := 13204960561871472, m22 := 39617161276379472, xb := 119, xj := 50, xt := 16, lb := 97, lj := 50, lt := 16, A := 266231784222952902, sc := 32, lift := true }
  | ⟨56, _⟩ => { m00 := 0, m01 := 820523277963168, m02 := 2461569833889504, m11 := 5218703407617184, m12 := 15656110222851552, m22 := 46968330668554656, xb := 145, xj := 49, xt := 16, lb := 109, lj := 49, lt := 16, A := 264008867827124772, sc := 32, lift := true }
  | ⟨57, _⟩ => { m00 := 0, m01 := 55048293880873920, m02 := 172547328933607680, m11 := 150459624965100960, m12 := 534472658983195200, m22 := 1618222871531557440, xb := 87, xj := 61, xt := 16, lb := 62, lj := 54, lt := 2, A := 235000000000000000, sc := 1920, lift := false }
  | ⟨58, _⟩ => { m00 := 0, m01 := 2461818128284800, m02 := 117020447180634240, m11 := 7282877924901120, m12 := 514223144867063040, m22 := 1761939420192748800, xb := 143, xj := 61, xt := 1, lb := 116, lj := 59, lt := 1, A := 235700000000000000, sc := 1920, lift := false }
  | ⟨59, _⟩ => { m00 := 0, m01 := 55048293880873920, m02 := 172547328933607680, m11 := 216517570243068960, m12 := 784343976035405760, m22 := 2367836822688189120, xb := 129, xj := 61, xt := 16, lb := 129, lj := 59, lt := 16, A := 263180000000000000, sc := 1920, lift := false }
  | ⟨60, _⟩ => { m00 := 0, m01 := 55048293880873920, m02 := 172547328933607680, m11 := 214944762022164960, m12 := 778394658962734080, m22 := 2349988871470174080, xb := 128, xj := 61, xt := 16, lb := 116, lj := 59, lt := 13, A := 260160000000000000, sc := 1920, lift := false }
  | ⟨61, _⟩ => { m00 := 0, m01 := 53663539855614720, m02 := 172547328933607680, m11 := 204234285134093760, m12 := 781574467984887360, m22 := 2367836822688189120, xb := 129, xj := 61, xt := 15, lb := 116, lj := 59, lt := 13, A := 260080000000000000, sc := 1920, lift := false }
  | ⟨62, _⟩ => { m00 := 0, m01 := 55048293880873920, m02 := 172547328933607680, m11 := 175624556499564960, m12 := 629661732145942080, m22 := 1903790091019798080, xb := 103, xj := 61, xt := 16, lb := 88, lj := 59, lt := 9, A := 235700000000000000, sc := 1920, lift := false }
  | ⟨63, _⟩ => { m00 := 0, m01 := 53475485659969920, m02 := 166649299066035840, m11 := 193711851039960960, m12 := 689180548140625920, m22 := 2079987328594129920, xb := 115, xj := 60, xt := 16, lb := 104, lj := 59, lt := 13, A := 235700000000000000, sc := 1920, lift := false }
  | ⟨64, _⟩ => { m00 := 0, m01 := 35354011222027200, m02 := 172547328933607680, m11 := 100540099506997920, m12 := 661664971700308800, m22 := 2117965505635978560, xb := 115, xj := 61, xt := 8, lb := 88, lj := 59, lt := 1, A := 235700000000000000, sc := 1920, lift := false }
  | ⟨65, _⟩ => { m00 := 0, m01 := 47662938396242880, m02 := 172547328933607680, m11 := 149570665532699040, m12 := 686282826048740160, m22 := 2117965505635978560, xb := 115, xj := 61, xt := 12, lb := 88, lj := 59, lt := 9, A := 235700000000000000, sc := 1920, lift := false }
  | ⟨66, _⟩ => { m00 := 0, m01 := 43319916764940480, m02 := 133255268411028480, m11 := 219408437265119520, m12 := 761095052518031040, m22 := 2289876193786507200, xb := 143, xj := 54, xt := 15, lb := 143, lj := 54, lt := 15, A := 246713468167480625, sc := 1920, lift := false }
  | ⟨67, _⟩ => { m00 := 0, m01 := 53418597857984640, m02 := 166472015728590720, m11 := 237497559670623360, m12 := 851982029642319360, m22 := 2568378533236231680, xb := 143, xj := 60, xt := 16, lb := 143, lj := 60, lt := 16, A := 262886186193604703, sc := 1920, lift := false }
  | ⟨68, _⟩ => { m00 := 0, m01 := 44794433440366080, m02 := 138550217692024320, m11 := 217235046316948800, m12 := 765373236912175680, m22 := 2304453545478379200, xb := 141, xj := 55, xt := 15, lb := 139, lj := 55, lt := 15, A := 246446279124864550, sc := 1920, lift := false }
  | ⟨69, _⟩ => { m00 := 0, m01 := 53418597857984640, m02 := 166472015728590720, m11 := 235926424620269760, m12 := 846141506809001280, m22 := 2550856964736277440, xb := 142, xj := 60, xt := 16, lb := 130, lj := 60, lt := 16, A := 262893625432247040, sc := 1920, lift := false }
  | ⟨70, _⟩ => { m00 := 0, m01 := 50549570751058560, m02 := 166472015728590720, m11 := 209934397576834560, m12 := 846243975428467200, m22 := 2568378533236231680, xb := 143, xj := 60, xt := 14, lb := 130, lj := 60, lt := 14, A := 261177804087047413, sc := 1920, lift := false }
  | ⟨71, _⟩ => { m00 := 0, m01 := 52137782240124480, m02 := 166472015728590720, m11 := 223844060236731360, m12 := 849420398406599040, m22 := 2568378533236231680, xb := 143, xj := 60, xt := 15, lb := 130, lj := 60, lt := 15, A := 262075232370356710, sc := 1920, lift := false }
  | ⟨72, _⟩ => { m00 := 0, m01 := 41122766082737280, m02 := 166472015728590720, m11 := 151734114677199360, m12 := 827390366091824640, m22 := 2568378533236231680, xb := 143, xj := 60, xt := 10, lb := 116, lj := 60, lt := 10, A := 255987131826136661, sc := 1920, lift := false }
  | ⟨73, _⟩ => { m00 := 0, m01 := 43940561056626240, m02 := 166472015728590720, m11 := 166668430241115360, m12 := 833025956039602560, m22 := 2568378533236231680, xb := 143, xj := 60, xt := 11, lb := 116, lj := 60, lt := 11, A := 257536069289729223, sc := 1920, lift := false }
  | ⟨74, _⟩ => { m00 := 0, m01 := 46450960159309440, m02 := 166472015728590720, m11 := 181346582579026560, m12 := 838046754244968960, m22 := 2568378533236231680, xb := 143, xj := 60, xt := 12, lb := 116, lj := 60, lt := 12, A := 258928577205088338, sc := 1920, lift := false }
  | ⟨75, _⟩ => { m00 := 0, m01 := 7514154928218240, m02 := 166472015728590720, m11 := 23037714029698560, m12 := 760173143782786560, m22 := 2568378533236231680, xb := 143, xj := 60, xt := 2, lb := 116, lj := 60, lt := 2, A := 238211414436548453, sc := 1920, lift := false }
  | ⟨76, _⟩ => { m00 := 0, m01 := 12791116871753280, m02 := 166472015728590720, m11 := 40021335401652960, m12 := 770727067669856640, m22 := 2568378533236231680, xb := 143, xj := 60, xt := 3, lb := 116, lj := 60, lt := 3, A := 240938948654834044, sc := 1920, lift := false }
  | ⟨77, _⟩ => { m00 := 0, m01 := 17760682944082560, m02 := 166472015728590720, m11 := 56748793547602560, m12 := 780666199814515200, m22 := 2568378533236231680, xb := 143, xj := 60, xt := 4, lb := 116, lj := 60, lt := 4, A := 243525519200829492, sc := 1920, lift := false }
  | ⟨78, _⟩ => { m00 := 0, m01 := 22422853145206080, m02 := 166472015728590720, m11 := 73220088467547360, m12 := 789990540216762240, m22 := 2568378533236231680, xb := 143, xj := 60, xt := 5, lb := 116, lj := 60, lt := 5, A := 245969840645488326, sc := 1920, lift := false }
  | ⟨79, _⟩ => { m00 := 0, m01 := 26777627475123840, m02 := 166472015728590720, m11 := 89435220161487360, m12 := 798700088876597760, m22 := 2568378533236231680, xb := 143, xj := 60, xt := 6, lb := 116, lj := 60, lt := 6, A := 248269599612392994, sc := 1920, lift := false }
  | ⟨80, _⟩ => { m00 := 0, m01 := 30825005933835840, m02 := 166472015728590720, m11 := 105394188629422560, m12 := 806794845794021760, m22 := 2568378533236231680, xb := 143, xj := 60, xt := 7, lb := 116, lj := 60, lt := 7, A := 250423311146426777, sc := 1920, lift := false }
  | ⟨81, _⟩ => { m00 := 0, m01 := 34564988521342080, m02 := 166472015728590720, m11 := 121096993871352960, m12 := 814274810969034240, m22 := 2568378533236231680, xb := 143, xj := 60, xt := 8, lb := 116, lj := 60, lt := 8, A := 252428687189428893, sc := 1920, lift := false }
  | ⟨82, _⟩ => { m00 := 0, m01 := 37997575237642560, m02 := 166472015728590720, m11 := 136543635887278560, m12 := 821139984401635200, m22 := 2568378533236231680, xb := 143, xj := 60, xt := 9, lb := 116, lj := 60, lt := 9, A := 254284054039744893, sc := 1920, lift := false }
  | ⟨83, _⟩ => { m00 := 0, m01 := 48653963390786880, m02 := 166472015728590720, m11 := 195768571690932960, m12 := 842452760707923840, m22 := 2568378533236231680, xb := 143, xj := 60, xt := 13, lb := 130, lj := 60, lt := 13, A := 260162638355220396, sc := 1920, lift := false }
  | ⟨84, _⟩ => { m00 := 0, m01 := 39251835991215360, m02 := 155160962561491200, m11 := 149980979443347840, m12 := 795447676052641920, m22 := 2461153937333616000, xb := 142, xj := 58, xt := 10, lb := 98, lj := 51, lt := 2, A := 233880000000000000, sc := 1920, lift := false }
  | ⟨85, _⟩ => { m00 := 0, m01 := 43765106196728640, m02 := 138697765881171840, m11 := 161606057188517280, m12 := 598684265902436160, m22 := 1810857692289280320, xb := 110, xj := 55, xt := 14, lb := 79, lj := 53, lt := 2, A := 209060000000000000, sc := 1920, lift := false }
  | ⟨86, _⟩ => { m00 := 0, m01 := 34191490393196160, m02 := 103873744650748800, m11 := 200584350102899520, m12 := 666511629364518720, m22 := 2002133435035876800, xb := 142, xj := 48, xt := 14, lb := 138, lj := 45, lt := 14, A := 221590000000000000, sc := 1920, lift := false }
  | ⟨87, _⟩ => { m00 := 0, m01 := 49252838423501760, m02 := 155160962561491200, m11 := 221141973957193440, m12 := 815449680917214720, m22 := 2461153937333616000, xb := 142, xj := 58, xt := 15, lb := 88, lj := 43, lt := 2, A := 256200000000000000, sc := 1920, lift := false }
  | ⟨88, _⟩ => { m00 := 0, m01 := 961702793864192, m02 := 3023023622878464, m11 := 1904171333531440, m12 := 6634038567368208, m22 := 20177946184676400, xb := 29, xj := 54, xt := 14, lb := 19, lj := 51, lt := 10, A := 166240000000000000, sc := 32, lift := true }
  | ⟨89, _⟩ => { m00 := 0, m01 := 992477277733344, m02 := 3141562368284064, m11 := 1950333059335168, m12 := 6876815022280704, m22 := 20958706137010176, xb := 38, xj := 55, xt := 14, lb := 21, lj := 55, lt := 9, A := 169570000000000000, sc := 32, lift := true }
  | ⟨90, _⟩ => { m00 := 0, m01 := 653957955172672, m02 := 1963013660900544, m11 := 3658316914073104, m12 := 11205759307181232, m22 := 33619557512308752, xb := 116, xj := 44, xt := 14, lb := 99, lj := 43, lt := 14, A := 194600000000000000, sc := 32, lift := true }
  | ⟨91, _⟩ => { m00 := 0, m01 := 653957955172672, m02 := 1963013660900544, m11 := 4427679010801904, m12 := 13570835366494032, m22 := 40714785690247152, xb := 141, xj := 44, xt := 14, lb := 126, lj := 40, lt := 13, A := 204900000000000000, sc := 32, lift := true }
  | ⟨92, _⟩ => { m00 := 0, m01 := 751980383692768, m02 := 2257080946460832, m11 := 4796972736093216, m12 := 14678716542367968, m22 := 44038429217868960, xb := 142, xj := 47, xt := 15, lb := 107, lj := 39, lt := 13, A := 237500000000000000, sc := 32, lift := true }
  | ⟨i+93,h⟩ => absurd h (by omega)

def ranges : ℕ → ℕ → List (ℕ × ℕ × Packet)
  | 39, 13 => [(118,142,92)]
  | 40, 13 => [(110,125,92),(126,141,91),(142,142,92)]
  | 41, 13 => [(107,125,92),(126,141,91),(142,142,92),(143,143,43)]
  | 42, 14 => [(107,125,92),(126,141,91),(142,142,92),(143,143,43)]
  | 43, 2 => [(138,142,87)]
  | 43, 3 => [(125,142,87)]
  | 43, 4 => [(119,142,87)]
  | 43, 5 => [(113,142,87)]
  | 43, 6 => [(109,142,87)]
  | 43, 7 => [(106,142,87)]
  | 43, 8 => [(104,142,87)]
  | 43, 9 => [(103,142,87)]
  | 43, 10 => [(102,142,87)]
  | 43, 11 => [(102,142,87)]
  | 43, 12 => [(102,142,87)]
  | 43, 13 => [(102,142,87)]
  | 43, 14 => [(99,116,90),(117,125,92),(126,141,91),(142,142,92),(143,143,43)]
  | 44, 2 => [(128,128,87),(132,142,87)]
  | 44, 3 => [(120,142,87)]
  | 44, 4 => [(113,142,87)]
  | 44, 5 => [(108,142,87)]
  | 44, 6 => [(104,142,87)]
  | 44, 7 => [(101,142,87)]
  | 44, 8 => [(99,142,87)]
  | 44, 9 => [(97,142,87)]
  | 44, 10 => [(96,142,87)]
  | 44, 11 => [(96,142,87)]
  | 44, 12 => [(96,142,87)]
  | 44, 13 => [(96,142,87)]
  | 44, 14 => [(99,116,90),(117,125,92),(126,141,91),(142,142,92),(143,143,43)]
  | 45, 2 => [(122,123,87),(126,132,87),(133,143,34)]
  | 45, 3 => [(115,132,87),(133,143,34)]
  | 45, 4 => [(108,132,87),(133,143,34)]
  | 45, 5 => [(103,132,87),(133,143,34)]
  | 45, 6 => [(99,132,87),(133,143,34)]
  | 45, 7 => [(96,132,87),(133,143,34)]
  | 45, 8 => [(94,142,87),(143,143,34)]
  | 45, 9 => [(92,142,87),(143,143,35)]
  | 45, 10 => [(91,142,87),(143,143,35)]
  | 45, 11 => [(91,142,87),(143,143,35)]
  | 45, 12 => [(91,142,87),(143,143,35)]
  | 45, 13 => [(91,134,87),(135,143,36)]
  | 45, 14 => [(91,134,87),(135,143,36)]
  | 45, 15 => [(107,142,92),(143,143,43)]
  | 46, 2 => [(118,119,87),(122,135,87),(136,143,34)]
  | 46, 3 => [(110,135,87),(136,143,34)]
  | 46, 4 => [(104,135,87),(136,143,34)]
  | 46, 5 => [(99,135,87),(136,143,34)]
  | 46, 6 => [(95,135,87),(136,143,34)]
  | 46, 7 => [(92,135,87),(136,143,34)]
  | 46, 8 => [(89,142,87),(143,143,34)]
  | 46, 9 => [(88,142,87),(143,143,35)]
  | 46, 10 => [(88,142,87),(143,143,35)]
  | 46, 11 => [(88,142,87),(143,143,35)]
  | 46, 12 => [(88,142,87),(143,143,35)]
  | 46, 13 => [(88,142,87),(143,143,36)]
  | 46, 14 => [(88,132,87),(133,134,47),(135,143,36)]
  | 46, 15 => [(107,142,92),(143,143,44)]
  | 47, 2 => [(114,114,87),(117,138,87),(139,143,34)]
  | 47, 3 => [(106,138,87),(139,143,34)]
  | 47, 4 => [(100,138,87),(139,143,34)]
  | 47, 5 => [(95,138,87),(139,143,34)]
  | 47, 6 => [(91,138,87),(139,143,34)]
  | 47, 7 => [(88,138,87),(139,143,34)]
  | 47, 8 => [(88,142,87),(143,143,34)]
  | 47, 9 => [(88,142,87),(143,143,35)]
  | 47, 10 => [(88,142,87),(143,143,35)]
  | 47, 11 => [(88,142,87),(143,143,35)]
  | 47, 12 => [(88,142,87),(143,143,35)]
  | 47, 13 => [(88,142,87),(143,143,36)]
  | 47, 14 => [(88,134,87),(135,137,36),(138,142,86),(143,143,36)]
  | 47, 15 => [(107,142,92),(143,143,44)]
  | 48, 2 => [(113,141,87),(142,143,34)]
  | 48, 3 => [(103,141,87),(142,143,34)]
  | 48, 4 => [(97,141,87),(142,143,34)]
  | 48, 5 => [(92,141,87),(142,143,34)]
  | 48, 6 => [(88,141,87),(142,143,34)]
  | 48, 7 => [(88,141,87),(142,143,34)]
  | 48, 8 => [(88,142,87),(143,143,34)]
  | 48, 9 => [(88,142,87),(143,143,35)]
  | 48, 10 => [(88,142,87),(143,143,35)]
  | 48, 11 => [(88,142,87),(143,143,35)]
  | 48, 12 => [(88,142,87),(143,143,35)]
  | 48, 13 => [(88,142,87),(143,143,36)]
  | 48, 14 => [(88,137,87),(138,142,86),(143,143,36)]
  | 48, 15 => [(88,132,87),(133,134,47),(135,143,36)]
  | 48, 16 => [(107,108,18),(110,143,19)]
  | 49, 2 => [(110,142,87),(143,143,34)]
  | 49, 3 => [(100,142,87),(143,143,34)]
  | 49, 4 => [(94,142,87),(143,143,34)]
  | 49, 5 => [(89,142,87),(143,143,34)]
  | 49, 6 => [(88,142,87),(143,143,34)]
  | 49, 7 => [(88,142,87),(143,143,34)]
  | 49, 8 => [(88,142,87),(143,143,34)]
  | 49, 9 => [(88,142,87),(143,143,35)]
  | 49, 10 => [(88,142,87),(143,143,35)]
  | 49, 11 => [(88,142,87),(143,143,35)]
  | 49, 12 => [(88,142,87),(143,143,35)]
  | 49, 13 => [(88,142,87),(143,143,36)]
  | 49, 14 => [(88,142,87),(143,143,36)]
  | 49, 15 => [(88,137,87),(138,143,36)]
  | 49, 16 => [(105,108,14),(109,143,56)]
  | 50, 2 => [(107,132,87),(133,142,48),(143,143,37)]
  | 50, 3 => [(100,132,87),(133,142,48),(143,143,37)]
  | 50, 4 => [(91,132,87),(133,142,48),(143,143,37)]
  | 50, 5 => [(88,132,87),(133,142,48),(143,143,37)]
  | 50, 6 => [(88,132,87),(133,142,48),(143,143,37)]
  | 50, 7 => [(88,132,87),(133,142,48),(143,143,37)]
  | 50, 8 => [(88,142,87),(143,143,37)]
  | 50, 9 => [(88,142,87),(143,143,38)]
  | 50, 10 => [(88,142,87),(143,143,38)]
  | 50, 11 => [(88,142,87),(143,143,38)]
  | 50, 12 => [(88,142,87),(143,143,38)]
  | 50, 13 => [(88,142,87),(143,143,49)]
  | 50, 14 => [(88,132,87),(133,143,49)]
  | 50, 15 => [(88,132,87),(133,143,49)]
  | 50, 16 => [(100,118,55),(119,139,2),(140,142,54),(143,143,0)]
  | 51, 2 => [(104,142,84),(143,143,37)]
  | 51, 3 => [(98,142,84),(143,143,37)]
  | 51, 4 => [(98,142,84),(143,143,37)]
  | 51, 5 => [(96,97,87),(98,142,84),(143,143,37)]
  | 51, 6 => [(93,97,87),(98,142,84),(143,143,37)]
  | 51, 7 => [(91,97,87),(98,142,84),(143,143,37)]
  | 51, 8 => [(88,97,87),(98,142,84),(143,143,37)]
  | 51, 9 => [(88,97,87),(98,142,84),(143,143,38)]
  | 51, 10 => [(21,24,88),(88,97,87),(98,119,84),(120,142,87),(143,143,38)]
  | 51, 11 => [(20,26,88),(88,142,87),(143,143,38)]
  | 51, 12 => [(20,27,88),(88,142,87),(143,143,38)]
  | 51, 13 => [(19,28,88),(88,142,87),(143,143,49)]
  | 51, 14 => [(19,28,88),(88,142,87),(143,143,49)]
  | 51, 15 => [(88,132,87),(133,140,49),(141,141,1),(142,143,49)]
  | 51, 16 => [(102,143,15)]
  | 52, 2 => [(101,142,84),(143,143,37)]
  | 52, 3 => [(98,142,84),(143,143,37)]
  | 52, 4 => [(98,142,84),(143,143,37)]
  | 52, 5 => [(98,142,84),(143,143,37)]
  | 52, 6 => [(98,142,84),(143,143,37)]
  | 52, 7 => [(97,97,87),(98,142,84),(143,143,37)]
  | 52, 8 => [(94,97,87),(98,142,84),(143,143,37)]
  | 52, 9 => [(92,97,87),(98,142,84),(143,143,38)]
  | 52, 10 => [(21,27,88),(90,97,87),(98,124,84),(125,142,87),(143,143,38)]
  | 52, 11 => [(21,29,88),(88,142,87),(143,143,38)]
  | 52, 12 => [(20,29,88),(88,142,87),(143,143,38)]
  | 52, 13 => [(20,29,88),(88,142,87),(143,143,49)]
  | 52, 14 => [(19,29,88),(88,142,87),(143,143,49)]
  | 52, 15 => [(89,134,87),(135,143,49)]
  | 52, 16 => [(98,143,31)]
  | 53, 2 => [(99,105,85),(106,142,84),(143,143,37)]
  | 53, 3 => [(92,105,85),(106,142,84),(143,143,37)]
  | 53, 4 => [(88,105,85),(106,142,84),(143,143,37)]
  | 53, 5 => [(85,105,85),(106,142,84),(143,143,37)]
  | 53, 6 => [(82,105,85),(106,142,84),(143,143,37)]
  | 53, 7 => [(79,105,85),(106,142,84),(143,143,37)]
  | 53, 8 => [(79,105,85),(106,142,84),(143,143,37)]
  | 53, 9 => [(79,105,85),(106,142,84),(143,143,38)]
  | 53, 10 => [(22,29,88),(79,110,85),(111,142,84),(143,143,38)]
  | 53, 11 => [(21,29,88),(79,110,85),(111,142,87),(143,143,38)]
  | 53, 12 => [(21,29,88),(79,110,85),(111,142,87),(143,143,38)]
  | 53, 13 => [(20,29,88),(79,110,85),(111,142,87),(143,143,49)]
  | 53, 14 => [(20,29,88),(79,110,85),(111,142,87),(143,143,49)]
  | 53, 15 => [(88,138,87),(139,143,49)]
  | 53, 16 => [(93,143,30)]
  | 54, 2 => [(104,107,85),(108,142,84),(143,143,37)]
  | 54, 3 => [(100,107,85),(108,142,84),(143,143,37)]
  | 54, 4 => [(97,107,85),(108,142,84),(143,143,37)]
  | 54, 5 => [(79,82,57),(93,107,85),(108,142,84),(143,143,37)]
  | 54, 6 => [(75,83,57),(90,107,85),(108,142,84),(143,143,37)]
  | 54, 7 => [(72,84,57),(88,107,85),(108,142,84),(143,143,37)]
  | 54, 8 => [(67,85,57),(86,107,85),(108,142,84),(143,143,37)]
  | 54, 9 => [(65,85,57),(86,107,85),(108,142,84),(143,143,41)]
  | 54, 10 => [(22,29,88),(63,85,57),(86,110,85),(111,142,84),(143,143,41)]
  | 54, 11 => [(22,29,88),(62,85,57),(86,110,85),(111,142,87),(143,143,41)]
  | 54, 12 => [(21,29,88),(62,85,57),(86,110,85),(111,142,87),(143,143,41)]
  | 54, 13 => [(21,29,88),(62,85,57),(86,110,85),(111,142,87),(143,143,42)]
  | 54, 14 => [(20,29,88),(62,85,57),(86,110,85),(111,142,87),(143,143,42)]
  | 54, 15 => [(62,87,57),(88,139,87),(140,142,46),(143,143,66)]
  | 54, 16 => [(89,143,29)]
  | 55, 2 => [(108,110,85),(111,142,84),(143,143,39)]
  | 55, 3 => [(109,110,85),(111,142,84),(143,143,39)]
  | 55, 4 => [(103,110,85),(111,142,84),(143,143,39)]
  | 55, 5 => [(77,81,57),(98,110,85),(111,142,84),(143,143,39)]
  | 55, 6 => [(73,82,57),(94,110,85),(111,142,84),(143,143,39)]
  | 55, 7 => [(70,83,57),(90,110,85),(111,142,84),(143,143,39)]
  | 55, 8 => [(67,86,57),(87,110,85),(111,142,84),(143,143,39)]
  | 55, 9 => [(23,38,89),(65,86,57),(87,110,85),(111,142,84),(143,143,50)]
  | 55, 10 => [(23,38,89),(63,86,57),(87,110,85),(111,142,84),(143,143,50)]
  | 55, 11 => [(22,38,89),(62,86,57),(87,110,85),(111,142,87),(143,143,50)]
  | 55, 12 => [(22,38,89),(62,86,57),(87,110,85),(111,142,87),(143,143,50)]
  | 55, 13 => [(21,38,89),(62,86,57),(87,110,85),(111,142,87),(143,143,51)]
  | 55, 14 => [(21,38,89),(62,86,57),(87,110,85),(111,142,87),(143,143,51)]
  | 55, 15 => [(62,87,57),(88,138,87),(139,141,68),(142,142,87),(143,143,51)]
  | 55, 16 => [(86,87,57),(88,143,28)]
  | 56, 2 => [(108,142,84),(143,143,39)]
  | 56, 3 => [(110,142,84),(143,143,39)]
  | 56, 4 => [(104,142,84),(143,143,39)]
  | 56, 5 => [(77,80,57),(98,142,84),(143,143,39)]
  | 56, 6 => [(74,81,57),(98,142,84),(143,143,39)]
  | 56, 7 => [(71,82,57),(98,142,84),(143,143,39)]
  | 56, 8 => [(69,87,57),(96,97,87),(98,142,84),(143,143,39)]
  | 56, 9 => [(67,87,57),(93,97,87),(98,142,84),(143,143,50)]
  | 56, 10 => [(65,87,57),(91,97,87),(98,142,84),(143,143,50)]
  | 56, 11 => [(63,87,57),(89,142,87),(143,143,50)]
  | 56, 12 => [(62,87,57),(88,142,87),(143,143,50)]
  | 56, 13 => [(62,87,57),(88,142,87),(143,143,51)]
  | 56, 14 => [(62,87,57),(88,142,87),(143,143,51)]
  | 56, 15 => [(62,87,57),(88,142,87),(143,143,51)]
  | 56, 16 => [(82,87,57),(88,143,27)]
  | 57, 2 => [(112,139,84),(140,143,40)]
  | 57, 3 => [(110,139,84),(140,143,40)]
  | 57, 4 => [(104,139,84),(140,143,40)]
  | 57, 5 => [(99,139,84),(140,143,40)]
  | 57, 6 => [(98,139,84),(140,143,40)]
  | 57, 7 => [(79,81,57),(98,139,84),(140,143,40)]
  | 57, 8 => [(77,87,57),(96,97,87),(98,142,84),(143,143,40)]
  | 57, 9 => [(74,87,57),(94,97,87),(98,142,84),(143,143,52)]
  | 57, 10 => [(72,87,57),(91,97,87),(98,142,84),(143,143,52)]
  | 57, 11 => [(70,87,57),(90,132,87),(133,143,52)]
  | 57, 12 => [(69,87,57),(88,139,87),(140,143,52)]
  | 57, 13 => [(67,87,57),(88,142,87),(143,143,53)]
  | 57, 14 => [(66,87,57),(88,142,87),(143,143,53)]
  | 57, 15 => [(65,87,57),(88,142,87),(143,143,53)]
  | 57, 16 => [(79,87,57),(88,100,25),(101,116,16),(117,129,20),(130,143,22)]
  | 58, 2 => [(103,139,84),(140,143,40)]
  | 58, 3 => [(98,139,84),(140,143,40)]
  | 58, 4 => [(94,97,10),(98,139,84),(140,143,40)]
  | 58, 5 => [(90,97,10),(98,139,84),(140,143,40)]
  | 58, 6 => [(87,87,57),(88,97,10),(98,139,84),(140,143,40)]
  | 58, 7 => [(84,87,57),(88,97,10),(98,139,84),(140,143,40)]
  | 58, 8 => [(82,87,57),(88,90,87),(91,93,4),(94,95,45),(96,97,33),(98,139,84),(140,143,40)]
  | 58, 9 => [(80,87,57),(88,90,87),(91,97,4),(98,142,84),(143,143,52)]
  | 58, 10 => [(79,87,57),(88,90,87),(91,97,4),(98,142,84),(143,143,52)]
  | 58, 11 => [(78,87,57),(88,132,87),(133,143,52)]
  | 58, 12 => [(77,87,57),(88,132,87),(133,143,52)]
  | 58, 13 => [(76,87,57),(88,142,87),(143,143,53)]
  | 58, 14 => [(76,87,57),(88,142,87),(143,143,53)]
  | 58, 15 => [(75,87,57),(88,142,87),(143,143,53)]
  | 58, 16 => [(75,87,57),(88,100,26),(101,116,17),(117,129,21),(130,143,23)]
  | 59, 2 => [(101,115,64),(116,139,6),(140,143,40)]
  | 59, 3 => [(96,115,64),(116,139,6),(140,143,40)]
  | 59, 4 => [(91,115,64),(116,139,7),(140,143,40)]
  | 59, 5 => [(88,115,64),(116,139,7),(140,143,40)]
  | 59, 6 => [(84,87,57),(88,115,64),(116,139,7),(140,143,40)]
  | 59, 7 => [(82,87,57),(88,115,64),(116,139,8),(140,143,40)]
  | 59, 8 => [(79,87,57),(88,115,64),(116,139,8),(140,143,40)]
  | 59, 9 => [(77,87,57),(88,99,62),(100,115,65),(116,143,8)]
  | 59, 10 => [(76,87,57),(88,99,62),(100,115,65),(116,142,3),(143,143,5)]
  | 59, 11 => [(75,87,57),(88,99,62),(100,115,65),(116,142,3),(143,143,5)]
  | 59, 12 => [(74,87,57),(88,101,62),(102,115,65),(116,142,3),(143,143,5)]
  | 59, 13 => [(73,87,57),(88,103,62),(104,115,63),(116,129,61),(130,143,32)]
  | 59, 14 => [(73,87,57),(88,103,62),(104,115,63),(116,129,61),(130,143,9)]
  | 59, 15 => [(72,87,57),(88,103,62),(104,115,63),(116,128,60),(129,129,61),(130,143,9)]
  | 59, 16 => [(72,87,57),(88,103,62),(104,115,63),(116,128,60),(129,129,59),(130,143,24)]
  | 60, 1 => [(143,143,58)]
  | 60, 2 => [(99,115,64),(116,143,75)]
  | 60, 3 => [(94,115,64),(116,143,76)]
  | 60, 4 => [(89,115,64),(116,143,77)]
  | 60, 5 => [(85,87,57),(88,115,64),(116,143,78)]
  | 60, 6 => [(82,87,57),(88,115,64),(116,143,79)]
  | 60, 7 => [(79,87,57),(88,115,64),(116,143,80)]
  | 60, 8 => [(77,87,57),(88,115,64),(116,143,81)]
  | 60, 9 => [(75,87,57),(88,101,62),(102,115,65),(116,143,82)]
  | 60, 10 => [(73,87,57),(88,101,62),(102,115,65),(116,143,72)]
  | 60, 11 => [(72,87,57),(88,101,62),(102,115,65),(116,143,73)]
  | 60, 12 => [(71,87,57),(88,102,62),(103,115,65),(116,143,74)]
  | 60, 13 => [(70,87,57),(88,103,62),(104,115,63),(116,129,61),(130,140,83),(141,141,13),(142,143,83)]
  | 60, 14 => [(70,87,57),(88,103,62),(104,115,63),(116,129,61),(130,140,70),(141,141,12),(142,143,70)]
  | 60, 15 => [(70,87,57),(88,103,62),(104,115,63),(116,128,60),(129,129,61),(130,139,71),(140,140,11),(141,143,71)]
  | 60, 16 => [(69,87,57),(88,103,62),(104,115,63),(116,128,60),(129,129,59),(130,142,69),(143,143,67)]
  | _, _ => []

def select (x : Shape) : Option Packet :=
  ((ranges x.j x.t).find? fun a => Nat.ble a.1 x.b && Nat.ble x.b a.2.1).map (fun a => a.2.2)

def packetOK (g : Gt) (x : Shape) : Prop :=
  inR g x = true ∧
  if g.lift then thOK (rayO x) (Gt.mat g) = true
  else tfB x = true ∧ thOK (rayT x) (Gt.mat g) = true

instance (g : Gt) (x : Shape) : Decidable (packetOK g x) := by
  unfold packetOK
  infer_instance

def G (x : Shape) : ℕ :=
  match select x with
  | none => 0
  | some i => quote (data i) x

def Gated (_ : ℕ) (x : Shape) : Prop :=
  match select x with
  | none => False
  | some i => packetOK (data i) x

instance (k : ℕ) (x : Shape) : Decidable (Gated k x) := by
  unfold Gated
  split <;> infer_instance

end Height2307GateDispatch

end Merged_Z6970H2307GateDispatchData

end Merged_Z6970H2307GateDispatchData
