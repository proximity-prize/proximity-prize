import ProximityPrize.SubmissionLower.SummitLedger7114
import ProximityPrize.SubmissionLower.QuinticScene
import ProximityPrize.SubmissionLower.SummitWinds0
import ProximityPrize.SubmissionLower.SummitWinds1
import ProximityPrize.SubmissionLower.SummitWinds2
import ProximityPrize.SubmissionLower.SummitLots7114
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Iris71.Dual
def capped (a : Lot) (n : ℕ) :=
  if a.steps < 100 then squeeze a n
  else if 100*n ≤ (200-a.steps)*a.denom then ceiling (a.weight*100000000*n) a.denom
  else a.price
def reduced (f : ℕ → ℕ) (a : Lot) :=
  if a.slot = 0 ∧ 0 < f a.stop then min a.price (capped a (f a.stop)) else a.price
variable {ι : Type*} {I : Finset ι} {r : ι → Entry} {z : ι → ℚ} {a : Lot} {s : Scheme}
variable {n : ℕ} {f : ℕ → ℕ}

theorem cap_bound (h : a.Full I r) (hd : 0 < a.denom) (ht : a.steps ≤ 150)
    (hi : (∑ i ∈ I, a.pay (r i)) ≤ budget n) :
    ∑ i ∈ I, collect a (r i) ≤ budget (capped a n) := by
  by_cases hs : a.steps < 100
  · simpa only [capped,collect,if_pos hs] using shrink h hd hi
  rw [capped,if_neg hs]
  split
  case isFalse => exact total h hd ht
  rename_i he
  have hm : 100*budget n ≤ (100-(↑(a.steps-100 : ℕ) : ℚ))*budget a.denom := by
    have hu := Nat.cast_le (α:=ℚ) |>.mpr he
    have h₀ : 100 ≤ a.steps := by omega
    have h₁ : a.steps ≤ 200 := by omega
    unfold budget
    push_cast [Nat.cast_sub h₀,Nat.cast_sub h₁] at hu ⊢
    linarith only [hu]
  have bound : ∑ i ∈ I, credit (↑(a.steps-100 : ℕ)) (budget a.denom) (a.pay (r i)) ≤ budget n := by
    apply le_trans _ hi
    apply sum_le_sum
    intro i ii
    have hp : a.pay (r i) ≤ budget n := (single_le_sum h.1 ii).trans hi
    rw [credit,if_neg (by linarith only [hm,hp])]
    split
    · exact le_rfl
    exact h.1 i ii
  simp only [collect,if_neg hs,← sum_div,← mul_sum]
  apply (div_le_iff₀ (by unfold budget;positivity : 0 < budget a.denom)).mpr
  apply le_trans (mul_le_mul_of_nonneg_left bound (Dual.val_nn a.weight))
  have hq := Nat.cast_le (α:=ℚ) |>.mpr (ceil_ge (a.weight*100000000*n) a.denom hd)
  change value a.weight * budget n ≤ _
  unfold budget value rat
  push_cast at hq ⊢
  linarith only [hq]

def Trim (f : ℕ → ℕ) (a : Lot) (I : Finset ι) (r : ι → Entry) : Prop :=
  a.slot = 0 → 0 < f a.stop → (∑ i ∈ I, a.pay (r i)) ≤ budget (f a.stop)
theorem trim_bound (h : a.Full I r) (hd : 0 < a.denom) (ht : a.steps ≤ 150) (hr : Trim f a I r) :
    ∑ i ∈ I, collect a (r i) ≤ budget (reduced f a) := by
  unfold reduced
  split
  · rename_i hp
    rcases le_total a.price (capped a (f a.stop)) with hy|hy
    · rw [min_eq_left hy]
      exact total h hd ht
    rw [min_eq_right hy]
    exact cap_bound h hd ht (hr hp.1 hp.2)
  exact total h hd ht

theorem reduce_all {l : List Lot}
    (h : ∀ a ∈ l, a.Full I (fun v => row (r v) (z v) a.slot))
    (ok : ∀ a ∈ l, 0 < a.denom ∧ a.steps ≤ 150)
    (ht : ∀ a ∈ l, Trim f a I r) :
    ∑ i ∈ I, (l.map (fun a => collect a (row (r i) (z i) a.slot))).sum ≤
      budget (l.map (reduced f)).sum := by
  induction l with
  | nil => simp [budget]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib]
    rw [show budget (reduced f a+(l.map (reduced f)).sum) =
      budget (reduced f a)+budget (l.map (reduced f)).sum by unfold budget;push_cast;ring]
    have ha := ok a (by simp)
    apply add_le_add _ (ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
      (fun j hj => ok j (List.mem_cons_of_mem _ hj)) (fun j hj => ht j (List.mem_cons_of_mem _ hj)))
    apply trim_bound (h a (by simp)) ha.1 ha.2
    intro he hp
    have hh := ht a (by simp) he hp
    simp only [he,row,show (0:ℕ) ≠ 4 by decide,if_neg] at *
    exact hh

theorem combined {upper n : ℕ} {x : ℚ}
    (hc : ∀ i ∈ I, (r i).N ≤ charge s (r i) (z i))
    (h₀ : 1 ≤ value s.main) (hx : 0 ≤ x)
    (hq : (∑ i ∈ I, (r i).Q)+x ≤ rat 200 upper)
    (hl : (∑ i ∈ I, (s.lots.map (fun a => collect a (row (r i) (z i) a.slot))).sum) ≤ budget n) :
    (∑ i ∈ I, (r i).N) + x ≤ budget (s.main*upper*500000 + n) := by
  have hu := sum_le_sum hc
  unfold charge at hu
  rw [sum_add_distrib,←mul_sum] at hu
  have hh := mul_le_mul_of_nonneg_left hq (show 0 ≤ value s.main from Dual.val_nn s.main)
  have he := mul_le_mul_of_nonneg_right h₀ hx
  have hy : value s.main * rat 200 upper + budget n = budget (s.main * upper * 500000 + n) := by
    unfold budget value rat;push_cast;ring
  rw [←hy]
  linarith only [hu,hh,he,hl]
end Iris71.Certificate.Corridor.Auction.Peak
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Iris71.Dual Settlement ExtraJet
structure Plan where
  range : ExtraJet.Range
  root : ℕ → ℕ
  table : Rows
  quota : ℕ → ℕ
  proof : PeakComplete range 11673472 root table
def drop2602 (u : ℕ) :=
  if u = 4950000 then 18934425189154881 else
  if u = 5100000 then 20708424399213719 else
  if u = 5200000 then 21950608272268152 else
  if u = 5250000 then 22589906780894775 else
  0
def plan2602 : Plan := ⟨pR2602,pRoot2602,pTable2602,drop2602,pReady2602⟩
def drop4072 (u : ℕ) :=
  if u = 5000000 then 18186842935508578 else
  if u = 5050000 then 18737922463297423 else
  if u = 5200000 then 20457724891807921 else
  if u = 5250000 then 21053544053218118 else
  0
def plan4072 : Plan := ⟨pR4072,pRoot4072,pTable4072,drop4072,pReady4072⟩
def drop5067 (u : ℕ) :=
  if u = 5050000 then 18417042679472312 else
  if u = 5100000 then 16998745387954574 else
  if u = 5150000 then 19532932411025264 else
  if u = 5200000 then 19318066146569117 else
  if u = 5250000 then 18543181572067789 else
  if u = 5300000 then 19078048541831673 else
  if u = 5350000 then 19623103148766345 else
  if u = 5400000 then 21633903957835681 else
  if u = 5450000 then 20744159713286580 else
  0
def plan5067 : Plan := ⟨pR5067,pRoot5067,pTable5067,drop5067,pReady5067⟩
def drop5408 (u : ℕ) :=
  if u = 5100000 then 17651551268986227 else
  if u = 5150000 then 17757734676787321 else
  if u = 5200000 then 17946573423391423 else
  if u = 5250000 then 18469256780600584 else
  if u = 5300000 then 18739499613206785 else
  if u = 5350000 then 19274881970235227 else
  if u = 5400000 then 19820365584301088 else
  if u = 5500000 then 21816003242620170 else
  0
def plan5408 : Plan := ⟨pR5408,pRoot5408,pTable5408,drop5408,pReady5408⟩
def drop5788 (u : ℕ) :=
  if u = 5150000 then 18288142890564438 else
  if u = 5200000 then 17041605392911162 else
  if u = 5250000 then 18399036607572095 else
  if u = 5300000 then 18043803240785980 else
  if u = 5350000 then 18559309743531723 else
  if u = 5400000 then 20021584885431689 else
  if u = 5500000 then 20164550361612387 else
  0
def plan5788 : Plan := ⟨pR5788,pRoot5788,pTable5788,drop5788,pReady5788⟩
def drop6137 (u : ℕ) :=
  if u = 5050000 then 15024636498795197 else
  if u = 5100000 then 14846036329933879 else
  if u = 5150000 then 15286979311030126 else
  if u = 5300000 then 16589040230732382 else
  if u = 5350000 then 17062984553840661 else
  if u = 5400000 then 17545870959866492 else
  if u = 5450000 then 18037783019678262 else
  if u = 5600000 then 20487733688484567 else
  0
def plan6137 : Plan := ⟨pR6137,pRoot6137,pTable6137,drop6137,pReady6137⟩
def drop6313 (u : ℕ) :=
  if u = 5100000 then 14446617732520986 else
  if u = 5150000 then 14840603071222797 else
  if u = 5200000 then 15640819289216871 else
  if u = 5250000 then 16077470585226031 else
  if u = 5300000 then 16175490957462835 else
  if u = 5350000 then 16637620291417700 else
  if u = 5400000 then 17108468790517862 else
  if u = 5450000 then 17985781798522562 else
  0
def plan6313 : Plan := ⟨pR6313,pRoot6313,pTable6313,drop6313,pReady6313⟩
def drop6883 (u : ℕ) :=
  if u = 5200000 then 13833467534281363 else
  if u = 5250000 then 14355175982012657 else
  if u = 5300000 then 14646998364966478 else
  if u = 5350000 then 15065459085363781 else
  if u = 5400000 then 15491815059015707 else
  if u = 5450000 then 15926140073335851 else
  0
def plan6883 : Plan := ⟨pR6883,pRoot6883,pTable6883,drop6883,pReady6883⟩
def drop7240 (u : ℕ) :=
  if u = 5250000 then 14144153729902987 else
  if u = 5300000 then 13026130596235738 else
  if u = 5350000 then 15168443537466823 else
  if u = 5400000 then 13777458090945305 else
  if u = 5450000 then 14163719782028597 else
  if u = 5500000 then 14557134264854348 else
  0
def plan7240 : Plan := ⟨pR7240,pRoot7240,pTable7240,drop7240,pReady7240⟩
def drop7443 (u : ℕ) :=
  if u = 5150000 then 12590940751115896 else
  if u = 5200000 then 12485628851747042 else
  if u = 5300000 then 14173157796317697 else
  if u = 5350000 then 12941335500559052 else
  if u = 5400000 then 13307578285888940 else
  if u = 5450000 then 14374405658149892 else
  if u = 5500000 then 15084225773299148 else
  if u = 5550000 then 14447632949998553 else
  if u = 5600000 then 16718722701009079 else
  if u = 5650000 then 16625772619293633 else
  0
def plan7443 : Plan := ⟨pR7443,pRoot7443,pTable7443,drop7443,pReady7443⟩
def selectPlan (i : Bin) : Option Plan :=
  if 2602 ≤ i.lo ∧ i.lo ≤ 2602 then some plan2602 else
  if 4072 ≤ i.lo ∧ i.lo ≤ 4832 then some plan4072 else
  if 5067 ≤ i.lo ∧ i.lo ≤ 5294 then some plan5067 else
  if 5408 ≤ i.lo ∧ i.lo ≤ 5738 then some plan5408 else
  if 5788 ≤ i.lo ∧ i.lo ≤ 6066 then some plan5788 else
  if 6137 ≤ i.lo ∧ i.lo ≤ 6297 then some plan6137 else
  if 6313 ≤ i.lo ∧ i.lo ≤ 6554 then some plan6313 else
  if 6883 ≤ i.lo ∧ i.lo ≤ 7115 then some plan6883 else
  if 7240 ≤ i.lo ∧ i.lo ≤ 7411 then some plan7240 else
  if 7443 ≤ i.lo ∧ i.lo ≤ 7537 then some plan7443 else
  none
def tax : Option Plan → ℕ → ℕ
  | some p => p.quota
  | none => fun _ => 0
def fits (c : ExtraJet.Range) (i j : Bin) :=
  0 < c.n ∧ 0 < c.q ∧ 215000 < c.top ∧ c.top-215000 ≤ c.first ∧
  i.stop ≤ c.top ∧ c.q ≤ i.lo ∧ c.first ≤ i.gap ∧ j.gap ≤ c.gap
instance (c : ExtraJet.Range) (i j : Bin) : Decidable (fits c i j) := by unfold fits;infer_instance
def ready (i j : Bin) : Option Plan → Bool
  | none => true
  | some p => decide (fits p.range i j) && (sale i).lots.all
      (fun a => if a.slot=0 ∧ 0 < p.quota a.stop then
          pulse p.table a.stop (p.quota a.stop) else true)
def totalDue (i : Bin) := (sale i).main * i.hi * 500000 +
  ((sale i).lots.map (reduced (tax (selectPlan i)))).sum
def ceilingOk (i j : Bin) := budget (totalDue i) + wide (mkFrame 11673472 15386 i j) < 25022/100
instance (i j : Bin) : Decidable (ceilingOk i j) := by unfold ceilingOk;infer_instance
def approved (i j : Bin) :=
  ready i j (selectPlan i) && decide (100000000 ≤ (sale i).main ∧ ceilingOk i j)
def allApproved := (bp0::peakLane).all fun i => (bp0::peakLane).all fun j =>
  if i.lo = j.lo ∨ i.hi = j.lo then approved i j else true
theorem ok : allApproved = true := by decide +kernel

variable {i j : Bin}
theorem lookup (hi : i ∈ bp0::peakLane) (hj : j ∈ bp0::peakLane)
    (adj : i=j ∨ i.hi=j.lo) :
    ready i j (selectPlan i) = true ∧ 100000000 ≤ (sale i).main ∧ ceilingOk i j := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i hi) j hj
  have he : i.lo=j.lo ∨ i.hi=j.lo := adj.imp (fun h => congrArg Bin.lo h) id
  simpa only [ite_eq_left he,approved,Bool.and_eq_true,decide_eq_true_eq] using h

open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Module Iris71.Geo
variable {N : Net Ω (Fin 5)} {G C : ℕ} {L : Layers (value 11673472)}
variable {pool : Finset (Ideal R)} {r : Ideal R → Entry} {b : Ideal R → Bool}
variable {fees : ℕ → ℕ → Prop}
theorem shadow (reg : Register N C (15386/1000) i pool b r)
    (sv : WindowSurvey N G C (15386/1000) L)
    (loc : Located N C L fees (bp0::peakLane) i j)
    (src : FourSources Interval.billPeak N C L i pool r)
    (t : TagShadow N C (value (j.gap+215100)) (304/100)) :
    ∀ a ∈ (sale i).lots, Trim (tax (selectPlan i)) a pool r := by
  have ha := (lookup loc.row loc.chosen loc.adjacent).1
  cases he : selectPlan i with
  | none =>
    intro a _ _ h
    exact (Nat.lt_irrefl _ h).elim
  | some p =>
    rw [he] at ha
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at ha
    have base : PeakSource N C L pool (fun P => (r P).g) (fun P => (r P).t) (fun P => (r P).N)
        (value i.gap) (value (i.stop-215000)) (rat 200 i.lo) (value (j.gap+215100)) Interval.mgPeak :=
      ⟨src.g,loc.lower,t,Interval.billPeak.gv⟩
    have times : Mass pool (fun P => (r P).g) (fun P => (r P).t) (value 215000) (value p.range.top) :=
      ⟨src.g.nonneg,reg.time,fun P hp => (reg.stop P hp).trans (Dual.val_le.mpr ha.1.2.2.2.2.1)⟩
    have valid : Valid p.range (value i.gap) (value (i.stop-215000)) (rat 200 i.lo) (value (j.gap+215100)) := by
      obtain ⟨hn,hq,hl,he',ht,hlo,hg,hj⟩ := ha.1
      exact ⟨hn,hq,hl,he',(clock_range loc.valid).2.1,
        Dual.val_le.mpr (Nat.sub_le_sub_right ht _),(rat_le (by decide : 0 < 200)).mpr hlo,
        Dual.val_le.mpr hg,Dual.val_le.mpr (loc.gap.trans hj),Dual.val_le.mpr (Nat.add_le_add_right hj _)⟩
    intro a hm h₀ hp
    change 0 < p.quota a.stop at hp
    have h := List.all_eq_true.mp ha.2 a hm
    simp only [h₀,hp,true_and,if_true] at h
    unfold Lot.pay
    simp only [h₀,coord]
    exact p.proof.moment sv valid base times h
end Iris71.Certificate.Corridor.Auction.Peak
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Settlement Iris71.Dual
variable {ι : Type} {I : Finset ι} {r : ι → Dual.Entry} {z : ι → ℚ}

theorem weighted {i j : Bin} {card : ℕ} {x : ℚ}
    (hi : i ∈ bp0::peakLane) (hj : j ∈ bp0::peakLane) (hadj : i=j ∨ i.hi=j.lo)
    (hs : (mkFrame 11673472 15386 i j).safe (peakCost i))
    (hgrid : ∀ a ∈ (sale i).lots, a.Full I (fun v => row (r v) (z v) a.slot))
    (hrow : ∀ a ∈ I, ∃ x : Quote, Applies x (r a) (z a) ∧ 10000000000000000 ≤ score x (sale i))
    (hx : 0 ≤ x) (hq : (∑ a ∈ I, (r a).Q)+x ≤ rat 200 i.hi)
    (loss : (card:ℚ)/scale ≤ (∑ a ∈ I, (r a).N) + x + (mkFrame 11673472 15386 i j).bill ∨
      ((card:ℚ)/scale ≤ (∑ a ∈ I, (r a).N) + x + wide (mkFrame 11673472 15386 i j)) ∧
      (∀ b ∈ (sale i).lots, Trim (tax (selectPlan i)) b I r)) :
    card < 250220000000000000 := by
  have hv := List.all_eq_true.mp auctionOk i hi
  change legal (sale i) i.hi (peakCost i) = true at hv
  simp only [legal,Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hv
  have ok : ∀ a ∈ (sale i).lots, 0 < a.denom ∧ a.steps ≤ 150 :=
    fun a ha => ⟨hv.1.2 a ha,hv.2 a ha⟩
  have hc : ∀ a ∈ I, (r a).N ≤ charge (sale i) (r a) (z a) := by
    intro a ha
    obtain ⟨x,u,h⟩ := hrow a ha
    exact cover u ok h
  obtain ⟨_,spare,hw⟩ := lookup hi hj hadj
  have h₀ := (show (1:ℚ) ≤ value 100000000 by norm_num [value,rat]).trans (Dual.val_le.mpr spare)
  have hu (y : ℕ) := combined (n:=y) hc h₀ hx hq
  apply (Nat.cast_lt (α:=ℚ)).mp
  push_cast
  rcases loss with he|⟨he,ht⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,hb⟩ := hs
    have hr : (∑ a ∈ I, (r a).N) + x ≤ budget (peakCost i) := by
      rw [← hv.1.1]
      exact hu _ (collect_all hgrid ok)
    unfold budget at hr
    unfold Settlement.scale at he
    linarith only [hr,hb,he]
  have hr : (∑ a ∈ I, (r a).N) + x ≤ budget (totalDue i) := hu _ (reduce_all hgrid ok ht)
  unfold ceilingOk at hw
  unfold Settlement.scale at he
  linarith only [hr,he,hw]
end Iris71.Certificate.Corridor.Auction.Peak
end
