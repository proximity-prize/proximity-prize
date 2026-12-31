import ProximityPrize.SubmissionLower.QuinticBase
import ProximityPrize.SubmissionLower.PeakKernel7114
import ProximityPrize.SubmissionLower.TwoPane7112
import ProximityPrize.SubmissionLower.PeakLane7114
import ProximityPrize.SubmissionLower.RevisedBoundary
import ProximityPrize.SubmissionLower.PeakBump7116
import ProximityPrize.SubmissionLower.PriceRules7112

section PackPeakLedger7114
set_option Elab.async false
-- Source module PeakClip7114
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Iris71.Dual

def credit (α b y : ℚ) : ℚ :=
  if (100-α)*b < 100*y then b else if α*b < 100*y then y else 0

theorem credit_sum {ι : Type*} {I : Finset ι} {f : ι → ℚ} {α b : ℚ}
    (hb : 0 ≤ b) (ha : α ≤ 50)
    (h : ∀ i ∈ I, 0 ≤ f i) (cap : ∑ i ∈ I, f i ≤ b) :
    ∑ i ∈ I, credit α b (f i) ≤ b := by
  classical
  by_cases large : ∃ i ∈ I, (100-α)*b < 100*f i
  · obtain ⟨i,hi,hi'⟩ := large
    rw [sum_eq_single_of_mem i hi]
    · rw [credit,if_pos hi']
    intro j hj hj'
    have sub : ({j,i} : Finset ι) ⊆ I := by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact hj
      exact hi
    have both := (sum_le_sum_of_subset_of_nonneg sub (fun a ha _ => h a ha)).trans cap
    rw [sum_pair hj'] at both
    have small : 100*f j ≤ α*b := by linarith only [both,hi']
    have lo : α*b ≤ (100-α)*b := mul_le_mul_of_nonneg_right (by linarith only [ha]) hb
    rw [credit,if_neg (not_lt.mpr (small.trans lo)),if_neg (not_lt.mpr small)]
  push Not at large
  apply le_trans _ cap
  apply sum_le_sum
  intro i hi
  rw [credit,if_neg (not_lt.mpr (large i hi))]
  split
  · exact le_rfl
  exact h i hi

theorem credit_mono {α b y z : ℚ} (ha : 0 ≤ α) (hb : 0 ≤ b) (he : y ≤ z) :
    credit α b y ≤ credit α b z := by
  have pos := mul_nonneg ha hb
  unfold credit
  split_ifs <;> linarith

theorem credit_pct {t b y : ℕ} (ht : t ≤ 100) :
    budget (pct t b y) = credit t (budget b) (budget y) := by
  have hi : (100-t)*b < 100*y ↔ (100-(t:ℚ))*budget b < 100*budget y := by
    rw [← Nat.cast_lt (α:=ℚ)]
    unfold budget
    push_cast [Nat.cast_sub ht]
    constructor <;> intro h <;> linarith
  have lo : t*b < 100*y ↔ (t:ℚ)*budget b < 100*budget y := by
    rw [← Nat.cast_lt (α:=ℚ)]
    unfold budget
    push_cast
    constructor <;> intro h <;> linarith
  unfold pct credit
  simp only [← hi,← lo]
  split_ifs <;> simp [budget]

def collect (a : Lot) (r : Entry) :=
  if a.steps < 100 then a.collect r else
    value a.weight * credit (↑(a.steps-100 : ℕ)) (budget a.denom) (a.pay r) / budget a.denom

variable {ι : Type*} {I : Finset ι} {r : ι → Entry} {a : Lot}
theorem total (h : a.Full I r) (hd : 0 < a.denom) (ht : a.steps ≤ 150) :
    ∑ i ∈ I, collect a (r i) ≤ budget a.price := by
  by_cases hs : a.steps < 100
  · simpa only [collect,if_pos hs] using Lot.total h hd
  have hp : 0 < budget a.denom := by unfold budget; positivity
  have hh : (↑(a.steps-100 : ℕ) : ℚ) ≤ 50 := by exact_mod_cast (show a.steps-100 ≤ 50 by omega)
  have hu := credit_sum hp.le hh h.1 h.2
  simp only [collect,if_neg hs,← sum_div,← mul_sum]
  apply (div_le_iff₀ hp).mpr
  apply (mul_le_mul_of_nonneg_left hu (Dual.val_nn a.weight)).trans
  rw [Lot.price,if_neg (show a.steps ≠ 0 by omega)]
  change value a.weight * _ ≤ _
  unfold budget value rat
  push_cast
  exact le_of_eq (by ring)

variable {x : Quote} {e : Entry}
theorem lower (u : x.Applies e) (hd : 0 < a.denom) (ht : a.steps ≤ 150) :
    budget (earned x a)*e.N ≤ collect a e := by
  by_cases hs : a.steps < 100
  · simpa only [earned,collect,if_pos hs] using Quote.lower u hd
  have hp : 0 < budget a.denom := by unfold budget; positivity
  have hh : budget (x.one a.slot*(a.stop-x.time)) ≤ a.pay e := by
    have hx : value (x.one a.slot)*value (a.stop-x.time) ≤ a.pay e :=
      mul_le_mul (u.base _) (Quote.time_pay u) (Dual.val_nn _) ((Dual.val_nn _).trans (u.base _))
    rw [← show value (x.one a.slot)*value (a.stop-x.time) = budget (x.one a.slot*(a.stop-x.time)) by
      unfold budget value rat;push_cast;ring]
    exact hx
  let n := pct (a.steps-100) a.denom (x.one a.slot*(a.stop-x.time))
  have hm : budget n ≤ credit (↑(a.steps-100 : ℕ)) (budget a.denom) (a.pay e) := by
    unfold n
    rw [credit_pct (by omega)]
    exact credit_mono (Nat.cast_nonneg _) hp.le hh
  rw [earned,if_neg hs,collect,if_neg hs]
  apply (le_div_iff₀ hp).mpr
  have hu := Nat.cast_le (α:=ℚ) |>.mpr (Nat.div_mul_le_self (x.size*a.weight*n) a.denom)
  have hl : budget (x.size*a.weight*n/a.denom)*e.N*budget a.denom ≤
      (value x.size*e.N)*(value a.weight*budget n) := by
    have hy := mul_le_mul_of_nonneg_right hu u.nonneg
    unfold value rat budget
    push_cast at hy ⊢
    linarith only [hy]
  apply hl.trans
  apply le_trans (mul_le_mul_of_nonneg_right u.count
    (mul_nonneg (Dual.val_nn _) (by unfold budget;positivity)))
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left hm (Dual.val_nn _)
end Iris71.Certificate.Corridor.Auction.Peak
end

-- Source module PeakLedger7114
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Iris71.Dual
def row (r : Entry) (z : ℚ) (j : ℕ) : Entry :=
  {r with J := if j = 4 then z else r.J}
def atSlot (x : Quote) (j : ℕ) : Quote :=
  {x with rate := fun k => if k = j then x.rate k else 0,
          one := fun k => if k = j then x.one k else 0}
def Applies (x : Quote) (r : Entry) (z : ℚ) : Prop :=
  ∀ j, (atSlot x j).Applies (row r z j)
def legal (s : Scheme) (upper limit : ℕ) : Bool :=
  s.valid upper limit && s.lots.all (fun a => decide (a.steps ≤ 150))
def charge (s : Scheme) (r : Entry) (z : ℚ) :=
  value s.main * r.Q + (s.lots.map (fun a => collect a (row r z a.slot))).sum

variable {x : Quote} {e : Entry} {y : ℚ} {s : Scheme} {l : List Lot}
variable {ι : Type*} {I : Finset ι} {r : ι → Entry} {z : ι → ℚ}
theorem earn_all (u : Applies x e y) (h : ∀ a ∈ l, 0 < a.denom ∧ a.steps ≤ 150) :
    budget (l.map (earned x)).sum * e.N ≤
      (l.map (fun a => collect a (row e y a.slot))).sum := by
  induction l with
  | nil => simp [budget]
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    rw [show budget (earned x a+(l.map (earned x)).sum) =
      budget (earned x a)+budget (l.map (earned x)).sum by unfold budget;push_cast;ring,add_mul]
    have ha := h a (by simp)
    have eq : earned (atSlot x a.slot) a = earned x a := by
      simp [earned,Quote.earned,Quote.steps,atSlot]
    have hh := lower (u a.slot) ha.1 ha.2
    rw [eq] at hh
    exact add_le_add hh (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem collect_all (h : ∀ a ∈ l, a.Full I (fun v => row (r v) (z v) a.slot))
    (ok : ∀ a ∈ l, 0 < a.denom ∧ a.steps ≤ 150) :
    ∑ i ∈ I, (l.map (fun a => collect a (row (r i) (z i) a.slot))).sum ≤
      budget (l.map Lot.price).sum := by
  induction l with
  | nil => simp [budget]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib]
    rw [show budget (a.price+(l.map Lot.price).sum) =
      budget a.price + budget (l.map Lot.price).sum by unfold budget;push_cast;ring]
    have ha := ok a (by simp)
    exact add_le_add (total (h a (by simp)) ha.1 ha.2)
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) (fun j hj => ok j (List.mem_cons_of_mem _ hj)))

theorem cover (u : Applies x e y) (h : ∀ a ∈ s.lots, 0 < a.denom ∧ a.steps ≤ 150)
    (hc : 10000000000000000 ≤ score x s) : e.N ≤ charge s e y := by
  have hb : 1 ≤ budget (score x s) := by
    unfold budget
    exact (one_le_div (by norm_num : (0:ℚ) < 10000000000000000)).mpr (by exact_mod_cast hc)
  have hp : budget (score x s) = value s.main*value x.q + budget (s.lots.map (earned x)).sum := by
    unfold score budget value rat;push_cast;ring
  rw [hp] at hb
  apply le_trans (le_mul_of_one_le_left (u 0).nonneg hb)
  change (value s.main * value x.q + _) * e.N ≤ _
  rw [add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (u 0).child (Dual.val_nn _)) (earn_all u h)

theorem settle {upper limit : ℕ} (hs : legal s upper limit = true)
    (hgrid : ∀ a ∈ s.lots, a.Full I (fun v => row (r v) (z v) a.slot))
    (hrow : ∀ a ∈ I, ∃ x : Quote, Applies x (r a) (z a) ∧ 10000000000000000 ≤ score x s)
    (hq : (∑ i ∈ I, (r i).Q) ≤ rat 200 upper) :
    ∑ i ∈ I, (r i).N ≤ budget limit := by
  simp only [legal,Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
  have ok : ∀ a ∈ s.lots, 0 < a.denom ∧ a.steps ≤ 150 :=
    fun a ha => ⟨hs.1.2 a ha,hs.2 a ha⟩
  have hc : ∀ i ∈ I, (r i).N ≤ charge s (r i) (z i) := by
    intro i hi
    obtain ⟨x,u,h⟩ := hrow i hi
    exact cover u ok h
  rw [← hs.1.1,Scheme.price]
  apply le_trans (sum_le_sum hc)
  unfold charge
  rw [sum_add_distrib,← mul_sum]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hq (Dual.val_nn s.main))
    (collect_all hgrid ok)) ?_
  unfold budget value rat
  push_cast
  exact le_of_eq (by ring)
end Iris71.Certificate.Corridor.Auction.Peak
end
end PackPeakLedger7114

section PackPeakMeter7114
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor
def feesPeak : List (ℕ × ℕ) := [(1,17305),(79,1006369),(166,1880139),(219,2334999),(225,2383362),(229,2415270),(234,2454784),(240,2501662),(254,2608804),(270,2727516),(285,2835304),(312,3021098),(336,3177734),(356,3302392),(402,3569806),(455,3846455),(498,4047686),(533,4196922),(562,4311070),(586,4399225),(604,4461677),(611,4485130),(613,4491746),(614,4495040),(615,4498324),(617,4504865),(620,4514605),(621,4517833),(622,4521052),(626,4533833),(629,4543322),(630,4546466),(633,4555843),(636,4565137),(641,4580442),(651,4610366),(663,4645075),(674,4675753),(684,4702705),(693,4726207),(700,4743995),(706,4758901),(712,4773496),(718,4787780),(724,4801754),(730,4815421),(735,4826576),(741,4839683),(745,4848252),(755,4869087),(767,4892990),(777,4911999),(788,4931963),(809,4967350),(863,5042260),(937,5108571),(987,5130500),(1024,5135242)]
theorem certifiedPeak_0 : Licensed shape0 47 feesPeak := license ready0 (by decide +kernel)
theorem certifiedPeak_1 : Licensed shape1 47 feesPeak := license ready1 (by decide +kernel)
theorem certifiedPeak_2 : Licensed shape2 47 feesPeak := license ready2 (by decide +kernel)
theorem certifiedPeak_3 : Licensed shape3 47 feesPeak := license ready3 (by decide +kernel)
theorem certifiedPeak_4 : Licensed shape4 47 feesPeak := license ready4 (by decide +kernel)
theorem certifiedPeak_5 : Licensed shape5 47 feesPeak := license ready5 (by decide +kernel)
theorem certifiedPeak_6 : Licensed shape6 47 feesPeak := license ready6 (by decide +kernel)
theorem certifiedPeak_7 : Licensed shape7 47 feesPeak := license ready7 (by decide +kernel)
theorem certifiedPeak_8 : Licensed shape8 47 feesPeak := license ready8 (by decide +kernel)
theorem certifiedPeak_9 : Licensed shape9 47 feesPeak := license ready9 (by decide +kernel)
theorem certifiedPeak_10 : Licensed shape10 47 feesPeak := license ready10 (by decide +kernel)
theorem certifiedPeak_11 : Licensed shape11 47 feesPeak := license ready11 (by decide +kernel)
theorem certifiedPeak_12 : Licensed shape12 47 feesPeak := license ready12 (by decide +kernel)
theorem certifiedPeak_13 : Licensed shape13 47 feesPeak := license ready13 (by decide +kernel)
def partsPeak14 : List Block := [⟨1200,89623853054952846026342400000000⟩,⟨1200,74472822488134557263462400000000⟩,⟨1200,60980013425646209492582400000000⟩,⟨1200,49054654094241133913702400000000⟩,⟨1200,38605972720672661726822400000000⟩,⟨1200,20302046438096029898244096000000⟩,⟨1200,7614669454176601925222400000000⟩,⟨1200,3763416685362821097062400000000⟩,⟨1200,1469844220925814924902400000000⟩,⟨1200,348771403395823103115264000000⟩,⟨574,12401243051179925569536000000⟩]
theorem readyPeak14 : shape14.fastSound partsPeak14 = true := by decide +kernel
theorem certifiedPeak_14 : EnhancedLicensed shape14 3 feesPeak := fastLicense readyPeak14 (by decide +kernel)
def partsPeak15 : List Block := [⟨1200,89589079037046068160469401600000⟩,⟨1200,74601683890250208349755801600000⟩,⟨1200,61555324631353026278562201600000⟩,⟨1200,50276695264208145242888601600000⟩,⟨1200,40600503275541201338735001600000⟩,⟨1200,22352073050798936624568729600000⟩,⟨1200,9307770158060066474400153600000⟩,⟨1200,5310493192988481666259353600000⟩,⟨1200,2698747453852363845638553600000⟩,⟨1200,1140635467786179060537753600000⟩,⟨1200,340892826482166158956953600000⟩,⟨1200,40888186190336788896153600000⟩,⟨47,1761327119633177640960000⟩]
theorem readyPeak15 : shape15.fastSound partsPeak15 = true := by decide +kernel
theorem certifiedPeak_15 : EnhancedLicensed shape15 3 feesPeak := fastLicense readyPeak15 (by decide +kernel)
theorem certifiedPeak_16 : Licensed shape16 3 feesPeak := license ready16 (by decide +kernel)
theorem certifiedPeak_17 : Licensed shape17 3 feesPeak := license ready17 (by decide +kernel)
theorem certifiedPeak_18 : Licensed shape18 3 feesPeak := license ready18 (by decide +kernel)
theorem certifiedPeak_19 : Licensed shape19 3 feesPeak := license ready19 (by decide +kernel)
def partsPeak20 : List Block := [⟨1200,90187577690774368233317990400000⟩,⟨1200,76073436698663474567833190400000⟩,⟨1200,63481759529959483706828390400000⟩,⟨1200,52320962494751746818303590400000⟩,⟨1200,42500749784305474270258790400000⟩,⟨1200,23335384104228904427925504000000⟩,⟨1200,9530817483826652872015872000000⟩,⟨1200,5286264496381007107817472000000⟩,⟨1200,2546300556900170641539072000000⟩,⟨1200,974634371240303217180672000000⟩,⟨1200,240698561594716578742272000000⟩,⟨1200,19649666493874470223872000000⟩,⟨47,272209866075808727040000⟩]
theorem readyPeak20 : shape20.fastSound partsPeak20 = true := by decide +kernel
theorem certifiedPeak_20 : EnhancedLicensed shape20 3 feesPeak := fastLicense readyPeak20 (by decide +kernel)
theorem certifiedPeak_21 : Licensed shape21 3 feesPeak := license ready21 (by decide +kernel)
theorem certifiedPeak_22 : Licensed shape22 3 feesPeak := license ready22 (by decide +kernel)
theorem certifiedPeak_23 : Licensed shape23 3 feesPeak := license ready23 (by decide +kernel)
theorem certifiedPeak_24 : Licensed shape24 3 feesPeak := license ready24 (by decide +kernel)
theorem certifiedPeak_25 : Licensed shape25 3 feesPeak := license ready25 (by decide +kernel)
theorem certifiedPeak_26 : Licensed shape26 3 feesPeak := license ready26 (by decide +kernel)
theorem certifiedPeak_27 : Licensed shape27 3 feesPeak := license ready27 (by decide +kernel)
theorem certifiedPeak_28 : Licensed shape28 3 feesPeak := license ready28 (by decide +kernel)
theorem certifiedPeak_29 : Licensed shape29 3 feesPeak := license ready29 (by decide +kernel)
theorem certifiedPeak_30 : Licensed shape30 3 feesPeak := license ready30 (by decide +kernel)
theorem certifiedPeak_31 : Licensed shape31 3 feesPeak := license ready31 (by decide +kernel)
theorem approvedPeak {L : Layers (value 11431922)} {s : ℕ}
    (h : Ticketed L (Iris71.Geo.Prices 5135242 (bp0::peakLane)) s) :
    Ticketed L (available feesPeak) s :=
  from_prices (by decide +kernel) (by decide +kernel) h

end Iris71.Certificate.Corridor
noncomputable section
namespace Iris71.Certificate.Corridor
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Geo.DivisorBox
open scoped Classical

variable {N : Net Ω (Fin 5)} {G C s w M h j n D b₀ : ℕ} {t : ℚ}
variable {rows : Layers (value M)} {H F : R}
variable {fees : List (ℕ × ℕ)} {p : Shape}
local notation "unitC" => Atlas71.Physical.factor

structure EnhancedRates (w : ℕ) (fees : List (ℕ × ℕ)) : Prop where
  cut0 : Licensed shape0 w fees
  cut1 : Licensed shape1 w fees
  cut2 : Licensed shape2 w fees
  cut3 : Licensed shape3 w fees
  cut4 : Licensed shape4 w fees
  cut5 : Licensed shape5 w fees
  cut6 : Licensed shape6 w fees
  cut7 : Licensed shape7 w fees
  cut8 : Licensed shape8 w fees
  cut9 : Licensed shape9 w fees
  cut10 : Licensed shape10 w fees
  cut11 : Licensed shape11 w fees
  cut12 : Licensed shape12 w fees
  cut13 : Licensed shape13 w fees
  cut14 : EnhancedLicensed shape14 3 fees
  cut15 : EnhancedLicensed shape15 3 fees
  cut16 : Licensed shape16 3 fees
  cut17 : Licensed shape17 3 fees
  cut18 : Licensed shape18 3 fees
  cut19 : Licensed shape19 3 fees
  cut20 : EnhancedLicensed shape20 3 fees
  cut21 : Licensed shape21 3 fees
  cut22 : Licensed shape22 3 fees
  cut23 : Licensed shape23 3 fees
  cut24 : Licensed shape24 3 fees
  cut25 : Licensed shape25 3 fees
  cut26 : Licensed shape26 3 fees
  cut27 : Licensed shape27 3 fees
  cut28 : Licensed shape28 3 fees
  cut29 : Licensed shape29 3 fees
  cut30 : Licensed shape30 3 fees
  cut31 : Licensed shape31 3 fees

set_option backward.isDefEq.respectTransparency false in
theorem Meter.enhanced_bounded (m : Meter N h b₀ rows) (pr : Presented N (3*h*b₀))
    (hs : value (s+215100)*88024 < 6499) (ht : Ticketed rows (available fees) s)
    (hd : G ≤ b₀*(w*h)) (rate : EnhancedRates w fees) (hq : Weigh N G (3*h*b₀)) :
    Bounded N (value (s+215100)*unitC (3*h*b₀)) G (3*h*b₀) := by
  refine ⟨hq,?_,?_,?_⟩
  · by_contra he
    apply rate.cut0.excludes m.pos m.scale ht
    intro i hi hr j hj
    rw [m.scale] at hj
    have ht' : value (s+215100)*unitC (3*h*b₀) < (↑(b₀*(i+1):ℕ):ℚ) := by
      have hj' := (le_add_of_nonneg_right (show 0 ≤ (j:ℚ)*(w*h:ℕ) by positivity)).trans_lt hj
      have hh' := mul_lt_mul_of_pos_left hj' (show 0 < (b₀:ℚ) by exact_mod_cast m.step)
      unfold Atlas71.Physical.factor
      push_cast at hh' ⊢
      linarith only [hh']
    have hn : N.V (b₀*(i+1)) ≠ ⊥ := by
      intro h₁
      have he' := m.rank i hi
      rw [h₁,finrank_bot,allowed,Nat.cast_zero,mul_zero,zero_div] at he'
      exact hr.not_ge he'
    obtain ⟨f,hf,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    exfalso
    apply he
    refine ⟨_,m.ceiling i hi,ht',f,hf,hne,?_⟩
    obtain ⟨a,b,c⟩ := (box_mem slots).mp (m.box _ hf)
    apply (box_mem slots).mpr
    refine ⟨a,b,fun k => (c k).trans ?_⟩
    fin_cases k <;> decide
  · intro F hf
    have cut0 := m.exclude ht hd hf rate.cut0
    have cut1 := m.exclude ht hd hf rate.cut1
    have cut2 := m.exclude ht hd hf rate.cut2
    have cut3 := m.exclude ht hd hf rate.cut3
    have cut4 := m.exclude ht hd hf rate.cut4
    have cut5 := m.exclude ht hd hf rate.cut5
    have cut6 := m.exclude ht hd hf rate.cut6
    have cut7 := m.exclude ht hd hf rate.cut7
    have cut8 := m.exclude ht hd hf rate.cut8
    have cut9 := m.exclude ht hd hf rate.cut9
    have cut10 := m.exclude ht hd hf rate.cut10
    have cut11 := m.exclude ht hd hf rate.cut11
    have cut12 := m.exclude ht hd hf rate.cut12
    have cut13 := m.exclude ht hd hf rate.cut13
    simp only [shape0,shape1,shape2,shape3,shape4,shape5,shape6,shape7,shape8,shape9,shape10,shape11,shape12,shape13] at cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11 cut12 cut13
    rw [staticFee,jetArea,div_lt_iff₀ (by norm_num)]
    suffices 10 * jetCoef (wt (jetF slots) F) (wt (idxF slots) F) < 110*88024^2 by
      rw [div_mul_eq_mul_div,lt_div_iff₀ (by norm_num),mul_comm]
      exact_mod_cast this
    exact stallCuts cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11 cut12 cut13
  intro F hf
  have he : 3*h*b₀ ≤ b₀*(3*h) := by rw [Nat.mul_comm b₀]
  have cut16 := m.exclude ht he hf rate.cut16
  have cut14 := m.enhanced_exclude pr hs ht hf rate.cut14 cut16 (by decide) (by decide)
  have cut15 := m.enhanced_exclude pr hs ht hf rate.cut15 cut16 (by decide) (by decide)
  have cut17 := m.exclude ht he hf rate.cut17
  have cut18 := m.exclude ht he hf rate.cut18
  have cut19 := m.exclude ht he hf rate.cut19
  have cut20 := m.enhanced_exclude pr hs ht hf rate.cut20 cut16 (by decide) (by decide)
  have cut21 := m.exclude ht he hf rate.cut21
  have cut22 := m.exclude ht he hf rate.cut22
  have cut23 := m.exclude ht he hf rate.cut23
  have cut24 := m.exclude ht he hf rate.cut24
  have cut25 := m.exclude ht he hf rate.cut25
  have cut26 := m.exclude ht he hf rate.cut26
  have cut27 := m.exclude ht he hf rate.cut27
  have cut28 := m.exclude ht he hf rate.cut28
  have cut29 := m.exclude ht he hf rate.cut29
  have cut30 := m.exclude ht he hf rate.cut30
  have cut31 := m.exclude ht he hf rate.cut31
  simp only [shape14,shape15,shape16,shape17,shape18,shape19,shape20,shape21,shape22,shape23,shape24,shape25,shape26,shape27,shape28,shape29,shape30,shape31] at cut14 cut15 cut16 cut17 cut18 cut19 cut20 cut21 cut22 cut23 cut24 cut25 cut26 cut27 cut28 cut29 cut30 cut31

  have hindex : wt (idxF slots) F ≤ 2 * wt (jetF slots) F := by
    apply Finset.sup_le
    intro e he
    have hle : jetF slots e ≤ wt (jetF slots) F := Finset.le_sup (f := jetF slots) he
    refine le_trans ?_ (Nat.mul_le_mul_left 2 hle)
    unfold idxF jetF
    omega
  have r := billCuts hindex cut14 cut15 cut16 cut17 cut18 cut19 cut20 cut21 cut22 cut23 cut24 cut25 cut26 cut27 cut28 cut29 cut30 cut31
  exact ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2⟩

/-- Check the gate at the selected row using its membership in the certified lane. -/
theorem gate_of_chosen {j : Bin} {bins : List Bin} (hj : j ∈ bins)
    (h : bins.all (fun r => decide ((r.gap+215100)*88024 < 6499*100000000)) = true) :
    value (j.gap+215100)*88024 < 6499 := by
  have hh := of_decide_eq_true (List.all_eq_true.mp h j hj)
  change (↑(j.gap+215100 : ℕ) : ℚ)/100000000*88024 < 6499
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by norm_num)]
  exact_mod_cast hh

theorem chargesPeak : EnhancedRates 47 feesPeak := ⟨
  certifiedPeak_0,certifiedPeak_1,certifiedPeak_2,certifiedPeak_3,certifiedPeak_4,
  certifiedPeak_5,certifiedPeak_6,certifiedPeak_7,certifiedPeak_8,certifiedPeak_9,
  certifiedPeak_10,certifiedPeak_11,certifiedPeak_12,certifiedPeak_13,certifiedPeak_14,
  certifiedPeak_15,certifiedPeak_16,certifiedPeak_17,certifiedPeak_18,certifiedPeak_19,
  certifiedPeak_20,certifiedPeak_21,
  certifiedPeak_22,certifiedPeak_23,certifiedPeak_24,certifiedPeak_25,certifiedPeak_26,certifiedPeak_27,certifiedPeak_28,certifiedPeak_29,certifiedPeak_30,certifiedPeak_31⟩
theorem boundsPeak {L : Layers (value 11431922)}
    (m : Meter N h b₀ L) (pr : Presented N (3*h*b₀)) (hd : G ≤ b₀*(47*h)) (q : Weigh N G (3*h*b₀))
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L) :
    ∃ i j, Located N (3*h*b₀) L (Prices 5135242 (bp0::peakLane)) (bp0::peakLane) i j ∧
      Bounded N (value (j.gap+215100)*unitC (3*h*b₀)) G (3*h*b₀) := by
  obtain ⟨i,j,a⟩ := locate firstPeak routePeak hL hR
  exact ⟨i,j,a,m.enhanced_bounded pr (gate_of_chosen a.chosen (by decide +kernel))
    (approvedPeak a.good) hd chargesPeak q⟩

end Iris71.Certificate.Corridor
end
end PackPeakMeter7114

section PackPeakWindow7114
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Settlement
def peakCost (i : Bin) : ℕ :=
  if i.lo = 0 then 2544445764874667297 else
  if i.lo = 1250 then 2542657127844286517 else
  if i.lo = 2602 then 2540330288724924798 else
  if i.lo = 4072 then 2538225407293513605 else
  if i.lo = 4832 then 2537225404245985218 else
  if i.lo = 5067 then 2536906105281557294 else
  if i.lo = 5190 then 2536617144418673686 else
  if i.lo = 5294 then 2536068762126561730 else
  if i.lo = 5408 then 2535859877230673565 else
  if i.lo = 5504 then 2535688973638883390 else
  if i.lo = 5544 then 2535482646753188899 else
  if i.lo = 5591 then 2535321263096749796 else
  if i.lo = 5640 then 2534272994153462865 else
  if i.lo = 5693 then 2533730093870941299 else
  if i.lo = 5738 then 2533876600423312891 else
  if i.lo = 5788 then 2534456031044617102 else
  if i.lo = 5830 then 2533503517287641281 else
  if i.lo = 5878 then 2533299990653293416 else
  if i.lo = 5936 then 2533045782413872501 else
  if i.lo = 5997 then 2532725269681416561 else
  if i.lo = 6066 then 2532766758522850138 else
  if i.lo = 6137 then 2532145459746799044 else
  if i.lo = 6216 then 2531713685021135370 else
  if i.lo = 6270 then 2531771170314908430 else
  if i.lo = 6297 then 2531471150339284990 else
  if i.lo = 6313 then 2531171749121450274 else
  if i.lo = 6323 then 2531438986909815307 else
  if i.lo = 6331 then 2531037241997928100 else
  if i.lo = 6351 then 2531186496399633138 else
  if i.lo = 6369 then 2530749067055694316 else
  if i.lo = 6375 then 2531137499842537040 else
  if i.lo = 6379 then 2530988408175409387 else
  if i.lo = 6394 then 2530831601992307972 else
  if i.lo = 6404 then 2530689696923539304 else
  if i.lo = 6409 then 2530576321092292947 else
  if i.lo = 6415 then 2530828621592639072 else
  if i.lo = 6424 then 2530517615971643194 else
  if i.lo = 6463 then 2529727779230789868 else
  if i.lo = 6554 then 2528687209166174094 else
  if i.lo = 6658 then 2527394328438196188 else
  if i.lo = 6769 then 2525578656216799285 else
  if i.lo = 6883 then 2523573643003560704 else
  if i.lo = 6999 then 2523468496843836263 else
  if i.lo = 7115 then 2523444758416917925 else
  if i.lo = 7240 then 2523373639080955581 else
  if i.lo = 7293 then 2523336099041245588 else
  if i.lo = 7351 then 2523334967947600296 else
  if i.lo = 7411 then 2523339053122966892 else
  if i.lo = 7443 then 2523286906190724471 else
  if i.lo = 7478 then 2523277547645942896 else
  if i.lo = 7507 then 2523337020119556664 else
  if i.lo = 7519 then 2523323411300170119 else
  if i.lo = 7529 then 2523258403850738842 else
  if i.lo = 7537 then 2523143705288767992 else
  if i.lo = 7549 then 2523147678052260178 else
  if i.lo = 7645 then 2523071828113542327 else
  if i.lo = 7800 then 2522857925299922896 else
  0
theorem peakSafe : audit 11431922 15480 peakCost (bp0::peakLane) = true := by decide +kernel
end Iris71.Certificate.Corridor.Settlement
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Koala73.Geometry
open Koala6971.Order2 (Source2)
open K1_14 (L)
open K1 (K)
open Iris71 Iris71.Geo Iris71.Certificate.Corridor
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m nh : ℕ} {U : Submodule L Source2} {p : Panel}
variable {g : Decoders} {t : Finset K} {w z : K}
open Module
namespace View
def PeakPicked (g : Decoders) (w : K) (t : Finset K) (c : ℕ) :=
  ∃ (N : Net Ω (Fin 5)) (rows : Layers (Dual.val 11431922)) (i j : Bin),
    Selection N (c*15480) (c*1000) (15480/1000:ℚ) rows 5135242 (bp0::peakLane) i j ∧
    (Settlement.mkFrame 11431922 15480 i j).safe (Settlement.peakCost i) ∧
    ∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0

theorem selectPeak (r : View peak7114 h m nh) (u : peak7114.Works g w t h (bill h m) nh U) :
    PeakPicked g w t (peak7114.cost h) := by
  have hx := r.read u
  obtain ⟨i,j,hl,hb⟩ := boundsPeak (r.meter u)
    ⟨g,w,t,peak7114.cost h*peak7114.slope,limits,
      (by change 2*(3*(h-0)*1000) ≤ 3*(h-0)*15480;omega),fun _ _ => Iff.rfl⟩ (G:=(peak7114.cost h*peak7114.slope))
    (by change 3*(h-0)*15480 ≤ 1000*(47*(h-0));omega)
    hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl,hb⟩,
    Settlement.audit.safe Settlement.peakSafe hl.row hl.chosen hl.adjacent,fun _ hz => r.sample hz⟩

theorem selectPeakShift16 (r : View peakShift16 h m nh) (u : peakShift16.Works g w t h (bill h m) nh U) :
    PeakPicked g w t (peakShift16.cost h) := by
  have hx := r.read u
  obtain ⟨i,j,hl,hb⟩ := boundsPeak (r.meter u)
    ⟨g,w,t,peakShift16.cost h*peakShift16.slope,limits,
      (by change 2*(3*(h-12)*1000) ≤ 3*(h-12)*15480;omega),fun _ _ => Iff.rfl⟩ (G:=(peakShift16.cost h*peakShift16.slope))
    (by change 3*(h-12)*15480 ≤ 1000*(47*(h-12));omega)
    hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl,hb⟩,
    Settlement.audit.safe Settlement.peakSafe hl.row hl.chosen hl.adjacent,fun _ hz => r.sample hz⟩

end View
end Atlas71.Physical.Mixed.Numeric
end
end PackPeakWindow7114

section PackPeakLots7114
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Iris71.Dual
def sale (i : Bin) : Scheme :=
  if i.lo = 0 then lots0 else
  if i.lo = 1250 then lots1 else
  if i.lo = 2602 then lots2 else
  if i.lo = 4072 then lots3 else
  if i.lo = 4832 then lots4 else
  if i.lo = 5067 then lots5 else
  if i.lo = 5190 then lots6 else
  if i.lo = 5294 then lots7 else
  if i.lo = 5408 then lots8 else
  if i.lo = 5504 then lots9 else
  if i.lo = 5544 then lots10 else
  if i.lo = 5591 then lots11 else
  if i.lo = 5640 then lots12 else
  if i.lo = 5693 then lots13 else
  if i.lo = 5738 then lots14 else
  if i.lo = 5788 then lots15 else
  if i.lo = 5830 then lots16 else
  if i.lo = 5878 then lots17 else
  if i.lo = 5936 then lots18 else
  if i.lo = 5997 then lots19 else
  if i.lo = 6066 then lots20 else
  if i.lo = 6137 then lots21 else
  if i.lo = 6216 then lots22 else
  if i.lo = 6270 then lots23 else
  if i.lo = 6297 then lots24 else
  if i.lo = 6313 then lots25 else
  if i.lo = 6323 then lots26 else
  if i.lo = 6331 then lots27 else
  if i.lo = 6351 then lots28 else
  if i.lo = 6369 then lots29 else
  if i.lo = 6375 then lots30 else
  if i.lo = 6379 then lots31 else
  if i.lo = 6394 then lots32 else
  if i.lo = 6404 then lots33 else
  if i.lo = 6409 then lots34 else
  if i.lo = 6415 then lots35 else
  if i.lo = 6424 then lots36 else
  if i.lo = 6463 then lots37 else
  if i.lo = 6554 then lots38 else
  if i.lo = 6658 then lots39 else
  if i.lo = 6769 then lots40 else
  if i.lo = 6883 then lots41 else
  if i.lo = 6999 then lots42 else
  if i.lo = 7115 then lots43 else
  if i.lo = 7240 then lots44 else
  if i.lo = 7293 then lots45 else
  if i.lo = 7351 then lots46 else
  if i.lo = 7411 then lots47 else
  if i.lo = 7443 then lots48 else
  if i.lo = 7478 then lots49 else
  if i.lo = 7507 then lots50 else
  if i.lo = 7519 then lots51 else
  if i.lo = 7529 then lots52 else
  if i.lo = 7537 then updated53 else
  if i.lo = 7549 then lots54 else
  if i.lo = 7645 then lots55 else
  lots56
theorem auctionOk : (bp0::peakLane).all
    (fun i => legal (sale i) i.hi (Settlement.peakCost i)) = true := by decide +kernel

theorem below {ι : Type*} {I : Finset ι} {r : ι → Entry} {z : ι → ℚ} {i j : Bin}
    (hi : i ∈ bp0::peakLane)
    (hf : (Settlement.mkFrame 11431922 15480 i j).safe (Settlement.peakCost i))
    (hq : (∑ a ∈ I, (r a).Q) ≤ rat 200 i.hi)
    (hgrid : ∀ a ∈ (sale i).lots, a.Full I (fun v => row (r v) (z v) a.slot))
    (hrow : ∀ a ∈ I, ∃ x : Quote, Applies x (r a) (z a) ∧ 10000000000000000 ≤ score x (sale i))
    {card : ℕ} (he : (card:ℚ)/Settlement.scale ≤
      (∑ a ∈ I, (r a).N)+(Settlement.mkFrame 11431922 15480 i j).bill) :
    card < 264940000000000000 := by
  have bound := settle (List.all_eq_true.mp auctionOk i hi) hgrid hrow hq
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hb⟩ := hf
  apply (Nat.cast_lt (α:=ℚ)).mp
  unfold budget at bound
  unfold Settlement.scale at he
  push_cast
  linarith only [he,bound,hb]
end Iris71.Certificate.Corridor.Auction.Peak
end PackPeakLots7114

section PackPeakJourney7114
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Iris71.Dual
variable {x : Quote} {e : Entry} {z : ℚ} {g G : ℕ}

theorem apply_extended (h : x.Applies e) (hg : value g*e.N ≤ z) (hG : value G ≤ z) :
    Applies (Program.extend x g G) e z := by
  have hz := le_trans (Dual.val_nn G) hG
  have pos (k j : ℕ) : 0 ≤ coord k (row e z j) := by
    have h₀ := le_trans (Dual.val_nn _) (h.base k)
    by_cases he : j=4
    · subst j
      match k with
      | 0 => exact h₀
      | 1 => exact h₀
      | 2 => exact h₀
      | _+3 => exact hz
    simpa only [row,if_neg he] using h₀
  intro j
  refine ⟨h.nonneg,h.late,h.child,?_,?_,h.count⟩
  · intro k
    by_cases hk : k=j
    · subst k
      by_cases he : j=4
      · subst j; exact hg
      simpa only [atSlot,Program.extend,if_pos rfl,if_true,if_neg he,row] using h.slope j
    simp only [atSlot,if_neg hk,show value 0 = 0 by norm_num [value,rat],zero_mul]
    exact pos k j
  intro k
  by_cases hk : k=j
  · subst k
    by_cases he : j=4
    · subst j; exact hG
    simpa only [atSlot,Program.extend,if_pos rfl,if_true,if_neg he,row] using h.base j
  simp only [atSlot,if_neg hk,show value 0 = 0 by norm_num [value,rat]]
  exact pos k j

structure Journey (m : Program) (k : ℕ) (P : ℕ → Prop) (e : Entry) (z : ℚ) : Prop where
  split : ∀ a, 3 < k → k < 9 → P a → (m.sheet.book a).l ≠ 0 →
    P (m.sheet.book a).l ∨ P (m.sheet.book a).r
  cap : ∀ p : Part, p.Holds m.sheet k P e → 9 ≤ k → e.G ≤ value ((m.sheet.window p).cap k)
  active : ∀ p : Part, p.Holds m.sheet k P e → m.vacant p k = false
  prices : ∀ (p : Part) (v y : ℕ), p.Holds m.sheet k P e →
    m.sheet.legal p k v y = true → Applies (m.bid p k v y) e z

variable {m : Program} {k i n : ℕ} {s : Script} {P : ℕ → Prop} {p : Part}

theorem Journey.high (h : Journey m k P e z) (hp : p.Holds m.sheet k P e) (hk : 9 ≤ k) :
    e.G ≤ value (m.sheet.top p k) := by
  unfold Sheet.top
  rcases le_total p.hi ((m.sheet.window p).cap k) with hl|hr
  · rw [min_eq_left hl]; exact hp.far hk
  rw [min_eq_right hr]; exact h.cap p hp hk

theorem Journey.branch {t : ℕ} (h : Journey m k P e z) (hp : p.Holds m.sheet k P e)
    (ok : t=1 ∨ 9 ≤ k ∨ 3 < k ∧ (m.sheet.book p.tag).l ≠ 0) :
    (m.sheet.child p k t false).Holds m.sheet k P e ∨ (m.sheet.child p k t true).Holds m.sheet k P e := by
  have ha := hp.order
  have hb := hp.stop
  have h₀ : p.i ≤ (p.i+p.j)/2 := by omega
  have h₁ : (p.i+p.j)/2 ≤ p.j := by omega
  by_cases ht : t = 1
  · subst t
    rcases le_total e.t (value (m.sheet.tick ((p.i+p.j)/2))) with hl|hr
    · exact Or.inl ⟨h₀,h₁.trans hb,hp.before,hl,hp.path,hp.near,hp.far⟩
    exact Or.inr ⟨h₁,hp.stop,hr,hp.after,hp.path,hp.near,hp.far⟩
  by_cases hk : k < 9
  · have hx : 3 < k ∧ (m.sheet.book p.tag).l ≠ 0 :=
      (ok.resolve_left ht).resolve_left (not_le.mpr hk)
    simp only [Sheet.child,if_neg ht,if_pos hk,Bool.true_eq_false,if_true,if_false]
    rcases h.split p.tag hx.1 hk hp.path hx.2 with hl|hr
    · exact Or.inl ⟨hp.order,hp.stop,hp.before,hp.after,hl,hp.near,hp.far⟩
    exact Or.inr ⟨hp.order,hp.stop,hp.before,hp.after,hr,hp.near,hp.far⟩
  simp only [Sheet.child,if_neg ht,if_neg hk,Bool.true_eq_false,if_true,if_false]
  rcases le_total e.G (value ((p.lo+m.sheet.top p k)/2)) with hl|hr
  · exact Or.inl ⟨hp.order,hp.stop,hp.before,hp.after,hp.path,hp.near,fun _ => hl⟩
  exact Or.inr ⟨hp.order,hp.stop,hp.before,hp.after,hp.path,fun _ => hr,h.high hp⟩

def Award (m : Program) (e : Entry) (z : ℚ) :=
  ∃ x : Quote, Applies x e z ∧ 10000000000000000 ≤ score x m.sheet.rate

theorem Journey.sound (h : Journey m s.kind P e z) (hp : p.Holds m.sheet s.kind P e)
    (hc : m.run s n p i = true) : Award m e z := by
  induction n generalizing p i with
  | zero => simp [Program.run] at hc
  | succ n ih =>
    rw [Program.run] at hc
    split at hc
    · simp only [Program.leaf,h.active p hp,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at hc
      exact ⟨_,h.prices p _ _ hp hc.1,hc.2⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases h.branch hp hc.1.1 with hl|hr
    · exact ih hl hc.1.2
    exact ih hr hc.2

theorem Checked.mem {l : List Script} (h : Checked m l)
    (hs : s ∈ l) : m.fits s = true := by
  induction h with
  | nil => simp at hs
  | step a _ ih =>
    rcases List.mem_cons.mp hs with h|h
    · subst s; exact a
    exact ih h

def Classified (c : Concert) (e : Entry) (z : ℚ) : Prop :=
  Applies (c.core.free c.stop) e z ∨
  ∃ s ∈ c.scripts, ∃ P : ℕ → Prop, Journey c.core s.kind P e z ∧
    (c.core.sheet.beginAt s).Holds c.core.sheet s.kind P e

theorem Certified.award {c : Concert} (h : Certified c) (he : Classified c e z) :
    Award c.core e z := by
  rcases he with u|⟨s,hs,P,hp,hq⟩
  · exact ⟨_,u,h.free⟩
  exact hp.sound hq (h.rows.mem hs)
end Iris71.Certificate.Corridor.Auction.Peak
end PackPeakJourney7114
