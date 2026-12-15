import ProximityPrize.SubmissionLower.Solve12Rates
import ProximityPrize.SubmissionLower.Solve12Profile

/-!
The head charge is tabulated only on the possible products. A binary
split is checked whenever both summands and the sum are possible.
The individual geometric numerator comparison is in Solve12Head.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
namespace Koala6979.Solve12
noncomputable section

open Join03
open K1_13 (Shape InBox)
open Part41 (residual clip bank)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Proof07 (dot)
open Proof07.Retained (vFull vDiv)
open Proof08 (PrefixCase)

def price3:ℕ → ℕ
  | 1 => 13
  | 2 => 327922629487350
  | 3 => 540827143512246
  | 4 => 753503994374743
  | 5 => 966180920044411
  | 6 => 1178857962600283
  | 7 => 1391535173472288
  | 8 => 1604212613441253
  | 9 => 1816890352638898
  | 10 => 2029568470547844
  | 11 => 2242247056001605
  | 12 => 2454926207184592
  | 13 => 2667606031632112
  | 14 => 2880286646230369
  | 15 => 3092968177216463
  | 16 => 3305650760178390
  | 17 => 3518334540055044
  | 18 => 3731019671136212
  | 19 => 3943706317062581
  | 20 => 4156394650825731
  | 21 => 4369084854768140
  | 22 => 4581777120583183
  | 23 => 4794471649315130
  | 24 => 5007168651359147
  | 25 => 5219868346461297
  | 26 => 5432570963718540
  | 27 => 5645276741578732
  | 28 => 5857985927840624
  | 29 => 6070698779653864
  | 30 => 6283415563518996
  | 31 => 6496136555287463
  | 32 => 6708862040161600
  | 33 => 6921592312694641
  | 34 => 7134327676790715
  | 35 => 7347068445704849
  | 36 => 7559814942042964
  | _ => 0

def price4:ℕ → ℕ
  | 2 => 1179903354096750
  | 3 => 2301011706061608
  | 4 => 3110062695142363
  | 5 => 3918886053788857
  | 6 => 4727709529321555
  | 7 => 5536533173170387
  | 8 => 6345357046116177
  | 9 => 7154181218290650
  | 10 => 7963005769176422
  | 11 => 8771830787607009
  | 12 => 9580656371766822
  | 13 => 10389482629191168
  | 14 => 11198309676766251
  | 15 => 12007137640729172
  | 16 => 12815966656667926
  | 17 => 13624796869521405
  | 18 => 14433628433579400
  | 19 => 15242461512482595
  | 20 => 16051296279222571
  | 21 => 16860132916141807
  | 22 => 17668971614933676
  | 23 => 18477812576642449
  | 24 => 19286656011663292
  | 25 => 20095502139742269
  | 26 => 20904351189976338
  | 27 => 21713203400813356
  | 28 => 22522059020052074
  | 29 => 23330918304842141
  | 30 => 24139781521684100
  | 31 => 24948648946429392
  | 32 => 25757520864280355
  | 33 => 26566397569790223
  | 34 => 27375279366863123
  | _ => 0

def price5:ℕ → ℕ
  | 2 => 1802944960887784
  | 3 => 5750113730602997
  | 4 => 8038621761617045
  | 5 => 10015072462475128
  | 6 => 11991295574977983
  | 7 => 13967518855796972
  | 8 => 15943742365712920
  | 9 => 17919966174857549
  | 10 => 19896190362713479
  | 11 => 21872415018114223
  | 12 => 23848640239244193
  | 13 => 25824866133638697
  | 14 => 27801092818183938
  | 15 => 29777320419117015
  | 16 => 31753549072025927
  | 17 => 33729778921849564
  | 18 => 35706010122877716
  | 19 => 37682242838751068
  | 20 => 39658477242461201
  | 21 => 41634713516350594
  | 22 => 43610951852112621
  | 23 => 45587192450791551
  | 24 => 47563435522782552
  | 25 => 49539681287831686
  | 26 => 51515929975035913
  | 27 => 53492181822843088
  | 28 => 55468437079051963
  | 29 => 57444696000812187
  | 30 => 59420958854624303
  | 31 => 61397225916339753
  | 32 => 63373497471160874
  | _ => 0

def price6:ℕ → ℕ
  | 2 => 1911923938359968
  | 3 => 10224513909704747
  | 4 => 16305760368145181
  | 5 => 20531306849813699
  | 6 => 24444796043405286
  | 7 => 28358057700071574
  | 8 => 32271319585834822
  | 9 => 36184581770826751
  | 10 => 40097844334529980
  | 11 => 44011107365778024
  | 12 => 47924370962755294
  | 13 => 51837635232997098
  | 14 => 55750900293389638
  | 15 => 59664166270170016
  | 16 => 63577433298926227
  | 17 => 67490701524597164
  | 18 => 71403971101472616
  | 19 => 75317242193193267
  | 20 => 79230514972750701
  | 21 => 83143789622487394
  | 22 => 87057066334096720
  | 23 => 90970345308622950
  | 24 => 94883626756461250
  | 25 => 98796910897357684
  | 26 => 102710197960409211
  | 27 => 106623488184063686
  | 28 => 110536781816119861
  | 29 => 114450079113727384
  | _ => 0

def price7:ℕ → ℕ
  | 3 => 13426533524745260
  | 4 => 26357454700782902
  | 5 => 34896439785940222
  | 6 => 41579724936404661
  | 7 => 47950952850222098
  | 8 => 54321953287895062
  | 9 => 60692954024796708
  | 10 => 67063955140409654
  | 11 => 73434956723567415
  | 12 => 79805958872454402
  | 13 => 86176961694605922
  | 14 => 92547965306908179
  | 15 => 98918969835598273
  | 16 => 105289975416264201
  | 17 => 111660982193844854
  | 18 => 118031990322630023
  | 19 => 124402999966260392
  | 20 => 130774011297727542
  | 21 => 137145024499373951
  | 22 => 143516039762892994
  | 23 => 149887057289328941
  | 24 => 156258077289076958
  | 25 => 162629099981883109
  | 26 => 169000125596844352
  | _ => 0

def price8:ℕ → ℕ
  | 3 => 14344225269791667
  | 4 => 35900812807282176
  | 5 => 52126610988615735
  | 6 => 63763433850349118
  | 7 => 73544556828819549
  | 8 => 83013622631423803
  | 9 => 92482461028015308
  | 10 => 101951299803318112
  | 11 => 111420139046165732
  | 12 => 120888978854742577
  | 13 => 130357819336583956
  | 14 => 139826660608576072
  | 15 => 149295502796956024
  | 16 => 158764346037311811
  | 17 => 168233190474582323
  | 18 => 177702036263057350
  | 19 => 187170883566377577
  | 20 => 196639732557534586
  | 21 => 206108583418870854
  | 22 => 215577436342079756
  | 23 => 225046291528205561
  | _ => 0

def price9:ℕ → ℕ
  | 3 => 14414670790447523
  | 4 => 42360545542582642
  | 5 => 69849862110419618
  | 6 => 89847796753474564
  | 7 => 105256756128359264
  | 8 => 118810015680761838
  | 9 => 132051218127429958
  | 10 => 145292193247567946
  | 11 => 158533168835250749
  | 12 => 171774144988662778
  | 13 => 185015121815339341
  | 14 => 198256099432166640
  | 15 => 211497077965381777
  | 16 => 224738057550572747
  | 17 => 237979038332678443
  | 18 => 251220020465988654
  | _ => 0

def price10:ℕ → ℕ
  | 4 => 45404199739470010
  | 5 => 85265365087688302
  | 6 => 117432355650556062
  | 7 => 141910925069272833
  | 8 => 161800519280600185
  | 9 => 179834413739577132
  | 10 => 197556251172302244
  | 11 => 215277861367330739
  | 12 => 232999472128088460
  | _ => 0

def price (b j:ℕ):=match j with
  | 3 => price3 b
  | 4 => price4 b
  | 5 => price5 b
  | 6 => price6 b
  | 7 => price7 b
  | 8 => price8 b
  | 9 => price9 b
  | 10 => price10 b
  | 11 => 251220020465988654
  | _ => 0


/-- Small bounded tests shared by the split and price comparisons. -/
def every (f:ℕ → Bool) (n:ℕ):Bool:=
  Nat.rec (motive:=fun _ => Bool) (f 0) (fun i h => h && f (i+1)) n

theorem every_spec {f:ℕ → Bool} {n i:ℕ} (h:every f n = true)
    (hi:i ≤ n):f i = true:=by
  induction n with
  | zero =>
    rw [show i = 0 by omega]
    exact h
  | succ n ih =>
    change (every f n && f (n+1)) = true at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hi with he | hl
    · rw [he]
      exact h.2
    exact ih h.1 (Nat.le_of_lt_succ hl)

def joinTest (j k:ℕ):=
  every (fun b => every (fun a =>
    decide (j ≤ 3*b → k ≤ 3*a → b+a ≤ lastB (j+k) →
      price b j + price a k ≤ price (b+a) (j+k))) (lastB (j+k))) (lastB (j+k))

private theorem join_ok {j k:ℕ} (hj:3 ≤ j) (hk:3 ≤ k) (h:j+k ≤ 11) :
    joinTest j k = true:=by
  have hj' :j ≤ 8:=by omega
  have hk' :k ≤ 8:=by omega
  interval_cases j <;> interval_cases k <;> decide +kernel

theorem price_merge {b j a k:ℕ} (h₁:State b j) (h₂:State a k)
    (h₃:State (b+a) (j+k)):price b j + price a k ≤ price (b+a) (j+k):=by
  rcases h₁ with ⟨rfl,rfl⟩ | ⟨hj,_,hji,_⟩
  · simp only [show price 0 0 = 0 by rfl,zero_add,le_refl]
  rcases h₂ with ⟨rfl,rfl⟩ | ⟨hk,_,hki,_⟩
  · simp only [show price 0 0 = 0 by rfl,add_zero,le_refl]
  obtain ⟨_,hjk,_,hba⟩:=Or.resolve_left h₃ (by omega)
  have h:=join_ok hj hk hjk
  unfold joinTest at h
  have hinner:=every_spec (n:=lastB (j+k)) (i:=b) h (by omega)
  have check:=every_spec (n:=lastB (j+k)) (i:=a) hinner (by omega)
  have hc:j ≤ 3*b → k ≤ 3*a → b+a ≤ lastB (j+k) →
      price b j + price a k ≤ price (b+a) (j+k):=of_decide_eq_true check
  exact hc hji hki hba

theorem merge {w:Word} (H:Head w) (x y u v:ℕ)
    (hx:H.state x y) (hu:H.state u v) (ht:H.state (x+u) (y+v)) :
    price x y + price u v ≤ price (x+u) (y+v):=
  price_merge (subproduct hx) (subproduct hu) (subproduct ht)

def fullCost:=dot (raiseIndex vFull 315) (clip bank) / (1920*315*495)
def dividedCost (b j:ℕ):=
  dot (raiseIndex vDiv 300) (clip (residual ⟨b,j,1⟩ 484)) / (1920*300*484)

def LeftOver (b j:ℕ):=Part27.combinedBudget - price b j

def EndState (b j:ℕ):Prop:=
  (b = 23 ∧ j = 8) ∨ (b = 18 ∧ j = 9) ∨
    (b = 11 ∧ j = 10) ∨ (b = 12 ∧ j = 10) ∨ (b = 4 ∧ j = 11)

def Route (b j cap:ℕ):Prop:=
  fullCost ≤ cap ∨
  (2 ≤ b ∧ 4 ≤ j ∧ dividedCost b j ≤ cap) ∨
  (3 ≤ j ∧ ∃ n l,PrefixCase b j n l ∧ l ≤ cap) ∨
  (3 ≤ j ∧ EndState b j)

def Settled (b j:ℕ):Prop:=
  price b j ≤ Part27.combinedBudget ∧ Route b j (LeftOver b j)

private theorem quick (b j:ℕ)
    (h:price b j + fullCost ≤ Part27.combinedBudget ∨
      (2 ≤ b ∧ 4 ≤ j ∧ price b j + dividedCost b j ≤ Part27.combinedBudget)) :
    Settled b j:=by
  unfold Settled LeftOver Route
  rcases h with h | ⟨hb,hj,h⟩
  · exact ⟨by omega,Or.inl (by omega)⟩
  exact ⟨by omega,Or.inr (Or.inl ⟨hb,hj,by omega⟩)⟩

private theorem crossed {b j n l:ℕ} (t:PrefixCase b j n l)
    (h:3 ≤ j ∧ price b j + l ≤ Part27.combinedBudget):Settled b j:=by
  unfold Settled LeftOver Route
  exact ⟨by omega,Or.inr (Or.inr (Or.inl ⟨h.1,n,l,t,by omega⟩))⟩

private theorem exhausted (b j:ℕ)
    (h:price b j ≤ Part27.combinedBudget ∧ 3 ≤ j ∧ EndState b j):Settled b j:=
  ⟨h.1,Or.inr (Or.inr (Or.inr h.2))⟩

private theorem bill3 {b:ℕ} (h₁:3 ≤ 3*b) (h₂:b ≤ lastB 3) :
    Settled b 3:=by
  have lo:1 ≤ b:=by omega
  have hi:b ≤ 36:=h₂
  interval_cases b <;> exact quick _ _ (by decide)

private theorem bill4 {b:ℕ} (h₁:4 ≤ 3*b) (h₂:b ≤ lastB 4) :
    Settled b 4:=by
  have lo:2 ≤ b:=by omega
  have hi:b ≤ 34:=h₂
  interval_cases b <;> exact quick _ _ (by decide)

private theorem bill5 {b:ℕ} (h₁:5 ≤ 3*b) (h₂:b ≤ lastB 5) :
    Settled b 5:=by
  have lo:2 ≤ b:=by omega
  have hi:b ≤ 32:=h₂
  interval_cases b <;> exact quick _ _ (by decide)

private theorem bill6 {b:ℕ} (h₁:6 ≤ 3*b) (h₂:b ≤ lastB 6) :
    Settled b 6:=by
  have lo:2 ≤ b:=by omega
  have hi:b ≤ 29:=h₂
  by_cases small:b ≤ 23
  · clear hi h₂
    interval_cases b <;> exact quick _ _ (by decide)
  have high:24 ≤ b:=by omega
  clear lo h₁ h₂ small
  interval_cases b
  · exact crossed PrefixCase.row01 (by decide)
  · exact crossed PrefixCase.row02 (by decide)
  · exact crossed PrefixCase.row03 (by decide)
  · exact crossed PrefixCase.row04 (by decide)
  · exact crossed PrefixCase.row05 (by decide)
  · exact crossed PrefixCase.row06 (by decide)

private theorem bill7 {b:ℕ} (h₁:7 ≤ 3*b) (h₂:b ≤ lastB 7) :
    Settled b 7:=by
  have lo:3 ≤ b:=by omega
  have hi:b ≤ 26:=h₂
  by_cases small:b ≤ 13
  · clear hi h₂
    interval_cases b <;> exact quick _ _ (by decide)
  have high:14 ≤ b:=by omega
  clear lo h₁ h₂ small
  interval_cases b
  · exact crossed PrefixCase.row07 (by decide)
  · exact crossed PrefixCase.row08 (by decide)
  · exact crossed PrefixCase.row09 (by decide)
  · exact crossed PrefixCase.row10 (by decide)
  · exact crossed PrefixCase.row11 (by decide)
  · exact crossed PrefixCase.row12 (by decide)
  · exact crossed PrefixCase.row13 (by decide)
  · exact crossed PrefixCase.row14 (by decide)
  · exact crossed PrefixCase.row15 (by decide)
  · exact crossed PrefixCase.row16 (by decide)
  · exact crossed PrefixCase.row17 (by decide)
  · exact crossed PrefixCase.row18 (by decide)
  · exact crossed PrefixCase.row19 (by decide)

private theorem bill8 {b:ℕ} (h₁:8 ≤ 3*b) (h₂:b ≤ lastB 8) :
    Settled b 8:=by
  have lo:3 ≤ b:=by omega
  have hi:b ≤ 23:=h₂
  by_cases small:b ≤ 8
  · clear hi h₂
    interval_cases b <;> exact quick _ _ (by decide)
  have high:9 ≤ b:=by omega
  clear lo h₁ h₂ small
  interval_cases b
  · exact crossed PrefixCase.row20 (by decide)
  · exact crossed PrefixCase.row21 (by decide)
  · exact crossed PrefixCase.row22 (by decide)
  · exact crossed PrefixCase.row23 (by decide)
  · exact crossed PrefixCase.row24 (by decide)
  · exact crossed PrefixCase.row25 (by decide)
  · exact crossed PrefixCase.row26 (by decide)
  · exact crossed PrefixCase.row27 (by decide)
  · exact crossed PrefixCase.row28 (by decide)
  · exact crossed PrefixCase.row29 (by decide)
  · exact crossed PrefixCase.row30 (by decide)
  · exact crossed PrefixCase.row31 (by decide)
  · exact crossed PrefixCase.row32 (by decide)
  · exact crossed PrefixCase.row33 (by decide)
  · exact exhausted _ _ (by unfold EndState; decide)

private theorem bill9 {b:ℕ} (h₁:9 ≤ 3*b) (h₂:b ≤ lastB 9) :
    Settled b 9:=by
  have lo:3 ≤ b:=by omega
  have hi:b ≤ 18:=h₂
  by_cases small:b ≤ 6
  · clear hi h₂
    interval_cases b <;> exact quick _ _ (by decide)
  have high:7 ≤ b:=by omega
  clear lo h₁ h₂ small
  interval_cases b
  · exact crossed PrefixCase.row34 (by decide)
  · exact crossed PrefixCase.row35 (by decide)
  · exact crossed PrefixCase.row36 (by decide)
  · exact crossed PrefixCase.row37 (by decide)
  · exact crossed PrefixCase.row38 (by decide)
  · exact crossed PrefixCase.row39 (by decide)
  · exact crossed PrefixCase.row40 (by decide)
  · exact crossed PrefixCase.row41 (by decide)
  · exact crossed PrefixCase.row42 (by decide)
  · exact crossed PrefixCase.row43 (by decide)
  · exact crossed PrefixCase.row44 (by decide)
  · exact exhausted _ _ (by unfold EndState; decide)

private theorem bill10 {b:ℕ} (h₁:10 ≤ 3*b) (h₂:b ≤ lastB 10) :
    Settled b 10:=by
  have lo:4 ≤ b:=by omega
  have hi:b ≤ 12:=h₂
  by_cases small:b ≤ 5
  · clear hi h₂
    interval_cases b <;> exact quick _ _ (by decide)
  have high:6 ≤ b:=by omega
  clear lo h₁ h₂ small
  interval_cases b
  · exact crossed PrefixCase.row45 (by decide)
  · exact crossed PrefixCase.row46 (by decide)
  · exact crossed PrefixCase.row47 (by decide)
  · exact crossed PrefixCase.row48 (by decide)
  · exact crossed PrefixCase.row49 (by decide)
  · exact exhausted _ _ (by unfold EndState; decide)
  · exact exhausted _ _ (by unfold EndState; decide)

theorem ledger {b j:ℕ} (hs:State b j):Settled b j:=by
  rcases hs with ⟨rfl,rfl⟩ | ⟨h₁,h₂,h₃,h₄⟩
  · exact quick 0 0 (by decide)
  interval_cases j
  · exact bill3 h₃ h₄
  · exact bill4 h₃ h₄
  · exact bill5 h₃ h₄
  · exact bill6 h₃ h₄
  · exact bill7 h₃ h₄
  · exact bill8 h₃ h₄
  · exact bill9 h₃ h₄
  · exact bill10 h₃ h₄
  · have hb:b ≤ 4:=h₄
    rw [show b = 4 by omega]
    exact exhausted _ _ (by unfold EndState; decide)

theorem head_fee {w:Word} (H:Head w) :
    price (shape4 H.product).b (shape4 H.product).j ≤ Part27.combinedBudget:=
  (ledger (head_state H)).1

theorem head_route {w:Word} (H:Head w) :
    Route (shape4 H.product).b (shape4 H.product).j
      (Part27.combinedBudget - price (shape4 H.product).b (shape4 H.product).j):=
  (ledger (head_state H)).2

theorem peak:price 18 9 = 251220020465988654 ∧ fullCost = 237271315068342530:=
  ⟨rfl,rfl⟩

end
end Koala6979.Solve12
