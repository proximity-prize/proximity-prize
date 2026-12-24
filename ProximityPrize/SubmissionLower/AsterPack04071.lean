-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.AsterPack03971

set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false

/- AsterCoastSum8From12To20WD71 -/
section
/-! Verified height intervals finance every required interpolation. -/
set_option maxHeartbeats 11000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

private theorem strip8_12_0 : Coverage 12 8 5404 2046 16000 60 15943013412838224 1572852 2806127 :=
  agree (xs:=[
    ⟨4849,73,2097314,20442574282620⟩,
    ⟨4875,69,2286158,21170616646650⟩,
    ⟨4907,67,2438777,21783484017154⟩,
    ⟨4943,66,2571778,22325451048526⟩,
    ⟨4973,65,2692585,22815431721694⟩,
    ⟨4999,64,2806126,23274947879764⟩]) pole8_12 (by decide +kernel)

private theorem strip8_12_6 : Coverage 12 8 5404 2046 16000 60 15943013412838224 2806127 3350181 :=
  agree (xs:=[
    ⟨5020,63,2909273,23694842684482⟩,
    ⟨5037,62,3004362,24080679880773⟩,
    ⟨5069,62,3095013,24452556434233⟩,
    ⟨5082,61,3183118,24808303534667⟩,
    ⟨5093,60,3268260,25151984068275⟩,
    ⟨5121,60,3350180,25487982131487⟩]) pole8_12 (by decide +kernel)

private theorem strip8_12_12 : Coverage 12 8 5404 2046 16000 60 15943013412838224 3350181 3569381 :=
  agree (xs:=[
    ⟨5148,60,3429175,25813941405131⟩,
    ⟨5172,60,3499392,26105151687836⟩,
    ⟨5193,60,3560832,26361080664540⟩,
    ⟨5197,60,3569380,26409946523787⟩]) pole8_12 (by decide +kernel)

theorem financing8_12 : Plan 12 8 :=
  assemble pole8_12 ((strip8_12_0.join strip8_12_6).join strip8_12_12)

private theorem strip8_13_0 : Coverage 13 8 5404 2074 16000 60 17131022985126772 1703923 2953150 :=
  agree (xs:=[
    ⟨4879,72,2201833,21413283200006⟩,
    ⟨4922,69,2407859,22259961880135⟩,
    ⟨4955,67,2566683,22923116653346⟩,
    ⟨4994,66,2709584,23524931429773⟩,
    ⟨5009,64,2835599,24050627521322⟩,
    ⟨5035,63,2953149,24544149261833⟩]) pole8_13 (by decide +kernel)

private theorem strip8_13_6 : Coverage 13 8 5404 2074 16000 60 17131022985126772 2953150 3551279 :=
  agree (xs:=[
    ⟨5075,63,3064692,25020524966763⟩,
    ⟨5096,62,3173580,25476829958183⟩,
    ⟨5113,61,3274467,25902316209774⟩,
    ⟨5127,60,3369883,26304029143396⟩,
    ⟨5159,60,3463507,26702042351876⟩,
    ⟨5189,60,3551278,27077464135831⟩]) pole8_13 (by decide +kernel)

private theorem strip8_13_12 : Coverage 13 8 5404 2074 16000 60 17131022985126772 3551279 3747850 :=
  agree (xs:=[
    ⟨5216,60,3630273,27417205984021⟩,
    ⟨5240,60,3700490,27720658797167⟩,
    ⟨5257,60,3747849,27937589177980⟩]) pole8_13 (by decide +kernel)

theorem financing8_13 : Plan 13 8 :=
  assemble pole8_13 ((strip8_13_0.join strip8_13_6).join strip8_13_12)

private theorem strip8_14_0 : Coverage 14 8 5404 2106 16000 60 18496062528906000 1834994 3130879 :=
  agree (xs:=[
    ⟨4937,72,2345426,22706834184912⟩,
    ⟨4963,68,2551389,23572409290449⟩,
    ⟨5012,67,2718209,24308946650398⟩,
    ⟨5036,65,2866913,24953252451581⟩,
    ⟨5070,64,3005102,25559931133837⟩,
    ⟨5098,63,3130878,26113324883310⟩]) pole8_14 (by decide +kernel)

private theorem strip8_14_6 : Coverage 14 8 5404 2106 16000 60 18496062528906000 3130879 3775783 :=
  agree (xs:=[
    ⟨5123,62,3252147,26645305729645⟩,
    ⟨5145,61,3368694,27155246420732⟩,
    ⟨5164,60,3480284,27643299435868⟩,
    ⟨5201,60,3588536,28124901368585⟩,
    ⟨5235,60,3688010,28571218187646⟩,
    ⟨5265,60,3775782,28967414513801⟩]) pole8_14 (by decide +kernel)

private theorem strip8_14_12 : Coverage 14 8 5404 2106 16000 60 18496062528906000 3775783 3926319 :=
  agree (xs:=[
    ⟨5291,60,3851850,29312566571870⟩,
    ⟨5312,60,3913291,29592534011441⟩,
    ⟨5317,60,3926318,29659348199595⟩]) pole8_14 (by decide +kernel)

theorem financing8_14 : Plan 14 8 :=
  assemble pole8_14 ((strip8_14_0.join strip8_14_6).join strip8_14_12)

private theorem strip8_15_0 : Coverage 15 8 5404 2140 16000 60 19987500013820770 1966065 3322217 :=
  agree (xs:=[
    ⟨4992,72,2481684,24075772361745⟩,
    ⟨5017,68,2692960,24998059663093⟩,
    ⟨5055,66,2875983,25827461979463⟩,
    ⟨5097,65,3033848,26555462125481⟩,
    ⟨5116,63,3183120,27229792759490⟩,
    ⟨5147,62,3322216,27867719591861⟩]) pole8_15 (by decide +kernel)

private theorem strip8_15_6 : Coverage 15 8 5404 2140 16000 60 19987500013820770 3322217 4006138 :=
  agree (xs:=[
    ⟨5194,62,3455360,28487324095976⟩,
    ⟨5219,61,3583819,29075333569731⟩,
    ⟨5241,60,3707713,29642648114575⟩,
    ⟨5280,60,3821816,30176267999719⟩,
    ⟨5314,60,3921291,30645068397482⟩,
    ⟨5343,60,4006137,31049994450778⟩]) pole8_15 (by decide +kernel)

private theorem strip8_15_12 : Coverage 15 8 5404 2140 16000 60 19987500013820770 4006138 4104788 :=
  agree (xs:=[
    ⟨5366,60,4073428,31372621663714⟩,
    ⟨5377,60,4104787,31527378471455⟩]) pole8_15 (by decide +kernel)

theorem financing8_15 : Plan 15 8 :=
  assemble pole8_15 ((strip8_15_0.join strip8_15_6).join strip8_15_12)

private theorem strip8_16_0 : Coverage 16 8 5404 2178 16000 60 21715467682804664 2097136 3516931 :=
  agree (xs:=[
    ⟨5043,72,2608163,25553317331610⟩,
    ⟨5071,68,2834531,26592285639788⟩,
    ⟨5093,65,3025018,27486715886854⟩,
    ⟨5140,64,3201332,28335512313006⟩,
    ⟨5180,63,3363637,29118608390002⟩,
    ⟨5215,62,3516930,29856651794886⟩]) pole8_16 (by decide +kernel)

private theorem strip8_16_6 : Coverage 16 8 5404 2178 16000 60 21715467682804664 3516931 4230641 :=
  agree (xs:=[
    ⟨5226,60,3665976,30561487380375⟩,
    ⟨5275,60,3809336,31260324992581⟩,
    ⟨5320,60,3940994,31908735570647⟩,
    ⟨5359,60,4055097,32474955197558⟩,
    ⟨5392,60,4151646,32957092763342⟩,
    ⟨5419,60,4230640,33353595588523⟩]) pole8_16 (by decide +kernel)

private theorem strip8_16_12 : Coverage 16 8 5404 2178 16000 60 21715467682804664 4230641 4283257 :=
  agree (xs:=[
    ⟨5437,60,4283256,33619016786864⟩]) pole8_16 (by decide +kernel)

theorem financing8_16 : Plan 16 8 :=
  assemble pole8_16 ((strip8_16_0.join strip8_16_6).join strip8_16_12)

private theorem strip8_17_0 : Coverage 17 8 5404 2218 16000 60 23614151884094964 2228207 3755003 :=
  agree (xs:=[
    ⟨5087,71,2755931,27239584508932⟩,
    ⟨5116,67,2996945,28412164337587⟩,
    ⟨5159,65,3205473,29456203007083⟩,
    ⟨5191,63,3396359,30410678188095⟩,
    ⟨5237,62,3581333,31344554282925⟩,
    ⟨5277,61,3755002,32223872446995⟩]) pole8_17 (by decide +kernel)

private theorem strip8_17_6 : Coverage 17 8 5404 2218 16000 60 23614151884094964 3755003 4461726 :=
  agree (xs:=[
    ⟨5313,60,3922662,33071897180405⟩,
    ⟨5366,60,4077726,33871520974999⟩,
    ⟨5411,60,4209383,34562033182320⟩,
    ⟨5448,60,4317635,35133777796499⟩,
    ⟨5477,60,4402481,35584358069677⟩,
    ⟨5498,60,4461725,35911964256652⟩]) pole8_17 (by decide +kernel)

theorem financing8_17 : Plan 17 8 :=
  assemble pole8_17 (strip8_17_0.join strip8_17_6)

private theorem strip8_18_0 : Coverage 18 8 5404 2262 16000 60 25784838209967772 2359278 4009658 :=
  agree (xs:=[
    ⟨5145,71,2901518,29141462896446⟩,
    ⟨5181,67,3169467,30512324562861⟩,
    ⟨5211,64,3400308,31715563077476⟩,
    ⟨5268,63,3613128,32854165996977⟩,
    ⟨5297,61,3814687,33916404320223⟩,
    ⟨5342,60,4009657,34955189727379⟩]) pole8_18 (by decide +kernel)

private theorem strip8_18_6 : Coverage 18 8 5404 2262 16000 60 25784838209967772 4009658 4640195 :=
  agree (xs:=[
    ⟨5404,60,4191052,35944531711522⟩,
    ⟨5458,60,4349041,36814834746340⟩,
    ⟨5502,60,4477772,37531618636291⟩,
    ⟨5536,60,4577247,38092334351086⟩,
    ⟨5558,60,4640194,38456743609798⟩]) pole8_18 (by decide +kernel)

theorem financing8_18 : Plan 18 8 :=
  assemble pole8_18 (strip8_18_0.join strip8_18_6)

private theorem strip8_19_0 : Coverage 19 8 5404 2310 16000 60 28301577939223250 2490349 4280973 :=
  agree (xs:=[
    ⟨5209,71,3061978,31347736483010⟩,
    ⟨5229,66,3347295,32868058252697⟩,
    ⟨5283,64,3600014,34283038120844⟩,
    ⟨5326,62,3837617,35608329043383⟩,
    ⟨5360,60,4064469,36874030698698⟩,
    ⟨5434,60,4280972,38116471375699⟩]) pole8_19 (by decide +kernel)

private theorem strip8_19_6 : Coverage 19 8 5404 2310 16000 60 28301577939223250 4280973 4818664 :=
  agree (xs:=[
    ⟨5498,60,4468218,39211185326531⟩,
    ⟨5550,60,4620356,40109024037300⟩,
    ⟨5591,60,4740310,40822079024732⟩,
    ⟨5618,60,4818663,41296045810616⟩]) pole8_19 (by decide +kernel)

theorem financing8_19 : Plan 19 8 :=
  assemble pole8_19 (strip8_19_0.join strip8_19_6)

private theorem strip8_20_0 : Coverage 20 8 5404 2360 16000 60 31070819269038704 2621420 4578620 :=
  agree (xs:=[
    ⟨5277,71,3232352,33809625567253⟩,
    ⟨5304,66,3549030,35595364375519⟩,
    ⟨5345,63,3831944,37248974496184⟩,
    ⟨5393,61,4095254,38809718611317⟩,
    ⟨5457,60,4350412,40339831420744⟩,
    ⟨5535,60,4578619,41743933277244⟩]) pole8_20 (by decide +kernel)

private theorem strip8_20_6 : Coverage 20 8 5404 2360 16000 60 31070819269038704 4578620 4997133 :=
  agree (xs:=[
    ⟨5598,60,4762939,42900266132562⟩,
    ⟨5646,60,4903374,43789433325798⟩,
    ⟨5679,60,4997132,44404361023061⟩]) pole8_20 (by decide +kernel)

theorem financing8_20 : Plan 20 8 :=
  assemble pole8_20 (strip8_20_0.join strip8_20_6)

end Aster71.Coast
end
end

/- AsterCoastPlans71 -/
section
/-! All terminal degree and index pairs admit a simultaneous pole interpolation plan. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

theorem plans (h : Tests.terminal b u) : Plan b u := by
  unfold Tests.terminal at h
  rcases h with ⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩
  · interval_cases b
    · exact financing5_13
    · exact financing5_14
    · exact financing5_15
    · exact financing5_16
    · exact financing5_17
  · interval_cases b
    · exact financing6_2
    · exact financing6_3
    · exact financing6_4
    · exact financing6_5
    · exact financing6_6
    · exact financing6_7
    · exact financing6_8
    · exact financing6_9
    · exact financing6_10
    · exact financing6_11
    · exact financing6_12
    · exact financing6_13
    · exact financing6_14
    · exact financing6_15
    · exact financing6_16
    · exact financing6_17
    · exact financing6_18
    · exact financing6_19
  · interval_cases b
    · exact financing7_3
    · exact financing7_4
    · exact financing7_5
    · exact financing7_6
    · exact financing7_7
    · exact financing7_8
    · exact financing7_9
    · exact financing7_10
    · exact financing7_11
    · exact financing7_12
    · exact financing7_13
    · exact financing7_14
    · exact financing7_15
    · exact financing7_16
    · exact financing7_17
    · exact financing7_18
    · exact financing7_19
    · exact financing7_20
  · interval_cases b
    · exact financing8_3
    · exact financing8_4
    · exact financing8_5
    · exact financing8_6
    · exact financing8_7
    · exact financing8_8
    · exact financing8_9
    · exact financing8_10
    · exact financing8_11
    · exact financing8_12
    · exact financing8_13
    · exact financing8_14
    · exact financing8_15
    · exact financing8_16
    · exact financing8_17
    · exact financing8_18
    · exact financing8_19
    · exact financing8_20

end Aster71.Coast
end
end

/- AsterGridStep71 -/
section
/-! A certificate for each interval of heights and a recursive finite covering test. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {δ L : ℕ}

def endTest (d L b u a w m e δ : ℕ) :=
  let n := Contact.limitAt d L m e
  decide (0<d ∧ w≤a ∧ w-u≤a-b ∧ d*(w-u)≤n-L ∧
    262144*δ+columnsFast (a-b) (w-u) d (n-L)+d*degFast a w < n*massFast a w)

theorem end_sound (h : endTest d L b u a w m e δ=true) : relaxed d L b u a w m e δ := by
  simp only [endTest,decide_eq_true_eq] at h
  obtain ⟨hd,ha,ht,hw,he⟩ := h
  unfold relaxed
  dsimp only
  rw [columns_fast hd ht hw,deg_fast ha,mass_fast ha]
  exact he

structure Step where
  total : ℕ
  width : ℕ
  depth : ℕ
  step : ℕ
  high : ℕ
  toll : ℕ

def Step.passes (d b u n i : ℕ) (x : Step) :=
  let a := x.total
  let w := x.width
  let m := x.depth
  let e := x.step
  let j := x.high
  let δ := x.toll
  decide (d≤178469 ∧ e*(j+178469-d)+j ≤ m*178469 ∧ Tests.Below b u (a+b) (w+u) n) &&
    endTest d i b u a w m e δ && endTest d j b u a w m e δ && meterTest b u a w m e δ

def usable (d b u n L : ℕ) :=
  ∃ a w m e δ,Contact.Meter b u a w m e δ ∧ Contact.Gain d L b u a w m e δ ∧
    Tests.Below b u (a+b) (w+u) n

theorem Step.sound {x : Step} (h : x.passes d b u n i=true) (hi : i≤L) (hl : L≤x.high) :
    usable d b u n L := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hd,he,hb⟩,h₁⟩,h₂⟩,hm⟩ := h
  exact ⟨_,_,_,_,_,meter_sound hm,interpolate (end_sound h₁) (end_sound h₂) ⟨hd,he⟩ hi hl,hb⟩

def schedule (d b u n : ℕ) : ℕ → List Step → Bool
  | i,[] => decide ((b+u)*178469 < i)
  | i,x::xs => x.passes d b u n i && schedule d b u n (x.high+1) xs

theorem schedule_sound {xs : List Step} (h : schedule d b u n i xs=true)
    (hi : i≤L) (hl : L≤(b+u)*178469) : usable d b u n L := by
  induction xs generalizing i with
  | nil =>
    rw [schedule,decide_eq_true_eq] at h
    omega
  | cons x xs ih =>
    rw [schedule,Bool.and_eq_true] at h
    by_cases hx : L≤x.high
    · exact x.sound h.1 hi hx
    exact ih h.2 (by omega)

def gridTest (d b u n : ℕ) (xs : List Step) :=
  decide (Tests.Below b u (180+b) (75+u) n) && schedule d b u n (d*b) xs

theorem grid_sound {xs : List Step} (h : gridTest d b u n xs=true) :
    Contact.GridCertificate d b u n := by
  rw [gridTest,Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1,fun _ hi hl => schedule_sound h.2 hi hl⟩

end Aster71.Biv
end
end

/- AsterGridFar3From14To16WD71 -/
section
/-! Closed checks of the height intervals for index 3 and degrees 14 through 16. -/
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

theorem far3_14 : Contact.GridCertificate 131951 14 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨3777,2436,4076,109,2084876,10300671015017⟩,
    ⟨3777,2520,4062,94,2431787,12287480608006⟩,
    ⟨3777,2660,4064,81,2860717,15619457402892⟩,
    ⟨3777,2072,4154,81,3033973,9414164363537⟩]) (by decide +kernel)

theorem far3_15 : Contact.GridCertificate 131951 15 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨3777,2520,4052,98,2299395,11863709431472⟩,
    ⟨3777,2520,4057,85,2697042,13280478748473⟩,
    ⟨3777,2660,4062,73,3190303,17010891031732⟩,
    ⟨3777,1792,3719,51,3212442,7157667621855⟩]) (by decide +kernel)

theorem far3_16 : Contact.GridCertificate 131951 16 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨3777,2520,4040,91,2465779,12487174667469⟩,
    ⟨3777,2520,4052,79,2903133,14061483242572⟩,
    ⟨3777,2436,4163,74,3390911,14686875042040⟩]) (by decide +kernel)

end Aster71.Biv
end
end

/- AsterGridFar3From17To27WD71 -/
section
/-! Closed checks of the height intervals for index 3 and degrees 17 through 27. -/
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

theorem far3_17 : Contact.GridCertificate 131951 17 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨3777,2520,4030,85,2629732,13115399398505⟩,
    ⟨3777,2520,4049,74,3102967,14827913292311⟩,
    ⟨3777,2436,4258,75,3569380,15388656827937⟩]) (by decide +kernel)

theorem far3_18 : Contact.GridCertificate 131951 18 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨3777,2520,4025,80,2792981,13743028263080⟩,
    ⟨3777,2660,4053,70,3301370,17625607862687⟩,
    ⟨3777,2436,4289,73,3747849,16047138095055⟩]) (by decide +kernel)

theorem far3_19 : Contact.GridCertificate 131951 19 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨3777,2520,4027,76,2953883,14362335659608⟩,
    ⟨3777,2520,4049,66,3501221,16342963535598⟩,
    ⟨3777,2072,4306,70,3926318,11609109759353⟩]) (by decide +kernel)

theorem far3_20 : Contact.GridCertificate 131951 20 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨3777,2520,4023,72,3117337,14991990736715⟩,
    ⟨3777,2660,4039,62,3708965,19409763083480⟩,
    ⟨3777,2072,4304,67,4104787,12026943863117⟩]) (by decide +kernel)

theorem far3_21 : Contact.GridCertificate 131951 21 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨3777,2520,4029,69,3276901,15605200752559⟩,
    ⟨3777,2660,4038,59,3904587,20260307130300⟩,
    ⟨3777,2072,4296,64,4283256,12440879008192⟩]) (by decide +kernel)

theorem far3_22 : Contact.GridCertificate 131951 22 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨3777,2520,4014,65,3446845,16261357087292⟩,
    ⟨3777,2660,4055,57,4105778,21112210553244⟩,
    ⟨3777,2072,4255,60,4461725,12831828753813⟩]) (by decide +kernel)

theorem far3_23 : Contact.GridCertificate 131951 23 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨3777,2520,4027,63,3600829,16851021400522⟩,
    ⟨3777,2660,4043,54,4303359,21984461394749⟩,
    ⟨3777,2072,4234,57,4640194,13241237798506⟩]) (by decide +kernel)

theorem far3_24 : Contact.GridCertificate 131951 24 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨3777,2520,4020,60,3768888,17497627496246⟩,
    ⟨3777,2660,4051,52,4507220,22850790474011⟩,
    ⟨3777,2072,4263,56,4818663,13679241257475⟩]) (by decide +kernel)

theorem far3_25 : Contact.GridCertificate 131951 25 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨3777,2520,4027,58,3928481,18106932362973⟩,
    ⟨3777,2660,4053,50,4704885,23695287660706⟩,
    ⟨3777,1792,4309,55,4997132,10110308975970⟩]) (by decide +kernel)

theorem far3_26 : Contact.GridCertificate 131951 26 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨3777,2660,4011,55,4096449,21300410022468⟩,
    ⟨3777,2660,4054,48,4915999,24589489793924⟩,
    ⟨3777,1792,4275,52,5175601,10401478508719⟩]) (by decide +kernel)

theorem far3_27 : Contact.GridCertificate 131951 27 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨3777,2660,4011,53,4259275,22013668436055⟩,
    ⟨3777,2660,4049,46,5121325,25460985029760⟩,
    ⟨3777,1792,4296,51,5354070,10702231106528⟩]) (by decide +kernel)

end Aster71.Biv
end
end

end
