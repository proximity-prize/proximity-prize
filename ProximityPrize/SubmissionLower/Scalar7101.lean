import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import ProximityPrize.SubmissionLower.FS16FastScalar37
import ProximityPrize.SubmissionLower.Query7108
set_option Elab.async false

/- Scalar7101 -/
set_option linter.all false
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.



set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
open FS16Aster71

section

noncomputable section
namespace FS16Scalar7109.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def OnLine (p q a b c : ℕ) := (p+q)*b=p*a+q*c
def BelowLine (p q a b c : ℕ) := (p+q)*b≤p*a+q*c

theorem weights (hl : a≤b) (hh : b≤c) : ∃ p q,0<p+q ∧ OnLine p q a b c := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hh
  by_cases hz : 0<t+s
  · exact ⟨t,s,hz,by unfold OnLine;ring⟩
  exact ⟨1,0,by decide,by unfold OnLine;simp;omega⟩

theorem OnLine.below (h : OnLine p q a b c) : BelowLine p q a b c := h.le

theorem OnLine.fixed (p q u : ℕ) : OnLine p q u u u := Nat.add_mul _ _ _

theorem OnLine.add (h : OnLine p q a b c) (k : OnLine p q i j l) :
    OnLine p q (a+i) (b+j) (c+l) := by
  unfold OnLine at *
  rw [Nat.mul_add,h,k]
  ring

theorem OnLine.scale (h : OnLine p q a b c) (v : ℕ) :
    OnLine p q (v*a) (v*b) (v*c) := by
  unfold OnLine at *
  rw [mul_left_comm,h]
  ring

theorem OnLine.sub (h : OnLine p q a b c) (k : OnLine p q i j l)
    (ha : i≤a) (hb : j≤b) (hc : l≤c) :
    OnLine p q (a-i) (b-j) (c-l) := by
  unfold OnLine at *
  have hp := Nat.mul_le_mul_left p ha
  have hq := Nat.mul_le_mul_left q hc
  rw [Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
  omega

theorem OnLine.cut (h : OnLine p q a b c) (k : OnLine p q i j l) :
    BelowLine p q (a-i) (b-j) (c-l) := by
  unfold BelowLine
  rw [Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
  omega

theorem BelowLine.add (h : BelowLine p q a b c) (k : BelowLine p q i j l) :
    BelowLine p q (a+i) (b+j) (c+l) := by
  unfold BelowLine at *
  rw [Nat.mul_add,Nat.mul_add p,Nat.mul_add q]
  omega

theorem BelowLine.strict (h : BelowLine p q a b c) (k : OnLine p q i j l)
    (hp : 0<p+q) (ha : a < i) (hc : c < l) : b < j := by
  have h₁ := Nat.mul_le_mul_left p ha
  have h₂ := Nat.mul_le_mul_left q hc
  rw [Nat.mul_succ] at h₁ h₂
  refine Nat.lt_of_mul_lt_mul_left (show (p+q)*b < (p+q)*j from ?_)
  unfold OnLine at k
  unfold BelowLine at h
  omega

end FS16Scalar7109.Biv
end
end

section

noncomputable section
namespace FS16Scalar7109.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {L D P Q : ℕ}

theorem OnLine.right (h : OnLine p q a b c) (d : ℕ) :
    OnLine p q (a*d) (b*d) (c*d) := by simpa only [mul_comm d] using h.scale d

theorem OnLine.columns (h : OnLine p q i j l) (a w d : ℕ) :
    BelowLine p q (Contact.columns a w w d i) (Contact.columns a w w d j)
      (Contact.columns a w w d l) := by
  simp only [Contact.columns,BelowLine,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _ => h.cut (OnLine.fixed p q (d*x.degree))

def allowed (d L m e : ℕ) :=
  d≤178315 ∧ e*(L+178315-d)+L≤m*178315

theorem allowed.mono (h : allowed d L m e) (hi : i≤L) : allowed d i m e := by
  exact ⟨h.1,(Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (Nat.add_le_add_right hi _) _)) hi).trans h.2⟩

theorem allowed.fee (h : allowed d L m e) : e*(L+178315-d)≤m*178315 :=
  (Nat.le_add_right _ _).trans h.2

theorem allowed.limit (h : allowed d L m e) : L≤Contact.limitAt d L m e := by
  have := h.2
  unfold Contact.limitAt
  omega

theorem OnLine.limits (h : OnLine p q i j l) (g : OnLine p q a b c)
    (hi : allowed a i m e) (hj : allowed b j m e) (hl : allowed c l m e) :
    OnLine p q (Contact.limitAt a i m e) (Contact.limitAt b j m e) (Contact.limitAt c l m e) := by
  have he := (h.add (OnLine.fixed p q 178315)).sub g (hi.1.trans (Nat.le_add_left _ _))
    (hj.1.trans (Nat.le_add_left _ _)) (hl.1.trans (Nat.le_add_left _ _))
  exact (OnLine.fixed p q _).sub (he.scale e) hi.fee hj.fee hl.fee

def relaxed (d L b u a w m e δ : ℕ) :=
  let n := Contact.limitAt d L m e
  262144*δ+Contact.columns (a-b) (w-u) (w-u) d (n-L)+d*degBox a w < n*sizeBox a w

theorem relaxed.sound {δ : ℕ} (h : relaxed d L b u a w m e δ) :
    Contact.Gain d L b u a w m e δ :=
  Nat.lt_of_add_lt_add_right (lt_of_lt_of_le h (linear_lower a w d _))

theorem interpolate {δ : ℕ} (h₁ : relaxed d i b u a w m e δ)
    (h₂ : relaxed d l b u a w m e δ) (h₃ : allowed d l m e) (hi : i≤j) (hl : j≤l) :
    Contact.Gain d j b u a w m e δ := by
  obtain ⟨p,q,hp,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hb := h₃.mono hl
  have hx := hg.limits (OnLine.fixed p q d) ha hb h₃
  have he := hx.sub hg ha.limit hb.limit h₃.limit
  have hr := (((OnLine.fixed p q (262144*δ)).below.add
    (he.columns (a-b) (w-u) d)).add (OnLine.fixed p q (d*degBox a w)).below)
  exact relaxed.sound (hr.strict (hx.right _) hp h₁ h₂)

end FS16Scalar7109.Biv
end
end

section

noncomputable section
namespace FS16Scalar7109.Biv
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
  decide (d≤178315 ∧ e*(j+178315-d)+j ≤ m*178315 ∧ Tests.Below b u (a+b) (w+u) n) &&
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
  | i,[] => decide ((b+u)*178315 < i)
  | i,x::xs => x.passes d b u n i && schedule d b u n (x.high+1) xs

theorem schedule_sound {xs : List Step} (h : schedule d b u n i xs=true)
    (hi : i≤L) (hl : L≤(b+u)*178315) : usable d b u n L := by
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
  decide (Tests.Below b u (97+b) (39+u) n) && schedule d b u n (d*b) xs

theorem grid_sound {xs : List Step} (h : gridTest d b u n xs=true) :
    Contact.GridCertificate d b u n := by
  rw [gridTest,Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1,fun _ hi hl => schedule_sound h.2 hi hl⟩

end FS16Scalar7109.Biv
end
end

namespace FS16Scalar7109.Biv
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal11 {j : ℕ} (hi : 1490001 ≤ j) (hl : j ≤ 2674725) :
    usable 131071 11 4 7000000000000000 j :=
  schedule_sound (xs:=[
    ⟨9462,4438,9153,247,1545000,181219739220949⟩,
    ⟨9785,4739,9606,261,1606875,226990466327085⟩,
    ⟨9153,4681,9052,237,1699687,201936090568062⟩,
    ⟨7004,3981,7150,191,1838905,90605467919508⟩,
    ⟨5844,3632,6144,157,2047732,57567398022843⟩,
    ⟨6031,4040,6458,153,2360972,83317259787870⟩,
    ⟨6775,4930,7567,169,2674860,177348436857497⟩]) (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal5 : Contact.GridCertificate 131071 5 5 7000000000000000 :=
  grid_sound (xs:=[
    ⟨8409,3049,7113,188,835354,59271223179540⟩,
    ⟨8825,3236,7524,193,920783,75328573331952⟩,
    ⟨11936,4260,10224,251,992863,245486333483958⟩,
    ⟨9514,3545,8267,208,1053680,109815490735390⟩,
    ⟨10903,4048,9473,228,1104993,191122510642772⟩,
    ⟨10071,3997,8901,223,1162719,161265677695233⟩,
    ⟨5070,1941,4488,109,1211424,9818125007498⟩,
    ⟨8632,3258,7615,176,1252518,81304269452845⟩,
    ⟨10379,4420,9372,233,1298748,218618594792340⟩,
    ⟨10681,4508,9708,239,1350756,245179984722695⟩,
    ⟨10288,4364,9440,232,1409265,217382553969771⟩,
    ⟨10336,4376,9471,222,1475087,224983993332981⟩,
    ⟨10607,4436,9806,227,1549136,249255265513427⟩,
    ⟨6257,2902,5869,137,1632440,38084728255748⟩,
    ⟨8825,4023,8380,193,1726157,150061220383128⟩,
    ⟨8789,5198,7781,128,1783240,256614180920771⟩]) (by decide +kernel)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal6 : Contact.GridCertificate 131071 6 5 7000000000000000 :=
  grid_sound (xs:=[
    ⟨7775,2890,6700,173,966425,47521428282200⟩,
    ⟨9786,3650,8504,214,1051854,123174294870610⟩,
    ⟨7269,2767,6349,155,1123934,39833402662211⟩,
    ⟨8935,3529,7917,197,1184751,99791525623004⟩,
    ⟨7659,2967,6815,166,1236064,52809699246116⟩,
    ⟨6001,2352,5347,126,1293790,20696610989085⟩,
    ⟨8186,3485,7453,184,1358731,86243740429141⟩,
    ⟨9337,3889,8545,207,1413524,142503996237746⟩,
    ⟨9101,3768,8311,192,1475165,129378970925827⟩,
    ⟨9302,3927,8604,200,1544510,150108580557798⟩,
    ⟨7679,3344,7131,161,1622522,75906529125961⟩,
    ⟨6981,3152,6599,151,1710285,57338162412901⟩,
    ⟨7798,3862,7496,172,1809018,111209988278895⟩,
    ⟨5577,2974,5522,129,1957117,35376730262628⟩,
    ⟨5709,3848,4744,48,1961564,63193034249184⟩]) (by decide +kernel)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal12 : Contact.GridCertificate 131071 12 4 7000000000000000 :=
  grid_sound (xs:=[
    ⟨9039,4360,8927,228,1752851,171972013160676⟩,
    ⟨6760,3856,6885,173,1955351,82169366683118⟩,
    ⟨6665,4229,7061,170,2259101,107665803617832⟩,
    ⟨6097,4279,6723,148,2714726,106823496665850⟩,
    ⟨5635,4113,5288,70,2853184,89074873170927⟩]) (by decide +kernel)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal7 : Contact.GridCertificate 131071 7 5 7000000000000000 :=
  grid_sound (xs:=[
    ⟨7127,2702,6248,157,1097496,36430510922956⟩,
    ⟨5939,2310,5247,129,1182925,18893510950520⟩,
    ⟨6116,2396,5467,134,1255005,22097078631297⟩,
    ⟨6144,2456,5507,131,1315822,23828402497321⟩,
    ⟨7527,2956,6797,159,1384240,53007051292240⟩,
    ⟨7706,3159,7009,161,1461210,64865139917002⟩,
    ⟨6676,2847,6164,144,1526153,40404915211469⟩,
    ⟨7275,3164,6810,160,1599213,60716204073801⟩,
    ⟨7664,3363,7184,162,1681405,77950119829772⟩,
    ⟨7244,3359,6939,160,1773871,71713907971709⟩,
    ⟨7450,3425,7117,156,1851889,80637047918968⟩,
    ⟨6108,3229,6049,140,1968916,50348008241349⟩,
    ⟨6059,3700,6175,143,2139888,69016579317573⟩]) (by decide +kernel)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal2 : Contact.GridCertificate 131071 2 5 7000000000000000 :=
  grid_sound (xs:=[
    ⟨8583,2983,6927,200,502141,52732195344527⟩,
    ⟨8548,2939,6963,187,616047,52736302682816⟩,
    ⟨8954,3189,7407,203,688128,69575847357624⟩,
    ⟨10514,3765,8739,230,748945,136411597869410⟩,
    ⟨10959,3958,9191,242,800258,166723384624132⟩,
    ⟨12828,4585,10819,281,843552,312113210637505⟩,
    ⟨11780,4356,9970,255,880080,239261410654384⟩,
    ⟨12129,4507,10333,264,921174,275257326688865⟩,
    ⟨11910,4547,10251,266,967404,273598430814094⟩,
    ⟨11389,4332,9858,254,1006410,230482840615733⟩,
    ⟨10741,4221,9388,247,1039320,196350606736599⟩,
    ⟨12025,4686,10473,262,1076343,307139355381931⟩,
    ⟨12060,4970,10650,276,1117993,350836799704260⟩,
    ⟨9498,3941,8442,219,1153135,138516084467784⟩,
    ⟨9064,3394,7984,192,1192669,95472934918697⟩,
    ⟨8367,3381,6960,116,1248268,80869694917858⟩]) (by decide +kernel)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal3 : Contact.GridCertificate 131071 3 5 7000000000000000 :=
  grid_sound (xs:=[
    ⟨7386,2592,6075,169,633212,30911735958209⟩,
    ⟨7963,2813,6614,179,718641,43426598366340⟩,
    ⟨12756,4491,10652,275,790721,291098916790559⟩,
    ⟨11619,4112,9797,252,851538,206807400907347⟩,
    ⟨12347,4619,10497,270,902851,297348812565334⟩,
    ⟨11976,4631,10292,270,946145,284474757874918⟩,
    ⟨12162,4590,10496,269,994850,294101399461190⟩,
    ⟨8641,3352,7531,196,1035944,80120713999855⟩,
    ⟨10994,4085,9509,230,1070616,195653366814085⟩,
    ⟨8981,3614,7892,201,1109622,102789693931668⟩,
    ⟨8826,3681,7847,204,1153503,104292661743076⟩,
    ⟨5430,2122,4815,119,1202868,13390818040237⟩,
    ⟨6708,2539,5905,137,1234106,29636842134408⟩,
    ⟨10399,3955,9220,214,1280963,175275046854652⟩,
    ⟨11921,5023,10809,267,1333676,376666033124836⟩,
    ⟨11241,4863,10307,258,1378151,318710506284477⟩,
    ⟨6132,2682,5103,74,1426592,29021963270549⟩]) (by decide +kernel)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal4 : Contact.GridCertificate 131071 4 5 7000000000000000 :=
  grid_sound (xs:=[
    ⟨8077,2919,6780,185,764283,48899288852166⟩,
    ⟨8473,3042,7153,186,849712,60013118235741⟩,
    ⟨6128,2181,5177,128,903772,16441438891392⟩,
    ⟨8627,3153,7378,185,964589,69315706857202⟩,
    ⟨9616,3638,8326,213,1015902,116353324017308⟩,
    ⟨10038,3841,8698,215,1059196,143204878885002⟩,
    ⟨9234,3641,8088,203,1107901,110398252355552⟩,
    ⟨11296,4476,9966,250,1148995,253367788014739⟩,
    ⟨6972,2646,6152,149,1195225,34331913439456⟩,
    ⟨6795,2579,5982,139,1234231,31358537320626⟩,
    ⟨11609,4398,10285,238,1278112,270097052386306⟩,
    ⟨10844,4831,9903,253,1327477,287377292321471⟩,
    ⟨10065,4294,9209,228,1383012,199531591483990⟩,
    ⟨10525,4596,9647,231,1445488,254761873490651⟩,
    ⟨9059,3852,8355,196,1515773,135551242594213⟩,
    ⟨8134,3593,7623,182,1582502,97247114242427⟩,
    ⟨8852,5053,7208,75,1604916,229708301828462⟩]) (by decide +kernel)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal11_u3 : Contact.GridCertificate 131071 11 3 7000000000000000 :=
  grid_sound (xs:=[
    ⟨7859,4459,7974,252,1517717,115336545656627⟩,
    ⟨11966,7271,12526,396,1631622,760725631567604⟩,
    ⟨7093,4573,7540,224,1802479,114576162316463⟩,
    ⟨22973,15703,25206,704,2058764,15818492846099511⟩,
    ⟨7571,5665,8574,215,2443191,259677992170257⟩,
    ⟨16597,12346,14232,142,2496536,5934681051786446⟩]) (by decide +kernel)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal12_u3 : Contact.GridCertificate 131071 12 3 7000000000000000 :=
  grid_sound (xs:=[
    ⟨7835,4885,8296,243,1812851,159506201942944⟩,
    ⟨6836,4746,7631,209,2172851,134666804547024⟩,
    ⟨7941,6070,9324,228,2674860,358205715005699⟩]) (by decide +kernel)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal13_u3 : Contact.GridCertificate 131071 13 3 7000000000000000 :=
  grid_sound (xs:=[
    ⟨7002,4469,7583,218,1943922,113365976672098⟩,
    ⟨22880,15835,25433,653,2303922,17530923397184569⟩,
    ⟨15123,11570,17739,408,2843922,4962048945503533⟩,
    ⟨5851,4379,4942,39,2853184,104002534943498⟩]) (by decide +kernel)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal14_u3 : Contact.GridCertificate 131071 14 3 7000000000000000 :=
  grid_sound (xs:=[
    ⟨6060,3894,6551,176,2074993,67685743526137⟩,
    ⟨7230,5038,8005,193,2434993,185284411144267⟩,
    ⟨18801,14329,21895,476,2974993,12183508671728993⟩,
    ⟨11781,8816,10238,91,3031508,1800313276408432⟩]) (by decide +kernel)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal15_u3 : Contact.GridCertificate 131071 15 3 7000000000000000 :=
  grid_sound (xs:=[
    ⟨11690,7659,12626,319,2206064,1024457400795512⟩,
    ⟨17719,12451,19961,473,2566064,7138864892951590⟩,
    ⟨7986,6050,9237,190,3106064,405457143845723⟩,
    ⟨20326,15210,18912,217,3209832,16786101506687293⟩]) (by decide +kernel)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal16_u3 : Contact.GridCertificate 131071 16 3 7000000000000000 :=
  grid_sound (xs:=[
    ⟨11461,7569,12358,294,2337135,1007235108449586⟩,
    ⟨17087,11999,19167,429,2697135,6409181842412409⟩,
    ⟨8568,6529,10044,203,3237135,566790763695710⟩,
    ⟨17790,13396,20097,364,3388156,10532849946168725⟩]) (by decide +kernel)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem terminal13 : Contact.GridCertificate 131071 13 4 7000000000000000 :=
  grid_sound (xs:=[
    ⟨6890,3726,7121,184,1943922,80034844416757⟩,
    ⟨6163,3891,6552,156,2303922,79150094052177⟩,
    ⟨5898,4149,6604,143,2843922,97998386895989⟩,
    ⟨4326,3187,4776,92,3031508,33358685621998⟩]) (by decide +kernel)
end FS16Scalar7109.Biv

section
noncomputable section
namespace FS16Scalar7109.Biv
open FS16Aster71.Bevel FS16Aster71.Bevel.Flat Finset
open scoped Classical
variable {a b d e i j l m n p q u w y L δ r x : ℕ}

theorem OnLine.volume_hi (h : OnLine p q i j l) (a w r d : ℕ) :
    BelowLine p q (volume a w w w r d i) (volume a w w w r d j) (volume a w w w r d l) := by
  simp only [volume,BelowLine,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun t _ => h.cut (OnLine.fixed p q (d*t.degree))

theorem OnLine.volume_eq (h : OnLine p q i j l) (r : ℕ)
    (hi : d*a ≤ i) (hj : d*a ≤ j) (hl : d*a ≤ l) :
    OnLine p q (volume a w w w r d i) (volume a w w w r d j) (volume a w w w r d l) := by
  simp only [volume,OnLine,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have hd := Nat.mul_le_mul_left d (tile.mp ht).1
  exact h.sub (OnLine.fixed p q _) (hd.trans hi) (hd.trans hj) (hd.trans hl)

def entryFee (d L b u a w y r m e δ : ℕ) :=
  volumeTest b u a w y r d (Contact.limitAt d L m e) L δ

def interval (b u d r n i l a w y m e δ : ℕ) :=
  decide ((d≤178315 ∧ e*(l+178315-d)+l≤m*178315) ∧ d*a≤Contact.limitAt d l m e ∧ Tests.Below b u (a+b) (w+u) n) &&
  meter b u a w y r m e δ &&
  entryFee d i b u a w y r m e δ && entryFee d l b u a w y r m e δ

def canCut (b u d r n j : ℕ) := ∃ a w y m e δ, meter b u a w y r m e δ=true ∧
    advantage b u a w y r d (Contact.limitAt d j m e) j δ ∧ Tests.Below b u (a+b) (w+u) n

theorem interval_sound (h : interval b u d r n i l a w y m e δ=true)
    (hi : i≤j) (hl : j≤l) : canCut b u d r n j := by
  simp only [interval,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₃,hd,hb⟩,hm⟩,h₁⟩,h₂⟩ := h
  change allowed d l m e at h₃
  refine ⟨_,_,_,_,_,_,hm,?_,hb⟩
  obtain ⟨p,q,hp,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hj := h₃.mono hl
  have hx := hg.limits (OnLine.fixed p q d) ha hj h₃
  have he := hx.sub hg ha.limit hj.limit h₃.limit
  have ht {k : ℕ} (hk : k≤l) : d*a≤Contact.limitAt d k m e :=
    hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.add_le_add_right hk _) _)) _)
  have hr := (OnLine.fixed p q (262144*δ)).below.add
    (he.volume_hi (a-b) (w-u) (a+w-y-r) d)
  exact hr.strict (hx.volume_eq (w:=w) (a+w-y) (ht (hi.trans hl)) (ht hl) hd) hp
    (volume_sound h₁) (volume_sound h₂)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem slope11_low (hr : 11 ≤ r) (hr' : r ≤ 15) (hi : 1441781 ≤ j) (hl : j ≤ 1490000) :
    canCut 11 4 131071 r 7000000000000000 j := by
  interval_cases r
  · exact interval_sound (i:=1441781) (l:=1490000) (a:=7387) (w:=3514) (y:=1174)
      (m:=7103) (e:=194) (δ:=67925265214533) (by decide +kernel) hi hl
  · exact interval_sound (i:=1441781) (l:=1490000) (a:=7813) (w:=3717) (y:=1331)
      (m:=7511) (e:=205) (δ:=85031195803806) (by decide +kernel) hi hl
  · exact interval_sound (i:=1441781) (l:=1490000) (a:=7246) (w:=3385) (y:=1217)
      (m:=6948) (e:=188) (δ:=60605784821695) (by decide +kernel) hi hl
  · exact interval_sound (i:=1441781) (l:=1490000) (a:=7621) (w:=3558) (y:=1533)
      (m:=7301) (e:=197) (δ:=74054101281751) (by decide +kernel) hi hl
  · exact interval_sound (i:=1441781) (l:=1490000) (a:=7863) (w:=3670) (y:=1833)
      (m:=7524) (e:=202) (δ:=83954732673243) (by decide +kernel) hi hl

variable {zCap P G U f : ℕ}
theorem OnLine.pairHi (h : OnLine p q i j l) (a w zCap P r d : ℕ) :
    BelowLine p q (volume a w zCap P r d i) (volume a w zCap P r d j) (volume a w zCap P r d l) := by
  simp only [volume,BelowLine,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun t _ => h.cut (OnLine.fixed p q (d*t.degree))

theorem OnLine.pairEq (h : OnLine p q i j l) (zCap P r : ℕ)
    (hi : d*a ≤ i) (hj : d*a ≤ j) (hl : d*a ≤ l) :
    OnLine p q (volume a w zCap P r d i) (volume a w zCap P r d j) (volume a w zCap P r d l) := by
  simp only [volume,OnLine,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have hd := Nat.mul_le_mul_left d (tile.mp ht).1
  exact h.sub (OnLine.fixed p q _) (hd.trans hi) (hd.trans hj) (hd.trans hl)


variable {B : ℕ}
variable {rare : Bool}

def pairTest (B : ℕ) (rare : Bool) (G r i l a w zCap P y m e δ f U : ℕ) :=
  decide ((131071≤178315 ∧ e*(l+178315-131071)+l≤m*178315) ∧
    131071*a≤Contact.limitAt 131071 l m e ∧ 131071*B ≤ i ∧ Tests.Below B 4 (a+B) (w+4) 7000000000000000) &&
  Four.ticket B rare a w zCap P y G r m e U f l δ &&
  Four.volumeTest B a w zCap P y G r (Contact.limitAt 131071 i m e) i (Four.tariff B rare f i δ) &&
  Four.volumeTest B a w zCap P y G r (Contact.limitAt 131071 l m e) l (Four.tariff B rare f l δ)

def canPair (B : ℕ) (rare : Bool) (G r j : ℕ) := ∃ a w zCap P y m e U f δ,
    Four.ticket B rare a w zCap P y G r m e U f j δ=true ∧
    Four.advantage B a w zCap P y G r (Contact.limitAt 131071 j m e) j (Four.tariff B rare f j δ) ∧
    Tests.Below B 4 (a+B) (w+4) 7000000000000000

theorem pair_sound (h : pairTest B rare G r i l a w zCap P y m e δ f U=true)
    (hi : i≤j) (hl : j≤l) : canPair B rare G r j := by
  simp only [pairTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₃,hd,h₀,hb⟩,hm⟩,h₁⟩,h₂⟩ := h
  change allowed 131071 l m e at h₃
  refine ⟨a,w,zCap,P,y,m,e,U,f,δ,?_,?_,hb⟩
  · exact hm
  obtain ⟨p,q,hp,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hj := h₃.mono hl
  have hx := hg.limits (OnLine.fixed p q 131071) ha hj h₃
  have he := hx.sub hg ha.limit hj.limit h₃.limit
  have ht {k : ℕ} (hk : k≤l) : 131071*a≤Contact.limitAt 131071 k m e :=
    hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.add_le_add_right hk _) _)) _)
  have hs := hg.sub (OnLine.fixed p q (131071*B)) h₀ (h₀.trans hi) (h₀.trans (hi.trans hl))
  have hr := ((OnLine.fixed p q δ).add (hs.scale (Four.rate B rare*f))).below.add
    (he.pairHi (a-B) (w-4) (zCap-1) (P-r) (a+w-y-G) 131071)
  exact hr.strict (hx.pairEq (w:=w) zCap P (a+w-y) (ht (hi.trans hl)) (ht hl) hd) hp
    (Four.volume_sound h₁) (Four.volume_sound h₂)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_5_1_5_1 (hi : 655355 ≤ j) (hl : j ≤ 1460000) :
    canPair 5 true 5 1 j := by
  exact pair_sound (i:=655355) (l:=1460000) (a:=25367) (w:=11520) (zCap:=3170) (P:=5390)
      (y:=4227) (m:=19800) (e:=126) (δ:=1614354840061747693312) (f:=2973729086794) (U:=8714667049482066)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_5_1_5_2 (hi : 655355 ≤ j) (hl : j ≤ 1460000) :
    canPair 5 true 5 2 j := by
  exact pair_sound (i:=655355) (l:=1460000) (a:=25943) (w:=11399) (zCap:=3301) (P:=4599)
      (y:=4245) (m:=20046) (e:=102) (δ:=1653100024824807393280) (f:=3002740938800) (U:=8887408490584595)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_5_1_6_1 (hi : 655355 ≤ j) (hl : j ≤ 1460000) :
    canPair 5 true 6 1 j := by
  exact pair_sound (i:=655355) (l:=1460000) (a:=25367) (w:=11520) (zCap:=3170) (P:=5390)
      (y:=4227) (m:=19800) (e:=126) (δ:=1615954778728782546048) (f:=2970415947403) (U:=8717922162067058)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_5_1_6_2 (hi : 655355 ≤ j) (hl : j ≤ 1460000) :
    canPair 5 true 6 2 j := by
  exact pair_sound (i:=655355) (l:=1460000) (a:=25943) (w:=11399) (zCap:=3301) (P:=4599)
      (y:=4245) (m:=20046) (e:=102) (δ:=1654596675126761136512) (f:=3000019418905) (U:=8890778180167483)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_5_1_7_1 (hi : 655355 ≤ j) (hl : j ≤ 1460000) :
    canPair 5 true 7 1 j := by
  exact pair_sound (i:=655355) (l:=1460000) (a:=25367) (w:=11520) (zCap:=3170) (P:=5390)
      (y:=4227) (m:=19800) (e:=126) (δ:=1617560742381085710080) (f:=2967100455210) (U:=8721198235540190)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_5_1_7_2 (hi : 655355 ≤ j) (hl : j ≤ 1460000) :
    canPair 5 true 7 2 j := by
  exact pair_sound (i:=655355) (l:=1460000) (a:=25943) (w:=11399) (zCap:=3301) (P:=4599)
      (y:=4245) (m:=20046) (e:=102) (δ:=1656093757034592763776) (f:=2997295974541) (U:=8894147861809631)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_5_1_8_1 (hi : 655355 ≤ j) (hl : j ≤ 1460000) :
    canPair 5 true 8 1 j := by
  exact pair_sound (i:=655355) (l:=1460000) (a:=25367) (w:=11520) (zCap:=3170) (P:=5390)
      (y:=4227) (m:=19800) (e:=126) (δ:=1619248886332490327168) (f:=2963782609099) (U:=8724785778409525)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_5_1_8_2 (hi : 655355 ≤ j) (hl : j ≤ 1460000) :
    canPair 5 true 8 2 j := by
  exact pair_sound (i:=655355) (l:=1460000) (a:=25943) (w:=11399) (zCap:=3301) (P:=4599)
      (y:=4245) (m:=20046) (e:=102) (δ:=1657592106280976136960) (f:=2994570604802) (U:=8897520722799334)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_5_1_9_1 (hi : 655355 ≤ j) (hl : j ≤ 1460000) :
    canPair 5 true 9 1 j := by
  exact pair_sound (i:=655355) (l:=1460000) (a:=25367) (w:=11520) (zCap:=3170) (P:=5390)
      (y:=4227) (m:=19800) (e:=126) (δ:=1620938434996653140864) (f:=2960462407957) (U:=8728376655309910)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_5_1_9_2 (hi : 655355 ≤ j) (hl : j ≤ 1460000) :
    canPair 5 true 9 2 j := by
  exact pair_sound (i:=655355) (l:=1460000) (a:=25943) (w:=11399) (zCap:=3301) (P:=4599)
      (y:=4245) (m:=20046) (e:=102) (δ:=1659090887540230509696) (f:=2991843308779) (U:=8900893575840572)
      (by decide +kernel) hi hl

theorem group_5_1 (hs : 5 ≤ G ∧ G ≤ 9) (hr : r=1 ∨ r=2)
    (hi : 655355 ≤ j) (hl : j ≤ 1460000) : canPair 5 true G r j := by
  have hg : G=5 ∨ G=6 ∨ G=7 ∨ G=8 ∨ G=9 := by omega
  rcases hg with rfl|rfl|rfl|rfl|rfl <;> rcases hr with rfl|rfl
  · exact pass_5_1_5_1 hi hl
  · exact pass_5_1_5_2 hi hl
  · exact pass_5_1_6_1 hi hl
  · exact pass_5_1_6_2 hi hl
  · exact pass_5_1_7_1 hi hl
  · exact pass_5_1_7_2 hi hl
  · exact pass_5_1_8_1 hi hl
  · exact pass_5_1_8_2 hi hl
  · exact pass_5_1_9_1 hi hl
  · exact pass_5_1_9_2 hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem remainder5 (hi : 1460001 ≤ j) (hl : j ≤ 1604835) :
    usable 131071 5 4 7000000000000000 j :=
  schedule_sound (xs:=[
    ⟨11963,7082,11957,362,1525000,738701357588946⟩,
    ⟨5631,3443,5570,157,1604916,39805554351951⟩]) (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_6_1_6_1 (hi : 786426 ≤ j) (hl : j ≤ 1460000) :
    canPair 6 true 6 1 j := by
  exact pair_sound (i:=786426) (l:=1460000) (a:=20661) (w:=9383) (zCap:=2582) (P:=4390)
      (y:=3443) (m:=16127) (e:=103) (δ:=756881491835780939776) (f:=1297971565824) (U:=4040505966050872)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_6_1_6_2 (hi : 786426 ≤ j) (hl : j ≤ 1460000) :
    canPair 6 true 6 2 j := by
  exact pair_sound (i:=786426) (l:=1460000) (a:=21171) (w:=9302) (zCap:=2694) (P:=3753)
      (y:=3464) (m:=16359) (e:=83) (δ:=780401293438890508096) (f:=1324433218445) (U:=4153737750710199)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_6_1_7_1 (hi : 786426 ≤ j) (hl : j ≤ 1460000) :
    canPair 6 true 7 1 j := by
  exact pair_sound (i:=786426) (l:=1460000) (a:=20661) (w:=9383) (zCap:=2582) (P:=4390)
      (y:=3443) (m:=16127) (e:=103) (δ:=757573772851776259648) (f:=1296505753705) (U:=4041844452017252)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_6_1_7_2 (hi : 786426 ≤ j) (hl : j ≤ 1460000) :
    canPair 6 true 7 2 j := by
  exact pair_sound (i:=786426) (l:=1460000) (a:=21171) (w:=9302) (zCap:=2694) (P:=3753)
      (y:=3464) (m:=16359) (e:=83) (δ:=781023554039770557184) (f:=1323227487852) (U:=4155040209315025)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_6_1_8_1 (hi : 786426 ≤ j) (hl : j ≤ 1460000) :
    canPair 6 true 8 1 j := by
  exact pair_sound (i:=786426) (l:=1460000) (a:=20661) (w:=9383) (zCap:=2582) (P:=4390)
      (y:=3443) (m:=16127) (e:=103) (δ:=758266768914969513344) (f:=1295038663446) (U:=4043184530060123)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_6_1_8_2 (hi : 786426 ≤ j) (hl : j ≤ 1460000) :
    canPair 6 true 8 2 j := by
  exact pair_sound (i:=786426) (l:=1460000) (a:=21171) (w:=9302) (zCap:=2694) (P:=3753)
      (y:=3464) (m:=16359) (e:=83) (δ:=781646467391683825280) (f:=1322020712282) (U:=4156344229517869)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_6_1_9_1 (hi : 786426 ≤ j) (hl : j ≤ 1460000) :
    canPair 6 true 9 1 j := by
  exact pair_sound (i:=786426) (l:=1460000) (a:=20661) (w:=9383) (zCap:=2582) (P:=4390)
      (y:=3443) (m:=16127) (e:=103) (δ:=758960034770657353856) (f:=1293570294306) (U:=4044524501009216)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_6_1_9_2 (hi : 786426 ≤ j) (hl : j ≤ 1460000) :
    canPair 6 true 9 2 j := by
  exact pair_sound (i:=786426) (l:=1460000) (a:=21171) (w:=9302) (zCap:=2694) (P:=3753)
      (y:=3464) (m:=16359) (e:=83) (δ:=782269579996266015296) (f:=1320812891129) (U:=4157648080821337)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_6_1_10_1 (hi : 786426 ≤ j) (hl : j ≤ 1460000) :
    canPair 6 true 10 1 j := by
  exact pair_sound (i:=786426) (l:=1460000) (a:=20661) (w:=9383) (zCap:=2582) (P:=4390)
      (y:=3443) (m:=16127) (e:=103) (δ:=759654016375231902080) (f:=1292100645542) (U:=4045866065393014)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_6_1_10_2 (hi : 786426 ≤ j) (hl : j ≤ 1460000) :
    canPair 6 true 10 2 j := by
  exact pair_sound (i:=786426) (l:=1460000) (a:=21171) (w:=9302) (zCap:=2694) (P:=3753)
      (y:=3464) (m:=16359) (e:=83) (δ:=782908944347450421184) (f:=1319604023791) (U:=4159012998095273)
      (by decide +kernel) hi hl

theorem group_6_1 (hs : 6 ≤ G ∧ G ≤ 10) (hr : r=1 ∨ r=2)
    (hi : 786426 ≤ j) (hl : j ≤ 1460000) : canPair 6 true G r j := by
  have hg : G=6 ∨ G=7 ∨ G=8 ∨ G=9 ∨ G=10 := by omega
  rcases hg with rfl|rfl|rfl|rfl|rfl <;> rcases hr with rfl|rfl
  · exact pass_6_1_6_1 hi hl
  · exact pass_6_1_6_2 hi hl
  · exact pass_6_1_7_1 hi hl
  · exact pass_6_1_7_2 hi hl
  · exact pass_6_1_8_1 hi hl
  · exact pass_6_1_8_2 hi hl
  · exact pass_6_1_9_1 hi hl
  · exact pass_6_1_9_2 hi hl
  · exact pass_6_1_10_1 hi hl
  · exact pass_6_1_10_2 hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem remainder6 (hi : 1460001 ≤ j) (hl : j ≤ 1783150) :
    usable 131071 6 4 7000000000000000 j :=
  schedule_sound (xs:=[
    ⟨14000,7323,13705,394,1508750,1069553319376803⟩,
    ⟨13365,7768,13458,401,1581875,1136612513929119⟩,
    ⟨6403,4011,6497,186,1664140,72631136188910⟩,
    ⟨16315,10559,17049,492,1783240,3429686943206639⟩]) (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_7_1_7_1 (hi : 917497 ≤ j) (hl : j ≤ 1460000) :
    canPair 7 true 7 1 j := by
  exact pair_sound (i:=917497) (l:=1460000) (a:=17427) (w:=7915) (zCap:=2178) (P:=3703)
      (y:=2904) (m:=13603) (e:=87) (δ:=406407882257092541184) (f:=651920845377) (U:=2148341360856720)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_7_1_7_2 (hi : 917497 ≤ j) (hl : j ≤ 1460000) :
    canPair 7 true 7 2 j := by
  exact pair_sound (i:=917497) (l:=1460000) (a:=17882) (w:=7857) (zCap:=2275) (P:=3170)
      (y:=2926) (m:=13818) (e:=70) (δ:=421111921467616811008) (f:=670343413128) (U:=2221332160660783)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_7_1_8_1 (hi : 917497 ≤ j) (hl : j ≤ 1460000) :
    canPair 7 true 8 1 j := by
  exact pair_sound (i:=917497) (l:=1460000) (a:=17427) (w:=7915) (zCap:=2178) (P:=3703)
      (y:=2904) (m:=13603) (e:=87) (δ:=406732960918226702848) (f:=651176797334) (U:=2148898909332970)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_7_1_8_2 (hi : 917497 ≤ j) (hl : j ≤ 1460000) :
    canPair 7 true 8 2 j := by
  exact pair_sound (i:=917497) (l:=1460000) (a:=17882) (w:=7857) (zCap:=2275) (P:=3170)
      (y:=2926) (m:=13818) (e:=70) (δ:=421423862584660888832) (f:=669729347415) (U:=2221958828434283)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_7_1_9_1 (hi : 917497 ≤ j) (hl : j ≤ 1460000) :
    canPair 7 true 9 1 j := by
  exact pair_sound (i:=917497) (l:=1460000) (a:=17427) (w:=7915) (zCap:=2178) (P:=3703)
      (y:=2904) (m:=13603) (e:=87) (δ:=407058442533366591488) (f:=650431979984) (U:=2149457289258080)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_7_1_9_2 (hi : 917497 ≤ j) (hl : j ≤ 1460000) :
    canPair 7 true 9 2 j := by
  exact pair_sound (i:=917497) (l:=1460000) (a:=17882) (w:=7857) (zCap:=2275) (P:=3170)
      (y:=2926) (m:=13818) (e:=70) (δ:=421736192175807941376) (f:=669114651569) (U:=2222586400086927)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_7_1_10_1 (hi : 917497 ≤ j) (hl : j ≤ 1460000) :
    canPair 7 true 10 1 j := by
  exact pair_sound (i:=917497) (l:=1460000) (a:=17427) (w:=7915) (zCap:=2178) (P:=3703)
      (y:=2904) (m:=13603) (e:=87) (δ:=407384059699225718528) (f:=649686392797) (U:=2150015480083286)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_7_1_10_2 (hi : 917497 ≤ j) (hl : j ≤ 1460000) :
    canPair 7 true 10 2 j := by
  exact pair_sound (i:=917497) (l:=1460000) (a:=17882) (w:=7857) (zCap:=2275) (P:=3170)
      (y:=2926) (m:=13818) (e:=70) (δ:=422048636697573672704) (f:=668499325157) (U:=2223213831735935)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_7_1_11_1 (hi : 917497 ≤ j) (hl : j ≤ 1460000) :
    canPair 7 true 11 1 j := by
  exact pair_sound (i:=917497) (l:=1460000) (a:=17427) (w:=7915) (zCap:=2178) (P:=3703)
      (y:=2904) (m:=13603) (e:=87) (δ:=407710080282301753600) (f:=648940035243) (U:=2150574503152006)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_7_1_11_2 (hi : 917497 ≤ j) (hl : j ≤ 1460000) :
    canPair 7 true 11 2 j := by
  exact pair_sound (i:=917497) (l:=1460000) (a:=17882) (w:=7857) (zCap:=2275) (P:=3170)
      (y:=2926) (m:=13818) (e:=70) (δ:=422361470131405547264) (f:=667883367749) (U:=2223842168143139)
      (by decide +kernel) hi hl

theorem group_7_1 (hs : 7 ≤ G ∧ G ≤ 11) (hr : r=1 ∨ r=2)
    (hi : 917497 ≤ j) (hl : j ≤ 1460000) : canPair 7 true G r j := by
  have hg : G=7 ∨ G=8 ∨ G=9 ∨ G=10 ∨ G=11 := by omega
  rcases hg with rfl|rfl|rfl|rfl|rfl <;> rcases hr with rfl|rfl
  · exact pass_7_1_7_1 hi hl
  · exact pass_7_1_7_2 hi hl
  · exact pass_7_1_8_1 hi hl
  · exact pass_7_1_8_2 hi hl
  · exact pass_7_1_9_1 hi hl
  · exact pass_7_1_9_2 hi hl
  · exact pass_7_1_10_1 hi hl
  · exact pass_7_1_10_2 hi hl
  · exact pass_7_1_11_1 hi hl
  · exact pass_7_1_11_2 hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem remainder7 (hi : 1460001 ≤ j) (hl : j ≤ 1961465) :
    usable 131071 7 4 7000000000000000 j :=
  schedule_sound (xs:=[
    ⟨13650,7028,13319,379,1508750,936403331646959⟩,
    ⟨12129,6809,12092,354,1563593,713787881118266⟩,
    ⟨9633,5586,9578,266,1645857,312431361973051⟩,
    ⟨12806,8044,13183,374,1769253,1208917275432135⟩,
    ⟨11732,7766,12310,333,1954347,1013257888792988⟩,
    ⟨11469,8206,9428,88,1961564,1090738079110657⟩]) (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_8_1_8_1 (hi : 1048568 ≤ j) (hl : j ≤ 1500000) :
    canPair 8 true 8 1 j := by
  exact pair_sound (i:=1048568) (l:=1500000) (a:=15585) (w:=7068) (zCap:=1895) (P:=3283)
      (y:=2186) (m:=11459) (e:=0) (δ:=262253224905781754752) (f:=495646106978) (U:=1469370602568164)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_8_1_8_2 (hi : 1048568 ≤ j) (hl : j ≤ 1500000) :
    canPair 8 true 8 2 j := by
  exact pair_sound (i:=1048568) (l:=1500000) (a:=14645) (w:=6656) (zCap:=1927) (P:=2662)
      (y:=2012) (m:=10768) (e:=0) (δ:=205760111043298248064) (f:=382045188858) (U:=1146383338554697)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_8_1_9_1 (hi : 1048568 ≤ j) (hl : j ≤ 1500000) :
    canPair 8 true 9 1 j := by
  exact pair_sound (i:=1048568) (l:=1500000) (a:=15702) (w:=7111) (zCap:=1946) (P:=3306)
      (y:=2138) (m:=11545) (e:=0) (δ:=270121191679821519616) (f:=509915113396) (U:=1512885087648681)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_8_1_9_2 (hi : 1048568 ≤ j) (hl : j ≤ 1500000) :
    canPair 8 true 9 2 j := by
  exact pair_sound (i:=1048568) (l:=1500000) (a:=15653) (w:=7108) (zCap:=2163) (P:=2843)
      (y:=2106) (m:=11509) (e:=0) (δ:=268830991783360530048) (f:=498470486614) (U:=1497135069442670)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_8_1_10_1 (hi : 1048568 ≤ j) (hl : j ≤ 1500000) :
    canPair 8 true 10 1 j := by
  exact pair_sound (i:=1048568) (l:=1500000) (a:=15853) (w:=7172) (zCap:=2054) (P:=3333)
      (y:=2086) (m:=11656) (e:=0) (δ:=281143551799825849472) (f:=530208527166) (U:=1574132601708095)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_8_1_10_2 (hi : 1048568 ≤ j) (hl : j ≤ 1500000) :
    canPair 8 true 10 2 j := by
  exact pair_sound (i:=1048568) (l:=1500000) (a:=15785) (w:=7135) (zCap:=1923) (P:=2854)
      (y:=1977) (m:=11606) (e:=0) (δ:=273509433202516255040) (f:=505948197107) (U:=1522056918451449)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_8_1_11_1 (hi : 1048568 ≤ j) (hl : j ≤ 1500000) :
    canPair 8 true 11 1 j := by
  exact pair_sound (i:=1048568) (l:=1500000) (a:=15819) (w:=7136) (zCap:=2012) (P:=3331)
      (y:=1944) (m:=11631) (e:=0) (δ:=277140677852470992192) (f:=521516151683) (U:=1550638586780209)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_8_1_11_2 (hi : 1048568 ≤ j) (hl : j ≤ 1500000) :
    canPair 8 true 11 2 j := by
  exact pair_sound (i:=1048568) (l:=1500000) (a:=15887) (w:=7181) (zCap:=1906) (P:=2872)
      (y:=2007) (m:=11681) (e:=0) (δ:=280312735242646621952) (f:=518249136996) (U:=1559647950174800)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_8_1_12_1 (hi : 1048568 ≤ j) (hl : j ≤ 1500000) :
    canPair 8 true 12 1 j := by
  exact pair_sound (i:=1048568) (l:=1500000) (a:=15770) (w:=7106) (zCap:=2039) (P:=3309)
      (y:=1859) (m:=11595) (e:=0) (δ:=273440265215424120448) (f:=514181643094) (U:=1529583111505230)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_8_1_12_2 (hi : 1048568 ≤ j) (hl : j ≤ 1500000) :
    canPair 8 true 12 2 j := by
  exact pair_sound (i:=1048568) (l:=1500000) (a:=15736) (w:=7115) (zCap:=1923) (P:=2846)
      (y:=1981) (m:=11570) (e:=0) (δ:=270524056334068590912) (f:=500210754259) (U:=1505240146693841)
      (by decide +kernel) hi hl

theorem group_8_1 (hs : 8 ≤ G ∧ G ≤ 12) (hr : r=1 ∨ r=2)
    (hi : 1048568 ≤ j) (hl : j ≤ 1500000) : canPair 8 true G r j := by
  have hg : G=8 ∨ G=9 ∨ G=10 ∨ G=11 ∨ G=12 := by omega
  rcases hg with rfl|rfl|rfl|rfl|rfl <;> rcases hr with rfl|rfl
  · exact pass_8_1_8_1 hi hl
  · exact pass_8_1_8_2 hi hl
  · exact pass_8_1_9_1 hi hl
  · exact pass_8_1_9_2 hi hl
  · exact pass_8_1_10_1 hi hl
  · exact pass_8_1_10_2 hi hl
  · exact pass_8_1_11_1 hi hl
  · exact pass_8_1_11_2 hi hl
  · exact pass_8_1_12_1 hi hl
  · exact pass_8_1_12_2 hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem remainder8 (hi : 1500001 ≤ j) (hl : j ≤ 2139780) :
    usable 131071 8 4 7000000000000000 j :=
  schedule_sound (xs:=[
    ⟨11963,6269,11774,335,1548750,582828207892646⟩,
    ⟨12189,6733,11992,327,1621875,719180789247605⟩,
    ⟨9544,5537,9629,265,1731562,311668808890337⟩,
    ⟨6279,3981,6446,171,1896092,74289949452606⟩,
    ⟨5135,3488,5429,138,2139888,41615753356840⟩]) (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_9_0_12_1 (hi : 1179639 ≤ j) (hl : j ≤ 1460000) :
    canPair 9 false 12 1 j := by
  exact pair_sound (i:=1179639) (l:=1460000) (a:=12657) (w:=6077) (zCap:=1942) (P:=2812)
      (y:=1900) (m:=12146) (e:=336) (δ:=152470032587323867136) (f:=5836247493039) (U:=587463263893658)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_9_0_12_2 (hi : 1179639 ≤ j) (hl : j ≤ 1460000) :
    canPair 9 false 12 2 j := by
  exact pair_sound (i:=1179639) (l:=1460000) (a:=12654) (w:=5866) (zCap:=1864) (P:=2367)
      (y:=2036) (m:=12034) (e:=323) (δ:=140927429740188925952) (f:=4874401471004) (U:=542469882352462)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_9_0_13_1 (hi : 1179639 ≤ j) (hl : j ≤ 1460000) :
    canPair 9 false 13 1 j := by
  by_cases h0 : j ≤ 1319819
  · exact pair_sound (i:=1179639) (l:=1319819) (a:=13190) (w:=6035) (zCap:=1758) (P:=2834)
      (y:=2798) (m:=12391) (e:=339) (δ:=156688488370156863488) (f:=7326112844418) (U:=605045260984970)
      (by decide +kernel) (by omega) (by omega)
  by_cases h1 : j ≤ 1389910
  · exact pair_sound (i:=1319820) (l:=1389910) (a:=9980) (w:=4758) (zCap:=1436) (P:=2230)
      (y:=1757) (m:=9561) (e:=263) (δ:=57920085066967941120) (f:=2854442668894) (U:=223802032798624)
      (by decide +kernel) (by omega) (by omega)
  by_cases h2 : j ≤ 1424955
  · exact pair_sound (i:=1389911) (l:=1424955) (a:=9980) (w:=4758) (zCap:=1436) (P:=2230)
      (y:=1757) (m:=9561) (e:=263) (δ:=57920085066967941120) (f:=2854442668894) (U:=223802032798624)
      (by decide +kernel) (by omega) (by omega)
  by_cases h3 : j ≤ 1442478
  · exact pair_sound (i:=1424956) (l:=1442478) (a:=12613) (w:=5820) (zCap:=1567) (P:=2699)
      (y:=2529) (m:=11997) (e:=326) (δ:=136484994789418467328) (f:=4420033310993) (U:=525068969733030)
      (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1442479) (l:=1460000) (a:=13215) (w:=6315) (zCap:=1967) (P:=2933)
      (y:=2318) (m:=12666) (e:=349) (δ:=181217380008261582848) (f:=0) (U:=691289444001242)
      (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_9_0_13_2 (hi : 1179639 ≤ j) (hl : j ≤ 1460000) :
    canPair 9 false 13 2 j := by
  exact pair_sound (i:=1179639) (l:=1460000) (a:=11415) (w:=5291) (zCap:=1565) (P:=2165)
      (y:=1781) (m:=10861) (e:=292) (δ:=93317432103520436224) (f:=3154729017912) (U:=359132482098358)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_9_1_9_1 (hi : 1179639 ≤ j) (hl : j ≤ 1460000) :
    canPair 9 true 9 1 j := by
  exact pair_sound (i:=1179639) (l:=1460000) (a:=13826) (w:=6292) (zCap:=1764) (P:=2923)
      (y:=2039) (m:=10165) (e:=0) (δ:=174011553470572821371) (f:=310755497365) (U:=970096822248004)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_9_1_9_2 (hi : 1179639 ≤ j) (hl : j ≤ 1460000) :
    canPair 9 true 9 2 j := by
  exact pair_sound (i:=1179639) (l:=1460000) (a:=12350) (w:=5632) (zCap:=1478) (P:=2253)
      (y:=1850) (m:=9080) (e:=0) (δ:=110029897266627056183) (f:=193130383897) (U:=610089256857928)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_9_1_10_1 (hi : 1179639 ≤ j) (hl : j ≤ 1460000) :
    canPair 9 true 10 1 j := by
  exact pair_sound (i:=1179639) (l:=1460000) (a:=13943) (w:=6345) (zCap:=1865) (P:=2947)
      (y:=2041) (m:=10251) (e:=0) (δ:=180569793112275947969) (f:=322227298415) (U:=1006421674798146)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_9_1_10_2 (hi : 1179639 ≤ j) (hl : j ≤ 1460000) :
    canPair 9 true 10 2 j := by
  exact pair_sound (i:=1179639) (l:=1460000) (a:=13913) (w:=6341) (zCap:=1765) (P:=2536)
      (y:=2041) (m:=10229) (e:=0) (δ:=178038012230064187809) (f:=312451170959) (U:=987127880157448)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_9_1_11_1 (hi : 1179639 ≤ j) (hl : j ≤ 1460000) :
    canPair 9 true 11 1 j := by
  exact pair_sound (i:=1179639) (l:=1460000) (a:=13792) (w:=6271) (zCap:=1771) (P:=2918)
      (y:=2003) (m:=10140) (e:=0) (δ:=172281014342305935274) (f:=307214707766) (U:=960005368427534)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_9_1_11_2 (hi : 1179639 ≤ j) (hl : j ≤ 1460000) :
    canPair 9 true 11 2 j := by
  exact pair_sound (i:=1179639) (l:=1460000) (a:=13558) (w:=6175) (zCap:=1672) (P:=2470)
      (y:=1980) (m:=9968) (e:=0) (δ:=160038057496843302537) (f:=280611655975) (U:=887080959002348)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_9_1_12_1 (hi : 1179639 ≤ j) (hl : j ≤ 1460000) :
    canPair 9 true 12 1 j := by
  exact pair_sound (i:=1179639) (l:=1460000) (a:=13943) (w:=6318) (zCap:=1694) (P:=2944)
      (y:=1937) (m:=10251) (e:=0) (δ:=178075066755510916360) (f:=316813839480) (U:=991569285920455)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_9_1_12_2 (hi : 1179639 ≤ j) (hl : j ≤ 1460000) :
    canPair 9 true 12 2 j := by
  exact pair_sound (i:=1179639) (l:=1460000) (a:=11142) (w:=5071) (zCap:=1377) (P:=2028)
      (y:=1605) (m:=8192) (e:=0) (δ:=72947486858445234558) (f:=127771830818) (U:=404210583161356)
      (by decide +kernel) hi hl

theorem group_9_1 (hs : 9 ≤ G ∧ G ≤ 12) (hr : r=1 ∨ r=2)
    (hi : 1179639 ≤ j) (hl : j ≤ 1460000) : canPair 9 true G r j := by
  have hg : G=9 ∨ G=10 ∨ G=11 ∨ G=12 := by omega
  rcases hg with rfl|rfl|rfl|rfl <;> rcases hr with rfl|rfl
  · exact pass_9_1_9_1 hi hl
  · exact pass_9_1_9_2 hi hl
  · exact pass_9_1_10_1 hi hl
  · exact pass_9_1_10_2 hi hl
  · exact pass_9_1_11_1 hi hl
  · exact pass_9_1_11_2 hi hl
  · exact pass_9_1_12_1 hi hl
  · exact pass_9_1_12_2 hi hl

theorem group_9_0 (hs : 12 ≤ G ∧ G ≤ 13) (hr : r=1 ∨ r=2)
    (hi : 1179639 ≤ j) (hl : j ≤ 1460000) : canPair 9 false G r j := by
  have hg : G=12 ∨ G=13 := by omega
  rcases hg with rfl|rfl <;> rcases hr with rfl|rfl
  · exact pass_9_0_12_1 hi hl
  · exact pass_9_0_12_2 hi hl
  · exact pass_9_0_13_1 hi hl
  · exact pass_9_0_13_2 hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem remainder9 (hi : 1460001 ≤ j) (hl : j ≤ 2318095) :
    usable 131071 9 4 7000000000000000 j :=
  schedule_sound (xs:=[
    ⟨12597,5959,12096,331,1487000,566350264493681⟩,
    ⟨12055,5873,11700,323,1527500,512654255085069⟩,
    ⟨11710,5928,11544,322,1588250,505978221034029⟩,
    ⟨11207,6404,11163,305,1679375,564301737538201⟩,
    ⟨10234,5976,10480,286,1816062,432164866844119⟩,
    ⟨6117,3893,6412,168,2021092,70719772868551⟩,
    ⟨4700,3272,5130,129,2318212,32817201373742⟩]) (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_10_0_12_1 (hi : 1310710 ≤ j) (hl : j ≤ 1440000) :
    canPair 10 false 12 1 j := by
  exact pair_sound (i:=1310710) (l:=1440000) (a:=11865) (w:=5639) (zCap:=1782) (P:=2612)
      (y:=1979) (m:=11325) (e:=312) (δ:=114987624747602413842) (f:=1929820832905) (U:=440572783814933)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_10_0_12_2 (hi : 1310710 ≤ j) (hl : j ≤ 1440000) :
    canPair 10 false 12 2 j := by
  exact pair_sound (i:=1310710) (l:=1440000) (a:=11524) (w:=5320) (zCap:=1661) (P:=2152)
      (y:=1701) (m:=10916) (e:=293) (δ:=95885518405423260224) (f:=1488226316576) (U:=367262439836514)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_10_0_13_1 (hi : 1310710 ≤ j) (hl : j ≤ 1440000) :
    canPair 10 false 13 1 j := by
  exact pair_sound (i:=1310710) (l:=1440000) (a:=10369) (w:=4877) (zCap:=1447) (P:=2311)
      (y:=1999) (m:=9875) (e:=270) (δ:=65666723004702258118) (f:=1084154051043) (U:=251582814468196)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_10_0_13_2 (hi : 1310710 ≤ j) (hl : j ≤ 1440000) :
    canPair 10 false 13 2 j := by
  exact pair_sound (i:=1310710) (l:=1440000) (a:=11914) (w:=5579) (zCap:=1703) (P:=2753)
      (y:=2093) (m:=11336) (e:=309) (δ:=113838626552078203470) (f:=1858120351015) (U:=436118003605400)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_10_0_14_1 (hi : 1310710 ≤ j) (hl : j ≤ 1440000) :
    canPair 10 false 14 1 j := by
  exact pair_sound (i:=1310710) (l:=1440000) (a:=12147) (w:=5677) (zCap:=1779) (P:=2658)
      (y:=2653) (m:=11549) (e:=314) (δ:=122182383840674670276) (f:=1926196736866) (U:=468014987585717)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_10_0_14_2 (hi : 1310710 ≤ j) (hl : j ≤ 1440000) :
    canPair 10 false 14 2 j := by
  exact pair_sound (i:=1310710) (l:=1440000) (a:=7516) (w:=3465) (zCap:=1020) (P:=1420)
      (y:=1007) (m:=7119) (e:=191) (δ:=17308068115893511870) (f:=269662712671) (U:=66294700770258)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_10_1_10_1 (hi : 1310710 ≤ j) (hl : j ≤ 1440000) :
    canPair 10 true 10 1 j := by
  exact pair_sound (i:=1310710) (l:=1440000) (a:=12377) (w:=5657) (zCap:=1573) (P:=2629)
      (y:=1939) (m:=9099) (e:=0) (δ:=119046151120549353160) (f:=201541613276) (U:=660735123243749)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_10_1_10_2 (hi : 1310710 ≤ j) (hl : j ≤ 1440000) :
    canPair 10 true 10 2 j := by
  exact pair_sound (i:=1310710) (l:=1440000) (a:=12216) (w:=5586) (zCap:=1569) (P:=2234)
      (y:=1902) (m:=8989) (e:=1) (δ:=112488880690260177916) (f:=186670723042) (U:=620476249846992)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_10_1_11_1 (hi : 1310710 ≤ j) (hl : j ≤ 1440000) :
    canPair 10 true 11 1 j := by
  exact pair_sound (i:=1310710) (l:=1440000) (a:=12396) (w:=5673) (zCap:=1655) (P:=2638)
      (y:=1960) (m:=9113) (e:=0) (δ:=120535657438157327116) (f:=204028974298) (U:=668967053508471)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_10_1_11_2 (hi : 1310710 ≤ j) (hl : j ≤ 1440000) :
    canPair 10 true 11 2 j := by
  exact pair_sound (i:=1310710) (l:=1440000) (a:=12367) (w:=5661) (zCap:=1502) (P:=2264)
      (y:=1965) (m:=9100) (e:=1) (δ:=117874378865968899610) (f:=195562740931) (U:=650135934410319)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_10_1_12_1 (hi : 1310710 ≤ j) (hl : j ≤ 1440000) :
    canPair 10 true 12 1 j := by
  exact pair_sound (i:=1310710) (l:=1440000) (a:=12377) (w:=5667) (zCap:=1555) (P:=2636)
      (y:=1997) (m:=9099) (e:=0) (δ:=119466245829030441576) (f:=202163099148) (U:=662974772730711)
      (by decide +kernel) hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem pass_10_1_12_2 (hi : 1310710 ≤ j) (hl : j ≤ 1440000) :
    canPair 10 true 12 2 j := by
  exact pair_sound (i:=1310710) (l:=1440000) (a:=12386) (w:=5666) (zCap:=1560) (P:=2266)
      (y:=1939) (m:=9114) (e:=1) (δ:=118905695561053286290) (f:=197178169287) (U:=655726149451618)
      (by decide +kernel) hi hl

theorem group_10_1 (hs : 10 ≤ G ∧ G ≤ 12) (hr : r=1 ∨ r=2)
    (hi : 1310710 ≤ j) (hl : j ≤ 1440000) : canPair 10 true G r j := by
  have hg : G=10 ∨ G=11 ∨ G=12 := by omega
  rcases hg with rfl|rfl|rfl <;> rcases hr with rfl|rfl
  · exact pass_10_1_10_1 hi hl
  · exact pass_10_1_10_2 hi hl
  · exact pass_10_1_11_1 hi hl
  · exact pass_10_1_11_2 hi hl
  · exact pass_10_1_12_1 hi hl
  · exact pass_10_1_12_2 hi hl

theorem group_10_0 (hs : 12 ≤ G ∧ G ≤ 14) (hr : r=1 ∨ r=2)
    (hi : 1310710 ≤ j) (hl : j ≤ 1440000) : canPair 10 false G r j := by
  have hg : G=12 ∨ G=13 ∨ G=14 := by omega
  rcases hg with rfl|rfl|rfl <;> rcases hr with rfl|rfl
  · exact pass_10_0_12_1 hi hl
  · exact pass_10_0_12_2 hi hl
  · exact pass_10_0_13_1 hi hl
  · exact pass_10_0_13_2 hi hl
  · exact pass_10_0_14_1 hi hl
  · exact pass_10_0_14_2 hi hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem remainder10 (hi : 1440001 ≤ j) (hl : j ≤ 2496410) :
    usable 131071 10 4 7000000000000000 j :=
  schedule_sound (xs:=[
    ⟨11516,5330,10944,297,1442026,372569550473150⟩,
    ⟨11337,5232,10775,292,1445065,348188215921404⟩,
    ⟨10686,4955,10169,276,1449623,277987606434866⟩,
    ⟨10667,4992,10173,277,1456460,282009263922367⟩,
    ⟨10770,5008,10281,279,1466715,290255117098120⟩,
    ⟨11056,5212,10607,289,1482097,334078659888040⟩,
    ⟨10633,5098,10264,281,1505170,298685778319175⟩,
    ⟨10892,5300,10598,291,1539779,343715412496689⟩,
    ⟨9893,4873,9715,267,1591692,244030262889374⟩,
    ⟨7902,4070,7764,205,1669561,111829194884266⟩,
    ⟨8453,4831,8600,232,1786364,191742707193710⟩,
    ⟨6344,3896,6538,169,1961568,74479313201456⟩,
    ⟨7233,4752,7695,190,2224374,158409144177009⟩,
    ⟨8201,5925,8931,203,2496536,353740008633392⟩]) (by decide +kernel) hi hl

def pairBound (B : ℕ) : ℕ := if B=5 then 1460000 else if B=6 then 1460000 else if B=7 then 1460000 else if B=8 then 1500000 else if B=9 then 1460000 else 1440000

theorem weightedCases (hb : 5 ≤ B ∧ B ≤ 10) (hs : B ≤ G ∧ G ≤ B+4) (ht : G ≤ 12)
    (hr : r=1 ∨ r=2) (hi : 131071*B ≤ j) (hl : j ≤ pairBound B) :
    canPair B true G r j := by
  obtain ⟨hb₀,hb₁⟩ := hb
  interval_cases B
  · exact group_5_1 (by omega) hr hi hl
  · exact group_6_1 (by omega) hr hi hl
  · exact group_7_1 (by omega) hr hi hl
  · exact group_8_1 (by omega) hr hi hl
  · exact group_9_1 (by omega) hr hi hl
  · exact group_10_1 (by omega) hr hi hl

end FS16Scalar7109.Biv
end
end

section

noncomputable section
namespace FS16Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw FS16Scalar7109.Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open FS16Aster71.Bevel FS16Aster71.Bevel.Flat

theorem slope_cost (h : Rich fam jets R H n) (g : Source ρ fam R E)
    (hd : Fits fam d) (hm : meter H.totalDegree (Raw.index H) a w j (topSlope H) m e δ=true)
    (hg : advantage H.totalDegree (Raw.index H) a w j (topSlope H) d
       (limitAt d (altitude d H) m e) (altitude d H) δ) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (a+H.totalDegree) (w+Raw.index H) := by
  choose μ hμ using fun i => precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
  have ha : FS16Aster71.Raw.Atom R H := ⟨h.prime,h.divides,h.positive⟩
  have ht : ∀ i,FS16Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i) :=
    fun i => ⟨(hμ i).divides,(hμ i).next⟩
  obtain ⟨F,hF,hn,he⟩ := FS16Aster71.Bevel.Flat.separate ha ht IRSProfile.card_index hm hg
  change F ∈ physical k a w w d (limitAt d (altitude d H) m e) at hF
  obtain ⟨table⟩ := g.table
  have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb,hh⟩ := (physical_iff hp).mp hF
  apply regular_section h table.toSetup hb hn
  intro z hz h₁ h₂
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc hμ he h₁ h₂ hh

theorem slope11_reject (g : Source ρ fam R E) (h : Rich fam jets R H 7000000000000000)
    (hb : H.totalDegree=11) (hu : Raw.index H=4) (hd : Fits fam 131071) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178315 ≤ altitude 131071 H
  · have h₁ := (tall_cost h g he (le_refl 131071) hd).le
    rw [hb,hu] at h₁
    exact (Tests.Below.sound (b:=11) (u:=4) (a:=97+11) (w:=39+4)
      (n:=7000000000000000) (by decide +kernel)).not_ge h₁
  have hl := altitude_degree 131071 h.prime.ne_zero
  by_cases hsmall : altitude 131071 H ≤ 1490000
  · have hs := slope_range H
    change H.totalDegree ≤ topSlope H ∧ topSlope H ≤ H.totalDegree + Raw.index H at hs
    have hx : Biv.canCut H.totalDegree (Raw.index H) 131071 (topSlope H) 7000000000000000
        (altitude 131071 H) := by
      rw [hb,hu]
      exact Biv.slope11_low (by omega) (by omega) (by omega) hsmall
    obtain ⟨a,w,y,m,e,δ,hm,hg,hc⟩ := hx
    exact hc.sound.not_ge (slope_cost h g hd hm hg).le
  have hx := Biv.terminal11 (j:=altitude 131071 H) (by omega) (by omega)
  have hx : Biv.usable 131071 H.totalDegree (Raw.index H) 7000000000000000
      (altitude 131071 H) := by rw [hb,hu];exact hx
  obtain ⟨a,w,m,e,δ,hm,hg,hc⟩ := hx
  exact hc.sound.not_ge (grid_cost h g hd hm hg).le

set_option maxHeartbeats 3500000 in
theorem pair_reject {B : ℕ} (h : Rich fam jets R H 7000000000000000) (g : Source ρ fam R E)
    (hd : Fits fam 131071) (hb : H.totalDegree=B) (hu : Raw.index H=4)
    (hB : 5 ≤ B ∧ B ≤ 10) (hs : B ≤ topSlope H ∧ topSlope H ≤ B+4)
    (hi : 131071*B≤altitude 131071 H)
    (hl : altitude 131071 H≤Biv.pairBound B) : False := by
  have hd' : pderiv 3 H ≠ 0 := by
    intro hzero
    apply h.full.derivative
    rw [pderiv_map,hzero,map_zero]
  have ht : FS16Aster71.Clipped.endWeight H = 1 := by
    have he := Four.cap_four hu
    have hh : FS16Aster71.Clipped.endWeight H ≠ 0 := by
      rw [FS16Aster71.Clipped.endWeight_eq]
      exact fun hh => hd' (pderiv_eq_zero_of_degreeOf_eq_zero hh)
    omega
  choose μ hμ using fun i => precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
  have ha : FS16Aster71.Raw.Atom R H := ⟨h.prime,h.divides,h.positive⟩
  have hprec : ∀ i,FS16Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i) :=
    fun i => ⟨(hμ i).divides,(hμ i).next⟩
  have ready : ∃ rare : Bool,
      Biv.canPair B rare (topSlope H) (FS16Aster71.DoubleCut.topPair H) (altitude 131071 H) ∧
      Four.credit B rare (topSlope H) (FS16Aster71.DoubleCut.topPair H) (altitude 131071 H) ≤
        ∑ i,Four.coupon B rare (μ i) := by
    have hr := Four.topPair_cases hu ht
    by_cases hh : 13 ≤ topSlope H
    · have hcases : B=9 ∨ B=10 := by omega
      rcases hcases with rfl | rfl
      · exact ⟨false,Biv.group_9_0 (by omega) hr hi hl,
          Four.nine_peak (grid_inj ρ) IRSProfile.card_index hprec hb hu hh _ _⟩
      exact ⟨false,Biv.group_10_0 (by omega) hr hi hl,
        Four.slope_credit (grid_inj ρ) IRSProfile.card_index hprec hb hu hh _ _⟩
    by_cases bad : ∃ x∈H.support,x.degree=9 ∧ 3≤x 1+x 2+x 3
    · obtain ⟨x,hx,hdeg,hg⟩ := bad
      have hx' : Finsupp.weight FS16Aster71.Bevel.slope x ≤ topSlope H :=
        Finset.le_sup (f:=Finsupp.weight FS16Aster71.Bevel.slope) hx
      rw [FS16Aster71.Bevel.slope_eq,hdeg] at hx'
      have he : Finsupp.weight FS16Aster71.Bevel.slope x=topSlope H := by
        rw [FS16Aster71.Bevel.slope_eq,hdeg]
        omega
      have hw : x 0 ≤ 6 := by rw [FS16Aster71.Contact.deg_eq] at hdeg;omega
      have htotal : x.degree ≤ H.totalDegree := le_totalDegree hx
      have hcases : B=9 ∨ B=10 := by omega
      rcases hcases with rfl | rfl
      · exact ⟨false,Biv.group_9_0 (by omega) hr hi hl,
          Four.nine_credit (grid_inj ρ) IRSProfile.card_index hprec hx he hdeg (by omega) _ _⟩
      exact ⟨false,Biv.group_10_0 (by omega) hr hi hl,
        Four.crest_credit (grid_inj ρ) IRSProfile.card_index hprec hx he (.inl ⟨hdeg,hw⟩) _ _⟩
    have hbox := FS16Scalar7109.Prism.mk_box (hb.le.trans hB.2) hu (by omega) (by
      intro x hx hdeg
      by_contra! h3
      exact bad ⟨x,hx,hdeg,by omega⟩)
    refine ⟨true,Biv.weightedCases hB hs (by omega) hr hi hl,?_⟩
    exact Four.level_credit (B:=B) (j:=altitude 131071 H) IRSProfile.card_index
      (FS16Scalar7109.Prism.allowance E ρ hd hbox hu hb hB.2
        (m:=altitude 131071 H-131071*B) (by omega) μ hprec) _ _
  obtain ⟨rare,ready,hcredit⟩ := ready
  obtain ⟨a,w,zCap,P,y,m,e,U,f,δ,hm,hg,hc⟩ := ready
  refine hc.sound.not_ge (le_of_lt ?_)
  change (7000000000000000:ℚ) < Layers.slice B 4 (a+B) (w+4)
  rw [←hu,←hb]
  obtain ⟨F,hF,hn,he⟩ := Four.separate ha (grid_inj ρ) hprec IRSProfile.card_index hb hu ht rfl rfl hcredit hm hg
  change F ∈ physical k a w w 131071 (limitAt 131071 (altitude 131071 H) m e) at hF
  obtain ⟨table⟩ := g.table
  have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb,hh⟩ := (physical_iff hp).mp hF
  apply regular_section h table.toSetup hb hn
  intro z hz h₁ h₂
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc hμ he h₁ h₂ hh

theorem slope5_reject (g : Source ρ fam R E) (h : Rich fam jets R H 7000000000000000)
    (hb : H.totalDegree=5) (hu : Raw.index H=4) (hd : Fits fam 131071) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178315 ≤ altitude 131071 H
  · have h₁ := (tall_cost h g he (le_refl 131071) hd).le
    rw [hb,hu] at h₁
    exact (Tests.Below.sound (b:=5) (u:=4) (a:=97+5) (w:=39+4)
      (n:=7000000000000000) (by decide +kernel)).not_ge h₁
  have hl := altitude_degree 131071 h.prime.ne_zero
  by_cases hsmall : altitude 131071 H ≤ 1460000
  · have hs := slope_range H
    change H.totalDegree ≤ topSlope H ∧ topSlope H ≤ H.totalDegree + Raw.index H at hs
    exact pair_reject h g hd hb hu (by decide) (by omega) (by omega) hsmall
  have hx := Biv.remainder5 (j:=altitude 131071 H) (by omega) (by omega)
  have hx : Biv.usable 131071 H.totalDegree (Raw.index H) 7000000000000000
      (altitude 131071 H) := by rw [hb,hu];exact hx
  obtain ⟨a,w,m,e,δ,hm,hg,hc⟩ := hx
  exact hc.sound.not_ge (grid_cost h g hd hm hg).le


theorem slope6_reject (g : Source ρ fam R E) (h : Rich fam jets R H 7000000000000000)
    (hb : H.totalDegree=6) (hu : Raw.index H=4) (hd : Fits fam 131071) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178315 ≤ altitude 131071 H
  · have h₁ := (tall_cost h g he (le_refl 131071) hd).le
    rw [hb,hu] at h₁
    exact (Tests.Below.sound (b:=6) (u:=4) (a:=97+6) (w:=39+4)
      (n:=7000000000000000) (by decide +kernel)).not_ge h₁
  have hl := altitude_degree 131071 h.prime.ne_zero
  by_cases hsmall : altitude 131071 H ≤ 1460000
  · have hs := slope_range H
    change H.totalDegree ≤ topSlope H ∧ topSlope H ≤ H.totalDegree + Raw.index H at hs
    exact pair_reject h g hd hb hu (by decide) (by omega) (by omega) hsmall
  have hx := Biv.remainder6 (j:=altitude 131071 H) (by omega) (by omega)
  have hx : Biv.usable 131071 H.totalDegree (Raw.index H) 7000000000000000
      (altitude 131071 H) := by rw [hb,hu];exact hx
  obtain ⟨a,w,m,e,δ,hm,hg,hc⟩ := hx
  exact hc.sound.not_ge (grid_cost h g hd hm hg).le


theorem slope7_reject (g : Source ρ fam R E) (h : Rich fam jets R H 7000000000000000)
    (hb : H.totalDegree=7) (hu : Raw.index H=4) (hd : Fits fam 131071) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178315 ≤ altitude 131071 H
  · have h₁ := (tall_cost h g he (le_refl 131071) hd).le
    rw [hb,hu] at h₁
    exact (Tests.Below.sound (b:=7) (u:=4) (a:=97+7) (w:=39+4)
      (n:=7000000000000000) (by decide +kernel)).not_ge h₁
  have hl := altitude_degree 131071 h.prime.ne_zero
  by_cases hsmall : altitude 131071 H ≤ 1460000
  · have hs := slope_range H
    change H.totalDegree ≤ topSlope H ∧ topSlope H ≤ H.totalDegree + Raw.index H at hs
    exact pair_reject h g hd hb hu (by decide) (by omega) (by omega) hsmall
  have hx := Biv.remainder7 (j:=altitude 131071 H) (by omega) (by omega)
  have hx : Biv.usable 131071 H.totalDegree (Raw.index H) 7000000000000000
      (altitude 131071 H) := by rw [hb,hu];exact hx
  obtain ⟨a,w,m,e,δ,hm,hg,hc⟩ := hx
  exact hc.sound.not_ge (grid_cost h g hd hm hg).le


theorem slope8_reject (g : Source ρ fam R E) (h : Rich fam jets R H 7000000000000000)
    (hb : H.totalDegree=8) (hu : Raw.index H=4) (hd : Fits fam 131071) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178315 ≤ altitude 131071 H
  · have h₁ := (tall_cost h g he (le_refl 131071) hd).le
    rw [hb,hu] at h₁
    exact (Tests.Below.sound (b:=8) (u:=4) (a:=97+8) (w:=39+4)
      (n:=7000000000000000) (by decide +kernel)).not_ge h₁
  have hl := altitude_degree 131071 h.prime.ne_zero
  by_cases hsmall : altitude 131071 H ≤ 1500000
  · have hs := slope_range H
    change H.totalDegree ≤ topSlope H ∧ topSlope H ≤ H.totalDegree + Raw.index H at hs
    exact pair_reject h g hd hb hu (by decide) (by omega) (by omega) hsmall
  have hx := Biv.remainder8 (j:=altitude 131071 H) (by omega) (by omega)
  have hx : Biv.usable 131071 H.totalDegree (Raw.index H) 7000000000000000
      (altitude 131071 H) := by rw [hb,hu];exact hx
  obtain ⟨a,w,m,e,δ,hm,hg,hc⟩ := hx
  exact hc.sound.not_ge (grid_cost h g hd hm hg).le


theorem slope9_reject (g : Source ρ fam R E) (h : Rich fam jets R H 7000000000000000)
    (hb : H.totalDegree=9) (hu : Raw.index H=4) (hd : Fits fam 131071) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178315 ≤ altitude 131071 H
  · have h₁ := (tall_cost h g he (le_refl 131071) hd).le
    rw [hb,hu] at h₁
    exact (Tests.Below.sound (b:=9) (u:=4) (a:=97+9) (w:=39+4)
      (n:=7000000000000000) (by decide +kernel)).not_ge h₁
  have hl := altitude_degree 131071 h.prime.ne_zero
  by_cases hsmall : altitude 131071 H ≤ 1460000
  · have hs := slope_range H
    change H.totalDegree ≤ topSlope H ∧ topSlope H ≤ H.totalDegree + Raw.index H at hs
    exact pair_reject h g hd hb hu (by decide) (by omega) (by omega) hsmall
  have hx := Biv.remainder9 (j:=altitude 131071 H) (by omega) (by omega)
  have hx : Biv.usable 131071 H.totalDegree (Raw.index H) 7000000000000000
      (altitude 131071 H) := by rw [hb,hu];exact hx
  obtain ⟨a,w,m,e,δ,hm,hg,hc⟩ := hx
  exact hc.sound.not_ge (grid_cost h g hd hm hg).le


theorem slope_reject (g : Source ρ fam R E) (h : Rich fam jets R H 7000000000000000)
    (hb : H.totalDegree=10) (hu : Raw.index H=4) (hd : Fits fam 131071) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178315 ≤ altitude 131071 H
  · have h₁ := (tall_cost h g he (le_refl 131071) hd).le
    rw [hb,hu] at h₁
    exact (Tests.Below.sound (b:=10) (u:=4) (a:=97+10) (w:=39+4)
      (n:=7000000000000000) (by decide +kernel)).not_ge h₁
  have hl := altitude_degree 131071 h.prime.ne_zero
  by_cases hsmall : altitude 131071 H ≤ 1440000
  · have hs := slope_range H
    change H.totalDegree ≤ topSlope H ∧ topSlope H ≤ H.totalDegree + Raw.index H at hs
    exact pair_reject h g hd hb hu (by decide) (by omega) (by omega) hsmall
  have hx := Biv.remainder10 (j:=altitude 131071 H) (by omega) (by omega)
  have hx : Biv.usable 131071 H.totalDegree (Raw.index H) 7000000000000000
      (altitude 131071 H) := by rw [hb,hu];exact hx
  obtain ⟨a,w,m,e,δ,hm,hg,hc⟩ := hx
  exact hc.sound.not_ge (grid_cost h g hd hm hg).le


end FS16Scalar7109.Contact
end
end

noncomputable section
namespace FS16Scalar7109
open Koala73.Protocol
open FS16Scalar7109.Layers FS16Scalar7109.Contact
open scoped Classical
set_option maxHeartbeats 1500000 in
theorem scalar_false (fam : Family) (hcount : 10000000000000000 = fam.labels.card)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 131071) : False := by
  let k := AlgebraicClosure K
  let ρ := algebraMap K k
  let E := FractionRing (Polynomial k)
  let _ : CharP k 2130706433 := charP_of_injective_ringHom ρ.injective 2130706433
  let _ : CharP E 2130706433 :=
    charP_of_injective_ringHom (lifted E (F:=k)).injective 2130706433
  let _ : Infinite E := Infinite.of_injective (algebraMap (Polynomial k) E)
    (IsFractionRing.injective ..)
  obtain ⟨F,hF,ha⟩ := Contact.new_seed (E:=E) ρ fam hcount hdeg
  obtain ⟨g⟩ := Contact.realized (E:=E) Biv.sources ρ fam hdeg
  refine Raw.scalar_exclusion hF g Tests.complete ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro H h hb hu
    exact Contact.slope_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz => hdeg hz)
  · intro H h hb hu
    exact Contact.slope11_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz => hdeg hz)
  · intro H h hb hu
    refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz => hdeg hz)
    rw [hb,hu]
    exact Biv.terminal5

  · intro H h hb hu
    refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz => hdeg hz)
    rw [hb,hu]
    exact Biv.terminal6

  · intro H h hb hu
    refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz => hdeg hz)
    rw [hb,hu]
    exact Biv.terminal12

  · intro H h hb hu
    refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz => hdeg hz)
    rw [hb,hu]
    exact Biv.terminal7

  · intro H h hb hu
    refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz => hdeg hz)
    rw [hb,hu]
    exact Biv.terminal2

  · intro H h hb hu
    refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz => hdeg hz)
    rw [hb,hu]
    exact Biv.terminal3

  · intro H h hb hu
    refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz => hdeg hz)
    rw [hb,hu]
    exact Biv.terminal4

  · intro H h hb hu
    refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz => hdeg hz)
    rw [hb,hu]
    exact Biv.terminal11_u3

  · intro H h hb hu
    refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz => hdeg hz)
    rw [hb,hu]
    exact Biv.terminal12_u3

  · intro H h hb hu
    refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz => hdeg hz)
    rw [hb,hu]
    exact Biv.terminal13_u3

  · intro H h hb hu
    refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz => hdeg hz)
    rw [hb,hu]
    exact Biv.terminal14_u3

  · intro H h hb hu
    refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz => hdeg hz)
    rw [hb,hu]
    exact Biv.terminal15_u3

  · intro H h hb hu
    refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz => hdeg hz)
    rw [hb,hu]
    exact Biv.terminal16_u3

  · intro H h hb hu
    refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz => hdeg hz)
    rw [hb,hu]
    exact Biv.terminal13

  · intro H h hb hu
    exact Contact.slope6_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz => hdeg hz)
  · intro H h hb hu
    exact Contact.slope7_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz => hdeg hz)
  · intro H h hb hu
    exact Contact.slope8_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz => hdeg hz)
  · intro H h hb hu
    exact Contact.slope9_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz => hdeg hz)
  · intro H h hb hu
    exact Contact.slope5_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz => hdeg hz)

end FS16Scalar7109
end

section
namespace Koala7101.Protocol
open Polynomial ProximityPrize.Benchmark FrobeniusLocator
noncomputable section
private theorem small_deg {f : Polynomial K} (hf : f.degree < (P1.k : WithBot ℕ)) :
    f.natDegree ≤ 131071 := by
  by_cases hz : f = 0
  · simp [hz]
  have a : f.natDegree < 131072 := (natDegree_lt_iff_degree_lt hz).mpr hf
  omega
theorem separating_point (s : Finset (Polynomial K))
    (hs : s.card ≤ countBudget + 1)
    (hd : ∀ f ∈ s, f.degree < (P1.k : WithBot ℕ)) :
    ∃ z : K, (∀ i : I, P1.node i ≠ z) ∧ Set.InjOn (fun f => eval z f) (s : Set (Polynomial K)) := by
  classical
  let bad (p : Polynomial K × Polynomial K) := (p.1 - p.2).roots.toFinset
  let collision := (s ×ˢ s).biUnion bad
  let nodes : Finset K := Finset.univ.image P1.node
  have hcol : collision.card ≤ s.card * s.card * 131071 := by
    rw [← Finset.card_product]
    refine Finset.card_biUnion_le_card_mul _ _ _ ?_
    intro p hp
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      ((natDegree_sub_le _ _).trans (max_le (small_deg (hd _ hu)) (small_deg (hd _ hv)))))
  have hnodes : nodes.card ≤ 262144 :=
    Finset.card_image_le.trans (le_of_eq (Finset.card_univ.trans IRSProfile.card_index))
  have hsmall : (collision ∪ nodes).card < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ, Sol1.C64.native_field_card]
    exact lt_of_le_of_lt ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (hcol.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hs hs))) hnodes))
      (by decide +kernel)
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  refine ⟨z, fun i hi => hz (Finset.mem_union.mpr (Or.inr
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩))), ?_⟩
  intro f hf g hg hfg
  by_contra hne
  apply hz
  refine Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
    ⟨(f,g), Finset.mem_product.mpr ⟨hf,hg⟩, ?_⟩))
  change z ∈ (f-g).roots.toFinset
  rw [Multiset.mem_toFinset, mem_roots (sub_ne_zero.mpr hne), IsRoot.def, eval_sub]
  exact sub_eq_zero.mpr hfg
end
end Koala7101.Protocol
end

noncomputable section
namespace Koala7101.Protocol
open Polynomial ProximityPrize.Benchmark FrobeniusLocator Koala73.Slices.Orbit
open scoped Classical
abbrev mereScalarCap : ℕ := 9999999999999999
theorem scalar_list : CJ0.ScalarList A mereScalarCap := by
  intro w
  have hfin : (CJ0.close A w).Finite :=
    (ReedSolomon.closePolynomialSet_finite_and_ncard_mul_choose_le CJ0.node w
      (show CJ0.k ≤ A by decide)).1
  refine ⟨hfin, ?_⟩
  by_contra! h
  obtain ⟨s,ss,hs⟩ := Finset.exists_subset_card_eq
    (show mereScalarCap + 1 ≤ hfin.toFinset.card by
      rw [← Set.ncard_eq_toFinset_card _ hfin]; exact h)
  have hs' : ∀ f ∈ s, f ∈ CJ0.close A w := fun f hf => hfin.mem_toFinset.mp (ss hf)
  obtain ⟨z, _, hi⟩ := separating_point s (by rw [hs];decide) (fun f hf => (hs' _ hf).1)
  let t := s.image (eval z)
  have ht : t.card = mereScalarCap+1 := (Finset.card_image_of_injOn hi).trans hs
  have hu : ∀ x ∈ t, ∃ f ∈ s, eval z f = x := fun _ hx => Finset.mem_image.mp hx
  choose! g hg he using hu
  have hn : Set.InjOn g (t : Set K) := by
    intro x hx y hy heq
    rw [← he x hx,← he y hy,heq]
  have hd : ∀ x ∈ t, (g x).natDegree ≤ 131071 := by
    intro x hx
    by_cases hz : g x = 0
    · simp [hz]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr (hs' _ (hg _ hx)).1 :
      (g x).natDegree < 131072)
  have hm : ∀ x ∈ t, 178315 ≤ (marks w (g x)).card :=
    fun x hx => (hs' _ (hg x hx)).2
  let fam : FS16Aster71.Family := ⟨w,g,t,by rw [ht]; decide,hm,
    fun {x} hx => (hd x hx).trans (by decide),hn⟩
  exact FS16Scalar7109.scalar_false fam ht.symm (fun {x} hx => hd x hx)
end Koala7101.Protocol
end
end
