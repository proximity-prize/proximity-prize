-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import ProximityPrize.SubmissionLower.Upper7101
import ProximityPrize.SubmissionLower.Test963ScalarGrid

set_option autoImplicit false
set_option Elab.async true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
open Aster71

section

noncomputable section
namespace Scalar7109.Biv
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

end Scalar7109.Biv
end
end

section

noncomputable section
namespace Scalar7109.Biv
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
  d≤178373 ∧ e*(L+178373-d)+L≤m*178373

theorem allowed.mono (h : allowed d L m e) (hi : i≤L) : allowed d i m e := by
  exact ⟨h.1,(Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (Nat.add_le_add_right hi _) _)) hi).trans h.2⟩

theorem allowed.fee (h : allowed d L m e) : e*(L+178373-d)≤m*178373 :=
  (Nat.le_add_right _ _).trans h.2

theorem allowed.limit (h : allowed d L m e) : L≤Contact.limitAt d L m e := by
  have := h.2
  unfold Contact.limitAt
  omega

theorem OnLine.limits (h : OnLine p q i j l) (g : OnLine p q a b c)
    (hi : allowed a i m e) (hj : allowed b j m e) (hl : allowed c l m e) :
    OnLine p q (Contact.limitAt a i m e) (Contact.limitAt b j m e) (Contact.limitAt c l m e) := by
  have he := (h.add (OnLine.fixed p q 178373)).sub g (hi.1.trans (Nat.le_add_left _ _))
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

end Scalar7109.Biv
end
end

section

noncomputable section
namespace Scalar7109.Biv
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
  decide (d≤178373 ∧ e*(j+178373-d)+j ≤ m*178373 ∧ Tests.Below b u (a+b) (w+u) n) &&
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
  | i,[] => decide ((b+u)*178373 < i)
  | i,x::xs => x.passes d b u n i && schedule d b u n (x.high+1) xs

theorem schedule_sound {xs : List Step} (h : schedule d b u n i xs=true)
    (hi : i≤L) (hl : L≤(b+u)*178373) : usable d b u n L := by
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
  decide (Tests.Below b u (91+b) (37+u) n) && schedule d b u n (d*b) xs

theorem grid_sound {xs : List Step} (h : gridTest d b u n xs=true) :
    Contact.GridCertificate d b u n := by
  rw [gridTest,Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1,fun _ hi hl => schedule_sound h.2 hi hl⟩

end Scalar7109.Biv
end
end

namespace Scalar7109.Biv
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
theorem terminal11 : Contact.GridCertificate 131071 11 4 19900000000000000 :=
  grid_sound (xs:=[
    ⟨13852,6597,13588,367,1535489,881965135075988⟩,
    ⟨10074,4798,9882,265,1629198,247807216202840⟩,
    ⟨9202,4720,9252,241,1731449,214731518324032⟩,
    ⟨4049,2077,4071,105,1833699,8100204959059⟩,
    ⟨788,455,815,20,2144382,16192984194⟩,
    ⟨743,489,789,17,2675730,19343042311⟩]) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
theorem terminal5 : Contact.GridCertificate 131071 5 5 19900000000000000 :=
  grid_sound (xs:=[
    ⟨9876,3654,8502,225,807625,121467493538352⟩,
    ⟨12535,4643,10799,283,959896,317217129804370⟩,
    ⟨24687,9144,21492,538,1020571,4950588504516492⟩,
    ⟨8640,3200,7522,187,1081245,74469716073876⟩,
    ⟨8073,2991,7065,169,1133586,58218292232611⟩,
    ⟨2960,1097,2590,61,1185926,1059298260265⟩,
    ⟨3152,1276,2805,69,1234452,1643816653164⟩,
    ⟨2311,936,2057,49,1282977,482343656694⟩,
    ⟨3592,1455,3242,78,1336664,2882775975154⟩,
    ⟨1698,688,1533,36,1390351,145680772766⟩,
    ⟨2142,944,1970,48,1449025,444396004462⟩,
    ⟨1813,799,1666,39,1507698,232207962346⟩,
    ⟨1132,499,1046,24,1575778,36034808055⟩,
    ⟨1276,562,1179,26,1643857,59298772490⟩,
    ⟨3466,1778,3365,83,1713839,4554296771051⟩,
    ⟨4248,2179,4124,99,1783820,10433918341845⟩]) (by decide +kernel)
end Scalar7109.Biv

section
noncomputable section
namespace Scalar7109.Biv
open Aster71.Bevel Aster71.Bevel.Flat Finset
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
  decide ((d≤178373 ∧ e*(l+178373-d)+l≤m*178373) ∧ d*a≤Contact.limitAt d l m e ∧ Tests.Below b u (a+b) (w+u) n) &&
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

set_option maxHeartbeats 28000000 in
set_option maxRecDepth 24000 in
theorem slopes (hr : 10 ≤ r) (hr' : r ≤ 14) (hi : 1310710 ≤ j) (hl : j ≤ 1385710) :
    canCut 10 4 131071 r 19900000000000000 j := by
  interval_cases r
  · exact interval_sound (i:=1310710) (l:=1385710) (a:=29476) (w:=13200) (y:=3508) (m:=28023) (e:=792) (δ:=14605962780036812) (by decide +kernel) (by omega) (by omega)
  · exact interval_sound (i:=1310710) (l:=1385710) (a:=29526) (w:=13200) (y:=3514) (m:=28060) (e:=792) (δ:=14657543099057530) (by decide +kernel) (by omega) (by omega)
  · by_cases h1348210 : j ≤ 1348210
    · exact interval_sound (i:=1310710) (l:=1348210) (a:=35762) (w:=15840) (y:=4226) (m:=33719) (e:=951) (δ:=30499485801570138) (by decide +kernel) (by omega) (by omega)
    exact interval_sound (i:=1348211) (l:=1385710) (a:=29581) (w:=13200) (y:=3522) (m:=28100) (e:=792) (δ:=14713134453325342) (by decide +kernel) (by omega) (by omega)
  · by_cases h1348210 : j ≤ 1348210
    · exact interval_sound (i:=1310710) (l:=1348210) (a:=35828) (w:=15840) (y:=4346) (m:=33768) (e:=951) (δ:=30615966158370950) (by decide +kernel) (by omega) (by omega)
    by_cases h1366960 : j ≤ 1366960
    · exact interval_sound (i:=1348211) (l:=1366960) (a:=35692) (w:=15840) (y:=4235) (m:=33768) (e:=951) (δ:=30615399327519593) (by decide +kernel) (by omega) (by omega)
    exact interval_sound (i:=1366961) (l:=1385710) (a:=35567) (w:=15840) (y:=4235) (m:=33768) (e:=950) (δ:=30631610706805409) (by decide +kernel) (by omega) (by omega)
  · by_cases h1316710 : j ≤ 1316710
    · exact interval_sound (i:=1310710) (l:=1316710) (a:=34042) (w:=14841) (y:=4268) (m:=31844) (e:=893) (δ:=23919227695327354) (by decide +kernel) (by omega) (by omega)
    by_cases h1322710 : j ≤ 1322710
    · exact interval_sound (i:=1316711) (l:=1322710) (a:=33967) (w:=14850) (y:=4251) (m:=31819) (e:=893) (δ:=23902057038794770) (by decide +kernel) (by omega) (by omega)
    by_cases h1328710 : j ≤ 1328710
    · exact interval_sound (i:=1322711) (l:=1328710) (a:=33931) (w:=14849) (y:=4217) (m:=31822) (e:=893) (δ:=23904177726827247) (by decide +kernel) (by omega) (by omega)
    by_cases h1334710 : j ≤ 1334710
    · exact interval_sound (i:=1328711) (l:=1334710) (a:=33862) (w:=14831) (y:=4200) (m:=31794) (e:=892) (δ:=23806587948236020) (by decide +kernel) (by omega) (by omega)
    by_cases h1341960 : j ≤ 1341960
    · exact interval_sound (i:=1334711) (l:=1341960) (a:=33678) (w:=14841) (y:=4151) (m:=31687) (e:=891) (δ:=23654429860874069) (by decide +kernel) (by omega) (by omega)
    by_cases h1349210 : j ≤ 1349210
    · exact interval_sound (i:=1341961) (l:=1349210) (a:=33598) (w:=14850) (y:=4108) (m:=31665) (e:=891) (δ:=23642730420215848) (by decide +kernel) (by omega) (by omega)
    by_cases h1356460 : j ≤ 1356460
    · exact interval_sound (i:=1349211) (l:=1356460) (a:=33626) (w:=14857) (y:=4099) (m:=31729) (e:=892) (δ:=23770201765291784) (by decide +kernel) (by omega) (by omega)
    by_cases h1363710 : j ≤ 1363710
    · exact interval_sound (i:=1356461) (l:=1363710) (a:=33522) (w:=14846) (y:=4067) (m:=31681) (e:=891) (δ:=23658732339870852) (by decide +kernel) (by omega) (by omega)
    by_cases h1367210 : j ≤ 1367210
    · exact interval_sound (i:=1363711) (l:=1367210) (a:=33449) (w:=14833) (y:=4047) (m:=31637) (e:=890) (δ:=23548690516600258) (by decide +kernel) (by omega) (by omega)
    by_cases h1370710 : j ≤ 1370710
    · exact interval_sound (i:=1367211) (l:=1370710) (a:=33414) (w:=14788) (y:=4031) (m:=31613) (e:=888) (δ:=23386236302292010) (by decide +kernel) (by omega) (by omega)
    by_cases h1374210 : j ≤ 1374210
    · exact interval_sound (i:=1370711) (l:=1374210) (a:=33456) (w:=14846) (y:=4025) (m:=31685) (e:=891) (δ:=23665704446444000) (by decide +kernel) (by omega) (by omega)
    by_cases h1377710 : j ≤ 1377710
    · exact interval_sound (i:=1374211) (l:=1377710) (a:=33477) (w:=14863) (y:=4016) (m:=31726) (e:=892) (δ:=23783421281794682) (by decide +kernel) (by omega) (by omega)
    by_cases h1379710 : j ≤ 1379710
    · exact interval_sound (i:=1377711) (l:=1379710) (a:=33545) (w:=14846) (y:=4017) (m:=31786) (e:=892) (δ:=23839452132652672) (by decide +kernel) (by omega) (by omega)
    by_cases h1381710 : j ≤ 1381710
    · exact interval_sound (i:=1379711) (l:=1381710) (a:=33405) (w:=14779) (y:=4032) (m:=31589) (e:=879) (δ:=23444939638178930) (by decide +kernel) (by omega) (by omega)
    by_cases h1383710 : j ≤ 1383710
    · exact interval_sound (i:=1381711) (l:=1383710) (a:=36167) (w:=16049) (y:=4585) (m:=33853) (e:=907) (δ:=32449548426368850) (by decide +kernel) (by omega) (by omega)
    exact interval_sound (i:=1383711) (l:=1385710) (a:=33744) (w:=14928) (y:=3994) (m:=31673) (e:=856) (δ:=24445183300391015) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 8000000 in
theorem remainder (hi : 1385711 ≤ j) (hl : j ≤ 2497222) :
    usable 131071 10 4 19900000000000000 j :=
  schedule_sound (xs:=[
    ⟨32347,14373,30319,813,1391531,20891737783538879⟩,
    ⟨34974,15408,32818,876,1397351,28179243637061457⟩,
    ⟨18653,8218,17503,466,1408991,2283693218737116⟩,
    ⟨28466,13446,27166,745,1441617,14540950647145319⟩,
    ⟨19750,9338,18891,515,1474242,3402546912711153⟩,
    ⟨21340,10162,20722,565,1530138,4842975780074514⟩,
    ⟨9816,4675,9574,259,1586034,219711441500379⟩,
    ⟨2074,1064,2048,55,1662604,525924584562⟩,
    ⟨2271,1165,2242,58,1739173,772952930599⟩,
    ⟨1278,730,1297,34,1863696,101391797514⟩,
    ⟨1629,931,1654,41,1988219,278181487773⟩,
    ⟨886,583,936,23,2206486,35335355138⟩,
    ⟨1078,710,1140,26,2424753,81919199636⟩,
    ⟨16116,8312,15688,273,2497222,2513742188362465⟩]) (by decide +kernel) hi hl

end Scalar7109.Biv
end
end

section

noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Scalar7109.Census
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

open Aster71.Bevel Aster71.Bevel.Flat

theorem slope_cost (h : Rich fam jets R H n) (g : Source ρ fam R E)
    (hd : Fits fam d) (hd' : d=131071) (hl : altitude d H≤1385710)
    (hm : meter H.totalDegree (Raw.index H) a w j (topSlope H) m e δ=true)
    (hg : advantage H.totalDegree (Raw.index H) a w j (topSlope H) d
       (limitAt d (altitude d H) m e) (altitude d H) δ) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (a+H.totalDegree) (w+Raw.index H) := by
  choose μ hμ using fun i => precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
  have ha : Aster71.Raw.Atom R H := ⟨h.prime,h.divides,h.positive⟩
  have ht : ∀ i,Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i) :=
    fun i => ⟨(hμ i).divides,(hμ i).next⟩
  obtain ⟨F,hF,hn,he⟩ := Aster71.Bevel.Flat.separate ha ht IRSProfile.card_index (grid_inj ρ) hd' hl hm hg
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

theorem slope_reject (g : Source ρ fam R E) (h : Rich fam jets R H 19900000000000000)
    (hb : H.totalDegree=10) (hu : Raw.index H=4) (hd : Fits fam 131071) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178373 ≤ altitude 131071 H
  · have h₁ := (tall_cost h g he (le_refl 131071) hd).le
    rw [hb,hu] at h₁
    exact (Tests.Below.sound (b:=10) (u:=4) (a:=91+10) (w:=37+4)
      (n:=19900000000000000) (by decide +kernel)).not_ge h₁
  have hl := altitude_degree 131071 h.prime.ne_zero
  by_cases hsmall : altitude 131071 H ≤ 1385710
  · have hs := slope_range H
    change H.totalDegree ≤ topSlope H ∧ topSlope H ≤ H.totalDegree + Raw.index H at hs
    have hx := Biv.slopes (r:=topSlope H) (by omega) (by omega) (by omega) hsmall
    have hx : Biv.canCut H.totalDegree (Raw.index H) 131071 (topSlope H)
        19900000000000000 (altitude 131071 H) := by rw [hb,hu];exact hx
    obtain ⟨a,w,y,m,e,δ,hm,hg,hc⟩ := hx
    exact hc.sound.not_ge (slope_cost h g hd rfl hsmall hm hg).le
  have hx := Biv.remainder (j:=altitude 131071 H) (by omega) (by omega)
  have hx : Biv.usable 131071 H.totalDegree (Raw.index H) 19900000000000000
      (altitude 131071 H) := by rw [hb,hu];exact hx
  obtain ⟨a,w,m,e,δ,hm,hg,hc⟩ := hx
  exact hc.sound.not_ge (grid_cost h g hd hm hg).le

end Scalar7109.Contact
end
end

noncomputable section
namespace Scalar7109
open Koala73.Protocol
open Scalar7109.Layers Scalar7109.Contact
open scoped Classical
set_option maxHeartbeats 1500000 in
theorem scalar_false (fam : Family) (hcount : 24260000000000000 = fam.labels.card)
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
  refine Raw.scalar_exclusion hF g Tests.complete ?_ ?_ ?_
  · intro H h hb hu
    exact Contact.slope_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz => hdeg hz)
  · intro H h hb hu
    refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz => hdeg hz)
    rw [hb,hu]
    exact Biv.terminal11
  · intro H h hb hu
    refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz => hdeg hz)
    rw [hb,hu]
    exact Biv.terminal5

end Scalar7109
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
abbrev mereScalarCap : ℕ := 24259999999999999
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
  have hm : ∀ x ∈ t, 178373 ≤ (marks w (g x)).card :=
    fun x hx => (hs' _ (hg x hx)).2
  let fam : Aster71.Family := ⟨w,g,t,by rw [ht]; decide,hm,
    fun {x} hx => (hd x hx).trans (by decide),hn⟩
  exact Scalar7109.scalar_false fam ht.symm (fun {x} hx => hd x hx)
end Koala7101.Protocol
end
