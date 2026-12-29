import ProximityPrize.SubmissionLower.ScalarSection
import ProximityPrize.SubmissionLower.ScalarPrism
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import ProximityPrize.SubmissionLower.Upper7101
import ProximityPrize.SubmissionLower.ScalarGrid
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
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
  d≤178334 ∧ e*(L+178334-d)+L≤m*178334

theorem allowed.mono (h : allowed d L m e) (hi : i≤L) : allowed d i m e := by
  exact ⟨h.1,(Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (Nat.add_le_add_right hi _) _)) hi).trans h.2⟩

theorem allowed.fee (h : allowed d L m e) : e*(L+178334-d)≤m*178334 :=
  (Nat.le_add_right _ _).trans h.2

theorem allowed.limit (h : allowed d L m e) : L≤Contact.limitAt d L m e := by
  have := h.2
  unfold Contact.limitAt
  omega

theorem OnLine.limits (h : OnLine p q i j l) (g : OnLine p q a b c)
    (hi : allowed a i m e) (hj : allowed b j m e) (hl : allowed c l m e) :
    OnLine p q (Contact.limitAt a i m e) (Contact.limitAt b j m e) (Contact.limitAt c l m e) := by
  have he := (h.add (OnLine.fixed p q 178334)).sub g (hi.1.trans (Nat.le_add_left _ _))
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
  decide (d≤178334 ∧ e*(j+178334-d)+j ≤ m*178334 ∧ Tests.Below b u (a+b) (w+u) n) &&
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
  | i,[] => decide ((b+u)*178334 < i)
  | i,x::xs => x.passes d b u n i && schedule d b u n (x.high+1) xs

theorem schedule_sound {xs : List Step} (h : schedule d b u n i xs=true)
    (hi : i≤L) (hl : L≤(b+u)*178334) : usable d b u n L := by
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
  decide (Tests.Below b u (95+b) (38+u) n) && schedule d b u n (d*b) xs

theorem grid_sound {xs : List Step} (h : gridTest d b u n xs=true) :
    Contact.GridCertificate d b u n := by
  rw [gridTest,Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1,fun _ hi hl => schedule_sound h.2 hi hl⟩

end Scalar7109.Biv
end
end

namespace Scalar7109.Biv
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 24000 in
theorem terminal11 : Contact.GridCertificate 131071 11 4 20285000000000000 :=
  grid_sound (xs:=[
    ⟨16695,7708,16055,433,1497380,1681338639402213⟩,
    ⟨16695,7708,16155,433,1552979,1707133795903355⟩,
    ⟨11485,5635,11356,307,1606841,450089581605496⟩,
    ⟨11485,5635,11359,306,1660703,451271104291576⟩,
    ⟨6992,3723,7070,186,1823776,77789248377041⟩,
    ⟨1955,1127,2033,51,2080740,609740297966⟩,
    ⟨8114,5396,8767,204,2447913,276427476953983⟩,
    ⟨1829,1054,1920,39,2672781,548554471788⟩,
    ⟨6052,3956,4557,7,2675010,87824682932586⟩]) (by decide +kernel)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 24000 in
theorem terminal5 : Contact.GridCertificate 131071 5 5 20285000000000000 :=
  grid_sound (xs:=[
    ⟨15910,5740,13582,353,911351,771236825025002⟩,
    ⟨8014,3079,6945,180,1011260,57629093475859⟩,
    ⟨14268,5361,12429,310,1048761,569100551408977⟩,
    ⟨14268,5361,12453,309,1086261,572479448730753⟩,
    ⟨6276,2517,5550,140,1161262,24776811606375⟩,
    ⟨8045,3080,7129,173,1219855,62397642086515⟩,
    ⟨3011,1196,2685,64,1294856,1342225090835⟩,
    ⟨4629,1871,4183,100,1367512,7957306830306⟩,
    ⟨16691,7071,15239,361,1435480,1513591824506522⟩,
    ⟨12239,5057,11238,259,1514745,426453318872824⟩,
    ⟨2506,1117,2354,56,1616982,897684301596⟩,
    ⟨2427,1030,2267,50,1717703,735067944766⟩,
    ⟨9159,4224,8500,175,1783340,181121940846965⟩]) (by decide +kernel)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 24000 in
theorem terminal6 : Contact.GridCertificate 131071 6 5 20285000000000000 :=
  grid_sound (xs:=[
    ⟨21797,8122,18902,485,1016162,2993973446084022⟩,
    ⟨18170,6606,15783,379,1104765,1417046091576556⟩,
    ⟨25905,9875,22874,555,1191984,6604349216877394⟩,
    ⟨3500,1375,3108,74,1266985,2379477652652⟩,
    ⟨9595,3682,8585,199,1341986,131789213264331⟩,
    ⟨4179,1732,3820,92,1425498,5664468913604⟩,
    ⟨14776,6377,13628,322,1500499,985416494580335⟩,
    ⟨11962,5256,11187,265,1581534,450286833440872⟩,
    ⟨4646,2165,4373,102,1654190,11773401181062⟩,
    ⟨21385,9539,20267,461,1726846,4967075175301144⟩,
    ⟨4239,1986,4053,90,1851825,8733184993974⟩,
    ⟨26562,12388,25808,564,1957414,13883110494352044⟩,
    ⟨23601,12821,18257,81,1961674,11799149716030285⟩]) (by decide +kernel)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 24000 in
theorem terminal12 : Contact.GridCertificate 131071 12 4 20285000000000000 :=
  grid_sound (xs:=[
    ⟨11194,5629,11196,289,1798557,449427968751378⟩,
    ⟨2544,1508,2631,66,2057296,1840177917953⟩,
    ⟨2485,1392,2592,58,2380209,1627286781430⟩,
    ⟨4853,3200,5290,112,2766376,37818927723500⟩,
    ⟨2304,1392,2329,40,2850472,1620868975506⟩,
    ⟨22810,12739,19643,177,2853344,13277825831191802⟩]) (by decide +kernel)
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
  decide ((d≤178334 ∧ e*(l+178334-d)+l≤m*178334) ∧ d*a≤Contact.limitAt d l m e ∧ Tests.Below b u (a+b) (w+u) n) &&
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


variable {rare : Bool}

def pairTest (rare : Bool) (G r i l a w zCap P y m e δ f U : ℕ) :=
  decide ((131071≤178334 ∧ e*(l+178334-131071)+l≤m*178334) ∧
    131071*a≤Contact.limitAt 131071 l m e ∧ Tests.Below 10 4 (a+10) (w+4) 20285000000000000) &&
  Four.ticket rare a w zCap P y G r m e U f l δ &&
  Four.volumeTest a w zCap P y G r (Contact.limitAt 131071 i m e) i δ &&
  Four.volumeTest a w zCap P y G r (Contact.limitAt 131071 l m e) l δ

def canPair (rare : Bool) (G r j : ℕ) := ∃ a w zCap P y m e U f δ,
    Four.ticket rare a w zCap P y G r m e U f j δ=true ∧
    Four.advantage a w zCap P y G r (Contact.limitAt 131071 j m e) j δ ∧
    Tests.Below 10 4 (a+10) (w+4) 20285000000000000

theorem pair_sound (h : pairTest rare G r i l a w zCap P y m e δ f U=true)
    (hi : i≤j) (hl : j≤l) : canPair rare G r j := by
  simp only [pairTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₃,hd,hb⟩,hm⟩,h₁⟩,h₂⟩ := h
  change allowed 131071 l m e at h₃
  refine ⟨a,w,zCap,P,y,m,e,U,f,δ,?_,?_,hb⟩
  · rw [Four.ticket,Bool.and_eq_true,decide_eq_true_eq] at hm ⊢
    refine ⟨hm.1,hm.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right f ?_) _)⟩
    exact Four.credit_mono hl G r
  obtain ⟨p,q,hp,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hj := h₃.mono hl
  have hx := hg.limits (OnLine.fixed p q 131071) ha hj h₃
  have he := hx.sub hg ha.limit hj.limit h₃.limit
  have ht {k : ℕ} (hk : k≤l) : 131071*a≤Contact.limitAt 131071 k m e :=
    hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.add_le_add_right hk _) _)) _)
  have hr := (OnLine.fixed p q (262144*δ)).below.add
    (he.pairHi (a-10) (w-4) (zCap-1) (P-r) (a+w-y-G) 131071)
  exact hr.strict (hx.pairEq (w:=w) zCap P (a+w-y) (ht (hi.trans hl)) (ht hl) hd) hp
    (Four.volume_sound h₁) (Four.volume_sound h₂)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem low10p1s0 (hi : 1310710 ≤ j) (hl : j ≤ 1323176) : canPair false 10 1 j := by
  by_cases h1311309 : j ≤ 1311309
  · exact pair_sound (i:=1310710) (l:=1311309) (a:=35267) (w:=15858) (zCap:=4420) (P:=7406) (y:=5430) (m:=32731) (e:=894) (δ:=28987416929936360) (f:=125883377299718) (U:=29043698147840571) (by decide +kernel) (by omega) (by omega)
  by_cases h1312209 : j ≤ 1312209
  · exact pair_sound (i:=1311310) (l:=1312209) (a:=35880) (w:=16133) (zCap:=4495) (P:=7504) (y:=5543) (m:=33308) (e:=910) (δ:=31047934248075101) (f:=134889696635401) (U:=31107547442100539) (by decide +kernel) (by omega) (by omega)
  by_cases h1313559 : j ≤ 1313559
  · exact pair_sound (i:=1312210) (l:=1313559) (a:=34065) (w:=15318) (zCap:=4268) (P:=7131) (y:=5255) (m:=31630) (e:=864) (δ:=25246891381146587) (f:=109604522494751) (U:=25294483368687823) (by decide +kernel) (by omega) (by omega)
  by_cases h1315584 : j ≤ 1315584
  · exact pair_sound (i:=1313560) (l:=1315584) (a:=36428) (w:=16379) (zCap:=4563) (P:=7631) (y:=5606) (m:=33835) (e:=924) (δ:=33038370376473422) (f:=143241766561143) (U:=33098908142264523) (by decide +kernel) (by omega) (by omega)
  by_cases h1318621 : j ≤ 1318621
  · exact pair_sound (i:=1315585) (l:=1318621) (a:=35487) (w:=15978) (zCap:=4452) (P:=7445) (y:=5449) (m:=32983) (e:=901) (δ:=29876500495838398) (f:=129597746364733) (U:=29929020053742874) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1318622) (l:=1323176) (a:=35369) (w:=15940) (zCap:=4447) (P:=7413) (y:=5428) (m:=32904) (e:=899) (δ:=29588305892565982) (f:=128300087495843) (U:=29636955325691189) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem low10p1s6 (hi : 1323177 ≤ j) (hl : j ≤ 1388772) : canPair false 10 1 j := by
  by_cases h1330008 : j ≤ 1330008
  · exact pair_sound (i:=1323177) (l:=1330008) (a:=31481) (w:=14202) (zCap:=3957) (P:=6604) (y:=4788) (m:=29324) (e:=801) (δ:=18658361191501099) (f:=80754981781068) (U:=18685825290968290) (by decide +kernel) (by omega) (by omega)
  by_cases h1340256 : j ≤ 1340256
  · exact pair_sound (i:=1330009) (l:=1340256) (a:=35769) (w:=16248) (zCap:=4643) (P:=7579) (y:=5503) (m:=33572) (e:=936) (δ:=31737526388756828) (f:=87430706499557) (U:=31762133951608710) (by decide +kernel) (by omega) (by omega)
  by_cases h1355628 : j ≤ 1355628
  · exact pair_sound (i:=1340257) (l:=1355628) (a:=35986) (w:=16402) (zCap:=4600) (P:=7650) (y:=5487) (m:=34182) (e:=983) (δ:=32908210562143924) (f:=5582173080) (U:=32908211642254722) (by decide +kernel) (by omega) (by omega)
  by_cases h1367157 : j ≤ 1367157
  · exact pair_sound (i:=1355629) (l:=1367157) (a:=35440) (w:=16262) (zCap:=4568) (P:=7571) (y:=5476) (m:=33765) (e:=973) (δ:=31527516939235311) (f:=1786692605) (U:=31527517167083874) (by decide +kernel) (by omega) (by omega)
  by_cases h1375803 : j ≤ 1375803
  · exact pair_sound (i:=1367158) (l:=1375803) (a:=35268) (w:=16319) (zCap:=4931) (P:=7633) (y:=5548) (m:=33215) (e:=914) (δ:=31700285594648466) (f:=134870211523380) (U:=31710812554632214) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1375804) (l:=1388772) (a:=34789) (w:=16113) (zCap:=4547) (P:=7491) (y:=5408) (m:=33316) (e:=962) (δ:=30107924474607409) (f:=2340663500) (U:=30107924483598834) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem low10p1s12 (hi : 1388773 ≤ j) (hl : j ≤ 1389339) : canPair false 10 1 j := by
  exact pair_sound (i:=1388773) (l:=1389339) (a:=31553) (w:=14824) (zCap:=4569) (P:=6901) (y:=5138) (m:=29829) (e:=824) (δ:=21071882313339155) (f:=93574796148374) (U:=21071938355983637) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem low10p1 (hi : 1310710 ≤ j) (hl : j ≤ 1389339) : canPair false 10 1 j := by
  by_cases h1323176 : j ≤ 1323176
  · exact low10p1s0 (by omega) h1323176
  by_cases h1388772 : j ≤ 1388772
  · exact low10p1s6 (by omega) h1388772
  exact low10p1s12 (by omega) hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem low11p1s0 (hi : 1310710 ≤ j) (hl : j ≤ 1323176) : canPair false 11 1 j := by
  by_cases h1311309 : j ≤ 1311309
  · exact pair_sound (i:=1310710) (l:=1311309) (a:=28705) (w:=12817) (zCap:=3562) (P:=5975) (y:=4525) (m:=26613) (e:=724) (δ:=12539401719893414) (f:=53850145372253) (U:=12563477589407569) (by decide +kernel) (by omega) (by omega)
  by_cases h1312209 : j ≤ 1312209
  · exact pair_sound (i:=1311310) (l:=1312209) (a:=28704) (w:=12817) (zCap:=3561) (P:=5979) (y:=4521) (m:=26616) (e:=724) (δ:=12543896131184927) (f:=53839189792640) (U:=12567689839283746) (by decide +kernel) (by omega) (by omega)
  by_cases h1313559 : j ≤ 1313559
  · exact pair_sound (i:=1312210) (l:=1313559) (a:=28698) (w:=12814) (zCap:=3560) (P:=5971) (y:=4513) (m:=26617) (e:=724) (δ:=12537760609626606) (f:=53792390902505) (U:=12561118101994386) (by decide +kernel) (by omega) (by omega)
  by_cases h1315584 : j ≤ 1315584
  · exact pair_sound (i:=1313560) (l:=1315584) (a:=28359) (w:=12683) (zCap:=3527) (P:=5926) (y:=4467) (m:=26315) (e:=716) (δ:=12009610566668825) (f:=51568958654981) (U:=12031404974934612) (by decide +kernel) (by omega) (by omega)
  by_cases h1318621 : j ≤ 1318621
  · exact pair_sound (i:=1315585) (l:=1318621) (a:=26192) (w:=11728) (zCap:=3262) (P:=5468) (y:=4123) (m:=24321) (e:=662) (δ:=8768825868938039) (f:=37683361188324) (U:=8784097071759695) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1318622) (l:=1323176) (a:=35895) (w:=16053) (zCap:=4442) (P:=7498) (y:=5592) (m:=33352) (e:=907) (δ:=30904046526300773) (f:=132225816565820) (U:=30954184535915561) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem low11p1s6 (hi : 1323177 ≤ j) (hl : j ≤ 1352130) : canPair false 11 1 j := by
  by_cases h1326592 : j ≤ 1326592
  · exact pair_sound (i:=1323177) (l:=1326592) (a:=35975) (w:=16137) (zCap:=4487) (P:=7519) (y:=5641) (m:=33459) (e:=911) (δ:=31417140126117643) (f:=134868675794346) (U:=31465644055819881) (by decide +kernel) (by omega) (by omega)
  by_cases h1331716 : j ≤ 1331716
  · exact pair_sound (i:=1326593) (l:=1331716) (a:=34064) (w:=15349) (zCap:=4281) (P:=7158) (y:=5372) (m:=31725) (e:=865) (δ:=25550495271431656) (f:=110124919740364) (U:=25586871564328834) (by decide +kernel) (by omega) (by omega)
  by_cases h1335559 : j ≤ 1335559
  · exact pair_sound (i:=1331717) (l:=1335559) (a:=35320) (w:=15903) (zCap:=4427) (P:=7405) (y:=5546) (m:=32915) (e:=897) (δ:=29522975688453320) (f:=126911125872679) (U:=29562106263903877) (by decide +kernel) (by omega) (by omega)
  by_cases h1341323 : j ≤ 1341323
  · exact pair_sound (i:=1335560) (l:=1341323) (a:=32690) (w:=14770) (zCap:=4121) (P:=6888) (y:=5123) (m:=30505) (e:=832) (δ:=21877437896418348) (f:=94230373445653) (U:=21903384103791702) (by decide +kernel) (by omega) (by omega)
  by_cases h1345646 : j ≤ 1345646
  · exact pair_sound (i:=1341324) (l:=1345646) (a:=35792) (w:=16163) (zCap:=4501) (P:=7547) (y:=5605) (m:=33422) (e:=911) (δ:=31459405882127257) (f:=135061160390199) (U:=31493253607015083) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1345647) (l:=1352130) (a:=32359) (w:=14667) (zCap:=4093) (P:=6823) (y:=5077) (m:=30265) (e:=826) (δ:=21227550545545363) (f:=91406460291601) (U:=21247066611457689) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem low11p1s12 (hi : 1352131 ≤ j) (hl : j ≤ 1381595) : canPair false 11 1 j := by
  by_cases h1356993 : j ≤ 1356993
  · exact pair_sound (i:=1352131) (l:=1356993) (a:=33442) (w:=15163) (zCap:=4226) (P:=7067) (y:=5209) (m:=31304) (e:=854) (δ:=24282963256971076) (f:=104339440210540) (U:=24302337442882972) (by decide +kernel) (by omega) (by omega)
  by_cases h1360640 : j ≤ 1360640
  · exact pair_sound (i:=1356994) (l:=1360640) (a:=31374) (w:=14244) (zCap:=3970) (P:=6639) (y:=4913) (m:=29391) (e:=802) (δ:=18889126856230282) (f:=81174587776895) (U:=18902505564363600) (by decide +kernel) (by omega) (by omega)
  by_cases h1366110 : j ≤ 1366110
  · exact pair_sound (i:=1360641) (l:=1366110) (a:=32736) (w:=14878) (zCap:=4146) (P:=6912) (y:=5108) (m:=30702) (e:=838) (δ:=22477811714310174) (f:=96533217555151) (U:=22490700289346910) (by decide +kernel) (by omega) (by omega)
  by_cases h1370212 : j ≤ 1370212
  · exact pair_sound (i:=1366111) (l:=1370212) (a:=25731) (w:=11704) (zCap:=3260) (P:=5447) (y:=4013) (m:=24150) (e:=659) (δ:=8610280940714241) (f:=36930087622496) (U:=8614344822541199) (by decide +kernel) (by omega) (by omega)
  by_cases h1376365 : j ≤ 1376365
  · exact pair_sound (i:=1370213) (l:=1376365) (a:=25749) (w:=11817) (zCap:=3579) (P:=5542) (y:=4074) (m:=24210) (e:=662) (δ:=8865114218735366) (f:=38268372290899) (U:=8867978098616663) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1376366) (l:=1381595) (a:=29887) (w:=13625) (zCap:=3793) (P:=6358) (y:=4634) (m:=28112) (e:=767) (δ:=15820989278407389) (f:=67663573919098) (U:=15824028078668884) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem low11p1s18 (hi : 1381596 ≤ j) (hl : j ≤ 1389339) : canPair false 11 1 j := by
  by_cases h1385517 : j ≤ 1385517
  · exact pair_sound (i:=1381596) (l:=1385517) (a:=29558) (w:=13645) (zCap:=4129) (P:=6400) (y:=4710) (m:=27855) (e:=763) (δ:=15637873215207138) (f:=67767812337935) (U:=15639395860831948) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1385518) (l:=1389339) (a:=28346) (w:=13084) (zCap:=3983) (P:=6124) (y:=4501) (m:=26731) (e:=732) (δ:=13243979778335541) (f:=57272240854271) (U:=13244014079108452) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem low11p1 (hi : 1310710 ≤ j) (hl : j ≤ 1389339) : canPair false 11 1 j := by
  by_cases h1323176 : j ≤ 1323176
  · exact low11p1s0 (by omega) h1323176
  by_cases h1352130 : j ≤ 1352130
  · exact low11p1s6 (by omega) h1352130
  by_cases h1381595 : j ≤ 1381595
  · exact low11p1s12 (by omega) h1381595
  exact low11p1s18 (by omega) hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem low12p1s0 (hi : 1310710 ≤ j) (hl : j ≤ 1312659) : canPair false 12 1 j := by
  by_cases h1311009 : j ≤ 1311009
  · exact pair_sound (i:=1310710) (l:=1311009) (a:=33028) (w:=14660) (zCap:=4049) (P:=6847) (y:=5542) (m:=30589) (e:=829) (δ:=21708775643081485) (f:=92088960815389) (U:=21750105791465015) (by decide +kernel) (by omega) (by omega)
  by_cases h1311309 : j ≤ 1311309
  · exact pair_sound (i:=1311010) (l:=1311309) (a:=32429) (w:=14393) (zCap:=3982) (P:=6718) (y:=5440) (m:=30036) (e:=814) (δ:=20176857813829356) (f:=85579601053937) (U:=20215119610409569) (by decide +kernel) (by omega) (by omega)
  by_cases h1311609 : j ≤ 1311609
  · exact pair_sound (i:=1311310) (l:=1311609) (a:=32462) (w:=14413) (zCap:=3987) (P:=6728) (y:=5445) (m:=30069) (e:=815) (δ:=20276572040595115) (f:=86041629672037) (U:=20314892705372755) (by decide +kernel) (by omega) (by omega)
  by_cases h1311909 : j ≤ 1311909
  · exact pair_sound (i:=1311610) (l:=1311909) (a:=31685) (w:=14085) (zCap:=3908) (P:=6577) (y:=5331) (m:=29355) (e:=796) (δ:=18457248814138907) (f:=78443343939404) (U:=18492050746614342) (by decide +kernel) (by omega) (by omega)
  by_cases h1312209 : j ≤ 1312209
  · exact pair_sound (i:=1311910) (l:=1312209) (a:=31929) (w:=14185) (zCap:=3933) (P:=6615) (y:=5363) (m:=29581) (e:=802) (δ:=19006832687260611) (f:=80718129704571) (U:=19042505282332533) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1312210) (l:=1312659) (a:=31231) (w:=13860) (zCap:=3840) (P:=6467) (y:=5228) (m:=28933) (e:=784) (δ:=17364053532565685) (f:=73597759149359) (U:=17396389840493944) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem low12p1s6 (hi : 1312660 ≤ j) (hl : j ≤ 1316596) : canPair false 12 1 j := by
  by_cases h1313109 : j ≤ 1313109
  · exact pair_sound (i:=1312660) (l:=1313109) (a:=31369) (w:=13939) (zCap:=3865) (P:=6507) (y:=5263) (m:=29067) (e:=788) (δ:=17724484521174933) (f:=75245084682395) (U:=17757350856800785) (by decide +kernel) (by omega) (by omega)
  by_cases h1313559 : j ≤ 1313559
  · exact pair_sound (i:=1313110) (l:=1313559) (a:=31430) (w:=13945) (zCap:=3861) (P:=6503) (y:=5251) (m:=29121) (e:=789) (δ:=17805954066763187) (f:=75427157733120) (U:=17838705711215426) (by decide +kernel) (by omega) (by omega)
  by_cases h1314234 : j ≤ 1314234
  · exact pair_sound (i:=1313560) (l:=1314234) (a:=31346) (w:=13912) (zCap:=3853) (P:=6493) (y:=5236) (m:=29047) (e:=787) (δ:=17634349669731584) (f:=74703613762147) (U:=17666498463840786) (by decide +kernel) (by omega) (by omega)
  by_cases h1314909 : j ≤ 1314909
  · exact pair_sound (i:=1314235) (l:=1314909) (a:=31298) (w:=13894) (zCap:=3848) (P:=6480) (y:=5225) (m:=29007) (e:=786) (δ:=17538256951535918) (f:=74308357960519) (U:=17569948781357321) (by decide +kernel) (by omega) (by omega)
  by_cases h1315584 : j ≤ 1315584
  · exact pair_sound (i:=1314910) (l:=1315584) (a:=31323) (w:=13916) (zCap:=3856) (P:=6491) (y:=5236) (m:=29036) (e:=787) (δ:=17628203348472676) (f:=74749421953834) (U:=17659794434703309) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1315585) (l:=1316596) (a:=32033) (w:=14236) (zCap:=3945) (P:=6645) (y:=5350) (m:=29700) (e:=805) (δ:=19303945038712823) (f:=81854245519661) (U:=19338064817392399) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem low12p1s12 (hi : 1316597 ≤ j) (hl : j ≤ 1325007) : canPair false 12 1 j := by
  by_cases h1317608 : j ≤ 1317608
  · exact pair_sound (i:=1316597) (l:=1317608) (a:=32334) (w:=14378) (zCap:=3985) (P:=6702) (y:=5400) (m:=29987) (e:=813) (δ:=20068247181752131) (f:=85162232005837) (U:=20103252697748396) (by decide +kernel) (by omega) (by omega)
  by_cases h1319126 : j ≤ 1319126
  · exact pair_sound (i:=1317609) (l:=1319126) (a:=35379) (w:=15744) (zCap:=4365) (P:=7347) (y:=5907) (m:=32822) (e:=890) (δ:=28831202319862020) (f:=122362885085051) (U:=28880436129017411) (by decide +kernel) (by omega) (by omega)
  by_cases h1320644 : j ≤ 1320644
  · exact pair_sound (i:=1319127) (l:=1320644) (a:=36580) (w:=16305) (zCap:=4525) (P:=7621) (y:=6118) (m:=33950) (e:=921) (δ:=33088459779253852) (f:=140656950100125) (U:=33143832614769380) (by decide +kernel) (by omega) (by omega)
  by_cases h1322162 : j ≤ 1322162
  · exact pair_sound (i:=1320645) (l:=1322162) (a:=36612) (w:=16321) (zCap:=4527) (P:=7627) (y:=6112) (m:=33989) (e:=922) (δ:=33229571953463849) (f:=141197403830776) (U:=33283931101067492) (by decide +kernel) (by omega) (by omega)
  by_cases h1323300 : j ≤ 1323300
  · exact pair_sound (i:=1322163) (l:=1323300) (a:=34607) (w:=15436) (zCap:=4284) (P:=7200) (y:=5774) (m:=32137) (e:=872) (δ:=26565450241661925) (f:=112961427151330) (U:=26608203339176341) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1323301) (l:=1325007) (a:=35089) (w:=15647) (zCap:=4341) (P:=7313) (y:=5838) (m:=32592) (e:=884) (δ:=28087088761179237) (f:=119236010119319) (U:=28131052218508349) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem low12p1s18 (hi : 1325008 ≤ j) (hl : j ≤ 1335347) : canPair false 12 1 j := by
  by_cases h1326287 : j ≤ 1326287
  · exact pair_sound (i:=1325008) (l:=1326287) (a:=27406) (w:=12232) (zCap:=3395) (P:=5696) (y:=4560) (m:=25465) (e:=691) (δ:=10472782419371415) (f:=44531853476185) (U:=10488875578623834) (by decide +kernel) (by omega) (by omega)
  by_cases h1328207 : j ≤ 1328207
  · exact pair_sound (i:=1326288) (l:=1328207) (a:=26214) (w:=11698) (zCap:=3244) (P:=5445) (y:=4348) (m:=24365) (e:=661) (δ:=8768958389714430) (f:=37258117317569) (U:=8782013597410220) (by decide +kernel) (by omega) (by omega)
  by_cases h1330127 : j ≤ 1330127
  · exact pair_sound (i:=1328208) (l:=1330127) (a:=34115) (w:=15245) (zCap:=4232) (P:=7110) (y:=5663) (m:=31724) (e:=861) (δ:=25252088787569631) (f:=107356615104226) (U:=25288526985006530) (by decide +kernel) (by omega) (by omega)
  by_cases h1331567 : j ≤ 1331567
  · exact pair_sound (i:=1330128) (l:=1331567) (a:=27974) (w:=12501) (zCap:=3469) (P:=5832) (y:=4634) (m:=26019) (e:=706) (δ:=11423797028752077) (f:=48540315356570) (U:=11439872267848453) (by decide +kernel) (by omega) (by omega)
  by_cases h1333727 : j ≤ 1333727
  · exact pair_sound (i:=1331568) (l:=1333727) (a:=35666) (w:=15957) (zCap:=4431) (P:=7444) (y:=5907) (m:=33191) (e:=901) (δ:=30285368181928312) (f:=128781630096863) (U:=30326425481486361) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1333728) (l:=1335347) (a:=25701) (w:=11555) (zCap:=3220) (P:=5383) (y:=4296) (m:=23937) (e:=651) (δ:=8254745537172344) (f:=35345757772232) (U:=8265686590617884) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem low12p1s24 (hi : 1335348 ≤ j) (hl : j ≤ 1349884) : canPair false 12 1 j := by
  by_cases h1337777 : j ≤ 1337777
  · exact pair_sound (i:=1335348) (l:=1337777) (a:=26255) (w:=11766) (zCap:=3269) (P:=5486) (y:=4341) (m:=24454) (e:=664) (δ:=8938141000612662) (f:=38036244092832) (U:=8949385999228668) (by decide +kernel) (by omega) (by omega)
  by_cases h1340207 : j ≤ 1340207
  · exact pair_sound (i:=1337778) (l:=1340207) (a:=32585) (w:=14623) (zCap:=4065) (P:=6817) (y:=5387) (m:=30368) (e:=825) (δ:=21287541032074197) (f:=90688934697780) (U:=21313091230713511) (by decide +kernel) (by omega) (by omega)
  by_cases h1342029 : j ≤ 1342029
  · exact pair_sound (i:=1340208) (l:=1342029) (a:=27071) (w:=12170) (zCap:=3387) (P:=5680) (y:=4482) (m:=25241) (e:=686) (δ:=10187555317384515) (f:=43462765095528) (U:=10199347152326852) (by decide +kernel) (by omega) (by omega)
  by_cases h1344762 : j ≤ 1344762
  · exact pair_sound (i:=1342030) (l:=1344762) (a:=31125) (w:=13996) (zCap:=3894) (P:=6541) (y:=5137) (m:=29035) (e:=789) (δ:=17833520541011655) (f:=75993456604984) (U:=17852949684721140) (by decide +kernel) (by omega) (by omega)
  by_cases h1346811 : j ≤ 1346811
  · exact pair_sound (i:=1344763) (l:=1346811) (a:=36413) (w:=16386) (zCap:=4559) (P:=7630) (y:=6001) (m:=33986) (e:=924) (δ:=33469801303798778) (f:=142762050475449) (U:=33504627545733952) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1346812) (l:=1349884) (a:=32271) (w:=14523) (zCap:=4039) (P:=6770) (y:=5298) (m:=30135) (e:=819) (δ:=20678344180295359) (f:=88076720558280) (U:=20698281255037515) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem low12p1s30 (hi : 1349885 ≤ j) (hl : j ≤ 1362904) : canPair false 12 1 j := by
  by_cases h1351420 : j ≤ 1351420
  · exact pair_sound (i:=1349885) (l:=1351420) (a:=32375) (w:=14605) (zCap:=4067) (P:=6793) (y:=5333) (m:=30250) (e:=823) (δ:=21059679554165189) (f:=89995141821139) (U:=21079259910434142) (by decide +kernel) (by omega) (by omega)
  by_cases h1353724 : j ≤ 1353724
  · exact pair_sound (i:=1351421) (l:=1353724) (a:=35232) (w:=15876) (zCap:=4416) (P:=7411) (y:=5769) (m:=32926) (e:=895) (δ:=29505924426351899) (f:=125644184457605) (U:=29531604547808251) (by decide +kernel) (by omega) (by omega)
  by_cases h1355452 : j ≤ 1355452
  · exact pair_sound (i:=1353725) (l:=1355452) (a:=32328) (w:=14621) (zCap:=4077) (P:=6819) (y:=5328) (m:=30234) (e:=823) (δ:=21090511506520600) (f:=90228067669208) (U:=21108060862928718) (by decide +kernel) (by omega) (by omega)
  by_cases h1358044 : j ≤ 1358044
  · exact pair_sound (i:=1355453) (l:=1358044) (a:=31149) (w:=14085) (zCap:=3925) (P:=6575) (y:=5112) (m:=29143) (e:=793) (δ:=18190807069930798) (f:=77697405004121) (U:=18204766840432083) (by decide +kernel) (by omega) (by omega)
  by_cases h1359988 : j ≤ 1359988
  · exact pair_sound (i:=1358045) (l:=1359988) (a:=34352) (w:=15505) (zCap:=4312) (P:=7230) (y:=5598) (m:=32145) (e:=874) (δ:=26820832125047449) (f:=114170130400112) (U:=26840074903335215) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1359989) (l:=1362904) (a:=36204) (w:=16386) (zCap:=4565) (P:=7620) (y:=5915) (m:=33908) (e:=923) (δ:=33309840254874461) (f:=142240318200963) (U:=33331440767673770) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem low12p1s36 (hi : 1362905 ≤ j) (hl : j ≤ 1374877) : canPair false 12 1 j := by
  by_cases h1365820 : j ≤ 1365820
  · exact pair_sound (i:=1362905) (l:=1365820) (a:=35773) (w:=16222) (zCap:=4524) (P:=7558) (y:=5849) (m:=33527) (e:=913) (δ:=31924101125083655) (f:=136462612845482) (U:=31942547294693410) (by decide +kernel) (by omega) (by omega)
  by_cases h1368298 : j ≤ 1368298
  · exact pair_sound (i:=1365821) (l:=1368298) (a:=35577) (w:=16129) (zCap:=4495) (P:=7522) (y:=5792) (m:=33356) (e:=908) (δ:=31247156220482653) (f:=133319149011934) (U:=31263287113306293) (by decide +kernel) (by omega) (by omega)
  by_cases h1369537 : j ≤ 1369537
  · exact pair_sound (i:=1368299) (l:=1369537) (a:=32140) (w:=14596) (zCap:=4071) (P:=6813) (y:=5244) (m:=30145) (e:=821) (δ:=20900071366994751) (f:=89338309402319) (U:=20910247613327885) (by decide +kernel) (by omega) (by omega)
  by_cases h1371395 : j ≤ 1371395
  · exact pair_sound (i:=1369538) (l:=1371395) (a:=35403) (w:=16090) (zCap:=4490) (P:=7504) (y:=5774) (m:=33220) (e:=905) (δ:=30838548945134691) (f:=131852682219335) (U:=30852166070324373) (by decide +kernel) (by omega) (by omega)
  by_cases h1372788 : j ≤ 1372788
  · exact pair_sound (i:=1371396) (l:=1372788) (a:=32982) (w:=14981) (zCap:=4176) (P:=6981) (y:=5360) (m:=30954) (e:=843) (δ:=23210926512186066) (f:=99110232987282) (U:=23220371973271275) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1372789) (l:=1374877) (a:=35063) (w:=15946) (zCap:=4448) (P:=7429) (y:=5700) (m:=32924) (e:=897) (δ:=29748355544176978) (f:=127131886471768) (U:=29758952131241370) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem low12p1s42 (hi : 1374878 ≤ j) (hl : j ≤ 1382181) : canPair false 12 1 j := by
  by_cases h1375921 : j ≤ 1375921
  · exact pair_sound (i:=1374878) (l:=1375921) (a:=35388) (w:=16079) (zCap:=4480) (P:=7489) (y:=5730) (m:=33232) (e:=905) (δ:=30817857797893550) (f:=131449029392706) (U:=30828028971417268) (by decide +kernel) (by omega) (by omega)
  by_cases h1377487 : j ≤ 1377487
  · exact pair_sound (i:=1375922) (l:=1377487) (a:=35761) (w:=16261) (zCap:=4533) (P:=7578) (y:=5789) (m:=33594) (e:=915) (δ:=32212518106504098) (f:=137424828046434) (U:=32221920245370571) (by decide +kernel) (by omega) (by omega)
  by_cases h1378661 : j ≤ 1378661
  · exact pair_sound (i:=1377488) (l:=1378661) (a:=33728) (w:=15366) (zCap:=4294) (P:=7154) (y:=5476) (m:=31698) (e:=864) (δ:=25603391256298435) (f:=109501208430266) (U:=25610147361893646) (by decide +kernel) (by omega) (by omega)
  by_cases h1379541 : j ≤ 1379541
  · exact pair_sound (i:=1378662) (l:=1379541) (a:=32646) (w:=14868) (zCap:=4148) (P:=6938) (y:=5291) (m:=30683) (e:=836) (δ:=22468280859799909) (f:=95952020592485) (U:=22473717838383743) (by decide +kernel) (by omega) (by omega)
  by_cases h1380861 : j ≤ 1380861
  · exact pair_sound (i:=1379542) (l:=1380861) (a:=35800) (w:=16297) (zCap:=4543) (P:=7581) (y:=5784) (m:=33656) (e:=917) (δ:=32465103151592238) (f:=138544995528100) (U:=32471907153485963) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1380862) (l:=1382181) (a:=36041) (w:=16431) (zCap:=4585) (P:=7644) (y:=5834) (m:=33896) (e:=924) (δ:=33470480891288491) (f:=143047974099439) (U:=33476425580580785) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem low12p1s48 (hi : 1382182 ≤ j) (hl : j ≤ 1386800) : canPair false 12 1 j := by
  by_cases h1382841 : j ≤ 1382841
  · exact pair_sound (i:=1382182) (l:=1382841) (a:=35710) (w:=16265) (zCap:=4546) (P:=7576) (y:=5762) (m:=33584) (e:=915) (δ:=32213464914185011) (f:=137417657247807) (U:=32218656657949439) (by decide +kernel) (by omega) (by omega)
  by_cases h1383831 : j ≤ 1383831
  · exact pair_sound (i:=1382842) (l:=1383831) (a:=35559) (w:=16217) (zCap:=4530) (P:=7540) (y:=5748) (m:=33454) (e:=912) (δ:=31760114594903885) (f:=135714581968126) (U:=31764473195770544) (by decide +kernel) (by omega) (by omega)
  by_cases h1384821 : j ≤ 1384821
  · exact pair_sound (i:=1383832) (l:=1384821) (a:=36021) (w:=16431) (zCap:=4584) (P:=7643) (y:=5817) (m:=33895) (e:=924) (δ:=33469067847743046) (f:=142967141223930) (U:=33472849487442015) (by decide +kernel) (by omega) (by omega)
  by_cases h1385316 : j ≤ 1385316
  · exact pair_sound (i:=1384822) (l:=1385316) (a:=35588) (w:=16238) (zCap:=4530) (P:=7559) (y:=5748) (m:=33491) (e:=913) (δ:=31916154745381223) (f:=136315789653105) (U:=31919374086864310) (by decide +kernel) (by omega) (by omega)
  by_cases h1386058 : j ≤ 1386058
  · exact pair_sound (i:=1385317) (l:=1386058) (a:=35712) (w:=16292) (zCap:=4558) (P:=7597) (y:=5760) (m:=33610) (e:=916) (δ:=32375662741489890) (f:=138167797233404) (U:=32378339194410236) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1386059) (l:=1386800) (a:=35575) (w:=16236) (zCap:=4531) (P:=7550) (y:=5737) (m:=33489) (e:=913) (δ:=31901182045267416) (f:=136246648252462) (U:=31903242813243494) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem low12p1s54 (hi : 1386801 ≤ j) (hl : j ≤ 1389339) : canPair false 12 1 j := by
  by_cases h1387430 : j ≤ 1387430
  · exact pair_sound (i:=1386801) (l:=1387430) (a:=35519) (w:=16195) (zCap:=4513) (P:=7544) (y:=5710) (m:=33435) (e:=911) (δ:=31649863302285437) (f:=134893207865523) (U:=31651417324074048) (by decide +kernel) (by omega) (by omega)
  by_cases h1387965 : j ≤ 1387965
  · exact pair_sound (i:=1387431) (l:=1387965) (a:=35484) (w:=16198) (zCap:=4518) (P:=7522) (y:=5717) (m:=33412) (e:=911) (δ:=31598520323196379) (f:=134948811672295) (U:=31599662124894259) (by decide +kernel) (by omega) (by omega)
  by_cases h1388419 : j ≤ 1388419
  · exact pair_sound (i:=1387966) (l:=1388419) (a:=35599) (w:=16252) (zCap:=4533) (P:=7550) (y:=5732) (m:=33523) (e:=914) (δ:=32023649665709017) (f:=136742146970773) (U:=32024451410856318) (by decide +kernel) (by omega) (by omega)
  by_cases h1388804 : j ≤ 1388804
  · exact pair_sound (i:=1388420) (l:=1388804) (a:=35561) (w:=16236) (zCap:=4528) (P:=7551) (y:=5725) (m:=33489) (e:=913) (δ:=31901617482056931) (f:=136160571144869) (U:=31902115597549667) (by decide +kernel) (by omega) (by omega)
  by_cases h1389189 : j ≤ 1389189
  · exact pair_sound (i:=1388805) (l:=1389189) (a:=35834) (w:=16362) (zCap:=4564) (P:=7616) (y:=5766) (m:=33748) (e:=920) (δ:=32907108467740776) (f:=140433504258132) (U:=32907313109459169) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1389190) (l:=1389339) (a:=34786) (w:=15879) (zCap:=4455) (P:=7387) (y:=5595) (m:=32761) (e:=893) (δ:=29218404890950955) (f:=124647285526348) (U:=29218479543141459) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem low12p1 (hi : 1310710 ≤ j) (hl : j ≤ 1389339) : canPair false 12 1 j := by
  by_cases h1312659 : j ≤ 1312659
  · exact low12p1s0 (by omega) h1312659
  by_cases h1316596 : j ≤ 1316596
  · exact low12p1s6 (by omega) h1316596
  by_cases h1325007 : j ≤ 1325007
  · exact low12p1s12 (by omega) h1325007
  by_cases h1335347 : j ≤ 1335347
  · exact low12p1s18 (by omega) h1335347
  by_cases h1349884 : j ≤ 1349884
  · exact low12p1s24 (by omega) h1349884
  by_cases h1362904 : j ≤ 1362904
  · exact low12p1s30 (by omega) h1362904
  by_cases h1374877 : j ≤ 1374877
  · exact low12p1s36 (by omega) h1374877
  by_cases h1382181 : j ≤ 1382181
  · exact low12p1s42 (by omega) h1382181
  by_cases h1386800 : j ≤ 1386800
  · exact low12p1s48 (by omega) h1386800
  exact low12p1s54 (by omega) hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem rows10p2s0 (hi : 1310710 ≤ j) (hl : j ≤ 1440000) : canPair false 10 2 j := by
  by_cases h1327709 : j ≤ 1327709
  · exact pair_sound (i:=1310710) (l:=1327709) (a:=24017) (w:=10850) (zCap:=3594) (P:=4342) (y:=3573) (m:=22556) (e:=636) (δ:=6337413666396284) (f:=0) (U:=6337413666396284) (by decide +kernel) (by omega) (by omega)
  by_cases h1353209 : j ≤ 1353209
  · exact pair_sound (i:=1327710) (l:=1353209) (a:=35612) (w:=15937) (zCap:=4432) (P:=6375) (y:=5152) (m:=33564) (e:=941) (δ:=30150615165747882) (f:=0) (U:=30150615165747882) (by decide +kernel) (by omega) (by omega)
  by_cases h1390209 : j ≤ 1390209
  · exact pair_sound (i:=1353210) (l:=1390209) (a:=34169) (w:=15469) (zCap:=4086) (P:=6188) (y:=4922) (m:=32457) (e:=911) (δ:=26425722999239133) (f:=0) (U:=26425722999239133) (by decide +kernel) (by omega) (by omega)
  by_cases h1427209 : j ≤ 1427209
  · exact pair_sound (i:=1390210) (l:=1427209) (a:=27541) (w:=12891) (zCap:=4246) (P:=5532) (y:=4246) (m:=26146) (e:=714) (δ:=12330959509748519) (f:=0) (U:=12330959509748519) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1427210) (l:=1440000) (a:=23984) (w:=11073) (zCap:=3613) (P:=4460) (y:=3532) (m:=22724) (e:=611) (δ:=6883385605048799) (f:=0) (U:=6883385605048799) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem rows10p2 (hi : 1310710 ≤ j) (hl : j ≤ 1440000) : canPair false 10 2 j := by
  exact rows10p2s0 (by omega) hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem rows11p2s0 (hi : 1310710 ≤ j) (hl : j ≤ 1440000) : canPair false 11 2 j := by
  by_cases h1327709 : j ≤ 1327709
  · exact pair_sound (i:=1310710) (l:=1327709) (a:=25487) (w:=11407) (zCap:=3444) (P:=4563) (y:=3874) (m:=23906) (e:=671) (δ:=7872649847796415) (f:=0) (U:=7872649847796415) (by decide +kernel) (by omega) (by omega)
  by_cases h1353209 : j ≤ 1353209
  · exact pair_sound (i:=1327710) (l:=1353209) (a:=35269) (w:=15883) (zCap:=5124) (P:=6354) (y:=5331) (m:=33249) (e:=933) (δ:=29576677098993615) (f:=0) (U:=29576677098993615) (by decide +kernel) (by omega) (by omega)
  by_cases h1390209 : j ≤ 1390209
  · exact pair_sound (i:=1353210) (l:=1390209) (a:=33946) (w:=15391) (zCap:=4106) (P:=6157) (y:=5022) (m:=32245) (e:=905) (δ:=25855046237901630) (f:=0) (U:=25855046237901630) (by decide +kernel) (by omega) (by omega)
  by_cases h1427209 : j ≤ 1427209
  · exact pair_sound (i:=1390210) (l:=1427209) (a:=25722) (w:=11846) (zCap:=3824) (P:=4762) (y:=3883) (m:=24313) (e:=654) (δ:=9016414442728248) (f:=0) (U:=9016414442728248) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1427210) (l:=1440000) (a:=23522) (w:=11114) (zCap:=3567) (P:=4794) (y:=3747) (m:=22393) (e:=612) (δ:=6725768999117566) (f:=0) (U:=6725768999117566) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem rows11p2 (hi : 1310710 ≤ j) (hl : j ≤ 1440000) : canPair false 11 2 j := by
  exact rows11p2s0 (by omega) hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem rows12p2s0 (hi : 1310710 ≤ j) (hl : j ≤ 1437614) : canPair false 12 2 j := by
  by_cases h1327709 : j ≤ 1327709
  · exact pair_sound (i:=1310710) (l:=1327709) (a:=34970) (w:=15554) (zCap:=5183) (P:=6222) (y:=5785) (m:=32757) (e:=915) (δ:=27602195887290985) (f:=0) (U:=27602195887290985) (by decide +kernel) (by omega) (by omega)
  by_cases h1353209 : j ≤ 1353209
  · exact pair_sound (i:=1327710) (l:=1353209) (a:=22584) (w:=10025) (zCap:=2687) (P:=4011) (y:=3569) (m:=21248) (e:=592) (δ:=4783510363007272) (f:=0) (U:=4783510363007272) (by decide +kernel) (by omega) (by omega)
  by_cases h1371709 : j ≤ 1371709
  · exact pair_sound (i:=1353210) (l:=1371709) (a:=34345) (w:=15374) (zCap:=4045) (P:=6150) (y:=5401) (m:=32452) (e:=906) (δ:=26167623702858587) (f:=0) (U:=26167623702858587) (by decide +kernel) (by omega) (by omega)
  by_cases h1385584 : j ≤ 1385584
  · exact pair_sound (i:=1371710) (l:=1385584) (a:=32792) (w:=14897) (zCap:=4070) (P:=5959) (y:=5240) (m:=31124) (e:=874) (δ:=22616747001889487) (f:=0) (U:=22616747001889487) (by decide +kernel) (by omega) (by omega)
  by_cases h1406396 : j ≤ 1406396
  · exact pair_sound (i:=1385585) (l:=1406396) (a:=35166) (w:=16121) (zCap:=5124) (P:=6449) (y:=5589) (m:=33126) (e:=893) (δ:=30944302828314695) (f:=0) (U:=30944302828314695) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1406397) (l:=1437614) (a:=27577) (w:=12728) (zCap:=4054) (P:=5135) (y:=4277) (m:=26106) (e:=701) (δ:=12019482159184866) (f:=0) (U:=12019482159184866) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem rows12p2s6 (hi : 1437615 ≤ j) (hl : j ≤ 1440000) : canPair false 12 2 j := by
  exact pair_sound (i:=1437615) (l:=1440000) (a:=29527) (w:=13632) (zCap:=4175) (P:=5529) (y:=4569) (m:=27974) (e:=752) (δ:=15816437591032715) (f:=0) (U:=15816437591032715) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem rows12p2 (hi : 1310710 ≤ j) (hl : j ≤ 1440000) : canPair false 12 2 j := by
  by_cases h1437614 : j ≤ 1437614
  · exact rows12p2s0 (by omega) h1437614
  exact rows12p2s6 (by omega) hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem rows13p1s0 (hi : 1310710 ≤ j) (hl : j ≤ 1422441) : canPair false 13 1 j := by
  by_cases h1319209 : j ≤ 1319209
  · exact pair_sound (i:=1310710) (l:=1319209) (a:=36205) (w:=16141) (zCap:=4481) (P:=7549) (y:=7549) (m:=33575) (e:=909) (δ:=31733657954039111) (f:=131680307802035) (U:=31795229388245221) (by decide +kernel) (by omega) (by omega)
  by_cases h1331959 : j ≤ 1331959
  · exact pair_sound (i:=1319210) (l:=1331959) (a:=31209) (w:=13953) (zCap:=3875) (P:=6493) (y:=6407) (m:=29017) (e:=786) (δ:=17701713337186024) (f:=73618597221837) (U:=17732555503404938) (by decide +kernel) (by omega) (by omega)
  by_cases h1351084 : j ≤ 1351084
  · exact pair_sound (i:=1331960) (l:=1351084) (a:=36494) (w:=16359) (zCap:=4535) (P:=7629) (y:=7201) (m:=34052) (e:=922) (δ:=33532939079906973) (f:=139512063450544) (U:=33581208750938546) (by decide +kernel) (by omega) (by omega)
  by_cases h1379771 : j ≤ 1379771
  · exact pair_sound (i:=1351085) (l:=1379771) (a:=30835) (w:=13948) (zCap:=3878) (P:=6488) (y:=5874) (m:=28945) (e:=785) (δ:=17609196204296624) (f:=73808022002640) (U:=17626656009062049) (by decide +kernel) (by omega) (by omega)
  by_cases h1404154 : j ≤ 1404154
  · exact pair_sound (i:=1379772) (l:=1404154) (a:=27693) (w:=12670) (zCap:=3538) (P:=5892) (y:=4990) (m:=26141) (e:=711) (δ:=11847236084267636) (f:=50251799099800) (U:=11854449390497518) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1404155) (l:=1422441) (a:=25292) (w:=11626) (zCap:=3436) (P:=5410) (y:=4323) (m:=23963) (e:=652) (δ:=8414488289147632) (f:=35589272286724) (U:=8417114203547999) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem rows13p1s6 (hi : 1422442 ≤ j) (hl : j ≤ 1440000) : canPair false 13 1 j := by
  exact pair_sound (i:=1422442) (l:=1440000) (a:=29556) (w:=13795) (zCap:=4255) (P:=6433) (y:=4918) (m:=28137) (e:=769) (δ:=16341319859235426) (f:=69802960404838) (U:=16341794631415608) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem rows13p1 (hi : 1310710 ≤ j) (hl : j ≤ 1440000) : canPair false 13 1 j := by
  by_cases h1422441 : j ≤ 1422441
  · exact rows13p1s0 (by omega) h1422441
  exact rows13p1s6 (by omega) hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem rows13p2s0 (hi : 1310710 ≤ j) (hl : j ≤ 1440000) : canPair false 13 2 j := by
  by_cases h1327709 : j ≤ 1327709
  · exact pair_sound (i:=1310710) (l:=1327709) (a:=30555) (w:=13322) (zCap:=3597) (P:=5329) (y:=5185) (m:=28194) (e:=744) (δ:=15303917574205116) (f:=59508336006053) (U:=15329813089347764) (by decide +kernel) (by omega) (by omega)
  by_cases h1353209 : j ≤ 1353209
  · exact pair_sound (i:=1327710) (l:=1353209) (a:=31649) (w:=14159) (zCap:=4622) (P:=5685) (y:=5430) (m:=29434) (e:=786) (δ:=18927954655486801) (f:=70803317980531) (U:=18951877892664869) (by decide +kernel) (by omega) (by omega)
  by_cases h1390209 : j ≤ 1390209
  · exact pair_sound (i:=1353210) (l:=1390209) (a:=35196) (w:=15902) (zCap:=5210) (P:=6390) (y:=6014) (m:=32970) (e:=881) (δ:=29966197088061880) (f:=113784420585286) (U:=29988582943573604) (by decide +kernel) (by omega) (by omega)
  by_cases h1427209 : j ≤ 1427209
  · exact pair_sound (i:=1390210) (l:=1427209) (a:=33736) (w:=15425) (zCap:=4915) (P:=6231) (y:=5765) (m:=31832) (e:=851) (δ:=26302836178862041) (f:=105642897067487) (U:=26308709437765016) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1427210) (l:=1440000) (a:=34625) (w:=15777) (zCap:=5073) (P:=6370) (y:=5494) (m:=32730) (e:=873) (δ:=29130199784624972) (f:=115642327505600) (U:=29130986338083920) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem rows13p2 (hi : 1310710 ≤ j) (hl : j ≤ 1440000) : canPair false 13 2 j := by
  exact rows13p2s0 (by omega) hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem rows14p1s0 (hi : 1310710 ≤ j) (hl : j ≤ 1440000) : canPair false 14 1 j := by
  by_cases h1327709 : j ≤ 1327709
  · exact pair_sound (i:=1310710) (l:=1327709) (a:=33575) (w:=14853) (zCap:=4017) (P:=7425) (y:=7424) (m:=31246) (e:=836) (δ:=23453532761943939) (f:=91980776324259) (U:=23493558911992818) (by decide +kernel) (by omega) (by omega)
  by_cases h1353209 : j ≤ 1353209
  · exact pair_sound (i:=1327710) (l:=1353209) (a:=30826) (w:=13655) (zCap:=3705) (P:=6826) (y:=6825) (m:=28688) (e:=768) (δ:=16717468197721241) (f:=65716927901718) (U:=16739672830182662) (by decide +kernel) (by omega) (by omega)
  by_cases h1390209 : j ≤ 1390209
  · exact pair_sound (i:=1353210) (l:=1390209) (a:=28279) (w:=12711) (zCap:=3478) (P:=6353) (y:=6352) (m:=26524) (e:=712) (δ:=12384537323712997) (f:=48937045877049) (U:=12394165158811503) (by decide +kernel) (by omega) (by omega)
  by_cases h1427209 : j ≤ 1427209
  · exact pair_sound (i:=1390210) (l:=1427209) (a:=27655) (w:=12592) (zCap:=3482) (P:=6293) (y:=6292) (m:=26139) (e:=703) (δ:=11810436934945146) (f:=46800164297749) (U:=11813038808703368) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1427210) (l:=1440000) (a:=26139) (w:=12058) (zCap:=3417) (P:=5613) (y:=5612) (m:=24825) (e:=673) (δ:=9712681839912908) (f:=39388472159353) (U:=9712949744750936) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem rows14p1 (hi : 1310710 ≤ j) (hl : j ≤ 1440000) : canPair false 14 1 j := by
  exact rows14p1s0 (by omega) hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem rows14p2s0 (hi : 1310710 ≤ j) (hl : j ≤ 1440000) : canPair false 14 2 j := by
  by_cases h1327709 : j ≤ 1327709
  · exact pair_sound (i:=1310710) (l:=1327709) (a:=30893) (w:=13487) (zCap:=3632) (P:=5395) (y:=5393) (m:=28558) (e:=752) (δ:=16113138942553380) (f:=61357065477888) (U:=16139838946701194) (by decide +kernel) (by omega) (by omega)
  by_cases h1353209 : j ≤ 1353209
  · exact pair_sound (i:=1327710) (l:=1353209) (a:=34212) (w:=14914) (zCap:=4001) (P:=5966) (y:=5964) (m:=31687) (e:=833) (δ:=24273747053040724) (f:=91608280969165) (U:=24304699933436852) (by decide +kernel) (by omega) (by omega)
  by_cases h1390209 : j ≤ 1390209
  · exact pair_sound (i:=1353210) (l:=1390209) (a:=32336) (w:=14274) (zCap:=3842) (P:=5710) (y:=5693) (m:=30175) (e:=795) (δ:=20161797166925640) (f:=76489151562953) (U:=20176845581166315) (by decide +kernel) (by omega) (by omega)
  by_cases h1427209 : j ≤ 1427209
  · exact pair_sound (i:=1390210) (l:=1427209) (a:=31838) (w:=14145) (zCap:=3839) (P:=5659) (y:=5570) (m:=29916) (e:=788) (δ:=19486408084386392) (f:=73780490047395) (U:=19490509940091465) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1427210) (l:=1440000) (a:=33951) (w:=15640) (zCap:=4924) (P:=6329) (y:=6125) (m:=32118) (e:=859) (δ:=27548610078697418) (f:=109726671558029) (U:=27549356396199966) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem rows14p2 (hi : 1310710 ≤ j) (hl : j ≤ 1440000) : canPair false 14 2 j := by
  exact rows14p2s0 (by omega) hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem tail10p1s0 (hi : 1310710 ≤ j) (hl : j ≤ 1323176) : canPair true 10 1 j := by
  by_cases h1311309 : j ≤ 1311309
  · exact pair_sound (i:=1310710) (l:=1311309) (a:=35628) (w:=16031) (zCap:=4596) (P:=7453) (y:=5470) (m:=33522) (e:=963) (δ:=30276729931006794) (f:=128875272191911) (U:=30284755629930030) (by decide +kernel) (by omega) (by omega)
  by_cases h1312209 : j ≤ 1312209
  · exact pair_sound (i:=1311310) (l:=1312209) (a:=35859) (w:=16158) (zCap:=4624) (P:=7524) (y:=5527) (m:=33750) (e:=970) (δ:=31173784396318631) (f:=132855264857174) (U:=31182057949017885) (by decide +kernel) (by omega) (by omega)
  by_cases h1313559 : j ≤ 1313559
  · exact pair_sound (i:=1312210) (l:=1313559) (a:=35123) (w:=15746) (zCap:=4438) (P:=7345) (y:=5259) (m:=33041) (e:=947) (δ:=28390981413426501) (f:=120015476863977) (U:=28398455369190525) (by decide +kernel) (by omega) (by omega)
  by_cases h1315584 : j ≤ 1315584
  · exact pair_sound (i:=1313560) (l:=1315584) (a:=35957) (w:=16231) (zCap:=4644) (P:=7556) (y:=5577) (m:=33871) (e:=974) (δ:=31671302563549724) (f:=135033651314034) (U:=31679711775119325) (by decide +kernel) (by omega) (by omega)
  by_cases h1318621 : j ≤ 1318621
  · exact pair_sound (i:=1315585) (l:=1318621) (a:=36103) (w:=16262) (zCap:=4620) (P:=7559) (y:=5498) (m:=34018) (e:=977) (δ:=32068875069875903) (f:=136093842976588) (U:=32077350304810110) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1318622) (l:=1323176) (a:=35543) (w:=16090) (zCap:=4590) (P:=7479) (y:=5443) (m:=33539) (e:=965) (δ:=30497942804980106) (f:=129936372500362) (U:=30506034583853810) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem tail10p1s6 (hi : 1323177 ≤ j) (hl : j ≤ 1389339) : canPair true 10 1 j := by
  by_cases h1330008 : j ≤ 1330008
  · exact pair_sound (i:=1323177) (l:=1330008) (a:=35626) (w:=16164) (zCap:=4674) (P:=7510) (y:=5473) (m:=33668) (e:=969) (δ:=31035097999518731) (f:=132034566763800) (U:=31043320443299321) (by decide +kernel) (by omega) (by omega)
  by_cases h1340256 : j ≤ 1340256
  · exact pair_sound (i:=1330009) (l:=1340256) (a:=35821) (w:=16337) (zCap:=4612) (P:=7606) (y:=5537) (m:=33937) (e:=978) (δ:=32149366956045617) (f:=136831275561706) (U:=32157888114544552) (by decide +kernel) (by omega) (by omega)
  by_cases h1355628 : j ≤ 1355628
  · exact pair_sound (i:=1340257) (l:=1355628) (a:=35959) (w:=16429) (zCap:=4619) (P:=7640) (y:=5520) (m:=34170) (e:=984) (δ:=32956210030324169) (f:=139206638523335) (U:=32964879114392060) (by decide +kernel) (by omega) (by omega)
  by_cases h1378686 : j ≤ 1378686
  · exact pair_sound (i:=1355629) (l:=1378686) (a:=33388) (w:=15399) (zCap:=4339) (P:=7175) (y:=5139) (m:=31896) (e:=920) (δ:=25217764016702015) (f:=106228286052569) (U:=25224379376083912) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1378687) (l:=1389339) (a:=32714) (w:=15336) (zCap:=4634) (P:=7188) (y:=5289) (m:=30916) (e:=853) (δ:=24223059772189693) (f:=315452607840769) (U:=24242704562163907) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem tail10p1 (hi : 1310710 ≤ j) (hl : j ≤ 1389339) : canPair true 10 1 j := by
  by_cases h1323176 : j ≤ 1323176
  · exact tail10p1s0 (by omega) h1323176
  exact tail10p1s6 (by omega) hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem tail11p1s0 (hi : 1310710 ≤ j) (hl : j ≤ 1323176) : canPair true 11 1 j := by
  by_cases h1311309 : j ≤ 1311309
  · exact pair_sound (i:=1310710) (l:=1311309) (a:=26402) (w:=11810) (zCap:=3346) (P:=5497) (y:=4150) (m:=24814) (e:=710) (δ:=9018768485957987) (f:=38052205331758) (U:=9021138184490247) (by decide +kernel) (by omega) (by omega)
  by_cases h1312209 : j ≤ 1312209
  · exact pair_sound (i:=1311310) (l:=1312209) (a:=26906) (w:=12021) (zCap:=3376) (P:=5602) (y:=4198) (m:=25287) (e:=723) (δ:=9702583081000866) (f:=40839667630473) (U:=9705126368560632) (by decide +kernel) (by omega) (by omega)
  by_cases h1313559 : j ≤ 1313559
  · exact pair_sound (i:=1312210) (l:=1313559) (a:=26812) (w:=11990) (zCap:=3361) (P:=5583) (y:=4180) (m:=25208) (e:=721) (δ:=9588509480878700) (f:=40383516167365) (U:=9591024361636727) (by decide +kernel) (by omega) (by omega)
  by_cases h1315584 : j ≤ 1315584
  · exact pair_sound (i:=1313560) (l:=1315584) (a:=27031) (w:=12091) (zCap:=3428) (P:=5635) (y:=4203) (m:=25423) (e:=727) (δ:=9927821383318513) (f:=41765315986143) (U:=9930422315567482) (by decide +kernel) (by omega) (by omega)
  by_cases h1318621 : j ≤ 1318621
  · exact pair_sound (i:=1315585) (l:=1318621) (a:=27479) (w:=12339) (zCap:=3468) (P:=5749) (y:=4312) (m:=25872) (e:=741) (δ:=10692669392798836) (f:=45143336118794) (U:=10695480691024770) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1318622) (l:=1323176) (a:=36145) (w:=16256) (zCap:=4590) (P:=7579) (y:=5681) (m:=34066) (e:=976) (δ:=32183094764372341) (f:=135761800246513) (U:=32191549321367825) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem tail11p1s6 (hi : 1323177 ≤ j) (hl : j ≤ 1389339) : canPair true 11 1 j := by
  by_cases h1330008 : j ≤ 1330008
  · exact pair_sound (i:=1323177) (l:=1330008) (a:=36077) (w:=16317) (zCap:=4602) (P:=7604) (y:=5731) (m:=34069) (e:=978) (δ:=32395336934188187) (f:=137125583745600) (U:=32403876420709514) (by decide +kernel) (by omega) (by omega)
  by_cases h1340256 : j ≤ 1340256
  · exact pair_sound (i:=1330009) (l:=1340256) (a:=34502) (w:=15566) (zCap:=4350) (P:=7227) (y:=5415) (m:=32633) (e:=935) (δ:=27041451744666240) (f:=113405694826207) (U:=27048514076697634) (by decide +kernel) (by omega) (by omega)
  by_cases h1355628 : j ≤ 1355628
  · exact pair_sound (i:=1340257) (l:=1355628) (a:=34477) (w:=15639) (zCap:=4435) (P:=7280) (y:=5353) (m:=32719) (e:=938) (δ:=27471149049915682) (f:=114832702052752) (U:=27478300248726302) (by decide +kernel) (by omega) (by omega)
  by_cases h1378686 : j ≤ 1378686
  · exact pair_sound (i:=1355629) (l:=1378686) (a:=35851) (w:=16431) (zCap:=4616) (P:=7652) (y:=5586) (m:=34210) (e:=983) (δ:=33093455245148410) (f:=138116317061134) (U:=33102056429520446) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1378687) (l:=1389339) (a:=28547) (w:=13234) (zCap:=4062) (P:=6176) (y:=4584) (m:=26935) (e:=739) (δ:=13733664730848929) (f:=175999286617768) (U:=13744625074606692) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem tail11p1 (hi : 1310710 ≤ j) (hl : j ≤ 1389339) : canPair true 11 1 j := by
  by_cases h1323176 : j ≤ 1323176
  · exact tail11p1s0 (by omega) h1323176
  exact tail11p1s6 (by omega) hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem tail12p1s0 (hi : 1310710 ≤ j) (hl : j ≤ 1319221) : canPair true 12 1 j := by
  by_cases h1311309 : j ≤ 1311309
  · exact pair_sound (i:=1310710) (l:=1311309) (a:=30495) (w:=13541) (zCap:=3733) (P:=6319) (y:=5137) (m:=28622) (e:=815) (δ:=15787353847566298) (f:=65852474433445) (U:=15791454805990393) (by decide +kernel) (by omega) (by omega)
  by_cases h1311909 : j ≤ 1311909
  · exact pair_sound (i:=1311310) (l:=1311909) (a:=30494) (w:=13542) (zCap:=3734) (P:=6324) (y:=5133) (m:=28624) (e:=815) (δ:=15794091188685855) (f:=65857925543232) (U:=15798192486577446) (by decide +kernel) (by omega) (by omega)
  by_cases h1312809 : j ≤ 1312809
  · exact pair_sound (i:=1311910) (l:=1312809) (a:=30491) (w:=13542) (zCap:=3719) (P:=6325) (y:=5127) (m:=28626) (e:=815) (δ:=15791967779194699) (f:=65824465563141) (U:=15796066993368276) (by decide +kernel) (by omega) (by omega)
  by_cases h1314159 : j ≤ 1314159
  · exact pair_sound (i:=1312810) (l:=1314159) (a:=29847) (w:=13257) (zCap:=3654) (P:=6185) (y:=4999) (m:=28029) (e:=798) (δ:=14512031190544442) (f:=60454131933078) (U:=14515795967551764) (by decide +kernel) (by omega) (by omega)
  by_cases h1316184 : j ≤ 1316184
  · exact pair_sound (i:=1314160) (l:=1316184) (a:=29700) (w:=13215) (zCap:=3739) (P:=6165) (y:=4991) (m:=27907) (e:=795) (δ:=14318748524461486) (f:=59718637870937) (U:=14322467498625468) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1316185) (l:=1319221) (a:=30635) (w:=13654) (zCap:=3742) (P:=6375) (y:=5145) (m:=28807) (e:=821) (δ:=16246633507411123) (f:=67786005353526) (U:=16250854876343451) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem tail12p1s6 (hi : 1319222 ≤ j) (hl : j ≤ 1385050) : canPair true 12 1 j := by
  by_cases h1323776 : j ≤ 1323776
  · exact pair_sound (i:=1319222) (l:=1323776) (a:=30759) (w:=13721) (zCap:=3768) (P:=6409) (y:=5141) (m:=28950) (e:=825) (δ:=16574172799987212) (f:=69036831978877) (U:=16578472064063655) (by decide +kernel) (by omega) (by omega)
  by_cases h1330608 : j ≤ 1330608
  · exact pair_sound (i:=1323777) (l:=1330608) (a:=32864) (w:=14657) (zCap:=3991) (P:=6832) (y:=5432) (m:=30969) (e:=882) (δ:=21627485061301965) (f:=89705589169992) (U:=21633071470844812) (by decide +kernel) (by omega) (by omega)
  by_cases h1340856 : j ≤ 1340856
  · exact pair_sound (i:=1330609) (l:=1340856) (a:=28419) (w:=12751) (zCap:=3621) (P:=5941) (y:=4696) (m:=26850) (e:=766) (δ:=12333166512533051) (f:=51246469530335) (U:=12336357882982432) (by decide +kernel) (by omega) (by omega)
  by_cases h1356228 : j ≤ 1356228
  · exact pair_sound (i:=1340857) (l:=1356228) (a:=28988) (w:=13054) (zCap:=3638) (P:=6082) (y:=4724) (m:=27476) (e:=784) (δ:=13516795584056044) (f:=55900930186199) (U:=13520276810730275) (by decide +kernel) (by omega) (by omega)
  by_cases h1367757 : j ≤ 1367757
  · exact pair_sound (i:=1356229) (l:=1367757) (a:=34544) (w:=15662) (zCap:=4372) (P:=7292) (y:=5630) (m:=32840) (e:=939) (δ:=27769465066430397) (f:=115016395625670) (U:=27776627704745937) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1367758) (l:=1385050) (a:=35049) (w:=15980) (zCap:=4459) (P:=7421) (y:=5658) (m:=32981) (e:=899) (δ:=29947552480483731) (f:=376627489618551) (U:=29971006932113456) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem tail12p1s12 (hi : 1385051 ≤ j) (hl : j ≤ 1389339) : canPair true 12 1 j := by
  exact pair_sound (i:=1385051) (l:=1389339) (a:=33436) (w:=15268) (zCap:=4414) (P:=7131) (y:=5389) (m:=31487) (e:=858) (δ:=24998934708756691) (f:=313921973409075) (U:=25018484178574436) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem tail12p1 (hi : 1310710 ≤ j) (hl : j ≤ 1389339) : canPair true 12 1 j := by
  by_cases h1319221 : j ≤ 1319221
  · exact tail12p1s0 (by omega) h1319221
  by_cases h1385050 : j ≤ 1385050
  · exact tail12p1s6 (by omega) h1385050
  exact tail12p1s12 (by omega) hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem upper10p1s0 (hi : 1389340 ≤ j) (hl : j ≤ 1440000) : canPair false 10 1 j := by
  by_cases h1406339 : j ≤ 1406339
  · exact pair_sound (i:=1389340) (l:=1406339) (a:=28959) (w:=13604) (zCap:=4115) (P:=6374) (y:=4619) (m:=27455) (e:=757) (δ:=15048528398970247) (f:=0) (U:=15048528398970247) (by decide +kernel) (by omega) (by omega)
  by_cases h1431839 : j ≤ 1431839
  · exact pair_sound (i:=1406340) (l:=1431839) (a:=30840) (w:=14717) (zCap:=4578) (P:=6836) (y:=4929) (m:=29427) (e:=815) (δ:=20189803857777518) (f:=0) (U:=20189803857777518) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1431840) (l:=1440000) (a:=32592) (w:=15555) (zCap:=4720) (P:=7278) (y:=5381) (m:=31144) (e:=862) (δ:=25265140501561907) (f:=0) (U:=25265140501561907) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem upper10p1 (hi : 1389340 ≤ j) (hl : j ≤ 1440000) : canPair false 10 1 j := by
  exact upper10p1s0 (by omega) hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem upper11p1s0 (hi : 1389340 ≤ j) (hl : j ≤ 1440000) : canPair false 11 1 j := by
  by_cases h1406339 : j ≤ 1406339
  · exact pair_sound (i:=1389340) (l:=1406339) (a:=34938) (w:=16204) (zCap:=4933) (P:=7584) (y:=5504) (m:=33064) (e:=906) (δ:=31068792701839958) (f:=0) (U:=31068792701839958) (by decide +kernel) (by omega) (by omega)
  by_cases h1431839 : j ≤ 1431839
  · exact pair_sound (i:=1406340) (l:=1431839) (a:=32177) (w:=15049) (zCap:=4575) (P:=7046) (y:=5057) (m:=30617) (e:=840) (δ:=22963976535470888) (f:=0) (U:=22963976535470888) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1431840) (l:=1440000) (a:=34587) (w:=16527) (zCap:=5076) (P:=7706) (y:=5672) (m:=33044) (e:=914) (δ:=32142101739456439) (f:=0) (U:=32142101739456439) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem upper11p1 (hi : 1389340 ≤ j) (hl : j ≤ 1440000) : canPair false 11 1 j := by
  exact upper11p1s0 (by omega) hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem upper12p1s0 (hi : 1389340 ≤ j) (hl : j ≤ 1402292) : canPair false 12 1 j := by
  by_cases h1390401 : j ≤ 1390401
  · exact pair_sound (i:=1389340) (l:=1390401) (a:=35277) (w:=16104) (zCap:=4490) (P:=7471) (y:=5665) (m:=33232) (e:=906) (δ:=30894543517924742) (f:=0) (U:=30894543517924742) (by decide +kernel) (by omega) (by omega)
  by_cases h1391303 : j ≤ 1391303
  · exact pair_sound (i:=1390402) (l:=1391303) (a:=35359) (w:=16145) (zCap:=4500) (P:=7513) (y:=5673) (m:=33313) (e:=908) (δ:=31218710051635323) (f:=0) (U:=31218710051635323) (by decide +kernel) (by omega) (by omega)
  by_cases h1392656 : j ≤ 1392656
  · exact pair_sound (i:=1391304) (l:=1392656) (a:=30988) (w:=14158) (zCap:=3947) (P:=6593) (y:=4971) (m:=29203) (e:=796) (δ:=18450883685642282) (f:=0) (U:=18450883685642282) (by decide +kernel) (by omega) (by omega)
  by_cases h1394685 : j ≤ 1394685
  · exact pair_sound (i:=1392657) (l:=1394685) (a:=31015) (w:=14175) (zCap:=3951) (P:=6600) (y:=4966) (m:=29240) (e:=797) (δ:=18541548155365951) (f:=0) (U:=18541548155365951) (by decide +kernel) (by omega) (by omega)
  by_cases h1397728 : j ≤ 1397728
  · exact pair_sound (i:=1394686) (l:=1397728) (a:=33773) (w:=15436) (zCap:=4348) (P:=7200) (y:=5385) (m:=31856) (e:=868) (δ:=26127059028360840) (f:=0) (U:=26127059028360840) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1397729) (l:=1402292) (a:=23057) (w:=10555) (zCap:=3022) (P:=4935) (y:=3676) (m:=21767) (e:=593) (δ:=5712205744887248) (f:=0) (U:=5712205744887248) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem upper12p1s6 (hi : 1402293 ≤ j) (hl : j ≤ 1440000) : canPair false 12 1 j := by
  by_cases h1409138 : j ≤ 1409138
  · exact pair_sound (i:=1402293) (l:=1409138) (a:=27130) (w:=12436) (zCap:=3462) (P:=5802) (y:=4292) (m:=25649) (e:=699) (δ:=10983759906251334) (f:=0) (U:=10983759906251334) (by decide +kernel) (by omega) (by omega)
  by_cases h1419407 : j ≤ 1419407
  · exact pair_sound (i:=1409139) (l:=1419407) (a:=32439) (w:=15191) (zCap:=4578) (P:=7136) (y:=5321) (m:=30792) (e:=845) (δ:=23680218750105991) (f:=0) (U:=23680218750105991) (by decide +kernel) (by omega) (by omega)
  by_cases h1434810 : j ≤ 1434810
  · exact pair_sound (i:=1419408) (l:=1434810) (a:=32663) (w:=15276) (zCap:=4835) (P:=7087) (y:=5251) (m:=31088) (e:=852) (δ:=24419541916088269) (f:=0) (U:=24419541916088269) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1434811) (l:=1440000) (a:=29604) (w:=14005) (zCap:=4293) (P:=6536) (y:=4840) (m:=28239) (e:=777) (δ:=16906207495091932) (f:=0) (U:=16906207495091932) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem upper12p1 (hi : 1389340 ≤ j) (hl : j ≤ 1440000) : canPair false 12 1 j := by
  by_cases h1402292 : j ≤ 1402292
  · exact upper12p1s0 (by omega) h1402292
  exact upper12p1s6 (by omega) hl

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 24000 in
theorem remainder (hi : 1440001 ≤ j) (hl : j ≤ 2496676) :
    usable 131071 10 4 20285000000000000 j :=
  schedule_sound (xs:=[
    ⟨26741,12457,25523,694,1464089,11056918081932266⟩,
    ⟨31169,15123,30223,831,1527369,22743135627953189⟩,
    ⟨20083,9763,19707,537,1602370,4047008696400860⟩,
    ⟨19711,10430,19646,522,1728585,4687808695756973⟩,
    ⟨3237,1641,3230,80,1890239,3260909938231⟩,
    ⟨16551,10535,17329,428,2131356,3950212857785092⟩,
    ⟨8306,4722,8757,198,2383353,211865396863596⟩,
    ⟨26812,15543,28234,603,2494412,24942586016195509⟩,
    ⟨4474,1939,3288,0,2496676,10132077290016⟩]) (by decide +kernel) hi hl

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
    (hd : Fits fam d) (hm : meter H.totalDegree (Raw.index H) a w j (topSlope H) m e δ=true)
    (hg : advantage H.totalDegree (Raw.index H) a w j (topSlope H) d
       (limitAt d (altitude d H) m e) (altitude d H) δ) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (a+H.totalDegree) (w+Raw.index H) := by
  choose μ hμ using fun i => precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
  have ha : Aster71.Raw.Atom R H := ⟨h.prime,h.divides,h.positive⟩
  have ht : ∀ i,Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i) :=
    fun i => ⟨(hμ i).divides,(hμ i).next⟩
  obtain ⟨F,hF,hn,he⟩ := Aster71.Bevel.Flat.separate ha ht IRSProfile.card_index hm hg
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

theorem pair_reject (h : Rich fam jets R H 20285000000000000) (g : Source ρ fam R E)
    (hd : Fits fam 131071) (hb : H.totalDegree=10) (hu : Raw.index H=4)
    (hs : 10 ≤ topSlope H ∧ topSlope H ≤ 14) (hi : 1310710≤altitude 131071 H)
    (hl : altitude 131071 H≤1440000) : False := by
  have hd' : pderiv 3 H ≠ 0 := by
    intro hzero
    apply h.full.derivative
    rw [pderiv_map,hzero,map_zero]
  have ht : Aster71.Clipped.endWeight H = 1 := by
    have he := Four.cap_four hu
    have hh : Aster71.Clipped.endWeight H ≠ 0 := by
      rw [Aster71.Clipped.endWeight_eq]
      exact fun hh => hd' (pderiv_eq_zero_of_degreeOf_eq_zero hh)
    omega
  choose μ hμ using fun i => precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
  have ha : Aster71.Raw.Atom R H := ⟨h.prime,h.divides,h.positive⟩
  have hprec : ∀ i,Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i) :=
    fun i => ⟨(hμ i).divides,(hμ i).next⟩
  have ready : ∃ rare : Bool,
      Biv.canPair rare (topSlope H) (Aster71.DoubleCut.topPair H) (altitude 131071 H) ∧
      Four.credit rare (topSlope H) (Aster71.DoubleCut.topPair H) (altitude 131071 H) ≤
        ∑ i,Four.coupon rare (μ i) := by
    have ranges : topSlope H=10 ∨ topSlope H=11 ∨ topSlope H=12 ∨ topSlope H=13 ∨ topSlope H=14 := by omega
    rcases ranges with hs|hs|hs|hs|hs <;> rcases Four.topPair_cases hu ht with hr|hr <;> rw [hs,hr]
    · by_cases hcut : 1389340 ≤ altitude 131071 H
      · refine ⟨false,Biv.upper10p1 hcut hl,?_⟩
        simp only [Four.credit,Bool.false_eq_true,if_false]
        split_ifs <;> omega
      have hx : altitude 131071 H≤1389339 := by omega
      by_cases hcredit : 118100-3*(altitude 131071 H-1310710)/2 ≤ ∑ i,(8-μ i)
      · refine ⟨false,Biv.low10p1 hi hx,?_⟩
        change Four.credit false 10 1 (altitude 131071 H) ≤ ∑ i,(8-μ i)
        simp only [Four.credit,Bool.false_eq_true,if_false]
        split_ifs <;> omega
      by_cases hrare : 16325 ≤ (∑ i,if μ i < 7 then 1 else 0 : ℕ)
      · exact ⟨true,Biv.tail10p1 hi hx,hrare⟩
      refine False.elim (Scalar7109.Prism.forbid E ρ hd
        (Scalar7109.Prism.mk_box hb hu (by omega) hr ?_) hu
        (m:=altitude 131071 H-1310710) (by omega) (by omega) μ hprec (lt_of_not_ge hcredit) (lt_of_not_ge hrare))
      intro x hx' hdeg
      have ht' : Finsupp.weight Aster71.Bevel.slope x ≤ topSlope H := Finset.le_sup (f:=Finsupp.weight Aster71.Bevel.slope) hx'
      have hx'' := ht'
      rw [Aster71.Bevel.slope_eq,hdeg] at hx''
      by_contra! h3
      have he : Finsupp.weight Aster71.Bevel.slope x=topSlope H := by rw [Aster71.Bevel.slope_eq,hdeg];omega
      have h₀ : x 0 < 8 := by rw [Aster71.Contact.deg_eq] at hdeg;omega
      have h₁ := crest_bound (grid_inj ρ) IRSProfile.card_index hprec hx' he h₀ 131071
      change 262144 + 131071*x.degree ≤ (∑ i,(8-μ i)) + altitude 131071 H at h₁
      omega
    · exact ⟨false,Biv.rows10p2 hi hl,Nat.zero_le _⟩
    · by_cases hcut : 1389340 ≤ altitude 131071 H
      · refine ⟨false,Biv.upper11p1 hcut hl,?_⟩
        simp only [Four.credit,Bool.false_eq_true,if_false]
        split_ifs <;> omega
      have hx : altitude 131071 H≤1389339 := by omega
      by_cases hcredit : 118100-3*(altitude 131071 H-1310710)/2 ≤ ∑ i,(8-μ i)
      · refine ⟨false,Biv.low11p1 hi hx,?_⟩
        change Four.credit false 11 1 (altitude 131071 H) ≤ ∑ i,(8-μ i)
        simp only [Four.credit,Bool.false_eq_true,if_false]
        split_ifs <;> omega
      by_cases hrare : 16325 ≤ (∑ i,if μ i < 7 then 1 else 0 : ℕ)
      · exact ⟨true,Biv.tail11p1 hi hx,hrare⟩
      refine False.elim (Scalar7109.Prism.forbid E ρ hd
        (Scalar7109.Prism.mk_box hb hu (by omega) hr ?_) hu
        (m:=altitude 131071 H-1310710) (by omega) (by omega) μ hprec (lt_of_not_ge hcredit) (lt_of_not_ge hrare))
      intro x hx' hdeg
      have ht' : Finsupp.weight Aster71.Bevel.slope x ≤ topSlope H := Finset.le_sup (f:=Finsupp.weight Aster71.Bevel.slope) hx'
      have hx'' := ht'
      rw [Aster71.Bevel.slope_eq,hdeg] at hx''
      by_contra! h3
      have he : Finsupp.weight Aster71.Bevel.slope x=topSlope H := by rw [Aster71.Bevel.slope_eq,hdeg];omega
      have h₀ : x 0 < 8 := by rw [Aster71.Contact.deg_eq] at hdeg;omega
      have h₁ := crest_bound (grid_inj ρ) IRSProfile.card_index hprec hx' he h₀ 131071
      change 262144 + 131071*x.degree ≤ (∑ i,(8-μ i)) + altitude 131071 H at h₁
      omega
    · exact ⟨false,Biv.rows11p2 hi hl,Nat.zero_le _⟩
    · by_cases hcut : 1389340 ≤ altitude 131071 H
      · refine ⟨false,Biv.upper12p1 hcut hl,?_⟩
        simp only [Four.credit,Bool.false_eq_true,if_false]
        split_ifs <;> omega
      have hx : altitude 131071 H≤1389339 := by omega
      by_cases hcredit : 118100-3*(altitude 131071 H-1310710)/2 ≤ ∑ i,(8-μ i)
      · refine ⟨false,Biv.low12p1 hi hx,?_⟩
        change Four.credit false 12 1 (altitude 131071 H) ≤ ∑ i,(8-μ i)
        simp only [Four.credit,Bool.false_eq_true,if_false]
        split_ifs <;> omega
      by_cases hrare : 16325 ≤ (∑ i,if μ i < 7 then 1 else 0 : ℕ)
      · exact ⟨true,Biv.tail12p1 hi hx,hrare⟩
      refine False.elim (Scalar7109.Prism.forbid E ρ hd
        (Scalar7109.Prism.mk_box hb hu (by omega) hr ?_) hu
        (m:=altitude 131071 H-1310710) (by omega) (by omega) μ hprec (lt_of_not_ge hcredit) (lt_of_not_ge hrare))
      intro x hx' hdeg
      have ht' : Finsupp.weight Aster71.Bevel.slope x ≤ topSlope H := Finset.le_sup (f:=Finsupp.weight Aster71.Bevel.slope) hx'
      have hx'' := ht'
      rw [Aster71.Bevel.slope_eq,hdeg] at hx''
      by_contra! h3
      have he : Finsupp.weight Aster71.Bevel.slope x=topSlope H := by rw [Aster71.Bevel.slope_eq,hdeg];omega
      have h₀ : x 0 < 8 := by rw [Aster71.Contact.deg_eq] at hdeg;omega
      have h₁ := crest_bound (grid_inj ρ) IRSProfile.card_index hprec hx' he h₀ 131071
      change 262144 + 131071*x.degree ≤ (∑ i,(8-μ i)) + altitude 131071 H at h₁
      omega
    · exact ⟨false,Biv.rows12p2 hi hl,Nat.zero_le _⟩
    · refine ⟨false,Biv.rows13p1 hi hl,?_⟩
      change 1441783-altitude 131071 H ≤ ∑ i,(8-μ i)
      have := Four.slope_credit (grid_inj ρ) IRSProfile.card_index hprec hb hu (by omega) 131071
      change 262144 + 131071*9 ≤ (∑ i,(8-μ i)) + altitude 131071 H at this
      omega
    · refine ⟨false,Biv.rows13p2 hi hl,?_⟩
      change 1441783-altitude 131071 H ≤ ∑ i,(8-μ i)
      have := Four.slope_credit (grid_inj ρ) IRSProfile.card_index hprec hb hu (by omega) 131071
      change 262144 + 131071*9 ≤ (∑ i,(8-μ i)) + altitude 131071 H at this
      omega
    · refine ⟨false,Biv.rows14p1 hi hl,?_⟩
      change 1441783-altitude 131071 H ≤ ∑ i,(8-μ i)
      have := Four.slope_credit (grid_inj ρ) IRSProfile.card_index hprec hb hu (by omega) 131071
      change 262144 + 131071*9 ≤ (∑ i,(8-μ i)) + altitude 131071 H at this
      omega
    · refine ⟨false,Biv.rows14p2 hi hl,?_⟩
      change 1441783-altitude 131071 H ≤ ∑ i,(8-μ i)
      have := Four.slope_credit (grid_inj ρ) IRSProfile.card_index hprec hb hu (by omega) 131071
      change 262144 + 131071*9 ≤ (∑ i,(8-μ i)) + altitude 131071 H at this
      omega
  obtain ⟨rare,ready,hcredit⟩ := ready
  obtain ⟨a,w,zCap,P,y,m,e,U,f,δ,hm,hg,hc⟩ := ready
  refine hc.sound.not_ge (le_of_lt ?_)
  change (20285000000000000:ℚ) < Layers.slice 10 4 (a+10) (w+4)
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

theorem slope_reject (g : Source ρ fam R E) (h : Rich fam jets R H 20285000000000000)
    (hb : H.totalDegree=10) (hu : Raw.index H=4) (hd : Fits fam 131071) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178334 ≤ altitude 131071 H
  · have h₁ := (tall_cost h g he (le_refl 131071) hd).le
    rw [hb,hu] at h₁
    exact (Tests.Below.sound (b:=10) (u:=4) (a:=95+10) (w:=38+4)
      (n:=20285000000000000) (by decide +kernel)).not_ge h₁
  have hl := altitude_degree 131071 h.prime.ne_zero
  by_cases hsmall : altitude 131071 H ≤ 1440000
  · have hs := slope_range H
    change H.totalDegree ≤ topSlope H ∧ topSlope H ≤ H.totalDegree + Raw.index H at hs
    exact pair_reject h g hd hb hu (by omega) (by omega) hsmall
  have hx := Biv.remainder (j:=altitude 131071 H) (by omega) (by omega)
  have hx : Biv.usable 131071 H.totalDegree (Raw.index H) 20285000000000000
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
theorem scalar_false (fam : Family) (hcount : 24720000000000000 = fam.labels.card)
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
  refine Raw.scalar_exclusion hF g Tests.complete ?_ ?_ ?_ ?_ ?_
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

  · intro H h hb hu
    refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz => hdeg hz)
    rw [hb,hu]
    exact Biv.terminal6

  · intro H h hb hu
    refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz => hdeg hz)
    rw [hb,hu]
    exact Biv.terminal12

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
abbrev mereScalarCap : ℕ := 24719999999999999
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
  have hm : ∀ x ∈ t, 178334 ≤ (marks w (g x)).card :=
    fun x hx => (hs' _ (hg x hx)).2
  let fam : Aster71.Family := ⟨w,g,t,by rw [ht]; decide,hm,
    fun {x} hx => (hd x hx).trans (by decide),hn⟩
  exact Scalar7109.scalar_false fam ht.symm (fun {x} hx => hd x hx)
end Koala7101.Protocol
end
