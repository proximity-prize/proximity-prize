import ProximityPrize.SubmissionLower.ScalarPairRate
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import ProximityPrize.SubmissionLower.Upper7101
import ProximityPrize.SubmissionLower.ScalarGrid
set_option linter.all false
set_option Elab.async false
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
  d≤178353 ∧ e*(L+178353-d)+L≤m*178353

theorem allowed.mono (h : allowed d L m e) (hi : i≤L) : allowed d i m e := by
  exact ⟨h.1,(Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (Nat.add_le_add_right hi _) _)) hi).trans h.2⟩

theorem allowed.fee (h : allowed d L m e) : e*(L+178353-d)≤m*178353 :=
  (Nat.le_add_right _ _).trans h.2

theorem allowed.limit (h : allowed d L m e) : L≤Contact.limitAt d L m e := by
  have := h.2
  unfold Contact.limitAt
  omega

theorem OnLine.limits (h : OnLine p q i j l) (g : OnLine p q a b c)
    (hi : allowed a i m e) (hj : allowed b j m e) (hl : allowed c l m e) :
    OnLine p q (Contact.limitAt a i m e) (Contact.limitAt b j m e) (Contact.limitAt c l m e) := by
  have he := (h.add (OnLine.fixed p q 178353)).sub g (hi.1.trans (Nat.le_add_left _ _))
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
  decide (d≤178353 ∧ e*(j+178353-d)+j ≤ m*178353 ∧ Tests.Below b u (a+b) (w+u) n) &&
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
  | i,[] => decide ((b+u)*178353 < i)
  | i,x::xs => x.passes d b u n i && schedule d b u n (x.high+1) xs

theorem schedule_sound {xs : List Step} (h : schedule d b u n i xs=true)
    (hi : i≤L) (hl : L≤(b+u)*178353) : usable d b u n L := by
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
  decide (Tests.Below b u (92+b) (38+u) n) && schedule d b u n (d*b) xs

theorem grid_sound {xs : List Step} (h : gridTest d b u n xs=true) :
    Contact.GridCertificate d b u n := by
  rw [gridTest,Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1,fun _ hi hl => schedule_sound h.2 hi hl⟩

end Scalar7109.Biv
end
end

namespace Scalar7109.Biv
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 24000 in
theorem terminal11 : Contact.GridCertificate 131071 11 4 14000000000000000 :=
  grid_sound (xs:=[
    ⟨19406,9115,18743,507,1535489,3201878249469440⟩,
    ⟨19388,9267,19074,515,1629198,3429909116711181⟩,
    ⟨4653,2463,4622,122,1731449,14547904598273⟩,
    ⟨5525,3063,5506,139,1833699,33019187224620⟩,
    ⟨860,513,876,22,1989041,23581432530⟩,
    ⟨1326,833,1369,33,2144382,156865943823⟩,
    ⟨772,516,825,18,2675295,23360912554⟩]) (by decide +kernel)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 24000 in
theorem terminal5 : Contact.GridCertificate 131071 5 5 14000000000000000 :=
  grid_sound (xs:=[
    ⟨12612,4537,10591,278,807625,291487751895443⟩,
    ⟨7931,2912,6777,176,883761,49302625374620⟩,
    ⟨7931,2912,6835,178,959896,50166398965174⟩,
    ⟨9149,3472,7927,203,1020571,96008397350343⟩,
    ⟨14245,5415,12371,304,1081245,577491301162811⟩,
    ⟨2739,1061,2397,59,1133586,831305033048⟩,
    ⟨7276,2713,6393,153,1185926,39202865748449⟩,
    ⟨4369,1764,3907,98,1234452,6045822227901⟩,
    ⟨2438,1029,2188,54,1282977,648174634834⟩,
    ⟨4153,1667,3733,89,1336664,5037702774704⟩,
    ⟨1588,666,1445,35,1390351,119460108846⟩,
    ⟨1199,527,1095,26,1449025,43310809656⟩,
    ⟨1407,600,1291,30,1507698,78856026602⟩,
    ⟨2042,876,1894,44,1575778,361817297398⟩,
    ⟨1328,595,1236,28,1643857,72002452190⟩,
    ⟨2703,1395,2626,64,1713694,1717876564966⟩,
    ⟨2703,1395,2649,64,1783530,1755005351301⟩]) (by decide +kernel)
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
  decide ((d≤178353 ∧ e*(l+178353-d)+l≤m*178353) ∧ d*a≤Contact.limitAt d l m e ∧ Tests.Below b u (a+b) (w+u) n) &&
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


def pairTest (G r i l a w zCap P y m e δ f U : ℕ) :=
  decide ((131071≤178353 ∧ e*(l+178353-131071)+l≤m*178353) ∧
    131071*a≤Contact.limitAt 131071 l m e ∧ Tests.Below 10 4 (a+10) (w+4) 19900000000000000) &&
  Four.ticket a w zCap P y G r m e U f l δ &&
  Four.volumeTest a w zCap P y G r (Contact.limitAt 131071 i m e) i δ &&
  Four.volumeTest a w zCap P y G r (Contact.limitAt 131071 l m e) l δ

def canPair (G r j : ℕ) := ∃ a w zCap P y m e U f δ,
    Four.ticket a w zCap P y G r m e U f j δ=true ∧
    Four.advantage a w zCap P y G r (Contact.limitAt 131071 j m e) j δ ∧
    Tests.Below 10 4 (a+10) (w+4) 19900000000000000

theorem pair_sound (h : pairTest G r i l a w zCap P y m e δ f U=true)
    (hi : i≤j) (hl : j≤l) : canPair G r j := by
  simp only [pairTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₃,hd,hb⟩,hm⟩,h₁⟩,h₂⟩ := h
  change allowed 131071 l m e at h₃
  refine ⟨a,w,zCap,P,y,m,e,U,f,δ,?_,?_,hb⟩
  · rw [Four.ticket,Bool.and_eq_true,decide_eq_true_eq] at hm ⊢
    refine ⟨hm.1,hm.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right f ?_) _)⟩
    split <;> omega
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

set_option maxHeartbeats 18000000 in
theorem rows12p1n0 (hi : 1310710 ≤ j) (hl : j ≤ 1322709) : canPair 12 1 j := by
  by_cases hh1313110 : j ≤ 1313109
  · exact pair_sound (i:=1310710) (l:=1313109) (a:=30894) (w:=13665) (zCap:=3757) (P:=6364) (y:=5136) (m:=28989) (e:=824) (δ:=16502779462671908) (f:=0) (U:=16502779462671908) (by decide +kernel) (by omega) (by omega)
  by_cases hh1315510 : j ≤ 1315509
  · exact pair_sound (i:=1313110) (l:=1315509) (a:=33251) (w:=14767) (zCap:=4192) (P:=6889) (y:=5560) (m:=31229) (e:=889) (δ:=22407748221977888) (f:=0) (U:=22407748221977888) (by decide +kernel) (by omega) (by omega)
  by_cases hh1317910 : j ≤ 1317909
  · exact pair_sound (i:=1315510) (l:=1317909) (a:=29609) (w:=13163) (zCap:=3568) (P:=6154) (y:=4952) (m:=27822) (e:=792) (δ:=14084796671440508) (f:=0) (U:=14084796671440508) (by decide +kernel) (by omega) (by omega)
  by_cases hh1320310 : j ≤ 1320309
  · exact pair_sound (i:=1317910) (l:=1320309) (a:=33790) (w:=15017) (zCap:=4233) (P:=7017) (y:=5625) (m:=31764) (e:=904) (δ:=23969656813359455) (f:=0) (U:=23969656813359455) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1320310) (l:=1322709) (a:=34613) (w:=15404) (zCap:=4229) (P:=7196) (y:=5760) (m:=32558) (e:=927) (δ:=26438067516105013) (f:=0) (U:=26438067516105013) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 18000000 in
theorem rows12p1n5 (hi : 1322710 ≤ j) (hl : j ≤ 1334709) : canPair 12 1 j := by
  by_cases hh1325110 : j ≤ 1325109
  · exact pair_sound (i:=1322710) (l:=1325109) (a:=31910) (w:=14189) (zCap:=3873) (P:=6648) (y:=5279) (m:=30022) (e:=854) (δ:=19079620207663935) (f:=0) (U:=19079620207663935) (by decide +kernel) (by omega) (by omega)
  by_cases hh1327510 : j ≤ 1327509
  · exact pair_sound (i:=1325110) (l:=1327509) (a:=28675) (w:=12786) (zCap:=3478) (P:=5974) (y:=4759) (m:=27001) (e:=769) (δ:=12516985604410034) (f:=0) (U:=12516985604410034) (by decide +kernel) (by omega) (by omega)
  by_cases hh1329910 : j ≤ 1329909
  · exact pair_sound (i:=1327510) (l:=1329909) (a:=30049) (w:=13374) (zCap:=3619) (P:=6256) (y:=4945) (m:=28299) (e:=805) (δ:=15046692113413875) (f:=0) (U:=15046692113413875) (by decide +kernel) (by omega) (by omega)
  by_cases hh1332310 : j ≤ 1332309
  · exact pair_sound (i:=1329910) (l:=1332309) (a:=28900) (w:=12928) (zCap:=3716) (P:=6022) (y:=4799) (m:=27249) (e:=777) (δ:=13073692333028758) (f:=0) (U:=13073692333028758) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1332310) (l:=1334709) (a:=30651) (w:=13766) (zCap:=3904) (P:=6433) (y:=5121) (m:=28926) (e:=826) (δ:=16685235761638837) (f:=0) (U:=16685235761638837) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 18000000 in
theorem rows12p1n10 (hi : 1334710 ≤ j) (hl : j ≤ 1346709) : canPair 12 1 j := by
  by_cases hh1337110 : j ≤ 1337109
  · exact pair_sound (i:=1334710) (l:=1337109) (a:=27309) (w:=12205) (zCap:=3366) (P:=5697) (y:=4491) (m:=25767) (e:=734) (δ:=10396458147861181) (f:=0) (U:=10396458147861181) (by decide +kernel) (by omega) (by omega)
  by_cases hh1339510 : j ≤ 1339509
  · exact pair_sound (i:=1337110) (l:=1339509) (a:=31396) (w:=14121) (zCap:=4215) (P:=6576) (y:=5227) (m:=29659) (e:=847) (δ:=18502400097770064) (f:=0) (U:=18502400097770064) (by decide +kernel) (by omega) (by omega)
  by_cases hh1341910 : j ≤ 1341909
  · exact pair_sound (i:=1339510) (l:=1341909) (a:=29466) (w:=13108) (zCap:=3555) (P:=6121) (y:=4752) (m:=27808) (e:=790) (δ:=13965328242221185) (f:=0) (U:=13965328242221185) (by decide +kernel) (by omega) (by omega)
  by_cases hh1344310 : j ≤ 1344309
  · exact pair_sound (i:=1341910) (l:=1344309) (a:=27345) (w:=12338) (zCap:=3481) (P:=5798) (y:=4557) (m:=25862) (e:=739) (δ:=10714157167949550) (f:=0) (U:=10714157167949550) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1344310) (l:=1346709) (a:=34146) (w:=15244) (zCap:=4142) (P:=7107) (y:=5519) (m:=32269) (e:=918) (δ:=25415767310634047) (f:=0) (U:=25415767310634047) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 18000000 in
theorem rows12p1n15 (hi : 1346710 ≤ j) (hl : j ≤ 1358709) : canPair 12 1 j := by
  by_cases hh1349110 : j ≤ 1349109
  · exact pair_sound (i:=1346710) (l:=1349109) (a:=30344) (w:=13668) (zCap:=3853) (P:=6391) (y:=4998) (m:=28720) (e:=820) (δ:=16210763741764899) (f:=0) (U:=16210763741764899) (by decide +kernel) (by omega) (by omega)
  by_cases hh1351510 : j ≤ 1351509
  · exact pair_sound (i:=1349110) (l:=1351509) (a:=33463) (w:=15053) (zCap:=4388) (P:=7007) (y:=5474) (m:=31682) (e:=904) (δ:=23971116536120169) (f:=0) (U:=23971116536120169) (by decide +kernel) (by omega) (by omega)
  by_cases hh1353910 : j ≤ 1353909
  · exact pair_sound (i:=1351510) (l:=1353909) (a:=33883) (w:=15295) (zCap:=4293) (P:=7167) (y:=5571) (m:=32105) (e:=917) (δ:=25360835027336435) (f:=0) (U:=25360835027336435) (by decide +kernel) (by omega) (by omega)
  by_cases hh1356310 : j ≤ 1356309
  · exact pair_sound (i:=1353910) (l:=1356309) (a:=34693) (w:=15619) (zCap:=4265) (P:=7289) (y:=5646) (m:=32878) (e:=938) (δ:=27676648200196280) (f:=0) (U:=27676648200196280) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1356310) (l:=1358709) (a:=34738) (w:=15742) (zCap:=4515) (P:=7343) (y:=5726) (m:=32963) (e:=943) (δ:=28324512109662415) (f:=0) (U:=28324512109662415) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 18000000 in
theorem rows12p1n20 (hi : 1358710 ≤ j) (hl : j ≤ 1370709) : canPair 12 1 j := by
  by_cases hh1361110 : j ≤ 1361109
  · exact pair_sound (i:=1358710) (l:=1361109) (a:=31617) (w:=14297) (zCap:=4075) (P:=6694) (y:=5166) (m:=30003) (e:=857) (δ:=19371011197460569) (f:=0) (U:=19371011197460569) (by decide +kernel) (by omega) (by omega)
  by_cases hh1363510 : j ≤ 1363509
  · exact pair_sound (i:=1361110) (l:=1363509) (a:=34595) (w:=15554) (zCap:=4226) (P:=7264) (y:=5554) (m:=32820) (e:=935) (δ:=27359167683838389) (f:=0) (U:=27359167683838389) (by decide +kernel) (by omega) (by omega)
  by_cases hh1365910 : j ≤ 1365909
  · exact pair_sound (i:=1363510) (l:=1365909) (a:=35158) (w:=15885) (zCap:=4425) (P:=7436) (y:=5694) (m:=33389) (e:=953) (δ:=29576649819925582) (f:=0) (U:=29576649819925582) (by decide +kernel) (by omega) (by omega)
  by_cases hh1368310 : j ≤ 1368309
  · exact pair_sound (i:=1365910) (l:=1368309) (a:=35427) (w:=16009) (zCap:=4447) (P:=7462) (y:=5726) (m:=33663) (e:=961) (δ:=30509626845240957) (f:=0) (U:=30509626845240957) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1368310) (l:=1370709) (a:=34999) (w:=15831) (zCap:=4403) (P:=7386) (y:=5646) (m:=33274) (e:=950) (δ:=29154332413484905) (f:=0) (U:=29154332413484905) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 18000000 in
theorem rows12p1n25 (hi : 1370710 ≤ j) (hl : j ≤ 1382709) : canPair 12 1 j := by
  by_cases hh1373110 : j ≤ 1373109
  · exact pair_sound (i:=1370710) (l:=1373109) (a:=34438) (w:=15612) (zCap:=4354) (P:=7296) (y:=5567) (m:=32763) (e:=936) (δ:=27492541868065660) (f:=0) (U:=27492541868065660) (by decide +kernel) (by omega) (by omega)
  by_cases hh1375510 : j ≤ 1375509
  · exact pair_sound (i:=1373110) (l:=1375509) (a:=34440) (w:=15661) (zCap:=4383) (P:=7313) (y:=5590) (m:=32793) (e:=938) (δ:=27704773297380158) (f:=0) (U:=27704773297380158) (by decide +kernel) (by omega) (by omega)
  by_cases hh1377910 : j ≤ 1377909
  · exact pair_sound (i:=1375510) (l:=1377909) (a:=35577) (w:=16171) (zCap:=4515) (P:=7544) (y:=5749) (m:=33889) (e:=969) (δ:=31541967541026891) (f:=0) (U:=31541967541026891) (by decide +kernel) (by omega) (by omega)
  by_cases hh1380310 : j ≤ 1380309
  · exact pair_sound (i:=1377910) (l:=1380309) (a:=35660) (w:=16200) (zCap:=4514) (P:=7567) (y:=5737) (m:=33979) (e:=971) (δ:=31832485436294224) (f:=0) (U:=31832485436294224) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1380310) (l:=1382709) (a:=34553) (w:=15732) (zCap:=4390) (P:=7336) (y:=5571) (m:=32489) (e:=885) (δ:=28211316339510062) (f:=0) (U:=28211316339510062) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 18000000 in
theorem rows12p1n30 (hi : 1382710 ≤ j) (hl : j ≤ 1394709) : canPair 12 1 j := by
  by_cases hh1385110 : j ≤ 1385109
  · exact pair_sound (i:=1382710) (l:=1385109) (a:=35351) (w:=16072) (zCap:=4473) (P:=7491) (y:=5661) (m:=33248) (e:=905) (δ:=30837123787207718) (f:=0) (U:=30837123787207718) (by decide +kernel) (by omega) (by omega)
  by_cases hh1387510 : j ≤ 1387509
  · exact pair_sound (i:=1385110) (l:=1387509) (a:=35602) (w:=16210) (zCap:=4514) (P:=7585) (y:=5703) (m:=33501) (e:=912) (δ:=31863419610810650) (f:=0) (U:=31863419610810650) (by decide +kernel) (by omega) (by omega)
  by_cases hh1389910 : j ≤ 1389909
  · exact pair_sound (i:=1387510) (l:=1389909) (a:=35482) (w:=16192) (zCap:=4514) (P:=7512) (y:=5695) (m:=33417) (e:=911) (δ:=31582430974994332) (f:=0) (U:=31582430974994332) (by decide +kernel) (by omega) (by omega)
  by_cases hh1392310 : j ≤ 1392309
  · exact pair_sound (i:=1389910) (l:=1392309) (a:=35316) (w:=16130) (zCap:=4496) (P:=7511) (y:=5661) (m:=33275) (e:=907) (δ:=31092083625332403) (f:=0) (U:=31092083625332403) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1392310) (l:=1394709) (a:=31008) (w:=14172) (zCap:=4027) (P:=6577) (y:=4964) (m:=29232) (e:=797) (δ:=18538859586830735) (f:=0) (U:=18538859586830735) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 18000000 in
theorem rows12p1n35 (hi : 1394710 ≤ j) (hl : j ≤ 1405500) : canPair 12 1 j := by
  by_cases hh1397110 : j ≤ 1397109
  · exact pair_sound (i:=1394710) (l:=1397109) (a:=34576) (w:=15810) (zCap:=4549) (P:=7346) (y:=5522) (m:=32610) (e:=889) (δ:=28741034933064714) (f:=0) (U:=28741034933064714) (by decide +kernel) (by omega) (by omega)
  by_cases hh1399510 : j ≤ 1399509
  · exact pair_sound (i:=1397110) (l:=1399509) (a:=34989) (w:=16188) (zCap:=4889) (P:=7600) (y:=5726) (m:=33047) (e:=904) (δ:=31015969975591452) (f:=0) (U:=31015969975591452) (by decide +kernel) (by omega) (by omega)
  by_cases hh1401910 : j ≤ 1401909
  · exact pair_sound (i:=1399510) (l:=1401909) (a:=34973) (w:=16004) (zCap:=4456) (P:=7445) (y:=5560) (m:=33015) (e:=900) (δ:=30123898173216827) (f:=0) (U:=30123898173216827) (by decide +kernel) (by omega) (by omega)
  by_cases hh1404310 : j ≤ 1404309
  · exact pair_sound (i:=1401910) (l:=1404309) (a:=34294) (w:=15814) (zCap:=4809) (P:=7408) (y:=5534) (m:=32406) (e:=885) (δ:=28482091676798417) (f:=0) (U:=28482091676798417) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1404310) (l:=1405500) (a:=31909) (w:=14611) (zCap:=4066) (P:=6770) (y:=5056) (m:=30146) (e:=822) (δ:=20919675501637653) (f:=0) (U:=20919675501637653) (by decide +kernel) (by omega) (by omega)

theorem rows12p1 (hi : 1310710 ≤ j) (hl : j ≤ 1405500) : canPair 12 1 j := by
  by_cases hh1322709 : j ≤ 1322709
  · exact rows12p1n0 (by omega) (by omega)
  by_cases hh1334709 : j ≤ 1334709
  · exact rows12p1n5 (by omega) (by omega)
  by_cases hh1346709 : j ≤ 1346709
  · exact rows12p1n10 (by omega) (by omega)
  by_cases hh1358709 : j ≤ 1358709
  · exact rows12p1n15 (by omega) (by omega)
  by_cases hh1370709 : j ≤ 1370709
  · exact rows12p1n20 (by omega) (by omega)
  by_cases hh1382709 : j ≤ 1382709
  · exact rows12p1n25 (by omega) (by omega)
  by_cases hh1394709 : j ≤ 1394709
  · exact rows12p1n30 (by omega) (by omega)
  exact rows12p1n35 (by omega) (by omega)

set_option maxHeartbeats 18000000 in
theorem rows12p2n0 (hi : 1310710 ≤ j) (hl : j ≤ 1405500) : canPair 12 2 j := by
  by_cases hh1322711 : j ≤ 1322710
  · exact pair_sound (i:=1310710) (l:=1322710) (a:=33815) (w:=14987) (zCap:=4117) (P:=5995) (y:=5579) (m:=31641) (e:=884) (δ:=23725184003228982) (f:=0) (U:=23725184003228982) (by decide +kernel) (by omega) (by omega)
  by_cases hh1347211 : j ≤ 1347210
  · exact pair_sound (i:=1322711) (l:=1347210) (a:=21706) (w:=9619) (zCap:=2549) (P:=3848) (y:=3446) (m:=20393) (e:=568) (δ:=4052739458008310) (f:=0) (U:=4052739458008310) (by decide +kernel) (by omega) (by omega)
  by_cases hh1368711 : j ≤ 1368710
  · exact pair_sound (i:=1347211) (l:=1368710) (a:=32340) (w:=14591) (zCap:=4773) (P:=5837) (y:=5204) (m:=30563) (e:=856) (δ:=21117966360456271) (f:=0) (U:=21117966360456271) (by decide +kernel) (by omega) (by omega)
  by_cases hh1385711 : j ≤ 1385710
  · exact pair_sound (i:=1368711) (l:=1385710) (a:=34448) (w:=15647) (zCap:=4243) (P:=6259) (y:=5500) (m:=32692) (e:=918) (δ:=27511300712379876) (f:=0) (U:=27511300712379876) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1385711) (l:=1405500) (a:=34090) (w:=15561) (zCap:=4930) (P:=6225) (y:=5368) (m:=32091) (e:=864) (δ:=27070638877450472) (f:=0) (U:=27070638877450472) (by decide +kernel) (by omega) (by omega)

theorem rows12p2 (hi : 1310710 ≤ j) (hl : j ≤ 1405500) : canPair 12 2 j := by
  exact rows12p2n0 (by omega) (by omega)

set_option maxHeartbeats 18000000 in
theorem rows13p1n0 (hi : 1310710 ≤ j) (hl : j ≤ 1385710) : canPair 13 1 j := by
  by_cases hh1322711 : j ≤ 1322710
  · exact pair_sound (i:=1310710) (l:=1322710) (a:=35820) (w:=15943) (zCap:=4417) (P:=7439) (y:=7439) (m:=33230) (e:=899) (δ:=30323959161566059) (f:=125447573731469) (U:=30380940892778397) (by decide +kernel) (by omega) (by omega)
  by_cases hh1347211 : j ≤ 1347210
  · exact pair_sound (i:=1322711) (l:=1347210) (a:=33270) (w:=14912) (zCap:=4138) (P:=6954) (y:=6744) (m:=31018) (e:=840) (δ:=23116091392235507) (f:=96035027131520) (U:=23150737695873619) (by decide +kernel) (by omega) (by omega)
  by_cases hh1368711 : j ≤ 1368710
  · exact pair_sound (i:=1347211) (l:=1368710) (a:=30806) (w:=13930) (zCap:=3879) (P:=6501) (y:=5932) (m:=28856) (e:=783) (δ:=17458741911191063) (f:=73360189551973) (U:=17479191164773564) (by decide +kernel) (by omega) (by omega)
  by_cases hh1377211 : j ≤ 1377210
  · exact pair_sound (i:=1368711) (l:=1377210) (a:=33343) (w:=15108) (zCap:=4204) (P:=6993) (y:=6104) (m:=31293) (e:=850) (δ:=24119949072419259) (f:=102045900040232) (U:=24145085676359451) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1377211) (l:=1385710) (a:=35544) (w:=16157) (zCap:=4498) (P:=7514) (y:=6398) (m:=33417) (e:=908) (δ:=31479930488274306) (f:=133391798215691) (U:=31508463196638214) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 18000000 in
theorem rows13p1n5 (hi : 1385711 ≤ j) (hl : j ≤ 1405500) : canPair 13 1 j := by
  exact pair_sound (i:=1385711) (l:=1405500) (a:=28801) (w:=13156) (zCap:=3680) (P:=6117) (y:=5085) (m:=27186) (e:=739) (δ:=13820725820853678) (f:=58505704029075) (U:=13828823517002691) (by decide +kernel) (by omega) (by omega)

theorem rows13p1 (hi : 1310710 ≤ j) (hl : j ≤ 1405500) : canPair 13 1 j := by
  by_cases hh1385710 : j ≤ 1385710
  · exact rows13p1n0 (by omega) (by omega)
  exact rows13p1n5 (by omega) (by omega)

set_option maxHeartbeats 18000000 in
theorem rows13p2n0 (hi : 1310710 ≤ j) (hl : j ≤ 1385710) : canPair 13 2 j := by
  by_cases hh1322711 : j ≤ 1322710
  · exact pair_sound (i:=1310710) (l:=1322710) (a:=35219) (w:=15612) (zCap:=4955) (P:=6245) (y:=6126) (m:=32935) (e:=917) (δ:=28156752661470934) (f:=0) (U:=28156752661470934) (by decide +kernel) (by omega) (by omega)
  by_cases hh1347211 : j ≤ 1347210
  · exact pair_sound (i:=1322711) (l:=1347210) (a:=28084) (w:=12511) (zCap:=3405) (P:=5005) (y:=4935) (m:=26386) (e:=735) (δ:=11510805091285822) (f:=0) (U:=11510805091285822) (by decide +kernel) (by omega) (by omega)
  by_cases hh1368711 : j ≤ 1368710
  · exact pair_sound (i:=1347211) (l:=1368710) (a:=31972) (w:=14162) (zCap:=3760) (P:=5665) (y:=5410) (m:=30134) (e:=836) (δ:=19226802721829536) (f:=0) (U:=19226802721829536) (by decide +kernel) (by omega) (by omega)
  by_cases hh1377211 : j ≤ 1377210
  · exact pair_sound (i:=1368711) (l:=1377210) (a:=31997) (w:=14160) (zCap:=3757) (P:=5665) (y:=5645) (m:=30184) (e:=835) (δ:=19309822861374949) (f:=0) (U:=19309822861374949) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1377211) (l:=1385710) (a:=33675) (w:=15197) (zCap:=4147) (P:=6079) (y:=6003) (m:=31899) (e:=890) (δ:=24807901441241230) (f:=0) (U:=24807901441241230) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 18000000 in
theorem rows13p2n5 (hi : 1385711 ≤ j) (hl : j ≤ 1405500) : canPair 13 2 j := by
  exact pair_sound (i:=1385711) (l:=1405500) (a:=35010) (w:=15757) (zCap:=4821) (P:=6303) (y:=6049) (m:=32930) (e:=884) (δ:=29230488500556537) (f:=0) (U:=29230488500556537) (by decide +kernel) (by omega) (by omega)

theorem rows13p2 (hi : 1310710 ≤ j) (hl : j ≤ 1405500) : canPair 13 2 j := by
  by_cases hh1385710 : j ≤ 1385710
  · exact rows13p2n0 (by omega) (by omega)
  exact rows13p2n5 (by omega) (by omega)

theorem pairs (hs : G=12 ∨ G=13) (hr : r=1 ∨ r=2)
    (hi : 1310710 ≤ j) (hl : j ≤ 1405500) : canPair G r j := by
  rcases hs with rfl|rfl <;> rcases hr with rfl|rfl
  · exact rows12p1 hi hl
  · exact rows12p2 hi hl
  · exact rows13p1 hi hl
  · exact rows13p2 hi hl

set_option maxHeartbeats 28000000 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem slopes (hr : 10 ≤ r) (hr' : r ≤ 14) (hn : ¬ (r=12 ∨ r=13)) (hi : 1310710 ≤ j) (hl : j ≤ 1405500) :
    canCut 10 4 131071 r 19900000000000000 j := by
  interval_cases r
  · by_cases ht1322710 : j ≤ 1322710
    · exact interval_sound (i:=1310710) (l:=1322710) (a:=33184) (w:=14778) (y:=4638) (m:=31386) (e:=888) (δ:=22940117860873681) (by decide +kernel) (by omega) (by omega)
    by_cases ht1347210 : j ≤ 1347210
    · exact interval_sound (i:=1322711) (l:=1347210) (a:=33184) (w:=14778) (y:=4589) (m:=31435) (e:=888) (δ:=23029876313501545) (by decide +kernel) (by omega) (by omega)
    by_cases ht1368710 : j ≤ 1368710
    · exact interval_sound (i:=1347211) (l:=1368710) (a:=33184) (w:=14778) (y:=4687) (m:=31535) (e:=890) (δ:=23180590197443567) (by decide +kernel) (by omega) (by omega)
    by_cases ht1385710 : j ≤ 1385710
    · exact interval_sound (i:=1368711) (l:=1385710) (a:=35424) (w:=16208) (y:=5337) (m:=33795) (e:=966) (δ:=31828993638216471) (by decide +kernel) (by omega) (by omega)
    exact interval_sound (i:=1385711) (l:=1405500) (a:=33723) (w:=15682) (y:=5236) (m:=31895) (e:=873) (δ:=27226805768477275) (by decide +kernel) (by omega) (by omega)
  · by_cases ht1322710 : j ≤ 1322710
    · exact interval_sound (i:=1310710) (l:=1322710) (a:=32071) (w:=14486) (y:=5070) (m:=30205) (e:=863) (δ:=20325354386886069) (by decide +kernel) (by omega) (by omega)
    by_cases ht1347210 : j ≤ 1347210
    · exact interval_sound (i:=1322711) (l:=1347210) (a:=34507) (w:=15382) (y:=4924) (m:=32590) (e:=923) (δ:=26794129094409537) (by decide +kernel) (by omega) (by omega)
    by_cases ht1368710 : j ≤ 1368710
    · exact interval_sound (i:=1347211) (l:=1368710) (a:=34507) (w:=15382) (y:=4924) (m:=32688) (e:=923) (δ:=26993564692717753) (by decide +kernel) (by omega) (by omega)
    by_cases ht1385710 : j ≤ 1385710
    · exact interval_sound (i:=1368711) (l:=1385710) (a:=35211) (w:=15834) (y:=5201) (m:=33502) (e:=949) (δ:=29994040115449316) (by decide +kernel) (by omega) (by omega)
    exact interval_sound (i:=1385711) (l:=1405500) (a:=34756) (w:=16013) (y:=5380) (m:=32825) (e:=894) (δ:=30148298512573696) (by decide +kernel) (by omega) (by omega)
  · omega
  · omega
  · by_cases ht1322710 : j ≤ 1322710
    · exact interval_sound (i:=1310710) (l:=1322710) (a:=35675) (w:=16131) (y:=7904) (m:=33799) (e:=944) (δ:=31963355504701873) (by decide +kernel) (by omega) (by omega)
    by_cases ht1347210 : j ≤ 1347210
    · exact interval_sound (i:=1322711) (l:=1347210) (a:=35675) (w:=16131) (y:=7904) (m:=33799) (e:=944) (δ:=31963355504701873) (by decide +kernel) (by omega) (by omega)
    by_cases ht1368710 : j ≤ 1368710
    · exact interval_sound (i:=1347211) (l:=1368710) (a:=35675) (w:=16131) (y:=7904) (m:=33799) (e:=944) (δ:=31963355504701873) (by decide +kernel) (by omega) (by omega)
    by_cases ht1385710 : j ≤ 1385710
    · exact interval_sound (i:=1368711) (l:=1385710) (a:=35678) (w:=16130) (y:=7904) (m:=33805) (e:=944) (δ:=31973340872468174) (by decide +kernel) (by omega) (by omega)
    exact interval_sound (i:=1385711) (l:=1405500) (a:=35457) (w:=16194) (y:=7934) (m:=33389) (e:=900) (δ:=32081137785800101) (by decide +kernel) (by omega) (by omega)


set_option maxHeartbeats 18000000 in
theorem remainder (hi : 1405501 ≤ j) (hl : j ≤ 2496942) :
    usable 131071 10 4 19900000000000000 j :=
  schedule_sound (xs:=[
    ⟨16235,7264,15274,410,1408991,1353810769770795⟩,
    ⟨15626,6972,14744,395,1425304,1162834731460009⟩,
    ⟨15626,6972,14781,395,1441617,1170020734717451⟩,
    ⟨7125,3365,6814,186,1474242,57437407571471⟩,
    ⟨11101,5402,10761,296,1530138,367912359508530⟩,
    ⟨5522,2634,5386,146,1586034,22049790366910⟩,
    ⟨8738,4522,8577,227,1662604,168338911935286⟩,
    ⟨1637,876,1627,43,1739173,227779815263⟩,
    ⟨9825,5842,9930,256,1863696,387154505574061⟩,
    ⟨1522,931,1565,40,1988219,245203596768⟩,
    ⟨2935,1964,3107,77,2206486,4412035620977⟩,
    ⟨736,485,776,18,2424753,17478698588⟩,
    ⟨15800,8149,15380,269,2496942,2315570123595080⟩]) (by decide +kernel) hi hl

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

theorem pair_reject (h : Rich fam jets R H 19900000000000000) (g : Source ρ fam R E)
    (hd : Fits fam 131071) (hb : H.totalDegree=10) (hu : Raw.index H=4)
    (hs : topSlope H=12 ∨ topSlope H=13) (hi : 1310710≤altitude 131071 H)
    (hl : altitude 131071 H≤1405500) : False := by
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
  obtain ⟨a,w,zCap,P,y,m,e,U,f,δ,hm,hg,hc⟩ := Biv.pairs hs (Four.topPair_cases hu ht) hi hl
  refine hc.sound.not_ge (le_of_lt ?_)
  change (19900000000000000:ℚ) < Layers.slice 10 4 (a+10) (w+4)
  rw [←hu,←hb]
  choose μ hμ using fun i => precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
  have ha : Aster71.Raw.Atom R H := ⟨h.prime,h.divides,h.positive⟩
  have hprec : ∀ i,Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i) :=
    fun i => ⟨(hμ i).divides,(hμ i).next⟩
  obtain ⟨F,hF,hn,he⟩ := Four.separate ha (grid_inj ρ) hprec IRSProfile.card_index hb hu ht rfl rfl hm hg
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

theorem slope_reject (g : Source ρ fam R E) (h : Rich fam jets R H 19900000000000000)
    (hb : H.totalDegree=10) (hu : Raw.index H=4) (hd : Fits fam 131071) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178353 ≤ altitude 131071 H
  · have h₁ := (tall_cost h g he (le_refl 131071) hd).le
    rw [hb,hu] at h₁
    exact (Tests.Below.sound (b:=10) (u:=4) (a:=92+10) (w:=38+4)
      (n:=19900000000000000) (by decide +kernel)).not_ge h₁
  have hl := altitude_degree 131071 h.prime.ne_zero
  by_cases hsmall : altitude 131071 H ≤ 1405500
  · have hs := slope_range H
    change H.totalDegree ≤ topSlope H ∧ topSlope H ≤ H.totalDegree + Raw.index H at hs
    by_cases hn : topSlope H=12 ∨ topSlope H=13
    · exact pair_reject h g hd hb hu hn (by omega) hsmall
    have hx := Biv.slopes (r:=topSlope H) (by omega) (by omega) hn (by omega) hsmall
    have hx : Biv.canCut H.totalDegree (Raw.index H) 131071 (topSlope H)
        19900000000000000 (altitude 131071 H) := by rw [hb,hu];exact hx
    obtain ⟨a,w,y,m,e,δ,hm,hg,hc⟩ := hx
    exact hc.sound.not_ge (slope_cost h g hd hm hg).le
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
theorem scalar_false (fam : Family) (hcount : 24350000000000000 = fam.labels.card)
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
abbrev mereScalarCap : ℕ := 24349999999999999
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
  have hm : ∀ x ∈ t, 178353 ≤ (marks w (g x)).card :=
    fun x hx => (hs' _ (hg x hx)).2
  let fam : Aster71.Family := ⟨w,g,t,by rw [ht]; decide,hm,
    fun {x} hx => (hd x hx).trans (by decide),hn⟩
  exact Scalar7109.scalar_false fam ht.symm (fun {x} hx => hd x hx)
end Koala7101.Protocol
end
