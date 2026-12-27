-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import ProximityPrize.SubmissionLower.Upper7101
import ProximityPrize.SubmissionLower.ScalarGrid
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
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
  d≤178363 ∧ e*(L+178363-d)+L≤m*178363

theorem allowed.mono (h : allowed d L m e) (hi : i≤L) : allowed d i m e := by
  exact ⟨h.1,(Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (Nat.add_le_add_right hi _) _)) hi).trans h.2⟩

theorem allowed.fee (h : allowed d L m e) : e*(L+178363-d)≤m*178363 :=
  (Nat.le_add_right _ _).trans h.2

theorem allowed.limit (h : allowed d L m e) : L≤Contact.limitAt d L m e := by
  have := h.2
  unfold Contact.limitAt
  omega

theorem OnLine.limits (h : OnLine p q i j l) (g : OnLine p q a b c)
    (hi : allowed a i m e) (hj : allowed b j m e) (hl : allowed c l m e) :
    OnLine p q (Contact.limitAt a i m e) (Contact.limitAt b j m e) (Contact.limitAt c l m e) := by
  have he := (h.add (OnLine.fixed p q 178363)).sub g (hi.1.trans (Nat.le_add_left _ _))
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
  decide (d≤178363 ∧ e*(j+178363-d)+j ≤ m*178363 ∧ Tests.Below b u (a+b) (w+u) n) &&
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
  | i,[] => decide ((b+u)*178363 < i)
  | i,x::xs => x.passes d b u n i && schedule d b u n (x.high+1) xs

theorem schedule_sound {xs : List Step} (h : schedule d b u n i xs=true)
    (hi : i≤L) (hl : L≤(b+u)*178363) : usable d b u n L := by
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
    ⟨772,516,825,18,2675445,23360912554⟩]) (by decide +kernel)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 24000 in
theorem terminal5 : Contact.GridCertificate 131071 5 5 14000000000000000 :=
  grid_sound (xs:=[
    ⟨12612,4537,10591,278,807625,291487751895443⟩,
    ⟨7857,2913,6773,178,959896,49077582915551⟩,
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
    ⟨2699,1398,2624,64,1783630,1721919488944⟩]) (by decide +kernel)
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
  decide ((d≤178363 ∧ e*(l+178363-d)+l≤m*178363) ∧ d*a≤Contact.limitAt d l m e ∧ Tests.Below b u (a+b) (w+u) n) &&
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
set_option maxHeartbeats 65000000 in
theorem slopes (hr : 10 ≤ r) (hr' : r ≤ 14) (hi : 1310710 ≤ j) (hl : j ≤ 1405500) :
    canCut 10 4 131071 r 19900000000000000 j := by
  interval_cases r
  · by_cases ht1322710 : j ≤ 1322710
    · exact interval_sound (i:=1310710) (l:=1322710) (a:=33184) (w:=14778) (y:=4687) (m:=31535) (e:=890) (δ:=23180590197443567) (by decide +kernel) (by omega) (by omega)
    by_cases ht1347210 : j ≤ 1347210
    · exact interval_sound (i:=1322711) (l:=1347210) (a:=33184) (w:=14778) (y:=4687) (m:=31535) (e:=890) (δ:=23180590197443567) (by decide +kernel) (by omega) (by omega)
    by_cases ht1368710 : j ≤ 1368710
    · exact interval_sound (i:=1347211) (l:=1368710) (a:=33184) (w:=14778) (y:=4687) (m:=31535) (e:=890) (δ:=23180590197443567) (by decide +kernel) (by omega) (by omega)
    by_cases ht1385710 : j ≤ 1385710
    · exact interval_sound (i:=1368711) (l:=1385710) (a:=35424) (w:=16208) (y:=5337) (m:=33793) (e:=966) (δ:=31824322530618029) (by decide +kernel) (by omega) (by omega)
    exact interval_sound (i:=1385711) (l:=1405500) (a:=33723) (w:=15682) (y:=5236) (m:=31893) (e:=873) (δ:=27222629393939807) (by decide +kernel) (by omega) (by omega)
  · by_cases ht1322710 : j ≤ 1322710
    · exact interval_sound (i:=1310710) (l:=1322710) (a:=32071) (w:=14486) (y:=5070) (m:=30205) (e:=863) (δ:=20325354386886069) (by decide +kernel) (by omega) (by omega)
    by_cases ht1347210 : j ≤ 1347210
    · exact interval_sound (i:=1322711) (l:=1347210) (a:=34507) (w:=15382) (y:=4973) (m:=32788) (e:=925) (δ:=27164775808394270) (by decide +kernel) (by omega) (by omega)
    by_cases ht1368710 : j ≤ 1368710
    · exact interval_sound (i:=1347211) (l:=1368710) (a:=34507) (w:=15382) (y:=4973) (m:=32788) (e:=925) (δ:=27164775808394270) (by decide +kernel) (by omega) (by omega)
    by_cases ht1385710 : j ≤ 1385710
    · exact interval_sound (i:=1368711) (l:=1385710) (a:=35211) (w:=15834) (y:=5201) (m:=33500) (e:=949) (δ:=29989602869784478) (by decide +kernel) (by omega) (by omega)
    exact interval_sound (i:=1385711) (l:=1405500) (a:=34756) (w:=16013) (y:=5380) (m:=32823) (e:=894) (δ:=30143751922137563) (by decide +kernel) (by omega) (by omega)
  · by_cases ht1322710 : j ≤ 1322710
    · exact interval_sound (i:=1310710) (l:=1322710) (a:=35951) (w:=16127) (y:=5946) (m:=33905) (e:=963) (δ:=31837994425835054) (by decide +kernel) (by omega) (by omega)
    by_cases ht1347210 : j ≤ 1347210
    · exact interval_sound (i:=1322711) (l:=1347210) (a:=28946) (w:=12909) (y:=4664) (m:=27315) (e:=773) (δ:=13263260837722015) (by decide +kernel) (by omega) (by omega)
    by_cases ht1368710 : j ≤ 1368710
    · exact interval_sound (i:=1347211) (l:=1368710) (a:=35918) (w:=16020) (y:=5456) (m:=34122) (e:=962) (δ:=31931333306085633) (by decide +kernel) (by omega) (by omega)
    by_cases ht1385710 : j ≤ 1385710
    · exact interval_sound (i:=1368711) (l:=1385710) (a:=35903) (w:=16164) (y:=5613) (m:=34153) (e:=967) (δ:=32502021680614329) (by decide +kernel) (by omega) (by omega)
    exact interval_sound (i:=1385711) (l:=1405500) (a:=35099) (w:=16153) (y:=5634) (m:=33132) (e:=901) (δ:=31288811424759600) (by decide +kernel) (by omega) (by omega)
  · by_cases ht1322710 : j ≤ 1322710
    · exact interval_sound (i:=1310710) (l:=1322710) (a:=29319) (w:=13099) (y:=5682) (m:=27546) (e:=780) (δ:=13888331065782890) (by decide +kernel) (by omega) (by omega)
    by_cases ht1347210 : j ≤ 1347210
    · exact interval_sound (i:=1322711) (l:=1347210) (a:=36145) (w:=15993) (y:=6740) (m:=34052) (e:=958) (δ:=31729939755241621) (by decide +kernel) (by omega) (by omega)
    by_cases ht1368710 : j ≤ 1368710
    · exact interval_sound (i:=1347211) (l:=1368710) (a:=32741) (w:=14527) (y:=5737) (m:=30975) (e:=871) (δ:=21669292131999399) (by decide +kernel) (by omega) (by omega)
    by_cases ht1377210 : j ≤ 1377210
    · exact interval_sound (i:=1368711) (l:=1377210) (a:=34829) (w:=15832) (y:=6677) (m:=33102) (e:=940) (δ:=29257177964434523) (by decide +kernel) (by omega) (by omega)
    by_cases ht1385710 : j ≤ 1385710
    · exact interval_sound (i:=1377211) (l:=1385710) (a:=34261) (w:=15554) (y:=6286) (m:=32609) (e:=925) (δ:=27419779041079486) (by decide +kernel) (by omega) (by omega)
    exact interval_sound (i:=1385711) (l:=1405500) (a:=35603) (w:=16142) (y:=6250) (m:=33535) (e:=905) (δ:=32123648760196911) (by decide +kernel) (by omega) (by omega)
  · by_cases ht1322710 : j ≤ 1322710
    · exact interval_sound (i:=1310710) (l:=1322710) (a:=35675) (w:=16131) (y:=7904) (m:=33799) (e:=944) (δ:=31963355504701873) (by decide +kernel) (by omega) (by omega)
    by_cases ht1347210 : j ≤ 1347210
    · exact interval_sound (i:=1322711) (l:=1347210) (a:=35675) (w:=16131) (y:=7904) (m:=33799) (e:=944) (δ:=31963355504701873) (by decide +kernel) (by omega) (by omega)
    by_cases ht1368710 : j ≤ 1368710
    · exact interval_sound (i:=1347211) (l:=1368710) (a:=35675) (w:=16131) (y:=7904) (m:=33799) (e:=944) (δ:=31963355504701873) (by decide +kernel) (by omega) (by omega)
    by_cases ht1385710 : j ≤ 1385710
    · exact interval_sound (i:=1368711) (l:=1385710) (a:=35678) (w:=16130) (y:=7904) (m:=33803) (e:=944) (δ:=31968663952917698) (by decide +kernel) (by omega) (by omega)
    exact interval_sound (i:=1385711) (l:=1405500) (a:=35457) (w:=16194) (y:=7934) (m:=33387) (e:=900) (δ:=32076382211117010) (by decide +kernel) (by omega) (by omega)


set_option maxHeartbeats 18000000 in
theorem remainder (hi : 1405501 ≤ j) (hl : j ≤ 2497082) :
    usable 131071 10 4 19900000000000000 j :=
  schedule_sound (xs:=[
    ⟨16235,7264,15274,410,1408991,1353810769770795⟩,
    ⟨15671,6988,14808,396,1441617,1179277684788465⟩,
    ⟨7125,3365,6814,186,1474242,57437407571471⟩,
    ⟨11101,5402,10761,296,1530138,367912359508530⟩,
    ⟨5522,2634,5386,146,1586034,22049790366910⟩,
    ⟨8738,4522,8577,227,1662604,168338911935286⟩,
    ⟨1637,876,1627,43,1739173,227779815263⟩,
    ⟨9825,5842,9930,256,1863696,387154505574061⟩,
    ⟨1522,931,1565,40,1988219,245203596768⟩,
    ⟨2935,1964,3107,77,2206486,4412035620977⟩,
    ⟨736,485,776,18,2424753,17478698588⟩,
    ⟨15800,8149,15380,269,2497082,2315570123595080⟩]) (by decide +kernel) hi hl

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

theorem slope_reject (g : Source ρ fam R E) (h : Rich fam jets R H 19900000000000000)
    (hb : H.totalDegree=10) (hu : Raw.index H=4) (hd : Fits fam 131071) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178363 ≤ altitude 131071 H
  · have h₁ := (tall_cost h g he (le_refl 131071) hd).le
    rw [hb,hu] at h₁
    exact (Tests.Below.sound (b:=10) (u:=4) (a:=92+10) (w:=38+4)
      (n:=19900000000000000) (by decide +kernel)).not_ge h₁
  have hl := altitude_degree 131071 h.prime.ne_zero
  by_cases hsmall : altitude 131071 H ≤ 1405500
  · have hs := slope_range H
    change H.totalDegree ≤ topSlope H ∧ topSlope H ≤ H.totalDegree + Raw.index H at hs
    have hx := Biv.slopes (r:=topSlope H) (by omega) (by omega) (by omega) hsmall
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
  have hm : ∀ x ∈ t, 178363 ≤ (marks w (g x)).card :=
    fun x hx => (hs' _ (hg x hx)).2
  let fam : Aster71.Family := ⟨w,g,t,by rw [ht]; decide,hm,
    fun {x} hx => (hd x hx).trans (by decide),hn⟩
  exact Scalar7109.scalar_false fam ht.symm (fun {x} hx => hd x hx)
end Koala7101.Protocol
end
