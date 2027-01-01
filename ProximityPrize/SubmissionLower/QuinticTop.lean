-- Proof-evaluation ideas from iwantaname21's PR #1027, adapted for s19pubJetA.
import ProximityPrize.SubmissionLower.RevisedCredit
import ProximityPrize.SubmissionLower.QuinticContact
import ProximityPrize.SubmissionLower.TernarySupply
import ProximityPrize.SubmissionLower.QuinticTopGridCJoin
import ProximityPrize.SubmissionLower.QuinticTopGridBJoin
import ProximityPrize.SubmissionLower.QuinticTopGridA0
set_option Elab.async false
set_option linter.all false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 44000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Quintic.PackedMoments
open Finset
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
private def radix:ℕ:=0x100000000000000000000000000000000
private def tri(d:ℕ):=d *ₙ (d +ₙ 1) *ₙ (d +ₙ 2)
private def jj(d w:ℕ):=
 bif Nat.ble (2 *ₙ d) w then tri d else
  3 *ₙ ((w +ₙ 1) /ₙ 2) *ₙ ((w +ₙ 2) /ₙ 2) *ₙ (2 *ₙ d +ₙ 1 -ₙ w) +ₙ tri (w -ₙ d -ₙ 1)
private theorem joe(d w:ℕ):jj d w=jets6 d w:=by
 unfold jj jets6
 cases h:Nat.ble (2 *ₙ d) w with
 | true=>rw[if_pos (show 2*d≤w from Nat.ble_eq.mp h)];rfl
 | false=>
   rw[if_neg (show ¬(2*d≤w) from fun ht=>by have he:=Nat.ble_eq.mpr ht; change Nat.ble (2 *ₙ d) w=true at he;rw[h] at he;contradiction)]
   rfl
private def val(D W A x a n i:ℕ):=
 let j:=n +ₙ i +ₙ 1
 jj (D +ₙ 1 -ₙ x *ₙ j) (W +ₙ 1 -ₙ j) *ₙ (A -ₙ a *ₙ j) *ₙ (radix +ₙ j)
private theorem ve(D W A x a n i:ℕ):
 val D W A x a n i=radix*driftCore D W A x a (n+i)+driftCore D W A x a (n+i)*(n+i+1):=by
 rw[mul_comm radix,←Nat.mul_add]
 unfold val driftCore
 rw[←joe]
 rfl
private theorem sep{r s t u v z:ℕ}(he:r*u+v=r*s+t)(hv:v≤z*u)(ht:t<r)(hc:z*s<r):
 u=s∧v=t:=by
 have hu:u≤s:=by
  by_contra! h
  have h':=Nat.mul_le_mul_left r h
  rw[Nat.mul_succ] at h'
  omega
 have hl:s≤u:=by
  by_contra! h
  have h':=Nat.mul_le_mul_left r h
  rw[Nat.mul_succ] at h'
  have hh:=Nat.mul_le_mul_left z hu
  omega
 have e:=le_antisymm hu hl
 exact ⟨e,Nat.add_left_cancel (e ▸ he: r*s+v=r*s+t)⟩
private theorem extend{D W A x a n u v:ℕ}(h:DriftSums D W A x a n u v)(m s t:ℕ)
 (hs:blocks (val D W A x a n) m=radix*s+t)(ht:t<radix∧(n+m)*s<radix):
 DriftSums D W A x a (n+m) (u+s) (v+t):=by
 apply DriftSums.extend h m s t
 all_goals
  have he:=hs
  rw[blocks_eq] at he
  simp only[ve,sum_add_distrib,←Finset.mul_sum] at he
  have h₁:(∑i∈range m,driftCore D W A x a (n+i)*(n+i+1))≤(n+m)*∑i∈range m,driftCore D W A x a (n+i):=by
   rw[Finset.mul_sum]
   apply sum_le_sum
   intro j hj
   rw[mul_comm (n+m)]
   exact Nat.mul_le_mul_left _ (by have:=mem_range.mp hj;omega)
  rw[blocks_eq]
  first|exact (sep he h₁ ht.1 ht.2).1|exact (sep he h₁ ht.1 ht.2).2
end Iris71.Geo.Radial.Quintic.PackedMoments

-- For fixed stock and upper endpoint a, the secant weights do not depend
-- on B and b. Certify the two moments once and specialize the final price.
namespace Iris71.Geo.Radial.Quintic.SecantMoments
open Finset
private def Moments (f : ℕ → ℕ) (n s t : ℕ) : Prop :=
  (∑ i ∈ range n, f i) = s ∧ (∑ i ∈ range n, f i * i) = t

private theorem unpack {f : ℕ → ℕ} {n s t : ℕ}
    (h : blocks (fun i => Nat.mul (f i) (Nat.add PackedMoments.radix i)) n = PackedMoments.radix*s+t)
    (hb : t < PackedMoments.radix ∧ n*s < PackedMoments.radix) : Moments f n s t := by
  change blocks (fun i => f i * (PackedMoments.radix + i)) n = _ at h
  rw [blocks_eq] at h
  simp only [mul_add, sum_add_distrib, ← Finset.sum_mul] at h
  rw [mul_comm _ PackedMoments.radix] at h
  refine PackedMoments.sep h ?_ hb.1 hb.2
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_comm n]
  exact Nat.mul_le_mul_left _ (mem_range.mp hi).le

private theorem pay {f : ℕ → ℕ} {n s t : ℕ} (h : Moments f n s t)
    (B b cost : ℕ) (hcost : cost + b*t ≤ B*s) :
    cost ≤ blocks (fun i => f i * (B-b*i)) n := by
  rw [blocks_eq]
  rw [← h.1, ← h.2, Finset.mul_sum, Finset.mul_sum] at hcost
  apply Nat.le_of_add_le_add_right (hcost.trans _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [mul_comm B, mul_left_comm b, ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

private def small (x y : ℕ) := Nat.sub x (Nat.sub x y)
private def large (x y : ℕ) := Nat.add x (Nat.sub y x)
private theorem small_eq (x y : ℕ) : small x y = min x y := by change x-(x-y)=_; omega
private theorem large_eq (x y : ℕ) : large x y = max x y := by change x+(y-x)=_; omega
section
local infixl:65 (priority:=high) "+" => Nat.add
local infixl:65 (priority:=high) "-" => Nat.sub
local infixl:70 (priority:=high) "*" => Nat.mul
local infixl:70 (priority:=high) "/" => Nat.div
private def squareSum (a b n : ℕ) :=
  n*(6*a*(a+1)+3*b*(2*a+1)*(n-1)+b*b*(n-1)*(2*n-1))
private def weight (k D W A hi i : ℕ) :=
  let d := D-5*i
  let w := W-i
  let a := w+4-d
  let T := (d+4*w+1)/k
  let b := large a (T/4+1)
  let U := small d (w/2)+1
  (squareSum a 1 (U-a)-squareSum (4*b-T) 4 (U-b))*(A-hi*i)
end

private theorem ordinary (D W A hi : ℕ) :
    weight 4 D W A hi = fun i => SecantCost.lower (D-5*i) (W-i)*(A-hi*i) := by
  funext i
  simp only [weight, small_eq, large_eq]
  rfl
private theorem ternary (D W A hi : ℕ) :
    weight 3 D W A hi = fun i => Ternary.SecantCost.lower (D-5*i) (W-i)*(A-hi*i) := by
  funext i
  simp only [weight, small_eq, large_eq]
  rfl

private theorem row4_900_88021 :
    Moments (fun i => SecantCost.lower (88021-5*i) (28892-i)*(2091702233-900*i)) 17605
      75081227617098308176060908 339279634052688519500640744936 := by
  rw [← ordinary]
  exact unpack Kq Kq

private theorem row4_900_52000 :
    Moments (fun i => SecantCost.lower (52000-5*i) (17068-i)*(2107664633-900*i)) 10401
      9223260113668575574815324 24632122156087417636141992024 := by
  rw [← ordinary]
  exact unpack Kq Kq

private theorem row4_3000_37000 :
    Moments (fun i => SecantCost.lower (37000-5*i) (12145-i)*(2076055433-3000*i)) 7401
      2325578644127803880986824 4414873317350193605423169948 := by
  rw [← ordinary]
  exact unpack Kq Kq

private theorem row4_6000_37000 :
    Moments (fun i => SecantCost.lower (37000-5*i) (12145-i)*(2021404433-6000*i)) 7401
      2257783044396061318990824 4279005075917427714404937948 := by
  rw [← ordinary]
  exact unpack Kq Kq

private theorem row4_11000_37000 :
    Moments (fun i => SecantCost.lower (37000-5*i) (12145-i)*(1930319433-11000*i)) 7401
      2144790378176490382330824 4052558006862817896041217948 := by
  rw [← ordinary]
  exact unpack Kq Kq

private theorem row3_900_52000 :
    Moments (fun i => Ternary.SecantCost.lower (52000-5*i) (17068-i)*(2107664633-900*i)) 10401
      10676355331866150157999404 32795031511385051615552704908 := by
  rw [← ternary]
  exact unpack Kq Kq

private theorem row3_900_88021 :
    Moments (fun i => Ternary.SecantCost.lower (88021-5*i) (28892-i)*(2091702233-900*i)) 17605
      86899343805685126492236720 451622334065969583501264762276 := by
  rw [← ternary]
  exact unpack Kq Kq

private theorem row3_3000_37000 :
    Moments (fun i => Ternary.SecantCost.lower (37000-5*i) (12145-i)*(2076055433-3000*i)) 7401
      2691460072978192148078220 5876180840853345899665228824 := by
  rw [← ternary]
  exact unpack Kq Kq

private theorem row3_3000_52000 :
    Moments (fun i => Ternary.SecantCost.lower (52000-5*i) (17068-i)*(2053900433-3000*i)) 10401
      10370911840007664532770204 31798169663910702152102569308 := by
  rw [← ternary]
  exact unpack Kq Kq

private theorem row3_6000_37000 :
    Moments (fun i => Ternary.SecantCost.lower (37000-5*i) (12145-i)*(2021404433-6000*i)) 7401
      2611850384551804589954220 5691314438804047958560228824 := by
  rw [← ternary]
  exact unpack Kq Kq

private theorem row3_11000_37000 :
    Moments (fun i => Ternary.SecantCost.lower (37000-5*i) (12145-i)*(1930319433-11000*i)) 7401
      2479167570507825326414220 5383203768721884723385228824 := by
  rw [← ternary]
  exact unpack Kq Kq
end Iris71.Geo.Radial.Quintic.SecantMoments

namespace Iris71.Geo.Radial.Quintic.Wide.Catalog.High17
open Atlas71.Physical.Mixed.Numeric
open Iris71.Geo.Radial.Quintic (drift depthTail DriftSums)
theorem tail37000:depthTail 37000 12145=13854749722921008 :=Kq
theorem tail52000:depthTail 52000 17068=54041066286024870 :=Kq
theorem tail88021:depthTail 88021 28892=443663901883923216 :=Kq
private theorem prefix1x5_52000_10401:DriftSums 52000 17068 2107664633 5 1 10401 130780805078631722664552432 330569604223269297671507157624:=
 Iris71.Geo.Radial.Quintic.PackedMoments.extend (DriftSums.zero 52000 17068 2107664633 5 1) 10401 130780805078631722664552432 330569604223269297671507157624 Kq Kq
private theorem prefix1x5_88021_17605:DriftSums 88021 28892 2091702233 5 1 17605 1065539502522892753471140024 4558655868583201072703698690584:=
 Iris71.Geo.Radial.Quintic.PackedMoments.extend (DriftSums.zero 88021 28892 2091702233 5 1) 17605 1065539502522892753471140024 4558655868583201072703698690584 Kq Kq
theorem drift12001:drift 88021 28892 2091702233 605000 5 1 1 17605=640092743157766914777336015829416:=DriftSums.close prefix1x5_88021_17605 Kq
def b12001:Book:=⟨Grid.plan12001,naD5,4808,2091702233,1,900,1075,801,0,730,640092743157766914777336015829416,443663901883923216,378559312906312374101110240,3225,14802101268728803629338309035064⟩
theorem c12001:b12001.Checked:=⟨naC7,Grid.audit12001.audit,drift12001,tail88021,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_900_88021 b12001.p.B b12001.p.hi (3*b12001.rebate) Kq⟩
theorem drift12004:drift 52000 17068 2107664633 357415 5 1 4 10401=45420743030286079965464978852784:=DriftSums.close prefix1x5_52000_10401 Kq
def b12004:Book:=⟨Grid.plan12004,nac7,2829,2107664633,1,900,1075,801,0,730,45420743030286079965464978852784,54041066286024870,29356709923365114857297926,3225,1049579593530109811085255691772⟩
theorem c12004:b12004.Checked:=⟨nac9,Grid.audit12004.audit,drift12004,tail52000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_900_52000 b12004.p.B b12004.p.hi (3*b12004.rebate) Kq⟩
theorem drift12007:drift 52000 17068 2107664633 375138 5 1 7 10401=46746862426024862093234320132248:=DriftSums.close prefix1x5_52000_10401 Kq
def b12007:Book:=⟨Grid.plan12007,nac7,2829,2107664633,1,900,1075,801,0,730,46746862426024862093234320132248,54041066286024870,31081597101514763309094558,3225,1079435417705538448419931028832⟩
theorem c12007:b12007.Checked:=⟨nac9,Grid.audit12007.audit,drift12007,tail52000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_900_52000 b12007.p.B b12007.p.hi (3*b12007.rebate) Kq⟩
theorem drift12010:drift 52000 17068 2107664633 357415 5 1 10 10401=43437325404946464179435935907040:=DriftSums.close prefix1x5_52000_10401 Kq
def b12010:Book:=⟨Grid.plan12010,nac7,2829,2107664633,1,900,1075,801,0,730,43437325404946464179435935907040,54041066286024870,31795742715683505522908280,3225,1008526056603297448358352371732⟩
theorem c12010:b12010.Checked:=⟨nac9,Grid.audit12010.audit,drift12010,tail52000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_900_52000 b12010.p.B b12010.p.hi (3*b12010.rebate) Kq⟩
theorem drift12012:drift 52000 17068 2107664633 339692 5 1 12 10401=40458357988091335563309058839456:=DriftSums.close prefix1x5_52000_10401 Kq
def b12012:Book:=⟨Grid.plan12012,nac7,2829,2107664633,1,900,1075,801,0,730,40458357988091335563309058839456,54041066286024870,28223616516260486535481344,3225,945827402886418920842154378640⟩
theorem c12012:b12012.Checked:=⟨nac9,Grid.audit12012.audit,drift12012,tail52000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_900_52000 b12012.p.B b12012.p.hi (3*b12012.rebate) Kq⟩
theorem drift12013:drift 52000 17068 2107664633 339692 5 1 13 10401=40127788383868066265637551681832:=DriftSums.close prefix1x5_52000_10401 Kq
def b12013:Book:=⟨Grid.plan12013,nac7,2829,2107664633,1,900,1075,801,0,730,40127788383868066265637551681832,54041066286024870,29176000849083457937536112,3225,937616695501056448296773714632⟩
theorem c12013:b12013.Checked:=⟨nac9,Grid.audit12013.audit,drift12013,tail52000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_900_52000 b12013.p.B b12013.p.hi (3*b12013.rebate) Kq⟩
theorem drift12014:drift 52000 17068 2107664633 339692 5 1 14 10401=39797218779644796967966044524208:=DriftSums.close prefix1x5_52000_10401 Kq
def b12014:Book:=⟨Grid.plan12014,nac7,2829,2107664633,1,900,1075,801,0,730,39797218779644796967966044524208,54041066286024870,30121387330775573709308640,3225,929405988115693975751393050624⟩
theorem c12014:b12014.Checked:=⟨nac9,Grid.audit12014.audit,drift12014,tail52000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_900_52000 b12014.p.B b12014.p.hi (3*b12014.rebate) Kq⟩
theorem drift12015:drift 52000 17068 2107664633 339692 5 1 15 10401=39466649175421527670294537366584:=DriftSums.close prefix1x5_52000_10401 Kq
def b12015:Book:=⟨Grid.plan12015,nac7,2829,2107664633,1,900,1075,801,0,730,39466649175421527670294537366584,54041066286024870,31062485092065797365553502,3225,921195280730331503206012386616⟩
theorem c12015:b12015.Checked:=⟨nac9,Grid.audit12015.audit,drift12015,tail52000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_900_52000 b12015.p.B b12015.p.hi (3*b12015.rebate) Kq⟩
theorem drift12016:drift 52000 17068 2107664633 339692 5 1 16 10401=39136079571198258372623030208960:=DriftSums.close prefix1x5_52000_10401 Kq
def b12016:Book:=⟨Grid.plan12016,nac7,2829,2107664633,1,900,1075,801,0,730,39136079571198258372623030208960,54041066286024870,32013259401879865148888184,3225,912984573344969030660631722608⟩
theorem c12016:b12016.Checked:=⟨nac9,Grid.audit12016.audit,drift12016,tail52000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_900_52000 b12016.p.B b12016.p.hi (3*b12016.rebate) Kq⟩
private theorem prefix901x5_37000_7401:DriftSums 37000 12145 2076055433 5 901 7401 32998931538426410008276272 59326098917481484758424705068:=
 Iris71.Geo.Radial.Quintic.PackedMoments.extend (DriftSums.zero 37000 12145 2076055433 5 901) 7401 32998931538426410008276272 59326098917481484758424705068 Kq Kq
theorem drift16601:drift 37000 12145 2076055433 254314 5 901 1 7401=8332764176345892550086347132340:=DriftSums.close prefix901x5_37000_7401 Kq
def b16601:Book:=⟨Grid.plan16601,nac5,2013,2076055433,901,3000,1075,801,0,770,8332764176345892550086347132340,13854749722921008,4614002213151659782437624,3225,192727529116889245124337882964⟩
theorem c16601:b16601.Checked:=⟨nac6,Grid.audit16601.audit,drift16601,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_3000_37000 b16601.p.B b16601.p.hi (3*b16601.rebate) Kq⟩
theorem drift16604:drift 37000 12145 2076055433 254314 5 901 4 7401=8154785879593448095811073017136:=DriftSums.close prefix901x5_37000_7401 Kq
def b16604:Book:=⟨Grid.plan16604,nac5,2013,2076055433,901,3000,1075,801,0,770,8154785879593448095811073017136,13854749722921008,5135643542103355366003824,3225,188312655799539051518914713016⟩
theorem c16604:b16604.Checked:=⟨nac6,Grid.audit16604.audit,drift16604,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_3000_37000 b16604.p.B b16604.p.hi (3*b16604.rebate) Kq⟩
theorem drift16607:drift 37000 12145 2076055433 266925 5 901 7 7401=8392957108472099098150170968124:=DriftSums.close prefix901x5_37000_7401 Kq
def b16607:Book:=⟨Grid.plan16607,nac5,2013,2076055433,901,3000,1075,801,0,770,8392957108472099098150170968124,13854749722921008,5483204993697368937167850,3225,193673739909220769494533155556⟩
theorem c16607:b16607.Checked:=⟨nac6,Grid.audit16607.audit,drift16607,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_3000_37000 b16607.p.B b16607.p.hi (3*b16607.rebate) Kq⟩
theorem drift16610:drift 37000 12145 2076055433 254314 5 901 10 7401=7798829286088559187260524786728:=DriftSums.close prefix901x5_37000_7401 Kq
def b16610:Book:=⟨Grid.plan16610,nac5,2013,2076055433,901,3000,1075,801,0,770,7798829286088559187260524786728,13854749722921008,5614723703001934316484120,3225,180954533603955395509876096436⟩
theorem c16610:b16610.Checked:=⟨nac6,Grid.audit16610.audit,drift16610,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_3000_37000 b16610.p.B b16610.p.hi (3*b16610.rebate) Kq⟩
theorem drift16612:drift 37000 12145 2076055433 241704 5 901 12 7401=7264060561554039187539311586672:=DriftSums.close prefix901x5_37000_7401 Kq
def b16612:Book:=⟨Grid.plan16612,nac5,2013,2076055433,901,3000,1075,801,0,770,7264060561554039187539311586672,13854749722921008,5015403183666852468569120,3225,169707726930688128661653756240⟩
theorem c16612:b16612.Checked:=⟨nac6,Grid.audit16612.audit,drift16612,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_3000_37000 b16612.p.B b16612.p.hi (3*b16612.rebate) Kq⟩
theorem drift16613:drift 37000 12145 2076055433 241704 5 901 13 7401=7204734462636557702780886881604:=DriftSums.close prefix901x5_37000_7401 Kq
def b16613:Book:=⟨Grid.plan16613,nac5,2013,2076055433,901,3000,1075,801,0,770,7204734462636557702780886881604,13854749722921008,5185369176377838499872128,3225,168236102491571397459846032924⟩
theorem c16613:b16613.Checked:=⟨nac6,Grid.audit16613.audit,drift16613,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_3000_37000 b16613.p.B b16613.p.hi (3*b16613.rebate) Kq⟩
theorem drift16614:drift 37000 12145 2076055433 241704 5 901 14 7401=7145408363719076218022462176536:=DriftSums.close prefix901x5_37000_7401 Kq
def b16614:Book:=⟨Grid.plan16614,nac5,2013,2076055433,901,3000,1075,801,0,770,7145408363719076218022462176536,13854749722921008,5357200612004369509420688,3225,166764478052454666258038309608⟩
theorem c16614:b16614.Checked:=⟨nac6,Grid.audit16614.audit,drift16614,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_3000_37000 b16614.p.B b16614.p.hi (3*b16614.rebate) Kq⟩
theorem drift16615:drift 37000 12145 2076055433 241704 5 901 15 7401=7086082264801594733264037471468:=DriftSums.close prefix901x5_37000_7401 Kq
def b16615:Book:=⟨Grid.plan16615,nac5,2013,2076055433,901,3000,1075,801,0,770,7086082264801594733264037471468,13854749722921008,5523311576085790962965062,3225,165292853613337935056230586292⟩
theorem c16615:b16615.Checked:=⟨nac6,Grid.audit16615.audit,drift16615,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_3000_37000 b16615.p.B b16615.p.hi (3*b16615.rebate) Kq⟩
theorem drift16616:drift 37000 12145 2076055433 241704 5 901 16 7401=7026756165884113248505612766400:=DriftSums.close prefix901x5_37000_7401 Kq
def b16616:Book:=⟨Grid.plan16616,nac5,2013,2076055433,901,3000,1075,801,0,770,7026756165884113248505612766400,13854749722921008,5695877432678057669393088,3225,163821229174221203854422862976⟩
theorem c16616:b16616.Checked:=⟨nac6,Grid.audit16616.audit,drift16616,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_3000_37000 b16616.p.B b16616.p.hi (3*b16616.rebate) Kq⟩
private theorem prefix3001x5_37000_7401:DriftSums 37000 12145 2021404433 5 3001 7401 32069488069860729463151472 57587200639020927939618621468:=
 Iris71.Geo.Radial.Quintic.PackedMoments.extend (DriftSums.zero 37000 12145 2021404433 5 3001) 7401 32069488069860729463151472 57587200639020927939618621468 Kq Kq
theorem drift20001:drift 37000 12145 2021404433 254314 5 3001 1 7401=8098132588359540624752284828740:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20001:Book:=⟨Grid.plan20001,nac5,2013,2021404433,3001,6000,1075,801,0,830,8098132588359540624752284828740,13854749722921008,3936814555957154840381560,3225,187116273974929218378205866964⟩
theorem c20001:b20001.Checked:=⟨nac6,Grid.audit20001.audit,drift20001,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_6000_37000 b20001.p.B b20001.p.hi (3*b20001.rebate) Kq⟩
theorem drift20004:drift 37000 12145 2021404433 254314 5 3001 4 7401=7925370986442477840933428964336:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20004:Book:=⟨Grid.plan20004,nac5,2013,2021404433,3001,6000,1075,801,0,830,7925370986442477840933428964336,13854749722921008,4455143101539102348578112,3225,182837268899011790663800929016⟩
theorem c20004:b20004.Checked:=⟨nac6,Grid.audit20004.audit,drift20004,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_6000_37000 b20004.p.B b20004.p.hi (3*b20004.rebate) Kq⟩
theorem drift20007:drift 37000 12145 2021404433 254314 5 3001 7 7401=7752609384525415057114573099932:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20007:Book:=⟨Grid.plan20007,nac5,2013,2021404433,3001,6000,1075,801,0,830,7752609384525415057114573099932,13854749722921008,4962022605251787913728824,3225,178558263823094362949395991068⟩
theorem c20007:b20007.Checked:=⟨nac6,Grid.audit20007.audit,drift20007,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_6000_37000 b20007.p.B b20007.p.hi (3*b20007.rebate) Kq⟩
theorem drift20010:drift 37000 12145 2021404433 241704 5 3001 10 7401=7175451538047408474765377173608:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20010:Book:=⟨Grid.plan20010,nac5,2013,2021404433,3001,6000,1075,801,0,830,7175451538047408474765377173608,13854749722921008,4536967619752803893481712,3225,166215379042537966728967935556⟩
theorem c20010:b20010.Checked:=⟨nac6,Grid.audit20010.audit,drift20010,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_6000_37000 b20010.p.B b20010.p.hi (3*b20010.rebate) Kq⟩
theorem drift20012:drift 37000 12145 2021404433 241704 5 3001 12 7401=7060277136769366618886139930672:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20012:Book:=⟨Grid.plan20012,nac5,2013,2021404433,3001,6000,1075,801,0,830,7060277136769366618886139930672,13854749722921008,4869903432313530669963380,3225,163362708991926348252697976924⟩
theorem c20012:b20012.Checked:=⟨nac6,Grid.audit20012.audit,drift20012,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_6000_37000 b20012.p.B b20012.p.hi (3*b20012.rebate) Kq⟩
theorem drift20014:drift 37000 12145 2021404433 241704 5 3001 14 7401=6945102735491324763006902687736:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20014:Book:=⟨Grid.plan20014,nac5,2013,2021404433,3001,6000,1075,801,0,830,6945102735491324763006902687736,13854749722921008,4693415801542508235575900,3225,161936373966620539014562997608⟩
theorem c20014:b20014.Checked:=⟨nac6,Grid.audit20014.audit,drift20014,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_6000_37000 b20014.p.B b20014.p.hi (3*b20014.rebate) Kq⟩
theorem drift20015:drift 37000 12145 2021404433 241704 5 3001 15 7401=6887515534852303835067284066268:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20015:Book:=⟨Grid.plan20015,nac5,2013,2021404433,3001,6000,1075,801,0,830,6887515534852303835067284066268,13854749722921008,4860291945036136099077216,3225,160510038941314729776428018292⟩
theorem c20015:b20015.Checked:=⟨nac6,Grid.audit20015.audit,drift20015,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_6000_37000 b20015.p.B b20015.p.hi (3*b20015.rebate) Kq⟩
theorem drift20016:drift 37000 12145 2021404433 241704 5 3001 16 7401=6829928334213282907127665444800:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20016:Book:=⟨Grid.plan20016,nac5,2013,2021404433,3001,6000,1075,801,0,830,6829928334213282907127665444800,13854749722921008,5025866405481437903640064,3225,159083703916008920538293038976⟩
theorem c20016:b20016.Checked:=⟨nac6,Grid.audit20016.audit,drift20016,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_6000_37000 b20016.p.B b20016.p.hi (3*b20016.rebate) Kq⟩
private theorem prefix6001x5_37000_7401:DriftSums 37000 12145 1930319433 5 6001 7401 30534721903329930017087472 54730749494919993471872433468:=
 Iris71.Geo.Radial.Quintic.PackedMoments.extend (DriftSums.zero 37000 12145 1930319433 5 6001) 7401 30534721903329930017087472 54730749494919993471872433468 Kq Kq
theorem drift23001:drift 37000 12145 1930319433 254314 5 6001 1 7401=7710676516628527828893710920740:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23001:Book:=⟨Grid.plan23001,nac5,2013,1930319433,6001,11000,1075,801,0,919,7710676516628527828893710920740,13854749722921008,3258832756871373163211100,3225,177764182071662507134652506964⟩
theorem c23001:b23001.Checked:=⟨nac6,Grid.audit23001.audit,drift23001,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_11000_37000 b23001.p.B b23001.p.hi (3*b23001.rebate) Kq⟩
theorem drift23004:drift 37000 12145 1930319433 254314 5 6001 4 7401=7546484268143767848478093620336:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23004:Book:=⟨Grid.plan23004,nac5,2013,1930319433,6001,11000,1075,801,0,919,7546484268143767848478093620336,13854749722921008,3718082444774800021256512,3225,173711624064799689238611289016⟩
theorem c23004:b23004.Checked:=⟨nac6,Grid.audit23004.audit,drift23004,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_11000_37000 b23004.p.B b23004.p.hi (3*b23004.rebate) Kq⟩
theorem drift23007:drift 37000 12145 1930319433 254314 5 6001 7 7401=7382292019659007868062476319932:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23007:Book:=⟨Grid.plan23007,nac5,2013,1930319433,6001,11000,1075,801,0,919,7382292019659007868062476319932,13854749722921008,4207456437092075828397352,3225,169659066057936871342570071068⟩
theorem c23007:b23007.Checked:=⟨nac6,Grid.audit23007.audit,drift23007,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_11000_37000 b23007.p.B b23007.p.hi (3*b23007.rebate) Kq⟩
theorem drift23010:drift 37000 12145 1930319433 241704 5 6001 10 7401=6833056927973257470131385997608:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23010:Book:=⟨Grid.plan23010,nac5,2013,1930319433,6001,11000,1075,801,0,919,6833056927973257470131385997608,13854749722921008,3842517580736584354440144,3225,157942091830426478171478695556⟩
theorem c23010:b23010.Checked:=⟨nac6,Grid.audit23010.audit,drift23010,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_11000_37000 b23010.p.B b23010.p.hi (3*b23010.rebate) Kq⟩
theorem drift23012:drift 37000 12145 1930319433 241704 5 6001 12 7401=6723595428983417483187641130672:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23012:Book:=⟨Grid.plan23012,nac5,2013,1930319433,6001,11000,1075,801,0,919,6723595428983417483187641130672,13854749722921008,4164334544635624164663456,3225,155240386492517932907451216924⟩
theorem c23012:b23012.Checked:=⟨nac6,Grid.audit23012.audit,drift23012,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_11000_37000 b23012.p.B b23012.p.hi (3*b23012.rebate) Kq⟩
theorem drift23014:drift 37000 12145 1930319433 229093 5 6001 14 7401=6229060552070683748798406154344:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23014:Book:=⟨Grid.plan23014,nac5,2013,1930319433,6001,11000,1075,801,0,919,6229060552070683748798406154344,13854749722921008,4183761505135869157972560,3225,144873550003835753538246137120⟩
theorem c23014:b23014.Checked:=⟨nac6,Grid.audit23014.audit,drift23014,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_11000_37000 b23014.p.B b23014.p.hi (3*b23014.rebate) Kq⟩
theorem drift23015:drift 37000 12145 1930319433 229093 5 6001 15 7401=6174329802575763755326533720876:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23015:Book:=⟨Grid.plan23015,nac5,2013,1930319433,6001,11000,1075,801,0,919,6174329802575763755326533720876,13854749722921008,4334409348605190965796900,3225,143522697334881480906232397804⟩
theorem c23015:b23015.Checked:=⟨nac6,Grid.audit23015.audit,drift23015,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_11000_37000 b23015.p.B b23015.p.hi (3*b23015.rebate) Kq⟩
theorem drift23016:drift 37000 12145 1930319433 229093 5 6001 16 7401=6119599053080843761854661287408:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23016:Book:=⟨Grid.plan23016,nac5,2013,1930319433,6001,11000,1075,801,0,919,6119599053080843761854661287408,13854749722921008,4494628240929697092120340,3225,142171844665927208274218658488⟩
theorem c23016:b23016.Checked:=⟨nac6,Grid.audit23016.audit,drift23016,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row4_11000_37000 b23016.p.B b23016.p.hi (3*b23016.rebate) Kq⟩
theorem rows1:Row 1075 1293 801 0 730 1 900 1 16:=
 (Row.extend 11 (Row.extend 6 (Row.extend 3 (Row.single c12001) (Row.single c12004)) (Row.extend 9 (Row.single c12007) (Row.single c12010))) (Row.extend 13 (Row.extend 12 (Row.single c12012) (Row.single c12013)) (Row.extend 14 (Row.single c12014) (Row.extend 15 (Row.single c12015) (Row.single c12016)))))
theorem rows901:Row 1075 1293 801 0 770 901 3000 1 16:=
 (Row.extend 11 (Row.extend 6 (Row.extend 3 (Row.single c16601) (Row.single c16604)) (Row.extend 9 (Row.single c16607) (Row.single c16610))) (Row.extend 13 (Row.extend 12 (Row.single c16612) (Row.single c16613)) (Row.extend 14 (Row.single c16614) (Row.extend 15 (Row.single c16615) (Row.single c16616)))))
theorem rows3001:Row 1075 1293 801 0 830 3001 6000 1 16:=
 (Row.extend 11 (Row.extend 6 (Row.extend 3 (Row.single c20001) (Row.single c20004)) (Row.extend 9 (Row.single c20007) (Row.single c20010))) (Row.extend 14 (Row.extend 13 (Row.single c20012) (Row.single c20014)) (Row.extend 15 (Row.single c20015) (Row.single c20016))))
theorem rows6001:Row 1075 1293 801 0 919 6001 11000 1 16:=
 (Row.extend 11 (Row.extend 6 (Row.extend 3 (Row.single c23001) (Row.single c23004)) (Row.extend 9 (Row.single c23007) (Row.single c23010))) (Row.extend 14 (Row.extend 13 (Row.single c23012) (Row.single c23014)) (Row.extend 15 (Row.single c23015) (Row.single c23016))))
theorem lookup{a b:ℕ}(ha:0<a)(ha':a≤11000)
  (hb:1≤b)(hb':b≤16):
  ∃r:Book,r.Checked∧r.lo=1075∧r.p.top=1293∧r.simple=801∧r.save=0 ∧
   r.fee=Quintic.Catalog.charge true a b∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 unfold Quintic.Catalog.charge
 rw[if_neg (show ¬ 80<b by omega)]
 by_cases h:a≤900
 · rw[if_pos h]
   exact rows1 a b ha h hb hb'
 rw[if_neg h]
 by_cases j:a≤3000
 · rw[if_pos j]
   exact rows901 a b (by omega) j hb hb'
 rw[if_neg j]
 by_cases t:a≤6000
 · rw[if_pos t]
   exact rows3001 a b (by omega) t hb hb'
 rw[if_neg t]
 exact rows6001 a b (by omega) ha' hb hb'
noncomputable section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d h m l t j k:ℕ}{μ:ℚ}{peak:Bool}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
theorem price(hor:Orthogonal4 F H)
  (hl:1108≤h)(hu:h≤1293)(hm':m≤h)(hm:801≤ m)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(hb':planeB F≤16)(on₀:On g s P Γ)
  (hp:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178286≤(marks r (g z)).card)
  (he:(a+924≤B₀.natDegree∧1108≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→HasMixedLift g s U₀ h τ C)
  (law:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hw:μ≤rate p7000 h):
  Γ.card<Quintic.Catalog.charge true (planeA F) (planeB F)*100000000000000:=by
 obtain⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩:=lookup ha ha' hb hb'
 have win:b.Window (planeA F) (planeB F) h m:=⟨by omega,by omega,by omega,by omega,hm',ht⟩
 have hi:h≤b.p.top:=win.high
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩:=hc.ready
 have hh:HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h):=by
  unfold Book.tangent Book.breadth
  apply lif<;>omega
 rw[←h₄]
 apply Book.label_bound hor hc win hx hy ha ha' hb on₀ hp hμ hr hs ch agree he hh law graph light
 apply hw.trans
 have hprice:=na1l hi
 unfold rate
 gcongr
end
end Iris71.Geo.Radial.Quintic.Wide.Catalog.High17
namespace Iris71.Geo.Radial.Quintic.Ternary.Wide.Catalog.High17
open Atlas71.Physical.Mixed.Numeric
open Iris71.Geo.Radial.Quintic (drift depthTail DriftSums)
theorem tail37000:depthTail 37000 12145=13854749722921008 :=Kq
theorem tail52000:depthTail 52000 17068=54041066286024870 :=Kq
theorem tail88021:depthTail 88021 28892=443663901883923216 :=Kq
private theorem prefix1x5_52000_10401:DriftSums 52000 17068 2107664633 5 1 10401 130780805078631722664552432 330569604223269297671507157624:=
 Iris71.Geo.Radial.Quintic.PackedMoments.extend (DriftSums.zero 52000 17068 2107664633 5 1) 10401 130780805078631722664552432 330569604223269297671507157624 Kq Kq
private theorem prefix1x5_88021_17605:DriftSums 88021 28892 2091702233 5 1 17605 1065539502522892753471140024 4558655868583201072703698690584:=
 Iris71.Geo.Radial.Quintic.PackedMoments.extend (DriftSums.zero 88021 28892 2091702233 5 1) 17605 1065539502522892753471140024 4558655868583201072703698690584 Kq Kq
theorem drift12001:drift 52000 17068 2107664633 375138 5 1 1 10401=48730280051364477879263363077992:=DriftSums.close prefix1x5_52000_10401 Kq
def b12001:Book:=⟨Grid.plan12001,nac7,2829,2107664633,1,900,1075,801,0,730,48730280051364477879263363077992,54041066286024870,31612037066995983442272756,3225,976680372987862170781230575757⟩
theorem c12001:b12001.Checked:=⟨nac9,Grid.audit12001.audit,drift12001,tail52000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_900_52000 b12001.p.B b12001.p.hi (4*b12001.rebate) Kq⟩
theorem drift12004:drift 52000 17068 2107664633 392861 5 1 4 10401=50056399447103260007032704357456:=DriftSums.close prefix1x5_52000_10401 Kq
def b12004:Book:=⟨Grid.plan12004,nac7,2829,2107664633,1,900,1075,801,0,730,50056399447103260007032704357456,54041066286024870,33280308440814755996242200,3225,999388360740989326882121906349⟩
theorem c12004:b12004.Checked:=⟨nac9,Grid.audit12004.audit,drift12004,tail52000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_900_52000 b12004.p.B b12004.p.hi (4*b12004.rebate) Kq⟩
theorem drift12007:drift 52000 17068 2107664633 392861 5 1 7 10401=49064690634433452114018182884584:=DriftSums.close prefix1x5_52000_10401 Kq
def b12007:Book:=⟨Grid.plan12007,nac7,2829,2107664633,1,900,1075,801,0,730,49064690634433452114018182884584,54041066286024870,36108541804888541176382088,3225,974792087107450538170457377668⟩
theorem c12007:b12007.Checked:=⟨nac9,Grid.audit12007.audit,drift12007,tail52000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_900_52000 b12007.p.B b12007.p.hi (4*b12007.rebate) Kq⟩
theorem drift12010:drift 52000 17068 2107664633 375138 5 1 10 10401=45755153613355054200219798659376:=DriftSums.close prefix1x5_52000_10401 Kq
def b12010:Book:=⟨Grid.plan12010,nac7,2829,2107664633,1,900,1075,801,0,730,45755153613355054200219798659376,54041066286024870,36692404943212469673410892,3225,911090309965092067550125165941⟩
theorem c12010:b12010.Checked:=⟨nac9,Grid.audit12010.audit,drift12010,tail52000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_900_52000 b12010.p.B b12010.p.hi (4*b12010.rebate) Kq⟩
theorem drift12012:drift 52000 17068 2107664633 357415 5 1 12 10401=42776186196499925584092921591792:=DriftSums.close prefix1x5_52000_10401 Kq
def b12012:Book:=⟨Grid.plan12012,nac7,2829,2107664633,1,900,1075,801,0,730,42776186196499925584092921591792,54041066286024870,32819517957073295189314090,3225,855587290700579859833681130441⟩
theorem c12012:b12012.Checked:=⟨nac9,Grid.audit12012.audit,drift12012,tail52000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_900_52000 b12012.p.B b12012.p.hi (4*b12012.rebate) Kq⟩
theorem drift12013:drift 52000 17068 2107664633 357415 5 1 13 10401=42445616592276656286421414434168:=DriftSums.close prefix1x5_52000_10401 Kq
def b12013:Book:=⟨Grid.plan12013,nac7,2829,2107664633,1,900,1075,801,0,730,42445616592276656286421414434168,54041066286024870,33765910047233322218917632,3225,847388532822733596929792954214⟩
theorem c12013:b12013.Checked:=⟨nac9,Grid.audit12013.audit,drift12013,tail52000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_900_52000 b12013.p.B b12013.p.hi (4*b12013.rebate) Kq⟩
theorem drift12014:drift 52000 17068 2107664633 357415 5 1 14 10401=42115046988053386988749907276544:=DriftSums.close prefix1x5_52000_10401 Kq
def b12014:Book:=⟨Grid.plan12014,nac7,2829,2107664633,1,900,1075,801,0,730,42115046988053386988749907276544,54041066286024870,34706984873508535443067105,3225,839189774944887334025904777987⟩
theorem c12014:b12014.Checked:=⟨nac9,Grid.audit12014.audit,drift12014,tail52000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_900_52000 b12014.p.B b12014.p.hi (4*b12014.rebate) Kq⟩
theorem drift12015:drift 52000 17068 2107664633 339692 5 1 15 10401=39466649175421527670294537366584:=DriftSums.close prefix1x5_52000_10401 Kq
def b12015:Book:=⟨Grid.plan12015,nac7,2829,2107664633,1,900,1075,801,0,730,39466649175421527670294537366584,54041066286024870,33318773922361783896434085,3225,783686755680375126309460742487⟩
theorem c12015:b12015.Checked:=⟨nac9,Grid.audit12015.audit,drift12015,tail52000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_900_52000 b12015.p.B b12015.p.hi (4*b12015.rebate) Kq⟩
theorem drift12016:drift 88021 28892 2091702233 600000 5 1 16 17605=566385207616404434919424835350656:=DriftSums.close prefix1x5_88021_17605 Kq
def b12016:Book:=⟨Grid.plan12016,naD5,4808,2091702233,1,900,1075,801,0,730,566385207616404434919424835350656,443663901883923216,484045815384823188390412288,3225,11228412234588890639830448950896⟩
theorem c12016:b12016.Checked:=⟨naC7,Grid.audit12016.audit,drift12016,tail88021,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_900_88021 b12016.p.B b12016.p.hi (4*b12016.rebate) Kq⟩
private theorem prefix901x5_37000_7401:DriftSums 37000 12145 2076055433 5 901 7401 32998931538426410008276272 59326098917481484758424705068:=
 Iris71.Geo.Radial.Quintic.PackedMoments.extend (DriftSums.zero 37000 12145 2076055433 5 901) 7401 32998931538426410008276272 59326098917481484758424705068 Kq Kq
private theorem nv3I:DriftSums 52000 17068 2053900433 5 901 10401 127303569231734844129026832 321558709383613459416627448824:=
 Iris71.Geo.Radial.Quintic.PackedMoments.extend (DriftSums.zero 52000 17068 2053900433 5 901) 10401 127303569231734844129026832 321558709383613459416627448824 Kq Kq
theorem drift16601:drift 37000 12145 2076055433 266925 5 901 1 7401=8748913701976988006700719198532:=DriftSums.close prefix901x5_37000_7401 Kq
def b16601:Book:=⟨Grid.plan16601,nac5,2013,2076055433,901,3000,1075,801,0,770,8748913701976988006700719198532,13854749722921008,5445460936511020179927354,3225,175197359364285975356695796757⟩
theorem c16601:b16601.Checked:=⟨nac6,Grid.audit16601.audit,drift16601,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_3000_37000 b16601.p.B b16601.p.hi (4*b16601.rebate) Kq⟩
theorem drift16604:drift 37000 12145 2076055433 279536 5 901 4 7401=8987084930855639009039817149520:=DriftSums.close prefix901x5_37000_7401 Kq
def b16604:Book:=⟨Grid.plan16604,nac5,2013,2076055433,901,3000,1075,801,0,770,8987084930855639009039817149520,13854749722921008,5778672388811872400074680,3225,179275724478727961226800483244⟩
theorem c16604:b16604.Checked:=⟨nac6,Grid.audit16604.audit,drift16604,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_3000_37000 b16604.p.B b16604.p.hi (4*b16604.rebate) Kq⟩
theorem drift16607:drift 37000 12145 2076055433 279536 5 901 7 7401=8809106634103194554764543034316:=DriftSums.close prefix901x5_37000_7401 Kq
def b16607:Book:=⟨Grid.plan16607,nac5,2013,2076055433,901,3000,1075,801,0,770,8809106634103194554764543034316,13854749722921008,6291991775930244468252800,3225,174868588848087951802051561626⟩
theorem c16607:b16607.Checked:=⟨nac6,Grid.audit16607.audit,drift16607,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_3000_37000 b16607.p.B b16607.p.hi (4*b16607.rebate) Kq⟩
theorem drift16610:drift 52000 17068 2053900433 375138 5 901 10 10401=44540819260618411362708593214576:=DriftSums.close nv3I Kq
def b16610:Book:=⟨Grid.plan16610,nac7,2829,2053900433,901,3000,1075,801,0,770,44540819260618411362708593214576,54041066286024870,32235332916854963568977216,3225,885185814883444383455305131441⟩
theorem c16610:b16610.Checked:=⟨nac9,Grid.audit16610.audit,drift16610,tail52000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_3000_52000 b16610.p.B b16610.p.hi (4*b16610.rebate) Kq⟩
theorem drift16612:drift 37000 12145 2076055433 254314 5 901 12 7401=7680177088253596217743675376592:=DriftSums.close prefix901x5_37000_7401 Kq
def b16612:Book:=⟨Grid.plan16612,nac5,2013,2076055433,901,3000,1075,801,0,770,7680177088253596217743675376592,13854749722921008,5759417271613525518285980,3225,153490451727283951787595423798⟩
theorem c16612:b16612.Checked:=⟨nac6,Grid.audit16612.audit,drift16612,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_3000_37000 b16612.p.B b16612.p.hi (4*b16612.rebate) Kq⟩
theorem drift16613:drift 37000 12145 2076055433 254314 5 901 13 7401=7620850989336114732985250671524:=DriftSums.close prefix901x5_37000_7401 Kq
def b16613:Book:=⟨Grid.plan16613,nac5,2013,2076055433,901,3000,1075,801,0,770,7620850989336114732985250671524,13854749722921008,5927901420835769073137046,3225,152021406517070615312679116592⟩
theorem c16613:b16613.Checked:=⟨nac6,Grid.audit16613.audit,drift16613,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_3000_37000 b16613.p.B b16613.p.hi (4*b16613.rebate) Kq⟩
theorem drift16614:drift 37000 12145 2076055433 254314 5 901 14 7401=7561524890418633248226825966456:=DriftSums.close prefix901x5_37000_7401 Kq
def b16614:Book:=⟨Grid.plan16614,nac5,2013,2076055433,901,3000,1075,801,0,770,7561524890418633248226825966456,13854749722921008,6099296852023047638300160,3225,150552361306857278837762809386⟩
theorem c16614:b16614.Checked:=⟨nac6,Grid.audit16614.audit,drift16614,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_3000_37000 b16614.p.B b16614.p.hi (4*b16614.rebate) Kq⟩
theorem drift16615:drift 37000 12145 2076055433 254314 5 901 15 7401=7502198791501151763468401261388:=DriftSums.close prefix901x5_37000_7401 Kq
def b16615:Book:=⟨Grid.plan16615,nac5,2013,2076055433,901,3000,1075,801,0,770,7502198791501151763468401261388,13854749722921008,6268074188279182965154368,3225,149083316096643942362846502180⟩
theorem c16615:b16615.Checked:=⟨nac6,Grid.audit16615.audit,drift16615,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_3000_37000 b16615.p.B b16615.p.hi (4*b16615.rebate) Kq⟩
theorem drift16616:drift 37000 12145 2076055433 254314 5 901 16 7401=7442872692583670278709976556320:=DriftSums.close prefix901x5_37000_7401 Kq
def b16616:Book:=⟨Grid.plan16616,nac5,2013,2076055433,901,3000,1075,801,0,770,7442872692583670278709976556320,13854749722921008,5844533449651968447158016,3225,147614270886430605887930194974⟩
theorem c16616:b16616.Checked:=⟨nac6,Grid.audit16616.audit,drift16616,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_3000_37000 b16616.p.B b16616.p.hi (4*b16616.rebate) Kq⟩
private theorem prefix3001x5_37000_7401:DriftSums 37000 12145 2021404433 5 3001 7401 32069488069860729463151472 57587200639020927939618621468:=
 Iris71.Geo.Radial.Quintic.PackedMoments.extend (DriftSums.zero 37000 12145 2021404433 5 3001) 7401 32069488069860729463151472 57587200639020927939618621468 Kq Kq
theorem drift20001:drift 37000 12145 2021404433 266925 5 3001 1 7401=8502560902408554284012088042132:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20001:Book:=⟨Grid.plan20001,nac5,2013,2021404433,3001,6000,1075,801,0,830,8502560902408554284012088042132,13854749722921008,4729704676011610871960776,3225,170023555145019574074462371757⟩
theorem c20001:b20001.Checked:=⟨nac6,Grid.audit20001.audit,drift20001,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_6000_37000 b20001.p.B b20001.p.hi (4*b20001.rebate) Kq⟩
theorem drift20004:drift 37000 12145 2021404433 266925 5 3001 4 7401=8329799300491491500193232177728:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20004:Book:=⟨Grid.plan20004,nac5,2013,2021404433,3001,6000,1075,801,0,830,8329799300491491500193232177728,13854749722921008,5238237932135251811740548,3225,165755069315916538105542200139⟩
theorem c20004:b20004.Checked:=⟨nac6,Grid.audit20004.audit,drift20004,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_6000_37000 b20004.p.B b20004.p.hi (4*b20004.rebate) Kq⟩
theorem drift20007:drift 37000 12145 2021404433 279536 5 3001 7 7401=8561466012623442375634179526716:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20007:Book:=⟨Grid.plan20007,nac5,2013,2021404433,3001,6000,1075,801,0,830,8561466012623442375634179526716,13854749722921008,5534349630599779313632744,3225,169721094786709204057600195626⟩
theorem c20007:b20007.Checked:=⟨nac6,Grid.audit20007.audit,drift20007,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_6000_37000 b20007.p.B b20007.p.hi (4*b20007.rebate) Kq⟩
theorem drift20010:drift 37000 12145 2021404433 266925 5 3001 10 7401=7984276096657365932555520448920:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20010:Book:=⟨Grid.plan20010,nac5,2013,2021404433,3001,6000,1075,801,0,830,7984276096657365932555520448920,13854749722921008,5668235951117094547788470,3225,158640926267411478157341914109⟩
theorem c20010:b20010.Checked:=⟨nac6,Grid.audit20010.audit,drift20010,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_6000_37000 b20010.p.B b20010.p.hi (4*b20010.rebate) Kq⟩
theorem drift20012:drift 37000 12145 2021404433 266925 5 3001 12 7401=7869101695379324076676283205984:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20012:Book:=⟨Grid.plan20012,nac5,2013,2021404433,3001,6000,1075,801,0,830,7869101695379324076676283205984,13854749722921008,5393434832040355037989248,3225,155795269048009454178061799697⟩
theorem c20012:b20012.Checked:=⟨nac6,Grid.audit20012.audit,drift20012,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_6000_37000 b20012.p.B b20012.p.hi (4*b20012.rebate) Kq⟩
theorem drift20014:drift 37000 12145 2021404433 254314 5 3001 14 7401=7349498980052268561537242749656:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20014:Book:=⟨Grid.plan20014,nac5,2013,2021404433,3001,6000,1075,801,0,830,7349498980052268561537242749656,13854749722921008,5394187950804462000777720,3225,146137929138412740267443575386⟩
theorem c20014:b20014.Checked:=⟨nac6,Grid.audit20014.audit,drift20014,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_6000_37000 b20014.p.B b20014.p.hi (4*b20014.rebate) Kq⟩
theorem drift20015:drift 37000 12145 2021404433 254314 5 3001 15 7401=7291911779413247633597624128188:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20015:Book:=⟨Grid.plan20015,nac5,2013,2021404433,3001,6000,1075,801,0,830,7291911779413247633597624128188,13854749722921008,5557758986346212608331200,3225,144715100528711728277803518180⟩
theorem c20015:b20015.Checked:=⟨nac6,Grid.audit20015.audit,drift20015,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_6000_37000 b20015.p.B b20015.p.hi (4*b20015.rebate) Kq⟩
theorem drift20016:drift 37000 12145 2021404433 254314 5 3001 16 7401=7234324578774226705658005506720:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20016:Book:=⟨Grid.plan20016,nac5,2013,2021404433,3001,6000,1075,801,0,830,7234324578774226705658005506720,13854749722921008,5720468992330654228534648,3225,143292271919010716288163460974⟩
theorem c20016:b20016.Checked:=⟨nac6,Grid.audit20016.audit,drift20016,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_6000_37000 b20016.p.B b20016.p.hi (4*b20016.rebate) Kq⟩
private theorem prefix6001x5_37000_7401:DriftSums 37000 12145 1930319433 5 6001 7401 30534721903329930017087472 54730749494919993471872433468:=
 Iris71.Geo.Radial.Quintic.PackedMoments.extend (DriftSums.zero 37000 12145 1930319433 5 6001) 7401 30534721903329930017087472 54730749494919993471872433468 Kq Kq
theorem drift23001:drift 37000 12145 1930319433 266925 5 6001 1 7401=8095749894551421576339201030132:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23001:Book:=⟨Grid.plan23001,nac5,2013,1930319433,6001,11000,1075,801,0,919,8095749894551421576339201030132,13854749722921008,3962694686204179793002606,3225,161400548112908905270739996757⟩
theorem c23001:b23001.Checked:=⟨nac6,Grid.audit23001.audit,drift23001,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_11000_37000 b23001.p.B b23001.p.hi (4*b23001.rebate) Kq⟩
theorem drift23004:drift 37000 12145 1930319433 266925 5 6001 4 7401=7931557646066661595923583729728:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23004:Book:=⟨Grid.plan23004,nac5,2013,1930319433,6001,11000,1075,801,0,919,7931557646066661595923583729728,13854749722921008,4452622803300553014771000,3225,157363145286367491728201075139⟩
theorem c23004:b23004.Checked:=⟨nac6,Grid.audit23004.audit,drift23004,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_11000_37000 b23004.p.B b23004.p.hi (4*b23004.rebate) Kq⟩
theorem drift23007:drift 37000 12145 1930319433 266925 5 6001 7 7401=7767365397581901615507966429324:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23007:Book:=⟨Grid.plan23007,nac5,2013,1930319433,6001,11000,1075,801,0,919,7767365397581901615507966429324,13854749722921008,4366787708052260323775782,3225,153325742459826078185662153521⟩
theorem c23007:b23007.Checked:=⟨nac6,Grid.audit23007.audit,drift23007,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_11000_37000 b23007.p.B b23007.p.hi (4*b23007.rebate) Kq⟩
theorem drift23010:drift 37000 12145 1930319433 254314 5 6001 10 7401=7218099771174247887646859019528:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23010:Book:=⟨Grid.plan23010,nac5,2013,1930319433,6001,11000,1075,801,0,919,7218099771174247887646859019528,13854749722921008,4524705727264070901192510,3225,142817945017546589526117107004⟩
theorem c23010:b23010.Checked:=⟨nac6,Grid.audit23010.audit,drift23010,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_11000_37000 b23010.p.B b23010.p.hi (4*b23010.rebate) Kq⟩
theorem drift23012:drift 37000 12145 1930319433 254314 5 6001 12 7401=7108638272184407900703114152592:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23012:Book:=⟨Grid.plan23012,nac5,2013,1930319433,6001,11000,1075,801,0,919,7108638272184407900703114152592,13854749722921008,4834153552340762886418090,3225,140126343133185647164424492592⟩
theorem c23012:b23012.Checked:=⟨nac6,Grid.audit23012.audit,drift23012,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_11000_37000 b23012.p.B b23012.p.hi (4*b23012.rebate) Kq⟩
theorem drift23014:drift 37000 12145 1930319433 241704 5 6001 14 7401=6614133929993577496243896263736:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23014:Book:=⟨Grid.plan23014,nac5,2013,1930319433,6001,11000,1075,801,0,919,6614133929993577496243896263736,13854749722921008,4306775274061530153686168,3225,130964966424979256642057356836⟩
theorem c23014:b23014.Checked:=⟨nac6,Grid.audit23014.audit,drift23014,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_11000_37000 b23014.p.B b23014.p.hi (4*b23014.rebate) Kq⟩
theorem drift23015:drift 37000 12145 1930319433 241704 5 6001 15 7401=6559403180498657502772023830268:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23015:Book:=⟨Grid.plan23015,nac5,2013,1930319433,6001,11000,1075,801,0,919,6559403180498657502772023830268,13854749722921008,4467895416323728086707184,3225,129619165482798785461211049630⟩
theorem c23015:b23015.Checked:=⟨nac6,Grid.audit23015.audit,drift23015,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_11000_37000 b23015.p.B b23015.p.hi (4*b23015.rebate) Kq⟩
theorem drift23016:drift 37000 12145 1930319433 241704 5 6001 16 7401=6504672431003737509300151396800:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23016:Book:=⟨Grid.plan23016,nac5,2013,1930319433,6001,11000,1075,801,0,919,6504672431003737509300151396800,13854749722921008,4620853571876293779146208,3225,128273364540618314280364742424⟩
theorem c23016:b23016.Checked:=⟨nac6,Grid.audit23016.audit,drift23016,tail37000,by decide+kernel,by decide+kernel,
 SecantMoments.pay SecantMoments.row3_11000_37000 b23016.p.B b23016.p.hi (4*b23016.rebate) Kq⟩
theorem rows1:Row 1075 1293 801 0 730 1 900 1 16:=
 (Row.extend 11 (Row.extend 6 (Row.extend 3 (Row.single c12001) (Row.single c12004)) (Row.extend 9 (Row.single c12007) (Row.single c12010))) (Row.extend 13 (Row.extend 12 (Row.single c12012) (Row.single c12013)) (Row.extend 14 (Row.single c12014) (Row.extend 15 (Row.single c12015) (Row.single c12016)))))
theorem rows901:Row 1075 1293 801 0 770 901 3000 1 16:=
 (Row.extend 11 (Row.extend 6 (Row.extend 3 (Row.single c16601) (Row.single c16604)) (Row.extend 9 (Row.single c16607) (Row.single c16610))) (Row.extend 13 (Row.extend 12 (Row.single c16612) (Row.single c16613)) (Row.extend 14 (Row.single c16614) (Row.extend 15 (Row.single c16615) (Row.single c16616)))))
theorem rows3001:Row 1075 1293 801 0 830 3001 6000 1 16:=
 (Row.extend 11 (Row.extend 6 (Row.extend 3 (Row.single c20001) (Row.single c20004)) (Row.extend 9 (Row.single c20007) (Row.single c20010))) (Row.extend 14 (Row.extend 13 (Row.single c20012) (Row.single c20014)) (Row.extend 15 (Row.single c20015) (Row.single c20016))))
theorem rows6001:Row 1075 1293 801 0 919 6001 11000 1 16:=
 (Row.extend 11 (Row.extend 6 (Row.extend 3 (Row.single c23001) (Row.single c23004)) (Row.extend 9 (Row.single c23007) (Row.single c23010))) (Row.extend 14 (Row.extend 13 (Row.single c23012) (Row.single c23014)) (Row.extend 15 (Row.single c23015) (Row.single c23016))))
theorem lookup{a b:ℕ}(ha:0<a)(ha':a≤11000)
  (hb:1≤b)(hb':b≤16):
  ∃r:Book,r.Checked∧r.lo=1075∧r.p.top=1293∧r.simple=801∧r.save=0 ∧
   r.fee=Quintic.Catalog.charge true a b∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 unfold Quintic.Catalog.charge
 rw[if_neg (show ¬ 80<b by omega)]
 by_cases h:a≤900
 · rw[if_pos h]
   exact rows1 a b ha h hb hb'
 rw[if_neg h]
 by_cases j:a≤3000
 · rw[if_pos j]
   exact rows901 a b (by omega) j hb hb'
 rw[if_neg j]
 by_cases t:a≤6000
 · rw[if_pos t]
   exact rows3001 a b (by omega) t hb hb'
 rw[if_neg t]
 exact rows6001 a b (by omega) ha' hb hb'
noncomputable section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d h m l t j k:ℕ}{μ:ℚ}{peak:Bool}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
theorem price(hor:Orthogonal F H)
  (hl:1108≤h)(hu:h≤1293)(hm':m≤h)(hm:801≤ m)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(hb':planeB F≤16)(on₀:On g s P Γ)
  (hp:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178286≤(marks r (g z)).card)
  (he:(a+924≤B₀.natDegree∧1108≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→HasMixedLift g s U₀ h τ C)
  (law:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hw:μ≤rate p7000 h):
  Γ.card<Quintic.Catalog.charge true (planeA F) (planeB F)*100000000000000:=by
 obtain⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩:=lookup ha ha' hb hb'
 have win:b.Window (planeA F) (planeB F) h m:=⟨by omega,by omega,by omega,by omega,hm',ht⟩
 have hi:h≤b.p.top:=win.high
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩:=hc.ready
 have hh:HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h):=by
  unfold Book.tangent Book.breadth
  apply lif<;>omega
 rw[←h₄]
 apply Book.label_bound hor hc win hx hy ha ha' hb on₀ hp hμ hr hs ch agree he hh law graph light
 apply hw.trans
 have hprice:=na1l hi
 unfold rate
 gcongr
end
end Iris71.Geo.Radial.Quintic.Ternary.Wide.Catalog.High17
namespace Iris71.Geo.Radial.Quintic.Uniform.Catalog.High17
open Atlas71.Physical.Mixed.Numeric
open Iris71.Geo.Radial.Quintic (drift depthTail DriftSums)
theorem tail37000:depthTail 37000 12145=13854749722921008 :=Kq
theorem tail52000:depthTail 52000 17068=54041066286024870 :=Kq
theorem tail88021:depthTail 88021 28892=443663901883923216 :=Kq
private theorem nv3b:DriftSums 37000 12145 2114311133 5 1 3668 29556115154483372191149840 41761251955582273595554160472:=
 Iris71.Geo.Radial.Quintic.PackedMoments.extend (DriftSums.zero 37000 12145 2114311133 5 1) 3668 29556115154483372191149840 41761251955582273595554160472 Kq Kq
private theorem nd6o:DriftSums 88021 28892 2091702233 5 1 9421 964441699080301339749569664 3401202538835685571115011914744:=
 Iris71.Geo.Radial.Quintic.PackedMoments.extend (DriftSums.zero 88021 28892 2091702233 5 1) 9421 964441699080301339749569664 3401202538835685571115011914744 Kq Kq
private theorem nv3c:DriftSums 88021 28892 2091702233 5 1 10529 1000204876942898157256652880 3756998983853936323097763247872:=
 Iris71.Geo.Radial.Quintic.PackedMoments.extend nd6o 1108 35763177862596817507083216 355796445018250751982751333128 Kq Kq
theorem nk1F:drift 88021 28892 2091702233 179000 5 1 17 10530=115167690247261852656278890306176:=DriftSums.close nv3c Kq
def b12017:Book:=⟨Grid.nar1,naD5,4808,2091702233,1,900,1075,801,0,730,115167690247261852656278890306176,443663901883923216,86928383609527085437447248⟩
theorem c12017:b12017.Checked:=⟨naC7,Grid.nft4.audit,nk1F,tail88021,by decide+kernel⟩
theorem nk1G:drift 88021 28892 2091702233 179000 5 1 19 9422=108012215897495913963987743475864:=DriftSums.close nd6o Kq
def b12019:Book:=⟨Grid.nbt4,naD5,4808,2091702233,1,900,1075,801,0,730,108012215897495913963987743475864,443663901883923216,97891984299103894507875240⟩
theorem c12019:b12019.Checked:=⟨naC7,Grid.nft5.audit,nk1G,tail88021,by decide+kernel⟩
theorem nk1H:drift 37000 12145 2114311133 80708 5 1 22 3669=1466667398865233983701129756336:=DriftSums.close nv3b Kq
def b12022:Book:=⟨Grid.nbR7,nac5,2013,2114311133,1,900,1075,801,0,730,1466667398865233983701129756336,13854749722921008,2011253521648478429118400⟩
theorem c12022:b12022.Checked:=⟨nac6,Grid.nft6.audit,nk1H,tail37000,by decide+kernel⟩
private theorem nd7U:DriftSums 37000 12145 2076055433 5 901 3668 29003558921760733376829840 40968073335023787869408113272:=
 Iris71.Geo.Radial.Quintic.PackedMoments.extend (DriftSums.zero 37000 12145 2076055433 5 901) 3668 29003558921760733376829840 40968073335023787869408113272 Kq Kq
private theorem nv3H:DriftSums 37000 12145 2076055433 5 901 3960 29871624247695278898582744 44275810737853412048370625740:=
 Iris71.Geo.Radial.Quintic.PackedMoments.extend nd7U 292 868065325934545521752904 3307737402829624178962512468 Kq Kq
private theorem nv3J:DriftSums 52000 17068 2053900433 5 901 6220 119512965175169092936399638 265088429298925486003996567848:=
 Iris71.Geo.Radial.Quintic.PackedMoments.extend (DriftSums.zero 52000 17068 2053900433 5 901) 6220 119512965175169092936399638 265088429298925486003996567848 Kq Kq
theorem nk1I:drift 52000 17068 2053900433 105747 5 901 17 6221=8131634230296872808677510866170:=DriftSums.close nv3J Kq
def b16617:Book:=⟨Grid.naV2,nac7,2829,2053900433,901,3000,1075,801,0,770,8131634230296872808677510866170,54041066286024870,5885250784027135049825739⟩
theorem c16617:b16617.Checked:=⟨nac9,Grid.nfy3.audit,nk1I,tail52000,by decide+kernel⟩
theorem nk1J:drift 37000 12145 2076055433 75243 5 901 19 3961=1406390219250121041247019517732:=DriftSums.close nv3H Kq
def b16619:Book:=⟨Grid.nbW4,nac5,2013,2076055433,901,3000,1075,801,0,770,1406390219250121041247019517732,13854749722921008,1199319920499891337014972⟩
theorem c16619:b16619.Checked:=⟨nac6,Grid.nfy4.audit,nk1J,tail37000,by decide+kernel⟩
theorem nk1K:drift 37000 12145 2076055433 80708 5 901 22 3669=1439521620086941936250204234736:=DriftSums.close nd7U Kq
def b16622:Book:=⟨Grid.nbW5,nac5,2013,2076055433,901,3000,1075,801,0,770,1439521620086941936250204234736,13854749722921008,1957936528145989959914384⟩
theorem c16622:b16622.Checked:=⟨nac6,Grid.nfy5.audit,nk1K,tail37000,by decide+kernel⟩
private theorem nd6q:DriftSums 37000 12145 2021404433 5 3001 3668 28198109326887011302161840 39800975878260338653372100472:=
 Iris71.Geo.Radial.Quintic.PackedMoments.extend (DriftSums.zero 37000 12145 2021404433 5 3001) 3668 28198109326887011302161840 39800975878260338653372100472 Kq Kq
private theorem nd6r:DriftSums 37000 12145 2021404433 5 3001 3960 29039934032416288683945144 43008717849284717859467462940:=
 Iris71.Geo.Radial.Quintic.PackedMoments.extend nd6q 292 841824705529277381783304 3207741971024379206095362468 Kq Kq
private theorem nv3p:DriftSums 37000 12145 2021404433 5 3001 4426 30113105804764719485239764 47496923877327294159497230092:=
 Iris71.Geo.Radial.Quintic.PackedMoments.extend nd6r 466 1073171772348430801294620 4488206028042576300029767152 Kq Kq
theorem nk1L:drift 37000 12145 2021404433 75243 5 3001 17 4427=1458352714153347787516442651088:=DriftSums.close nv3p Kq
def b20017:Book:=⟨Grid.na8N,nac5,2013,2021404433,3001,6000,1075,801,0,830,1458352714153347787516442651088,13854749722921008,1021374088900822440437638⟩
theorem c20017:b20017.Checked:=⟨nac6,Grid.nfC0.audit,nk1L,tail37000,by decide+kernel⟩
theorem nk1M:drift 37000 12145 2021404433 75243 5 3001 19 3961=1367886117264689170116202674132:=DriftSums.close nd6r Kq
def b20019:Book:=⟨Grid.nb0a,nac5,2013,2021404433,3001,6000,1075,801,0,830,1367886117264689170116202674132,13854749722921008,1161764986795203291499398⟩
theorem c20019:b20019.Checked:=⟨nac6,Grid.nfC1.audit,nk1M,tail37000,by decide+kernel⟩
theorem nk1N:drift 37000 12145 2021404433 80708 5 3001 22 3669=1400191538232669457800691572336:=DriftSums.close nd6q Kq
def b20022:Book:=⟨Grid.nb0b,nac5,2013,2021404433,3001,6000,1075,801,0,830,1400191538232669457800691572336,13854749722921008,1906391003112216072870752⟩
theorem c20022:b20022.Checked:=⟨nac6,Grid.nfC2.audit,nk1N,tail37000,by decide+kernel⟩
private theorem nd7S:DriftSums 37000 12145 1930319433 5 6001 3668 26865569198315866298721840 37876681519773825683732396472:=
 Iris71.Geo.Radial.Quintic.PackedMoments.extend (DriftSums.zero 37000 12145 1930319433 5 6001) 3668 26865569198315866298721840 37876681519773825683732396472 Kq Kq
private theorem nd7T:DriftSums 37000 12145 1930319433 5 6001 3960 27664457496711459996177144 40920806529480758977673978940:=
 Iris71.Geo.Radial.Quintic.PackedMoments.extend nd7S 292 798888298395593697455304 3044125009706933293941582468 Kq Kq
private theorem nv3G:DriftSums 37000 12145 1930319433 5 6001 4426 28682267068858818127411764 45177447099810160276563922092:=
 Iris71.Geo.Radial.Quintic.PackedMoments.extend nd7T 466 1017809572147358131234620 4256640570329401298889943152 Kq Kq
theorem nk1O:drift 37000 12145 1930319433 75243 5 6001 17 4427=1390123220365371327659256683088:=DriftSums.close nv3G Kq
def b23017:Book:=⟨Grid.nb0G,nac5,2013,1930319433,6001,11000,1075,801,0,919,1390123220365371327659256683088,13854749722921008,826467490372263116452248⟩
theorem c23017:b23017.Checked:=⟨nac6,Grid.nfF6.audit,nk1O,tail37000,by decide+kernel⟩
theorem nk1P:drift 37000 12145 1930319433 75243 5 6001 19 3961=1304061451364925963916551246132:=DriftSums.close nd7T Kq
def b23019:Book:=⟨Grid.nb0H,nac5,2013,1930319433,6001,11000,1075,801,0,919,1304061451364925963916551246132,13854749722921008,1116739413620617662231424⟩
theorem c23019:b23019.Checked:=⟨nac6,Grid.nfF7.audit,nk1P,tail37000,by decide+kernel⟩
theorem nk1Q:drift 37000 12145 1930319433 80708 5 6001 22 3669=1334979365422652772195129540336:=DriftSums.close nd7S Kq
def b23022:Book:=⟨Grid.nb0I,nac5,2013,1930319433,6001,11000,1075,801,0,919,1334979365422652772195129540336,13854749722921008,1839651294911932852579600⟩
theorem c23022:b23022.Checked:=⟨nac6,Grid.nfF8.audit,nk1Q,tail37000,by decide+kernel⟩
theorem rows1:Row 1075 1293 801 0 730 1 900 17 24:=
 (Row.extend 18 (Row.single c12017) (Row.extend 21 (Row.single c12019) (Row.single c12022)))
theorem rows901:Row 1075 1293 801 0 770 901 3000 17 24:=
 (Row.extend 18 (Row.single c16617) (Row.extend 21 (Row.single c16619) (Row.single c16622)))
theorem rows3001:Row 1075 1293 801 0 830 3001 6000 17 24:=
 (Row.extend 18 (Row.single c20017) (Row.extend 21 (Row.single c20019) (Row.single c20022)))
theorem rows6001:Row 1075 1293 801 0 919 6001 11000 17 24:=
 (Row.extend 18 (Row.single c23017) (Row.extend 21 (Row.single c23019) (Row.single c23022)))
theorem lookup{a b:ℕ}(ha:0<a)(ha':a≤11000)
  (hb:17≤b)(hb':b≤24):
  ∃r:Book,r.Checked∧r.lo=1075∧r.p.top=1293∧r.simple=801∧r.save=0 ∧
   r.fee=Quintic.Catalog.charge true a b∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 unfold Quintic.Catalog.charge
 rw[if_neg (show ¬ 80<b by omega)]
 by_cases h:a≤900
 · rw[if_pos h]
   exact rows1 a b ha h hb hb'
 rw[if_neg h]
 by_cases j:a≤3000
 · rw[if_pos j]
   exact rows901 a b (by omega) j hb hb'
 rw[if_neg j]
 by_cases t:a≤6000
 · rw[if_pos t]
   exact rows3001 a b (by omega) t hb hb'
 rw[if_neg t]
 exact rows6001 a b (by omega) ha' hb hb'
noncomputable section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d h m l t j k:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
theorem price
  (hl:1108≤h)(hu:h≤1293)(hm':m≤h)(hm:801≤ m)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:17≤planeB F)(hb':planeB F≤24)(on₀:On g s P Γ)
  (hp:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178286≤(marks r (g z)).card)
  (he:(a+924≤B₀.natDegree∧1108≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→HasMixedLift g s U₀ h τ C)
  (law:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hw:μ≤rate p7000 h):
  Γ.card<Quintic.Catalog.charge true (planeA F) (planeB F)*100000000000000:=by
 obtain⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩:=lookup ha ha' hb hb'
 have win:b.Window (planeA F) (planeB F) h m:=⟨by omega,by omega,by omega,by omega,hm',ht⟩
 have hi:h≤b.p.top:=win.high
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩:=hc.ready
 have hh:HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h):=by
  unfold Book.tangent Book.breadth
  apply lif<;>omega
 rw[←h₄]
 apply Book.label_bound hc win hx hy ha ha' (by omega) on₀ hp hμ hr hs ch agree he hh law graph light
 apply hw.trans
 have hprice:=na1l hi
 unfold rate
 gcongr
end
end Iris71.Geo.Radial.Quintic.Uniform.Catalog.High17
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Top
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d h m l t j k:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
theorem price
  (hl:1108≤h)(hu:h≤1293)(hm':m≤h)(hm:801≤ m)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(hb':planeB F≤24)(on₀:On g s P Γ)
  (hp:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178286≤(marks r (g z)).card)
  (he:(a+924≤B₀.natDegree∧1108≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→HasMixedLift g s U₀ h τ C)
  (law:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hw:μ≤rate p7000 h):
  Γ.card<Quintic.Catalog.charge true (planeA F) (planeB F)*100000000000000:=by
 by_cases hh:17≤planeB F
 · exact Uniform.Catalog.High17.price hl hu hm' hm hx hy ha ha' hh hb' on₀ hp hμ hr hs ch agree he lif law graph light hw
 by_cases hor:Wide.Orthogonal F H
 · obtain⟨G₀,law₀,data⟩:=hor
   letI:Fact (Irreducible (plane F)):=⟨law₀.irred⟩
   obtain⟨L,T,den,num,cert,hden⟩:=data
   by_cases hh':4≤degreeOf 0 den
   · have hwide:Wide.Orthogonal4 F H:=⟨G₀,law₀,L,T,den,num,cert,hh'⟩
     exact Wide.Catalog.High17.price hwide hl hu hm' hm hx hy ha ha' hb (by omega) on₀ hp hμ hr hs ch agree he lif law graph light hw
   have hthree:Ternary.Wide.Orthogonal F H:=⟨G₀,law₀,L,T,den,num,cert,by omega⟩
   exact Ternary.Wide.Catalog.High17.price hthree hl hu hm' hm hx hy ha ha' hb (by omega) on₀ hp hμ hr hs ch agree he lif law graph light hw
 have bnd:=Wide.Catalog.small_price hor (by omega) hu hx hy ha' (by omega) on₀ hs ch agree he law graph light
 refine lt_of_lt_of_le bnd ?_
 unfold Quintic.Catalog.charge
 split_ifs<;>decide
end Iris71.Geo.Radial.Quintic.Top
end
