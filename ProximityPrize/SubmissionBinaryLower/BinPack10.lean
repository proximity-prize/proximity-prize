import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetRank9144
import ProximityPrize.SubmissionBinaryLower.BinPack08
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
namespace ProximityPrize.SubmissionBinaryLower.ucw
def low6:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987]
theorem ujt : low6.length ≤ 7+1 ∧ atIndex low6 7 ≠ 0 := by decide +kernel
def high6:List BF64:=[elt 90132330843689587,elt 10350846048616532803,elt 6408802207450598605,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,1]
theorem unA : high6.length ≤ 13+1 ∧ atIndex high6 13 ≠ 0 := by decide +kernel
end ProximityPrize.SubmissionBinaryLower.ucw
namespace ProximityPrize.SubmissionBinaryLower.ucG.uk4
open Polynomial
open scoped Classical BigOperators
variable {F : Type} [Field F]
theorem layers {u v:F[X]} (vn:v≠0) (cop:IsCoprime v u)
  (n:ℕ) (w:Fin (n+1)→F[X]) (pass:∀i,v∣w i→w i=0)
  (z:(∑ i:Fin (n+1),w i*u^i.val*v^(n-i.val))=0): ∀i,w i=0:=by
 induction n with
 | zero=>
  intro i
  simpa [Fin.eq_zero i] using z
 | succ n ih=>
  let w' (i:Fin (n+1)):=w i.castSucc
  let W:=∑i:Fin (n+1),w' i*u^i.val*v^(n-i.val)
  have step:W*v+w (Fin.last (n+1))*u^(n+1)=0:=by
   rw[Fin.sum_univ_castSucc] at z
   simp only[Fin.val_last,Nat.sub_self,pow_zero,mul_one] at z
   refine Eq.trans (congrArg (·+w (Fin.last (n+1))*u^(n+1)) ?_) z
   unfold W
   rw[Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   rw[Fin.val_castSucc,show n+1-i.val=n-i.val+1 by omega,pow_succ,mul_assoc]
  have wl:w (Fin.last (n+1))=0:=by
   apply pass
   apply cop.pow_right.dvd_of_dvd_mul_right (z:=u^(n+1))
   rw[eq_neg_of_add_eq_zero_right step]
   exact dvd_neg.mpr (dvd_mul_left _ _)
  rw[wl,zero_mul,add_zero] at step
  have ht:=ih w' (fun i=>pass i.castSucc) ((mul_eq_zero.mp step).resolve_right vn)
  intro i
  exact Fin.lastCases (motive:=fun i=>w i=0) wl (fun j=>ht j) i
end ProximityPrize.SubmissionBinaryLower.ucG.uk4
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucw
/- Eliminate the two additive pieces of the level-seven locator at a common zero. -/
private def uAja:List BF64:=[elt 10275096747110473863,elt 12645409053282227032,elt 5616909837579967505,elt 4124415116306494523,elt 4525184540263146071,elt 14716065787625654403,elt 11726277219936723220,elt 17630251445883666589,elt 9088316898118220514,elt 13874567287257490196,elt 12606896271053972343,elt 9348824697826686675]
private theorem uBaC:combine 4 (elt 12399655958283915419) (elt 1) high7 low7=uAja ++ List.replicate 1 0:=by decide +kernel
private def uAjb:List BF64:=[elt 9172013415446396073,elt 14014705829592821282,elt 17949957577052789121,elt 6495126874147682169,elt 3128666794812780334,elt 17565031366689495212,elt 1099018947537017233,elt 6855467061104708207,elt 10905031599049489081,elt 11483605852867288022,elt 10824950339051372551]
private theorem uBaD:combine 3 (elt 6907510793186970840) (elt 9348824697826686675) uAja low7=uAjb ++ List.replicate 1 0:=by decide +kernel
private def uAjg:List BF64:=[elt 6775141024159960442,elt 9902317945759569851,elt 7032083064920685618,elt 13929579843682250099,elt 241076026993652168,elt 1501634453896917886,elt 14550411274046022277,elt 15488437241140081412,elt 16788761471230618789,elt 10761223304778953013]
private theorem uBaN:combine 2 (elt 16851890254278694235) (elt 10824950339051372551) uAjb low7=uAjg ++ List.replicate 1 0:=by decide +kernel
private def uAjh:List BF64:=[elt 15371354701145731760,elt 9336387431708212221,elt 7843669013584278563,elt 10769246331367085479,elt 12417426364929086172,elt 6548053383182077516,elt 16244948369587242053,elt 14486714415211379846,elt 15954359989058631312]
private theorem uBaO:combine 1 (elt 6465835359994121592) (elt 10761223304778953013) uAjg low7=uAjh ++ List.replicate 1 0:=by decide +kernel
private def uAG4:List BF64:=[elt 16823316534797895022,elt 1262231733132222469,elt 4296701556371538515,elt 9670293413118059540,elt 15579162123147554037,elt 7972502840821738262,elt 11315452709696685017,elt 8075266451189469823]
private theorem uBaP:combine 0 (elt 16505615542411941983) (elt 15954359989058631312) uAjh low7=uAG4 ++ List.replicate 1 0:=by decide +kernel
private def uAji:List BF64:=[elt 8297407853847637863,elt 10831802876643098192,elt 8514209688079879537,elt 10179762623151527162,elt 701781931114673110,elt 1241063498593667705,elt 3273617859047058228,elt 6143004495652778415]
private theorem uBaQ:combine 1 (elt 9728139194092753445) (elt 16505615542411941983) low7 uAG4=uAji ++ List.replicate 1 0:=by decide +kernel
private def uAG5:List BF64:=[elt 14166861029959341862,elt 8119635723953693305,elt 2553649848373246016,elt 15527412954551284754,elt 15057583429423862726,elt 5989505653525635361,elt 12252617265674704765]
private theorem uBaR:combine 0 (elt 8075266451189469823) (elt 6143004495652778415) uAji uAG4=uAG5 ++ List.replicate 1 0:=by decide +kernel
private def uAjj:List BF64:=[elt 12541214886665524411,elt 12720769736464694447,elt 5813827128087852323,elt 636230778699767185,elt 931135885480878533,elt 11764091789161756741,elt 12123952641903740211]
private theorem uBaS:combine 1 (elt 13757678727653283195) (elt 8075266451189469823) uAG4 uAG5=uAjj ++ List.replicate 1 0:=by decide +kernel
private def uAG6:List BF64:=[elt 5196380881965444253,elt 3309816859066699625,elt 11149905684854034597,elt 380619804356755237,elt 14540807824635571006,elt 11859008974274445134]
private theorem uBaT:combine 0 (elt 12252617265674704765) (elt 12123952641903740211) uAjj uAG5=uAG6 ++ List.replicate 1 0:=by decide +kernel
private def uAjk:List BF64:=[elt 2268170847104942417,elt 9317801635544051995,elt 13689663270697704526,elt 7295514421985251769,elt 6957148237687444461,elt 11083879253663513837]
private theorem uBaU:combine 1 (elt 17056129190577404606) (elt 12252617265674704765) uAG5 uAG6=uAjk ++ List.replicate 1 0:=by decide +kernel
private def uAG1:List BF64:=[elt 11804108972662023218,elt 1305803796625504590,elt 4838696898552366201,elt 5737201565419287561,elt 14365728108581119506]
private theorem uBaE:combine 0 (elt 11859008974274445134) (elt 11083879253663513837) uAjk uAG6=uAG1 ++ List.replicate 1 0:=by decide +kernel
private def uAjc:List BF64:=[elt 17894992402740450509,elt 11290451009846435558,elt 18003127976992989114,elt 13088011074428631907,elt 5415310463767668565]
private theorem uBaF:combine 1 (elt 8125616804799831273) (elt 11859008974274445134) uAG6 uAG1=uAjc ++ List.replicate 1 0:=by decide +kernel
private def uAG2:List BF64:=[elt 16426793627370218980,elt 17880584037678991473,elt 553421701154069312,elt 9575702035195892961]
private theorem uBaG:combine 0 (elt 14365728108581119506) (elt 5415310463767668565) uAjc uAG1=uAG2 ++ List.replicate 1 0:=by decide +kernel
private def uAjd:List BF64:=[elt 11325236521670360391,elt 17000857860120840246,elt 7757931876826002489,elt 15333266092405101521]
private theorem uBaH:combine 1 (elt 15128520672419898859) (elt 14365728108581119506) uAG1 uAG2=uAjd ++ List.replicate 1 0:=by decide +kernel
private def uAG3:List BF64:=[elt 2846905104023575283,elt 9660946385183678875,elt 5036939649224032435]
private theorem uBaI:combine 0 (elt 9575702035195892961) (elt 15333266092405101521) uAjd uAG2=uAG3 ++ List.replicate 1 0:=by decide +kernel
private def uAje:List BF64:=[elt 17194973838187696345,elt 5131462666725339716,elt 3783759922713378531]
private theorem uBaJ:combine 1 (elt 17341423500105899630) (elt 9575702035195892961) uAG2 uAG3=uAje ++ List.replicate 1 0:=by decide +kernel
private def uAV4:List BF64:=[elt 14569499075755143244,elt 17941267446259661569]
private theorem uBaK:combine 0 (elt 5036939649224032435) (elt 3783759922713378531) uAje uAG3=uAV4 ++ List.replicate 1 0:=by decide +kernel
private def uAjf:List BF64:=[elt 16865413961884832742,elt 9700219062744796814]
private theorem uBaL:combine 1 (elt 1478097002310183751) (elt 5036939649224032435) uAG3 uAV4=uAjf ++ List.replicate 1 0:=by decide +kernel
private def uBAt:List BF64:=[elt 14083882271925673990]
private theorem uBaM:combine 0 (elt 17941267446259661569) (elt 9700219062744796814) uAjf uAV4=uBAt ++ List.replicate 1 0:=by decide +kernel

theorem uCOU {E:Type*} [Field E] [CharP E 2] (ι:BF64 →+* E)
  (x:E) (xlow7:leval ι low7 x=0) (xhigh7:leval ι high7 x=0):x=0:=by
 have xpart7_0:=lcombine ι 4 1 (elt 12399655958283915419) (elt 1) uAja uBaC xhigh7 xlow7
 have xpart7_1:=lcombine ι 3 1 (elt 6907510793186970840) (elt 9348824697826686675) uAjb uBaD xpart7_0 xlow7
 have xpart7_2:=lcombine ι 2 1 (elt 16851890254278694235) (elt 10824950339051372551) uAjg uBaN xpart7_1 xlow7
 have xpart7_3:=lcombine ι 1 1 (elt 6465835359994121592) (elt 10761223304778953013) uAjh uBaO xpart7_2 xlow7
 have xpart7_4:=lcombine ι 0 1 (elt 16505615542411941983) (elt 15954359989058631312) uAG4 uBaP xpart7_3 xlow7
 have xpart7_5:=lcombine ι 1 1 (elt 9728139194092753445) (elt 16505615542411941983) uAji uBaQ xlow7 xpart7_4
 have xpart7_6:=lcombine ι 0 1 (elt 8075266451189469823) (elt 6143004495652778415) uAG5 uBaR xpart7_5 xpart7_4
 have xpart7_7:=lcombine ι 1 1 (elt 13757678727653283195) (elt 8075266451189469823) uAjj uBaS xpart7_4 xpart7_6
 have xpart7_8:=lcombine ι 0 1 (elt 12252617265674704765) (elt 12123952641903740211) uAG6 uBaT xpart7_7 xpart7_6
 have xpart7_9:=lcombine ι 1 1 (elt 17056129190577404606) (elt 12252617265674704765) uAjk uBaU xpart7_6 xpart7_8
 have xpart7_10:=lcombine ι 0 1 (elt 11859008974274445134) (elt 11083879253663513837) uAG1 uBaE xpart7_9 xpart7_8
 have xpart7_11:=lcombine ι 1 1 (elt 8125616804799831273) (elt 11859008974274445134) uAjc uBaF xpart7_8 xpart7_10
 have xpart7_12:=lcombine ι 0 1 (elt 14365728108581119506) (elt 5415310463767668565) uAG2 uBaG xpart7_11 xpart7_10
 have xpart7_13:=lcombine ι 1 1 (elt 15128520672419898859) (elt 14365728108581119506) uAjd uBaH xpart7_10 xpart7_12
 have xpart7_14:=lcombine ι 0 1 (elt 9575702035195892961) (elt 15333266092405101521) uAG3 uBaI xpart7_13 xpart7_12
 have xpart7_15:=lcombine ι 1 1 (elt 17341423500105899630) (elt 9575702035195892961) uAje uBaJ xpart7_12 xpart7_14
 have xpart7_16:=lcombine ι 0 1 (elt 5036939649224032435) (elt 3783759922713378531) uAV4 uBaK xpart7_15 xpart7_14
 have xpart7_17:=lcombine ι 1 1 (elt 1478097002310183751) (elt 5036939649224032435) uAjf uBaL xpart7_14 xpart7_16
 have xpart7_18:=lcombine ι 0 1 (elt 17941267446259661569) (elt 9700219062744796814) uBAt uBaM xpart7_17 xpart7_16
 have nz:ι (elt 14083882271925673990)≠0:=(_root_.map_ne_zero ι).mpr (by decide +kernel)
 change ι (elt 14083882271925673990)*x+0=0 at xpart7_18
 exact (mul_eq_zero.mp (by simpa using xpart7_18:ι (elt 14083882271925673990)*x=0)).resolve_left nz
end ProximityPrize.SubmissionBinaryLower.ucw
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ProximityPrize.SubmissionBinaryLower.upb
open Polynomial ubi ubw
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {K : Type*} [Field K] [CharP K 2]

/- At a fitted point allow the slope to vary by (X - x) S. Both local
coordinates remain divisible by (X - x)^2. The polar of a cubic scales
by the cube of the slope multiplier under this substitution. -/
def slope (x : K) (P : K[X]) : K[X][X] :=
 C P.derivative + C (X - C x) * X

def lineMap (P : K[X]) (R : K[X][X]) : ContactPoly K →+* K[X][X] :=
 eval₂RingHom (C.comp (evalRingHom P)) R

def locMap (x y : K) (P : K[X]) (R : K[X][X]) : LocalPoly K →+* K[X][X] :=
 eval₂RingHom
  (eval₂RingHom (eval₂RingHom (C.comp C) R)
   (C (P - C y) - C (X - C x) * R))
  (C (X - C x) ^ 2)

private theorem ceq {L : Type*} [CommRing L] [CharP L 2] (a b : L) :
    (a-b)^2 = a^2+b^2 := by
 calc
  _ = a^2+b^2-2*a*b := by ring
  _ = _ := by rw [show (2:L)=0 from CharTwo.two_eq_zero]; ring

private theorem plusSelf {L : Type*} [CommRing L] [CharP L 2] (a : L) : a + a = 0 := by
 rw [← two_mul, CharTwo.two_eq_zero, zero_mul]

private theorem loc_basis (x y : K) (P : K[X]) (R : K[X][X]) (e : ℕ × ℕ × ℕ × ℕ) :
    locMap x y P R (udF x y e) = lineMap P R (ucS e) := by
 have lC (a : K) : locMap x y P R (locC a) = C (C a) := by simp [locMap,locC]
 have lR : locMap x y P R locR = R := by simp [locMap,locR]
 have lW : locMap x y P R locW = C (P-C y)- C (X-C x)*R := by simp [locMap,locW]
 have lT : locMap x y P R locT = C (X - C x) ^ 2 := by simp [locMap,locT]
 have a : locMap x y P R (locC (x^2)+locT) = C X ^ 2 := by
  rw [map_add,lC,lT,map_sub,ceq,map_pow,map_pow]
  rw [add_comm (C X ^ 2),← add_assoc,plusSelf,zero_add]
 have b : locMap x y P R (locC (y^2)+localU) = C P ^ 2 := by
  unfold localU
  rw [map_add,lC,map_add,map_pow (locMap x y P R),map_mul,map_pow (locMap x y P R),lW,lT,lR,ceq,mul_pow,add_assoc,
    plusSelf,add_zero,map_sub,ceq,map_pow,map_pow,add_comm (C P ^ 2),←add_assoc,plusSelf,zero_add]
 have c : locMap x y P R (locC y+locC x*locR+locW) = C P+C X*R := by
  rw [map_add,map_add,lC,map_mul,lC,lR,lW,map_sub,map_sub]
  have h2 : (2:K[X][X])=0 := CharTwo.two_eq_zero
  linear_combination (C (C x) - C X) * R * h2
 have r : lineMap P R cR = R := by simp [lineMap,cR]
 have u : lineMap P R cX = C X := by simp [lineMap,cX]
 have v : lineMap P R cY = C P := by simp [lineMap,cY]
 unfold ucS udF
 rw [map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,lR,c,a,b]
 simp only [map_mul,map_pow,map_add,r,v,u]

theorem loc_div {x y : K} {P : K[X]} (fit : P.eval x = y)
    {k : ℕ} {H : LocalPoly K} (ord : twOrdGE H k) :
    C (X-C x) ^ (2*k) ∣ locMap x y P (slope x P) H := by
 have hd : C (X-C x) ^ 2 ∣ C (P-C y) - C (X-C x) * slope x P := by
  have hh := map_dvd (C : K[X] →+* K[X][X]) (uBOL x P)
  rw [map_pow,map_sub _ (P-C (P.eval x)),map_mul,fit] at hh
  rw [slope,mul_add,← sub_sub,← mul_assoc,← sq]
  exact dvd_sub hh (dvd_mul_right _ _)
 rw [locMap]
 change C (X-C x) ^ (2*k) ∣ eval₂ _ _ H
 rw [eval₂_eq_sum_range]
 apply Finset.dvd_sum; intro p _
 change C (X-C x) ^ (2*k) ∣ eval₂ _ _ (H.coeff p)*_
 rw [eval₂_eq_sum_range,Finset.sum_mul]
 apply Finset.dvd_sum; intro q _
 by_cases h : p+q<k
 ·have hz : (H.coeff p).coeff q = 0 := ord p q h
  simp [hz]
 ·have h1 : C (X-C x)^(2*q)∣(C (P-C y)-C (X-C x)*slope x P)^q := by
   rw [pow_mul]; exact pow_dvd_pow_of_dvd hd q
  have h2 : C (X-C x)^(2*p)=(C (X-C x)^2)^p := by rw [pow_mul]
  have h3 : C (X-C x)^(2*k)∣C (X-C x)^(2*q)*C (X-C x)^(2*p) := by
   rw [←pow_add]; exact pow_dvd_pow _ (by omega)
  rw [←h2,mul_assoc]
  exact h3.trans (dvd_mul_of_dvd_right (mul_dvd_mul h1 dvd_rfl) _)

theorem slope_div {x y : K} {P : K[X]} {w W k : ℕ} (fit : P.eval x = y)
    (f : KerDIdx w W 3 → K)
    (ord : twOrdGE (∑ e,locC (f e) * udF x y e.1) k) :
    C (X-C x) ^ (2*k) ∣ lineMap P (slope x P) (∑ e,cC (f e)*ucS e.1) := by
 have h := loc_div fit ord
 have lc (a : K) : locMap x y P (slope x P) (locC a) = lineMap P (slope x P) (cC a) := by
  simp [lineMap,locMap,cC,locC]
 simpa only [map_sum,map_mul,lc,loc_basis] using h

section
variable {L : Type*} [CommRing L]

def polar (Q : L[X]) : L := Q.coeff 0 * Q.coeff 3 - Q.coeff 1 * Q.coeff 2

theorem four (Q : L[X]) (hd : Q.natDegree ≤ 3) :
    Q = C (Q.coeff 0) + C (Q.coeff 1)*X + C (Q.coeff 2)*X^2 + C (Q.coeff 3)*X^3 := by
 conv_lhs => rw [Q.as_sum_range_C_mul_X_pow' (show Q.natDegree < 4 by omega)]
 simp [Finset.sum_range_succ]

private theorem polar_four (a b c d : L) :
    polar (C a + C b*X + C c*X^2 + C d*X^3) = a*d - b*c := by
 simp [polar,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]

theorem polar_ne [IsDomain L] (Q : L[X])
    (hi : Irreducible Q) (hd : Q.natDegree = 3) (pr : Prime Q) : polar Q ≠ 0 := by
 intro hz
 let a := Q.coeff 0
 let b := Q.coeff 1
 let c := Q.coeff 2
 let d := Q.coeff 3
 have de : d ≠ 0 := by
  change Q.coeff 3 ≠ 0
  rw [←hd,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hi.ne_zero
 have he : a*d = b*c := sub_eq_zero.mp hz
 have hp : Q ∣ (C c + C d*X)*(C b + C d*X^2) := by
  refine ⟨C d, ?_⟩
  have eq : C a * C d = C b * C c := by rw [← map_mul,he,map_mul]
  conv_rhs => rw [four Q hd.le]
  change (C c + C d*X)*(C b + C d*X^2) =
    (C a + C b*X + C c*X^2 + C d*X^3) * C d
  linear_combination -eq
 have h1 : (C c + C d*X).natDegree = 1 := by
  rw [add_comm,natDegree_add_eq_left_of_natDegree_lt]
  ·simp [de]
  ·simp [de]
 have h2 : (C b + C d*X^2).natDegree = 2 := by
  rw [add_comm,natDegree_add_eq_left_of_natDegree_lt]
  ·simp [de]
  ·simp [de]
 rcases pr.dvd_or_dvd hp with h|h
 ·have := natDegree_le_of_dvd h (by intro z; rw [z,natDegree_zero] at h1; omega)
  omega
 ·have := natDegree_le_of_dvd h (by intro z; rw [z,natDegree_zero] at h2; omega)
  omega

theorem uBbq [CharP L 2] (a b c d u v : L) :
   polar (C a + C b * (C u + C v*X) + C c * (C u + C v*X)^2 + C d * (C u + C v*X)^3)
    = v^3 * (a*d-b*c) := by
 have hs : (C u + C v*X)^2 = C u ^ 2 + (C v * X)^2 := by
  rw [add_sq, show (2:L[X])=0 from CharTwo.two_eq_zero]
  ring
 have eq : C a + C b * (C u + C v*X) + C c * (C u + C v*X)^2 + C d * (C u + C v*X)^3 =
    C (a+b*u+c*u^2+d*u^3) + C (v*(b+d*u^2))*X + C (v^2*(c+d*u))*X^2 + C (v^3*d)*X^3 := by
  rw [show (C u + C v*X)^3 = (C u + C v*X)^2*(C u + C v*X) from pow_succ _ 2,hs]
  simp only [map_add,map_mul,map_pow]; ring
 rw [eq,polar_four]; ring
end

theorem uCdA {x y : K} {P : K[X]} {w W k : ℕ} (fit : P.eval x = y)
    (f : KerDIdx w W 3 → K) (Q : ContactPoly K)
    (eq : Q = ∑ e,cC (f e)*ucS e.1) (hd : Q.natDegree ≤ 3)
    (ord : twOrdGE (∑ e,locC (f e) * udF x y e.1) k) :
    (X-C x)^(4*k-3) ∣ (polar Q).eval P := by
 have hh := slope_div fit f ord
 rw [←eq] at hh
 let H := lineMap P (slope x P) Q
 have e : polar H = (X-C x)^3 * (polar Q).eval P := by
  change polar (lineMap P (slope x P) Q) = _
  conv_lhs => rw [four Q hd]
  have c (g:BiPoly K) : lineMap P (slope x P) (C g) = C (g.eval P) := by simp [lineMap]
  have r : lineMap P (slope x P) X = slope x P := by simp [lineMap]
  simp only [map_add,map_mul,map_pow,c,r]
  unfold slope
  rw [uBbq]
  simp only [polar,eval_mul,eval_sub]
 have hdv (j:ℕ) : (X-C x)^(2*k) ∣ H.coeff j := by
  change C (X-C x) ^ (2*k) ∣ H at hh
  rw [← map_pow] at hh
  obtain ⟨G,hG⟩ := hh
  rw [hG,coeff_C_mul]; exact dvd_mul_right _ _
 have h : (X-C x)^(4*k) ∣ polar H := by
  rw [show 4*k=2*k+2*k by omega,pow_add]
  exact dvd_sub (mul_dvd_mul (hdv 0) (hdv 3)) (mul_dvd_mul (hdv 1) (hdv 2))
 by_cases hk : k=0
 ·simp [hk]
 rw [e,show 4*k=3+(4*k-3) by omega,pow_add] at h
 exact (mul_dvd_mul_iff_left (pow_ne_zero 3 (X_sub_C_ne_zero x))).mp h

open ukp
private theorem evbound {Q : ContactPoly K} {w W : ℕ} (hw : wdeg w Q ≤ W)
    {P : K[X]} (hp : P.natDegree ≤ w) (j : ℕ) :
    ((Q.coeff j).eval P).natDegree ≤ W-j*(w-1) := by
 rw [eval_eq_sum_range]
 refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
 by_cases hc : (Q.coeff j).coeff i=0
 ·simp [hc]
 ·refine natDegree_mul_le.trans ?_
  have h := (uoe _ _ _).mp (uBP9 hw j) i _
    (leadingCoeff_ne_zero.mpr hc)
  have hpj : (P^i).natDegree ≤ i*w := natDegree_pow_le.trans (Nat.mul_le_mul_left i hp)
  omega

theorem hit_bound {ι : Type*} [DecidableEq ι] [Fintype ι] {w W : ℕ}
    (x : ι ↪ K) (y : ι → K) (S : Finset ι) {P : K[X]} (hp : P.natDegree ≤ w)
    (fit : ∀ i∈S, P.eval (x i) = y i)
    (f : KerDIdx w W 3 → K) (Q : ContactPoly K)
    (eq : Q = ∑ e,cC (f e)*ucS e.1) (hd : Q.natDegree ≤ 3)
    (hw : wdeg w Q ≤ W) (lo : 3*(w-1) ≤ W)
    (ne : (polar Q).eval P ≠ 0)
    (k : ι → ℕ) (ord : ∀ i,twOrdGE (∑ e,locC (f e) * udF (x i) (y i) e.1) (k i)) :
    (∑ i, if i∈S then 4*k i-3 else 0) ≤ 2*W-3*(w-1) := by
 refine (uxL x Finset.univ _ ne _ ?_).trans ?_
 ·intro i _
  split_ifs with h
  ·exact uCdA (fit i h) f Q eq hd (ord i)
  ·simp
 ·rw [polar,eval_sub,eval_mul,eval_mul]
  have h0 := evbound hw hp 0
  have h1 := evbound hw hp 1
  have h2 := evbound hw hp 2
  have h3 := evbound hw hp 3
  apply (natDegree_sub_le _ _).trans
  apply max_le <;> apply natDegree_mul_le.trans <;> omega

theorem y_bound {L : Type*} [CommRing L] [IsDomain L] (Q : ContactPoly L)
    {w W B : ℕ} (hw : wdeg w Q ≤ W) (bound : W < (B+1)*w) :
    (polar Q).natDegree ≤ B+B := by
 have h (j:ℕ) : (Q.coeff j).natDegree ≤ B := by
  by_cases hz : Q.coeff j=0
  ·simp [hz]
  have htop := (ug4 _ _ _).mp hw j _ _
    (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hz))
  by_contra! hl
  have hh : (B+1)*w ≤ (Q.coeff j).natDegree*w := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hl)
  omega
 exact (natDegree_sub_le _ _).trans (max_le
  (natDegree_mul_le.trans (Nat.add_le_add (h 0) (h 3)))
  (natDegree_mul_le.trans (Nat.add_le_add (h 1) (h 2))))

theorem seed_bound (Q : ContactPoly K[X]) {H : ℕ} (hw : wYZ 1 Q ≤ H) (j i : ℕ) :
    (((polar Q).coeff j).coeff i).natDegree ≤ H+H := by
 have h (a b:ℕ) : (((Q.coeff a * Q.coeff b).coeff j).coeff i).natDegree ≤ H+H := by
  rw [coeff_mul,udi]
  refine natDegree_sum_le_of_forall_le _ _ fun r _ => ?_
  simp only [Function.comp_apply, coeff_mul]
  refine natDegree_sum_le_of_forall_le _ _ fun s _ => ?_
  exact natDegree_mul_le.trans (Nat.add_le_add (unG hw a r.1 s.1)
    (unG hw b r.2 s.2))
 rw [polar,coeff_sub,coeff_sub]
 exact (natDegree_sub_le _ _).trans (max_le (h 0 3) (h 1 2))

theorem special (Q : ContactPoly K[X]) (P : K[X]) (z : K) :
    (polar (ubu Q z)).eval P =
     ((polar Q).map (Polynomial.mapRingHom (evalRingHom z))).eval P := by
 simp [polar,ubu,coeff_map]

end
end ProximityPrize.SubmissionBinaryLower.upb
end
