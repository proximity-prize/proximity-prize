import ProximityPrize.SubmissionBinaryLower.GroupOfCrossPlan430
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
namespace Guard77
structure Point where
 t:ℤ
 n:ℤ
 m:ℤ
 v:ℤ
 z:ℤ
 e:ℤ
 N:ℤ
structure Row where
 t:ℤ
 n:ℤ
 m:ℤ
 v:ℤ
 z:ℤ
 e:ℤ
 N:ℤ
 c:ℤ
def Point.Nonneg (x:Point):Prop:=
 0<=x.t/\0<=x.n/\0<=x.m/\0<=x.v/\0<=x.z/\0<=x.e/\0<=x.N
namespace Row
def eval (r:Row) (x:Point):ℤ:=
 r.t*x.t+r.n*x.n+r.m*x.m+r.v*x.v+r.z*x.z+r.e*x.e+r.N*x.N+r.c
def mix (a:ℕ) (r s:Row):Row:=
 ⟨a*r.t+s.t,a*r.n+s.n,a*r.m+s.m,a*r.v+s.v,
  a*r.z+s.z,a*r.e+s.e,a*r.N+s.N,a*r.c+s.c⟩
def scale (a:ℕ) (r:Row):Row:=
 ⟨a*r.t,a*r.n,a*r.m,a*r.v,a*r.z,a*r.e,a*r.N,a*r.c⟩
abbrev Dominates (r s:Row):Prop:=
 s.t<=r.t/\s.n<=r.n/\s.m<=r.m/\s.v<=r.v/\s.z<=r.z/\
 s.e<=r.e/\s.N<=r.N/\s.c<=r.c
variable {x : Point} {r s : Row}
theorem mono (hx:x.Nonneg) (h:r.Dominates s):s.eval x<=r.eval x:=by
 obtain ⟨a,b,c,d,e,f,g⟩:=hx
 obtain ⟨i,j,k,l,m,n,o,p⟩:=h
 exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
  (add_le_add (add_le_add (mul_le_mul_of_nonneg_right i a) (mul_le_mul_of_nonneg_right j b))
  (mul_le_mul_of_nonneg_right k c)) (mul_le_mul_of_nonneg_right l d))
  (mul_le_mul_of_nonneg_right m e)) (mul_le_mul_of_nonneg_right n f))
  (mul_le_mul_of_nonneg_right o g)) p
theorem atScale (a:ℕ) (r:Row) (x:Point):(scale a r).eval x=a*r.eval x:=by
 unfold scale eval
 dsimp only
 ring
theorem atMix (a:ℕ) (r s:Row) (x:Point):(mix a r s).eval x=a*r.eval x+s.eval x:=by
 unfold mix eval
 dsimp only
 ring
theorem times (a:ℕ) (h:r.eval x<=0):(scale a r).eval x<=0:=by
 rw [atScale]
 exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg a) h
theorem combine (a:ℕ) (h:r.eval x<=0) (k:s.eval x<=0):(mix a r s).eval x<=0:=by
 rw [atMix]
 exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg a) h) k
theorem reject (hx:x.Nonneg) (h:r.eval x<=0) (check:r.Dominates ⟨0,0,0,0,0,0,0,1⟩):False:=by
 have:=(mono hx check).trans h
 simp [eval] at this
theorem promote {a b:ℕ} (hx:x.Nonneg) (h:0 < r.eval x)
 (ha:0 < a) (check:(scale b s).Dominates (scale a r)):0 < s.eval x:=by
 have cmp:=mono hx check
 rw [atScale,atScale] at cmp
 exact pos_of_mul_pos_right ((mul_pos (show (0:ℤ)<a by omega) h).trans_le cmp) (Int.natCast_nonneg b)
end Row
def saved:Row:=⟨1000000,2434298,1217079,-1122903,-74742,31034,0,-295248000000⟩
def charge:Row:=⟨0,0,0,3,0,1,0,-285962⟩
def dent:Row:=⟨-1,0,0,0,1,0,0,0⟩
def flat:Row:=⟨387367865527,1789680028195,664949298411,-54936838272,0,4026509,0,-176009610238532935⟩
def peak:Row:=⟨1000,2480,1240,-1170,0,0,0,-318374000⟩
def cubicRoom:Row:=⟨0,2388,2388,0,2796,0,0,-620832000⟩
def tagged:Row:=⟨0,0,0,0,0,-1,1,0⟩
def top:Row:=⟨1,0,0,0,0,0,0,-426756⟩
def band (lo:ℕ):Row:=⟨-1,-4,-2,2,0,0,0,235920+lo⟩
structure Domain (x : Point) : Prop where
 nn:x.Nonneg
 plane:x.t+2*(x.n+x.m)<=529398
 ec:x.e+3*x.v<=285962
 tight:1000*x.t+1317*(x.n+x.m)<=322017000+1145*x.v
 upper:x.t<=426756
 ht:x.z<=x.t
theorem Domain.ev {x:Point} (h:Domain x):charge.eval x<=0:=by
 have:=h.ec
 simp only [charge,Row.eval]
 omega
theorem Domain.dt {x:Point} (h:Domain x):dent.eval x<=0:=by
 have:=h.ht
 simp only [dent,Row.eval]
 omega
theorem Domain.hi {x:Point} (h:Domain x):top.eval x<=0:=by
 have:=h.upper
 simp only [top,Row.eval]
 omega
end Guard77
namespace Guard77
abbrev LocalData:=ℕ × ℕ × ℕ × ℕ
structure Data where
 src:Fin 8->ℕ
 cof:Fin 8->ℕ
 zero:LocalData
 one:LocalData
 exc:LocalData
 reg:LocalData
 three:LocalData
def sample (s m k:ℕ):LocalData:=
 (rankKerD m s,localMoment m s,rankKerD (m-k) (s-1),localMoment (m-k) (s-1))
end Guard77
namespace Guard77
private def blockSum (a k:ℕ) (e n e' n' de dn:ℤ) (i:Fin 8):ℤ:=
 cubicTotal (fun j => rowLine 1048575 a e n 2 de dn j i) k +
 cubicTotal (fun j => rowLine 1048575 ((a:ℤ)+1) e' n' 2 de dn j i) k
private theorem sumPairs (s J a k:ℕ) (e n e' n' de dn:ℤ) (i:Fin 8)
 (h : ∀ j < k,(cut J (a+2*j):ℤ)=e+de*j/\(diagonalWidth s J (a+2*j):ℤ)=n+dn*j)
 (h' : ∀ j < k,(cut J (a+2*j+1):ℤ)=e'+de*j/\(diagonalWidth s J (a+2*j+1):ℤ)=n'+dn*j) :
 48*(affineMoments 1048575 s J (a+2*k) i:ℤ)=
 48*(affineMoments 1048575 s J a i:ℤ)+blockSum a k e n e' n' de dn i:=by
 unfold blockSum
 rw [<- add_assoc]
 exact pairInterval _ _ _ _ _ _ _ _ _ _ _ _
  (fun j hj => uAqJ _ _ _ _ j _ _ _ _ _ i (by decide) (by omega) (h j hj).1 (h j hj).2)
  (fun j hj => uAqJ _ _ _ _ j _ _ _ _ _ i (by decide) (by omega) (h' j hj).1 (h' j hj).2)
abbrev MomentCheck (s J k l:ℕ) (v:Fin 8->ℕ):=
 let a:=s+1+2*k
 let n:=a+2*l
 let e:ℤ:=(a:ℤ)-J
 1<=s/\s<=J/\J<=a/\a<=J+1/\n<=J+s+1/\J+s<=n/\
 ∀ i,2*earlyNumerator 1048575 (s+1:ℕ) i +
  blockSum (s+1) k 0 s 0 ((s:ℤ)+1) 0 0 i +
  blockSum a l e (s-e) (e+1) (s-e) 2 (-2) i +
  (if n=J+s+1 then 0 else 48*(ukP 1048575 s J n i:ℤ))=48*(v i:ℤ)
theorem readMoments (s J k l:ℕ) (v:Fin 8->ℕ) (h:MomentCheck s J k l v) :
 affineMoments 1048575 s J (J+s+1)=v:=by
 let a:=s+1+2*k
 let n:=a+2*l
 let e:ℤ:=(a:ℤ)-J
 obtain ⟨hs,le,lo,hi,nn,nl,num⟩:=h
 funext i
 have base:=uB7w 1048575 s J (s+1) (by decide) le_rfl (by omega) i
 rw [show ((1048575:ℕ):ℤ)=1048575 by decide] at base
 have f:=sumPairs s J (s+1) k 0 s 0 ((s:ℤ)+1) 0 0 i
  (by intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega)
  (by intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega)
 have g:=sumPairs s J a l e (s-e) (e+1) (s-e) 2 (-2) i
  (by intro j hj;constructor <;> simp only [a,e,diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega)
  (by intro j hj;constructor <;> simp only [a,e,diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega)
 have eq:=num i
 dsimp only [n,e,a] at *
 split at eq
 ·rename_i last
  rw [<- last]
  omega
 ·have last:J+s+1=s+1+2*k+2*l+1:=by omega
  rw [last,momentsNext,Pi.add_apply]
  omega
private def rTerm (m s q:ℕ):=
 let n:=m-q
 n*(n+1)/2+(if q+1<=s then n*(n+1)/2 else 0)+(if q+2<=s then (s-1-q)*n else 0)
private def lTerm (m s q:ℕ):=
 let n:=m-q
 basic q n+(if q+1<=s then basic (q+1) n else 0)+(if q+2<=s then high q n (s-q+1-2) else 0)
private def rSum (m s j:ℤ):=
 j*(4*j^2-9*j*m-3*j*s-6*j+6*m^2+6*m*s+9*m+3*s+2)
private def lSum (m s j:ℤ):=
 j*(-j^3+12*j^2*m+8*j^2*s-6*j^2-24*j*m^2-24*j*m*s-6*j*s^2-6*j*s+13*j+
  16*m^3+24*m^2*s+12*m^2+12*m*s^2+12*m*s-16*m+6*s^2-2*s-6)
private theorem twice (n:ℕ):2*((n*(n+1)/2:ℕ):ℤ)=(n:ℤ)*(n+1):=by
 have h:2 ∣ n*(n+1):=by
  rcases Nat.mod_two_eq_zero_or_one n with ev|od
  ·exact dvd_mul_of_dvd_left (by omega) _
  ·exact dvd_mul_of_dvd_right (by omega) _
 exact_mod_cast Nat.mul_div_cancel' h
private theorem twicePred (n:ℕ):2*((n*(n-1)/2:ℕ):ℤ)=(n:ℤ)*(n-1):=by
 cases n with
 | zero => simp
 | succ n =>
  rw [Nat.succ_sub_one,Nat.mul_comm,twice]
  push_cast
  ring
private theorem third (n:ℕ):3*(((n^3-n)/3:ℕ):ℤ)=(n:ℤ)^3-n:=by
 have h : ∃ k:ℕ,n^3=3*k+n:=by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
   obtain ⟨k,hk⟩:=ih
   refine ⟨k+n*(n+1),?_⟩
   rw [show (n+1)^3=n^3+3*n*(n+1)+1 by ring,hk]
   ring
 obtain ⟨k,hk⟩:=h
 rw [hk,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide:0<3)]
 have e:=congrArg (Nat.cast:ℕ->ℤ) hk
 push_cast at e
 omega
private theorem prefixes (m s j:ℕ) (sm:s < m) (hj:j<=s) :
 6*((∑ i∈Finset.range j,rTerm m s i:ℕ):ℤ)=rSum m s j/\
 24*((∑ i∈Finset.range j,lTerm m s i:ℕ):ℤ)=lSum m s j:=by
 induction j with
 | zero => simp [rSum,lSum]
 | succ j ih =>
  obtain ⟨r,l⟩:=ih (by omega)
  have f:(if j+2<=s then (s-1-j)*(m-j) else 0)=(s-1-j)*(m-j):=by
   split
   ·rfl
   ·rw [show s-1-j=0 by omega,zero_mul]
  have g:(if j+2<=s then high j (m-j) (s-j+1-2) else 0)=high j (m-j) (s-1-j):=by
   rw [show s-j+1-2=s-1-j by omega]
   split
   ·rfl
   ·rw [show s-1-j=0 by omega]
    simp [high]
  have a:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by omega
  have b:((s-1-j:ℕ):ℤ)=(s:ℤ)-1-j:=by omega
  have c:((m-j-1:ℕ):ℤ)=(m:ℤ)-j-1:=by omega
  have h2:=twice (m-j)
  have h3:=third (m-j)
  have hk:=twicePred (s-1-j)
  rw [a] at h2 h3
  rw [b] at hk
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.cast_add,Nat.cast_add _ (lTerm m s j),
   mul_add,mul_add (24:ℤ),r,l]
  simp only [rTerm,lTerm,if_pos hj,f,g]
  simp only [basic,high,rSum,lSum,Nat.cast_succ,Nat.cast_add,
   Nat.cast_mul,a,b,c,Nat.cast_ofNat]
  constructor
  ·linear_combination 6*h2
  ·linear_combination 12*(2*(j:ℤ)+1)*h2+16*h3+12*((m:ℤ)-j)*hk
abbrev RankCheck (m s r l:ℕ):=
 s < m/\rSum m s s+6*(rTerm m s s:ℤ)=6*(r:ℤ)/\lSum m s s+24*(lTerm m s s:ℤ)=24*(l:ℤ)
theorem readRank {m s r l:ℕ} (h:RankCheck m s r l) :
 rankKerD m s=r/\localMoment m s=l:=by
 obtain ⟨sm,rh,lh⟩:=h
 obtain ⟨hr,hl⟩:=prefixes m s s sm le_rfl
 change (∑ i∈Finset.range (min (s+1) m),rTerm m s i)=r/\
  (∑ i∈Finset.range (min (s+1) m),lTerm m s i)=l
 rw [min_eq_left sm,Finset.sum_range_succ,Finset.sum_range_succ]
 omega
abbrev SampleCheck (s m k:ℕ) (v:LocalData):=
 RankCheck m s v.1 v.2.1/\RankCheck (m-k) (s-1) v.2.2.1 v.2.2.2
theorem readSample (s m k:ℕ) (v:LocalData) (h:SampleCheck s m k v) :
 sample s m k=v:=by
 obtain ⟨i,j⟩:=readRank h.1
 obtain ⟨u,w⟩:=readRank h.2
 unfold sample
 rw [i,j,u,w]
end Guard77
namespace Guard77
def capture (b s r u x J:ℕ):Data:=
 ⟨affineMoments 1048575 s J (J+s+1),
  affineMoments 1048575 (s-1) (J-4) (J-4+(s-1)+1),
  sample s b 0,sample s b 1,sample s (b+x) 2,
  sample s (b+r) 2,sample s (b+u) 3⟩
abbrev vectorCheck (s J:ℕ) (v:Fin 8->ℕ):=
 let k:=(J-s)/2
 MomentCheck s J k ((J-2*k)/2) v
abbrev DataCheck (b s r u x J:ℕ) (v:Data):=
 vectorCheck s J v.src/\vectorCheck (s-1) (J-4) v.cof/\
 SampleCheck s b 0 v.zero/\SampleCheck s b 1 v.one/\
 SampleCheck s (b+x) 2 v.exc/\SampleCheck s (b+r) 2 v.reg/\SampleCheck s (b+u) 3 v.three
theorem readAll (b s r u x J:ℕ) (v:Data) (h:DataCheck b s r u x J v) :
 capture b s r u x J=v:=by
 obtain ⟨src,cof,i,j,k,l,m⟩:=h
 unfold capture
 rw [readMoments _ _ _ _ _ src,readMoments _ _ _ _ _ cof,
  readSample _ _ _ _ i,readSample _ _ _ _ j,readSample _ _ _ _ k,
  readSample _ _ _ _ l,readSample _ _ _ _ m]
end Guard77
namespace Guard77
namespace p124
def values:Data:=
 ⟨![38192570,307345157282,4033376482,322274393080063422,3203190540589934846488,61956030688884887657,59085939905848,5833270214002],
  ![38167800,307050407400,4029194650,321965325777440400,3199131481400134005000,61872782153177874785,59006547828220,5825207642870],
  (42084410863,169557428907273,42073466347,169495782679201),
  (42084410863,169557428907273,42052080090,169382773936755),
  (42105808855,169670527885221,42052080090,169382773936755),
  (75017875129,365528857208297,74939540782,365019968879293),
  (60066989452,271422804514189,59973568270,270860142615755)⟩
theorem computed:capture 4421 2892 1308 762 1 13203=values:=
 readAll 4421 2892 1308 762 1 13203 values (by decide +kernel)
end p124
namespace p183
def values:Data:=
 ⟨![39602248,324510723091,4259179009,340273773160733290,3443858168896544280630,66619221525678043610,63533110109061,6272707512065],
  ![39577025,324205096960,4254842496,339953301297343040,3439572433597490278400,66531315855270829536,63449276636800,6264193490560],
  (44595515260,183166554148965,44584123635,183101172969240),
  (44595515260,183166554148965,44561905174,182981465451692),
  (44617745685,183286355447640,44561905174,182981465451692),
  (79248155035,393270329076115,79166902349,392732736067792),
  (89609751030,464170682843305,89489556029,463337866703350)⟩
theorem computed:capture 4509 2945 1326 1660 1 13444=values:=
 readAll 4509 2945 1326 1660 1 13444 values (by decide +kernel)
end p183
namespace p197
def values:Data:=
 ⟨![38035058,304974606175,4037562653,319788692661745626,3166251366883392038570,61772665258229798191,58911068848893,5841345337861],
  ![38010343,304681409268,4033377928,319481253769737342,3162227854525518578860,61689609240837179225,58831860371200,5833274397280],
  (41796306283,168040513640342,41785446400,167979408803501),
  (41796306283,168040513640342,41764135183,167867075875253),
  (41860292419,168377935023221,41806763402,168091792720739),
  (74488917669,362061320947821,74410951252,361556054520639),
  (58315881635,260934880478965,58224148768,260388038539693)⟩
theorem computed:capture 4407 2893 1303 707 3 13144=values:=
 readAll 4407 2893 1303 707 3 13144 values (by decide +kernel)
end p197
namespace p211
def values:Data:=
 ⟨![41027270,343326450458,4421707612,360003471627592878,3722872183666345617250,70689106586630241542,67414459123312,6593870920252],
  ![41001588,343009033092,4417261450,359670635771825664,3718327554017438564664,70597183300642643645,67326794150140,6585031951190],
  (47498564492,199130310420319,47486560155,199060226201307),
  (47498564492,199130310420319,47463467692,198933082808958),
  (47521669174,199257551551002,47463467692,198933082808958),
  (83903530063,424478475226728,83819126031,423909192711744),
  (69064680601,326960462384675,68962378552,326314496770438)⟩
theorem computed:capture 4618 2982 1343 842 1 13755=values:=
 readAll 4618 2982 1343 842 1 13755 values (by decide +kernel)
end p211
end Guard77
namespace uAQb
open Guard77
def p124Row:Row:=⟨100000000000000,224099649308852,112034766198829,-109177142530523,-10956951301706,7865545395,0,-28328563330535408354⟩
def p183Row:Row:=⟨100000000000000,224530627629150,112250529895972,-113713557156418,-10957677987571,7658345543,0,-28334813623011479186⟩
def p197Row:Row:=⟨100000000000000,224238282228494,112104014776699,-109353873727806,-11009955040488,22720344211,0,-28321578925901787577⟩
def p211Row:Row:=⟨100000000000000,225255754484964,112613431848393,-109725394198486,-10844414566623,7676009508,0,-28365424831065965030⟩
def Win (x:Point):Prop:=
 0 < p124Row.eval x\/
 0 < p183Row.eval x\/
 0 < p197Row.eval x\/
 0 < p211Row.eval x
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩/\Win ⟨t,n₀,n₁,n₃,tau,E,0⟩
private def invoice_proj:Row:=⟨-1000000,-2244772,-1122289,1101832,109671,0,0,283326868238⟩
private theorem select77_proj (x:Point) (d:Domain x)
 (h:invoice_proj.eval x<=0):Win x:=by
 by_contra bad
 simp only [Win,not_or,not_and,not_lt] at bad
 obtain ⟨hp124,hp183,hp197,hp211⟩:=bad
 exact Row.reject d.nn
  (Row.combine 32397891836671406335872061289051379 hp211
  (Row.combine 99774247249757653545725637984125021 hp197
  (Row.combine 28542372596077263235371418778161373 hp183
  (Row.combine 3168230523761388760962141034610042 hp124
  (Row.times 16388274220626771187793125908594781500000000 h))))) (by decide +kernel)
theorem cross_pass_proj (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:283326868238<=1000000*t+2244772*n₀+1122289*n₁-1101832*n₃-109671*tau):
 udx q t n₀ n₁ n₃ E tau:=by
 have d:Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩:=⟨⟨hz.trans ht,hn0,hn1,hv,hz,he,le_rfl⟩,plane,ec,tight42,upper,ht⟩
 refine ⟨d,select77_proj _ d ?_⟩
 ·dsimp only [invoice_proj,Row.eval]
  omega
private def invoice:Row:=⟨-1000000,-2244772,-1122289,1101832,109671,-128,0,283326868238⟩
private theorem select77 (x:Point) (d:Domain x)
 (h:invoice.eval x<=0):Win x:=by
 by_contra bad
 simp only [Win,not_or,not_and,not_lt] at bad
 obtain ⟨hp124,hp183,hp197,hp211⟩:=bad
 exact Row.reject d.nn
  (Row.combine 32397891836671406335872061289051379 hp211
  (Row.combine 99774247249757653545725637984125021 hp197
  (Row.combine 28542372596077263235371418778161373 hp183
  (Row.combine 3168230523761388760962141034610042 hp124
  (Row.times 16388274220626771187793125908594781500000000 h))))) (by decide +kernel)
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:283326868238<=1000000*t+2244772*n₀+1122289*n₁-1101832*n₃-109671*tau+128*E):
 udx q t n₀ n₁ n₃ E tau:=by
 have d:Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩:=⟨⟨hz.trans ht,hn0,hn1,hv,hz,he,le_rfl⟩,plane,ec,tight42,upper,ht⟩
 refine ⟨d,select77 _ d ?_⟩
 ·dsimp only [invoice,Row.eval]
  omega
end uAQb
end ProximityPrize.SubmissionBinaryLower
