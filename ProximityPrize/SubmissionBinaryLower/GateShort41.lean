import ProximityPrize.SubmissionBinaryLower.Z43Native
import ProximityPrize.SubmissionBinaryLower.ZTilt64
set_option Elab.async false
set_option linter.all false
section UnitGroupOfZ45BigExteriorMoments6430
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.uACz
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucq ucZ ueS
open uck ucz ucK ujb udC ueF
open udD (G_val)
open ubY ubY.ubN ubY.ubh
open ucb ubQ ujV uoj
open udR uda ucF uby
open udH (diagonalTop)
open udj (regular three)
open ucg (count ueQ)
open ucB (planeMap planeValue)
open ubx (linePow udz)
open udo (CapWitness)
open uzs
open ueX (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes u0L)
open ucV ucT.Weighted
open scoped Classical BigOperators
set_option maxHeartbeats 3700000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
def uus:Fin 8->ℕ:= ![15276773,68543062665,1981897603,0xff57ae24594008,0x15199d32429f2e817c,0xe1e9f2d052842718,0xe1ea0404a81,2261841616405]
private theorem ao:
  JrG 1048575 2282 6692 2283 = ![2607186,3966398968,0,0xec6a5bce0550c,0x62ccc2b5ad00aafd,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ap:
  JrG 1048575 2282 6692 6693 = ![12673011,49136789758,0,0xb70c6ffc787132,0xcd5e45aa7dc0b884c,0,0,0]:=by
 apply udB 1048575 2282 6692 2283 2205 0 2282 0 2283 0 0 (by decide) _ _ ao
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem zqb:
  JrG 1048575 2282 6692 8975=uus:=by
 apply udB 1048575 2282 6692 6693 1141 1 2281 2 2281 2 (-2) (by decide) _ _ ap
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
def uuG:Fin 8->ℕ:= ![15260954,68433934381,1979293841,0xfeef9b86a23346,0x150df70c9c22b6b586,0xe17cc992c12d1ba8,0xe17cdabee21,2257880424961]
private theorem aq:
  JrG 1048575 2281 6688 2282 = ![2604903,3961189162,0,0xec1add0779341,0x62a078b44f312f6f,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem av:
  JrG 1048575 2281 6688 6688 = ![12657192,49040680284,0,0xb6b0c7c97302c4,0xccd10e75af0b6559e,0,0,0]:=by
 apply udB 1048575 2281 6688 2282 2203 0 2281 0 2282 0 0 (by decide) _ _ aq
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aw:
  JrG 1048575 2281 6688 6689 = ![12659473,49055935612,0,0xb6bf543a628e10,0xcce8cfc6162cd771e,0,0,0]:=by
 rw[show (6689:ℕ)=6688+1 by decide,JrM,av]
 decide +kernel
private theorem aA:
  JrG 1048575 2281 6688 8969 = ![15260953,68433925412,1979291560,0xfeef9956125f38,0x150df6bfe4c3aa5708,0xe17cb6100fa4aaea,0xe17cc73c2f0,2257875222000]:=by
 apply udB 1048575 2281 6688 6689 1140 1 2281 2 2279 2 (-2) (by decide) _ _ aw
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem zqc:
  JrG 1048575 2281 6688 8970=uuG:=by
 rw[show (8970:ℕ)=8969+1 by decide,JrM,aA]
 decide +kernel
theorem zqd (t n₀ n₁ v E z r B:ℤ)
  (h₀:0<=n₀) (h₁:0<=n₁) (hv:0<=v) (hE:0<=E) (hr:0<=r) (hb:0<=B)
  (upper:t<=423126) (hzt:z<=t) (supply:z<=r+n₀+v+E+n₁+B)
  (band:110*n₀+175*n₁+85*(8*t+12*n₀+7*n₁-2097176)<=20971520+690*v/\12*t+20*n₀+21*(n₁+(8*t+12*n₀+7*n₁-2097176))<=8388608+160*v/\3*t<=3*n₀+4*(n₁+(8*t+12*n₀+7*n₁-2097176))+4/\(2*n₁+2*E+16*v+4*B<=(8*t+12*n₀+7*n₁-2097176)\/(n₁+2*E+16*v+2*B<=512+(8*t+12*n₀+7*n₁-2097176)/\2*n₁+2*E+16*v+2*B<=1024+(8*t+12*n₀+7*n₁-2097176)/\3*n₁+2*E+16*v+2*B<=1536+(8*t+12*n₀+7*n₁-2097176))\/93*n₁+32*(2*E+16*v+4*B)<=35*(8*t+12*n₀+7*n₁-2097176)))
  (cost:2097176+16*v+E+4*B<=8*t+12*n₀+7*n₁):
  0 < -0x9a0246a52398dd39cf+0x25363578648325*t+0x4760351064149a*n₀+0x23a9b253bc7dc6*n₁-0x270c2408917114*v+404040424070216*E-0x65950e8efc879*z+0x6577e54f46ae0*r/\
  0 < -0x9a08fd88a2a25e1ebf+0x25363556bc8e63*t+0x47605bc885de60*n₀+0x23a9d92c2b2ea2*n₁-0x270ba3965cee16*v+404047010154872*E-0x65961f603fd6e*z+0x65617d2c17e48*r/\
  0 < -0x9a0bfe9be8cea1b83c+0x25362449a8596e*t+0x476082b9179db0*n₀+0x23aa001cbcedf2*n₁-0x270ba3965cee16*v+404186701986172*E-0x6593fd61d8e8a*z+0x655e4a2e921c4*r/\
  0 < -0x134048d468386a058f6+0x4a6c6aefe02930*t+0x8ec06a1f098242*n₀+0x475364a699d078*n₁-0x4e1848102e87d2*v+808080847551844*E-0xcb2a1d1b7d600*z+0xcaefca9c123b8*r/\
  0 < -0x13411fb0d8199a222d6+0x4a6c6aac903fac*t+0x8ec0b78f4d15ce*n₀+0x4753b257773230*n₁-0x4e17472bc581d6*v+808094019721156*E-0xcb2c3ebe03fea*z+0xcac2fa55b4a88*r/\
  0 < -0x13417fd340df22955d0+0x4a6c489267d5c2*t+0x8ec1057070946e*n₀+0x475400389ab0d0*n₁-0x4e17472bc581d6*v+808373403383756*E-0xcb27fac136222*z+0xcabc945aa9180*r:=by
 rcases band with ⟨room,space,location,hits⟩
 rcases hits with h1|⟨h2a,h2b,h2c⟩|h3 <;> refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
abbrev uc0:Plan:=⟨3042,2282,868,6692,0,686342801,0,0,143,0⟩
def u7Y (q:ℕ):CapWitness:=
 ⟨true,843,11079881000,97,142,428183,8651168212,(if q=1 then 19728952060 else 35133400620),0,0⟩
def uiF (q:ℕ) (c:Fin 3):ℕ:= ![5*q,42*q,42*q] c
def uiG (q:ℕ) (c:Fin 3):ℕ:= ![0,0,37*q] c
private theorem a8:
  Jcl 2173 2281=7100325306/\JQS 2173 2281=0xf394b8775d2:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem a9:
  Jcl 2174 2281=7107648425/\JQS 2174 2281=0xf3e5146650b:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ab:
  Jcl 2174 2282=7110012650/\JQS 2174 2282=0xf405efefaf3:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ai:
  Jcl 2315 2281=8185277855/\JQS 2315 2281=20003430001585:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem aj:
  Jcl 2317 2282=8203899025/\JQS 2317 2282=20062661560501:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ak:
  Jcl 3039 2281=15146401381/\JQS 3039 2281=43824389855309:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem al:
  Jcl 3040 2281=15157670280/\JQS 3040 2281=43866548007210:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem am:
  Jcl 3042 2282=15185139350/\JQS 3042 2282=43971699114426:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def ukW (c:Fin 6):ℤ × ℤ × ℤ:=
 ![(2364225,7107648425,-8820135400),
  (9687344,7100325306,-30391371041),
  (9687344,7100325306,-30391371041),
  (27469070,15157670280,-105151107216),
  (18621170,8185277855,-59231558916),
  (38737969,15146401381,-147309259117)] c
def ukY:Fin 6->ℤ:= ![0,0,0,3261944,0,0]
def ukw:Fin 6->ℤ:= ![0,0,0,0,346775,0]
def ukx:Fin 6->ℤ:= ![0,0,0,0,3262955839,0]
def umj:ℕ:=16748739
theorem uAEy:
  (∑ i:Fin 1141,(uc0.J+3*uc0.s+2*i.val+1))=umj:=by
 have total (a:ℕ):(∑ i:Fin 1141,(a+2*i.val+1))=1141*(a+1)+2*(1141*1140/2):=by
  have eq (i:Fin 1141):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only[eq,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw[Finset.sum_fin_eq_sum_range]
  have cutEq:(∑ i∈Finset.range 1141,if h:i<1141 then (⟨i,h⟩:Fin 1141).val else 0) =
    ∑ i∈Finset.range 1141,i:=by
   apply Finset.sum_congr rfl
   intro i hi
   simp[Finset.mem_range.mp hi]
  rw[cutEq,Finset.sum_range_id]
  omega
 rw[total]
 decide
private theorem aB (n:ℕ) (a b c:ℤ):
  6*(∑ i∈Finset.range n,(a+b*(i:ℤ)+c*(i:ℤ)*(i:ℤ))) =
   6*(n:ℤ)*a+3*(n:ℤ)*((n:ℤ)-1)*b +
    (n:ℤ)*((n:ℤ)-1)*(2*(n:ℤ)-1)*c:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem aK (s J T H depth d:ℕ):
  usa s J T H depth d =
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*d))*((T:ℤ)+1) +
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*i+J+5*i+1)))*(H:ℤ):=by
 unfold usa
 rw[Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 ring
private theorem aC:
  (∑ i∈Finset.range 143,(((((2282:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=346775:=by
 have h:=aB 143 2283 2 0
 have eq:(∑ i∈Finset.range 143,(((((2282:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ)))) =
   ∑ i∈Finset.range 143,((2283:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 143,((2283:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem aD:
  (∑ i∈Finset.range 143,
   (((((2282:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((6692+2282:ℕ):ℤ)+5*i+1)))) =
   3262955839:=by
 have h:=aB 143 20489925 31648 12
 have eq:(∑ i∈Finset.range 143,
   (((((2282:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((6692+2282:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 143,((20489925:ℤ)+(31648:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 143,((20489925:ℤ)+(31648:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
def uie (q H:ℕ) (n:Fin 6->ℤ):ℤ:=
 let T:ℤ:=q*uc0.seed
 ∑ c,n c*((ukW c).1*(T+1)+(ukW c).2.1*H+(ukW c).2.2*q +
  ukY c*(T+(uc0.s:ℤ)*H+1) +
  ukw c*(T+1)+ukx c*H)
theorem uAEc (q H:ℕ) (n:Fin 6->ℕ):
  uxv uc0 q H n=uie q H (fun c=> n c):=by
 unfold uxv uie
 apply Finset.sum_congr rfl
 intro c _
 have hp:k47 uc0 q H c =
   (ukW c).1*(q*uc0.seed+1) +
   (ukW c).2.1*H+(ukW c).2.2*q:=by
  fin_cases c <;>
   norm_num[k47,ukW,uc0,Plan.base,k48,k46,k45,
    a8.1,a8.2,
    a9.1,a9.2,
    ab.1,ab.2,
    ai.1,ai.2,
    aj.1,aj.2,
    ak.1,ak.2,
    al.1,al.2,
    am.1,am.2] <;>
   ring
 have hr:k3U uc0 q H c =
   ukY c*(q*uc0.seed+(uc0.s:ℤ)*H+1):=by
  fin_cases c
  ·simp[k3U,ukY]
  ·simp[k3U,ukY,Plan.base,k46,k45]
  ·simp[k3U,ukY]
  ·change (Fintype.card (ubo.Tests 3042 2282 868 6692
    (q*686342801+2282*H)):ℤ)=3261944*((q:ℤ)*686342801+2282*H+1)
   rw[ubo.card_tests 3042 2282 868 6692 _ (by decide) (by decide)]
   push_cast;ring
  ·simp[k3U,ukY]
  ·simp[k3U,ukY]
 have ht:unv uc0 q H c =
   ukw c*(q*uc0.seed+1)+ukx c*H:=by
  fin_cases c
  ·simp[unv,ukw,ukx]
  ·simp[unv,ukw,ukx]
  ·simp[unv,ukw,ukx,usa]
  ·simp[unv,ukw,ukx]
  ·change usa 2282 (6692+2282) (q*686342801) H 143 1 =
    346775*((q:ℤ)*686342801+1)+3262955839*H
   rw[aK,aC,aD]
   push_cast;ring
  ·simp[unv,ukw,ukx]
 rw[hp,hr,ht]
 ring
def unW (wf:ℤ) (n:Fin 6->ℤ):ℤ:=
 2*(2174*(A6430:ℤ)+(∑ c,n c*k45 uc0 c)+868*n 5+
  0*(0+1048574-wf))-1
def ukX (q H h:ℕ) (a:Profile):ℤ:=
 let W:=unW a.wf a.counts
 let T:ℤ:=q*uc0.seed
 YTD uus W T q h a.tau 1 -
  YTD uuG (W-a.wf) (T-H) q h a.tau 2 -
  2*uie q H a.counts
def ukQ (q H h:ℕ):ℤ:=
 let T:ℤ:=q*uc0.seed
 2282*(umU uus T q h -
  umU uuG (T-H) q h) -
 2*(umj:ℤ)*(T+(uc0.s:ℤ)*H+1)
def uf6 (q H h:ℕ) (a:Profile) (r:ℤ):ℤ:=
 ukX q H h a+ukQ q H h*r
def uxV (a:Profile) (r:ℤ):Prop:=
 let W:=unW a.wf a.counts+2282*r
 1048575*((uc0.J:ℤ)+uc0.s)+a.tau*uc0.s<=W/\
 1048575*((uc0.J:ℤ)+uc0.s-5)+a.tau*(uc0.s-1)<=W-a.wf/\
 ∀ q:ℕ,q=1\/q=2-> ∀ c:Fin 3,
  0<uf6 q (uiF q c) (uiG q c) a r
theorem uAE0 (a:Profile) (r B:ℤ) (hb:0<=B) (upper:a.wf<=5666000)
  (ht:0<=a.wf-5242874) (aU:0<=a.n0) (aS:0<=a.n1) (hv:0<=a.n3)
  (hE:0<=a.e2) (_hf:0<=a.e1) (hr:0<=r) (aO:a.e1<=a.n1)
  (hZ:2097176+16*a.n3+a.e2+4*B<=8*(a.wf-5242874)+12*a.n0+7*a.n1)
  (aR:a.tau<=a.wf-5242874)
  (aN:a.tau<=r+a.n0+a.n3+a.e2+a.e1+B)
  (hplane:(a.wf-5242874)+2*(a.n0+a.n1)<=525066)
  (hderiv:1000*(a.wf-5242874)+1360*(a.n0+a.n1)<332187001+1053*a.n3)
  (band:110*a.n0+175*a.n1+85*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)<=20971520+690*a.n3/\12*(a.wf-5242874)+20*a.n0+21*(a.n1+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))<=8388608+160*a.n3/\3*(a.wf-5242874)<=3*a.n0+4*(a.n1+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))+4/\(2*a.n1+2*a.e2+16*a.n3+4*B<=(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)\/(a.n1+2*a.e2+16*a.n3+2*B<=512+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)/\2*a.n1+2*a.e2+16*a.n3+2*B<=1024+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)/\3*a.n1+2*a.e2+16*a.n3+2*B<=1536+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))\/93*a.n1+32*(2*a.e2+16*a.n3+4*B)<=35*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)))
  (hEv:a.e2+3*a.n3<=279039):
  uxV a r:=by
 set t:ℤ:=a.wf-5242874
 have aM:a.wf=t+5242874:=by dsimp[t];ring
 have aL:unW a.wf a.counts =
   10062217071-1736*(a.n0+a.n1)-1450*a.e2+0*(5481914-a.wf+2*a.n3):=by
  unfold unW Profile.counts k45 uc0 A6430
  rw[Fin.sum_univ_six]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine ⟨?_,?_,?_⟩
 ·
  dsimp only
  rw[aL]
  change 1048575*((6692:ℤ)+2282)+a.tau*2282<=_
  rcases band with ⟨room,space,location,hits⟩
  rcases hits with h1|⟨h2a,h2b,h2c⟩|h3 <;> linarith
 ·
  dsimp only
  rw[aL,aM]
  change 1048575*((6692:ℤ)+2282-5)+a.tau*(2282-1)<=_
  rcases band with ⟨room,space,location,hits⟩
  rcases hits with h1|⟨h2a,h2b,h2c⟩|h3 <;> linarith
 ·have all:=zqd t a.n0 a.n1 a.n3 a.e2 a.tau r B aU aS hv hE hr hb
   (by linarith only[aM,upper]) aR (by linarith only[aN,aO]) band hZ
  obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl|rfl<;>fin_cases c
  ·have hval:uf6 1 (uiF 1 0) (uiG 1 0) a r =
     -0x9a0246a52398dd39cf+0x25363578648325*t+0x4760351064149a*a.n0+0x23a9b253bc7dc6*a.n1-0x270c2408917114*a.n3+404040424070216*a.e2-0x65950e8efc879*a.tau+0x6577e54f46ae0*r:=by
    unfold uf6 ukX ukQ umU
     YTD uie uiF uiG
    rw[aL,aM,Fin.sum_univ_six]
    simp only[Profile.counts,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 0) (uiG 1 0) a r
   rw[hval];exact c0
  ·have hval:uf6 1 (uiF 1 1) (uiG 1 1) a r =
     -0x9a08fd88a2a25e1ebf+0x25363556bc8e63*t+0x47605bc885de60*a.n0+0x23a9d92c2b2ea2*a.n1-0x270ba3965cee16*a.n3+404047010154872*a.e2-0x65961f603fd6e*a.tau+0x65617d2c17e48*r:=by
    unfold uf6 ukX ukQ umU
     YTD uie uiF uiG
    rw[aL,aM,Fin.sum_univ_six]
    simp only[Profile.counts,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 1) (uiG 1 1) a r
   rw[hval];exact c1
  ·have hval:uf6 1 (uiF 1 2) (uiG 1 2) a r =
     -0x9a0bfe9be8cea1b83c+0x25362449a8596e*t+0x476082b9179db0*a.n0+0x23aa001cbcedf2*a.n1-0x270ba3965cee16*a.n3+404186701986172*a.e2-0x6593fd61d8e8a*a.tau+0x655e4a2e921c4*r:=by
    unfold uf6 ukX ukQ umU
     YTD uie uiF uiG
    rw[aL,aM,Fin.sum_univ_six]
    simp only[Profile.counts,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 2) (uiG 1 2) a r
   rw[hval];exact c2
  ·have hval:uf6 2 (uiF 2 0) (uiG 2 0) a r =
     -0x134048d468386a058f6+0x4a6c6aefe02930*t+0x8ec06a1f098242*a.n0+0x475364a699d078*a.n1-0x4e1848102e87d2*a.n3+808080847551844*a.e2-0xcb2a1d1b7d600*a.tau+0xcaefca9c123b8*r:=by
    unfold uf6 ukX ukQ umU
     YTD uie uiF uiG
    rw[aL,aM,Fin.sum_univ_six]
    simp only[Profile.counts,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 0) (uiG 2 0) a r
   rw[hval];exact c3
  ·have hval:uf6 2 (uiF 2 1) (uiG 2 1) a r =
     -0x13411fb0d8199a222d6+0x4a6c6aac903fac*t+0x8ec0b78f4d15ce*a.n0+0x4753b257773230*a.n1-0x4e17472bc581d6*a.n3+808094019721156*a.e2-0xcb2c3ebe03fea*a.tau+0xcac2fa55b4a88*r:=by
    unfold uf6 ukX ukQ umU
     YTD uie uiF uiG
    rw[aL,aM,Fin.sum_univ_six]
    simp only[Profile.counts,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 1) (uiG 2 1) a r
   rw[hval];exact c4
  ·have hval:uf6 2 (uiF 2 2) (uiG 2 2) a r =
     -0x13417fd340df22955d0+0x4a6c489267d5c2*t+0x8ec1057070946e*a.n0+0x475400389ab0d0*a.n1-0x4e17472bc581d6*a.n3+808373403383756*a.e2-0xcb27fac136222*a.tau+0xcabc945aa9180*r:=by
    unfold uf6 ukX ukQ umU
     YTD uie uiF uiG
    rw[aL,aM,Fin.sum_univ_six]
    simp only[Profile.counts,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 2) (uiG 2 2) a r
   rw[hval];exact c5
end ProximityPrize.SubmissionBinaryLower.uACz
end
section
namespace ProximityPrize.SubmissionBinaryLower.uACz
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucq ucZ ueS
open uck ucz ucK ujb udC ueF
open udD (G_val)
open ubY ubY.ubN ubY.ubh
open ucb ubQ ujV uoj
open udR uda ucF uby
open udH (diagonalTop)
open udj (regular three)
open ucg (count ueQ)
open ucB (planeMap planeValue)
open ubx (linePow udz)
open udo (CapWitness)
open uzs
open ueX (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes u0L)
open ucV ucT.Weighted
open u9Q
open scoped Classical BigOperators
set_option maxHeartbeats 3700000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
attribute [local irreducible] Jcl JQS
section
noncomputable def ulZ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 (2*(2174*(A6430:ℤ)+(∑ i,(missed uc0 f i:ℤ))+
  868*(three f).card+0*(0+1048574-(f.WF:ℤ)))-1).toNat
private theorem a7 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (hw:f.WF<=5666000):
 (ulZ f:ℤ)=
  2*(2174*(A6430:ℤ)+(∑ i,(missed uc0 f i:ℤ))+
  868*(three f).card+0*(0+1048574-(f.WF:ℤ)))-1:=by
 unfold ulZ
 apply Int.toNat_of_nonneg
 have h:0<=∑ i,(missed uc0 f i:ℤ):=Finset.sum_nonneg (fun i _=> Int.natCast_nonneg _)
 unfold A6430
 omega
def u3c {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 let S:=uc0.s
 let J:=uc0.J
 let T:=q*uc0.seed
 let H:=mixed q f.F
 let W:=ulZ f+2282*rho.natDegree
 let R:= ↥(regularSites f)
 let E:= ↥(YQI f)
 (∑ i,Fintype.card (YMB (primary uc0 f i) S q T)) +
  (∑ i:R,Fintype.card (ubo.Tests (YQQ uc0 f i.val) S (missed uc0 f i.val) J (T+S*H))) +
  Fintype.card (ud2 E S (J+S) T H (fun e=> missed uc0 f e.val)) +
  Fintype.card (uwS 1141 J S (T+S*H) rho.natDegree) +
  Fintype.card (yR4 wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (YPr d)) <
 Fintype.card (yR4 wY W S q T J d.natDegree (YPr d)) +
  (∑ i,Fintype.card (YMB (primary uc0 f i-f.k i) (S-1) q (T-H))) +
  Fintype.card (ud7 E S (J+S) T H (fun e=> missed uc0 f e.val) (fun e=> YQN f e.val))
def u3b {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 ∀ u:YMW K wY (ulZ f+2*1141*rho.natDegree) uc0.s q (q*uc0.seed),
  (kkV (YNP d) (source q (q*uc0.seed) u)).natDegree<=uc0.J →
  u0J f.F rho 1141 uc0.J (q*uc0.seed+uc0.s*mixed q f.F) u=0 →
  umZ (rho^(2*1141))∣resultant f.F (source q (q*uc0.seed) u) 1 uc0.s
private theorem aF (q H h:ℕ) (hq:q=1\/q=2) (hi:H<=42*q)
  (room:h+5*q<=H) (a:Profile) (r:ℤ)
  (positive: ∀ c:Fin 3,0<uf6 q (uiF q c) (uiG q c) a r):
  0<uf6 q H h a r:=by
 have p₀:0<uf6 q (5*q) 0 a r:=positive 0
 have p₁:0<uf6 q (42*q) 0 a r:=positive 1
 have p₂:0<uf6 q (42*q) (37*q) a r:=positive 2
 have debtLine:37*(q:ℤ)*uie q H a.counts =
   (42*(q:ℤ)-H)*uie q (5*q) a.counts +
   ((H:ℤ)-5*q-h)*uie q (42*q) a.counts +
   h*uie q (42*q) a.counts:=by
  unfold uie
  push_cast
  simp only[Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _;ring
 have eq:37*(q:ℤ)*ukX q H h a =
   (42*(q:ℤ)-H)*ukX q (5*q) 0 a +
   ((H:ℤ)-5*q-h)*ukX q (42*q) 0 a +
   h*ukX q (42*q) (37*q) a:=by
  unfold ukX
  push_cast
  have lhs:=YTH uus q H h (unW a.wf a.counts)
   (q*uc0.seed) a.tau 1 0
  have rhs:=YTH uuG q H h (unW a.wf a.counts-a.wf)
   (q*uc0.seed) a.tau 2 1
  simp only[zero_mul,sub_zero,one_mul] at lhs rhs
  linear_combination lhs-rhs-2*debtLine
 have delta:37*(q:ℤ)*ukQ q H h =
   (42*(q:ℤ)-H)*ukQ q (5*q) 0 +
   ((H:ℤ)-5*q-h)*ukQ q (42*q) 0 +
   h*ukQ q (42*q) (37*q):=by
  unfold ukQ umU
  push_cast;ring
 have eq':37*(q:ℤ)*uf6 q H h a r =
   (42*(q:ℤ)-H)*uf6 q (5*q) 0 a r +
   ((H:ℤ)-5*q-h)*uf6 q (42*q) 0 a r +
   h*uf6 q (42*q) (37*q) a r:=by
  unfold uf6
  linear_combination eq+r*delta
 have qp:0<q:=by omega
 have z₀:0<=42*(q:ℤ)-H:=by omega
 have z₁:0<=(H:ℤ)-5*q-h:=by omega
 have z₂:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e|e | e
 ·have:=mul_pos e p₀;have:=mul_nonneg z₁ p₁.le;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_pos e p₁;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_nonneg z₁ p₁.le;have:=mul_pos e p₂;omega
private theorem aG {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (cap: ∀ i,f.k i<=3) (hi:f.WF<=5666000):
  (ulZ f:ℤ)=unW (f.WF:ℤ) (fun c=> k44 f c):=by
 have hm:(∑ i,(missed uc0 f i:ℤ))=∑ c,(k44 f c:ℤ)*k45 uc0 c:=by
  rw[←sum_class f (fun c=>(k45 uc0 c:ℤ))]
  exact Finset.sum_congr rfl fun i _=>congrArg (fun x:ℕ=>(x:ℤ)) (k49 uc0 f i (cap i)).2.1.symm
 rw[a7 f hi,hm,unW,(k4c f cap).2.2.2.2.2]
 rfl
theorem uAPv {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (height:mixed q f.F<=42*q)
  {z:K} {P:K[X]} {Az:Finset I} (native:NativeAt f z P Az)
  (cap: ∀ i,f.k i<=3) (d:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) d)
  (rho:K[X]) (hi:f.WF<=5666000) (pass:uxV (YTE native d.natDegree) rho.natDegree):
  u3c f d rho:=by
 let p:=uc0
 let H:=mixed q f.F
 let h:=YPr d
 let tau:=d.natDegree
 let r:=rho.natDegree
 let W:=ulZ f+2282*r
 let T:=q*p.seed
 let a:=YTE native tau
 have wEq:(W:ℤ)=unW a.wf a.counts+2282*(r:ℤ):=by
  dsimp only[W]
  push_cast
  rw[← YTK native cap tau,aG f cap hi]
  simp only[a,YTE,native.weight]
 have aW:a.wf=(f.WF:ℤ):=by simp only[a,YTE,native.weight]
 have aT:a.tau=(tau:ℤ):=rfl
 have aQ:f.WF<=W/\1048575*(p.J+p.s)+tau*p.s<=W/\
   1048575*(p.J-4+(p.s-1))+tau*(p.s-1)<=W-f.WF:=by
  have sr:=pass.1
  have cr:=pass.2.1
  rw[← wEq,aT] at sr
  rw[← wEq,aW,aT] at cr
  dsimp only[p,uc0] at sr cr ⊢
  omega
 obtain ⟨wle,sr,cr⟩:=aQ
 have aO:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have aL:H<=T/\q*(p.J+p.s)+h*p.s<=T+1/\
   q*(p.J-4+(p.s-1))+h*(p.s-1)<=T-H+1:=by
  dsimp only[T,p,uc0,H,h] at *
  rcases hq with rfl|rfl<;>omega
 obtain ⟨hT,ss,cs⟩:=aL
 have pos:=aF q H h hq height aO a r (pass.2.2 q hq)
 have src:=(ufl 1048575 W p.s q T p.J tau h (by decide) sr ss).1
 have cof:=(ufl 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h (by decide) cr cs).2
 have aN:JrJ 1048575 W p.s q T p.J tau h 1 =
   YTD uus W ((q:ℤ)*p.seed) q h tau 1:=by
  change JrJ 1048575 W 2282 q (q*686342801) 6692 tau h 1 =
   YTD uus W ((q:ℤ)*686342801) q h tau 1
  have ht:((q*686342801:ℕ):ℤ)=(q:ℤ)*686342801:=by push_cast;rfl
  rw[← ht]
  exact (ufm 1048575 W 2282 q (q*686342801) 6692 tau h 1 (by decide) (by decide)).trans
   (congrArg (fun m=> YTD m W (q*686342801:ℕ) q h tau 1) zqb)
 have aP:JrJ 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h 2 =
   YTD uuG ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2:=by
  change JrJ 1048575 (W-f.WF) 2281 q (q*686342801-H) 6688 tau h 2 =
   YTD uuG ((W:ℤ)-f.WF) ((q:ℤ)*686342801-H) q h tau 2
  have ht:((q*686342801-H:ℕ):ℤ)=(q:ℤ)*686342801-H:=by
   rw[Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw[← Nat.cast_sub wle,← ht]
  exact (ufm 1048575 (W-f.WF) 2281 q (q*686342801-H) 6688 tau h 2 (by decide) (by decide)).trans
   (congrArg (fun m=> YTD m (W-f.WF:ℕ) (q*686342801-H:ℕ) q h tau 2) zqc)
 rw[aN] at src
 rw[aP] at cof
 have aM: ∀ i:I,primary p f i<=11000:=by
  intro i;have hi0:=cap i;unfold uoj.primary missed;dsimp only[p,uc0,Plan.base];interval_cases e0:f.k i<;>split_ifs<;>decide
 have debt:=k4h p f cap H hT (by decide)
  (fun i=> by have:=aM i;dsimp only[p,uc0] at *;rcases hq with rfl|rfl<;>omega)
  (fun i=> by have:=aM i;have:=Nat.sub_le (primary p f i) (f.k i);dsimp only[p,uc0] at *;rcases hq with rfl|rfl<;>omega)
 have de:uxv p q H (k44 f)<=uie q H a.counts:=
  le_of_eq ((uAEc q H (k44 f)).trans
   (congrArg (uie q H) (YTK native cap tau)))
 have debt':=le_trans debt de
 let extRows:=Fintype.card (uwS 1141 p.J p.s (T+p.s*H) r)
 have eRows:(extRows:ℤ)=(umj:ℤ)*((q:ℤ)*p.seed+(p.s:ℤ)*H+1)*r:=by
  dsimp only[extRows,T,p]
  rw[k4f,uAEy]
  push_cast;rfl
 have aR:YTD uus W ((q:ℤ)*p.seed) q h tau 1 -
   YTD uuG ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*uie q H a.counts-2*(extRows:ℤ)=uf6 q H h a r:=by
  unfold uf6 ukX ukQ umU YTD
  rw[wEq,← aW,← aT,eRows]
  ring
 have hpos':0 < YTD uus W ((q:ℤ)*p.seed) q h tau 1 -
   YTD uuG ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*uie q H a.counts-2*(extRows:ℤ):=aR.symm ▸ pos
 dsimp only[u3c]
 rw[uf2 wY (ulZ f+2282*rho.natDegree-f.WF) (uc0.s-1) q
   (q*uc0.seed-mixed q f.F) (uc0.J-4) d.natDegree (YPr d) (by decide:1<wY),
  uf2 wY (ulZ f+2282*rho.natDegree) uc0.s q
   (q*uc0.seed) uc0.J d.natDegree (YPr d) (by decide:1<wY)]
 dsimp only[p,T,H,h,tau,r,W,extRows,uc0] at src cof debt' hpos' ⊢
 dsimp only[wY]
 apply Int.ofNat_lt.mp
 simp only[Nat.cast_add]
 linarith only[src,cof,debt',hpos']
end
section
def u3a (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:Jas (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=15820/\
  E.card<=2097152*(42*q)+1000000000*q/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=686438645*q)/\
  ubm Q wY<=16792933471/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2174:ℤ)*((Az z).card-(A6430:ℤ))<=220308999)
private theorem aH (wf n0 n1 v E B:ℤ) (hn0:0<=n0) (hn1:0<=n1) (hv:0<=v) (hE:0<=E) (hB:0<=B)
  (hZ:2097176+16*v+E+4*B<=8*(wf-5242874)+12*n0+7*n1)
  (aL:110*n0+175*n1+85*(8*(wf-5242874)+12*n0+7*n1-2097176)<=20971520+690*v/\12*(wf-5242874)+20*n0+21*(n1+(8*(wf-5242874)+12*n0+7*n1-2097176))<=8388608+160*v/\3*(wf-5242874)<=3*n0+4*(n1+(8*(wf-5242874)+12*n0+7*n1-2097176))+4/\(2*n1+2*E+16*v+4*B<=(8*(wf-5242874)+12*n0+7*n1-2097176)\/(n1+2*E+16*v+2*B<=512+(8*(wf-5242874)+12*n0+7*n1-2097176)/\2*n1+2*E+16*v+2*B<=1024+(8*(wf-5242874)+12*n0+7*n1-2097176)/\3*n1+2*E+16*v+2*B<=1536+(8*(wf-5242874)+12*n0+7*n1-2097176))\/93*n1+32*(2*E+16*v+4*B)<=35*(8*(wf-5242874)+12*n0+7*n1-2097176))):
  wf<=5557450/\v<=26215/\E<=128000:=by
 rcases aL with ⟨room,space,location,hits⟩
 rcases hits with h1|⟨h2a,h2b,h2c⟩|h3 <;> refine ⟨?_,?_,?_⟩ <;> linarith
private theorem aI (w reg ex3 ex2 wf c lineSum ordSum gap:ℤ)
  (aM:w+1736*reg<=
   2*(2174*(A6430:ℤ)+868*reg+143*ex2+868*ex3)-1+2282*(wf-1048574)+0)
  (aL:(2*2174)*c+2*868*ex3+2282*ordSum<=lineSum)
  (charge:gap=wf-1048574-ordSum)
  (hg:gap<=80500) (he:ex2<=128000):
  w-lineSum+2*2174*(c-(A6430:ℤ))<=220308999:=by
 linarith only[aM,aL,charge,hg,he]
private theorem aJ (a r u e:ℕ)
  (z:a=uc0.b*r+uc0.u*u+uc0.v*e):a=868*r+143*e:=by
 dsimp only[uc0] at z
 simpa only [Nat.zero_mul,Nat.add_zero] using z
theorem uAEz {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5666000)
  (height:mixed q f.F<=42*q) (kcap: ∀ i,f.k i<=3)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=525066)
  (deriv:ujF.DerivativeGate f)
  (evCap:ucu.exceptionalCount f+3*(three f).card<=279039)
  (vCap:(three f).card<=93013)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430<=(Az t).card)
  (floor:∀ t∈S,(0:ℤ)*0<=(0:ℤ)*G_val f.WF f.k (Az t))
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<80501)
  {z:K} (d:NativeAt f z (P z) (Az z))
  (s:ubh d.D) (mid:d.D.gj 1=0) (mzero:(f.F.coeff 1).coeff 2=0)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band: ∀ outside:Finset (AlgebraicClosure K),
   (∀ x∈outside,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x)/\
    ((d.D.gj 2).map ucP.ι).eval x=0/\((d.D.gj 0).map ucP.ι).eval x=0) →
   110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)<=20971520+690*(d.D.n3:ℤ)/\12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))<=8388608+160*(d.D.n3:ℤ)/\3*((d.D.W_F:ℤ)-5242874)<=3*(d.D.n0:ℤ)+4*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))+4/\(2*(d.D.n1:ℤ)+2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ)<=(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)\/((d.D.n1:ℤ)+2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)<=512+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)/\2*(d.D.n1:ℤ)+2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)<=1024+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)/\3*(d.D.n1:ℤ)+2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)<=1536+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))\/93*(d.D.n1:ℤ)+32*(2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))<=35*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
  (den:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
  (rho:K[X]) (pn:rho≠0) (away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0)
  (supply:u9X d.D rho.natDegree)
  (bad:Finset K) (aM:bad.card<=1000000000*q)
  (units: ∀ t∈S,t ∉ bad->IsCoprime rho (((ubu f.F t).coeff 1).eval (P t)))
  (jetFactor:u3b f den rho):
  u3a u₀ u₁ q S P Az:=by
 have dcap: ∀ i,d.D.k i<=3:=fun i=> d.orders.symm ▸ kcap i
 obtain ⟨c0,c1,_,c3⟩:=ueQ d kcap
 have aN:ucu.exceptionalCount f=exceptional d.D:=ucu.uss d
 have aU:(three f).card=count f.k 3:=rfl
 have aL:(d.D.W_F-5242874)+2*(d.D.n0+d.D.n1)<=525066:=by
  rw[d.weight,c0,c1];exact plane
 have aV:exceptional d.D+3*d.D.n3<=279039:=by
  rw[← aN,c3,← aU];exact evCap
 obtain ⟨B,_,countB,common⟩:=supply
 have hZ:=uqc.kzl s mid dcap R T normal B common
 have hwD:5242874<=d.D.W_F:=by rw[d.weight];exact wfLo
 have taxB:tax d.D<=rho.natDegree+d.D.n0+finiteOnes d.D+exceptional d.D+d.D.n3+B.card:=countB
 have aQ:(d.D.gj 2).natDegree<=d.D.W_F-5242874:=by
  have h:=d.D.uh3 2
  have bo:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
  rw[bo] at h
  have hsub:d.D.W_F+1-5242875=d.D.W_F-5242874:=Nat.succ_sub_succ d.D.W_F 5242874
  exact hsub ▸ h
 have bl:tax d.D<=d.D.W_F-5242874:=by
  have bj:(denominator (d.D.gj 2)).natDegree<=(d.D.gj 2).natDegree:=by
   obtain ⟨g,gn,_,fact⟩:=udk.u6m (d.D.gj 2) d.D.ucc
   have bx:denominator (d.D.gj 2)≠0:=fun h=> d.D.ucc (by simpa [h] using fact.symm)
   have hd:=congrArg Polynomial.natDegree fact
   rw[Polynomial.natDegree_mul gn bx] at hd
   omega
  exact bj.trans aQ
 have hpass:uxV (YTE d den.natDegree) rho.natDegree:=by
  apply uAE0 (YTE d den.natDegree) rho.natDegree B.card
  ·exact Int.natCast_nonneg _
  ·simp only[YTE,d.weight];omega
  ·simp only[YTE];rw[d.weight];omega
  ·simp only[YTE];exact Int.natCast_nonneg _
  ·simp only[YTE];exact Int.natCast_nonneg _
  ·simp only[YTE];exact Int.natCast_nonneg _
  ·simp only[YTE];exact Int.natCast_nonneg _
  ·simp only[YTE];exact Int.natCast_nonneg _
  ·exact Int.natCast_nonneg _
  ·simp only[YTE];exact_mod_cast u0L d.D
  ·simp only[YTE];omega
  ·simp only[YTE,← stable];rw[d.weight] at bl ⊢;omega
  ·simp only[YTE,← stable];unfold exceptional finiteOnes at taxB;omega
  ·simp only[YTE]
   have hw:5242874<=d.D.W_F:=by rw[d.weight];exact wfLo
   have h1:((d.D.W_F-5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)<=525066:=by
    exact_mod_cast aL
   rwa [Nat.cast_sub hw] at h1
  ·unfold ujF.DerivativeGate at deriv
   simp only[YTE,d.weight,c0,c1]
   omega
  ·exact band B common
  ·simp only[YTE];unfold exceptional at aV;exact_mod_cast aV
 have ba:=uAPv hq f height d kcap den red rho wfHi hpass
 have hH:mixed q f.F<=q*uc0.seed:=
  height.trans (by simpa only [Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide:42<=uc0.seed))
 have bm:wY-1<=f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain ⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩:=
  YTP uc0 rfl (by decide) (by decide) (ulZ f) 1141
   f mzero den red hH bm rho pn away jetFactor
   (by rw[show 2*1141=2282 by decide];exact ba)
 have qd':Q.natDegree<=15820:=qd.trans (by decide:uc0.J+4*uc0.s<=15820)
 let E:=Eold ∪ bad
 have a_:E.card<=2097152*(42*q)+1000000000*q:=
  (Finset.card_union_le Eold bad).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) aM)
 have aY: ∀ j a,((Q.coeff j).coeff a).natDegree<=686438645*q:=by
  intro j a
  have h2:q*uc0.seed+uc0.s*mixed q f.F<=686438645*q:=by
   change q*686342801+2282*mixed q f.F<=686438645*q;omega
  exact (seed j a).trans h2
 have aP:(ex2 f).card=ucu.exceptionalCount f:=by
  have same:ujU d.D=ex2 f:=(kHL d).2
  rw[← same,urY]
  exact (ucu.uss d).symm
 have bq:(∑ i,missed uc0 f i)=868*(regular f).card+143*(ex2 f).card:=by
  exact aJ _ _ _ _ (YRi uc0 rfl f kcap)
 have hbase3000:uc0.base=2174:=by decide
 have bt:wY-1=1048574:=by decide
 have aO:(f.WF:ℤ)<=5557450/\((three f).card:ℤ)<=26215/\((ex2 f).card:ℤ)<=128000:=by
  have hb:=aH d.D.W_F d.D.n0 d.D.n1 d.D.n3 (ucu.nativeExceptional d.D) B.card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by unfold exceptional finiteOnes at taxB;omega) (band B common)
  rw[d.weight] at hb
  have be:(ex2 f).card=ucu.nativeExceptional d.D:=by rw[aP];exact aN
  rw[be,aU,←c3];exact hb
 have aR:(ubm Q wY:ℤ)+1736*((regular f).card:ℤ)<=
    2*(2174*(A6430:ℤ)+868*((regular f).card:ℤ)+143*((ex2 f).card:ℤ)+
       868*((three f).card:ℤ))-1+2282*((f.WF:ℤ)-1048574)+0:=by
  have bu:1048574<=f.WF:=by omega
  rw[bt] at wt
  have hs:=Int.ofNat_le.mpr wt
  push_cast [Nat.cast_sub bu] at hs
  rw[a7 f wfHi,←Nat.cast_sum,bq] at hs
  push_cast at hs
  linarith only[hs]
 have b7:ubm Q wY<=16792933471:=by
  unfold A6430 at aR
  omega
 have aX: ∀ t∈S,t ∉ E->BCHKSSubstitutionVanish.triEval Q t (P t)=0:=by
  intro t ht he
  obtain ⟨b⟩:=native t ht
  have pd:(P t).natDegree<=wY:=b.message ▸ b.D.hPdeg
  have eq:Jsy (ubu f.F t) (P t)=0:=by
   rw[← b.message,← b.contact]
   unfold ubY.ubN.F
   exact b.D.hFvan
  have fit (i:I):i∈Az t↔(P t).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval t:=by
   rw[udz,← b.fitSet,b.fullFits,b.message,b.received]
  exact capture t (fun h=> he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq fit
   (units t ht (fun h=> he (Finset.mem_union_right _ h))) (YTX uc0 rfl b kcap
     (agreement t ht) 0 (ulZ f) (floor t ht) (a7 f wfHi))
 have bf: ∀ t∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az t,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2174:ℤ)*((Az t).card-(A6430:ℤ))<=220308999:=by
  intro t ht
  obtain ⟨b⟩:=native t ht
  have hg:G_val f.WF f.k (Az t)<=80500:=by have:=gap t ht;omega
  have hcharge:=uld.uz9 b kcap
  have aS:=YRj uc0 rfl rfl b kcap
   (fun i=> lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
  have b9:((ex2 f).card:ℤ)<=128000:=aO.2.2
  change (2*(2174:ℤ))*((Az t).card:ℤ)+2*(868:ℤ)*((three f).card:ℤ) +
   (2282:ℤ)*_<=_ at aS
  exact aI _ _ _ _ _ _ _ _ _ aR aS hcharge hg b9
 exact ⟨Q,E,qn,qd',a_,aY,b7,aX,bf⟩
theorem uAGi {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5666000)
  (height:mixed q f.F<=42*q)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=525066)
  (deriv:ujF.DerivativeGate f)
  (evCap:ucu.exceptionalCount f+3*(three f).card<=279039)
  (vCap:(three f).card<=93013)
  (geom:ujF.Geometry f)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430<=(Az t).card)
  (U:Finset K) (sub:U⊆S)
  (floor:∀ t∈U,(0:ℤ)*0<=(0:ℤ)*G_val f.WF f.k (Az t))
  (gap: ∀ t∈U,G_val f.WF f.k (Az t)<80501)
  {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:ubh d.D) (mid:d.D.gj 1=0) (clean:YQT f z)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band: ∀ outside:Finset (AlgebraicClosure K),
   (∀ x∈outside,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x)/\
    ((d.D.gj 2).map ucP.ι).eval x=0/\((d.D.gj 0).map ucP.ι).eval x=0) →
   110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)<=20971520+690*(d.D.n3:ℤ)/\12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))<=8388608+160*(d.D.n3:ℤ)/\3*((d.D.W_F:ℤ)-5242874)<=3*(d.D.n0:ℤ)+4*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))+4/\(2*(d.D.n1:ℤ)+2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ)<=(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)\/((d.D.n1:ℤ)+2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)<=512+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)/\2*(d.D.n1:ℤ)+2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)<=1024+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)/\3*(d.D.n1:ℤ)+2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)<=1536+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))\/93*(d.D.n1:ℤ)+32*(2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))<=35*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
  (den:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
  (large:1000000<S.card):
  u3a u₀ u₁ q U P Az:=by
 let use (t:K) (ht:t∈S):NativeAt f t (P t) (Az t):=
  if eq:t=z then eq ▸ d else (native t ht).some
 have anchor:use z hz=d:=by simp[use]
 have low':LowRepresentative (use z hz):=anchor.symm ▸ low
 have mid':(use z hz).D.gj 1=0:=anchor.symm ▸ mid
 obtain ⟨z₁,h₁,sep⟩:=Finset.exists_mem_ne (s:=S) (by omega) z
 have big:2*(f.WF-5242874)<S.card:=by omega
 have many:mixed q f.F+(f.WF-5242874)/3<S.card:=by rcases hq with rfl|rfl<;>omega
 obtain ⟨rho,mon,degree,simple,countSup,points⟩:=
  k4d hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
 rw[anchor] at degree countSup points
 have mzero:=d.generic_middle_zero clean mid
 obtain ⟨bad,price,units⟩:=k4e S P Az use z d mzero rho mon
  (fun x hx=> ⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
 have dmax:=d.D.uh3 2
 change (d.D.gj 2).natDegree<=d.D.W_F+1-5242875 at dmax
 rw[d.weight] at dmax
 have dr:rho.natDegree<=423126:=by omega
 have cm:rho.natDegree*mixed q f.F<=423126*(42*q):=Nat.mul_le_mul dr height
 have reserve:423126*(42*q)<=1000000000*q:=by
  rw[← Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide)
 have away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0:=by
  intro i zeros
  have mapped:(rho.map (algebraMap K (AlgebraicClosure K))).eval
    (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i))=0:=by
   rw[eval_map_apply,zeros,map_zero]
  exact (points _ mapped).1 i rfl
 have jfac:u3b f den rho:=by
  intro u kJO tests
  exact k4g f den red mzero
   (ulZ f+2*1141*rho.natDegree) uc0.s (q*uc0.seed) uc0.J 1141
   rho mon simple (fun x hx=> (points x hx).2.2) u kJO tests
 have kcap: ∀ i,f.k i<=3:=fun i=> d.orders ▸ low.orderCap i
 exact uAEz hq f wfLo wfHi height kcap plane deriv evCap vCap U P Az
  (fun t ht=>native t (sub ht)) (fun t ht=>agreement t (sub ht)) floor gap d s mid mzero R T normal band den red stable rho mon.ne_zero away
  countSup bad (price.trans (cm.trans reserve)) (fun t ht=>units t (sub ht)) jfac
end
end ProximityPrize.SubmissionBinaryLower.uACz
end
end UnitGroupOfZ45BigExteriorMoments6430
section UnitGateShort41
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (cut)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (linePow udz)
open udo (CapWitness)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
private theorem uvr {R:Type} [Fintype R] (m s b J T:ℕ)
  (lo:2*m<=J+s) (hi:b<=m) (n:ℕ) (g:R->ℕ)
  (cnt:Fintype.card R=n) (eq: ∀j,g j=m):
  (∑j,Fintype.card (ubo.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  ubo.card_tests m s b J T lo hi]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] Jcl JQS
namespace uAZE
private theorem uow:
  JrG 1048575 3652 23886 3653 =
   ![6674031,16249040808,0,0x3c88454db8f884,0x287b51f8fe5792a6d,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem u2C:
  JrG 1048575 3652 23886 23885 =
   ![80571411,0xf0ada06a5c,0,0xf0ad8f4aa1dbd90,0x3ae205666d6f330d9bd,0,0,0]:=by
 apply udB 1048575 3652 23886 3653 10116 0 3652 0 3653 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uox:
  JrG 1048575 3652 23886 23886 =
   ![80575063,0xf0b2d368d0,0,0xf0b2c248bc50536,0x3ae3ea7d1379788b4ab,0,0,0]:=by
 rw[show (23886:ℕ)=23885+1 by decide,JrM,u2C]
 decide +kernel
private theorem uoy:
  moments 1048575 3652 23886 =
   (80575063,0xf0b2d368d0,0xf0b2c248bc50536,0x3ae3ea7d1379788b4ab):=by
 rw[uj1,uox];rfl
private theorem uot:
  JrG 1048575 3651 23881 3652 =
   ![6670378,16235700052,0,0x3c7b8c49aa5102,0x286ffa032046b8fe5,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem u2B:
  JrG 1048575 3651 23881 23880 =
   ![80532920,0xf083088e22,0,0xf082f77177973a2,0x3ad46f357fb46381d7b,0,0,0]:=by
 apply udB 1048575 3651 23881 3652 10114 0 3651 0 3652 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uou:
  JrG 1048575 3651 23881 23881 =
   ![80536571,0xf0883ae7fa,0,0xf08829caf616e27,0x3ad653f62bd4578e3e3,0,0,0]:=by
 rw[show (23881:ℕ)=23880+1 by decide,JrM,u2B]
 decide +kernel
private theorem uov:
  moments 1048575 3651 23881 =
   (80536571,0xf0883ae7fa,0xf08829caf616e27,0x3ad653f62bd4578e3e3):=by
 rw[uj1,uou];rfl
private theorem uuX:
  Jcl 8082 3652=192814013945/\JQS 8082 3652=0x497e59e0a080b:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuW:
  Jcl 8082 3651=192771535877/\JQS 8082 3651=0x49791c7b81d5b:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuT:
  Jcl 8081 3651=192719179757/\JQS 8081 3651=0x49722ba132497:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuS:
  Jcl 8455 3652=212857044736/\JQS 8455 3652=0x5415aded2ea8b:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuR:
  Jcl 8453 3651=212699607215/\JQS 8453 3651=0x540081a473e47:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuQ:
  Jcl 8080 3651=192666830940/\JQS 8080 3651=0x496b3b3772ec1:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuV:
  Jcl 10129 3652=315324818689/\JQS 10129 3652=0x9043bf9be619f:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuU:
  Jcl 10126 3651=315050642127/\JQS 10126 3651=0x9018d91b20fa7:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 16164*A6430+746*(regular f).card+0*236400+4094*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 8082
 else if f.k i=1 then 8082
 else if f.k i=2 then (if i∈regular f then 8455 else 8082)
 else 10129
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 373 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (Jcl m 3652:ℤ)*(T+1)-q*JQS m 3652 -
  ((Jcl (m-k) 3651:ℤ)*((T:ℤ)-H+1)-q*JQS (m-k) 3651)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 8082 0 +
 (n₁:ℤ)*uc6 q T H 8082 1 +
 (nₑ:ℤ)*uc6 q T H 8082 2 +
 (nᵣ:ℤ)*uc6 q T H 8455 2 +
 (n₃:ℤ)*uc6 q T H 10129 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=460016579*q
 ((W+1)*(((T:ℤ)+1)*80575063-q*0xf0b2d368d0) -
  (((T:ℤ)+1)*0xf0b2c248bc50536-q*0x3ae3ea7d1379788b4ab)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*80536571-q*0xf0883ae7fa) -
  (((T:ℤ)-H+1)*0xf08829caf616e27-q*0x3ad653f62bd4578e3e3)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 8455 3652 373 23885:ℤ)*((T:ℤ)+3652*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -0x27cd8508d672dd61c72+0x839e29ee572d32*t+96330357338393916*n₀+0xab1b0898846a04*n₁ -0x9d8be8bf271a58*n₃+250927761832*nₑ
  else
   -0x27cd2827d0c35ea43b6+0x839e2924b9c604*t+96330766593647736*n₀+0xab1b68e82ad920*n₁ -0x9d8848b43eebc0*n₃+668978230360*nₑ
 else
  if upper=false then
   -0x4f9b0a10395591717b8+74094249676732009*t+0x2ac77e628004326*n₀+96323889395352806*n₁ -88690806102113998*n₃+501855523664*nₑ
  else
   -0x4f9a504e2df693f6640+74094242911660045*t+0x2ac78a4bb07719e*n₀+96324716701688606*n₁ -88682834276835742*n₃+1337956460720*nₑ
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  ueB q (16164*A6430-1+746*(nᵣ:ℤ)+0*(236400-t)+4094*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ =
  ug6 q upper t n₀ n₁ n₃ nₑ:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl|rfl<;>cases upper <;>
  norm_num[ueB,ug6,uhE,uc6,feeRows,A6430,
   uuX.1,uuX.2,uuW.1,uuW.2,
   uuT.1,uuT.2,
   uuS.1,uuS.2,uuR.1,uuR.2,
   uuQ.1,uuQ.2,
   uuV.1,uuV.2,uuU.1,uuU.2,part] <;>
  ring
private theorem usC (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ)
  (hp:0<q) (hi:H<=42*q)
  (p0:0<ueB q W WF 0 n₀ n₁ n₃ nᵣ nₑ)
  (p1:0<ueB q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ):
  0<ueB q W WF H n₀ n₁ n₃ nᵣ nₑ:=by
 have eq:(42*(q:ℤ))*ueB q W WF H n₀ n₁ n₃ nᵣ nₑ =
   ((42*(q:ℤ))-H)*ueB q W WF 0 n₀ n₁ n₃ nᵣ nₑ +
   (H:ℤ)*ueB q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ:=by
  unfold ueB uhE uc6
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*ueB q W WF H n₀ n₁ n₃ nᵣ nₑ<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ):=Int.natCast_nonneg H
 have h2:0<=42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a|a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def ulO (q:ℕ) (t n₀ n₁ n₃ nₑ:ℤ):Prop:=
 0<ug6 q false t n₀ n₁ n₃ nₑ /\
 0<ug6 q true t n₀ n₁ n₃ nₑ
theorem usD (q:ℕ) (hq:q=1\/q=2)
  (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃<=t) (hv:n₃<=93013) (aL: ¬ulO q t n₀ n₁ n₃ nₑ):
  1000*t+1300*(2*n₀+n₁)<=317102000+1197*n₃:=by
 have result:1000*t+1300*(2*n₀+n₁)<=317102000+1197*n₃:=by
  unfold ulO at aL
  push Not at aL
  by_cases h0:0<ug6 q false t n₀ n₁ n₃ nₑ
  ·have h1:=aL h0
   rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
  ·have h1:ug6 q false t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt h0
   rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
 exact result
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:Jas (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=38493/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=460169963*q)/\
  ubm Q wY<=41116246573/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(8082:ℤ)*((Az z).card-(A6430:ℤ))<=328680000)
private theorem un8 (W q T:ℕ) (h:1048575*23885<=W) (r:q*23885<=T+1):
  (YQd 1048575 W 3652 q T 23885 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*80575063-q*0xf0b2d368d0) -
    (((T:ℤ)+1)*0xf0b2c248bc50536-q*0x3ae3ea7d1379788b4ab):=by
 have ss:=ulF 1048575 W 3652 q T 23885 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[uoy] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
  (h:1048575*23880<=W-WF) (r:q*23880<=T-H+1):
  (YQd 1048575 (W-WF) 3651 q (T-H) 23880 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*80536571-q*0xf0883ae7fa) -
    (((T:ℤ)-H+1)*0xf08829caf616e27-q*0x3ad653f62bd4578e3e3):=by
 have cs:=ulF 1048575 (W-WF) 3651 q (T-H) 23880 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[uov] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
private theorem usG
  {K':Type} [Field K'] [CharP K' 2]
  {I' R':Type*} [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J:ℕ} (hw:1<w) (hs:1<=s) (hH:H<=T)
  (x:I' ↪ K') (y:I'->K'[X]) (hy: ∀ i,(y i).natDegree<=q)
  (k m b:I'->ℕ) (reg:R'->I') (br:R'->ℕ)
  (R₀:Finset I') (extra:ℕ)
  (cover: ∀ i∈R₀,∃ r,reg r=i/\br r=extra)
  (marks: ∀ i,b i≠0-> ∃ r,reg r=i/\br r=b i)
  (fc:Jsx w WF 1->K'[X]) (F:Jf9 (Polynomial K'))
  (aN:F = ∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (aL:Irreducible F) (slope:F.natDegree=1) (inv:JfU F=0)
  (fweight:wdeg w F<=WF) (aO:w-1<=WF)
  (aM:Irreducible (kd2 F)) (total:JXy F=5)
  (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree<=5)
  (ord: ∀ i,JsG (localized (x i) (y i) fc) (k i))
  (exactOrd: ∀ i,∃ a b,a+b=k i/\JQK (localized (x i) (y i) fc) a b≠0)
  (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (surplus:(∑ i,Fintype.card (YMB (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (JR4 w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (JR4 w W s q T J) +
    (∑ i,Fintype.card (YMB (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:Jas (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<=J+4*s/\
   E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
   ubm Q w+2*extra*R₀.card<=W+s*(WF-(w-1))/\
   (∀ i,resultantOrder (m i) (k i) s<=lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0))/\
   ∀ z ∉ E,∀ (P:K'[X]) (Az:Finset I'),P.natDegree<=w->Jsy (ubu F z) P=0 →
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) →
    W<(∑ i,if i∈Az then 2*m i else 2*b i) →
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let JB:=W/(w-1)
 have exRows:Fintype.card (yRD Empty s JB T H Empty.elim)=0:=by
  simp only[yRD,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:Fintype.card (yR7 Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[yR7,Fintype.card_sigma,Fintype.sum_empty]
 have aP:
   (∑ i,Fintype.card (YMB (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (yRD Empty s JB T H Empty.elim) +
    Fintype.card (JR4 w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (JR4 w W s q T J) +
    (∑ i,Fintype.card (YMB (m i-k i) (s-1) q (T-H))) +
    Fintype.card (yR7 Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,add_zero,add_zero]
  exact surplus
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty->I') br Empty.elim fc F aN height aL slope inv aM total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) aP
 have deg:=udj.uq4 F (source q T u) s J (fdeg 0) quartic.le td
 exact urR hw hs x y reg (Empty.elim:Empty->I')
  R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi=> Or.inl (marks i hi))
  fc F aN height aL slope inv fweight aO quartic ord kreg regF
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
private theorem un7 {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  let aO:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
  (∑ i:I,uc6 q T H (ucC f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card aO.card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let aL:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 let aM:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have aN: ∀ i:I,
   uc6 q T H (ucC f i) (f.k i) =
   (if i∈s0 then uc6 q T H 8082 0 else 0) +
   (if i∈s1 then uc6 q T H 8082 1 else 0) +
   (if i∈aL then uc6 q T H 8082 2 else 0) +
   (if i∈aM then uc6 q T H 8455 2 else 0) +
   (if i∈s3 then uc6 q T H 10129 3 else 0):=by
  intro i
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,aL,aM,s3,hki,nr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,aL,aM,s3,hki,nr,ucC]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,aL,aM,s3,hki,hr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,aL,aM,s3,hki,nr,ucC]
 simp only[aN,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem un6 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5666000)
  (Az:Finset I) (many:A6430<=Az.card) (forced:three f ⊆ Az)
  (gapLo:0<=G_val f.WF f.k Az):
  ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have hsplit (i:I):
   ((if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
    (if i∈regular f then (746:ℤ) else 0) +
    (if i∈three f then (4094:ℤ) else 0) +
    (if i∈Az then (16164:ℤ)+(if f.k i=0 then 0 else 0)+(if f.k i=1 then 0 else 0) else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC]
   ·by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,ucC]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC]
  ·have n3:i ∉ three f:=fun h3=> hA (forced h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,ufg]
 have aP:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
   746*((regular f).card:ℤ)+4094*((three f).card:ℤ)+16164*(Az.card:ℤ) +
   0*((Az.filter fun i=> f.k i=0).card:ℤ) +
   0*((Az.filter fun i=> f.k i=1).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[hsplit,Finset.sum_add_distrib,← Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 have aQ:(Az.filter fun i=> 3<=f.k i).card=(three f).card:=by
  have aR:(Az.filter fun i=> 3<=f.k i)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   have hk:=kcap i
   constructor
   ·intro h;omega
   ·intro h;exact ⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
  rw[aR]
 have aN:(Az.filter fun i=> f.k i=0).card+(Az.filter fun i=> f.k i=1).card +
   (Az.filter fun i=> f.k i=2).card+(Az.filter fun i=> 3<=f.k i).card=Az.card:=by
  have hp: ∀ i∈Az,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=2 then 1 else 0)+(if 3<=f.k i then 1 else 0)=1:=by
   intro i _;have:=kcap i;interval_cases f.k i<;>decide
  have hs:=Finset.sum_congr (s₁:=Az) rfl hp
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at hs
  exact hs
 have hG:G_val f.WF f.k Az =
   (f.WF:ℤ)-1048574+((Az.filter fun i=> f.k i=0).card:ℤ) -
    ((Az.filter fun i=> f.k i=1).card:ℤ)-3*((Az.filter fun i=> f.k i=2).card:ℤ) -
    5*((three f).card:ℤ):=by
  unfold G_val
  rw[aQ,show ((wY-1:ℕ):ℤ)=1048574 by decide]
  push_cast
  ring
 have hW:(ufJ f:ℤ) =
   16164*A6430-1+746*((regular f).card:ℤ) +
    0*(236400-((f.WF-5242874:ℕ):ℤ))+4094*((three f).card:ℤ):=by
  unfold ufJ A6430
  omega
 apply Int.ofNat_lt.mp
 rw[aP,hW]
 rw[hG] at gapLo
 change (A6430:ℕ)<=Az.card at many
 have hA:(1476900:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have aM:((Az.filter fun i=> f.k i=0).card:ℤ) +
   ((Az.filter fun i=> f.k i=1).card:ℤ)+((Az.filter fun i=> f.k i=2).card:ℤ) +
   ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw[← aQ];exact_mod_cast aN
 have aL:(A6430:ℤ)=1476900:=rfl
 rw[aL]
 have aO:((f.WF-5242874:ℕ):ℤ)=(f.WF:ℤ)-5242874:=by omega
 rw[aO]
 linarith only[gapLo,hA,aM]
private theorem usE (wf nr n₃:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5666000)
  (hnr:2097152-244500-279038<=nr):
  let W:=16164*1476900+746*nr+0*236400+4094*n₃-0*(wf-5242874)-1
  1048575*23885<=W/\1048575*23880<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem usF (wf nr n₃ Wq:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5666000)
  (hn₃:n₃<=93013)
  (hwt:Wq+746*nr<=
   (16164*1476900+746*nr+0*236400+4094*n₃-0*(wf-5242874)-1) +
    3652*(wf-1048574)):
  Wq<=41116246573:=by
 omega
theorem usB {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5666000)
  (height:mixed q f.F<=42*q) (kcap: ∀ i,f.k i<=3)
  (h3:count f.k 3<=f.WF-5242874)
  (pCap:count f.k 0+count f.k 1<=244500+2*count f.k 3)
  (evCap:(Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card +
   3*(three f).card<=279038)
  (vCap:(three f).card<=93013)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY)
  (van: ∀ z∈S,Jsy (ubu f.F z) (P z)=0)
  (many: ∀ z∈S,A6430<=(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced: ∀ z∈S,three f ⊆ Az z)
  (gapLo: ∀ z∈S,0<=G_val f.WF f.k (Az z))
  (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)<=90000):
  uj2 u₀ u₁ q S P Az\/
   (1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=317102000+1197*count f.k 3):=by
 let aL:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 have aR:(three f).card=count f.k 3:=rfl
 have aU:count f.k 0+count f.k 1+count f.k 3+(regular f).card+aL.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i
   have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[notreg (by decide)]
   ·simp[notreg (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=> hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have ba:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[ba] at hs
  exact hs
 by_cases hpass:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) aL.card
 ·left
  let H:=mixed q f.F
  let T:=460016579*q
  let W:=ufJ f
  have aM:(W:ℤ) =
    16164*A6430-1+746*((regular f).card:ℤ) +
    0*(236400-((f.WF-5242874:ℕ):ℤ))+4094*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,A6430]
   rw[aR]
   omega
  have aP:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have bq:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card aL.card:=by
   have he:=unk q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card aL.card aU
   rw[ite_eq_right Bool.false_ne_true,← aM,zero_mul,aP] at he
   exact he.symm ▸ hpass.1
  have bt:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card aL.card:=by
   have he:=unk q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card aL.card aU
   rw[ite_eq_left rfl,← aM,aP] at he
   exact he.symm ▸ hpass.2
  have aS:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card aL.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card aL.card
    (by rcases hq with rfl|rfl<;>decide) height bq bt
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hEvCap':aL.card+3*count f.k 3<=279038:=by rw[← aR];exact evCap
  have aV:2097152-244500-279038<=(regular f).card:=by omega
  obtain ⟨bj,be,bm⟩:=usE f.WF (regular f).card (three f).card wfLo wfHi aV
  have bD:q*23885<=T+1:=by rcases hq with rfl|rfl<;>decide
  have hrc:q*23880<=T-H+1:=by rcases hq with rfl|rfl<;>omega
  have hloc (i:I):
    uc6 q T H (ucC f i) (f.k i) =
     (Fintype.card (YMB (ucC f i) 3652 q T):ℤ) -
      Fintype.card (YMB (ucC f i-f.k i) 3651 q (T-H)):=by
   have hd:ucC f i<=10129:=by unfold ucC;split_ifs<;>omega
   have bu:q*(3652+2*ucC f i)<=T+1:=by rcases hq with rfl|rfl<;>omega
   have bo:q*(3651+2*(ucC f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i)
    rcases hq with rfl|rfl<;>omega
   have a:=udb (ucC f i) 3652 q T bu
   have b:=udb (ucC f i-f.k i) 3651 q (T-H) bo
   unfold uc6
   zify [hT] at a b
   linarith only[a,b]
  have hlow:=(uki wY W 3652 q T 23885 (by decide) bj).1
  have hhigh:=(uki wY (W-f.WF) 3651 q (T-H) 23880 (by decide) be).2
  have bA:=un8 W q T bj bD
  have bF:=un5 W f.WF q T H bm hT be hrc
  let R:= ↥(regular f)
  have aQ:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f r.val=8455:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have aN:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 3652 373 23885 (T+3652*H))) =
     (regular f).card*(feeRows 8455 3652 373 23885*(T+3652*H+1)):=by
   exact uvr 8455 3652 373 23885 (T+3652*H) (by decide)
    (by decide) _ (fun r:R=> ucC f r.val) aQ hRdepth
  have b7:
    (∑ i,Fintype.card (YMB (ucC f i) 3652 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 3652 373 23885 (T+3652*H))) +
     Fintype.card (JR4 wY (W-wdeg wY f.F) 3651 q (T-H) 23880) <
    Fintype.card (JR4 wY W 3652 q T 23885) +
     ∑ i,Fintype.card (YMB (ucC f i-f.k i) 3651 q (T-H)):=by
   rw[f.fw,aN]
   have hlin:(YQd wY (W-f.WF) 3651 q (T-H) 23880 2:ℤ) +
     2*((∑ i,uc6 q T H (ucC f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 8455 3652 373 23885:ℤ)*((T:ℤ)+3652*H+1)) <
     (YQd wY W 3652 q T 23885 1:ℤ):=by
    rw[un7 f T H kcap]
    change (YQd 1048575 (W-f.WF) 3651 q (T-H) 23880 2:ℤ)+_ <
     (YQd 1048575 W 3652 q T 23885 1:ℤ)
    rw[bA,bF]
    unfold ueB at aS
    dsimp only[T,H,W,aL] at aS ⊢
    linarith only[aS]
   simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 8455 3652 373 23885*(T+3652*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 8455 3652 373 23885:ℤ)*((T:ℤ)+3652*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=3652) (q:=q) (T:=T) (H:=H) (J:=23885)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=> 373) (regular f) 373
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    ·exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    ·exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) b7
  have aX:E.card<=2097152*(42*q):=by
   have bl:Fintype.card R<=2097152:=by
    rw[aQ];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul bl height)
  have aZ: ∀ j a,((Q.coeff j).coeff a).natDegree<=460169963*q:=by
   intro j a
   have:T+3652*H<=460169963*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have a_:ubm Q wY<=41116246573:=by
   have h1:ubm Q wY+746*(regular f).card<=
     W+3652*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap h1
  have aY: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[udz];exact agree z hz i)
    (un6 f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have bf: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(8082:ℤ)*((Az z).card-(A6430:ℤ))<=328680000:=by
   intro z hz
   have hsite (i:I):
     (16164:ℤ)+3652*ucU.charge (f.k i) +
      (if i∈three f then (4094:ℤ) else 0)<=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i
    have hk:=kcap i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder ucC at o
    unfold ucU.charge
    rw[min_eq_left hk]
    interval_cases h:f.k i
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    ·by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   have aO:=Finset.sum_le_sum (fun i (_:i∈Az z)=> hsite i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
    Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at aO
   simp only[nsmul_eq_mul] at aO
   have bB:=urQ f kcap (Az z)
   have bx:=gapHi z hz
   rw[← bB] at bx
   have bG:wY-1<=f.WF:=f.lower
   have b9:(ubm Q wY:ℤ)+746*((regular f).card:ℤ)<=
     (16164*A6430-1+746*((regular f).card:ℤ) +
      0*(236400-((f.WF-5242874:ℕ):ℤ))+4094*((three f).card:ℤ)) +
     3652*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub bG] at this
    rw[aM,← aR,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at aO ⊢
   change _<=(328680000:ℤ)
   dsimp only[A6430] at b9 ⊢
   omega
  exact ⟨Q,E,qn,qd.trans (by decide),aX,aZ,a_,aY,bf⟩
 ·right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) aL.card h3 vCap hpass
end uAZE
end ProximityPrize.SubmissionBinaryLower.ueX
end UnitGateShort41
