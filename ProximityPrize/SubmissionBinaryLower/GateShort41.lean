import ProximityPrize.SubmissionBinaryLower.Z43Native
import ProximityPrize.SubmissionBinaryLower.ZTilt64
set_option Elab.async false
set_option linter.all false
section UnitGroupOfZ45BigExteriorMoments6430
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.dg1
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N jF)
open ubi ubw ucq ucZ Sf
open uck ucz ucK ujb LA Sc
open udD (G_val)
open lY lY.kA lY.pX
open ucb ubQ ujV uoj
open LG MX BE sY
open KW (qJ)
open udj (regular three)
open ucg (count ueQ)
open Fl (ji Ec)
open ubx (linePow udz)
open Og (aax)
open uzs
open ueX (GJ)
open BetaKernel.Table.bOl (tax exceptional avd u0L)
open Fa Fe.Gl
open scoped Classical BigOperators
set_option maxHeartbeats 3700000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
def uus:Fin 8->ℕ:= ![14850999,64405071291,2153329667,67533530212449870,352002188753312385010,16937277120551715148,16152665197117,2526395064341]
private lemma ecw:
  oN 1048575 2346 6328 2347 = ![2755378,4309411192,0,4518738685945804,7951850402593128589,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ecx:
  oN 1048575 2346 6328 6329 = ![12099141,44837984200,0,47015976169910848,205229829651573738646,0,0,0]:=by
 apply Iq 1048575 2346 6328 2347 1991 0 2346 0 2347 0 0 (by decide) _ _ ecw
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma mGk:
  oN 1048575 2346 6328 8675=uus:=by
 apply Iq 1048575 2346 6328 6329 1173 1 2345 2 2345 2 (-2) (by decide) _ _ ecx
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
def uuG:Fin 8->ℕ:= ![14835288,64299848391,2150577809,67423196135925090,351220892196438534230,16905484358029393060,16122345220981,2522091156865]
private lemma ecj:
  oN 1048575 2345 6324 2346 = ![2753031,4303905130,0,4512965169737185,7938305733567708415,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma eck:
  oN 1048575 2345 6324 6324 = ![12083430,44746520590,0,46920069738145960,204653636498853923050,0,0,0]:=by
 apply Iq 1048575 2345 6324 2346 1989 0 2345 0 2346 0 0 (by decide) _ _ ecj
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ecl:
  oN 1048575 2345 6324 6325 = ![12085775,44761350370,0,46935619871961120,204751975545100994890,0,0,0]:=by
 rw[show (6325:ℕ)=6324+1 by decide,Xp,eck]
 decide+kernel
private lemma ecm:
  oN 1048575 2345 6324 8669 = ![14835287,64299839722,2150575464,67423187045830760,351220813394410787460,16905463041758189210,16122324892176,2522085657840]:=by
 apply Iq 1048575 2345 6324 6325 1172 1 2345 2 2343 2 (-2) (by decide) _ _ ecl
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma lqa:
  oN 1048575 2345 6324 8670=uuG:=by
 rw[show (8670:ℕ)=8669+1 by decide,Xp,ecm]
 decide+kernel
lemma lN0(t n₀ n₁ v E z r B:ℤ)
  (j:0<=n₀)(k:0<=n₁)(q:0<=v)(n:0<=E)(p:0<=r)(o:0<=B)
  (e:t<=434716)(m:z<=t)(c:z<=r+n₀+v+E+n₁+B)
  (h:z<=n₀+n₁+(8*t+12*n₀+7*n₁-2097176))
  (b:110*n₀+175*n₁+85*(8*t+12*n₀+7*n₁-2097176)<=20971520+690*v/\12*t+20*n₀+21*(n₁+(8*t+12*n₀+7*n₁-2097176))<=8388608+160*v/\3*t<=3*n₀+4*(n₁+(8*t+12*n₀+7*n₁-2097176))+4/\3*n₁+2*E+16*v+3*B<=6825+(8*t+12*n₀+7*n₁-2097176))
  (f:2097176+16*v+E+4*B<=8*t+12*n₀+7*n₁):
  0 < -2735495727147334663137+10084619562105609*t+18598471305314842*n₀+9264332825438002*n₁-10421758430268764*v+634105927350492*E-1870629534373699*z+1868581417563780*r /\
  0 < -2736038115973283883395+10084619013199953*t+18598649560785382*n₀+9264511588964422*n₁-10421191212833318*v+633926907961302*E-1870709105752632*z+1866908464736568*r /\
  0 < -2736267259523314674280+10084539441821020*t+18598828354503358*n₀+9264690382682398*n₁-10421191212833318*v+634049701368978*E-1870549861176020*z+1866669597958452*r /\
  0 < -5470991450270630920382+20169239109375930*t+37196942583269916*n₀+18528665637247476*n₁-20843516845206282*v+1268211853768076*E-3741259065995540*z+3737162832378048*r /\
  0 < -5472076227922529360898+20169238011564618*t+37197299094210996*n₀+18529023164300316*n₁-20842382410335390*v+1267853814989696*E-3741418208753406*z+3733816926723624*r /\
  0 < -5472534515022590942668+20169078868806752*t+37197656681646948*n₀+18529380751736268*n₁-20842382410335390*v+1268099401805048*E-3741099719600182*z+3733339193167392*r:=by
 rcases b with ⟨l,d,a,g⟩;refine⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
abbrev Fx:Do:=⟨2918,2346,878,6328,0,679776754,0,0,275,0⟩
def u7Y(q:ℕ):aax:=
 ⟨true,848,11145314304,96,141,427705,8715564625,(if q=1 then 19858781777 else 35360861704),0,0⟩
def uiF(q:ℕ)(c:Fin 3):ℕ:= ![5*q,42*q,42*q] c
def uiG(q:ℕ)(c:Fin 3):ℕ:= ![0,0,37*q] c
private lemma nit:
  rankKerD 2039 2345=6292027760/\tH 2039 2345=14509892630810:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma niu:
  rankKerD 2040 2345=6298893380/\tH 2040 2345=14529503027390:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma niv:
  rankKerD 2040 2346=6300975200/\tH 2040 2346=14537216864430:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma niw:
  rankKerD 2313 2345=8340639450/\tH 2313 2345=20614800288615:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma nix:
  rankKerD 2315 2346=8359534450/\tH 2315 2346=20675469453855:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma niD:
  rankKerD 2915 2345=14068033475/\tH 2915 2345=39998010828105:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma niE:
  rankKerD 2916 2345=14078961746/\tH 2916 2345=40037887735530:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma niF:
  rankKerD 2918 2346=14105255060/\tH 2918 2346=40136443655482:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
def ukW(c:Fin 6):ℤ×ℤ×ℤ:=
 ![(2081820,6298893380,-7713837040),
  (8947440,6292027760,-27324233620),
  (8947440,6292027760,-27324233620),
  (26293314,14078961746,-98555919952),
  (18895000,8340639450,-60669165240),
  (37221585,14068033475,-138432827377)] c
def ukY:Fin 6->ℤ:= ![0,0,0,3262648,0,0]
def ukw:Fin 6->ℤ:= ![0,0,0,0,720775,0]
def ukx:Fin 6->ℤ:= ![0,0,0,0,6865996775,0]
def umj:ℕ:=17054247
lemma bWt:
  (∑ i:Fin 1173,(Fx.J+3*Fx.s+2*i.val+1))=umj:=by
 have c (a:ℕ):(∑ i:Fin 1173,(a+2*i.val+1))=1173*(a+1)+2*(1173*1172/2):=by
  have d (i:Fin 1173):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only[d,Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw[Finset.sum_fin_eq_sum_range]
  have b:(∑ i∈Finset.range 1173,if h:i<1173 then (⟨i,h⟩:Fin 1173).val else 0) =
    ∑ i∈Finset.range 1173,i:=by
   apply Finset.sum_congr rfl
   intro i e
   simp[Finset.mem_range.mp e]
  rw[b,Finset.sum_range_id]
  omega
 rw[c]
 decide
private lemma uxM(n:ℕ)(a b c:ℤ):
  6*(∑ i∈Finset.range n,(a+b*(i:ℤ)+c*(i:ℤ)*(i:ℤ))) =
   6*(n:ℤ)*a+3*(n:ℤ)*((n:ℤ)-1)*b +
    (n:ℤ)*((n:ℤ)-1)*(2*(n:ℤ)-1)*c:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private lemma u81(s J T H a d:ℕ):
  usa s J T H a d =
   (∑ i∈Finset.range a,(((s:ℤ)+2*i+1)*d))*((T:ℤ)+1) +
   (∑ i∈Finset.range a,(((s:ℤ)+2*i+1)*(d*i+J+5*i+1)))*(H:ℤ):=by
 unfold usa
 rw[Finset.sum_mul,Finset.sum_mul,<- Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 ring
private lemma nWu:
  (∑ i∈Finset.range 275,(((((2346:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=720775:=by
 have h:=uxM 275 2347 2 0
 have a:(∑ i∈Finset.range 275,(((((2346:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ)))) =
   ∑ i∈Finset.range 275,((2347:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[a]
 generalize (∑ i∈Finset.range 275,((2347:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private lemma nWv:
  (∑ i∈Finset.range 275,
   (((((2346:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((6328+2346:ℕ):ℤ)+5*i+1)))) =
   6865996775:=by
 have h:=uxM 275 20360225 31432 12
 have a:(∑ i∈Finset.range 275,
   (((((2346:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((6328+2346:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 275,((20360225:ℤ)+(31432:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[a]
 generalize (∑ i∈Finset.range 275,((20360225:ℤ)+(31432:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
def al4:Fin 6->ℤ:= ![0,0,0,45089550837,0,0]
def uie(q H:ℕ)(n:Fin 6->ℤ):ℤ:=
 let T:ℤ:=q*Fx.seed
 ∑ c,n c*((ukW c).1*(T+1)+(ukW c).2.1*H+(ukW c).2.2*q +
  ukY c*(T+(Fx.s:ℤ)*H+1)-al4 c*q +
  ukw c*(T+1)+ukx c*H)
lemma bWs(q H:ℕ)(n:Fin 6->ℕ):
  uxv Fx q H n=uie q H (fun c=>n c):=by
 unfold uxv uie
 apply Finset.sum_congr rfl
 intro c _
 have d:bcA Fx q H c =
   (ukW c).1*(q*Fx.seed+1) +
   (ukW c).2.1*H+(ukW c).2.2*q:=by
  fin_cases c<;>
   norm_num[bcA,ukW,Fx,Do.base,bOm,bhg,aAS,
    nit.1,nit.2,
    niu.1,niu.2,
    niv.1,niv.2,
    niw.1,niw.2,
    nix.1,nix.2,
    niD.1,niD.2,
    niE.1,niE.2,
    niF.1,niF.2]<;>
   ring
 have e:ay7 Fx q H c =
   ukY c*(q*Fx.seed+(Fx.s:ℤ)*H+1)-al4 c*q:=by
  fin_cases c
  ·simp[ay7,al4,ukY,DG.aap,DG.Slice]
  ·simp[ay7,al4,ukY,DG.aap,DG.Slice,Do.base,bhg,aAS]
   exact Fintype.card_eq_zero_iff.mpr ⟨fun a=>Fin.elim0 a.1.1⟩
  ·simp[ay7,al4,ukY,DG.aap,DG.Slice]
  ·change (Fintype.card (DG.aap 2918 2346 878 6328 q
    (q*679776754+2346*H)):ℤ)=3262648*((q:ℤ)*679776754+2346*H+1)-45089550837*q
   have b:=DG.uvV 2918 2346 878 6328 q (q*679776754+2346*H) (by decide) (by decide) (by omega)
   rw[show DG.usd 2918 2346 878 6328=270537305022 by decide] at b
   generalize Fintype.card (DG.aap 2918 2346 878 6328 q (q*679776754+2346*H))=nn at b ⊢
   clear*-b
   zify at b
   norm_num at b ⊢
   linarith only[b]
  ·simp[ay7,al4,ukY,DG.aap,DG.Slice]
  ·simp[ay7,al4,ukY,DG.aap,DG.Slice]
 have f:unv Fx q H c =
   ukw c*(q*Fx.seed+1)+ukx c*H:=by
  fin_cases c
  ·simp[unv,ukw,ukx]
  ·simp[unv,ukw,ukx]
  ·simp[unv,ukw,ukx,usa]
  ·simp[unv,ukw,ukx]
  ·change usa 2346 (6328+2346) (q*679776754) H 275 1 =
    720775*((q:ℤ)*679776754+1)+6865996775*H
   rw[u81,nWu,nWv]
   push_cast;ring
  ·simp[unv,ukw,ukx]
 rw[d,e,f]
 ring
def unW(wf:ℤ)(n:Fin 6->ℤ):ℤ:=
 2*(2040*(GJ:ℤ)+(∑ c,n c*aAS Fx c)+878*n 5+
  0*(0+1048574-wf))-1
def ukX(q H h:ℕ)(a:Profile):ℤ:=
 let W:=unW a.wf a.afE
 let T:ℤ:=q*Fx.seed
 agk uus W T q h a.tau 1 -
  agk uuG (W-a.wf) (T-H) q h a.tau 2 -
  2*uie q H a.afE
def ukQ(q H h:ℕ):ℤ:=
 let T:ℤ:=q*Fx.seed
 2346*(umU uus T q h -
     umU uuG (T-H) q h) -
 2*(umj:ℤ)*(T+(Fx.s:ℤ)*H+1)
def uf6(q H h:ℕ)(a:Profile)(r:ℤ):ℤ:=
 ukX q H h a+ukQ q H h*r
def uxV(a:Profile)(r:ℤ):Prop:=
 let W:=unW a.wf a.afE+2346*r
 1048575*((Fx.J:ℤ)+Fx.s)+a.tau*Fx.s<=W /\
 1048575*((Fx.J:ℤ)+Fx.s-5)+a.tau*(Fx.s-1)<=W-a.wf /\
 ∀ q:ℕ,q=1\/q=2 -> ∀ c:Fin 3,
  0<uf6 q (uiF q c) (uiG q c) a r
lemma bWr(a:Profile)(r B:ℤ)(C:0<=B)(k:a.wf<=5677590)
  (H:0<=a.wf-5242874)(v:0<=a.n0)(w:0<=a.n1)(G:0<=a.n3)
  (y:0<=a.e2)(_hf:0<=a.e1)(E:0<=r)(l:a.e1<=a.n1)
  (A:2097176+16*a.n3+a.e2+4*B<=8*(a.wf-5242874)+12*a.n0+7*a.n1)
  (x:a.tau<=a.wf-5242874)
  (h:a.tau<=r+a.n0+a.n3+a.e2+a.e1+B)
  (n:a.tau<=a.n0+a.n1+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))
  (s:(a.wf-5242874)+2*(a.n0+a.n1)<=537680)
  (p:1000*(a.wf-5242874)+1360*(a.n0+a.n1)<337685001+1053*a.n3)
  (g:110*a.n0+175*a.n1+85*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)<=20971520+690*a.n3/\12*(a.wf-5242874)+20*a.n0+21*(a.n1+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))<=8388608+160*a.n3/\3*(a.wf-5242874)<=3*a.n0+4*(a.n1+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))+4/\3*a.n1+2*a.e2+16*a.n3+3*B<=6825+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))
  (z:a.e2+3*a.n3<=299640):
  uxV a r:=by
 set t:ℤ:=a.wf-5242874
 have e:a.wf=t+5242874:=by dsimp[t];ring
 have b:unW a.wf a.afE =
   9706396591-1756*(a.n0+a.n1)-1206*a.e2+0*(5481914-a.wf+2*a.n3):=by
  unfold unW Profile.afE aAS Fx GJ
  rw[Fin.sum_univ_six]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine⟨?_, ?_, ?_⟩
 ·
  dsimp only
  rw[b]
  change 1048575*((6328:ℤ)+2346)+a.tau*2346<=_
  rcases g with ⟨o,j,f,m⟩;linarith
 ·
  dsimp only
  rw[b,e]
  change 1048575*((6328:ℤ)+2346-5)+a.tau*(2346-1)<=_
  rcases g with ⟨o,j,f,m⟩;linarith
 ·have u:=lN0 t a.n0 a.n1 a.n3 a.e2 a.tau r B v w G y E C
   (by linarith only[e,k]) x (by linarith only[h,l]) (by linarith only[e,n]) g A
  obtain⟨c0,c1,c2,c3,c4,c5⟩:=u
  intro q D c
  rcases D with rfl | rfl<;>fin_cases c
  ·have d:uf6 1 (uiF 1 0) (uiG 1 0) a r =
     -2735495727147334663137+10084619562105609*t+18598471305314842*a.n0+9264332825438002*a.n1-10421758430268764*a.n3+634105927350492*a.e2-1870629534373699*a.tau+1868581417563780*r:=by
    unfold uf6 ukX ukQ umU
     agk uie uiF uiG
    rw[b,e,Fin.sum_univ_six]
    simp only[Profile.afE,al4,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 0) (uiG 1 0) a r
   rw[d];exact c0
  ·have d:uf6 1 (uiF 1 1) (uiG 1 1) a r =
     -2736038115973283883395+10084619013199953*t+18598649560785382*a.n0+9264511588964422*a.n1-10421191212833318*a.n3+633926907961302*a.e2-1870709105752632*a.tau+1866908464736568*r:=by
    unfold uf6 ukX ukQ umU
     agk uie uiF uiG
    rw[b,e,Fin.sum_univ_six]
    simp only[Profile.afE,al4,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 1) (uiG 1 1) a r
   rw[d];exact c1
  ·have d:uf6 1 (uiF 1 2) (uiG 1 2) a r =
     -2736267259523314674280+10084539441821020*t+18598828354503358*a.n0+9264690382682398*a.n1-10421191212833318*a.n3+634049701368978*a.e2-1870549861176020*a.tau+1866669597958452*r:=by
    unfold uf6 ukX ukQ umU
     agk uie uiF uiG
    rw[b,e,Fin.sum_univ_six]
    simp only[Profile.afE,al4,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 2) (uiG 1 2) a r
   rw[d];exact c2
  ·have d:uf6 2 (uiF 2 0) (uiG 2 0) a r =
     -5470991450270630920382+20169239109375930*t+37196942583269916*a.n0+18528665637247476*a.n1-20843516845206282*a.n3+1268211853768076*a.e2-3741259065995540*a.tau+3737162832378048*r:=by
    unfold uf6 ukX ukQ umU
     agk uie uiF uiG
    rw[b,e,Fin.sum_univ_six]
    simp only[Profile.afE,al4,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 0) (uiG 2 0) a r
   rw[d];exact c3
  ·have d:uf6 2 (uiF 2 1) (uiG 2 1) a r =
     -5472076227922529360898+20169238011564618*t+37197299094210996*a.n0+18529023164300316*a.n1-20842382410335390*a.n3+1267853814989696*a.e2-3741418208753406*a.tau+3733816926723624*r:=by
    unfold uf6 ukX ukQ umU
     agk uie uiF uiG
    rw[b,e,Fin.sum_univ_six]
    simp only[Profile.afE,al4,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 1) (uiG 2 1) a r
   rw[d];exact c4
  ·have d:uf6 2 (uiF 2 2) (uiG 2 2) a r =
     -5472534515022590942668+20169078868806752*t+37197656681646948*a.n0+18529380751736268*a.n1-20842382410335390*a.n3+1268099401805048*a.e2-3741099719600182*a.tau+3733339193167392*r:=by
    unfold uf6 ukX ukQ umU
     agk uie uiF uiG
    rw[b,e,Fin.sum_univ_six]
    simp only[Profile.afE,al4,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 2) (uiG 2 2) a r
   rw[d];exact c5
end ProximityPrize.SubmissionBinaryLower.dg1
end
section
namespace ProximityPrize.SubmissionBinaryLower.dg1
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N jF)
open ubi ubw ucq ucZ Sf
open uck ucz ucK ujb LA Sc
open udD (G_val)
open lY lY.kA lY.pX
open ucb ubQ ujV uoj
open LG MX BE sY
open KW (qJ)
open udj (regular three)
open ucg (count ueQ)
open Fl (ji Ec)
open ubx (linePow udz)
open Og (aax)
open uzs
open ueX (GJ)
open BetaKernel.Table.bOl (tax exceptional avd u0L)
open Fa Fe.Gl
open u9Q
open scoped Classical BigOperators
set_option maxHeartbeats 3700000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
attribute [local irreducible] rankKerD tH
section
noncomputable def ulZ {a b:I->K}{q:ℕ}(f:Model a b q):ℕ:=
 (2*(2040*(GJ:ℤ)+(∑ i,(abw Fx f i:ℤ))+
  878*(three f).card+0*(0+1048574-(f.WF:ℤ)))-1).toNat
private lemma k36{a b:I->K}{q:ℕ}(f:Model a b q)(c:f.WF<=5677590):
 (ulZ f:ℤ)=
  2*(2040*(GJ:ℤ)+(∑ i,(abw Fx f i:ℤ))+
  878*(three f).card+0*(0+1048574-(f.WF:ℤ)))-1:=by
 unfold ulZ
 apply Int.toNat_of_nonneg
 have h:0<=∑ i,(abw Fx f i:ℤ):=Finset.sum_nonneg (fun i _=>Int.natCast_nonneg _)
 unfold GJ
 omega
def u3c{b c:I->K}{q:ℕ}(f:Model b c q)
  (d:K[X][X])(a:K[X]):Prop:=
 let S:=Fx.s
 let J:=Fx.J
 let T:=q*Fx.seed
 let H:=mixed q f.F
 let W:=ulZ f+2346*a.natDegree
 let R:= ↥(bhi f)
 let E:= ↥(bcq f)
 (∑ i,Fintype.card (FC (primary Fx f i) S q T)) +
  (∑ i:R,Fintype.card (DG.aap (bcB Fx f i.val) S (abw Fx f i.val) J q (T+S*H))) +
  Fintype.card (ud2 E S (J+S) T H (fun e=>abw Fx f e.val)) +
  Fintype.card (uwS 1173 J S (T+S*H) a.natDegree) +
  Fintype.card (SU wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (TS d)) <
 Fintype.card (SU wY W S q T J d.natDegree (TS d)) +
  (∑ i,Fintype.card (FC (primary Fx f i-f.k i) (S-1) q (T-H))) +
  Fintype.card (ud7 E S (J+S) T H (fun e=>abw Fx f e.val) (fun e=>aOW f e.val))
def u3b{b c:I->K}{q:ℕ}(f:Model b c q)
  (d:K[X][X])(a:K[X]):Prop:=
 ∀ u:afD K wY (ulZ f+2*1173*a.natDegree) Fx.s q (q*Fx.seed),
  (alI (ajt d) (source q (q*Fx.seed) u)).natDegree<=Fx.J ->
  u0J f.F a 1173 Fx.J (q*Fx.seed+Fx.s*mixed q f.F) u=0 ->
  umZ (a^(2*1173))∣resultant f.F (source q (q*Fx.seed) u) 1 Fx.s
private lemma eci(q H h:ℕ)(x:q=1\/q=2)(w:H<=42*q)
  (t:h+5*q<=H)(a:Profile)(r:ℤ)
  (b: ∀ c:Fin 3,0<uf6 q (uiF q c) (uiG q c) a r):
  0<uf6 q H h a r:=by
 have f:0<uf6 q (5*q) 0 a r:=b 0
 have g:0<uf6 q (42*q) 0 a r:=b 1
 have j:0<uf6 q (42*q) (37*q) a r:=b 2
 have d:37*(q:ℤ)*uie q H a.afE =
   (42*(q:ℤ)-H)*uie q (5*q) a.afE +
   ((H:ℤ)-5*q-h)*uie q (42*q) a.afE +
   h*uie q (42*q) a.afE:=by
  unfold uie
  push_cast
  simp only[Finset.mul_sum,<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _;ring
 have u:37*(q:ℤ)*ukX q H h a =
   (42*(q:ℤ)-H)*ukX q (5*q) 0 a +
   ((H:ℤ)-5*q-h)*ukX q (42*q) 0 a +
   h*ukX q (42*q) (37*q) a:=by
  unfold ukX
  push_cast
  have o:=bNd uus q H h (unW a.wf a.afE)
   (q*Fx.seed) a.tau 1 0
  have p:=bNd uuG q H h (unW a.wf a.afE-a.wf)
   (q*Fx.seed) a.tau 2 1
  simp only[zero_mul,sub_zero,one_mul] at o p
  linear_combination o-p-2*d
 have n:37*(q:ℤ)*ukQ q H h =
   (42*(q:ℤ)-H)*ukQ q (5*q) 0 +
   ((H:ℤ)-5*q-h)*ukQ q (42*q) 0 +
   h*ukQ q (42*q) (37*q):=by
  unfold ukQ umU
  push_cast;ring
 have v:37*(q:ℤ)*uf6 q H h a r =
   (42*(q:ℤ)-H)*uf6 q (5*q) 0 a r +
   ((H:ℤ)-5*q-h)*uf6 q (42*q) 0 a r +
   h*uf6 q (42*q) (37*q) a r:=by
  unfold uf6
  linear_combination u+r*n
 have y:0<q:=by omega
 have k:0<=42*(q:ℤ)-H:=by omega
 have l:0<=(H:ℤ)-5*q-h:=by omega
 have m:0<=(h:ℤ):=by omega
 by_contra! s
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) s
 rcases(show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have:=mul_pos e f;have:=mul_nonneg l g.le;have:=mul_nonneg m j.le;omega
 ·have:=mul_nonneg k f.le;have:=mul_pos e g;have:=mul_nonneg m j.le;omega
 ·have:=mul_nonneg k f.le;have:=mul_nonneg l g.le;have:=mul_pos e j;omega
private lemma ecE{a b:I->K}{q:ℕ}(f:Model a b q)
  (cap: ∀ i,f.k i<=3)(d:f.WF<=5677590):
  (ulZ f:ℤ)=unW (f.WF:ℤ) (fun c=>aEQ f c):=by
 have e:(∑ i,(abw Fx f i:ℤ))=∑ c,(aEQ f c:ℤ)*aAS Fx c:=by
  rw[<-cum f (fun c=>(aAS Fx c:ℤ))]
  exact Finset.sum_congr rfl fun i _=>congrArg (fun x:ℕ=>(x:ℤ)) (b9L Fx f i (cap i)).2.1.symm
 rw[k36 f d,e,unW,(cM1 f cap).2.2.2.2.2]
 rfl
lemma bWw{G L:I->K}{q:ℕ}(E:q=1\/q=2)
  (f:Model G L q)(height:mixed q f.F<=42*q)
  {z:K}{P:K[X]}{Az:Finset I}(c:Hz f z P Az)
  (cap: ∀ i,f.k i<=3)(d:K[X][X])(S:IsReduced ((f.F.coeff 1).coeff 4) d)
  (o:K[X])(hi:f.WF<=5677590)(n:uxV (agi c d.natDegree) o.natDegree):
  u3c f d o:=by
 let p:=Fx
 let H:=mixed q f.F
 let h:=TS d
 let tau:=d.natDegree
 let r:=o.natDegree
 let W:=ulZ f+2346*r
 let T:=q*p.seed
 let a:=agi c tau
 have C:(W:ℤ)=unW a.wf a.afE+2346*(r:ℤ):=by
  dsimp only[W]
  push_cast
  rw[<- bNc c cap tau,ecE f cap hi]
  simp only[a,agi,c.weight]
 have U:a.wf=(f.WF:ℤ):=by simp only[a,agi,c.weight]
 have O:a.tau=(tau:ℤ):=rfl
 have u:f.WF<=W/\1048575*(p.J+p.s)+tau*p.s<=W /\
   1048575*(p.J-4+(p.s-1))+tau*(p.s-1)<=W-f.WF:=by
  have N:=n.1
  have M:=n.2.1
  rw[<- C,O] at N
  rw[<- C,U,O] at M
  dsimp only[p,Fx] at N M ⊢
  omega
 obtain⟨wle,N,M⟩:=u
 have v:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d S).2.2
 have e:H<=T/\q*(p.J+p.s)+h*p.s<=T+1 /\
   q*(p.J-4+(p.s-1))+h*(p.s-1)<=T-H+1:=by
  dsimp only[T,p,Fx,H,h] at *
  rcases E with rfl | rfl<;>omega
 obtain⟨hT,ss,cs⟩:=e
 have R:=eci q H h E height v a r (n.2.2 q E)
 have B:=(ufl 1048575 W p.s q T p.J tau h (by decide) N ss).1
 have x:=(ufl 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h (by decide) M cs).2
 have w:ag4 1048575 W p.s q T p.J tau h 1 =
   agk uus W ((q:ℤ)*p.seed) q h tau 1:=by
  change ag4 1048575 W 2346 q (q*679776754) 6328 tau h 1 =
   agk uus W ((q:ℤ)*679776754) q h tau 1
  have Q:((q*679776754:ℕ):ℤ)=(q:ℤ)*679776754:=by push_cast;rfl
  rw[<- Q]
  exact(ufm 1048575 W 2346 q (q*679776754) 6328 tau h 1 (by decide) (by decide)).trans
   (congrArg (fun m=>agk m W (q*679776754:ℕ) q h tau 1) mGk)
 have t:ag4 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h 2 =
   agk uuG ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2:=by
  change ag4 1048575 (W-f.WF) 2345 q (q*679776754-H) 6324 tau h 2 =
   agk uuG ((W:ℤ)-f.WF) ((q:ℤ)*679776754-H) q h tau 2
  have Q:((q*679776754-H:ℕ):ℤ)=(q:ℤ)*679776754-H:=by
   rw[Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw[<- Nat.cast_sub wle,<- Q]
  exact(ufm 1048575 (W-f.WF) 2345 q (q*679776754-H) 6324 tau h 2 (by decide) (by decide)).trans
   (congrArg (fun m=>agk m (W-f.WF:ℕ) (q*679776754-H:ℕ) q h tau 2) lqa)
 rw[w] at B
 rw[t] at x
 have l: ∀ i:I,primary p f i<=11000:=by
  intro i;have wa:=cap i;unfold uoj.primary abw;dsimp only[p,Fx,Do.base];interval_cases e0:f.k i<;>split_ifs<;>decide
 have D:=dsw p f cap H hT (by decide)
  (fun i=>by have:=l i;dsimp only[p,Fx] at *;rcases E with rfl | rfl<;>omega)
  (fun i=>by have:=l i;have:=Nat.sub_le (primary p f i) (f.k i);dsimp only[p,Fx] at *;rcases E with rfl | rfl<;>omega)
 have V:uxv p q H (aEQ f)<=uie q H a.afE:=
  le_of_eq ((bWs q H (aEQ f)).trans
   (congrArg (uie q H) (bNc c cap tau)))
 have g:=le_trans D V
 let b:=Fintype.card (uwS 1173 p.J p.s (T+p.s*H) r)
 have y:(b:ℤ)=(umj:ℤ)*((q:ℤ)*p.seed+(p.s:ℤ)*H+1)*r:=by
  dsimp only[b,T,p]
  rw[dsf,bWt]
  push_cast;rfl
 have A:agk uus W ((q:ℤ)*p.seed) q h tau 1 -
   agk uuG ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*uie q H a.afE-2*(b:ℤ)=uf6 q H h a r:=by
  unfold uf6 ukX ukQ umU agk
  rw[C,<- U,<- O,y]
  ring
 have j:0 < agk uus W ((q:ℤ)*p.seed) q h tau 1 -
   agk uuG ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*uie q H a.afE-2*(b:ℤ):=A.symm ▸ R
 dsimp only[u3c]
 rw[uf2 wY (ulZ f+2346*o.natDegree-f.WF) (Fx.s-1) q
   (q*Fx.seed-mixed q f.F) (Fx.J-4) d.natDegree (TS d) (by decide:1<wY),
  uf2 wY (ulZ f+2346*o.natDegree) Fx.s q
   (q*Fx.seed) Fx.J d.natDegree (TS d) (by decide:1<wY)]
 dsimp only[p,T,H,h,tau,r,W,b,Fx] at B x g j ⊢
 dsimp only[wY]
 apply Int.ofNat_lt.mp
 simp only[Nat.cast_add]
 linarith only[B,x,g,j]
end
section
def u3a(b c:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K))(E:Finset K),Q≠0/\Q.natDegree<=15712 /\
  E.card<=2097152*(42*q)+1000000000*q /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=679875286*q) /\
  tG Q wY<=16718054315 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(tG Q wY:ℤ) -
   (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow b c q i):ℤ)) +
   2*(2040:ℤ)*((Az z).card-(GJ:ℤ))<=272155999)
private lemma nRK(wf n0 n1 v E B:ℤ)(f:0<=n0)(g:0<=n1)(l:0<=v)(j:0<=E)(h:0<=B)
  (k:2097176+16*v+E+4*B<=8*(wf-5242874)+12*n0+7*n1)
  (a:110*n0+175*n1+85*(8*(wf-5242874)+12*n0+7*n1-2097176)<=20971520+690*v/\12*(wf-5242874)+20*n0+21*(n1+(8*(wf-5242874)+12*n0+7*n1-2097176))<=8388608+160*v/\3*(wf-5242874)<=3*n0+4*(n1+(8*(wf-5242874)+12*n0+7*n1-2097176))+4/\3*n1+2*E+16*v+3*B<=6825+(8*(wf-5242874)+12*n0+7*n1-2097176)):
  wf<=5557450/\v<=26215/\E<=128000:=by
 rcases a with ⟨e,c,b,d⟩;refine⟨?_,?_,?_⟩<;>linarith
private lemma nTC(w j f e wf c a b g:ℤ)
  (k:w+1756*j <=
    2*(2040*(GJ:ℤ)+878*j+275*e+878*f)-1+2346*(wf-1048574)+0)
  (h:(2*2040)*c+2*878*f+2346*b<=a)
  (d:g=wf-1048574-b)
  (m:g<=86000)(l:e<=128000):
  w-a+2*2040*(c-(GJ:ℤ))<=272155999:=by
 linarith only[k,h,d,m,l]
private lemma ecp(a r u e:ℕ)
  (z:a=Fx.b*r+Fx.u*u+Fx.v*e):a=878*r+275*e:=by
 dsimp only[Fx] at z
 simpa only[Nat.zero_mul,Nat.add_zero] using z
lemma bWu{m n:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model m n q)(G:5242874<=f.WF)(C:f.WF<=5677590)
  (height:mixed q f.F<=42*q)(c: ∀ i,f.k i<=3)
  (ws:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=537680)
  (wf:ujF.aJI f)
  (wg:Ef.tM f+3*(three f).card<=299640)
  (wO:(three f).card<=99880)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (u: ∀ t∈S,Nonempty (Hz f t (P t) (Az t)))
  (o: ∀ t∈S,GJ<=(Az t).card)
  (wh:∀ t∈S,(0:ℤ)*0<=(0:ℤ)*G_val f.WF f.k (Az t))
  (wC: ∀ t∈S,G_val f.WF f.k (Az t)<86001)
  {z:K}(d:Hz f z (P z) (Az z))
  (s:pX d.D)(wL:d.D.gj 1=0)(wr:(f.F.coeff 1).coeff 2=0)
  (R T:FractionRing K[X])
  (O:(d.D.f1.map ji).eval (Ec s)/ji (d.D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (V: ∀ outside:Finset (AlgebraicClosure K),
   (∀ x∈outside,(∀ i:I,Hv.ι (BinaryIRSProfile.domain i)≠x) /\
    ((d.D.gj 2).map Hv.ι).eval x=0/\((d.D.gj 0).map Hv.ι).eval x=0) ->
   110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)<=20971520+690*(d.D.n3:ℤ)/\12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))<=8388608+160*(d.D.n3:ℤ)/\3*((d.D.W_F:ℤ)-5242874)<=3*(d.D.n0:ℤ)+4*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))+4/\3*(d.D.n1:ℤ)+2*((Ef.HV d.D):ℤ)+16*(d.D.n3:ℤ)+3*(outside.card:ℤ)<=6825+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))
  (wN:((d.D.gj 2).natDegree:ℤ)<=(d.D.n0:ℤ)+(d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))
  (p:K[X][X])(wz:IsReduced ((f.F.coeff 1).coeff 4) p)(l:tax d.D=p.natDegree)
  (e:K[X])(pn:e≠0)(wv: ∀ i:I,e.eval (BinaryIRSProfile.domain i)≠0)
  (U:u9X d.D e.natDegree)
  (H:Finset K)(v:H.card<=1000000000*q)
  (wu: ∀ t∈S,t ∉ H->IsCoprime e (((ubu f.F t).coeff 1).eval (P t)))
  (r:u3b f p e):
  u3a m n q S P Az:=by
 have ww: ∀ i,d.D.k i<=3:=fun i=>d.orders.symm ▸ c i
 obtain⟨c0,c1,_,c3⟩:=ueQ d c
 have w:Ef.tM f=exceptional d.D:=Ef.uss d
 have W:(three f).card=count f.k 3:=rfl
 have y:(d.D.W_F-5242874)+2*(d.D.n0+d.D.n1)<=537680:=by
  rw[d.weight,c0,c1];exact ws
 have wa:exceptional d.D+3*d.D.n3<=299640:=by
  rw[<- w,c3,<- W];exact wg
 obtain⟨B,_,countB,common⟩:=U
 have hZ:=uqc.cNd s wL ww R T O B common
 have wP:5242874<=d.D.W_F:=by rw[d.weight];exact G
 have we:tax d.D<=e.natDegree+d.D.n0+avd d.D+exceptional d.D+d.D.n3+B.card:=countB
 have L:(d.D.gj 2).natDegree<=d.D.W_F-5242874:=by
  have h:=d.D.uh3 2
  have wI:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
  rw[wI] at h
  have wy:d.D.W_F+1-5242875=d.D.W_F-5242874:=Nat.succ_sub_succ d.D.W_F 5242874
  exact wy ▸ h
 have wb:(denominator (d.D.gj 2)).natDegree<=(d.D.gj 2).natDegree:=by
  obtain⟨g,gn,_,fact⟩:=VE.u6m (d.D.gj 2) d.D.GV
  have wE:denominator (d.D.gj 2)≠0:=fun h=>d.D.GV (by simpa [h] using fact.symm)
  have hd:=congrArg Polynomial.natDegree fact
  rw[Polynomial.natDegree_mul gn wE] at hd
  omega
 have wK:tax d.D<=d.D.W_F-5242874:=wb.trans L
 have wp:uxV (agi d p.natDegree) e.natDegree:=by
  apply bWr (agi d p.natDegree) e.natDegree B.card
  ·exact Int.natCast_nonneg _
  ·simp only[agi,d.weight];omega
  ·simp only[agi];rw[d.weight];omega
  ·simp only[agi];exact Int.natCast_nonneg _
  ·simp only[agi];exact Int.natCast_nonneg _
  ·simp only[agi];exact Int.natCast_nonneg _
  ·simp only[agi];exact Int.natCast_nonneg _
  ·simp only[agi];exact Int.natCast_nonneg _
  ·exact Int.natCast_nonneg _
  ·simp only[agi];exact_mod_cast u0L d.D
  ·simp only[agi];omega
  ·simp only[agi,<- l];rw[d.weight] at wK ⊢;omega
  ·simp only[agi,<- l];unfold exceptional avd at we;omega
  ·simp only[agi,<- l];have wD:(tax d.D:ℤ)<=((d.D.gj 2).natDegree:ℤ):=Int.ofNat_le.mpr wb;omega
  ·simp only[agi]
   have hw:5242874<=d.D.W_F:=by rw[d.weight];exact G
   have h1:((d.D.W_F-5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)<=537680:=by
    exact_mod_cast y
   rwa [Nat.cast_sub hw] at h1
  ·unfold ujF.aJI at wf
   simp only[agi,d.weight,c0,c1]
   omega
  ·exact V B common
  ·simp only[agi];unfold exceptional at wa;exact_mod_cast wa
 have wq:=bWw hq f height d c p wz e C wp
 have hH:mixed q f.F<=q*Fx.seed:=
  height.trans (by simpa only[Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide:42<=Fx.seed))
 have wJ:wY-1<=f.WF:=(by decide:wY-1<=5242874).trans G
 obtain⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩:=
  dss Fx rfl (by decide) (by decide) (ulZ f) 1173
   f wr p wz hH wJ e pn wv r
   (by rw[show 2*1173=2346 by decide];exact wq)
 have wM:Q.natDegree<=15712:=qd.trans (by decide:Fx.J+4*Fx.s<=15712)
 let E:=Eold∪H
 have wk:E.card<=2097152*(42*q)+1000000000*q:=
  (Finset.card_union_le Eold H).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) v)
 have wm: ∀ j a,((Q.coeff j).coeff a).natDegree<=679875286*q:=by
  intro j a
  have h2:q*Fx.seed+Fx.s*mixed q f.F<=679875286*q:=by
   change q*679776754+2346*mixed q f.F<=679875286*q;omega
  exact(seed j a).trans h2
 have M:(ex2 f).card=Ef.tM f:=by
  have wA:ujU d.D=ex2 f:=(cM9 d).2
  rw[<- wA,urY]
  exact(Ef.uss d).symm
 have wG:(∑ i,abw Fx f i)=878*(regular f).card+275*(ex2 f).card:=by
  exact ecp _ _ _ _ (dsr Fx rfl f c)
 have wo:Fx.base=2040:=by decide
 have wH:wY-1=1048574:=by decide
 have N:(f.WF:ℤ)<=5557450/\((three f).card:ℤ)<=26215/\((ex2 f).card:ℤ)<=128000:=by
  have hb:=nRK d.D.W_F d.D.n0 d.D.n1 d.D.n3 (Ef.HV d.D) B.card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by unfold exceptional avd at we;omega) (V B common)
  rw[d.weight] at hb
  have wj:(ex2 f).card=Ef.HV d.D:=by rw[M];exact w
  rw[wj,W,<-c3];exact hb
 have wd:(tG Q wY:ℤ)+1756*((regular f).card:ℤ) <=
    2*(2040*(GJ:ℤ)+878*((regular f).card:ℤ)+275*((ex2 f).card:ℤ)+
       878*((three f).card:ℤ))-1+2346*((f.WF:ℤ)-1048574)+0:=by
  have wF:1048574<=f.WF:=by omega
  rw[wH] at wt
  have hs:=Int.ofNat_le.mpr wt
  push_cast [Nat.cast_sub wF] at hs
  rw[k36 f C,<-Nat.cast_sum,wG] at hs
  push_cast at hs
  linarith only[hs]
 have wn:tG Q wY<=16718054315:=by
  unfold GJ at wd
  omega
 have wl: ∀ t∈S,t ∉ E->BCHKSSubstitutionVanish.triEval Q t (P t)=0:=by
  intro t ht he
  obtain⟨b⟩:=u t ht
  have pd:(P t).natDegree<=wY:=b.message ▸ b.D.hPdeg
  have eq:evalContact (ubu f.F t) (P t)=0:=by
   rw[<- b.message,<- b.aed]
   unfold lY.kA.F
   exact b.D.hFvan
  have wB (i:I):i∈Az t↔(P t).eval (BinaryIRSProfile.domain i)=(linePow m n q i).eval t:=by
   rw[udz,<- b.fitSet,b.fullFits,b.message,b.received]
  exact capture t (fun h=>he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq wB
   (wu t ht (fun h=>he (Finset.mem_union_right _ h))) (l0Z Fx rfl b c
     (o t ht) 0 (ulZ f) (wh t ht) (k36 f C))
 have wx: ∀ t∈S,(tG Q wY:ℤ) -
   (∑ i∈Az t,(Da Q (BinaryIRSProfile.domain i) (linePow m n q i):ℤ)) +
   2*(2040:ℤ)*((Az t).card-(GJ:ℤ))<=272155999:=by
  intro t ht
  obtain⟨b⟩:=u t ht
  have hg:G_val f.WF f.k (Az t)<=86000:=by have:=wC t ht;omega
  have A:=uld.uz9 b c
  have wc:=dsA Fx rfl rfl b c
   (fun i=>Da Q (BinaryIRSProfile.domain i) (linePow m n q i)) ord
  have wi:((ex2 f).card:ℤ)<=128000:=N.2.2
  change (2*(2040:ℤ))*((Az t).card:ℤ)+2*(878:ℤ)*((three f).card:ℤ) +
   (2346:ℤ)*_<=_ at wc
  exact nTC _ _ _ _ _ _ _ _ _ wd wc A hg wi
 exact⟨Q,E,qn,wM,wk,wm,wn,wl,wx⟩
lemma bWv{p r:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model p r q)(wh:5242874<=f.WF)(wg:f.WF<=5677590)
  (height:mixed q f.F<=42*q)
  (C:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=537680)
  (v:ujF.aJI f)
  (w:Ef.tM f+3*(three f).card<=299640)
  (wf:(three f).card<=99880)
  (Q:ujF.aUK f)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (e: ∀ t∈S,Nonempty (Hz f t (P t) (Az t)))
  (b: ∀ t∈S,GJ<=(Az t).card)
  (U:Finset K)(G:U⊆S)
  (y:∀ t∈U,(0:ℤ)*0<=(0:ℤ)*G_val f.WF f.k (Az t))
  (wj: ∀ t∈U,G_val f.WF f.k (Az t)<86001)
  {z:K}(hz:z∈S)(d:Hz f z (P z) (Az z))(wb:ami d)
  (s:pX d.D)(B:d.D.gj 1=0)(h:bl6 f z)
  (R T:FractionRing K[X])
  (m:(d.D.f1.map ji).eval (Ec s)/ji (d.D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (N: ∀ outside:Finset (AlgebraicClosure K),
   (∀ x∈outside,(∀ i:I,Hv.ι (BinaryIRSProfile.domain i)≠x) /\
    ((d.D.gj 2).map Hv.ι).eval x=0/\((d.D.gj 0).map Hv.ι).eval x=0) ->
   110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)<=20971520+690*(d.D.n3:ℤ)/\12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))<=8388608+160*(d.D.n3:ℤ)/\3*((d.D.W_F:ℤ)-5242874)<=3*(d.D.n0:ℤ)+4*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))+4/\3*(d.D.n1:ℤ)+2*((Ef.HV d.D):ℤ)+16*(d.D.n3:ℤ)+3*(outside.card:ℤ)<=6825+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))
  (V:((d.D.gj 2).natDegree:ℤ)<=(d.D.n0:ℤ)+(d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))
  (g:K[X][X])(E:IsReduced ((f.F.coeff 1).coeff 4) g)(n:tax d.D=g.natDegree)
  (wk:1000000<S.card):
  u3a p r q U P Az:=by
 let use(t:K)(A:t∈S):Hz f t (P t) (Az t):=
  if eq:t=z then eq ▸ d else (e t A).some
 have a:use z hz=d:=by simp[use]
 have wc:ami (use z hz):=a.symm ▸ wb
 have we:(use z hz).D.gj 1=0:=a.symm ▸ B
 obtain⟨z₁,h₁,sep⟩:=Finset.exists_mem_ne (s:=S) (by omega) z
 have wi:2*(f.WF-5242874)<S.card:=by omega
 have wd:mixed q f.F+(f.WF-5242874)/3<S.card:=by rcases hq with rfl | rfl<;>omega
 obtain⟨rho,mon,degree,simple,countSup,points⟩:=
  dsy hq S P Az use hz h₁ sep.symm wc Q h we wi wd g E
 rw[a] at degree countSup points
 have c:=d.caQ h B
 obtain⟨jR,MS,units⟩:=dsz S P Az use z d c rho mon
  (fun x hx=>⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
 have o:=d.D.uh3 2
 change (d.D.gj 2).natDegree<=d.D.W_F+1-5242875 at o
 rw[d.weight] at o
 have dr:rho.natDegree<=434716:=by omega
 have cm:rho.natDegree*mixed q f.F<=434716*(42*q):=Nat.mul_le_mul dr height
 have j:434716*(42*q)<=1000000000*q:=by
  rw[<- Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide)
 have M: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0:=by
  intro i L
  have l:(rho.map (algebraMap K (AlgebraicClosure K))).eval
    (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i))=0:=by
   rw[eval_map_apply,L,map_zero]
  exact(points _ l).1 i rfl
 have W:u3b f g rho:=by
  intro u O H
  exact dsx f g E c
   (ulZ f+2*1173*rho.natDegree) Fx.s (q*Fx.seed) Fx.J 1173
   rho mon simple (fun x hx=>(points x hx).2.2) u O H
 have wa: ∀ i,f.k i<=3:=fun i=>d.orders ▸ wb.orderCap i
 exact bWu hq f wh wg height wa C v w wf U P Az
  (fun t A=>e t (G A)) (fun t A=>b t (G A)) y wj d s B c R T m N V g E n rho mon.ne_zero M
  countSup jR (MS.trans (cm.trans j)) (fun t A=>units t (G A)) W
end
end ProximityPrize.SubmissionBinaryLower.dg1
end
end UnitGroupOfZ45BigExteriorMoments6430
section UnitGateShort41
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz LA Sf
open KW MX LG
open BE (jS)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (linePow udz)
open Og (aax)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
private lemma uvr{R:Type} [Fintype R](m s b J T:ℕ)
  (e:2*m<=J+s)(d:b<=m)(n:ℕ)(g:R->ℕ)
  (a:Fintype.card R=n)(c: ∀j,g j=m):
  (∑j,Fintype.card (DG.acV (g j) s b J T)) =
  n*(MY m s b J*(T+1)):=by
 simp only[c,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,a,
  DG.aUG m s b J T e d]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD tH
namespace hCU
private lemma uow:
  oN 1048575 3665 23969 3666 =
   ![6721611,16423136210,0,17220881839832645,47340204177699941105,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma u2C:
  oN 1048575 3665 23969 23968 =
   ![81138592,1044605359272,0,1095346920036553320,17623473271695349270860,0,0,0]:=by
 apply Iq 1048575 3665 23969 3666 10151 0 3665 0 3666 0 0 (by decide) _ _ uow
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uox:
  oN 1048575 3665 23969 23969 =
   ![81142257,1044693201992,0,1095439029709963040,17625680956347633439820,0,0,0]:=by
 rw[show (23969:ℕ)=23968+1 by decide,Xp,u2C]
 decide+kernel
private lemma uoy:
  ae3 1048575 3665 23969 =
   (81142257,1044693201992,1095439029709963040,17625680956347633439820):=by
 rw[uj1,uox];rfl
private lemma uot:
  oN 1048575 3664 23964 3665 =
   ![6717945,16409700320,0,17206793308193840,47288569709243720780,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma u2B:
  oN 1048575 3664 23964 23963 =
   ![81099966,1043885752478,0,1094592358450499186,17607644079902323371608,0,0,0]:=by
 apply Iq 1048575 3664 23964 3665 10149 0 3664 0 3665 0 0 (by decide) _ _ uot
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uou:
  oN 1048575 3664 23964 23964 =
   ![81103630,1043973552910,0,1094684423781772970,17609850241435637057600,0,0,0]:=by
 rw[show (23964:ℕ)=23963+1 by decide,Xp,u2B]
 decide+kernel
private lemma uov:
  ae3 1048575 3664 23964 =
   (81103630,1043973552910,1094684423781772970,17609850241435637057600):=by
 rw[uj1,uou];rfl
private lemma uuX:
  rankKerD 8110 3665=194839675965/\tH 8110 3665=1311048520903500:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuW:
  rankKerD 8110 3664=194796904625/\tH 8110 3664=1310684685229210:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuT:
  rankKerD 8109 3664=194744180715/\tH 8109 3664=1310202694232220:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuS:
  rankKerD 8493 3665=215576834476/\tH 8493 3665=1504582817226833:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuR:
  rankKerD 8491 3664=215418052994/\tH 8491 3664=1503109120591660:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuQ:
  rankKerD 8108 3664=194691464134/\tH 8108 3664=1309720822096952:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuV:
  rankKerD 10136 3665=316736870236/\tH 10136 3665=2552312015218180:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuU:
  rankKerD 10133 3664=316461860359/\tH 10133 3664=2549351278744652:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
noncomputable def ufJ {a b:I->K}{q:ℕ}(f:Model a b q):ℕ:=
 16220*GJ+766*(regular f).card+0*234963+4052*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def tY {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 if f.k i=0 then 8110
 else if f.k i=1 then 8110
 else if f.k i=2 then (if i∈regular f then 8493 else 8110)
 else 10136
noncomputable def ufg {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 if i∈regular f then 383 else 0
def Ka(q T H m k:ℕ):ℤ:=
 (rankKerD m 3665:ℤ)*(T+1)-q*tH m 3665 -
  ((rankKerD (m-k) 3664:ℤ)*((T:ℤ)-H+1)-q*tH (m-k) 3664)
def uhE(q T H:ℕ)(n₀ n₁ n₃ a b:ℕ):ℤ:=
 (n₀:ℤ)*Ka q T H 8110 0 +
 (n₁:ℤ)*Ka q T H 8110 1 +
 (b:ℤ)*Ka q T H 8110 2 +
 (a:ℤ)*Ka q T H 8493 2 +
 (n₃:ℤ)*Ka q T H 10136 3
def RF(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b:ℕ):ℤ:=
 let T:=531693489*q
 ((W+1)*(((T:ℤ)+1)*81142257-q*1044693201992) -
  (((T:ℤ)+1)*1095439029709963040-q*17625680956347633439820)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*81103630-q*1043973552910) -
  (((T:ℤ)-H+1)*1094684423781772970-q*17609850241435637057600)) -
 2*(uhE q T H n₀ n₁ n₃ a b +
  (a:ℤ)*(MY 8493 3665 383 23968:ℤ)*((T:ℤ)+3665*H+1))
def ug6(q:ℕ)(b:Bool)(t n₀ n₁ n₃ a:ℤ):ℤ:=
 if q=1 then
  if b=false then
   -13833012918319027184242+43121228112815790*t+112122376823482226*n₀+56057421376784406*n₁-51615922469339862*n₃+259255539562*a
  else
   -13832637368478643750834+43121224706463330*t+112122800285452262*n₀+56057849267562882*n₁-51611916323483562*n₃+691574510842*a
 else
  if b=false then
   -27666025810624643041520+86242456144527950*t+224244753436083470*n₀+112114842648135650*n₁-103231844841600236*n₃+518511079124*a
  else
   -27665274710943876174704+86242449331823030*t+224245600360023542*n₀+112115698429692602*n₁-103223832549887636*n₃+1383149021684*a
lemma unk(q:ℕ)(f:q=1\/q=2)(a:Bool)
  (t:ℤ)(n₀ n₁ n₃ b c:ℕ)(d:n₀+n₁+n₃+b+c=2097152):
  RF q (16220*GJ-1+766*(b:ℤ)+0*(234963-t)+4052*(n₃:ℤ))
   (t+5242874) ((if a then 42 else 0)*q) n₀ n₁ n₃ b c =
  ug6 q a t n₀ n₁ n₃ c:=by
 have e:(b:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-c:=by omega
 rcases f with rfl | rfl<;>cases a<;>
  norm_num[RF,ug6,uhE,Ka,MY,GJ,
   uuX.1,uuX.2,uuW.1,uuW.2,
   uuT.1,uuT.2,
   uuS.1,uuS.2,uuR.1,uuR.2,
   uuQ.1,uuQ.2,
   uuV.1,uuV.2,uuU.1,uuU.2,e]<;>
  ring
private lemma usC(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ b c:ℕ)
  (k:0<q)(j:H<=42*q)
  (p0:0<RF q W WF 0 n₀ n₁ n₃ b c)
  (p1:0<RF q W WF (42*q) n₀ n₁ n₃ b c):
  0<RF q W WF H n₀ n₁ n₃ b c:=by
 have g:(42*(q:ℤ))*RF q W WF H n₀ n₁ n₃ b c =
   ((42*(q:ℤ))-H)*RF q W WF 0 n₀ n₁ n₃ b c +
   (H:ℤ)*RF q W WF (42*q) n₀ n₁ n₃ b c:=by
  unfold RF uhE Ka
  push_cast;ring
 by_contra! d
 have h:42*(q:ℤ)*RF q W WF H n₀ n₁ n₃ b c<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) d
 have e:0<=(H:ℤ):=Int.natCast_nonneg H
 have f:0<=42*(q:ℤ)-H:=by omega
 rcases(show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg f p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg e p1.le;omega
def ulO(q:ℕ)(t n₀ n₁ n₃ a:ℤ):Prop:=
 0<ug6 q false t n₀ n₁ n₃ a /\
 0<ug6 q true t n₀ n₁ n₃ a
lemma usD(q:ℕ)(f:q=1\/q=2)
  (t n₀ n₁ n₃ b:ℕ)(h3:n₃<=t)(g:n₃<=99880)(a: ¬ulO q t n₀ n₁ n₃ b):
  1000*t+1300*(2*n₀+n₁)<=320796000+1197*n₃:=by
 have c:1000*t+1300*(2*n₀+n₁)<=320796000+1197*n₃:=by
  unfold ulO at a
  push Not at a
  by_cases e:0<ug6 q false t n₀ n₁ n₃ b
  ·have d:=a e
   rcases f with rfl | rfl<;>unfold ug6 at d<;>omega
  ·have d:ug6 q false t n₀ n₁ n₃ b<=0:=le_of_not_gt e
   rcases f with rfl | rfl<;>unfold ug6 at d<;>omega
 exact c
def uj2(b c:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K))(E:Finset K),Q≠0/\Q.natDegree<=38628 /\
  E.card<=2097152*(42*q) /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=531847419*q) /\
  tG Q wY<=41317606019 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(tG Q wY:ℤ) -
   (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow b c q i):ℤ)) +
   2*(8110:ℤ)*((Az z).card-(GJ:ℤ))<=352206500)
private lemma un8(W q T:ℕ)(h:1048575*23968<=W)(r:q*23968<=T+1):
  (aay 1048575 W 3665 q T 23968 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*81142257-q*1044693201992) -
    (((T:ℤ)+1)*1095439029709963040-q*17625680956347633439820):=by
 have a:=ulF 1048575 W 3665 q T 23968 1 (by decide) (by decide) h r
 dsimp only at a
 rw[uoy] at a
 dsimp only at a
 zify at a
 linear_combination a
private lemma un5(W WF q T H:ℕ)(c:WF<=W)(b:H<=T)
  (h:1048575*23963<=W-WF)(r:q*23963<=T-H+1):
  (aay 1048575 (W-WF) 3664 q (T-H) 23963 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*81103630-q*1043973552910) -
    (((T:ℤ)-H+1)*1094684423781772970-q*17609850241435637057600):=by
 have a:=ulF 1048575 (W-WF) 3664 q (T-H) 23963 2 (by decide) (by decide) h r
 dsimp only at a
 rw[uov] at a
 dsimp only at a
 zify [c,b] at a
 linear_combination a
private lemma usG
  {p:Type} [Field p] [CharP p 2]
  {o R':Type*} [Fintype o] [DecidableEq o] [Fintype R']
  {w W WF s q T H J:ℕ}(hw:1<w)(hs:1<=s)(hH:H<=T)
  (x:o ↪ p)(y:o->p[X])(hy: ∀ i,(y i).natDegree<=q)
  (k m b:o->ℕ)(d:R'->o)(M:R'→ℕ)
  (R₀:Finset o)(extra:ℕ)
  (D: ∀ i∈R₀,∃ r,d r=i/\M r=extra)
  (marks: ∀ i,b i≠0 -> ∃ r,d r=i/\M r=b i)
  (O:KerDIdx w WF 1->p[X])(F:ContactPoly (Polynomial p))
  (R:F = ∑ e,cC (O e)*ucS e.1)(height:mixed q F<=H)
  (C:Irreducible F)(h:F.natDegree=1)(S:contactDeriv F=0)
  (g:wdeg w F<=WF)(wd:w-1<=WF)
  (G:Irreducible (adY F))(L:totalDegree F=5)
  (c:(F.coeff 1).natDegree=4)(B: ∀ j,(F.coeff j).natDegree<=5)
  (V: ∀ i,twOrdGE (localized (x i) (y i) O) (k i))
  (f: ∀ i,∃ a b,a+b=k i/\acO (localized (x i) (y i) O) a b≠0)
  (U: ∀ r,k (d r)=2)(wa: ∀ r,GU (F.coeff 1) (x (d r))≠0)
  (l:(∑ i,Fintype.card (FC (m i) s q T)) +
    (∑ r,Fintype.card (DG.acV (m (d r)) s (M r) J (T+s*H))) +
    Fintype.card (Tg w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (Tg w W s q T J) +
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial p))(E:Finset p),Q≠0/\Q.natDegree<=J+4*s /\
   E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q w+2*extra*R₀.card<=W+s*(WF-(w-1)) /\
   (∀ i,UL (m i) (k i) s<=Da Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) /\
   ∀ z ∉ E,∀ (P:p[X])(Az:Finset o),P.natDegree<=w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈Az then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let N:=W/(w-1)
 have A:Fintype.card (akd Empty s N T H Empty.elim)=0:=by
  simp only[akd,Fintype.card_sigma,Fintype.sum_empty]
 have t:Fintype.card (alu Empty s N T H Empty.elim Empty.elim)=0:=by
  simp only[alu,Fintype.card_sigma,Fintype.sum_empty]
 have wc:
   (∑ i,Fintype.card (FC (m i) s q T)) +
    (∑ r,Fintype.card (DG.acV (m (d r)) s (M r) J (T+s*H))) +
    Fintype.card (akd Empty s N T H Empty.elim) +
    Fintype.card (Tg w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (Tg w W s q T J) +
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H))) +
    Fintype.card (alu Empty s N T H Empty.elim Empty.elim):=by
  rw[A,t,add_zero,add_zero]
  exact l
 obtain⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl N) x y hy k m d
  (Empty.elim:Empty->o) M Empty.elim O F R height C h S G L B V f
  Empty.elim Empty.elim Empty.elim (fun x=>x.elim) (fun x=>x.elim)
  (fun x=>x.elim) (fun x=>x.elim) wc
 have wb:=udj.uq4 F (source q T u) s J (B 0) c.le td
 exact urR hw hs x y d (Empty.elim:Empty->o)
  R₀ extra k m b M Empty.elim Empty.elim D (fun i hi=>Or.inl (marks i hi))
  O F R height C h S g wd c V U wa
  u v n wb pr re Empty.elim (fun x=>x.elim) (fun x=>x.elim)
private lemma un7{o p:I->K}{q:ℕ}
  (f:Model o p q)(T H:ℕ)(g: ∀ i,f.k i<=3):
  let e:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
  (∑ i:I,Ka q T H (tY f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card e.card:=by
 dsimp only
 let l:=Finset.univ.filter fun i:I=>f.k i=0
 let m:=Finset.univ.filter fun i:I=>f.k i=1
 let b:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let c:=regular f
 let n:=Finset.univ.filter fun i:I=>f.k i=3
 have d: ∀ i:I,
   Ka q T H (tY f i) (f.k i) =
   (if i∈l then Ka q T H 8110 0 else 0) +
   (if i∈m then Ka q T H 8110 1 else 0) +
   (if i∈b then Ka q T H 8110 2 else 0) +
   (if i∈c then Ka q T H 8493 2 else 0) +
   (if i∈n then Ka q T H 10136 3 else 0):=by
  intro i
  have r:=g i
  have a (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have j:=a (by decide);simp[l,m,b,c,n,hki,j,tY]
  ·have j:=a (by decide);simp[l,m,b,c,n,hki,j,tY]
  ·by_cases hr:i∈regular f<;>simp[l,m,b,c,n,hki,hr,tY]
  ·have j:=a (by decide);simp[l,m,b,c,n,hki,j,tY]
 simp only[d,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private lemma un6{t u:I->K}{q:ℕ}(f:Model t u q)
  (d: ∀ i,f.k i<=3)(y:5242874<=f.WF)(x:f.WF<=5677590)
  (Az:Finset I)(n:GJ<=Az.card)(b:three f⊆Az)
  (c:0<=G_val f.WF f.k Az):
  ufJ f < ∑ i:I,if i∈Az then 2*tY f i else 2*ufg f i:=by
 have l (i:I):
   ((if i∈Az then 2*tY f i else 2*ufg f i:ℕ):ℤ) =
    (if i∈regular f then (766:ℤ) else 0) +
    (if i∈three f then (4052:ℤ) else 0) +
    (if i∈Az then (16220:ℤ)+(if f.k i=0 then 0 else 0)+(if f.k i=1 then 0 else 0) else 0):=by
  have C:=d i
  have a (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases m:i∈Az
  ·interval_cases hki:f.k i
   ·have s:=a (by decide);simp[m,s,three,hki,tY]
   ·have s:=a (by decide);simp[m,s,three,hki,tY]
   ·by_cases hr:i∈regular f<;>simp[m,hr,three,hki,tY]
   ·have s:=a (by decide);simp[m,s,three,hki,tY]
  ·have E:i ∉ three f:=fun z=>m (b z)
   by_cases hr:i∈regular f<;>simp[m,hr,E,ufg]
 have p:((∑ i:I,if i∈Az then 2*tY f i else 2*ufg f i:ℕ):ℤ) =
   766*((regular f).card:ℤ)+4052*((three f).card:ℤ)+16220*(Az.card:ℤ) +
   0*((Az.filter fun i=>f.k i=0).card:ℤ) +
   0*((Az.filter fun i=>f.k i=1).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[l,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 have o:(Az.filter fun i=>3<=f.k i).card=(three f).card:=by
  have v:(Az.filter fun i=>3<=f.k i)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   have C:=d i
   constructor
   ·intro h;omega
   ·intro h;exact⟨b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
  rw[v]
 have g:(Az.filter fun i=>f.k i=0).card+(Az.filter fun i=>f.k i=1).card +
   (Az.filter fun i=>f.k i=2).card+(Az.filter fun i=>3<=f.k i).card=Az.card:=by
  have D: ∀ i∈Az,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=2 then 1 else 0)+(if 3<=f.k i then 1 else 0)=1:=by
   intro i _;have:=d i;interval_cases f.k i<;>decide
  have w:=Finset.sum_congr (s₁:=Az) rfl D
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at w
  exact w
 have A:G_val f.WF f.k Az =
   (f.WF:ℤ)-1048574+((Az.filter fun i=>f.k i=0).card:ℤ) -
    ((Az.filter fun i=>f.k i=1).card:ℤ)-3*((Az.filter fun i=>f.k i=2).card:ℤ) -
    5*((three f).card:ℤ):=by
  unfold G_val
  rw[o,show ((wY-1:ℕ):ℤ)=1048574 by decide]
  push_cast
  ring
 have B:(ufJ f:ℤ) =
   16220*GJ-1+766*((regular f).card:ℤ) +
    0*(234963-((f.WF-5242874:ℕ):ℤ))+4052*((three f).card:ℤ):=by
  unfold ufJ GJ
  omega
 apply Int.ofNat_lt.mp
 rw[p,B]
 rw[A] at c
 change (GJ:ℕ)<=Az.card at n
 have m:(1476421:ℤ)<=(Az.card:ℤ):=by exact_mod_cast n
 have j:((Az.filter fun i=>f.k i=0).card:ℤ) +
   ((Az.filter fun i=>f.k i=1).card:ℤ)+((Az.filter fun i=>f.k i=2).card:ℤ) +
   ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw[<- o];exact_mod_cast g
 have e:(GJ:ℤ)=1476421:=rfl
 rw[e]
 have r:((f.WF-5242874:ℕ):ℤ)=(f.WF:ℤ)-5242874:=by omega
 rw[r]
 linarith only[c,m,j]
private lemma usE(wf c n₃:ℕ)(b:5242874<=wf)(a:wf<=5677590)
  (d:2097152-247000-299639<=c):
  let W:=16220*1476421+766*c+0*234963+4052*n₃-0*(wf-5242874)-1
  1048575*23968<=W/\1048575*23963<=W-wf/\wf<=W:=by
 dsimp only;omega
private lemma usF(wf e n₃ d:ℕ)(c:5242874<=wf)(b:wf<=5677590)
  (a:n₃<=99880)
  (f:d+766*e <=
   (16220*1476421+766*e+0*234963+4052*n₃-0*(wf-5242874)-1) +
    3665*(wf-1048574)):
  d<=41317606019:=by
 omega
lemma usB{e g:I->K}{q:ℕ}(O:q=1\/q=2)
  (f:Model e g q)(G:5242874<=f.WF)(D:f.WF<=5677590)
  (height:mixed q f.F<=42*q)(l: ∀ i,f.k i<=3)
  (h3:count f.k 3<=f.WF-5242874)
  (wG:count f.k 0+count f.k 1<=247000+2*count f.k 3)
  (wa:(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card +
   3*(three f).card<=299639)
  (U:(three f).card<=99880)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY)
  (wE: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (wp: ∀ z∈S,GJ<=(Az z).card)
  (V: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=e i+z^q*g i)
  (u: ∀ z∈S,three f⊆Az z)
  (wc: ∀ z∈S,0<=G_val f.WF f.k (Az z))
  (wb: ∀ z∈S,G_val f.WF f.k (Az z)<=96100):
  uj2 e g q S P Az \/
   (1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=320796000+1197*count f.k 3):=by
 let d:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 have y:(three f).card=count f.k 3:=rfl
 have B:count f.k 0+count f.k 1+count f.k 3+(regular f).card+d.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i
   have hk:=l i
   have c (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[c (by decide)]
   ·simp[c (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[c (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,ahk.ahW] at hs
  have wo:(Finset.univ.filter fun i:I=>i∈regular f)=regular f:=by ext i;simp
  rw[wo] at hs
  exact hs
 by_cases p:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) d.card
 ·left
  let H:=mixed q f.F
  let T:=531693489*q
  let W:=ufJ f
  have n:(W:ℤ) =
    16220*GJ-1+766*((regular f).card:ℤ) +
    0*(234963-((f.WF-5242874:ℕ):ℤ))+4052*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,GJ]
   rw[y]
   omega
  have x:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have wx:0<RF q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card:=by
   have he:=unk q O false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card B
   rw[ite_eq_right Bool.false_ne_true,<- n,zero_mul,x] at he
   exact he.symm ▸ p.1
  have wy:0<RF q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card:=by
   have he:=unk q O true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card B
   rw[ite_eq_left rfl,<- n,x] at he
   exact he.symm ▸ p.2
  have C:0<RF q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card
    (by rcases O with rfl | rfl<;>decide) height wx wy
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have wk:d.card+3*count f.k 3<=299639:=by rw[<- y];exact wa
  have M:2097152-247000-299639<=(regular f).card:=by omega
  obtain⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card G D M
  have wC:q*23968<=T+1:=by rcases O with rfl | rfl<;>decide
  have wB:q*23963<=T-H+1:=by rcases O with rfl | rfl<;>omega
  have wn (i:I):
    Ka q T H (tY f i) (f.k i) =
     (Fintype.card (FC (tY f i) 3665 q T):ℤ) -
      Fintype.card (FC (tY f i-f.k i) 3664 q (T-H)):=by
   have hd:tY f i<=10136:=by unfold tY;split_ifs<;>omega
   have wz:q*(3665+2*tY f i)<=T+1:=by rcases O with rfl | rfl<;>omega
   have wA:q*(3664+2*(tY f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (tY f i) (f.k i)
    rcases O with rfl | rfl<;>omega
   have a:=TB (tY f i) 3665 q T wz
   have b:=TB (tY f i-f.k i) 3664 q (T-H) wA
   unfold Ka
   zify [hT] at a b
   linarith only[a,b]
  have wF:=(uki wY W 3665 q T 23968 (by decide) hsr).1
  have ww:=(uki wY (W-f.WF) 3664 q (T-H) 23963 (by decide) hcr).2
  have wD:=un8 W q T hsr wC
  have wr:=un5 W f.WF q T H hWle hT hcr wB
  let R:= ↥(regular f)
  have v:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have A (r:R):tY f r.val=8493:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[tY,hr,r.property]
  have m:
    (∑ r:R,Fintype.card (DG.acV (tY f r.val) 3665 383 23968 (T+3665*H))) =
     (regular f).card*(MY 8493 3665 383 23968*(T+3665*H+1)):=by
   exact uvr 8493 3665 383 23968 (T+3665*H) (by decide)
    (by decide) _ (fun r:R=>tY f r.val) v A
  have wi:
    (∑ i,Fintype.card (FC (tY f i) 3665 q T)) +
     (∑ r:R,Fintype.card (DG.acV (tY f r.val) 3665 383 23968 (T+3665*H))) +
     Fintype.card (Tg wY (W-wdeg wY f.F) 3664 q (T-H) 23963) <
    Fintype.card (Tg wY W 3665 q T 23968) +
     ∑ i,Fintype.card (FC (tY f i-f.k i) 3664 q (T-H)):=by
   rw[f.fw,m]
   have wm:(aay wY (W-f.WF) 3664 q (T-H) 23963 2:ℤ) +
     2*((∑ i,Ka q T H (tY f i) (f.k i)) +
      ((regular f).card:ℤ)*(MY 8493 3665 383 23968:ℤ)*((T:ℤ)+3665*H+1)) <
     (aay wY W 3665 q T 23968 1:ℤ):=by
    rw[un7 f T H l]
    change (aay 1048575 (W-f.WF) 3664 q (T-H) 23963 2:ℤ)+_ <
     (aay 1048575 W 3665 q T 23968 1:ℤ)
    rw[wD,wr]
    unfold RF at C
    dsimp only[T,H,W,d] at C ⊢
    linarith only[C]
   simp only[wn,Finset.sum_sub_distrib,<- Nat.cast_sum] at wm
   have wq:(((regular f).card*(MY 8493 3665 383 23968*(T+3665*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(MY 8493 3665 383 23968:ℤ)*((T:ℤ)+3665*H+1):=by
    push_cast;ring
   omega
  obtain⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=3665) (q:=q) (T:=T) (H:=H) (J:=23968)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow e g q)
   (ubx.ugF e g q) f.k (tY f) (ufg f)
   (Subtype.val:R->I) (fun _=>383) (regular f) 383
   (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=>by
    by_cases hr:i∈regular f
    ·exact⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    ·exact(hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=>(Finset.mem_filter.mp r.property).2.1)
   (fun r=>(Finset.mem_filter.mp r.property).2.2) wi
  have L:E.card<=2097152*(42*q):=by
   have wl:Fintype.card R<=2097152:=by
    rw[v];exact(Finset.card_le_univ _).trans (le_of_eq ahk.ahW)
   exact exc.trans (Nat.mul_le_mul wl height)
  have we: ∀ j a,((Q.coeff j).coeff a).natDegree<=531847419*q:=by
   intro j a
   have:T+3665*H<=531847419*q:=by dsimp only[T,H];omega
   exact(zcap j a).trans this
  have wf:tG Q wY<=41317606019:=by
   have h1:tG Q wY+766*(regular f).card <=
     W+3665*(f.WF-1048574):=by simpa only[show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (tG Q wY) G D U h1
  have wd: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z N he
   exact roots z he (P z) (Az z) (deg z N) (wE z N)
    (fun i=>by rw[udz];exact V z N i)
    (un6 f l G D (Az z) (wp z N) (u z N) (wc z N))
  have wj: ∀ z∈S,(tG Q wY:ℤ) -
    (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow e g q i):ℤ)) +
    2*(8110:ℤ)*((Az z).card-(GJ:ℤ))<=352206500:=by
   intro z N
   have wh (i:I):
     (16220:ℤ)+3665*ucU.charge (f.k i) +
      (if i∈three f then (4052:ℤ) else 0) <=
      Da Q (BinaryIRSProfile.domain i) (linePow e g q i):=by
    have o:=ord i
    have hk:=l i
    have c (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
    unfold UL tY at o
    unfold ucU.charge
    rw[min_eq_left hk]
    interval_cases h:f.k i
    ·have nr:=c (by decide);simp[h,nr,three] at o ⊢;omega
    ·have nr:=c (by decide);simp[h,nr,three] at o ⊢;omega
    ·by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    ·have nr:=c (by decide);simp[h,nr,three] at o ⊢;omega
   have t:=Finset.sum_le_sum (fun i (_:i∈Az z)=>wh i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (u z N),
    Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at t
   simp only[nsmul_eq_mul] at t
   have ws:=urQ f l (Az z)
   have wv:=wb z N
   rw[<- ws] at wv
   have wu:wY-1<=f.WF:=f.lower
   have wg:(tG Q wY:ℤ)+766*((regular f).card:ℤ) <=
     (16220*GJ-1+766*((regular f).card:ℤ) +
      0*(234963-((f.WF-5242874:ℕ):ℤ))+4052*((three f).card:ℤ)) +
     3665*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub wu] at this
    rw[n,<- y,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at t ⊢
   change _<=(352206500:ℤ)
   dsimp only[GJ] at wg ⊢
   omega
  exact⟨Q,E,qn,qd.trans (by decide),L,we,wf,wd,wj⟩
 ·right
  exact usD q O (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) d.card h3 U p
