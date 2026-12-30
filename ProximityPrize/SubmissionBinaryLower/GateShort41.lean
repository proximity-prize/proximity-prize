import ProximityPrize.SubmissionBinaryLower.Z43Native
import ProximityPrize.SubmissionBinaryLower.ZTilt64
set_option Elab.async false
set_option linter.all false
section UnitGroupOfZ45BigExteriorMoments6430
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.uACz
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N LY)
open ubi ubw ucq ucZ ueS
open uck ucz ucK ujb udC ueF
open udD (VJ)
open ubY ubY.Mt ubY.Ra
open ucb ubQ ujV uoj
open udR uda ucF uby
open udH (AOD)
open udj (regular three)
open ucg (count ueQ)
open ucB (KT iV)
open ubx (Tg udz)
open udo (AQc)
open uzs
open ueX (ACO)
open BetaKernel.Table.DzU (tax yY BW8 u0L)
open ucV ucT.Weighted
open scoped Classical BigOperators
set_option maxHeartbeats 3700000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
def uus:Fin 8->ℕ:=![15231132,67287334791,2153329667,70555799216161374,375101552130652857199,17303061400754788198,16501504603171,2526395064341]
private theorem EgT:
  PU 1048575 2346 6490 2347=![2755378,4309411192,0,4518738685945804,7951850402593128589,0,0,0]:=
 AGC (by decide+kernel)
private theorem EgU:
  PU 1048575 2346 6490 6491=![12479274,47274446704,0,49570789394241652,221605776985639073221,0,0,0]:=AGB EgT (by decide+kernel)
theorem Sxr:
  PU 1048575 2346 6490 8837=uus:=AI6 EgU (by decide+kernel)
def uuG:Fin 8->ℕ:=![15215259,67179173697,2150577809,70442384223243015,374283074849564658005,17270801182453085410,16470738826039,2522091156865]
private theorem EgJ:
  PU 1048575 2345 6486 2346=![2753031,4303905130,0,4512965169737185,7938305733567708415,0,0,0]:=
 AGC (by decide+kernel)
private theorem EgK:
  PU 1048575 2345 6486 6486=![12463401,47180044900,0,49471802046083185,220997077666052915215,0,0,0]:=AGB EgJ (by decide+kernel)
private theorem EgL:
  PU 1048575 2345 6486 6487=![12465746,47195254570,0,49487750523055095,221100519487692723475,0,0,0]:=AG9 EgK (by decide+kernel)
private theorem EgM:
  PU 1048575 2345 6486 8831=![15215258,67179164866,2150575464,70442374963279535,374282993074827166125,17270779467838724810,16470718117344,2522085657840]:=AI6 EgL (by decide+kernel)
theorem RpS:
  PU 1048575 2345 6486 8832=uuG:=AG9 EgM (by decide+kernel)
theorem SCy (t n₀ LG v E z r B:ℤ)
  (h₀:0<=n₀) (ACX:0<=LG) (hv:0<=v) (hE:0<=E) (hr:0<=r) (hb:0<=B)
  (upper:t<=428676) (hzt:z<=t) (B9P:z<=r+n₀+v+E+LG+B)
  (LN:110*n₀+175*LG+85*(8*t+12*n₀+7*LG-2097176)<=20971520+690*v/\ 12*t+20*n₀+21*(LG+(8*t+12*n₀+7*LG-2097176))<=8388608+160*v/\ 3*t<=3*n₀+4*(LG+(8*t+12*n₀+7*LG-2097176))+4/\ (3*LG+2*E+16*v+2*B<=1536+(8*t+12*n₀+7*LG-2097176) \/93*LG+32*(2*E+16*v+4*B)<=35*(8*t+12*n₀+7*LG-2097176)))
  (cost:2097176+16*v+E+4*B<=8*t+12*n₀+7*LG):
  0< -2343113063791310633653+8657590715054127*t+15899078174957466*n₀+7925596357356866*LG-8836898931633512*v+562005362732354*E-1565818948305091*z+1564024238534958*r/\
  0< -2343671549006184500135+8657590152089544*t+15899260387312494*n₀+7925779088190526*LG-8836306633979242*v+561826458009938*E-1565898519684024*z+1562351278676784*r/\
  0< -2343901659660192235360+8657510580710611*t+15899443253780310*n₀+7925961954658342*LG-8836306633979242*v+561953324167454*E-1565739275107412*z+1562112411898668*r/\
  0< -4686226123464843566486+17315181414892995*t+31798156321973244*n₀+15851192700784980*LG-17673797847736642*v+1124010724476908*E-3131637893858324*z+3128048474320404*r/\
  0< -4687343093894591299450+17315180288963829*t+31798520746683300*n₀+15851558162452300*LG-17672613252428102*v+1123652915032076*E-3131797036616190*z+3124702554604056*r/\
  0< -4687803315202606769900+17315021146205963*t+31798886479618932*n₀+15851923895387932*LG-17672613252428102*v+1123906647347108*E-3131478547462966*z+3124224821047824*r:=by
 rcases LN with ⟨vK,space,location,AwU|AwU⟩<;>refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
abbrev uc0:Yf:=⟨2970,2346,898,6490,0,569011540,0,0,275,0⟩
def u7Y (q:ℕ):AQc:=
 ⟨true,961,11209801728,96,126,427959,10411774957,(if q=1 then 21619479533 else 38034152235),0,0⟩
def uiF (q:ℕ) (c:Fin 3):ℕ:=![5*q,42*q,42*q] c
def uiG (q:ℕ) (c:Fin 3):ℕ:=![0,0,37*q] c
private theorem K3:
  Qc 2071 2345=6513908016/\Sv 2071 2345=15146686679250:=
 ubt.O3 (by decide+kernel)
private theorem K4:
  Qc 2072 2345=6520914484/\Sv 2072 2345=15166896493798:=
 ubt.O3 (by decide+kernel)
private theorem K5:
  Qc 2072 2346=6523062112/\Sv 2072 2346=15174899987478:=
 ubt.O3 (by decide+kernel)
private theorem K6:
  Qc 2345 2345=8602308890/\Sv 2345 2345=21429157395695:=
 ubt.O3 (by decide+kernel)
private theorem K7:
  Qc 2347 2346=8621577762/\Sv 2347 2346=21491572290903:=
 ubt.O3 (by decide+kernel)
private theorem K8:
  Qc 2967 2345=14642523833/\Sv 2967 2345=42108093947717:=
 ubt.O3 (by decide+kernel)
private theorem K9:
  Qc 2968 2345=14653696036/\Sv 2968 2345=42149405907098:=
 ubt.O3 (by decide+kernel)
private theorem Kj:
  Qc 2970 2346=14680661450/\Sv 2970 2346=42251734922090:=
 ubt.O3 (by decide+kernel)
def ukW (c:Fin 6):ℤ × ℤ × ℤ:=
 ![(2147628,6520914484,-8003493680),
  (9154096,6513908016,-28213308228),
  (9154096,6513908016,-28213308228),
  (26965414,14653696036,-102329014992),
  (19268872,8602308890,-62414895208),
  (38137617,14642523833,-143640974373)] c
def ukY:Fin 6->ℤ:=![0,0,0,3407012,0,0]
def ukw:Fin 6->ℤ:=![0,0,0,0,720775,0]
def ukx:Fin 6->ℤ:=![0,0,0,0,6982762325,0]
def umj:ℕ:=17244273
theorem G2S:
  (∑ i:Fin 1173,(uc0.J+3*uc0.s+2*i.val+1))=umj:=by
 have total (a:ℕ):(∑ i:Fin 1173,(a+2*i.val+1))=1173*(a+1)+2*(1173*1172/2):=by
  have eq (i:Fin 1173):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only[eq,Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw[Finset.sum_fin_eq_sum_range]
  have Gbn:(∑ i∈Finset.range 1173,if h:i<1173 then (⟨i,h⟩:Fin 1173).val else 0)=
    ∑ i∈Finset.range 1173,i:=by
   apply Finset.sum_congr rfl
   intro i hi
   simp[Finset.mem_range.mp hi]
  rw[Gbn,Finset.sum_range_id]
  omega
 rw[total]
 decide
private theorem uxM (n:ℕ) (a b c:ℤ):
  6*(∑ i∈Finset.range n,(a+b*(i:ℤ)+c*(i:ℤ)*(i:ℤ)))=
   6*(n:ℤ)*a+3*(n:ℤ)*((n:ℤ)-1)*b+
    (n:ℤ)*((n:ℤ)-1)*(2*(n:ℤ)-1)*c:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem u81 (s J T H depth d:ℕ):
  usa s J T H depth d=
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*d))*((T:ℤ)+1)+
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*i+J+5*i+1)))*(H:ℤ):=by
 unfold usa
 rw[Finset.sum_mul,Finset.sum_mul,<-Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 ring
private theorem L8:
  (∑ i∈Finset.range 275,(((((2346:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=720775:=by
 have h:=uxM 275 2347 2 0
 have eq:(∑ i∈Finset.range 275,(((((2346:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=
   ∑ i∈Finset.range 275,((2347:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 275,((2347:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem L9:
  (∑ i∈Finset.range 275,
   (((((2346:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((6490+2346:ℕ):ℤ)+5*i+1))))=
   6982762325:=by
 have h:=uxM 275 20740439 31756 12
 have eq:(∑ i∈Finset.range 275,
   (((((2346:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((6490+2346:ℕ):ℤ)+5*i+1))))=
   ∑ i∈Finset.range 275,((20740439:ℤ)+(31756:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 275,((20740439:ℤ)+(31756:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
def BfP:Fin 6->ℤ:=![0,0,0,47500818581,0,0]
def uie (q H:ℕ) (n:Fin 6->ℤ):ℤ:=
 let T:ℤ:=q*uc0.AAq
 ∑ c,n c*((ukW c).1*(T+1)+(ukW c).2.1*H+(ukW c).2.2*q+
  ukY c*(T+(uc0.s:ℤ)*H+1)-BfP c*q+
  ukw c*(T+1)+ukx c*H)
theorem G1y (q H:ℕ) (n:Fin 6->ℕ):
  uxv uc0 q H n=uie q H (fun c=>n c):=by
 unfold uxv uie
 apply Finset.sum_congr rfl
 intro c _
 have hp:C53 uc0 q H c=
   (ukW c).1*(q*uc0.AAq+1)+
   (ukW c).2.1*H+(ukW c).2.2*q:=by
  fin_cases c<;>
   norm_num[C53,ukW,uc0,Yf.base,DmY,DDw,Bud,
    K3.1,K3.2,
    K4.1,K4.2,
    K5.1,K5.2,
    K6.1,K6.2,
    K7.1,K7.2,
    K8.1,K8.2,
    K9.1,K9.2,
    Kj.1,Kj.2]<;>
   ring
 have hr:CCh uc0 q H c=
   ukY c*(q*uc0.AAq+(uc0.s:ℤ)*H+1)-BfP c*q:=by
  fin_cases c
  .simp[CCh,BfP,ukY,ubo.ARz,ubo.Slice]
  .simp[CCh,BfP,ukY,ubo.ARz,ubo.Slice,Yf.base,DDw,Bud]
   exact Fintype.card_eq_zero_iff.mpr ⟨fun a=>Fin.elim0 a.1.1⟩
  .simp[CCh,BfP,ukY,ubo.ARz,ubo.Slice]
  .change (Fintype.card (ubo.ARz 2970 2346 898 6490 q
    (q*569011540+2346*H)):ℤ)=3407012*((q:ℤ)*569011540+2346*H+1)-47500818581*q
   have ct:=ubo.uvV 2970 2346 898 6490 q (q*569011540+2346*H) (by decide) (by decide) (by omega)
   rw[show ubo.usd 2970 2346 898 6490=285004911486 by decide] at ct
   generalize Fintype.card (ubo.ARz 2970 2346 898 6490 q (q*569011540+2346*H))=nn at ct ⊢
   clear * - ct
   zify at ct
   norm_num at ct ⊢
   linarith only[ct]
  .simp[CCh,BfP,ukY,ubo.ARz,ubo.Slice]
  .simp[CCh,BfP,ukY,ubo.ARz,ubo.Slice]
 have ht:unv uc0 q H c=
   ukw c*(q*uc0.AAq+1)+ukx c*H:=by
  fin_cases c
  .simp[unv,ukw,ukx]
  .simp[unv,ukw,ukx]
  .simp[unv,ukw,ukx,usa]
  .simp[unv,ukw,ukx]
  .change usa 2346 (6490+2346) (q*569011540) H 275 1=
    720775*((q:ℤ)*569011540+1)+6982762325*H
   rw[u81,L8,L9]
   push_cast;ring
  .simp[unv,ukw,ukx]
 rw[hp,hr,ht]
 ring
def unW (wf:ℤ) (n:Fin 6->ℤ):ℤ:=
 2*(2072*(ACO:ℤ)+(∑ c,n c*Bud uc0 c)+898*n 5+
  0*(0+1048574-wf))-1
def ukX (q H h:ℕ) (a:Profile):ℤ:=
 let W:=unW a.wf a.AET
 let T:ℤ:=q*uc0.AAq
 BBm uus W T q h a.MW 1 -
  BBm uuG (W-a.wf) (T-H) q h a.MW 2 -
  2*uie q H a.AET
def ukQ (q H h:ℕ):ℤ:=
 let T:ℤ:=q*uc0.AAq
 2346*(umU uus T q h -
     umU uuG (T-H) q h) -
 2*(umj:ℤ)*(T+(uc0.s:ℤ)*H+1)
def uf6 (q H h:ℕ) (a:Profile) (r:ℤ):ℤ:=
 ukX q H h a+ukQ q H h*r
def uxV (a:Profile) (r:ℤ):Prop:=
 let W:=unW a.wf a.AET+2346*r
 1048575*((uc0.J:ℤ)+uc0.s)+a.MW*uc0.s<=W/\
 1048575*((uc0.J:ℤ)+uc0.s-5)+a.MW*(uc0.s-1)<=W-a.wf/\
 ∀ q:ℕ,q=1\/q=2 ->∀ c:Fin 3,
  0<uf6 q (uiF q c) (uiG q c) a r
theorem Jhw (a:Profile) (r B:ℤ) (hb:0<=B) (upper:a.wf<=5671550)
  (ht:0<=a.wf-5242874) (Sf:0<=a.n0) (TI:0<=a.n1) (hv:0<=a.n3)
  (hE:0<=a.e2) (_hf:0<=a.e1) (hr:0<=r) (DId:a.e1<=a.n1)
  (hZ:2097176+16*a.n3+a.e2+4*B<=8*(a.wf-5242874)+12*a.n0+7*a.n1)
  (hzt:a.MW<=a.wf-5242874)
  (Gck:a.MW<=r+a.n0+a.n3+a.e2+a.e1+B)
  (EHz:(a.wf-5242874)+2*(a.n0+a.n1)<=531402)
  (BIj:1000*(a.wf-5242874)+1360*(a.n0+a.n1)<334947001+1053*a.n3)
  (LN:110*a.n0+175*a.n1+85*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)<=20971520+690*a.n3/\ 12*(a.wf-5242874)+20*a.n0+21*(a.n1+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))<=8388608+160*a.n3/\ 3*(a.wf-5242874)<=3*a.n0+4*(a.n1+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))+4/\ (3*a.n1+2*a.e2+16*a.n3+2*B<=1536+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176) \/93*a.n1+32*(2*a.e2+16*a.n3+4*B)<=35*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)))
  (hEv:a.e2+3*a.n3<=289413):
  uxV a r:=by
 set t:ℤ:=a.wf-5242874
 have hwf:a.wf=t+5242874:=by dsimp[t];ring
 have B1V:unW a.wf a.AET=
   9885764031-1796*(a.n0+a.n1)-1246*a.e2+0*(5481914-a.wf+2*a.n3):=by
  unfold unW Profile.AET Bud uc0 ACO
  rw[Fin.sum_univ_six]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine ⟨?_,?_,?_⟩
 ·
  dsimp only
  rw[B1V]
  change 1048575*((6490:ℤ)+2346)+a.MW*2346<=_
  rcases LN with ⟨vK,space,location,AwU|AwU⟩<;>linarith
 ·
  dsimp only
  rw[B1V,hwf]
  change 1048575*((6490:ℤ)+2346-5)+a.MW*(2346-1)<=_
  rcases LN with ⟨vK,space,location,AwU|AwU⟩<;>linarith
 .have all:=SCy t a.n0 a.n1 a.n3 a.e2 a.MW r B Sf TI hv hE hr hb
   (by linarith only[hwf,upper]) hzt (by linarith only[Gck,DId]) LN hZ
  obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl | rfl<;>fin_cases c
  .have AeF:uf6 1 (uiF 1 0) (uiG 1 0) a r=
     -2343113063791310633653+8657590715054127*t+15899078174957466*a.n0+7925596357356866*a.n1-8836898931633512*a.n3+562005362732354*a.e2-1565818948305091*a.MW+1564024238534958*r:=by
    unfold uf6 ukX ukQ umU
     BBm uie uiF uiG
    rw[B1V,hwf,Fin.sum_univ_six]
    simp only[Profile.AET,BfP,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 0) (uiG 1 0) a r
   rw[AeF];exact c0
  .have AeF:uf6 1 (uiF 1 1) (uiG 1 1) a r=
     -2343671549006184500135+8657590152089544*t+15899260387312494*a.n0+7925779088190526*a.n1-8836306633979242*a.n3+561826458009938*a.e2-1565898519684024*a.MW+1562351278676784*r:=by
    unfold uf6 ukX ukQ umU
     BBm uie uiF uiG
    rw[B1V,hwf,Fin.sum_univ_six]
    simp only[Profile.AET,BfP,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 1) (uiG 1 1) a r
   rw[AeF];exact c1
  .have AeF:uf6 1 (uiF 1 2) (uiG 1 2) a r=
     -2343901659660192235360+8657510580710611*t+15899443253780310*a.n0+7925961954658342*a.n1-8836306633979242*a.n3+561953324167454*a.e2-1565739275107412*a.MW+1562112411898668*r:=by
    unfold uf6 ukX ukQ umU
     BBm uie uiF uiG
    rw[B1V,hwf,Fin.sum_univ_six]
    simp only[Profile.AET,BfP,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 2) (uiG 1 2) a r
   rw[AeF];exact c2
  .have AeF:uf6 2 (uiF 2 0) (uiG 2 0) a r=
     -4686226123464843566486+17315181414892995*t+31798156321973244*a.n0+15851192700784980*a.n1-17673797847736642*a.n3+1124010724476908*a.e2-3131637893858324*a.MW+3128048474320404*r:=by
    unfold uf6 ukX ukQ umU
     BBm uie uiF uiG
    rw[B1V,hwf,Fin.sum_univ_six]
    simp only[Profile.AET,BfP,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 0) (uiG 2 0) a r
   rw[AeF];exact c3
  .have AeF:uf6 2 (uiF 2 1) (uiG 2 1) a r=
     -4687343093894591299450+17315180288963829*t+31798520746683300*a.n0+15851558162452300*a.n1-17672613252428102*a.n3+1123652915032076*a.e2-3131797036616190*a.MW+3124702554604056*r:=by
    unfold uf6 ukX ukQ umU
     BBm uie uiF uiG
    rw[B1V,hwf,Fin.sum_univ_six]
    simp only[Profile.AET,BfP,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 1) (uiG 2 1) a r
   rw[AeF];exact c4
  .have AeF:uf6 2 (uiF 2 2) (uiG 2 2) a r=
     -4687803315202606769900+17315021146205963*t+31798886479618932*a.n0+15851923895387932*a.n1-17672613252428102*a.n3+1123906647347108*a.e2-3131478547462966*a.MW+3124224821047824*r:=by
    unfold uf6 ukX ukQ umU
     BBm uie uiF uiG
    rw[B1V,hwf,Fin.sum_univ_six]
    simp only[Profile.AET,BfP,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 2) (uiG 2 2) a r
   rw[AeF];exact c5
end ProximityPrize.SubmissionBinaryLower.uACz
end
section
namespace ProximityPrize.SubmissionBinaryLower.uACz
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N LY)
open ubi ubw ucq ucZ ueS
open uck ucz ucK ujb udC ueF
open udD (VJ)
open ubY ubY.Mt ubY.Ra
open ucb ubQ ujV uoj
open udR uda ucF uby
open udH (AOD)
open udj (regular three)
open ucg (count ueQ)
open ucB (KT iV)
open ubx (Tg udz)
open udo (AQc)
open uzs
open ueX (ACO)
open BetaKernel.Table.DzU (tax yY BW8 u0L)
open ucV ucT.Weighted
open u9Q
open scoped Classical BigOperators
set_option maxHeartbeats 3700000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Qc Sv
section
noncomputable def ulZ {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):ℕ:=
 (2*(2072*(ACO:ℤ)+(∑ i,(ATl uc0 f i:ℤ))+
  898*(three f).card+0*(0+1048574-(f.WF:ℤ)))-1).toNat
private theorem K2 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (hw:f.WF<=5671550):
 (ulZ f:ℤ)=
  2*(2072*(ACO:ℤ)+(∑ i,(ATl uc0 f i:ℤ))+
  898*(three f).card+0*(0+1048574-(f.WF:ℤ)))-1:=by
 unfold ulZ
 apply Int.toNat_of_nonneg
 have h:0<=∑ i,(ATl uc0 f i:ℤ):=Finset.sum_nonneg (fun i _=>Int.natCast_nonneg _)
 unfold ACO
 omega
def u3c {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 let S:=uc0.s
 let J:=uc0.J
 let T:=q*uc0.AAq
 let H:=UT q f.F
 let W:=ulZ f+2346*rho.natDegree
 let R:=↥(AZg f)
 let E:=↥(DY6 f)
 (∑ i,Fintype.card (sS (ABd uc0 f i) S q T))+
  (∑ i:R,Fintype.card (ubo.ARz (DZQ uc0 f i.val) S (ATl uc0 f i.val) J q (T+S*H)))+
  Fintype.card (ud2 E S (J+S) T H (fun e=>ATl uc0 f e.val))+
  Fintype.card (uwS 1173 J S (T+S*H) rho.natDegree)+
  Fintype.card (AJh wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (AND d))<
 Fintype.card (AJh wY W S q T J d.natDegree (AND d))+
  (∑ i,Fintype.card (sS (ABd uc0 f i-f.k i) (S-1) q (T-H)))+
  Fintype.card (ud7 E S (J+S) T H (fun e=>ATl uc0 f e.val) (fun e=>CLs f e.val))
def u3b {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 ∀ u:Ajn K wY (ulZ f+2*1173*rho.natDegree) uc0.s q (q*uc0.AAq),
  (BAr (A3Q d) (source q (q*uc0.AAq) u)).natDegree<=uc0.J ->
  u0J f.F rho 1173 uc0.J (q*uc0.AAq+uc0.s*UT q f.F) u=0 ->
  umZ (rho^(2*1173))∣resultant f.F (source q (q*uc0.AAq) u) 1 uc0.s
private theorem G1k (q H h:ℕ) (hq:q=1\/q=2) (hi:H<=42*q)
  (vK:h+5*q<=H) (a:Profile) (r:ℤ)
  (positive:∀ c:Fin 3,0<uf6 q (uiF q c) (uiG q c) a r):
  0<uf6 q H h a r:=by
 have p₀:0<uf6 q (5*q) 0 a r:=positive 0
 have AlY:0<uf6 q (42*q) 0 a r:=positive 1
 have A9Z:0<uf6 q (42*q) (37*q) a r:=positive 2
 have GUT:37*(q:ℤ)*uie q H a.AET=
   (42*(q:ℤ)-H)*uie q (5*q) a.AET+
   ((H:ℤ)-5*q-h)*uie q (42*q) a.AET+
   h*uie q (42*q) a.AET:=by
  unfold uie
  push_cast
  simp only[Finset.mul_sum,<-Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _;ring
 have eq:37*(q:ℤ)*ukX q H h a=
   (42*(q:ℤ)-H)*ukX q (5*q) 0 a+
   ((H:ℤ)-5*q-h)*ukX q (42*q) 0 a+
   h*ukX q (42*q) (37*q) a:=by
  unfold ukX
  push_cast
  have lhs:=GAC uus q H h (unW a.wf a.AET)
   (q*uc0.AAq) a.MW 1 0
  have rhs:=GAC uuG q H h (unW a.wf a.AET-a.wf)
   (q*uc0.AAq) a.MW 2 1
  simp only[zero_mul,sub_zero,one_mul] at lhs rhs
  linear_combination lhs-rhs-2*GUT
 have delta:37*(q:ℤ)*ukQ q H h=
   (42*(q:ℤ)-H)*ukQ q (5*q) 0+
   ((H:ℤ)-5*q-h)*ukQ q (42*q) 0+
   h*ukQ q (42*q) (37*q):=by
  unfold ukQ umU
  push_cast;ring
 have eq':37*(q:ℤ)*uf6 q H h a r=
   (42*(q:ℤ)-H)*uf6 q (5*q) 0 a r+
   ((H:ℤ)-5*q-h)*uf6 q (42*q) 0 a r+
   h*uf6 q (42*q) (37*q) a r:=by
  unfold uf6
  linear_combination eq+r*delta
 have qp:0<q:=by omega
 have AF7:0<=42*(q:ℤ)-H:=by omega
 have AeX:0<=(H:ℤ)-5*q-h:=by omega
 have Am4:0<=(h:ℤ):=by omega
 by_contra! KG
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) KG
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 .have:=mul_pos e p₀;have:=mul_nonneg AeX AlY.le;have:=mul_nonneg Am4 A9Z.le;omega
 .have:=mul_nonneg AF7 p₀.le;have:=mul_pos e AlY;have:=mul_nonneg Am4 A9Z.le;omega
 .have:=mul_nonneg AF7 p₀.le;have:=mul_nonneg AeX AlY.le;have:=mul_pos e A9Z;omega
private theorem Jh2 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (Kw:∀ i,f.k i<=3) (hi:f.WF<=5671550):
  (ulZ f:ℤ)=unW (f.WF:ℤ) (fun c=>CLp f c):=by
 have hm:(∑ i,(ATl uc0 f i:ℤ))=∑ c,(CLp f c:ℤ)*Bud uc0 c:=by
  rw[<-HTw f (fun c=>(Bud uc0 c:ℤ))]
  exact Finset.sum_congr rfl fun i _=>congrArg (fun x:ℕ=>(x:ℤ)) (F9R uc0 f i (Kw i)).2.1.symm
 rw[K2 f hi,hm,unW,(IA1 f Kw).2.2.2.2.2]
 rfl
theorem HCh {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (height:UT q f.F<=42*q)
  {z:K} {P:K[X]} {Az:Finset I} (native:yK f z P Az)
  (Kw:∀ i,f.k i<=3) (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (rho:K[X]) (hi:f.WF<=5671550) (pass:uxV (A88 native d.natDegree) rho.natDegree):
  u3c f d rho:=by
 let p:=uc0
 let H:=UT q f.F
 let h:=AND d
 let MW:=d.natDegree
 let r:=rho.natDegree
 let W:=ulZ f+2346*r
 let T:=q*p.AAq
 let a:=A88 native MW
 have wEq:(W:ℤ)=unW a.wf a.AET+2346*(r:ℤ):=by
  dsimp only[W]
  push_cast
  rw[<-F9X native Kw MW,Jh2 f Kw hi]
  simp only[a,A88,native.weight]
 have aW:a.wf=(f.WF:ℤ):=by simp only[a,A88,native.weight]
 have aT:a.MW=(MW:ℤ):=rfl
 have GYi:f.WF<=W/\1048575*(p.J+p.s)+MW*p.s<=W/\
   1048575*(p.J-4+(p.s-1))+MW*(p.s-1)<=W-f.WF:=by
  have sr:=pass.1
  have cr:=pass.2.1
  rw[<-wEq,aT] at sr
  rw[<-wEq,aW,aT] at cr
  dsimp only[p,uc0] at sr cr ⊢
  omega
 obtain ⟨wle,sr,cr⟩:=GYi
 have FHz:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).2.2
 have GS3:H<=T/\q*(p.J+p.s)+h*p.s<=T+1/\
   q*(p.J-4+(p.s-1))+h*(p.s-1)<=T-H+1:=by
  dsimp only[T,p,uc0,H,h] at*
  rcases hq with rfl | rfl<;>omega
 obtain ⟨hT,ss,cs⟩:=GS3
 have pos:=G1k q H h hq height FHz a r (pass.2.2 q hq)
 have src:=(ufl 1048575 W p.s q T p.J MW h (by decide) sr ss).1
 have cof:=(ufl 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) MW h (by decide) cr cs).2
 have GYk:AhM 1048575 W p.s q T p.J MW h 1=
   BBm uus W ((q:ℤ)*p.AAq) q h MW 1:=by
  change AhM 1048575 W 2346 q (q*569011540) 6490 MW h 1=
   BBm uus W ((q:ℤ)*569011540) q h MW 1
  have ht:((q*569011540:ℕ):ℤ)=(q:ℤ)*569011540:=by push_cast;rfl
  rw[<-ht]
  exact (ufm 1048575 W 2346 q (q*569011540) 6490 MW h 1 (by decide) (by decide)).trans
   (congrArg (fun m=>BBm m W (q*569011540:ℕ) q h MW 1) Sxr)
 have GYQ:AhM 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) MW h 2=
   BBm uuG ((W:ℤ)-f.WF) ((q:ℤ)*p.AAq-H) q h MW 2:=by
  change AhM 1048575 (W-f.WF) 2345 q (q*569011540-H) 6486 MW h 2=
   BBm uuG ((W:ℤ)-f.WF) ((q:ℤ)*569011540-H) q h MW 2
  have ht:((q*569011540-H:ℕ):ℤ)=(q:ℤ)*569011540-H:=by
   rw[Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw[<-Nat.cast_sub wle,<-ht]
  exact (ufm 1048575 (W-f.WF) 2345 q (q*569011540-H) 6486 MW h 2 (by decide) (by decide)).trans
   (congrArg (fun m=>BBm m (W-f.WF:ℕ) (q*569011540-H:ℕ) q h MW 2) RpS)
 rw[GYk] at src
 rw[GYQ] at cof
 have CMj:∀ i:I,ABd p f i<=11000:=by
  intro i;have hi0:=Kw i;unfold uoj.ABd ATl;dsimp only[p,uc0,Yf.base];interval_cases e0:f.k i<;>split_ifs<;>decide
 have Ag7:=Jpg p f Kw H hT (by decide)
  (fun i=>by have:=CMj i;dsimp only[p,uc0] at*;rcases hq with rfl | rfl<;>omega)
  (fun i=>by have:=CMj i;have:=Nat.sub_le (ABd p f i) (f.k i);dsimp only[p,uc0] at*;rcases hq with rfl | rfl<;>omega)
 have de:uxv p q H (CLp f)<=uie q H a.AET:=
  le_of_eq ((G1y q H (CLp f)).trans
   (congrArg (uie q H) (F9X native Kw MW)))
 have EZf:=le_trans Ag7 de
 let CxP:=Fintype.card (uwS 1173 p.J p.s (T+p.s*H) r)
 have Gbq:(CxP:ℤ)=(umj:ℤ)*((q:ℤ)*p.AAq+(p.s:ℤ)*H+1)*r:=by
  dsimp only[CxP,T,p]
  rw[Jmw,G2S]
  push_cast;rfl
 have Gci:BBm uus W ((q:ℤ)*p.AAq) q h MW 1 -
   BBm uuG ((W:ℤ)-f.WF) ((q:ℤ)*p.AAq-H) q h MW 2 -
   2*uie q H a.AET-2*(CxP:ℤ)=uf6 q H h a r:=by
  unfold uf6 ukX ukQ umU BBm
  rw[wEq,<-aW,<-aT,Gbq]
  ring
 have Et3:0<BBm uus W ((q:ℤ)*p.AAq) q h MW 1 -
   BBm uuG ((W:ℤ)-f.WF) ((q:ℤ)*p.AAq-H) q h MW 2 -
   2*uie q H a.AET-2*(CxP:ℤ):=Gci.symm ▸ pos
 dsimp only[u3c]
 rw[uf2 wY (ulZ f+2346*rho.natDegree-f.WF) (uc0.s-1) q
   (q*uc0.AAq-UT q f.F) (uc0.J-4) d.natDegree (AND d) (by decide:1<wY),
  uf2 wY (ulZ f+2346*rho.natDegree) uc0.s q
   (q*uc0.AAq) uc0.J d.natDegree (AND d) (by decide:1<wY)]
 dsimp only[p,T,H,h,MW,r,W,CxP,uc0] at src cof EZf Et3 ⊢
 dsimp only[wY]
 apply Int.ofNat_lt.mp
 simp only[Nat.cast_add]
 linarith only[src,cof,EZf,Et3]
end
section
def u3a (Kc Kl:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:Nd (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=15874/\
  E.card<=2097152*(42*q)+1000000000*q/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=569110072*q)/\
  Vi Q wY<=16814915795/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(Vi Q wY:ℤ) -
   (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
   2*(2072:ℤ)*((Az z).card-(ACO:ℤ))<=265103923)
private theorem L6 (wf n0 n1 v E B:ℤ) (Sf:0<=n0) (TI:0<=n1) (hv:0<=v) (hE:0<=E) (hB:0<=B)
  (hZ:2097176+16*v+E+4*B<=8*(wf-5242874)+12*n0+7*n1)
  (Hee:110*n0+175*n1+85*(8*(wf-5242874)+12*n0+7*n1-2097176)<=20971520+690*v/\ 12*(wf-5242874)+20*n0+21*(n1+(8*(wf-5242874)+12*n0+7*n1-2097176))<=8388608+160*v/\ 3*(wf-5242874)<=3*n0+4*(n1+(8*(wf-5242874)+12*n0+7*n1-2097176))+4/\ (3*n1+2*E+16*v+2*B<=1536+(8*(wf-5242874)+12*n0+7*n1-2097176) \/93*n1+32*(2*E+16*v+4*B)<=35*(8*(wf-5242874)+12*n0+7*n1-2097176))):
  wf<=5557450/\v<=26215/\E<=128000:=by
 rcases Hee with ⟨vK,space,location,AwU|AwU⟩<;>refine ⟨?_,?_,?_⟩<;>linarith
private theorem L7 (w reg ex3 ex2 wf c lineSum ordSum O1:ℤ)
  (hwt:w+1796*reg<=
    2*(2072*(ACO:ℤ)+898*reg+275*ex2+898*ex3)-1+2346*(wf-1048574)+0)
  (AdN:(2*2072)*c+2*898*ex3+2346*ordSum<=lineSum)
  (charge:O1=wf-1048574-ordSum)
  (hg:O1<=82994) (he:ex2<=128000):
  w-lineSum+2*2072*(c-(ACO:ℤ))<=265103923:=by
 linarith only[hwt,AdN,charge,hg,he]
private theorem Jhy (a r u e:ℕ)
  (z:a=uc0.b*r+uc0.u*u+uc0.v*e):a=898*r+275*e:=by
 dsimp only[uc0] at z
 simpa only [Nat.zero_mul,Nat.add_zero] using z
theorem Jhx {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
  (height:UT q f.F<=42*q) (US:∀ i,f.k i<=3)
  (Sk:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=531402)
  (deriv:ujF.CLg f)
  (BdH:ucu.VF f+3*(three f).card<=289413)
  (A9d:(three f).card<=96471)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ t∈S,Nonempty (yK f t (P t) (Az t)))
  (BAu:∀ t∈S,ACO<=(Az t).card)
  (floor:∀ t∈S,(0:ℤ)*0<=(0:ℤ)*VJ f.WF f.k (Az t))
  (O1:∀ t∈S,VJ f.WF f.k (Az t)<82995)
  {z:K} (d:yK f z (P z) (Az z))
  (s:Ra d.D) (mid:d.D.gj 1=0) (CXL:(f.F.coeff 1).coeff 2=0)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map KT).eval (iV s)/KT (d.D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (LN:∀ AOM:Finset (AlgebraicClosure K),
   (∀ x∈AOM,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x)/\
    ((d.D.gj 2).map ucP.ι).eval x=0/\((d.D.gj 0).map ucP.ι).eval x=0) ->
   110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.Mg:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)<=20971520+690*(d.D.n3:ℤ)/\ 12*((d.D.Mg:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.Mg:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))<=8388608+160*(d.D.n3:ℤ)/\ 3*((d.D.Mg:ℤ)-5242874)<=3*(d.D.n0:ℤ)+4*((d.D.n1:ℤ)+(8*((d.D.Mg:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))+4/\ (3*(d.D.n1:ℤ)+2*((ucu.sK d.D):ℤ)+16*(d.D.n3:ℤ)+2*(AOM.card:ℤ)<=1536+(8*((d.D.Mg:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176) \/93*(d.D.n1:ℤ)+32*(2*((ucu.sK d.D):ℤ)+16*(d.D.n3:ℤ)+4*(AOM.card:ℤ))<=35*(8*((d.D.Mg:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (ASX:tax d.D=den.natDegree)
  (rho:K[X]) (pn:rho≠0) (away:∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0)
  (B9P:u9X d.D rho.natDegree)
  (KG:Finset K) (GWD:KG.card<=1000000000*q)
  (units:∀ t∈S,t ∉ KG->IsCoprime rho (((ZG f.F t).coeff 1).eval (P t)))
  (FEm:u3b f den rho):
  u3a Kc Kl q S P Az:=by
 have C8x:∀ i,d.D.k i<=3:=fun i=>d.orders.symm ▸ US i
 obtain ⟨c0,c1,_,c3⟩:=ueQ d US
 have FJ8:ucu.VF f=yY d.D:=ucu.uss d
 have BGV:(three f).card=count f.k 3:=rfl
 have FnE:(d.D.Mg-5242874)+2*(d.D.n0+d.D.n1)<=531402:=by
  rw[d.weight,c0,c1];exact Sk
 have EzS:yY d.D+3*d.D.n3<=289413:=by
  rw[<-FJ8,c3,<-BGV];exact BdH
 obtain ⟨B,_,countB,common⟩:=B9P
 have hZ:=uqc.IEM s mid C8x R T normal B common
 have hwD:5242874<=d.D.Mg:=by rw[d.weight];exact ACs
 have F8y:tax d.D<=rho.natDegree+d.D.n0+BW8 d.D+yY d.D+d.D.n3+B.card:=countB
 have GYL:(d.D.gj 2).natDegree<=d.D.Mg-5242874:=by
  have h:=d.D.uh3 2
  have hw5:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
  rw[hw5] at h
  have AQ2:d.D.Mg+1-5242875=d.D.Mg-5242874:=Nat.succ_sub_succ d.D.Mg 5242874
  exact AQ2 ▸ h
 have hzt:tax d.D<=d.D.Mg-5242874:=by
  have BSg:(Px (d.D.gj 2)).natDegree<=(d.D.gj 2).natDegree:=by
   obtain ⟨g,gn,_,fact⟩:=udk.u6m (d.D.gj 2) d.D.ucc
   have hdn:Px (d.D.gj 2)≠0:=fun h=>d.D.ucc (by simpa [h] using fact.symm)
   have hd:=congrArg Polynomial.natDegree fact
   rw[Polynomial.natDegree_mul gn hdn] at hd
   omega
  exact BSg.trans GYL
 have A4y:uxV (A88 d den.natDegree) rho.natDegree:=by
  apply Jhw (A88 d den.natDegree) rho.natDegree B.card
  .exact Int.natCast_nonneg _
  .simp only[A88,d.weight];omega
  .simp only[A88];rw[d.weight];omega
  .simp only[A88];exact Int.natCast_nonneg _
  .simp only[A88];exact Int.natCast_nonneg _
  .simp only[A88];exact Int.natCast_nonneg _
  .simp only[A88];exact Int.natCast_nonneg _
  .simp only[A88];exact Int.natCast_nonneg _
  .exact Int.natCast_nonneg _
  .simp only[A88];exact_mod_cast u0L d.D
  .simp only[A88];omega
  .simp only[A88,<-ASX];rw[d.weight] at hzt ⊢;omega
  .simp only[A88,<-ASX];unfold yY BW8 at F8y;omega
  .simp only[A88]
   have hw:5242874<=d.D.Mg:=by rw[d.weight];exact ACs
   have h1:((d.D.Mg-5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)<=531402:=by
    exact_mod_cast FnE
   rwa [Nat.cast_sub hw] at h1
  .unfold ujF.CLg at deriv
   simp only[A88,d.weight,c0,c1]
   omega
  .exact LN B common
  .simp only[A88];unfold yY at EzS;exact_mod_cast EzS
 have A5i:=HCh hq f height d US den red rho ALl A4y
 have hH:UT q f.F<=q*uc0.AAq:=
  height.trans (by simpa only [Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide:42<=uc0.AAq))
 have hwf:wY-1<=f.WF:=(by decide:wY-1<=5242874).trans ACs
 obtain ⟨Q,Eold,qn,qd,lossOld,AAq,wt,ord,Bx1⟩:=
  JpX uc0 rfl (by decide) (by decide) (ulZ f) 1173
   f CXL den red hH hwf rho pn away FEm
   (by rw[show 2*1173=2346 by decide];exact A5i)
 have qd':Q.natDegree<=15874:=qd.trans (by decide:uc0.J+4*uc0.s<=15874)
 let E:=Eold ∪ KG
 have Gb7:E.card<=2097152*(42*q)+1000000000*q:=
  (Finset.card_union_le Eold KG).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) GWD)
 have Bhh:∀ j a,((Q.coeff j).coeff a).natDegree<=569110072*q:=by
  intro j a
  have h2:q*uc0.AAq+uc0.s*UT q f.F<=569110072*q:=by
   change q*569011540+2346*UT q f.F<=569110072*q;omega
  exact (AAq j a).trans h2
 have Ern:(ex2 f).card=ucu.VF f:=by
  have oY:ujU d.D=ex2 f:=(ICr d).2
  rw[<-oY,urY]
  exact (ucu.uss d).symm
 have hms:(∑ i,ATl uc0 f i)=898*(regular f).card+275*(ex2 f).card:=by
  exact Jhy _ _ _ _ (JpU uc0 rfl f US)
 have IdG:uc0.base=2072:=by decide
 have hw1:wY-1=1048574:=by decide
 have Bo9:(f.WF:ℤ)<=5557450/\((three f).card:ℤ)<=26215/\((ex2 f).card:ℤ)<=128000:=by
  have hb:=L6 d.D.Mg d.D.n0 d.D.n1 d.D.n3 (ucu.sK d.D) B.card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by unfold yY BW8 at F8y;omega) (LN B common)
  rw[d.weight] at hb
  have L5:(ex2 f).card=ucu.sK d.D:=by rw[Ern];exact FJ8
  rw[L5,BGV,<-c3];exact hb
 have FRz:(Vi Q wY:ℤ)+1796*((regular f).card:ℤ)<=
    2*(2072*(ACO:ℤ)+898*((regular f).card:ℤ)+275*((ex2 f).card:ℤ)+
       898*((three f).card:ℤ))-1+2346*((f.WF:ℤ)-1048574)+0:=by
  have hfl:1048574<=f.WF:=by omega
  rw[hw1] at wt
  have hs:=Int.ofNat_le.mpr wt
  push_cast [Nat.cast_sub hfl] at hs
  rw[K2 f ALl,<-Nat.cast_sum,hms] at hs
  push_cast at hs
  linarith only[hs]
 have Bhi:Vi Q wY<=16814915795:=by
  unfold ACO at FRz
  omega
 have Bhg:∀ t∈S,t ∉ E->BCHKSSubstitutionVanish.triEval Q t (P t)=0:=by
  intro t ht he
  obtain ⟨b⟩:=native t ht
  have pd:(P t).natDegree<=wY:=b.message ▸ b.D.Azg
  have eq:ABm (ZG f.F t) (P t)=0:=by
   rw[<-b.message,<-b.AV0]
   unfold ubY.Mt.F
   exact b.D.A1m
  have SP (i:I):i∈Az t↔(P t).eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval t:=by
   rw[udz,<-b.ARs,b.BR9,b.message,b.Atw]
  exact Bx1 t (fun h=>he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq SP
   (units t ht (fun h=>he (Finset.mem_union_right _ h))) (SOn uc0 rfl b US
     (BAu t ht) 0 (ulZ f) (floor t ht) (K2 f ALl))
 have BiU:∀ t∈S,(Vi Q wY:ℤ) -
   (∑ i∈Az t,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
   2*(2072:ℤ)*((Az t).card-(ACO:ℤ))<=265103923:=by
  intro t ht
  obtain ⟨b⟩:=native t ht
  have hg:VJ f.WF f.k (Az t)<=82994:=by have:=O1 t ht;omega
  have Bc0:=uld.uz9 b US
  have AdN:=Jp7 uc0 rfl rfl b US
   (fun i=>YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)) ord
  have Gb4:((ex2 f).card:ℤ)<=128000:=Bo9.2.2
  change (2*(2072:ℤ))*((Az t).card:ℤ)+2*(898:ℤ)*((three f).card:ℤ)+
   (2346:ℤ)*_<=_ at AdN
  exact L7 _ _ _ _ _ _ _ _ _ FRz AdN Bc0 hg Gb4
 exact ⟨Q,E,qn,qd',Gb7,Bhh,Bhi,Bhg,BiU⟩
theorem Dgp {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
  (height:UT q f.F<=42*q)
  (Sk:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=531402)
  (deriv:ujF.CLg f)
  (BdH:ucu.VF f+3*(three f).card<=289413)
  (A9d:(three f).card<=96471)
  (Axq:ujF.Geometry f)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ t∈S,Nonempty (yK f t (P t) (Az t)))
  (BAu:∀ t∈S,ACO<=(Az t).card)
  (U:Finset K) (sub:U⊆S)
  (floor:∀ t∈U,(0:ℤ)*0<=(0:ℤ)*VJ f.WF f.k (Az t))
  (O1:∀ t∈U,VJ f.WF f.k (Az t)<82995)
  {z:K} (hz:z∈S) (d:yK f z (P z) (Az z)) (low:A0F d)
  (s:Ra d.D) (mid:d.D.gj 1=0) (clean:DO9 f z)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map KT).eval (iV s)/KT (d.D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (LN:∀ AOM:Finset (AlgebraicClosure K),
   (∀ x∈AOM,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x)/\
    ((d.D.gj 2).map ucP.ι).eval x=0/\((d.D.gj 0).map ucP.ι).eval x=0) ->
   110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.Mg:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)<=20971520+690*(d.D.n3:ℤ)/\ 12*((d.D.Mg:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.Mg:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))<=8388608+160*(d.D.n3:ℤ)/\ 3*((d.D.Mg:ℤ)-5242874)<=3*(d.D.n0:ℤ)+4*((d.D.n1:ℤ)+(8*((d.D.Mg:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))+4/\ (3*(d.D.n1:ℤ)+2*((ucu.sK d.D):ℤ)+16*(d.D.n3:ℤ)+2*(AOM.card:ℤ)<=1536+(8*((d.D.Mg:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176) \/93*(d.D.n1:ℤ)+32*(2*((ucu.sK d.D):ℤ)+16*(d.D.n3:ℤ)+4*(AOM.card:ℤ))<=35*(8*((d.D.Mg:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (ASX:tax d.D=den.natDegree)
  (ZU:1000000<S.card):
  u3a Kc Kl q U P Az:=by
 let use (t:K) (ht:t∈S):yK f t (P t) (Az t):=
  if eq:t=z then eq ▸ d else (native t ht).some
 have anchor:use z hz=d:=by simp[use]
 have DgM:A0F (use z hz):=anchor.symm ▸ low
 have FV3:(use z hz).D.gj 1=0:=anchor.symm ▸ mid
 obtain ⟨AeX,ACX,sep⟩:=Finset.exists_mem_ne (s:=S) (by omega) z
 have Qm:2*(f.WF-5242874)<S.card:=by omega
 have many:UT q f.F+(f.WF-5242874)/3<S.card:=by rcases hq with rfl | rfl<;>omega
 obtain ⟨rho,mon,degree,simple,countSup,points⟩:=
  Jpi hq S P Az use hz ACX sep.symm DgM Axq clean FV3 Qm many den red
 rw[anchor] at degree countSup points
 have CXL:=d.generic_middle_zero clean mid
 obtain ⟨KG,X7,units⟩:=Jpj S P Az use z d CXL rho mon
  (fun x hx=>⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
 have Drn:=d.D.uh3 2
 change (d.D.gj 2).natDegree<=d.D.Mg+1-5242875 at Drn
 rw[d.weight] at Drn
 have dr:rho.natDegree<=428676:=by omega
 have cm:rho.natDegree*UT q f.F<=428676*(42*q):=Nat.mul_le_mul dr height
 have B1G:428676*(42*q)<=1000000000*q:=by
  rw[<-Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide)
 have away:∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0:=by
  intro i DQn
  have mapped:(rho.map (algebraMap K (AlgebraicClosure K))).eval
    (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i))=0:=by
   rw[eval_map_apply,DQn,map_zero]
  exact (points _ mapped).1 i rfl
 have Gzf:u3b f den rho:=by
  intro u Ex6 Acf
  exact Jph f den red CXL
   (ulZ f+2*1173*rho.natDegree) uc0.s (q*uc0.AAq) uc0.J 1173
   rho mon simple (fun x hx=>(points x hx).2.2) u Ex6 Acf
 have US:∀ i,f.k i<=3:=fun i=>d.orders ▸ low.Ajd i
 exact Jhx hq f ACs ALl height US Sk deriv BdH A9d U P Az
  (fun t ht=>native t (sub ht)) (fun t ht=>BAu t (sub ht)) floor O1 d s mid CXL R T normal LN den red ASX rho mon.ne_zero away
  countSup KG (X7.trans (cm.trans B1G)) (fun t ht=>units t (sub ht)) Gzf
end
end ProximityPrize.SubmissionBinaryLower.uACz
end
end UnitGroupOfZ45BigExteriorMoments6430
section UnitGateShort41
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (VJ)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (MG)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (Tg udz)
open udo (AQc)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
private theorem uvr {R:Type} [Fintype R] (m s b J T:ℕ)
  (lo:2*m<=J+s) (hi:b<=m) (n:ℕ) (g:R->ℕ)
  (cnt:Fintype.card R=n) (eq:∀j,g j=m):
  (∑j,Fintype.card (ubo.ATL (g j) s b J T))=
  n*(AEF m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  ubo.CRD m s b J T lo hi]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] Qc Sv
namespace uAZE
private theorem uow:
  PU 1048575 3665 23969 3666=
   ![6721611,16423136210,0,17220881839832645,47340204177699941105,0,0,0]:=
 AGC (by decide+kernel)
private theorem u2C:
  PU 1048575 3665 23969 23968=
   ![81138592,1044605359272,0,1095346920036553320,17623473271695349270860,0,0,0]:=AGB uow (by decide+kernel)
private theorem uox:
  PU 1048575 3665 23969 23969=
   ![81142257,1044693201992,0,1095439029709963040,17625680956347633439820,0,0,0]:=AG9 u2C (by decide+kernel)
private theorem uoy:
  AiE 1048575 3665 23969=
   (81142257,1044693201992,1095439029709963040,17625680956347633439820):=by
 rw[uj1,uox];rfl
private theorem uot:
  PU 1048575 3664 23964 3665=
   ![6717945,16409700320,0,17206793308193840,47288569709243720780,0,0,0]:=
 AGC (by decide+kernel)
private theorem u2B:
  PU 1048575 3664 23964 23963=
   ![81099966,1043885752478,0,1094592358450499186,17607644079902323371608,0,0,0]:=AGB uot (by decide+kernel)
private theorem uou:
  PU 1048575 3664 23964 23964=
   ![81103630,1043973552910,0,1094684423781772970,17609850241435637057600,0,0,0]:=AG9 u2B (by decide+kernel)
private theorem uov:
  AiE 1048575 3664 23964=
   (81103630,1043973552910,1094684423781772970,17609850241435637057600):=by
 rw[uj1,uou];rfl
private theorem uuX:
  Qc 8110 3665=194839675965/\Sv 8110 3665=1311048520903500:=
 ubt.O3 (by decide+kernel)
private theorem uuW:
  Qc 8110 3664=194796904625/\Sv 8110 3664=1310684685229210:=
 ubt.O3 (by decide+kernel)
private theorem uuT:
  Qc 8109 3664=194744180715/\Sv 8109 3664=1310202694232220:=
 ubt.O3 (by decide+kernel)
private theorem uuS:
  Qc 8488 3665=215299186596/\Sv 8488 3665=1501940376297348:=
 ubt.O3 (by decide+kernel)
private theorem uuR:
  Qc 8486 3664=215140544989/\Sv 8486 3664=1500468644957330:=
 ubt.O3 (by decide+kernel)
private theorem uuQ:
  Qc 8108 3664=194691464134/\Sv 8108 3664=1309720822096952:=
 ubt.O3 (by decide+kernel)
private theorem uuV:
  Qc 10136 3665=316736870236/\Sv 10136 3665=2552312015218180:=
 ubt.O3 (by decide+kernel)
private theorem uuU:
  Qc 10133 3664=316461860359/\Sv 10133 3664=2549351278744652:=
 ubt.O3 (by decide+kernel)
noncomputable def ufJ {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):ℕ:=
 16220*ACO+756*(regular f).card+0*235680+4052*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def jQ {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 if f.k i=0 then 8110
 else if f.k i=1 then 8110
 else if f.k i=2 then (if i∈regular f then 8488 else 8110)
 else 10136
noncomputable def ufg {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 if i∈regular f then 378 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (Qc m 3665:ℤ)*(T+1)-q*Sv m 3665 -
  ((Qc (m-k) 3664:ℤ)*((T:ℤ)-H+1)-q*Sv (m-k) 3664)
def uhE (q T H:ℕ) (n₀ LG Lc ABk nX:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 8110 0+
 (LG:ℤ)*uc6 q T H 8110 1+
 (nX:ℤ)*uc6 q T H 8110 2+
 (ABk:ℤ)*uc6 q T H 8488 2+
 (Lc:ℤ)*uc6 q T H 10136 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ LG Lc ABk nX:ℕ):ℤ:=
 let T:=443843791*q
 ((W+1)*(((T:ℤ)+1)*81142257-q*1044693201992) -
  (((T:ℤ)+1)*1095439029709963040-q*17625680956347633439820)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*81103630-q*1043973552910) -
  (((T:ℤ)-H+1)*1094684423781772970-q*17609850241435637057600)) -
 2*(uhE q T H n₀ LG Lc ABk nX+
  (ABk:ℤ)*(AEF 8488 3665 378 23968:ℤ)*((T:ℤ)+3665*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ LG Lc nX:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -11481277069558211816690+35996298710612050*t+93596542974938280*n₀+46795146669998820*LG-43087522032445748*Lc+255989639052*nX
  else
   -11480876478873488000642+35996295304259590*t+93596960793136896*n₀+46795568917005876*LG-43083521530360868*Lc+682664838912*nX
 else
  if upper=false then
   -22962554113252752962076+71992597340120470*t+187193085738995578*n₀+93590293234564478*LG-86175043967812008*Lc+511979278104*nX
  else
   -22961752931883305329980+71992590527415550*t+187193921375392810*n₀+93591137728578590*LG-86167042963642248*Lc+1365329677824*nX
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t:ℤ) (n₀ LG Lc ABk nX:ℕ) (partition:n₀+LG+Lc+ABk+nX=2097152):
  ueB q (16220*ACO-1+756*(ABk:ℤ)+0*(235680-t)+4052*(Lc:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ LG Lc ABk nX=
  ug6 q upper t n₀ LG Lc nX:=by
 have part:(ABk:ℤ)=2097152-(n₀:ℤ)-LG-Lc-nX:=by omega
 rcases hq with rfl | rfl<;>cases upper<;>
  norm_num[ueB,ug6,uhE,uc6,AEF,ACO,
   uuX.1,uuX.2,uuW.1,uuW.2,
   uuT.1,uuT.2,
   uuS.1,uuS.2,uuR.1,uuR.2,
   uuQ.1,uuQ.2,
   uuV.1,uuV.2,uuU.1,uuU.2,part]<;>
  ring
private theorem usC (q:ℕ) (W WF:ℤ) (H n₀ LG Lc ABk nX:ℕ)
  (hp:0<q) (hi:H<=42*q)
  (p0:0<ueB q W WF 0 n₀ LG Lc ABk nX)
  (p1:0<ueB q W WF (42*q) n₀ LG Lc ABk nX):
  0<ueB q W WF H n₀ LG Lc ABk nX:=by
 have eq:(42*(q:ℤ))*ueB q W WF H n₀ LG Lc ABk nX=
   ((42*(q:ℤ))-H)*ueB q W WF 0 n₀ LG Lc ABk nX+
   (H:ℤ)*ueB q W WF (42*q) n₀ LG Lc ABk nX:=by
  unfold ueB uhE uc6
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*ueB q W WF H n₀ LG Lc ABk nX<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ):=Int.natCast_nonneg H
 have h2:0<=42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 .have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 .have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def ulO (q:ℕ) (t n₀ LG Lc nX:ℤ):Prop:=
 0<ug6 q false t n₀ LG Lc nX/\
 0<ug6 q true t n₀ LG Lc nX
theorem usD (q:ℕ) (hq:q=1\/q=2)
  (t n₀ LG Lc nX:ℕ) (h3:Lc<=t) (hv:Lc<=96471) (A01:¬ulO q t n₀ LG Lc nX):
  1000*t+1300*(2*n₀+LG)<=318958000+1197*Lc:=by
 have result:1000*t+1300*(2*n₀+LG)<=318958000+1197*Lc:=by
  unfold ulO at A01
  push Not at A01
  by_cases h0:0<ug6 q false t n₀ LG Lc nX
  .have h1:=A01 h0
   rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
  .have h1:ug6 q false t n₀ LG Lc nX<=0:=le_of_not_gt h0
   rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
 exact result
def uj2 (Kc Kl:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:Nd (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=38628/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=443997721*q)/\
  Vi Q wY<=41285532731/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(Vi Q wY:ℤ) -
   (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
   2*(8110:ℤ)*((Az z).card-(ACO:ℤ))<=340474835)
private theorem un8 (W q T:ℕ) (h:1048575*23968<=W) (r:q*23968<=T+1):
  (AUh 1048575 W 3665 q T 23968 1:ℤ)=
   ((W:ℤ)+1)*(((T:ℤ)+1)*81142257-q*1044693201992) -
    (((T:ℤ)+1)*1095439029709963040-q*17625680956347633439820):=by
 have ss:=ulF 1048575 W 3665 q T 23968 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[uoy] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
  (h:1048575*23963<=W-WF) (r:q*23963<=T-H+1):
  (AUh 1048575 (W-WF) 3664 q (T-H) 23963 2:ℤ)=
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*81103630-q*1043973552910) -
    (((T:ℤ)-H+1)*1094684423781772970-q*17609850241435637057600):=by
 have cs:=ulF 1048575 (W-WF) 3664 q (T-H) 23963 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[uov] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
private theorem usG
  {K':Type} [Field K'] [CharP K' 2]
  {I' R':Type*} [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J:ℕ} (hw:1<w) (hs:1<=s) (hH:H<=T)
  (x:I' ↪ K') (y:I'->K'[X]) (hy:∀ i,(y i).natDegree<=q)
  (k m b:I'->ℕ) (reg:R'->I') (br:R'->ℕ)
  (AIv:Finset I') (extra:ℕ)
  (cover:∀ i∈AIv,∃ r,reg r=i/\br r=extra)
  (marks:∀ i,b i≠0 ->∃ r,reg r=i/\br r=b i)
  (fc:UK w WF 1->K'[X]) (F:Wa (Polynomial K'))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (ADE:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (A5d:AAE w F<=WF) (hwf:w-1<=WF)
  (Ai0:Irreducible (AZy F)) (total:totalDegree F=5)
  (Uu:(F.coeff 1).natDegree=4) (AY6:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (k i))
  (ATb:∀ i,∃ a b,a+b=k i/\AVm (localized (x i) (y i) fc) a b≠0)
  (AsU:∀ r,k (reg r)=2) (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (AN3:(∑ i,Fintype.card (sS (m i) s q T))+
    (∑ r,Fintype.card (ubo.ATL (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (AMF w (W-AAE w F) (s-1) q (T-UT q F) (J-5))<
   Fintype.card (AMF w W s q T J)+
    (∑ i,Fintype.card (sS (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:Nd (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<=J+4*s/\
   E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
   Vi Q w+2*extra*AIv.card<=W+s*(WF-(w-1))/\
   (∀ i,ALw (m i) (k i) s<=YJ Q (x i) (y i)+(if i∈AIv then 2*extra else 0))/\
   ∀ z ∉ E,∀ (P:K'[X]) (Az:Finset I'),P.natDegree<=w->ABm (ZG F z) P=0 ->
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈Az then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let JB:=W/(w-1)
 have BmV:Fintype.card (Aua Empty s JB T H Empty.elim)=0:=by
  simp only[Aua,Fintype.card_sigma,Fintype.sum_empty]
 have BmU:Fintype.card (AyE Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[AyE,Fintype.card_sigma,Fintype.sum_empty]
 have hae:
   (∑ i,Fintype.card (sS (m i) s q T))+
    (∑ r,Fintype.card (ubo.ATL (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (Aua Empty s JB T H Empty.elim)+
    Fintype.card (AMF w (W-AAE w F) (s-1) q (T-UT q F) (J-5))<
   Fintype.card (AMF w W s q T J)+
    (∑ i,Fintype.card (sS (m i-k i) (s-1) q (T-H)))+
    Fintype.card (AyE Empty s JB T H Empty.elim Empty.elim):=by
  rw[BmV,BmU,add_zero,add_zero]
  exact AN3
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty->I') br Empty.elim fc F heq height ADE slope inv Ai0 total AY6 ord ATb
  Empty.elim Empty.elim Empty.elim (fun x=>x.elim) (fun x=>x.elim)
  (fun x=>x.elim) (fun x=>x.elim) hae
 have deg:=udj.uq4 F (source q T u) s J (AY6 0) Uu.le td
 exact urR hw hs x y reg (Empty.elim:Empty->I')
  AIv extra k m b br Empty.elim Empty.elim cover (fun i hi=>Or.inl (marks i hi))
  fc F heq height ADE slope inv A5d hwf Uu ord AsU AsA
  u v n deg pr re Empty.elim (fun x=>x.elim) (fun x=>x.elim)
private theorem un7 {Kc Kl:I->K} {q:ℕ}
  (f:Model Kc Kl q) (T H:ℕ) (US:∀ i,f.k i<=3):
  let AVE:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
  (∑ i:I,uc6 q T H (jQ f i) (f.k i))=
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have AoV:∀ i:I,
   uc6 q T H (jQ f i) (f.k i)=
   (if i∈s0 then uc6 q T H 8110 0 else 0)+
   (if i∈s1 then uc6 q T H 8110 1 else 0)+
   (if i∈s2e then uc6 q T H 8110 2 else 0)+
   (if i∈s2r then uc6 q T H 8488 2 else 0)+
   (if i∈s3 then uc6 q T H 10136 3 else 0):=by
  intro i
  have hk:=US i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,jQ]
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,jQ]
  .by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,jQ]
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,jQ]
 simp only[AoV,Finset.sum_add_distrib,<-Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem un6 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (US:∀ i,f.k i<=3) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
  (Az:Finset I) (many:ACO<=Az.card) (ACC:three f ⊆ Az)
  (BJ1:0<=VJ f.WF f.k Az):
  ufJ f<∑ i:I,if i∈Az then 2*jQ f i else 2*ufg f i:=by
 have A4x (i:I):
   ((if i∈Az then 2*jQ f i else 2*ufg f i:ℕ):ℤ)=
    (if i∈regular f then (756:ℤ) else 0)+
    (if i∈three f then (4052:ℤ) else 0)+
    (if i∈Az then (16220:ℤ)+(if f.k i=0 then 0 else 0)+(if f.k i=1 then 0 else 0) else 0):=by
  have hk:=US i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  .interval_cases hki:f.k i
   .have nr:=notreg (by decide);simp[hA,nr,three,hki,jQ]
   .have nr:=notreg (by decide);simp[hA,nr,three,hki,jQ]
   .by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,jQ]
   .have nr:=notreg (by decide);simp[hA,nr,three,hki,jQ]
  .have n3:i ∉ three f:=fun h3=>hA (ACC h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,ufg]
 have ACa:((∑ i:I,if i∈Az then 2*jQ f i else 2*ufg f i:ℕ):ℤ)=
   756*((regular f).card:ℤ)+4052*((three f).card:ℤ)+16220*(Az.card:ℤ)+
   0*((Az.filter fun i=>f.k i=0).card:ℤ)+
   0*((Az.filter fun i=>f.k i=1).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[A4x,Finset.sum_add_distrib,<-Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 have ha3:(Az.filter fun i=>3<=f.k i).card=(three f).card:=by
  have heq:(Az.filter fun i=>3<=f.k i)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   have hk:=US i
   constructor
   .intro h;omega
   .intro h;exact ⟨ACC (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
  rw[heq]
 have EYR:(Az.filter fun i=>f.k i=0).card+(Az.filter fun i=>f.k i=1).card+
   (Az.filter fun i=>f.k i=2).card+(Az.filter fun i=>3<=f.k i).card=Az.card:=by
  have hp:∀ i∈Az,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0)+
    (if f.k i=2 then 1 else 0)+(if 3<=f.k i then 1 else 0)=1:=by
   intro i _;have:=US i;interval_cases f.k i<;>decide
  have hs:=Finset.sum_congr (s₁:=Az) rfl hp
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at hs
  exact hs
 have hG:VJ f.WF f.k Az=
   (f.WF:ℤ)-1048574+((Az.filter fun i=>f.k i=0).card:ℤ) -
    ((Az.filter fun i=>f.k i=1).card:ℤ)-3*((Az.filter fun i=>f.k i=2).card:ℤ) -
    5*((three f).card:ℤ):=by
  unfold VJ
  rw[ha3,show ((wY-1:ℕ):ℤ)=1048574 by decide]
  push_cast
  ring
 have hW:(ufJ f:ℤ)=
   16220*ACO-1+756*((regular f).card:ℤ)+
    0*(235680-((f.WF-5242874:ℕ):ℤ))+4052*((three f).card:ℤ):=by
  unfold ufJ ACO
  omega
 apply Int.ofNat_lt.mp
 rw[ACa,hW]
 rw[hG] at BJ1
 change (ACO:ℕ)<=Az.card at many
 have hA:(1476660:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have EYU:((Az.filter fun i=>f.k i=0).card:ℤ)+
   ((Az.filter fun i=>f.k i=1).card:ℤ)+((Az.filter fun i=>f.k i=2).card:ℤ)+
   ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw[<-ha3];exact_mod_cast EYR
 have Ciw:(ACO:ℤ)=1476660:=rfl
 rw[Ciw]
 have EeJ:((f.WF-5242874:ℕ):ℤ)=(f.WF:ℤ)-5242874:=by omega
 rw[EeJ]
 linarith only[BJ1,hA,EYU]
private theorem usE (wf nr Lc:ℕ) (CjP:5242874<=wf) (CjO:wf<=5671550)
  (hnr:2097152-245000-289412<=nr):
  let W:=16220*1476660+756*nr+0*235680+4052*Lc-0*(wf-5242874)-1
  1048575*23968<=W/\1048575*23963<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem usF (wf nr Lc Wq:ℕ) (CjP:5242874<=wf) (CjO:wf<=5671550)
  (EZt:Lc<=96471)
  (hwt:Wq+756*nr<=
   (16220*1476660+756*nr+0*235680+4052*Lc-0*(wf-5242874)-1)+
    3665*(wf-1048574)):
  Wq<=41285532731:=by
 omega
theorem usB {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
  (height:UT q f.F<=42*q) (US:∀ i,f.k i<=3)
  (h3:count f.k 3<=f.WF-5242874)
  (EOP:count f.k 0+count f.k 1<=245000+2*count f.k 3)
  (BdH:(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card+
   3*(three f).card<=289412)
  (A9d:(three f).card<=96471)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg:∀ z∈S,(P z).natDegree<=wY)
  (van:∀ z∈S,ABm (ZG f.F z) (P z)=0)
  (many:∀ z∈S,ACO<=(Az z).card)
  (agree:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
  (ACC:∀ z∈S,three f ⊆ Az z)
  (BJ1:∀ z∈S,0<=VJ f.WF f.k (Az z))
  (BbC:∀ z∈S,VJ f.WF f.k (Az z)<=92899):
  uj2 Kc Kl q S P Az \/
   (1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=318958000+1197*count f.k 3):=by
 let AVE:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 have BGV:(three f).card=count f.k 3:=rfl
 have AoV:count f.k 0+count f.k 1+count f.k 3+(regular f).card+AVE.card=2097152:=by
  have hp:∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0)+
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0)+
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i
   have hk:=US i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   .simp[notreg (by decide)]
   .simp[notreg (by decide)]
   .by_cases hr:i∈regular f<;>simp[hr]
   .simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.AsL] at hs
  have BLY:(Finset.univ.filter fun i:I=>i∈regular f)=regular f:=by ext i;simp
  rw[BLY] at hs
  exact hs
 by_cases A4y:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) AVE.card
 .left
  let H:=UT q f.F
  let T:=443843791*q
  let W:=ufJ f
  have BHB:(W:ℤ)=
    16220*ACO-1+756*((regular f).card:ℤ)+
    0*(235680-((f.WF-5242874:ℕ):ℤ))+4052*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,ACO]
   rw[BGV]
   omega
  have Bo8:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have hp0:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card:=by
   have he:=unk q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card AoV
   rw[ite_eq_right Bool.false_ne_true,<-BHB,zero_mul,Bo8] at he
   exact he.symm ▸ A4y.1
  have hp1:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card:=by
   have he:=unk q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card AoV
   rw[ite_eq_left rfl,<-BHB,Bo8] at he
   exact he.symm ▸ A4y.2
  have AGG:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card
    (by rcases hq with rfl | rfl<;>decide) height hp0 hp1
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have EXe:AVE.card+3*count f.k 3<=289412:=by rw[<-BGV];exact BdH
  have ByC:2097152-245000-289412<=(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card ACs ALl ByC
  have hrt:q*23968<=T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*23963<=T-H+1:=by rcases hq with rfl | rfl<;>omega
  have AxE (i:I):
    uc6 q T H (jQ f i) (f.k i)=
     (Fintype.card (sS (jQ f i) 3665 q T):ℤ) -
      Fintype.card (sS (jQ f i-f.k i) 3664 q (T-H)):=by
   have hd:jQ f i<=10136:=by unfold jQ;split_ifs<;>omega
   have hr1:q*(3665+2*jQ f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(3664+2*(jQ f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (jQ f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=udb (jQ f i) 3665 q T hr1
   have b:=udb (jQ f i-f.k i) 3664 q (T-H) hr2
   unfold uc6
   zify [hT] at a b
   linarith only[a,b]
  have BPj:=(uki wY W 3665 q T 23968 (by decide) hsr).1
  have BY0:=(uki wY (W-f.WF) 3664 q (T-H) 23963 (by decide) hcr).2
  have hse:=un8 W q T hsr hrt
  have hce:=un5 W f.WF q T H hWle hT hcr hrc
  let R:=↥(regular f)
  have BO6:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):jQ f r.val=8488:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[jQ,hr,r.property]
  have B4t:
    (∑ r:R,Fintype.card (ubo.ATL (jQ f r.val) 3665 378 23968 (T+3665*H)))=
     (regular f).card*(AEF 8488 3665 378 23968*(T+3665*H+1)):=by
   exact uvr 8488 3665 378 23968 (T+3665*H) (by decide)
    (by decide) _ (fun r:R=>jQ f r.val) BO6 hRdepth
  have A5i:
    (∑ i,Fintype.card (sS (jQ f i) 3665 q T))+
     (∑ r:R,Fintype.card (ubo.ATL (jQ f r.val) 3665 378 23968 (T+3665*H)))+
     Fintype.card (AMF wY (W-AAE wY f.F) 3664 q (T-H) 23963)<
    Fintype.card (AMF wY W 3665 q T 23968)+
     ∑ i,Fintype.card (sS (jQ f i-f.k i) 3664 q (T-H)):=by
   rw[f.fw,B4t]
   have ASi:(AUh wY (W-f.WF) 3664 q (T-H) 23963 2:ℤ)+
     2*((∑ i,uc6 q T H (jQ f i) (f.k i))+
      ((regular f).card:ℤ)*(AEF 8488 3665 378 23968:ℤ)*((T:ℤ)+3665*H+1))<
     (AUh wY W 3665 q T 23968 1:ℤ):=by
    rw[un7 f T H US]
    change (AUh 1048575 (W-f.WF) 3664 q (T-H) 23963 2:ℤ)+_<
     (AUh 1048575 W 3665 q T 23968 1:ℤ)
    rw[hse,hce]
    unfold ueB at AGG
    dsimp only[T,H,W,AVE] at AGG ⊢
    linarith only[AGG]
   simp only[AxE,Finset.sum_sub_distrib,<-Nat.cast_sum] at ASi
   have BHC:(((regular f).card*(AEF 8488 3665 378 23968*(T+3665*H+1)):ℕ):ℤ)=
     ((regular f).card:ℤ)*(AEF 8488 3665 378 23968:ℤ)*((T:ℤ)+3665*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,ZJ,BCL,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=3665) (q:=q) (T:=T) (H:=H) (J:=23968)
   (by decide) (by decide) hT BinaryIRSProfile.domain (Tg Kc Kl q)
   (ubx.ugF Kc Kl q) f.k (jQ f) (ufg f)
   (Subtype.val:R->I) (fun _=>378) (regular f) 378
   (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=>by
    by_cases hr:i∈regular f
    .exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    .exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.BCh
   (urD f.F f.slope (f.degree 0) f.Uu) f.Uu f.degree f.ord f.ATb
   (fun r=>(Finset.mem_filter.mp r.property).2.1)
   (fun r=>(Finset.mem_filter.mp r.property).2.2) A5i
  have B5C:E.card<=2097152*(42*q):=by
   have Bdq:Fintype.card R<=2097152:=by
    rw[BO6];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.AsL)
   exact ZJ.trans (Nat.mul_le_mul Bdq height)
  have Bhh:∀ j a,((Q.coeff j).coeff a).natDegree<=443997721*q:=by
   intro j a
   have:T+3665*H<=443997721*q:=by dsimp only[T,H];omega
   exact (BCL j a).trans this
  have Bhi:Vi Q wY<=41285532731:=by
   have h1:Vi Q wY+756*(regular f).card<=
     W+3665*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (Vi Q wY) ACs ALl A9d h1
  have Bhg:∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=>by rw[udz];exact agree z hz i)
    (un6 f US ACs ALl (Az z) (many z hz) (ACC z hz) (BJ1 z hz))
  have BiU:∀ z∈S,(Vi Q wY:ℤ) -
    (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(8110:ℤ)*((Az z).card-(ACO:ℤ))<=340474835:=by
   intro z hz
   have hsite (i:I):
     (16220:ℤ)+3665*ucU.charge (f.k i)+
      (if i∈three f then (4052:ℤ) else 0)<=
      YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):=by
    have o:=ord i
    have hk:=US i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
    unfold ALw jQ at o
    unfold ucU.charge
    rw[min_eq_left hk]
    interval_cases h:f.k i
    .have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    .have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    .by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    .have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   have A02:=Finset.sum_le_sum (fun i (_:i∈Az z)=>hsite i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (ACC z hz),
    Finset.sum_const,Finset.sum_const,<-Finset.mul_sum] at A02
   simp only[nsmul_eq_mul] at A02
   have hcg:=urQ f US (Az z)
   have hgg:=BbC z hz
   rw[<-hcg] at hgg
   have hfl:wY-1<=f.WF:=f.lower
   have BbD:(Vi Q wY:ℤ)+756*((regular f).card:ℤ)<=
     (16220*ACO-1+756*((regular f).card:ℤ)+
      0*(235680-((f.WF-5242874:ℕ):ℤ))+4052*((three f).card:ℤ))+
     3665*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[BHB,<-BGV,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at A02 ⊢
   change _<=(340474835:ℤ)
   dsimp only[ACO] at BbD ⊢
   omega
  exact ⟨Q,E,qn,qd.trans (by decide),B5C,Bhh,Bhi,Bhg,BiU⟩
 .right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) AVE.card h3 A9d A4y
end uAZE
end ProximityPrize.SubmissionBinaryLower.ueX
end UnitGateShort41
