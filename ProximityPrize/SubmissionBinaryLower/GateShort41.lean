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
local notation (priority := high) "X" => Polynomial.X
def uus:Fin 8->ℕ:=![15231132,67287334791,2153329667,0xfaaa20251f825e,0x1455946a4a253b636f,0xf020d2ab1ec31766,0xf020e51f423,2526395064341]
private lemma uAPq:
  affineMoments 1048575 2346 6490 2347 = ![2755378,4309411192,0,4518738685945804,0x6e5aa5cf799c408d,0,0,0]:=
 uel' (by decide +kernel)
private lemma uAPr:
  affineMoments 1048575 2346 6490 6491 = ![12479274,47274446704,0,0xb01c5ecd145874,0xc0365e00cfb73b5c5,0,0,0]:=udB_m uAPq (by decide +kernel)
lemma uDbV:
  affineMoments 1048575 2346 6490 8837=uus:=udB_t uAPr (by decide +kernel)
def uuG:Fin 8->ℕ:=![15215259,67179173697,2150577809,0xfa42f9a8c20b07,0x144a389989f93e0955,0xefae362bba8334e2,0xefae4897337,2522091156865]
private lemma uAEA:
  affineMoments 1048575 2345 6486 2346 = ![2753031,4303905130,0,4512965169737185,0x6e2a870177bffcff,0,0,0]:=
 uel' (by decide +kernel)
private lemma uAEB:
  affineMoments 1048575 2345 6486 6486 = ![12463401,47180044900,0,0xafc257835af071,0xbfaf3573e9c7f400f,0,0,0]:=udB_m uAEA (by decide +kernel)
private lemma uAEC:
  affineMoments 1048575 2345 6486 6487 = ![12465746,47195254570,0,0xafd0d8cea8ebf7,0xbfc62d7088641d513,0,0,0]:=udB_s uAEB (by decide +kernel)
private lemma uAED:
  affineMoments 1048575 2345 6486 8831 = ![15215258,67179164866,2150575464,0xfa42f780d236af,0x144a384f2a4f1001ad,0xefae226be6a31aca,0xefae34d75e0,2522085657840]:=udB_t uAEC (by decide +kernel)
lemma uBeI:
  affineMoments 1048575 2345 6486 8832=uuG:=udB_s uAED (by decide +kernel)
lemma uCCL (t n₀ n₁ v E z r B:ℤ)(d:0<=n₀)(e:0<=n₁)(j:0<=v)(g:0<=E)(i:0<=r)(h:0<=B)(upper:t<=428636)(f:z<=t)(b:z<=r+n₀+v+E+n₁+B)(a:110*n₀+175*n₁+85*(8*t+12*n₀+7*n₁-2097176)<=20971520+690*v /\ 12*t+20*n₀+21*(n₁+(8*t+12*n₀+7*n₁-2097176))<=8388608+160*v /\ 3*t<=3*n₀+4*(n₁+(8*t+12*n₀+7*n₁-2097176))+4 /\ (3*n₁+2*E+16*v+2*B<=1536+(8*t+12*n₀+7*n₁-2097176) \/ 93*n₁+32*(2*E+16*v+4*B)<=35*(8*t+12*n₀+7*n₁-2097176)))(c:2097176+16*v+E+4*B<=8*t+12*n₀+7*n₁):
  0 < -0x84a1fe683655655d31+9040135967251776*t+0x3afb0fd0800342*n₀+8275795979107538*n₁-9227367072788114*v+586840838758154*E-0x5cf07ac1be499*z+0x5cd58135f5c06*r /\
  0 < -0x84a9be8b8e6242ae23+9040135404287193*t+0x3afb3a3d33e716*n₀+8275978709941198*n₁-9226774775133844*v+586661934035738*E-0x5cf1a32eec78e*z+0x5cbd28f31c608*r /\
  0 < -0x84acf00ffa116ca1dc+9040055832908260*t+0x3afb64d0e4c2fe*n₀+8276161576409014*n₁-9226774775133844*v+586788800193254*E-0x5cef51f37602a*z+0x5cb9af19ffe04*r /\
  0 < -0x10943fcccadec1d628e+0x403be959310fe5*t+0x75f61f9f55ab4c*n₀+0x3acd95ce4e7074*n₁-0x41907ba03ee396*v+0x42b750f68ab7c*E-0xb9e0f580dcbc0*z+0xb9ab02694c3c4*r /\
  0 < -0x109537d135e05d80472+0x403be91614bf17*t+0x75f67478bd72f4*n₀+0x3acdeae584ee6c*n₁-0x418f67d0dcf39a*v+0x42b21c04dd39c*E-0xb9e3465b391aa*z+0xb97a51e3997c8*r /\
  0 < -0x10959e01c35642bebe4+0x403bc4086ef92d*t+0x75f6c9a01f2ac4*n₀+0x3ace400ce6a63c*n₁-0x418f67d0dcf39a*v+0x42b5cd3edb334*E-0xb9dea3e44c2e2*z+0xb9735e31607c0*r:=by
 rcases a with ⟨room,space,location,hits|hits⟩<;>refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
abbrev uc0:Plan:=⟨2970,2346,898,6490,0,594153751,0,0,275,0⟩
def u7Y (q:ℕ):CapWitness:=
 ⟨true,971,10981030265,98,125,427960,9971289581,(if q=1 then 20950222694 else 36915881245),0,0⟩
def uiF (q:ℕ)(c:Fin 3):ℕ:=![5*q,42*q,42*q] c
def uiG (q:ℕ)(c:Fin 3):ℕ:=![0,0,37*q] c
private lemma uA3W:
  rankKerD 2071 2345=6513908016/\localMoment 2071 2345=0xdc69ce108d2:=
 ubt.ubs' (by decide +kernel)
private lemma uA3X:
  rankKerD 2072 2345=6520914484/\localMoment 2072 2345=0xdcb517a54e6:=
 ubt.ubs' (by decide +kernel)
private lemma uA3Y:
  rankKerD 2072 2346=6523062112/\localMoment 2072 2346=0xdcd2e85f416:=
 ubt.ubs' (by decide +kernel)
private lemma uA3Z:
  rankKerD 2345 2345=8602308890/\localMoment 2345 2345=21429157395695:=
 ubt.ubs' (by decide +kernel)
private lemma uA3a:
  rankKerD 2347 2346=8621577762/\localMoment 2347 2346=21491572290903:=
 ubt.ubs' (by decide +kernel)
private lemma uA3j:
  rankKerD 2967 2345=14642523833/\localMoment 2967 2345=42108093947717:=
 ubt.ubs' (by decide +kernel)
private lemma uA3k:
  rankKerD 2968 2345=14653696036/\localMoment 2968 2345=42149405907098:=
 ubt.ubs' (by decide +kernel)
private lemma uA3l:
  rankKerD 2970 2346=14680661450/\localMoment 2970 2346=42251734922090:=
 ubt.ubs' (by decide +kernel)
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
lemma uAEy:
  (∑ i:Fin 1173,(uc0.J+3*uc0.s+2*i.val+1))=umj:=by
 have c (a:ℕ):(∑ i:Fin 1173,(a+2*i.val+1))=1173*(a+1)+2*(1173*1172/2):=by
  have d (i:Fin 1173):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only[d,Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw[Finset.sum_fin_eq_sum_range]
  have b:(∑ i∈Finset.range 1173,if h:i<1173 then (⟨i,h⟩:Fin 1173).val else 0) =
    ∑ i∈Finset.range 1173,i:=by
   apply Finset.sum_congr rfl;intro i hi;simp[Finset.mem_range.mp hi]
  rw[b,Finset.sum_range_id];omega
 rw[c];decide
private lemma uxM (n:ℕ)(a b c:ℤ):
  6*(∑ i∈Finset.range n,(a+b*(i:ℤ)+c*(i:ℤ)*(i:ℤ))) =
   6*(n:ℤ)*a+3*(n:ℤ)*((n:ℤ)-1)*b +
    (n:ℤ)*((n:ℤ)-1)*(2*(n:ℤ)-1)*c:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private lemma u81 (s J T H depth d:ℕ):
  usa s J T H depth d =
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*d))*((T:ℤ)+1) +
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*i+J+5*i+1)))*(H:ℤ):=by unfold usa;rw[Finset.sum_mul,Finset.sum_mul,<- Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro i _;ring
private lemma uDhn:
  (∑ i∈Finset.range 275,(((((2346:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=720775:=by
 have h:=uxM 275 2347 2 0
 have a:(∑ i∈Finset.range 275,(((((2346:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ)))) =
   ∑ i∈Finset.range 275,((2347:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[a]
 generalize (∑ i∈Finset.range 275,((2347:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h;omega
private lemma uDho:
  (∑ i∈Finset.range 275,
   (((((2346:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((6490+2346:ℕ):ℤ)+5*i+1)))) =
   6982762325:=by
 have h:=uxM 275 20740439 31756 12
 have a:(∑ i∈Finset.range 275,
   (((((2346:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((6490+2346:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 275,((20740439:ℤ)+(31756:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[a]
 generalize (∑ i∈Finset.range 275,((20740439:ℤ)+(31756:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h;omega
def rebate75:Fin 6->ℤ:=![0,0,0,47500818581,0,0]
def uie (q H:ℕ)(n:Fin 6->ℤ):ℤ:=
 let T:ℤ:=q*uc0.seed
 ∑ c,n c*((ukW c).1*(T+1)+(ukW c).2.1*H+(ukW c).2.2*q +
  ukY c*(T+(uc0.s:ℤ)*H+1)-rebate75 c*q +
  ukw c*(T+1)+ukx c*H)
lemma uAEc (q H:ℕ)(n:Fin 6->ℕ):
  uxv uc0 q H n=uie q H (fun c=> n c):=by
 unfold uxv uie;apply Finset.sum_congr rfl;intro c _
 have b:primaryDebt uc0 q H c =
   (ukW c).1*(q*uc0.seed+1) +
   (ukW c).2.1*H+(ukW c).2.2*q:=by
  fin_cases c <;>
   norm_num[primaryDebt,ukW,uc0,Plan.base,classOrder,classPrimary,classMiss,
    uA3W.1,uA3W.2,
    uA3X.1,uA3X.2,
    uA3Y.1,uA3Y.2,
    uA3Z.1,uA3Z.2,
    uA3a.1,uA3a.2,
    uA3j.1,uA3j.2,
    uA3k.1,uA3k.2,
    uA3l.1,uA3l.2] <;>
   ring
 have d:regularDebt uc0 q H c =
   ukY c*(q*uc0.seed+(uc0.s:ℤ)*H+1)-rebate75 c*q:=by
  fin_cases c
  .simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice]
  .simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice,Plan.base,classPrimary,classMiss]
   exact Fintype.card_eq_zero_iff.mpr ⟨fun a=>Fin.elim0 a.1.1⟩
  .simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice]
  .change (Fintype.card (ubo.TightTests 2970 2346 898 6490 q
    (q*594153751+2346*H)):ℤ)=3407012*((q:ℤ)*594153751+2346*H+1)-47500818581*q
   have ct:=ubo.uvV 2970 2346 898 6490 q (q*594153751+2346*H) (by decide) (by decide) (by omega)
   rw[show ubo.usd 2970 2346 898 6490=285004911486 by decide] at ct
   generalize Fintype.card (ubo.TightTests 2970 2346 898 6490 q (q*594153751+2346*H))=nn at ct ⊢
   clear*-ct
   zify at ct
   norm_num at ct ⊢;linarith only[ct]
  .simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice]
  .simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice]
 have ht:unv uc0 q H c =
   ukw c*(q*uc0.seed+1)+ukx c*H:=by
  fin_cases c
  .simp[unv,ukw,ukx]
  .simp[unv,ukw,ukx]
  .simp[unv,ukw,ukx,usa]
  .simp[unv,ukw,ukx]
  .change usa 2346 (6490+2346) (q*594153751) H 275 1 =
    720775*((q:ℤ)*594153751+1)+6982762325*H
   rw[u81,uDhn,uDho]
   push_cast;ring
  .simp[unv,ukw,ukx]
 rw[b,d,ht];ring
def unW (a:ℤ)(n:Fin 6->ℤ):ℤ:=
 2*(2072*(A6430:ℤ)+(∑ c,n c*classMiss uc0 c)+898*n 5+
  0*(0+1048574-a))-1
def ukX (q H h:ℕ)(a:Profile):ℤ:=
 let W:=unW a.wf a.counts;let T:ℤ:=q*uc0.seed
 momentFormula uus W T q h a.tau 1 -
  momentFormula uuG (W-a.wf) (T-H) q h a.tau 2 -
  2*uie q H a.counts
def ukQ (q H h:ℕ):ℤ:=
 let T:ℤ:=q*uc0.seed
 2346*(umU uus T q h -
     umU uuG (T-H) q h) -
 2*(umj:ℤ)*(T+(uc0.s:ℤ)*H+1)
def uf6 (q H h:ℕ)(a:Profile)(r:ℤ):ℤ:=
 ukX q H h a+ukQ q H h*r
def uxV (a:Profile)(r:ℤ):Prop:=
 let W:=unW a.wf a.counts+2346*r
 1048575*((uc0.J:ℤ)+uc0.s)+a.tau*uc0.s<= W /\
 1048575*((uc0.J:ℤ)+uc0.s-5)+a.tau*(uc0.s-1)<= W-a.wf /\
 ∀ q:ℕ,q=1\/q=2 -> ∀ c:Fin 3,
  0<uf6 q (uiF q c) (uiG q c) a r
lemma uAE0 (a:Profile)(r B:ℤ)(o:0<= B)(upper:a.wf<=5671510)(y:0<= a.wf-5242874)(j:0<= a.n0)(k:0<= a.n1)(s:0<= a.n3)(m:0<= a.e2)(_hf:0<= a.e1)(p:0<= r)(h:a.e1<= a.n1)(n:2097176+16*a.n3+a.e2+4*B<=8*(a.wf-5242874)+12*a.n0+7*a.n1)(l:a.tau<= a.wf-5242874)(g:a.tau<= r+a.n0+a.n3+a.e2+a.e1+B)(w:(a.wf-5242874)+2*(a.n0+a.n1)<=531401)(v:1000*(a.wf-5242874)+1360*(a.n0+a.n1)<334947001+1053*a.n3)(f:110*a.n0+175*a.n1+85*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)<=20971520+690*a.n3 /\ 12*(a.wf-5242874)+20*a.n0+21*(a.n1+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))<=8388608+160*a.n3 /\ 3*(a.wf-5242874)<=3*a.n0+4*(a.n1+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))+4 /\ (3*a.n1+2*a.e2+16*a.n3+2*B<=1536+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176) \/ 93*a.n1+32*(2*a.e2+16*a.n3+4*B)<=35*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)))(x:a.e2+3*a.n3<=289413):
  uxV a r:=by
 set t:ℤ:=a.wf-5242874
 have e:a.wf=t+5242874:=by dsimp[t];ring
 have d:unW a.wf a.counts =
   9885764031-1796*(a.n0+a.n1)-1246*a.e2+0*(5481914-a.wf+2*a.n3):=by
  unfold unW Profile.counts classMiss uc0 A6430
  rw[Fin.sum_univ_six]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine ⟨?_,?_,?_⟩
 ·
  dsimp only
  rw[d]
  change 1048575*((6490:ℤ)+2346)+a.tau*2346<=_
  rcases f with ⟨room,space,location,hits|hits⟩<;>linarith
 ·
  dsimp only
  rw[d,e]
  change 1048575*((6490:ℤ)+2346-5)+a.tau*(2346-1)<=_
  rcases f with ⟨room,space,location,hits|hits⟩<;>linarith
 .have i:=uCCL t a.n0 a.n1 a.n3 a.e2 a.tau r B j k s m p o
   (by linarith only[e,upper]) l (by linarith only[g,h]) f n
  obtain ⟨c0,c1,c2,c3,c4,c5⟩:=i
  intro q hq c
  rcases hq with rfl | rfl<;>fin_cases c
  .have b:uf6 1 (uiF 1 0) (uiG 1 0) a r =
     -0x84a1fe683655655d31+9040135967251776*t+0x3afb0fd0800342*a.n0+8275795979107538*a.n1-9227367072788114*a.n3+586840838758154*a.e2-0x5cf07ac1be499*a.tau+0x5cd58135f5c06*r:=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[d,e,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 0) (uiG 1 0) a r
   rw[b];exact c0
  .have b:uf6 1 (uiF 1 1) (uiG 1 1) a r =
     -0x84a9be8b8e6242ae23+9040135404287193*t+0x3afb3a3d33e716*a.n0+8275978709941198*a.n1-9226774775133844*a.n3+586661934035738*a.e2-0x5cf1a32eec78e*a.tau+0x5cbd28f31c608*r:=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[d,e,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 1) (uiG 1 1) a r
   rw[b];exact c1
  .have b:uf6 1 (uiF 1 2) (uiG 1 2) a r =
     -0x84acf00ffa116ca1dc+9040055832908260*t+0x3afb64d0e4c2fe*a.n0+8276161576409014*a.n1-9226774775133844*a.n3+586788800193254*a.e2-0x5cef51f37602a*a.tau+0x5cb9af19ffe04*r:=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[d,e,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 2) (uiG 1 2) a r
   rw[b];exact c2
  .have b:uf6 2 (uiF 2 0) (uiG 2 0) a r =
     -0x10943fcccadec1d628e+0x403be959310fe5*t+0x75f61f9f55ab4c*a.n0+0x3acd95ce4e7074*a.n1-0x41907ba03ee396*a.n3+0x42b750f68ab7c*a.e2-0xb9e0f580dcbc0*a.tau+0xb9ab02694c3c4*r:=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[d,e,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 0) (uiG 2 0) a r
   rw[b];exact c3
  .have b:uf6 2 (uiF 2 1) (uiG 2 1) a r =
     -0x109537d135e05d80472+0x403be91614bf17*t+0x75f67478bd72f4*a.n0+0x3acdeae584ee6c*a.n1-0x418f67d0dcf39a*a.n3+0x42b21c04dd39c*a.e2-0xb9e3465b391aa*a.tau+0xb97a51e3997c8*r:=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[d,e,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 1) (uiG 2 1) a r
   rw[b];exact c4
  .have b:uf6 2 (uiF 2 2) (uiG 2 2) a r =
     -0x10959e01c35642bebe4+0x403bc4086ef92d*t+0x75f6c9a01f2ac4*a.n0+0x3ace400ce6a63c*a.n1-0x418f67d0dcf39a*a.n3+0x42b5cd3edb334*a.e2-0xb9dea3e44c2e2*a.tau+0xb9735e31607c0*r:=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[d,e,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 2) (uiG 2 2) a r
   rw[b];exact c5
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
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] rankKerD localMoment
section
noncomputable def ulZ {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q):ℕ:=
 (2*(2072*(A6430:ℤ)+(∑ i,(missed uc0 f i:ℤ))+
  898*(three f).card+0*(0+1048574-(f.WF:ℤ)))-1).toNat
private lemma uAmI {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(a:f.WF<=5671510):
 (ulZ f:ℤ)=
  2*(2072*(A6430:ℤ)+(∑ i,(missed uc0 f i:ℤ))+
  898*(three f).card+0*(0+1048574-(f.WF:ℤ)))-1:=by unfold ulZ;apply Int.toNat_of_nonneg;have h:0<=∑ i,(missed uc0 f i:ℤ):=Finset.sum_nonneg (fun i _=> Int.natCast_nonneg _);unfold A6430;omega
def u3c {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(d:K[X][X])(a:K[X]):Prop:=
 let S:=uc0.s;let J:=uc0.J;let T:=q*uc0.seed;let H:=mixed q f.F;let W:=ulZ f+2346*a.natDegree;let R:=↥(regularSites f);let E:=↥(exceptionalSites f)
 (∑ i,Fintype.card (Seeds (primary uc0 f i) S q T)) +
  (∑ i:R,Fintype.card (ubo.TightTests (primaryTest uc0 f i.val) S (missed uc0 f i.val) J q (T+S*H))) +
  Fintype.card (ud2 E S (J+S) T H (fun e=> missed uc0 f e.val)) +
  Fintype.card (uwS 1173 J S (T+S*H) a.natDegree) +
  Fintype.card (GradedSlots wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary uc0 f i-f.k i) (S-1) q (T-H))) +
  Fintype.card (ud7 E S (J+S) T H (fun e=> missed uc0 f e.val) (fun e=> tailDegree f e.val))
def u3b {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(d:K[X][X])(a:K[X]):Prop:=
 ∀ u:Global K wY (ulZ f+2*1173*a.natDegree) uc0.s q (q*uc0.seed),
  (changedOrdinate (shearRatio d) (source q (q*uc0.seed) u)).natDegree<= uc0.J ->
  u0J f.F a 1173 uc0.J (q*uc0.seed+uc0.s*mixed q f.F) u=0 ->
  umZ (a^(2*1173))∣resultant f.F (source q (q*uc0.seed) u) 1 uc0.s
private lemma uAE1 (q H h:ℕ)(x:q=1\/q=2)(w:H<=42*q)(t:h+5*q<= H)(a:Profile)(r:ℤ)(b: ∀ c:Fin 3,0<uf6 q (uiF q c) (uiG q c) a r):
  0<uf6 q H h a r:=by
 have d:0<uf6 q (5*q) 0 a r:=b 0;have f:0<uf6 q (42*q) 0 a r:=b 1;have g:0<uf6 q (42*q) (37*q) a r:=b 2
 have n:37*(q:ℤ)*uie q H a.counts =
   (42*(q:ℤ)-H)*uie q (5*q) a.counts +
   ((H:ℤ)-5*q-h)*uie q (42*q) a.counts +
   h*uie q (42*q) a.counts:=by
  unfold uie
  push_cast
  simp only[Finset.mul_sum,<- Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro c _;ring
 have p:37*(q:ℤ)*ukX q H h a =
   (42*(q:ℤ)-H)*ukX q (5*q) 0 a +
   ((H:ℤ)-5*q-h)*ukX q (42*q) 0 a +
   h*ukX q (42*q) (37*q) a:=by
  unfold ukX
  push_cast
  have l:=uABE uus q H h (unW a.wf a.counts)
   (q*uc0.seed) a.tau 1 0
  have m:=uABE uuG q H h (unW a.wf a.counts-a.wf)
   (q*uc0.seed) a.tau 2 1
  simp only[zero_mul,sub_zero,one_mul] at l m;linear_combination l-m-2*n
 have o:37*(q:ℤ)*ukQ q H h =
   (42*(q:ℤ)-H)*ukQ q (5*q) 0 +
   ((H:ℤ)-5*q-h)*ukQ q (42*q) 0 +
   h*ukQ q (42*q) (37*q):=by
  unfold ukQ umU
  push_cast;ring
 have v:37*(q:ℤ)*uf6 q H h a r =
   (42*(q:ℤ)-H)*uf6 q (5*q) 0 a r +
   ((H:ℤ)-5*q-h)*uf6 q (42*q) 0 a r +
   h*uf6 q (42*q) (37*q) a r:=by
  unfold uf6;linear_combination p+r*o
 have y:0<q:=by omega
 have i:0<=42*(q:ℤ)-H:=by omega
 have j:0<=(H:ℤ)-5*q-h:=by omega
 have k:0<=(h:ℤ):=by omega
 by_contra! bad
 have s:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 .have:=mul_pos e d;have:=mul_nonneg j f.le;have:=mul_nonneg k g.le;omega
 .have:=mul_nonneg i d.le;have:=mul_pos e f;have:=mul_nonneg k g.le;omega
 .have:=mul_nonneg i d.le;have:=mul_nonneg j f.le;have:=mul_pos e g;omega
private lemma uAQE {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(cap: ∀ i,f.k i<=3)(a:f.WF<=5671510):
  (ulZ f:ℤ)=unW (f.WF:ℤ) (fun c=> classCount f c):=by
 have b:(∑ i,(missed uc0 f i:ℤ))=∑ c,(classCount f c:ℤ)*classMiss uc0 c:=by
  rw[<-sum_class f (fun c=>(classMiss uc0 c:ℤ))]
  exact Finset.sum_congr rfl fun i _=>congrArg (fun x:ℕ=>(x:ℤ)) (uAAB uc0 f i (cap i)).2.1.symm
 rw[uAmI f a,b,unW,(uASf f cap).2.2.2.2.2]
 rfl
lemma uAPv {u₀ u₁:I->K} {q:ℕ}(g:q=1\/q=2)(f:Model u₀ u₁ q)(height:mixed q f.F<=42*q)
  {z:K} {P:K[X]} {Az:Finset I}(b:NativeAt f z P Az)(cap: ∀ i,f.k i<=3)(d:K[X][X])(ak:IsReduced ((f.F.coeff 1).coeff 4) d)(e:K[X])(hi:f.WF<=5671510)(n:uxV (nativeProfile b d.natDegree) e.natDegree):
  u3c f d e:=by
 let p:=uc0;let H:=mixed q f.F;let h:=seedDegree d;let tau:=d.natDegree;let r:=e.natDegree;let W:=ulZ f+2346*r;let T:=q*p.seed;let a:=nativeProfile b tau
 have v:(W:ℤ)=unW a.wf a.counts+2346*(r:ℤ):=by
  dsimp only[W]
  push_cast
  rw[<- uAAQ b cap tau,uAQE f cap hi];simp only[a,nativeProfile,b.weight]
 have aW:a.wf=(f.WF:ℤ):=by simp only[a,nativeProfile,b.weight]
 have w:a.tau=(tau:ℤ):=rfl
 have ad:f.WF<= W/\1048575*(p.J+p.s)+tau*p.s<= W /\
   1048575*(p.J-4+(p.s-1))+tau*(p.s-1)<= W-f.WF:=by
  have l:=n.1;have j:=n.2.1;rw[<- v,w] at l;rw[<- v,aW,w] at j;dsimp only[p,uc0] at l j ⊢;omega
 obtain ⟨wle,l,j⟩:=ad;have ae:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d ak).2.2
 have ab:H<= T/\q*(p.J+p.s)+h*p.s<= T+1 /\
   q*(p.J-4+(p.s-1))+h*(p.s-1)<= T-H+1:=by
  dsimp only[T,p,uc0,H,h] at *;rcases g with rfl | rfl<;>omega
 obtain ⟨hT,ss,cs⟩:=ab;have aj:=uAE1 q H h g height ae a r (n.2.2 q g);have t:=(ufl 1048575 W p.s q T p.J tau h (by decide) l ss).1
 have o:=(ufl 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h (by decide) j cs).2
 have af:rectangleDimension 1048575 W p.s q T p.J tau h 1 =
   momentFormula uus W ((q:ℤ)*p.seed) q h tau 1:=by
  change rectangleDimension 1048575 W 2346 q (q*594153751) 6490 tau h 1 =
   momentFormula uus W ((q:ℤ)*594153751) q h tau 1
  have ht:((q*594153751:ℕ):ℤ)=(q:ℤ)*594153751:=by push_cast;rfl
  rw[<- ht]
  exact (ufm 1048575 W 2346 q (q*594153751) 6490 tau h 1 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m W (q*594153751:ℕ) q h tau 1) uDbV)
 have ac:rectangleDimension 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h 2 =
   momentFormula uuG ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2:=by
  change rectangleDimension 1048575 (W-f.WF) 2345 q (q*594153751-H) 6486 tau h 2 =
   momentFormula uuG ((W:ℤ)-f.WF) ((q:ℤ)*594153751-H) q h tau 2
  have ht:((q*594153751-H:ℕ):ℤ)=(q:ℤ)*594153751-H:=by
   rw[Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw[<- Nat.cast_sub wle,<- ht]
  exact (ufm 1048575 (W-f.WF) 2345 q (q*594153751-H) 6486 tau h 2 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m (W-f.WF:ℕ) (q*594153751-H:ℕ) q h tau 2) uBeI)
 rw[af] at t;rw[ac] at o
 have aa: ∀ i:I,primary p f i<=11000:=by
  intro i;have al:=cap i;unfold uoj.primary missed;dsimp only[p,uc0,Plan.base];interval_cases e0:f.k i<;>split_ifs<;>decide
 have ai:=uAin p f cap H hT (by decide)
  (fun i=> by have:=aa i;dsimp only[p,uc0] at *;rcases g with rfl | rfl<;>omega)
  (fun i=> by have:=aa i;have:=Nat.sub_le (primary p f i) (f.k i);dsimp only[p,uc0] at *;rcases g with rfl | rfl<;>omega)
 have de:uxv p q H (classCount f)<= uie q H a.counts:=
  le_of_eq ((uAEc q H (classCount f)).trans
   (congrArg (uie q H) (uAAQ b cap tau)))
 have x:=le_trans ai de;let c:=Fintype.card (uwS 1173 p.J p.s (T+p.s*H) r)
 have ag:(c:ℤ)=(umj:ℤ)*((q:ℤ)*p.seed+(p.s:ℤ)*H+1)*r:=by
  dsimp only[c,T,p];rw[uAeG,uAEy]
  push_cast;rfl
 have ah:momentFormula uus W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula uuG ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*uie q H a.counts-2*(c:ℤ)=uf6 q H h a r:=by
  unfold uf6 ukX ukQ umU momentFormula;rw[v,<- aW,<- w,ag];ring
 have y:0 < momentFormula uus W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula uuG ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*uie q H a.counts-2*(c:ℤ):=ah.symm ▸ aj
 dsimp only[u3c]
 rw[uf2 wY (ulZ f+2346*e.natDegree-f.WF) (uc0.s-1) q
   (q*uc0.seed-mixed q f.F) (uc0.J-4) d.natDegree (seedDegree d) (by decide:1<wY),
  uf2 wY (ulZ f+2346*e.natDegree) uc0.s q
   (q*uc0.seed) uc0.J d.natDegree (seedDegree d) (by decide:1<wY)]
 dsimp only[p,T,H,h,tau,r,W,c,uc0] at t o x y ⊢;dsimp only[wY];apply Int.ofNat_lt.mp;simp only[Nat.cast_add];linarith only[t,o,x,y]
end
section
def u3a (u₀ u₁:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=15874 /\
  E.card<=2097152*(42*q)+1000000000*q /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=594252283*q) /\
  ubm Q wY<=16814915795 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2072:ℤ)*((Az z).card-(A6430:ℤ))<=265821799)
private lemma uBUq (a n0 n1 v E B:ℤ)(c:0<=n0)(d:0<=n1)(h:0<=v)(f:0<=E)(e:0<=B)(g:2097176+16*v+E+4*B<=8*(a-5242874)+12*n0+7*n1)(b:110*n0+175*n1+85*(8*(a-5242874)+12*n0+7*n1-2097176)<=20971520+690*v /\ 12*(a-5242874)+20*n0+21*(n1+(8*(a-5242874)+12*n0+7*n1-2097176))<=8388608+160*v /\ 3*(a-5242874)<=3*n0+4*(n1+(8*(a-5242874)+12*n0+7*n1-2097176))+4 /\ (3*n1+2*E+16*v+2*B<=1536+(8*(a-5242874)+12*n0+7*n1-2097176) \/ 93*n1+32*(2*E+16*v+4*B)<=35*(8*(a-5242874)+12*n0+7*n1-2097176))):
  a<=5557450/\v<=26215/\E<=128000:=by
 rcases b with ⟨room,space,location,hits|hits⟩<;>refine ⟨?_,?_,?_⟩<;>linarith
private lemma uCDJ (w g e d h c a b f:ℤ)(k:w+1796*g <=
    2*(2072*(A6430:ℤ)+898*g+275*d+898*e)-1+2346*(h-1048574)+0)(j:(2*2072)*c+2*898*e+2346*b<= a)(i:f=h-1048574-b)(m:f<=83300)(l:d<=128000):
  w-a+2*2072*(c-(A6430:ℤ))<=265821799:=by
 linarith only[k,j,i,m,l]
private lemma uAGW (a r u e:ℕ)(z:a=uc0.b*r+uc0.u*u+uc0.v*e):a=898*r+275*e:=by dsimp only[uc0] at z;simpa only[Nat.zero_mul,Nat.add_zero] using z
lemma uAEz {u₀ u₁:I->K} {q:ℕ}(hq:q=1\/q=2)(f:Model u₀ u₁ q)(o:5242874<= f.WF)(n:f.WF<=5671510)(height:mixed q f.F<=42*q)(e: ∀ i,f.k i<=3)(aD:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=531401)(ap:ujF.DerivativeGate f)(aq:ucu.exceptionalCount f+3*(three f).card<=289413)(aW:(three f).card<=96471)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(p: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))(af: ∀ t∈S,A6430<=(Az t).card)(ar:∀ t∈S,(0:ℤ)*0<=(0:ℤ)*G_val f.WF f.k (Az t))(aL: ∀ t∈S,G_val f.WF f.k (Az t)<83301)
  {z:K}(d:NativeAt f z (P z) (Az z))(s:ubh d.D)(aT:d.D.gj 1=0)(aC:(f.F.coeff 1).coeff 2=0)(R T:FractionRing K[X])(an:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(w: ∀ outside:Finset (AlgebraicClosure K),
   (∀ x∈outside,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x) /\
    ((d.D.gj 2).map ucP.ι).eval x=0/\((d.D.gj 0).map ucP.ι).eval x=0) ->
   110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)<=20971520+690*(d.D.n3:ℤ) /\ 12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))<=8388608+160*(d.D.n3:ℤ) /\ 3*((d.D.W_F:ℤ)-5242874)<=3*(d.D.n0:ℤ)+4*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))+4 /\ (3*(d.D.n1:ℤ)+2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)<=1536+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176) \/ 93*(d.D.n1:ℤ)+32*(2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))<=35*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))(l:K[X][X])(ae:IsReduced ((f.F.coeff 1).coeff 4) l)(r:tax d.D=l.natDegree)(c:K[X])(pn:c≠0)(aE: ∀ i:I,c.eval (BinaryIRSProfile.domain i)≠0)(ao:u9X d.D c.natDegree)(m:Finset K)(ah:m.card<=1000000000*q)(units: ∀ t∈S,t ∉ m->IsCoprime c (((ubu f.F t).coeff 1).eval (P t)))(ag:u3b f l c):
  u3a u₀ u₁ q S P Az:=by
 have aF: ∀ i,d.D.k i<=3:=fun i=> d.orders.symm ▸ e i
 obtain ⟨c0,c1,_,c3⟩:=ueQ d e;have v:ucu.exceptionalCount f=exceptional d.D:=ucu.uss d;have y:(three f).card=count f.k 3:=rfl
 have ai:(d.D.W_F-5242874)+2*(d.D.n0+d.D.n1)<=531401:=by
  rw[d.weight,c0,c1];exact aD
 have aa:exceptional d.D+3*d.D.n3<=289413:=by
  rw[<- v,c3,<- y];exact aq
 obtain ⟨B,_,countB,common⟩:=ao;have hZ:=uqc.uAYB s aT aF R T an B common;have aX:5242874<= d.D.W_F:=by rw[d.weight];exact o
 have ad:tax d.D<= c.natDegree+d.D.n0+finiteOnes d.D+exceptional d.D+d.D.n3+B.card:=countB
 have ak:(d.D.gj 2).natDegree<= d.D.W_F-5242874:=by
  have h:=d.D.uh3 2;have aQ:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
  rw[aQ] at h;have aI:d.D.W_F+1-5242875=d.D.W_F-5242874:=Nat.succ_sub_succ d.D.W_F 5242874;exact aI ▸ h
 have aS:tax d.D<= d.D.W_F-5242874:=by
  have aH:(denominator (d.D.gj 2)).natDegree<=(d.D.gj 2).natDegree:=by
   obtain ⟨g,gn,_,fact⟩:=udk.u6m (d.D.gj 2) d.D.ucc;have aM:denominator (d.D.gj 2)≠0:=fun h=> d.D.ucc (by simpa [h] using fact.symm)
   have hd:=congrArg Polynomial.natDegree fact;rw[Polynomial.natDegree_mul gn aM] at hd;omega
  exact aH.trans ak
 have aA:uxV (nativeProfile d l.natDegree) c.natDegree:=by
  apply uAE0 (nativeProfile d l.natDegree) c.natDegree B.card
  .exact Int.natCast_nonneg _
  .simp only[nativeProfile,d.weight];omega
  .simp only[nativeProfile];rw[d.weight];omega
  .simp only[nativeProfile];exact Int.natCast_nonneg _
  .simp only[nativeProfile];exact Int.natCast_nonneg _
  .simp only[nativeProfile];exact Int.natCast_nonneg _
  .simp only[nativeProfile];exact Int.natCast_nonneg _
  .simp only[nativeProfile];exact Int.natCast_nonneg _
  .exact Int.natCast_nonneg _
  .simp only[nativeProfile];exact_mod_cast u0L d.D
  .simp only[nativeProfile];omega
  .simp only[nativeProfile,<- r];rw[d.weight] at aS ⊢;omega
  .simp only[nativeProfile,<- r];unfold exceptional finiteOnes at ad;omega
  .simp only[nativeProfile]
   have hw:5242874<= d.D.W_F:=by rw[d.weight];exact o
   have h1:((d.D.W_F-5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)<=531401:=by
    exact_mod_cast ai
   rwa[Nat.cast_sub hw] at h1
  .unfold ujF.DerivativeGate at ap
   simp only[nativeProfile,d.weight,c0,c1];omega
  .exact w B common
  .simp only[nativeProfile];unfold exceptional at aa;exact_mod_cast aa
 have aB:=uAPv hq f height d e l ae c n aA
 have hH:mixed q f.F<= q*uc0.seed:=
  height.trans (by simpa only[Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide:42<= uc0.seed))
 have aR:wY-1<= f.WF:=(by decide:wY-1<=5242874).trans o
 obtain ⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩:=
  uAiX uc0 rfl (by decide) (by decide) (ulZ f) 1173
   f aC l ae hH aR c pn aE ag
   (by rw[show 2*1173=2346 by decide];exact aB)
 have aU:Q.natDegree<=15874:=qd.trans (by decide:uc0.J+4*uc0.s<=15874)
 let E:=Eold ∪ m
 have aw:E.card<=2097152*(42*q)+1000000000*q:=
  (Finset.card_union_le Eold m).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) ah)
 have ay: ∀ j a,((Q.coeff j).coeff a).natDegree<=594252283*q:=by
  intro j a
  have h2:q*uc0.seed+uc0.s*mixed q f.F<=594252283*q:=by
   change q*594153751+2346*mixed q f.F<=594252283*q;omega
  exact (seed j a).trans h2
 have al:(ex2 f).card=ucu.exceptionalCount f:=by
  have aJ:ujU d.D=ex2 f:=(uAVg d).2;rw[<- aJ,urY];exact (ucu.uss d).symm
 have aO:(∑ i,missed uc0 f i)=898*(regular f).card+275*(ex2 f).card:=by
  exact uAGW _ _ _ _ (uAiT uc0 rfl f e)
 have aV:uc0.base=2072:=by decide
 have aP:wY-1=1048574:=by decide
 have am:(f.WF:ℤ)<=5557450/\((three f).card:ℤ)<=26215/\((ex2 f).card:ℤ)<=128000:=by
  have hb:=uBUq d.D.W_F d.D.n0 d.D.n1 d.D.n3 (ucu.nativeExceptional d.D) B.card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by unfold exceptional finiteOnes at ad;omega) (w B common)
  rw[d.weight] at hb;have av:(ex2 f).card=ucu.nativeExceptional d.D:=by rw[al];exact v
  rw[av,y,<-c3];exact hb
 have ac:(ubm Q wY:ℤ)+1796*((regular f).card:ℤ) <=
    2*(2072*(A6430:ℤ)+898*((regular f).card:ℤ)+275*((ex2 f).card:ℤ)+
       898*((three f).card:ℤ))-1+2346*((f.WF:ℤ)-1048574)+0:=by
  have aN:1048574<=f.WF:=by omega
  rw[aP] at wt;have hs:=Int.ofNat_le.mpr wt
  push_cast [Nat.cast_sub aN] at hs
  rw[uAmI f n,<-Nat.cast_sum,aO] at hs
  push_cast at hs
  linarith only[hs]
 have az:ubm Q wY<=16814915795:=by
  unfold A6430 at ac;omega
 have ax: ∀ t∈S,t ∉ E->BCHKSSubstitutionVanish.triEval Q t (P t)=0:=by
  intro t ht he;obtain ⟨b⟩:=p t ht;have pd:(P t).natDegree<= wY:=b.message ▸ b.D.hPdeg
  have eq:evalContact (ubu f.F t) (P t)=0:=by
   rw[<- b.message,<- b.contact];unfold ubY.ubN.F;exact b.D.hFvan
  have aK (i:I):i∈Az t↔(P t).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval t:=by
   rw[udz,<- b.fitSet,b.fullFits,b.message,b.received]
  exact capture t (fun h=> he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq aK
   (units t ht (fun h=> he (Finset.mem_union_right _ h))) (uCTP uc0 rfl b e
     (af t ht) 0 (ulZ f) (ar t ht) (uAmI f n))
 have aG: ∀ t∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az t,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2072:ℤ)*((Az t).card-(A6430:ℤ))<=265821799:=by
  intro t ht;obtain ⟨b⟩:=p t ht;have hg:G_val f.WF f.k (Az t)<=83300:=by have:=aL t ht;omega
  have aj:=uld.uz9 b e
  have ab:=uAjL uc0 rfl rfl b e
   (fun i=> lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
  have au:((ex2 f).card:ℤ)<=128000:=am.2.2
  change (2*(2072:ℤ))*((Az t).card:ℤ)+2*(898:ℤ)*((three f).card:ℤ) +
   (2346:ℤ)*_<=_ at ab
  exact uCDJ _ _ _ _ _ _ _ _ _ ac ab aj hg au
 exact ⟨Q,E,qn,aU,aw,ay,az,ax,aG⟩
lemma uAGi {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(ap:5242874<= f.WF)(ao:f.WF<=5671510)(height:mixed q f.F<=42*q)(ae:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=531401)(ab:ujF.DerivativeGate f)(ac:ucu.exceptionalCount f+3*(three f).card<=289413)(an:(three f).card<=96471)(ah:ujF.Geometry f)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(m: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))(r: ∀ t∈S,A6430<=(Az t).card)(U:Finset K)(j:U⊆S)(ad:∀ t∈U,(0:ℤ)*0<=(0:ℤ)*G_val f.WF f.k (Az t))(aq: ∀ t∈U,G_val f.WF f.k (Az t)<83301)
  {z:K}(b:z∈S)(d:NativeAt f z (P z) (Az z))(p:LowRepresentative d)(s:ubh d.D)(g:d.D.gj 1=0)(n:MiddleStable f z)(R T:FractionRing K[X])(y:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(ag: ∀ outside:Finset (AlgebraicClosure K),
   (∀ x∈outside,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x) /\
    ((d.D.gj 2).map ucP.ι).eval x=0/\((d.D.gj 0).map ucP.ι).eval x=0) ->
   110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)<=20971520+690*(d.D.n3:ℤ) /\ 12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))<=8388608+160*(d.D.n3:ℤ) /\ 3*((d.D.W_F:ℤ)-5242874)<=3*(d.D.n0:ℤ)+4*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))+4 /\ (3*(d.D.n1:ℤ)+2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)<=1536+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176) \/ 93*(d.D.n1:ℤ)+32*(2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))<=35*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))(a:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) a)(aa:tax d.D=a.natDegree)(ar:1000000<S.card):
  u3a u₀ u₁ q U P Az:=by
 let use (t:K) (ht:t∈S):NativeAt f t (P t) (Az t):=
  if eq:t=z then eq ▸ d else (m t ht).some
 have c:use z b=d:=by simp[use]
 have ak:LowRepresentative (use z b):=c.symm ▸ p;have am:(use z b).D.gj 1=0:=c.symm ▸ g;obtain ⟨z₁,h₁,sep⟩:=Finset.exists_mem_ne (s:=S) (by omega) z
 have big:2*(f.WF-5242874)<S.card:=by omega
 have al:mixed q f.F+(f.WF-5242874)/3<S.card:=by rcases l with rfl | rfl<;>omega
 obtain ⟨rho,mon,degree,simple,countSup,points⟩:=
  uAip l S P Az use b h₁ sep.symm ak ah n am big al a h
 rw[c] at degree countSup points;have e:=d.generic_middle_zero n g
 obtain ⟨bad,price,units⟩:=uAiq S P Az use z d e rho mon
  (fun x hx=> ⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
 have o:=d.D.uh3 2;change (d.D.gj 2).natDegree<= d.D.W_F+1-5242875 at o;rw[d.weight] at o;have dr:rho.natDegree<=428636:=by omega
 have cm:rho.natDegree*mixed q f.F<=428636*(42*q):=Nat.mul_le_mul dr height
 have v:428636*(42*q)<=1000000000*q:=by
  rw[<- Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide)
 have af: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0:=by
  intro i zeros
  have w:(rho.map (algebraMap K (AlgebraicClosure K))).eval
    (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i))=0:=by
   rw[eval_map_apply,zeros,map_zero]
  exact (points _ w).1 i rfl
 have ai:u3b f a rho:=by
  intro u capU tests
  exact uAio f a h e
   (ulZ f+2*1173*rho.natDegree) uc0.s (q*uc0.seed) uc0.J 1173
   rho mon simple (fun x hx=> (points x hx).2.2) u capU tests
 have aj: ∀ i,f.k i<=3:=fun i=> d.orders ▸ p.orderCap i
 exact uAEz l f ap ao height aj ae ab ac an U P Az
  (fun t ht=>m t (j ht)) (fun t ht=>r t (j ht)) ad aq d s g e R T y ag a h aa rho mon.ne_zero af
  countSup bad (price.trans (cm.trans v)) (fun t ht=>units t (j ht)) ai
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
private lemma uvr {R:Type} [Fintype R](m s b J T:ℕ)(e:2*m<= J+s)(d:b<= m)(n:ℕ)(g:R->ℕ)(a:Fintype.card R=n)(c: ∀j,g j=m):
  (∑j,Fintype.card (ubo.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[c,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,a,
  ubo.card_tests m s b J T e d]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
namespace uAZE
private lemma uow:
  affineMoments 1048575 3665 23969 3666 =
   ![6721611,16423136210,0,0x3d2e4d00c83e45,0x290fa30e16644aaf1,0,0,0]:=
 uel' (by decide +kernel)
private lemma u2C:
  affineMoments 1048575 3665 23969 23968 =
   ![81138592,1044605359272,0,0xf3374386a98d268,0x3bb5ed28f719886494c,0,0,0]:=udB_m uow (by decide +kernel)
private lemma uox:
  affineMoments 1048575 3665 23969 23969 =
   ![81142257,1044693201992,0,0xf33c7fe5ef5ff20,0x3bb7d75d4f02c01144c,0,0,0]:=udB_s u2C (by decide +kernel)
private lemma uoy:
  moments 1048575 3665 23969 =
   (81142257,1044693201992,0xf33c7fe5ef5ff20,0x3bb7d75d4f02c01144c):=by
 rw[uj1,uox];rfl
private lemma uot:
  affineMoments 1048575 3664 23964 3665 =
   ![6717945,16409700320,0,0x3d217cc2dbc430,0x29042bf9adfc4e44c,0,0,0]:=
 uel' (by decide +kernel)
private lemma u2B:
  affineMoments 1048575 3664 23964 23963 =
   ![81099966,1043885752478,0,0xf30c5f35b4c8e72,0x3ba8325f95fe7afee58,0,0,0]:=udB_m uot (by decide +kernel)
private lemma uou:
  affineMoments 1048575 3664 23964 23964 =
   ![81103630,1043973552910,0,0xf3119aefcaa6eaa,0x3baa1c3d599b5fb0840,0,0,0]:=udB_s u2B (by decide +kernel)
private lemma uov:
  moments 1048575 3664 23964 =
   (81103630,1043973552910,0xf3119aefcaa6eaa,0x3baa1c3d599b5fb0840):=by
 rw[uj1,uou];rfl
private lemma uuX:
  rankKerD 8110 3665=194839675965/\localMoment 8110 3665=0x4a864455f2b4c:=
 ubt.ubs' (by decide +kernel)
private lemma uuW:
  rankKerD 8110 3664=194796904625/\localMoment 8110 3664=0x4a80f8f135c9a:=
 ubt.ubs' (by decide +kernel)
private lemma uuT:
  rankKerD 8109 3664=194744180715/\localMoment 8109 3664=0x4a79f562c689c:=
 ubt.ubs' (by decide +kernel)
private lemma uuS:
  rankKerD 8488 3665=215299186596/\localMoment 8488 3665=0x55601be9a5f84:=
 ubt.ubs' (by decide +kernel)
private lemma uuR:
  rankKerD 8486 3664=215140544989/\localMoment 8486 3664=0x554ab14944c92:=
 ubt.ubs' (by decide +kernel)
private lemma uuQ:
  rankKerD 8108 3664=194691464134/\localMoment 8108 3664=0x4a72f245b2438:=
 ubt.ubs' (by decide +kernel)
private lemma uuV:
  rankKerD 10136 3665=316736870236/\localMoment 10136 3665=0x911507305e604:=
 ubt.ubs' (by decide +kernel)
private lemma uuU:
  rankKerD 10133 3664=316461860359/\localMoment 10133 3664=0x90e9f1960944c:=
 ubt.ubs' (by decide +kernel)
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q):ℕ:=
 16220*A6430+756*(regular f).card+0*235680+4052*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if f.k i=0 then 8110
 else if f.k i=1 then 8110
 else if f.k i=2 then (if i∈regular f then 8488 else 8110)
 else 10136
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if i∈regular f then 378 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (rankKerD m 3665:ℤ)*(T+1)-q*localMoment m 3665 -
  ((rankKerD (m-k) 3664:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 3664)
def uhE (q T H:ℕ)(n₀ n₁ n₃ a b:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 8110 0 +
 (n₁:ℤ)*uc6 q T H 8110 1 +
 (b:ℤ)*uc6 q T H 8110 2 +
 (a:ℤ)*uc6 q T H 8488 2 +
 (n₃:ℤ)*uc6 q T H 10136 3
def ueB (q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b:ℕ):ℤ:=
 let T:=445761111*q
 ((W+1)*(((T:ℤ)+1)*81142257-q*1044693201992) -
  (((T:ℤ)+1)*0xf33c7fe5ef5ff20-q*0x3bb7d75d4f02c01144c)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*81103630-q*1043973552910) -
  (((T:ℤ)-H+1)*0xf3119aefcaa6eaa-q*0x3baa1c3d599b5fb0840)) -
 2*(uhE q T H n₀ n₁ n₃ a b +
  (a:ℤ)*(feeRows 8488 3665 378 23968:ℤ)*((T:ℤ)+3665*H+1))
def ug6 (q:ℕ)(upper:Bool)(t n₀ n₁ n₃ a:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -0x27116e9603a249d1732+0x806fdef03665c2*t+94000869299346520*n₀+0xa6f7caa0617434*n₁-0x99bd28d3328f34*n₃+255989639052*a
  else
   -0x271115a311f2d51f0c2+0x806fde252d9576*t+94001287117545136*n₀+0xa6f82cf0437784*n₁-0x99b98562b11a24*n₃+682664838912*a
 else
  if upper=false then
   -0x4e22dd2a8ee6e53069c+72303600563863670*t+0x29bea95c1c2eeda*n₀+93994591454896158*n₁-86547308855676328*n₃+511979278104*a
  else
   -0x4e222b44ab87fbcb9bc+72303593751158750*t+0x29beb585192738a*n₀+93995435948910270*n₁-86539307851506568*n₃+1365329677824*a
lemma unk (q:ℕ)(c:q=1\/q=2)(upper:Bool)(t:ℤ)(n₀ n₁ n₃ a b:ℕ)(d:n₀+n₁+n₃+a+b=2097152):
  ueB q (16220*A6430-1+756*(a:ℤ)+0*(235680-t)+4052*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ a b =
  ug6 q upper t n₀ n₁ n₃ b:=by
 have part:(a:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-b:=by omega
 rcases c with rfl | rfl<;>cases upper <;>
  norm_num[ueB,ug6,uhE,uc6,feeRows,A6430,
   uuX.1,uuX.2,uuW.1,uuW.2,
   uuT.1,uuT.2,
   uuS.1,uuS.2,uuR.1,uuR.2,
   uuQ.1,uuQ.2,
   uuV.1,uuV.2,uuU.1,uuU.2,part] <;>
  ring
private lemma usC (q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ b c:ℕ)(g:0<q)(f:H<=42*q)(p0:0<ueB q W WF 0 n₀ n₁ n₃ b c)(p1:0<ueB q W WF (42*q) n₀ n₁ n₃ b c):
  0<ueB q W WF H n₀ n₁ n₃ b c:=by
 have d:(42*(q:ℤ))*ueB q W WF H n₀ n₁ n₃ b c =
   ((42*(q:ℤ))-H)*ueB q W WF 0 n₀ n₁ n₃ b c +
   (H:ℤ)*ueB q W WF (42*q) n₀ n₁ n₃ b c:=by
  unfold ueB uhE uc6
  push_cast;ring
 by_contra! hle
 have e:42*(q:ℤ)*ueB q W WF H n₀ n₁ n₃ b c<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ):=Int.natCast_nonneg H;have h2:0<=42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 .have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 .have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def ulO (q:ℕ)(t n₀ n₁ n₃ a:ℤ):Prop:=
 0<ug6 q false t n₀ n₁ n₃ a /\
 0<ug6 q true t n₀ n₁ n₃ a
lemma usD (q:ℕ)(c:q=1\/q=2)(t n₀ n₁ n₃ b:ℕ)(h3:n₃<= t)(e:n₃<=96471)(a: ¬ulO q t n₀ n₁ n₃ b):
  1000*t+1300*(2*n₀+n₁)<=318958000+1197*n₃:=by
 have d:1000*t+1300*(2*n₀+n₁)<=318958000+1197*n₃:=by
  unfold ulO at a
  push Not at a
  by_cases h0:0<ug6 q false t n₀ n₁ n₃ b
  .have h1:=a h0
   rcases c with rfl | rfl<;>unfold ug6 at h1<;>omega
  .have h1:ug6 q false t n₀ n₁ n₃ b<=0:=le_of_not_gt h0
   rcases c with rfl | rfl<;>unfold ug6 at h1<;>omega
 exact d
def uj2 (u₀ u₁:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=38628 /\
  E.card<=2097152*(42*q) /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=445915041*q) /\
  ubm Q wY<=41285386131 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(8110:ℤ)*((Az z).card-(A6430:ℤ))<=339012500)
private lemma un8 (W q T:ℕ)(h:1048575*23968<= W)(r:q*23968<= T+1):
  (linearDimension 1048575 W 3665 q T 23968 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*81142257-q*1044693201992) -
    (((T:ℤ)+1)*0xf33c7fe5ef5ff20-q*0x3bb7d75d4f02c01144c):=by
 have a:=ulF 1048575 W 3665 q T 23968 1 (by decide) (by decide) h r
 dsimp only at a;rw[uoy] at a;dsimp only at a
 zify at a
 linear_combination a
private lemma un5 (W WF q T H:ℕ)(c:WF<= W)(b:H<= T)(h:1048575*23963<= W-WF)(r:q*23963<= T-H+1):
  (linearDimension 1048575 (W-WF) 3664 q (T-H) 23963 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*81103630-q*1043973552910) -
    (((T:ℤ)-H+1)*0xf3119aefcaa6eaa-q*0x3baa1c3d599b5fb0840):=by
 have a:=ulF 1048575 (W-WF) 3664 q (T-H) 23963 2 (by decide) (by decide) h r
 dsimp only at a;rw[uov] at a;dsimp only at a
 zify [c,b] at a
 linear_combination a
private lemma usG
  {d:Type} [Field d] [CharP d 2]
  {c l:Type*} [Fintype c] [DecidableEq c] [Fintype l]
  {w W WF s q T H J:ℕ}(hw:1<w)(hs:1<= s)(hH:H<= T)(x:c ↪ d)(y:c->d[X])(hy: ∀ i,(y i).natDegree<= q)(k m b:c->ℕ)(f:l->c)(g:l->ℕ)(R₀:Finset c)(extra:ℕ)(aj: ∀ i∈R₀,∃ r,f r=i/\g r=extra)(marks: ∀ i,b i≠0 -> ∃ r,f r=i/\g r=b i)(h:KerDIdx w WF 1->d[X])(F:ContactPoly (Polynomial d))(ab:F = ∑ e,cC (h e)*ucS e.1)(height:mixed q F<= H)(aa:Irreducible F)(p:F.natDegree=1)(ac:contactDeriv F=0)(af:wdeg w F<= WF)(ap:w-1<= WF)(ak:Irreducible (liftCRat F))(al:totalDegree F=5)(o:(F.coeff 1).natDegree=4)(t: ∀ j,(F.coeff j).natDegree<=5)(ad: ∀ i,twOrdGE (localized (x i) (y i) h) (k i))(ae: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) h) a b≠0)(am: ∀ r,k (f r)=2)(an: ∀ r,evalXAt (F.coeff 1) (x (f r))≠0)(ag:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (f r)) s (g r) J (T+s*H))) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial d))(E:Finset d),Q≠0/\Q.natDegree<= J+4*s /\
   E.card<= Fintype.card l*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<= T+s*H) /\
   ubm Q w+2*extra*R₀.card<= W+s*(WF-(w-1)) /\
   (∀ i,resultantOrder (m i) (k i) s<= lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) /\
   ∀ z ∉ E,∀ (P:d[X])(Az:Finset c),P.natDegree<= w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈Az then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let JB:=W/(w-1)
 have ai:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have ah:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have ao:
   (∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (f r)) s (g r) J (T+s*H))) +
    Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw[ai,ah,add_zero,add_zero];exact ag
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m f
  (Empty.elim:Empty->c) g Empty.elim h F ab height aa p ac ak al t ad ae
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) ao
 have deg:=udj.uq4 F (source q T u) s J (t 0) o.le td
 exact urR hw hs x y f (Empty.elim:Empty->c)
  R₀ extra k m b g Empty.elim Empty.elim aj (fun i hi=> Or.inl (marks i hi))
  h F ab height aa p ac af ap o ad am an
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
private lemma un7 {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(T H:ℕ)(m: ∀ i,f.k i<=3):
  let l:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
  (∑ i:I,uc6 q T H (ucC f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card l.card:=by
 dsimp only;let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let d:=Finset.univ.filter fun i:I=> f.k i=1
 let a:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 let b:=regular f;let e:=Finset.univ.filter fun i:I=> f.k i=3
 have j: ∀ i:I,
   uc6 q T H (ucC f i) (f.k i) =
   (if i∈s0 then uc6 q T H 8110 0 else 0) +
   (if i∈d then uc6 q T H 8110 1 else 0) +
   (if i∈a then uc6 q T H 8110 2 else 0) +
   (if i∈b then uc6 q T H 8488 2 else 0) +
   (if i∈e then uc6 q T H 10136 3 else 0):=by
  intro i;have n:=m i;have g (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  .have c:=g (by decide);simp[s0,d,a,b,e,hki,c,ucC]
  .have c:=g (by decide);simp[s0,d,a,b,e,hki,c,ucC]
  .by_cases hr:i∈regular f<;>simp[s0,d,a,b,e,hki,hr,ucC]
  .have c:=g (by decide);simp[s0,d,a,b,e,hki,c,ucC]
 simp only[j,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private lemma un6 {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(d: ∀ i,f.k i<=3)(aa:5242874<= f.WF)(z:f.WF<=5671510)(Az:Finset I)(j:A6430<= Az.card)(e:three f ⊆ Az)(g:0<= G_val f.WF f.k Az):
  ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have p (i:I):
   ((if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
    (if i∈regular f then (756:ℤ) else 0) +
    (if i∈three f then (4052:ℤ) else 0) +
    (if i∈Az then (16220:ℤ)+(if f.k i=0 then 0 else 0)+(if f.k i=1 then 0 else 0) else 0):=by
  have x:=d i;have c (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases a:i∈Az
  .interval_cases hki:f.k i
   .have b:=c (by decide);simp[a,b,three,hki,ucC]
   .have b:=c (by decide);simp[a,b,three,hki,ucC]
   .by_cases hr:i∈regular f<;>simp[a,hr,three,hki,ucC]
   .have b:=c (by decide);simp[a,b,three,hki,ucC]
  .have n3:i ∉ three f:=fun h3=> a (e h3)
   by_cases hr:i∈regular f<;>simp[a,hr,n3,ufg]
 have r:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
   756*((regular f).card:ℤ)+4052*((three f).card:ℤ)+16220*(Az.card:ℤ) +
   0*((Az.filter fun i=> f.k i=0).card:ℤ) +
   0*((Az.filter fun i=> f.k i=1).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[p,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 have l:(Az.filter fun i=> 3<= f.k i).card=(three f).card:=by
  have t:(Az.filter fun i=> 3<= f.k i)=three f:=by
   ext i;simp only[Finset.mem_filter,three,Finset.mem_univ,true_and];have x:=d i;constructor
   .intro h;omega
   .intro h;exact ⟨e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
  rw[t]
 have n:(Az.filter fun i=> f.k i=0).card+(Az.filter fun i=> f.k i=1).card +
   (Az.filter fun i=> f.k i=2).card+(Az.filter fun i=> 3<= f.k i).card=Az.card:=by
  have y: ∀ i∈Az,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=2 then 1 else 0)+(if 3<= f.k i then 1 else 0)=1:=by
   intro i _;have:=d i;interval_cases f.k i<;>decide
  have hs:=Finset.sum_congr (s₁:=Az) rfl y
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at hs
  exact hs
 have v:G_val f.WF f.k Az =
   (f.WF:ℤ)-1048574+((Az.filter fun i=> f.k i=0).card:ℤ) -
    ((Az.filter fun i=> f.k i=1).card:ℤ)-3*((Az.filter fun i=> f.k i=2).card:ℤ) -
    5*((three f).card:ℤ):=by
  unfold G_val;rw[l,show ((wY-1:ℕ):ℤ)=1048574 by decide]
  push_cast
  ring
 have w:(ufJ f:ℤ) =
   16220*A6430-1+756*((regular f).card:ℤ) +
    0*(235680-((f.WF-5242874:ℕ):ℤ))+4052*((three f).card:ℤ):=by
  unfold ufJ A6430;omega
 apply Int.ofNat_lt.mp;rw[r,w];rw[v] at g;change (A6430:ℕ)<= Az.card at j;have a:(1476660:ℤ)<=(Az.card:ℤ):=by exact_mod_cast j
 have o:((Az.filter fun i=> f.k i=0).card:ℤ) +
   ((Az.filter fun i=> f.k i=1).card:ℤ)+((Az.filter fun i=> f.k i=2).card:ℤ) +
   ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw[<- l];exact_mod_cast n
 have m:(A6430:ℤ)=1476660:=rfl;rw[m];have s:((f.WF-5242874:ℕ):ℤ)=(f.WF:ℤ)-5242874:=by omega
 rw[s];linarith only[g,a,o]
private lemma usE (a b n₃:ℕ)(d:5242874<= a)(c:a<=5671510)(e:2097152-245000-289412<= b):
  let W:=16220*1476660+756*b+0*235680+4052*n₃-0*(a-5242874)-1
  1048575*23968<= W/\1048575*23963<= W-a/\a<= W:=by
 dsimp only;omega
private lemma usF (a c n₃ b:ℕ)(f:5242874<= a)(e:a<=5671510)(d:n₃<=96471)(g:b+756*c <=
   (16220*1476660+756*c+0*235680+4052*n₃-0*(a-5242874)-1) +
    3665*(a-1048574)):
  b<=41285386131:=by
 omega
lemma usB {u₀ u₁:I->K} {q:ℕ}(d:q=1\/q=2)(f:Model u₀ u₁ q)(y:5242874<= f.WF)(x:f.WF<=5671510)(height:mixed q f.F<=42*q)(g: ∀ i,f.k i<=3)(h3:count f.k 3<= f.WF-5242874)(aR:count f.k 0+count f.k 1<=245000+2*count f.k 3)(ak:(Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card +
   3*(three f).card<=289412)(ae:(three f).card<=96471)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(deg: ∀ z∈S,(P z).natDegree<= wY)(aM: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)(aA: ∀ z∈S,A6430<=(Az z).card)(aj: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)(aa: ∀ z∈S,three f ⊆ Az z)(am: ∀ z∈S,0<= G_val f.WF f.k (Az z))(al: ∀ z∈S,G_val f.WF f.k (Az z)<=92500):
  uj2 u₀ u₁ q S P Az \/
   (1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=318958000+1197*count f.k 3):=by
 let c:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 have t:(three f).card=count f.k 3:=rfl
 have ad:count f.k 0+count f.k 1+count f.k 3+(regular f).card+c.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i;have hk:=g i;have e (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   .simp[e (by decide)]
   .simp[e (by decide)]
   .by_cases hr:i∈regular f<;>simp[hr]
   .simp[e (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=> hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have az:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[az] at hs;exact hs
 by_cases n:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) c.card
 .left
  let H:=mixed q f.F;let T:=445761111*q;let W:=ufJ f
  have m:(W:ℤ) =
    16220*A6430-1+756*((regular f).card:ℤ) +
    0*(235680-((f.WF-5242874:ℕ):ℤ))+4052*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,A6430];rw[t];omega
  have ac:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have aF:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card:=by
   have he:=unk q d false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card ad;rw[ite_eq_right Bool.false_ne_true,<- m,zero_mul,ac] at he;exact he.symm ▸ n.1
  have aG:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card:=by
   have he:=unk q d true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card ad;rw[ite_eq_left rfl,<- m,ac] at he;exact he.symm ▸ n.2
  have v:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card
    (by rcases d with rfl | rfl<;>decide) height aF aG
  have hT:H<= T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have aN:c.card+3*count f.k 3<=289412:=by rw[<- t];exact ak
  have ai:2097152-245000-289412<=(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card y x ai;have aK:q*23968<= T+1:=by rcases d with rfl | rfl<;>decide
  have aJ:q*23963<= T-H+1:=by rcases d with rfl | rfl<;>omega
  have ay (i:I):
    uc6 q T H (ucC f i) (f.k i) =
     (Fintype.card (Seeds (ucC f i) 3665 q T):ℤ) -
      Fintype.card (Seeds (ucC f i-f.k i) 3664 q (T-H)):=by
   have hd:ucC f i<=10136:=by unfold ucC;split_ifs<;>omega
   have aH:q*(3665+2*ucC f i)<= T+1:=by rcases d with rfl | rfl<;>omega
   have aI:q*(3664+2*(ucC f i-f.k i))<= T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i);rcases d with rfl | rfl<;>omega
   have a:=udb (ucC f i) 3665 q T aH;have b:=udb (ucC f i-f.k i) 3664 q (T-H) aI;unfold uc6
   zify [hT] at a b
   linarith only[a,b]
  have aQ:=(uki wY W 3665 q T 23968 (by decide) hsr).1
  have aP:=(uki wY (W-f.WF) 3664 q (T-H) 23963 (by decide) hcr).2
  have aL:=un8 W q T hsr aK;have aB:=un5 W f.WF q T H hWle hT hcr aJ;let R:=↥(regular f);have ab:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have ag (r:R):ucC f r.val=8488:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1;simp[ucC,hr,r.property]
  have af:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 3665 378 23968 (T+3665*H))) =
     (regular f).card*(feeRows 8488 3665 378 23968*(T+3665*H+1)):=by
   exact uvr 8488 3665 378 23968 (T+3665*H) (by decide)
    (by decide) _ (fun r:R=> ucC f r.val) ab ag
  have au:
    (∑ i,Fintype.card (Seeds (ucC f i) 3665 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 3665 378 23968 (T+3665*H))) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 3664 q (T-H) 23963) <
    Fintype.card (TotalSlots wY W 3665 q T 23968) +
     ∑ i,Fintype.card (Seeds (ucC f i-f.k i) 3664 q (T-H)):=by
   rw[f.fw,af]
   have ax:(linearDimension wY (W-f.WF) 3664 q (T-H) 23963 2:ℤ) +
     2*((∑ i,uc6 q T H (ucC f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 8488 3665 378 23968:ℤ)*((T:ℤ)+3665*H+1)) <
     (linearDimension wY W 3665 q T 23968 1:ℤ):=by
    rw[un7 f T H g]
    change (linearDimension 1048575 (W-f.WF) 3664 q (T-H) 23963 2:ℤ)+_ <
     (linearDimension 1048575 W 3665 q T 23968 1:ℤ)
    rw[aL,aB];unfold ueB at v;dsimp only[T,H,W,c] at v ⊢;linarith only[v]
   simp only[ay,Finset.sum_sub_distrib,<- Nat.cast_sum] at ax
   have aO:(((regular f).card*(feeRows 8488 3665 378 23968*(T+3665*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 8488 3665 378 23968:ℤ)*((T:ℤ)+3665*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=3665) (q:=q) (T:=T) (H:=H) (J:=23968)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=> 378) (regular f) 378
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    .exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    .exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) au
  have ah:E.card<=2097152*(42*q):=by
   have aw:Fintype.card R<=2097152:=by
    rw[ab];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul aw height)
  have ao: ∀ j a,((Q.coeff j).coeff a).natDegree<=445915041*q:=by
   intro j a;have:T+3665*H<=445915041*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have ap:ubm Q wY<=41285386131:=by
   have h1:ubm Q wY+756*(regular f).card <=
     W+3665*(f.WF-1048574):=by simpa only[show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) y x ae h1
  have an: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (aM z hz)
    (fun i=> by rw[udz];exact aj z hz i)
    (un6 f g y x (Az z) (aA z hz) (aa z hz) (am z hz))
  have av: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(8110:ℤ)*((Az z).card-(A6430:ℤ))<=339012500:=by
   intro z hz
   have ar (i:I):
     (16220:ℤ)+3665*ucU.charge (f.k i) +
      (if i∈three f then (4052:ℤ) else 0) <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i;have hk:=g i;have e (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder ucC at o;unfold ucU.charge;rw[min_eq_left hk]
    interval_cases h:f.k i
    .have l:=e (by decide);simp[h,l,three] at o ⊢;omega
    .have l:=e (by decide);simp[h,l,three] at o ⊢;omega
    .by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    .have l:=e (by decide);simp[h,l,three] at o ⊢;omega
   have p:=Finset.sum_le_sum (fun i (_:i∈Az z)=> ar i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (aa z hz),
    Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at p
   simp only[nsmul_eq_mul] at p;have aC:=urQ f g (Az z);have aE:=al z hz;rw[<- aC] at aE;have aD:wY-1<= f.WF:=f.lower
   have aq:(ubm Q wY:ℤ)+756*((regular f).card:ℤ) <=
     (16220*A6430-1+756*((regular f).card:ℤ) +
      0*(235680-((f.WF-5242874:ℕ):ℤ))+4052*((three f).card:ℤ)) +
     3665*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub aD] at this
    rw[m,<- t,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at p ⊢
   change _<=(339012500:ℤ);dsimp only[A6430] at aq ⊢;omega
  exact ⟨Q,E,qn,qd.trans (by decide),ah,ao,ap,an,av⟩
 .right
  exact usD q d (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) c.card h3 ae n
