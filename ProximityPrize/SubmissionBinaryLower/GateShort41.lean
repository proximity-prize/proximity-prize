import ProximityPrize.SubmissionBinaryLower.Z43Native
import ProximityPrize.SubmissionBinaryLower.ZTilt64
set_option Elab.async false
set_option linter.all false
noncomputable section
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
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation (priority:=high) "X" =>Polynomial.X
noncomputable def uus:Fin 8->ℕ:=![14032810,59137768774,1981896462,0xdc4e1a5557a6f2,0x11068175a40e7dd7f2,0xd2321a6265b278b3,14444556563416,2261839011502]
private theorem xy9:
 affineMoments 1048575 2282 6147 2283=![2607186,3966398968,0,4159064814671116,0x62ccc2b5ad00aafd,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem xCF:
 affineMoments 1048575 2282 6147 6147=![11426766,41136519844,0,0x993ecb486f97b0,0x9ea16c41ec0a50179,0,0,0]:=by
 apply udB 1048575 2282 6147 2283 1932 0 2282 0 2283 0 0 (by decide) _ _ xy9
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem xStep:
 affineMoments 1048575 2282 6147 6148=![11429048,41150547298,0,0x994c2bf351d675,0x9eb57fc45f72e35c8,0,0,0]:=by
 rw[show (6148:ℕ)=6147+1 by decide,momentsNext,xCF]
 decide +kernel
theorem uDbV:
 affineMoments 1048575 2282 6147 8430=uus:=by
 apply udB 1048575 2282 6147 6148 1141 1 2282 2 2280 2 (-2) (by decide) _ _ xStep
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
noncomputable def uuG:Fin 8->ℕ:=![14017536,59038356480,1979292700,0xdbef4bc8596000,0x10fc8d2beb96171000,0xd1ca3a75fec650de,14416672878440,2257877822340]
private theorem xHy:
 affineMoments 1048575 2281 6143 2282=![2604903,3961189162,0,4153601944949569,0x62a078b44f312f6f,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem xDx:
 affineMoments 1048575 2281 6143 6144=![11416056,41078172140,0,0x99072641679044,0x9e54254f472c8eede,0,0,0]:=by
 apply udB 1048575 2281 6143 2282 1931 0 2281 0 2282 0 0 (by decide) _ _ xHy
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem xJf:
 affineMoments 1048575 2281 6143 8424=![14017536,59038356480,1979292700,0xdbef4bc8596000,0x10fc8d2beb96171000,0xd1ca3a75fec650de,14416672878440,2257877822340]:=by
 apply udB 1048575 2281 6143 6144 1140 1 2280 2 2280 2 (-2) (by decide) _ _ xDx
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem uBeI:
 affineMoments 1048575 2281 6143 8425=uuG:=by
 rw[show (8425:ℕ)=8424+1 by decide,momentsNext,xJf]
 decide +kernel
theorem uCCL (t n₀ n₁ v E z r B:ℤ)
 (h₀:0<=n₀) (h₁:0<=n₁) (hv:0<=v) (hE:0<=E) (hr:0<=r) (hb:0<=B)
 (upper:t<=426756) (hzt:z<=t) (supply:z<=r+n₀+v+E+n₁+B)
 (band:110*n₀+175*n₁+85*(8*t+12*n₀+7*n₁-2097176)<=20971520+690*v/\12*t+20*n₀+21*(n₁+(8*t+12*n₀+7*n₁-2097176))<=8388608+160*v/\3*t<=3*n₀+4*(n₁+(8*t+12*n₀+7*n₁-2097176))+4/\(3*n₁+2*E+16*v+2*B<=1536+(8*t+12*n₀+7*n₁-2097176)\/93*n₁+32*(2*E+16*v+4*B)<=35*(8*t+12*n₀+7*n₁-2097176)))
 (cost:2097176+16*v+E+4*B<=8*t+12*n₀+7*n₁):
 0 < -0x8b910e33e05b02c1dc+9540366039929856*t+0x3e7e8cf83936c8*n₀+8761672622486126*n₁-9871954206973552*v+325463830522484*E-1772119174771946*z+1770149083627652*r/\
 0 < -0x8b97ff0b06c8b735dc+9540365521281024*t+0x3e7eb3579f2f50*n₀+8761837911732684*n₁-9871430827583142*v+325492236867630*E-1772192408601846*z+1768609323926284*r/\
 0 < -0x8b9af3085259bd0c1f+9540292287451124*t+0x3e7ed9d5588b18*n₀+8762003229789588*n₁-9871430827583142*v+325632121377318*E-1772045844602852*z+1768389477885576*r/\
 0 < -0x117221c644ffdaa5e26+0x43c9d320d6c400*t+0x7cfd19eee80e5e*n₀+0x3e4163bfd5f648*n₁-0x4624fae6a069c2*v+650927660566744*E-3544238346940130*z+3540298164653824*r/\
 0 < -0x1172ffe129cd9134626+0x43c9d2e302dc00*t+0x7cfd66adb3ff6e*n₀+0x3e41b0b7d97504*n₁-0x4624072ef0fa2e*v+650984473257036*E-3544384814599930*z+3537218645251088*r/\
 0 < -0x11735e60d33fb1ef2ac+0x43c9b0c8dbbbe8*t+0x7cfdb3a926b6fe*n₀+0x3e41fdb34c2c94*n₁-0x4624072ef0fa2e*v+651264242276412*E-3544091686601942*z+3536778953169672*r:=by
 rcases band with ⟨_,_,location,hits|hits⟩
 ·refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith only[h₀,hv,hE,hzt,supply,cost,location,hits]
 ·refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith only[h₀,h₁,hb,hzt,supply,cost,location,hits]
noncomputable abbrev uc0:Plan:=⟨2840,2282,858,6147,0,680606430,0,0,132,0⟩
def u7Y (q:ℕ):CapWitness:=
 ⟨true,847,11044584078,94,141,428024,8704999369,(if q=1 then 19747486295 else 35143552422),0,0⟩
def uiF (q:ℕ) (c:Fin 3):ℕ:=![5*q,42*q,42*q] c
def uiG (q:ℕ) (c:Fin 3):ℕ:=![0,0,37*q] c
private theorem uA3W:
 rankKerD 1981 2281=5775649082/\localMoment 1981 2281=12947360104546:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uA3X:
 rankKerD 1982 2281=5782135177/\localMoment 1982 2281=12965367453563:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uA3Y:
 rankKerD 1982 2282=5784100330/\localMoment 1982 2282=12972447244771:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uA3Z:
 rankKerD 2112 2281=6662001632/\localMoment 2112 2281=15459559319248:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uA3a:
 rankKerD 2114 2282=6678347970/\localMoment 2114 2282=15508620317820:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uA3j:
 rankKerD 2837 2281=12963638972/\localMoment 2837 2281=35864535214723:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uA3k:
 rankKerD 2838 2281=12973986145/\localMoment 2838 2281=35901276382922:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uA3l:
 rankKerD 2840 2282=12998884361/\localMoment 2840 2282=35992091767490:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
noncomputable def ukW (c:Fin 6):ℤ × ℤ × ℤ:=![(1965153,5782135177,-7079791208),(8451248,5775649082,-25087140225),(8451248,5775649082,-25087140225),(24898216,12973986145,-90815384568),(16346338,6662001632,-49060998572),(35245389,12963638972,-127556552767)] c
def ukY:Fin 6->ℤ:=![0,0,0,3094806,0,0]
def ukw:Fin 6->ℤ:=![0,0,0,0,318648,0]
def ukx:Fin 6->ℤ:=![0,0,0,0,2813731140,0]
def umj:ℕ:=16126894
theorem xFN:
 (∑ i:Fin 1141,(uc0.J+3*uc0.s+2*i.val+1))=umj:=by
 have total (a:ℕ):(∑ i:Fin 1141,(a+2*i.val+1))=1141*(a+1)+2*(1141*1140/2):=by
  have eq (i:Fin 1141):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only[eq,Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw[Finset.sum_fin_eq_sum_range]
  have cutEq:(∑ i∈Finset.range 1141,if h:i<1141 then (⟨i,h⟩:Fin 1141).val else 0)=
   ∑ i∈Finset.range 1141,i:=by
   apply Finset.sum_congr rfl
   intro i hi
   simp[Finset.mem_range.mp hi]
  rw[cutEq,Finset.sum_range_id]
  omega
 rw[total]
 decide
private theorem uxM (n:ℕ) (a b c:ℤ):
 6*(∑ i∈Finset.range n,(a+b*(i:ℤ)+c*(i:ℤ)*(i:ℤ)))=
  6*(n:ℤ)*a+3*(n:ℤ)*((n:ℤ)-1)*b +
   (n:ℤ)*((n:ℤ)-1)*(2*(n:ℤ)-1)*c:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem u81 (s J T H depth d:ℕ):
 usa s J T H depth d=
  (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*d))*((T:ℤ)+1) +
  (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*i+J+5*i+1)))*(H:ℤ):=by
 unfold usa
 rw[Finset.sum_mul,Finset.sum_mul,<- Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 ring
private theorem uDhn:
 (∑ i∈Finset.range 132,(((((2282:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=318648:=by
 have h:=uxM 132 2283 2 0
 have eq:(∑ i∈Finset.range 132,(((((2282:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=
  ∑ i∈Finset.range 132,((2283:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 132,((2283:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem uDho:
 (∑ i∈Finset.range 132,
  (((((2282:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((6147+2282:ℕ):ℤ)+5*i+1))))=
  2813731140:=by
 have h:=uxM 132 19245690 30558 12
 have eq:(∑ i∈Finset.range 132,
  (((((2282:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((6147+2282:ℕ):ℤ)+5*i+1))))=
  ∑ i∈Finset.range 132,((19245690:ℤ)+(30558:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 132,((19245690:ℤ)+(30558:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
def weg:Fin 6->ℤ:=![0,0,0,41587955123,0,0]
def uie (q H:ℕ) (n:Fin 6->ℤ):ℤ:=
 let T:ℤ:=q*uc0.seed
 ∑ c,n c*((ukW c).1*(T+1)+(ukW c).2.1*H+(ukW c).2.2*q +
  ukY c*(T+(uc0.s:ℤ)*H+1)-weg c*q +
  ukw c*(T+1)+ukx c*H)
theorem xB8 (q H:ℕ) (n:Fin 6->ℕ):
 uxv uc0 q H n=uie q H (fun c=>n c):=by
 unfold uxv uie
 apply Finset.sum_congr rfl
 intro c _
 have hp:wi4 uc0 q H c=
  (ukW c).1*(q*uc0.seed+1) +
  (ukW c).2.1*H+(ukW c).2.2*q:=by
  fin_cases c <;>
   norm_num[wi4,ukW,uc0,Plan.base,wrR,wiL,wfL,
    uA3W.1,uA3W.2,
    uA3X.1,uA3X.2,
    uA3Y.1,uA3Y.2,
    uA3Z.1,uA3Z.2,
    uA3a.1,uA3a.2,
    uA3j.1,uA3j.2,
    uA3k.1,uA3k.2,
    uA3l.1,uA3l.2] <;>
   ring
 have hr:weF uc0 q H c=
  ukY c*(q*uc0.seed+(uc0.s:ℤ)*H+1)-weg c*q:=by
  fin_cases c
  ·simp[weF,weg,ukY,ubo.TightTests,ubo.Slice]
  ·simp[weF,weg,ukY,ubo.TightTests,ubo.Slice,Plan.base,wiL,wfL]
   exact Fintype.card_eq_zero_iff.mpr ⟨fun a =>Fin.elim0 a.1.1⟩
  ·simp[weF,weg,ukY,ubo.TightTests,ubo.Slice]
  ·change (Fintype.card (ubo.TightTests 2840 2282 858 6147 q
    (q*680606430+2282*H)):ℤ)=3094806*((q:ℤ)*680606430+2282*H+1)-41587955123*q
   have ct:=ubo.uvV 2840 2282 858 6147 q (q*680606430+2282*H) (by decide) (by decide) (by omega)
   rw[show ubo.usd 2840 2282 858 6147=249527730738 by decide] at ct
   generalize Fintype.card (ubo.TightTests 2840 2282 858 6147 q (q*680606430+2282*H))=nn at ct ⊢
   clear*-ct
   zify at ct
   norm_num at ct ⊢
   linarith only[ct]
  ·simp[weF,weg,ukY,ubo.TightTests,ubo.Slice]
  ·simp[weF,weg,ukY,ubo.TightTests,ubo.Slice]
 have ht:unv uc0 q H c=
  ukw c*(q*uc0.seed+1)+ukx c*H:=by
  fin_cases c
  ·simp[unv,ukw,ukx]
  ·simp[unv,ukw,ukx]
  ·simp[unv,ukw,ukx,usa]
  ·simp[unv,ukw,ukx]
  ·change usa 2282 (6147+2282) (q*680606430) H 132 1=
    318648*((q:ℤ)*680606430+1)+2813731140*H
   rw[u81,uDhn,uDho]
   push_cast;ring
  ·simp[unv,ukw,ukx]
 rw[hp,hr,ht]
 ring
def unW (wf:ℤ) (n:Fin 6->ℤ):ℤ:=
 2*(1982*(A6430:ℤ)+(∑ c,n c*wfL uc0 c)+858*n 5+
  0*(0+1048574-wf))-1
def ukX (q H h:ℕ) (a:Profile):ℤ:=
 let W:=unW a.wf a.counts
 let T:ℤ:=q*uc0.seed
 wcR uus W T q h a.tau 1 -
  wcR uuG (W-a.wf) (T-H) q h a.tau 2 -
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
 ∀ q:ℕ,q=1\/q=2->∀ c:Fin 3,
  0<uf6 q (uiF q c) (uiG q c) a r
theorem xEA (a:Profile) (r B:ℤ) (hb:0<=B) (upper:a.wf<=5669630)
 (ht:0<=a.wf-5242874) (hn0:0<=a.n0) (hn1:0<=a.n1) (hv:0<=a.n3)
 (hE:0<=a.e2) (_hf:0<=a.e1) (hr:0<=r) (hfle:a.e1<=a.n1)
 (hZ:2097176+16*a.n3+a.e2+4*B<=8*(a.wf-5242874)+12*a.n0+7*a.n1)
 (hzt:a.tau<=a.wf-5242874)
 (hzsup:a.tau<=r+a.n0+a.n3+a.e2+a.e1+B)
 (hplane:(a.wf-5242874)+2*(a.n0+a.n1)<=529398)
 (hderiv:1000*(a.wf-5242874)+1360*(a.n0+a.n1)<334037001+1053*a.n3)
 (band:110*a.n0+175*a.n1+85*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)<=20971520+690*a.n3/\12*(a.wf-5242874)+20*a.n0+21*(a.n1+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))<=8388608+160*a.n3/\3*(a.wf-5242874)<=3*a.n0+4*(a.n1+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))+4/\(3*a.n1+2*a.e2+16*a.n3+2*B<=1536+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)\/93*a.n1+32*(2*a.e2+16*a.n3+4*B)<=35*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)))
 (hEv:a.e2+3*a.n3<=285962):
 uxV a r:=by
 set t:ℤ:=a.wf-5242874
 have hwf:a.wf=t+5242874:=by dsimp[t];ring
 have hWexp:unW a.wf a.counts=
  9452510191-1716*(a.n0+a.n1)-1452*a.e2:=by
  unfold unW Profile.counts wfL uc0 A6430
  rw[Fin.sum_univ_six]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine ⟨?_,?_,?_⟩
 ·
  dsimp only
  rw[hWexp]
  change 1048575*((6147:ℤ)+2282)+a.tau*2282<=_
  rcases band with ⟨room,_,_,hits|hits⟩<;>linarith only[hn1,hv,hr,hb,hzt,hzsup,hfle,room,hits]
 ·
  dsimp only
  rw[hWexp,hwf]
  change 1048575*((6147:ℤ)+2282-5)+a.tau*(2282-1)<=_
  rcases band with ⟨room,_,_,hits|hits⟩<;>linarith only[hn1,hv,hr,hb,hzt,hzsup,hfle,room,hits]
 ·have all:=uCCL t a.n0 a.n1 a.n3 a.e2 a.tau r B hn0 hn1 hv hE hr hb
   (by linarith only[hwf,upper]) hzt (by linarith only[hzsup,hfle]) band hZ
  obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl | rfl<;>fin_cases c
  ·have hval:uf6 1 (uiF 1 0) (uiG 1 0) a r=
    -0x8b910e33e05b02c1dc+9540366039929856*t+0x3e7e8cf83936c8*a.n0+8761672622486126*a.n1-9871954206973552*a.n3+325463830522484*a.e2-1772119174771946*a.tau+1770149083627652*r:=by
    unfold uf6 ukX ukQ umU
     wcR uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,weg,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 0) (uiG 1 0) a r
   rw[hval];exact c0
  ·have hval:uf6 1 (uiF 1 1) (uiG 1 1) a r=
    -0x8b97ff0b06c8b735dc+9540365521281024*t+0x3e7eb3579f2f50*a.n0+8761837911732684*a.n1-9871430827583142*a.n3+325492236867630*a.e2-1772192408601846*a.tau+1768609323926284*r:=by
    unfold uf6 ukX ukQ umU
     wcR uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,weg,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 1) (uiG 1 1) a r
   rw[hval];exact c1
  ·have hval:uf6 1 (uiF 1 2) (uiG 1 2) a r=
    -0x8b9af3085259bd0c1f+9540292287451124*t+0x3e7ed9d5588b18*a.n0+8762003229789588*a.n1-9871430827583142*a.n3+325632121377318*a.e2-1772045844602852*a.tau+1768389477885576*r:=by
    unfold uf6 ukX ukQ umU
     wcR uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,weg,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 2) (uiG 1 2) a r
   rw[hval];exact c2
  ·have hval:uf6 2 (uiF 2 0) (uiG 2 0) a r=
    -0x117221c644ffdaa5e26+0x43c9d320d6c400*t+0x7cfd19eee80e5e*a.n0+0x3e4163bfd5f648*a.n1-0x4624fae6a069c2*a.n3+650927660566744*a.e2-3544238346940130*a.tau+3540298164653824*r:=by
    unfold uf6 ukX ukQ umU
     wcR uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,weg,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 0) (uiG 2 0) a r
   rw[hval];exact c3
  ·have hval:uf6 2 (uiF 2 1) (uiG 2 1) a r=
    -0x1172ffe129cd9134626+0x43c9d2e302dc00*t+0x7cfd66adb3ff6e*a.n0+0x3e41b0b7d97504*a.n1-0x4624072ef0fa2e*a.n3+650984473257036*a.e2-3544384814599930*a.tau+3537218645251088*r:=by
    unfold uf6 ukX ukQ umU
     wcR uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,weg,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 1) (uiG 2 1) a r
   rw[hval];exact c4
  ·have hval:uf6 2 (uiF 2 2) (uiG 2 2) a r=
    -0x11735e60d33fb1ef2ac+0x43c9b0c8dbbbe8*t+0x7cfdb3a926b6fe*a.n0+0x3e41fdb34c2c94*a.n1-0x4624072ef0fa2e*a.n3+651264242276412*a.e2-3544091686601942*a.tau+3536778953169672*r:=by
    unfold uf6 ukX ukQ umU
     wcR uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,weg,ukW,ukY,ukw,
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
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation (priority:=high) "X" =>Polynomial.X
attribute [local irreducible] rankKerD localMoment
section
noncomputable def ulZ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 (2*(1982*(A6430:ℤ)+(∑ i,(missed uc0 f i:ℤ))+
  858*(three f).card+0*(0+1048574-(f.WF:ℤ)))-1).toNat
private theorem uAmI {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (hw:f.WF<=5669630):
 (ulZ f:ℤ)=
  2*(1982*(A6430:ℤ)+(∑ i,(missed uc0 f i:ℤ))+
  858*(three f).card+0*(0+1048574-(f.WF:ℤ)))-1:=by
 unfold ulZ
 apply Int.toNat_of_nonneg
 have h:0<=∑ i,(missed uc0 f i:ℤ):=Finset.sum_nonneg (fun i _=>Int.natCast_nonneg _)
 unfold A6430
 omega
def u3c {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (d:K[X][X]) (rho:K[X]):Prop:=
 let S:=uc0.s
 let J:=uc0.J
 let T:=q*uc0.seed
 let H:=mixed q f.F
 let W:=ulZ f+2282*rho.natDegree
 let R:=↥(regularSites f)
 let E:=↥(wfV f)
 (∑ i,Fintype.card (Seeds (primary uc0 f i) S q T)) +
  (∑ i:R,Fintype.card (ubo.TightTests (wja uc0 f i.val) S (missed uc0 f i.val) J q (T+S*H))) +
  Fintype.card (ud2 E S (J+S) T H (fun e=>missed uc0 f e.val)) +
  Fintype.card (uwS 1141 J S (T+S*H) rho.natDegree) +
  Fintype.card (GradedSlots wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary uc0 f i-f.k i) (S-1) q (T-H))) +
  Fintype.card (ud7 E S (J+S) T H (fun e=>missed uc0 f e.val) (fun e=>tailDegree f e.val))
def u3b {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (d:K[X][X]) (rho:K[X]):Prop:=
 ∀ u:Global K wY (ulZ f+2*1141*rho.natDegree) uc0.s q (q*uc0.seed),
  (changedOrdinate (shearRatio d) (source q (q*uc0.seed) u)).natDegree<=uc0.J->
  u0J f.F rho 1141 uc0.J (q*uc0.seed+uc0.s*mixed q f.F) u=0->
  umZ (rho^(2*1141))∣resultant f.F (source q (q*uc0.seed) u) 1 uc0.s
private theorem xDi (q H h:ℕ) (hq:q=1\/q=2) (hi:H<=42*q)
 (room:h+5*q<=H) (a:Profile) (r:ℤ)
 (positive: ∀ c:Fin 3,0<uf6 q (uiF q c) (uiG q c) a r):
 0<uf6 q H h a r:=by
 have p₀:0<uf6 q (5*q) 0 a r:=positive 0
 have p₁:0<uf6 q (42*q) 0 a r:=positive 1
 have p₂:0<uf6 q (42*q) (37*q) a r:=positive 2
 have debtLine:37*(q:ℤ)*uie q H a.counts=
  (42*(q:ℤ)-H)*uie q (5*q) a.counts +
  ((H:ℤ)-5*q-h)*uie q (42*q) a.counts +
  h*uie q (42*q) a.counts:=by
  unfold uie
  push_cast
  simp only[Finset.mul_sum,<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _;ring
 have eq:37*(q:ℤ)*ukX q H h a=
  (42*(q:ℤ)-H)*ukX q (5*q) 0 a +
  ((H:ℤ)-5*q-h)*ukX q (42*q) 0 a +
  h*ukX q (42*q) (37*q) a:=by
  unfold ukX
  push_cast
  have lhs:=xpz uus q H h (unW a.wf a.counts)
   (q*uc0.seed) a.tau 1 0
  have rhs:=xpz uuG q H h (unW a.wf a.counts-a.wf)
   (q*uc0.seed) a.tau 2 1
  simp only[zero_mul,sub_zero,one_mul] at lhs rhs
  linear_combination lhs-rhs-2*debtLine
 have delta:37*(q:ℤ)*ukQ q H h=
  (42*(q:ℤ)-H)*ukQ q (5*q) 0 +
  ((H:ℤ)-5*q-h)*ukQ q (42*q) 0 +
  h*ukQ q (42*q) (37*q):=by
  unfold ukQ umU
  push_cast;ring
 have eq':37*(q:ℤ)*uf6 q H h a r=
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
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have:=mul_pos e p₀;have:=mul_nonneg z₁ p₁.le;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_pos e p₁;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_nonneg z₁ p₁.le;have:=mul_pos e p₂;omega
private theorem xx7 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (cap: ∀ i,f.k i<=3) (hi:f.WF<=5669630):
 (ulZ f:ℤ)=unW (f.WF:ℤ) (fun c=>wfC f c):=by
 have hm:(∑ i,(missed uc0 f i:ℤ))=∑ c,(wfC f c:ℤ)*wfL uc0 c:=by
  rw[<-zgR f (fun c=>(wfL uc0 c:ℤ))]
  exact Finset.sum_congr rfl fun i _=>congrArg (fun x:ℕ=>(x:ℤ)) (xO5 uc0 f i (cap i)).2.1.symm
 rw[uAmI f hi,hm,unW,(jXl f cap).2.2.2.2.2]
 rfl
theorem xw1 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (height:mixed q f.F<=42*q)
 {z:K} {P:K[X]} {Az:Finset I} (native:NativeAt f z P Az)
 (cap: ∀ i,f.k i<=3) (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (rho:K[X]) (hi:f.WF<=5669630) (pass:uxV (wcQ native d.natDegree) rho.natDegree):
 u3c f d rho:=by
 let p:=uc0
 let H:=mixed q f.F
 let h:=seedDegree d
 let tau:=d.natDegree
 let r:=rho.natDegree
 let W:=ulZ f+2282*r
 let T:=q*p.seed
 let a:=wcQ native tau
 have wEq:(W:ℤ)=unW a.wf a.counts+2282*(r:ℤ):=by
  dsimp only[W]
  push_cast
  rw[<- xrg native cap tau,xx7 f cap hi]
  simp only[a,wcQ,native.weight]
 have aW:a.wf=(f.WF:ℤ):=by simp only[a,wcQ,native.weight]
 have aT:a.tau=(tau:ℤ):=rfl
 have hrooms:f.WF<=W/\1048575*(p.J+p.s)+tau*p.s<=W/\
  1048575*(p.J-4+(p.s-1))+tau*(p.s-1)<=W-f.WF:=by
  have sr:=pass.1
  have cr:=pass.2.1
  rw[<- wEq,aT] at sr
  rw[<- wEq,aW,aT] at cr
  dsimp only[p,uc0] at sr cr ⊢
  omega
 obtain ⟨wle,sr,cr⟩:=hrooms
 have hshape:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hseedRooms:H<=T/\q*(p.J+p.s)+h*p.s<=T+1/\
  q*(p.J-4+(p.s-1))+h*(p.s-1)<=T-H+1:=by
  dsimp only[T,p,uc0,H,h] at *
  rcases hq with rfl | rfl<;>omega
 obtain ⟨hT,ss,cs⟩:=hseedRooms
 have pos:=xDi q H h hq height hshape a r (pass.2.2 q hq)
 have src:=(ufl 1048575 W p.s q T p.J tau h (by decide) sr ss).1
 have cof:=(ufl 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h (by decide) cr cs).2
 have hsrcEq:rectangleDimension 1048575 W p.s q T p.J tau h 1=
  wcR uus W ((q:ℤ)*p.seed) q h tau 1:=by
  change rectangleDimension 1048575 W 2282 q (q*680606430) 6147 tau h 1=
   wcR uus W ((q:ℤ)*680606430) q h tau 1
  have ht:((q*680606430:ℕ):ℤ)=(q:ℤ)*680606430:=by push_cast;rfl
  rw[<- ht]
  exact (ufm 1048575 W 2282 q (q*680606430) 6147 tau h 1 (by decide) (by decide)).trans
   (congrArg (fun m=>wcR m W (q*680606430:ℕ) q h tau 1) uDbV)
 have hcofEq:rectangleDimension 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h 2=
  wcR uuG ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2:=by
  change rectangleDimension 1048575 (W-f.WF) 2281 q (q*680606430-H) 6143 tau h 2=
   wcR uuG ((W:ℤ)-f.WF) ((q:ℤ)*680606430-H) q h tau 2
  have ht:((q*680606430-H:ℕ):ℤ)=(q:ℤ)*680606430-H:=by
   rw[Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw[<- Nat.cast_sub wle,<- ht]
  exact (ufm 1048575 (W-f.WF) 2281 q (q*680606430-H) 6143 tau h 2 (by decide) (by decide)).trans
   (congrArg (fun m=>wcR m (W-f.WF:ℕ) (q*680606430-H:ℕ) q h tau 2) uBeI)
 rw[hsrcEq] at src
 rw[hcofEq] at cof
 have hprim: ∀ i:I,primary p f i<=11000:=by
  intro i;have hi0:=cap i;unfold uoj.primary missed;dsimp only[p,uc0,Plan.base];interval_cases e0:f.k i<;>split_ifs<;>decide
 have debt:=FnE p f cap H hT (by decide)
  (fun i=>by have:=hprim i;dsimp only[p,uc0] at *;rcases hq with rfl | rfl<;>omega)
  (fun i=>by have:=hprim i;have:=Nat.sub_le (primary p f i) (f.k i);dsimp only[p,uc0] at *;rcases hq with rfl | rfl<;>omega)
 have de:uxv p q H (wfC f)<=uie q H a.counts:=
  le_of_eq ((xB8 q H (wfC f)).trans
   (congrArg (uie q H) (xrg native cap tau)))
 have debt':=le_trans debt de
 let extRows:=Fintype.card (uwS 1141 p.J p.s (T+p.s*H) r)
 have eRows:(extRows:ℤ)=(umj:ℤ)*((q:ℤ)*p.seed+(p.s:ℤ)*H+1)*r:=by
  dsimp only[extRows,T,p]
  rw[Fn1,xFN]
  push_cast;rfl
 have hwfEq:wcR uus W ((q:ℤ)*p.seed) q h tau 1 -
  wcR uuG ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
  2*uie q H a.counts-2*(extRows:ℤ)=uf6 q H h a r:=by
  unfold uf6 ukX ukQ umU wcR
  rw[wEq,<- aW,<- aT,eRows]
  ring
 have hpos':0 < wcR uus W ((q:ℤ)*p.seed) q h tau 1 -
  wcR uuG ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
  2*uie q H a.counts-2*(extRows:ℤ):=hwfEq.symm ▸ pos
 dsimp only[u3c]
 rw[uf2 wY (ulZ f+2282*rho.natDegree-f.WF) (uc0.s-1) q
  (q*uc0.seed-mixed q f.F) (uc0.J-4) d.natDegree (seedDegree d) (by decide:1<wY),
  uf2 wY (ulZ f+2282*rho.natDegree) uc0.s q
   (q*uc0.seed) uc0.J d.natDegree (seedDegree d) (by decide:1<wY)]
 dsimp only[p,T,H,h,tau,r,W,extRows,uc0] at src cof debt' hpos' ⊢
 dsimp only[wY]
 apply Int.ofNat_lt.mp
 simp only[Nat.cast_add]
 linarith only[src,cof,debt',hpos']
end
section
def u3a (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=15275/\
  E.card<=2097152*(42*q)+1000000000*q/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=680702274*q)/\
  ubm Q wY<=16221829331/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(1982:ℤ)*((Az z).card-(A6430:ℤ))<=221600599)
private theorem uBUq (wf n0 n1 v E B:ℤ) (hn0:0<=n0) (hn1:0<=n1) (hv:0<=v) (hE:0<=E) (hB:0<=B)
 (hZ:2097176+16*v+E+4*B<=8*(wf-5242874)+12*n0+7*n1)
 (hband:110*n0+175*n1+85*(8*(wf-5242874)+12*n0+7*n1-2097176)<=20971520+690*v/\12*(wf-5242874)+20*n0+21*(n1+(8*(wf-5242874)+12*n0+7*n1-2097176))<=8388608+160*v/\3*(wf-5242874)<=3*n0+4*(n1+(8*(wf-5242874)+12*n0+7*n1-2097176))+4/\(3*n1+2*E+16*v+2*B<=1536+(8*(wf-5242874)+12*n0+7*n1-2097176)\/93*n1+32*(2*E+16*v+4*B)<=35*(8*(wf-5242874)+12*n0+7*n1-2097176))):
 wf<=5557450/\v<=26215/\E<=128000:=by
 obtain ⟨_,space,_,hits⟩:=hband
 refine ⟨?_,?_,?_⟩
 ·linarith only[hn0,hn1,hE,hB,hZ,space]
 ·linarith only[hn0,hn1,hE,hB,hZ,space]
 ·rcases hits with h|h<;>linarith only[hn0,hn1,hv,hB,space,h]
private theorem uCDJ (w reg ex3 ex2 wf c lineSum ordSum gap:ℤ)
 (hwt:w+1716*reg<=
  2*(1982*(A6430:ℤ)+858*reg+132*ex2+858*ex3)-1+2282*(wf-1048574)+0)
 (hord:(2*1982)*c+2*858*ex3+2282*ordSum<=lineSum)
 (charge:gap=wf-1048574-ordSum)
 (hg:gap<=82300) (he:ex2<=128000):
 w-lineSum+2*1982*(c-(A6430:ℤ))<=221600599:=by
 linarith only[hwt,hord,charge,hg,he]
private theorem xFF (a r u e:ℕ)
 (z:a=uc0.b*r+uc0.u*u+uc0.v*e):a=858*r+132*e:=by
 dsimp only[uc0] at z
 simpa only [Nat.zero_mul,Nat.add_zero] using z
theorem xA9 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669630)
 (height:mixed q f.F<=42*q) (kcap: ∀ i,f.k i<=3)
 (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=529398)
 (deriv:ujF.DerivativeGate f)
 (evCap:ucu.exceptionalCount f+3*(three f).card<=285962)
 (vCap:(three f).card<=95320)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
 (agreement: ∀ t∈S,A6430<=(Az t).card)
 (floor:∀ t∈S,(0:ℤ)*0<=(0:ℤ)*G_val f.WF f.k (Az t))
 (gap: ∀ t∈S,G_val f.WF f.k (Az t)<82301)
 {z:K} (d:NativeAt f z (P z) (Az z))
 (s:ubh d.D) (mid:d.D.gj 1=0) (mzero:(f.F.coeff 1).coeff 2=0)
 (R T:FractionRing K[X])
 (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2)=
  (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
 (band: ∀ outside:Finset (AlgebraicClosure K),
  (∀ x∈outside,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x)/\
   ((d.D.gj 2).map ucP.ι).eval x=0/\((d.D.gj 0).map ucP.ι).eval x=0)->
  110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)<=20971520+690*(d.D.n3:ℤ)/\12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))<=8388608+160*(d.D.n3:ℤ)/\3*((d.D.W_F:ℤ)-5242874)<=3*(d.D.n0:ℤ)+4*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))+4/\(3*(d.D.n1:ℤ)+2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)<=1536+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)\/93*(d.D.n1:ℤ)+32*(2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))<=35*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
 (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
 (rho:K[X]) (pn:rho≠0) (away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0)
 (supply:u9X d.D rho.natDegree)
 (bad:Finset K) (badCard:bad.card<=1000000000*q)
 (units: ∀ t∈S,t ∉ bad->IsCoprime rho (((ubu f.F t).coeff 1).eval (P t)))
 (jetFactor:u3b f den rho):
 u3a u₀ u₁ q S P Az:=by
 have dcap: ∀ i,d.D.k i<=3:=fun i=>d.orders.symm ▸ kcap i
 obtain ⟨c0,c1,_,c3⟩:=ueQ d kcap
 have hExEq:ucu.exceptionalCount f=exceptional d.D:=ucu.uss d
 have h3eq:(three f).card=count f.k 3:=rfl
 have hPlaneD:(d.D.W_F-5242874)+2*(d.D.n0+d.D.n1)<=529398:=by
  rw[d.weight,c0,c1];exact plane
 have hEvD:exceptional d.D+3*d.D.n3<=285962:=by
  rw[<- hExEq,c3,<- h3eq];exact evCap
 obtain ⟨B,_,countB,common⟩:=supply
 have hZ:=uqc.uAYB s mid dcap R T normal B common
 have hwD:5242874<=d.D.W_F:=by rw[d.weight];exact wfLo
 have taxB:tax d.D<=rho.natDegree+d.D.n0+finiteOnes d.D+exceptional d.D+d.D.n3+B.card:=countB
 have hDegG2:(d.D.gj 2).natDegree<=d.D.W_F-5242874:=by
  have h:=d.D.uh3 2
  have hw5:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
  rw[hw5] at h
  have hsub:d.D.W_F+1-5242875=d.D.W_F-5242874:=Nat.succ_sub_succ d.D.W_F 5242874
  exact hsub ▸ h
 have hzt:tax d.D<=d.D.W_F-5242874:=by
  have hden:(denominator (d.D.gj 2)).natDegree<=(d.D.gj 2).natDegree:=by
   obtain ⟨g,gn,_,fact⟩:=udk.u6m (d.D.gj 2) d.D.ucc
   have hdn:denominator (d.D.gj 2)≠0:=fun h=>d.D.ucc (by simpa [h] using fact.symm)
   have hd:=congrArg Polynomial.natDegree fact
   rw[Polynomial.natDegree_mul gn hdn] at hd
   omega
  exact hden.trans hDegG2
 have hpass:uxV (wcQ d den.natDegree) rho.natDegree:=by
  apply xEA (wcQ d den.natDegree) rho.natDegree B.card
  ·exact Int.natCast_nonneg _
  ·simp only[wcQ,d.weight];omega
  ·simp only[wcQ];rw[d.weight];omega
  ·simp only[wcQ];exact Int.natCast_nonneg _
  ·simp only[wcQ];exact Int.natCast_nonneg _
  ·simp only[wcQ];exact Int.natCast_nonneg _
  ·simp only[wcQ];exact Int.natCast_nonneg _
  ·simp only[wcQ];exact Int.natCast_nonneg _
  ·exact Int.natCast_nonneg _
  ·simp only[wcQ];exact_mod_cast u0L d.D
  ·simp only[wcQ];omega
  ·simp only[wcQ,<- stable];rw[d.weight] at hzt ⊢;omega
  ·simp only[wcQ,<- stable];unfold exceptional finiteOnes at taxB;omega
  ·simp only[wcQ]
   have hw:5242874<=d.D.W_F:=by rw[d.weight];exact wfLo
   have h1:((d.D.W_F-5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)<=529398:=by
    exact_mod_cast hPlaneD
   rwa [Nat.cast_sub hw] at h1
  ·unfold ujF.DerivativeGate at deriv
   simp only[wcQ,d.weight,c0,c1]
   omega
  ·exact band B common
  ·simp only[wcQ];unfold exceptional at hEvD;exact_mod_cast hEvD
 have hsurp:=xw1 hq f height d kcap den red rho wfHi hpass
 have hH:mixed q f.F<=q*uc0.seed:=
  height.trans (by simpa only [Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide:42<=uc0.seed))
 have hwf:wY-1<=f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain ⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩:=
  VBn uc0 rfl (by decide) (by decide) (ulZ f) 1141
   f mzero den red hH hwf rho pn away jetFactor
   (by rw[show 2*1141=2282 by decide];exact hsurp)
 have qd':Q.natDegree<=15275:=qd.trans (by decide:uc0.J+4*uc0.s<=15275)
 let E:=Eold ∪ bad
 have hLoss:E.card<=2097152*(42*q)+1000000000*q:=
  (Finset.card_union_le Eold bad).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) badCard)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=680702274*q:=by
  intro j a
  have h2:q*uc0.seed+uc0.s*mixed q f.F<=680702274*q:=by
   change q*680606430+2282*mixed q f.F<=680702274*q;omega
  exact (seed j a).trans h2
 have hEx2Eq:(ex2 f).card=ucu.exceptionalCount f:=by
  have same:ujU d.D=ex2 f:=(uAVg d).2
  rw[<- same,urY]
  exact (ucu.uss d).symm
 have hms:(∑ i,missed uc0 f i)=858*(regular f).card+132*(ex2 f).card:=by
  exact xFF _ _ _ _ (Vok uc0 rfl f kcap)
 have hbase3000:uc0.base=1982:=by decide
 have hw1:wY-1=1048574:=by decide
 have htight:(f.WF:ℤ)<=5557450/\((three f).card:ℤ)<=26215/\((ex2 f).card:ℤ)<=128000:=by
  have hb:=uBUq d.D.W_F d.D.n0 d.D.n1 d.D.n3 (ucu.nativeExceptional d.D) B.card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by unfold exceptional finiteOnes at taxB;omega) (band B common)
  rw[d.weight] at hb
  have hEx2D:(ex2 f).card=ucu.nativeExceptional d.D:=by rw[hEx2Eq];exact hExEq
  rw[hEx2D,h3eq,<-c3];exact hb
 have hwtZ:(ubm Q wY:ℤ)+1716*((regular f).card:ℤ)<=
  2*(1982*(A6430:ℤ)+858*((regular f).card:ℤ)+132*((ex2 f).card:ℤ)+
   858*((three f).card:ℤ))-1+2282*((f.WF:ℤ)-1048574)+0:=by
  have hfl:1048574<=f.WF:=by omega
  rw[hw1] at wt
  have hs:=Int.ofNat_le.mpr wt
  push_cast [Nat.cast_sub hfl] at hs
  rw[uAmI f wfHi,<-Nat.cast_sum,hms] at hs
  push_cast at hs
  linarith only[hs]
 have hWmax:ubm Q wY<=16221829331:=by
  unfold A6430 at hwtZ
  omega
 have hRoot: ∀ t∈S,t ∉ E->BCHKSSubstitutionVanish.triEval Q t (P t)=0:=by
  intro t ht he
  obtain ⟨b⟩:=native t ht
  have pd:(P t).natDegree<=wY:=b.message ▸ b.D.hPdeg
  have eq:evalContact (ubu f.F t) (P t)=0:=by
   rw[<- b.message,<- b.contact]
   unfold ubY.ubN.F
   exact b.D.hFvan
  have fit (i:I):i∈Az t↔(P t).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval t:=by
   rw[udz,<- b.fitSet,b.fullFits,b.message,b.received]
  exact capture t (fun h=>he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq fit
   (units t ht (fun h=>he (Finset.mem_union_right _ h))) (uCTP uc0 rfl b kcap
    (agreement t ht) 0 (ulZ f) (floor t ht) (uAmI f wfHi))
 have hDef: ∀ t∈S,(ubm Q wY:ℤ) -
  (∑ i∈Az t,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
  2*(1982:ℤ)*((Az t).card-(A6430:ℤ))<=221600599:=by
  intro t ht
  obtain ⟨b⟩:=native t ht
  have hg:G_val f.WF f.k (Az t)<=82300:=by have:=gap t ht;omega
  have hcharge:=uld.uz9 b kcap
  have hord:=Fha uc0 rfl rfl b kcap
   (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
  have hE2le:((ex2 f).card:ℤ)<=128000:=htight.2.2
  change (2*(1982:ℤ))*((Az t).card:ℤ)+2*(858:ℤ)*((three f).card:ℤ) +
   (2282:ℤ)*_<=_ at hord
  exact uCDJ _ _ _ _ _ _ _ _ _ hwtZ hord hcharge hg hE2le
 exact ⟨Q,E,qn,qd',hLoss,hSeed,hWmax,hRoot,hDef⟩
theorem xEg {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669630)
 (height:mixed q f.F<=42*q)
 (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=529398)
 (deriv:ujF.DerivativeGate f)
 (evCap:ucu.exceptionalCount f+3*(three f).card<=285962)
 (vCap:(three f).card<=95320)
 (geom:ujF.Geometry f)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
 (agreement: ∀ t∈S,A6430<=(Az t).card)
 (U:Finset K) (sub:U⊆S)
 (floor:∀ t∈U,(0:ℤ)*0<=(0:ℤ)*G_val f.WF f.k (Az t))
 (gap: ∀ t∈U,G_val f.WF f.k (Az t)<82301)
 {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
 (s:ubh d.D) (mid:d.D.gj 1=0) (clean:wjh f z)
 (R T:FractionRing K[X])
 (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2)=
  (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
 (band: ∀ outside:Finset (AlgebraicClosure K),
  (∀ x∈outside,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x)/\
   ((d.D.gj 2).map ucP.ι).eval x=0/\((d.D.gj 0).map ucP.ι).eval x=0)->
  110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)<=20971520+690*(d.D.n3:ℤ)/\12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))<=8388608+160*(d.D.n3:ℤ)/\3*((d.D.W_F:ℤ)-5242874)<=3*(d.D.n0:ℤ)+4*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))+4/\(3*(d.D.n1:ℤ)+2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)<=1536+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)\/93*(d.D.n1:ℤ)+32*(2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))<=35*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
 (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
 (large:1000000<S.card):
 u3a u₀ u₁ q U P Az:=by
 let use (t:K) (ht:t∈S):NativeAt f t (P t) (Az t):=
  if eq:t=z then eq ▸ d else (native t ht).some
 have anchor:use z hz=d:=by simp[use]
 have low':LowRepresentative (use z hz):=anchor.symm ▸ low
 have mid':(use z hz).D.gj 1=0:=anchor.symm ▸ mid
 obtain ⟨z₁,h₁,sep⟩:=Finset.exists_mem_ne (s:=S) (by omega) z
 have big:2*(f.WF-5242874)<S.card:=by omega
 have many:mixed q f.F+(f.WF-5242874)/3<S.card:=by rcases hq with rfl | rfl<;>omega
 obtain ⟨rho,mon,degree,simple,countSup,points⟩:=
  FDs hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
 rw[anchor] at degree countSup points
 have mzero:=d.wi3 clean mid
 obtain ⟨bad,price,units⟩:=VdO S P Az use z d mzero rho mon
  (fun x hx=>⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
 have dmax:=d.D.uh3 2
 change (d.D.gj 2).natDegree<=d.D.W_F+1-5242875 at dmax
 rw[d.weight] at dmax
 have dr:rho.natDegree<=426756:=by omega
 have cm:rho.natDegree*mixed q f.F<=426756*(42*q):=Nat.mul_le_mul dr height
 have reserve:426756*(42*q)<=1000000000*q:=by
  rw[<- Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide)
 have away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0:=by
  intro i zeros
  have mapped:(rho.map (algebraMap K (AlgebraicClosure K))).eval
   (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i))=0:=by
   rw[eval_map_apply,zeros,map_zero]
  exact (points _ mapped).1 i rfl
 have jfac:u3b f den rho:=by
  intro u capU tests
  exact FpO f den red mzero
   (ulZ f+2*1141*rho.natDegree) uc0.s (q*uc0.seed) uc0.J 1141
   rho mon simple (fun x hx=>(points x hx).2.2) u capU tests
 have kcap: ∀ i,f.k i<=3:=fun i=>d.orders ▸ low.orderCap i
 exact xA9 hq f wfLo wfHi height kcap plane deriv evCap vCap U P Az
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
 (∑j,Fintype.card (ubo.Tests (g j) s b J T))=
 n*(feeRows m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  ubo.card_tests m s b J T lo hi]
 rfl
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
namespace uAZE
private structure ShortPlan where
 b:ℕ
 s:ℕ
 r:ℕ
 u:ℕ
 J:ℕ
 T:ℕ
 B:ℕ
 H:ℕ
 W:ℕ
 D:ℕ
private def valid (a:ShortPlan):Prop:=
 1<=a.b/\2<=a.s/\a.r<=a.u/\2*(a.b+a.r)<=a.J+a.s/\
 a.J+4*a.s<=a.B/\a.J+42<=a.T/\a.s+2*(a.b+a.u)+42<=a.T/\
 a.T+42*a.s<=a.H/\2*a.b*1476740+2*a.u*95320+a.s*4621056<=a.W+1/\
 a.s*92100<=a.D+1
private def fund (a:ShortPlan) (R v:ℕ):ℕ:=
 2*a.b*A6430+2*a.r*R+2*a.u*v-1
private def dim (m:ℕ×ℕ×ℕ×ℕ) (W T q:ℤ):ℤ:=
 W*((T+1)*m.1-q*m.2.1)-((T+1)*m.2.2.1-q*m.2.2.2)
private def uc6 (a:ShortPlan) (q T H m k:ℕ):ℤ:=
 (rankKerD m a.s:ℤ)*(T+1)-q*localMoment m a.s -
  ((rankKerD (m-k) (a.s-1):ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) (a.s-1))
private def uhE (a:ShortPlan) (q T H n₀ n₁ n₃ R E:ℕ):ℤ:=
 (n₀:ℤ)*uc6 a q T H a.b 0+(n₁:ℤ)*uc6 a q T H a.b 1+
 (E:ℤ)*uc6 a q T H a.b 2+(R:ℤ)*uc6 a q T H (a.b+a.r) 2+
 (n₃:ℤ)*uc6 a q T H (a.b+a.u) 3
private def ueB (a:ShortPlan) (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ R E:ℕ):ℤ:=
 let T:=a.T*q
 dim (moments 1048575 a.s (a.J+1)) (W+1) T q-
 dim (moments 1048575 (a.s-1) (a.J-5+1)) (W-WF+2) ((T:ℤ)-H) q-
 2*(uhE a q T H n₀ n₁ n₃ R E+
  (R:ℤ)*feeRows (a.b+a.r) a.s a.r a.J*((T:ℤ)+a.s*H+1))
private theorem usC (a:ShortPlan) (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ)
 (hp:0<q) (hi:H<=42*q)
 (p0:0<ueB a q W WF 0 n₀ n₁ n₃ nᵣ nₑ)
 (p1:0<ueB a q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ):
 0<ueB a q W WF H n₀ n₁ n₃ nᵣ nₑ:=by
 have eq:(42*(q:ℤ))*ueB a q W WF H n₀ n₁ n₃ nᵣ nₑ=
  ((42*(q:ℤ))-H)*ueB a q W WF 0 n₀ n₁ n₃ nᵣ nₑ +
  (H:ℤ)*ueB a q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ:=by
  unfold ueB dim uhE uc6
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*ueB a q W WF H n₀ n₁ n₃ nᵣ nₑ<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ):=Int.natCast_nonneg H
 have h2:0<=42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
private def row0 (t n m v E:ℤ):ℤ:=
 -0x46aeec1a4c91648+999971161666*t+2600213738897*n+1300020008947*m-1197068188197*v+7012355*E
private def row1 (t n m v E:ℤ):ℤ:=
 -0x46a8bab1b5b473d+999969094011*t+2590988731385*n+1295410430308*m-1193357556938*v+7902179*E
private def row2 (t n m v E:ℤ):ℤ:=
 -0x46b49c2403929d2+999972562489*t+2597522400315*n+1298672528299*m-1191976621037*v+6877736*E
private theorem usD (t n m v E R:ℕ)
 (part:n+m+v+R+E=2097152) (pCap:n+m<=243000+2*v)
 (ev:E+3*v<=285962) (top:t<=426756)
 (bad:¬1000*t+1300*(2*n+m)<=318339000+1197*v):
 (0<row0 t n m v E/\
  1048575*23962+5242875+t<=16220*1476740+752*R+4052*v-1)\/
 (0<row1 t n m v E/\
  1048575*24661+5242875+t<=16648*1476740+816*R+4208*v-1)\/
 (0<row2 t n m v E/\
  1048575*23490+5242875+t<=15880*1476740+756*R+4056*v-1):=by
 by_cases h0:0<row0 t n m v E
 ·exact Or.inl ⟨h0,by omega⟩
 right
 unfold row0 at h0
 by_cases h1:0<row1 t n m v E
 ·exact Or.inl ⟨h1,by omega⟩
 right
 unfold row1 at h1
 constructor
 ·unfold row2
  omega
 ·omega
namespace Sh0
private def plan:ShortPlan:=⟨8110,3665,376,2026,23967,447775278,38627,447929208,41276023939,337546499⟩
private def witness (q:ℕ):CapWitness:=
 ⟨true,1289,14675869696,180,108,428057,13248794065,(if q=1 then 27922566609 else 49221863488),0,0⟩
private theorem check (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance plan.b plan.B plan.W plan.D q (plan.H*q) (0x52619e72dbac8000*q)
  (witness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
private theorem sizing:valid plan:=by unfold valid;decide
private theorem uow:
 affineMoments 1048575 3665 23968 3666=![6721611,16423136210,0,0x3d2e4d00c83e45,0x290fa30e16644aaf1,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uox:
 affineMoments 1048575 3665 23968 23968=![81138592,1044605359272,0,0xf3374386a98d268,0x3bb5ed28f719886494c,0,0,0]:=by
 apply udB 1048575 3665 23968 3666 10151 0 3665 0 3666 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uoy:
 moments 1048575 3665 23968=
  (81138592,1044605359272,0xf3374386a98d268,0x3bb5ed28f719886494c):=by
 rw[uj1,uox];rfl
private theorem uot:
 affineMoments 1048575 3664 23963 3665=![6717945,16409700320,0,0x3d217cc2dbc430,0x29042bf9adfc4e44c,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uou:
 affineMoments 1048575 3664 23963 23963=![81099966,1043885752478,0,0xf30c5f35b4c8e72,0x3ba8325f95fe7afee58,0,0,0]:=by
 apply udB 1048575 3664 23963 3665 10149 0 3664 0 3665 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uov:
 moments 1048575 3664 23963=
  (81099966,1043885752478,0xf30c5f35b4c8e72,0x3ba8325f95fe7afee58):=by
 rw[uj1,uou];rfl
private theorem uuX:
 rankKerD 8110 3665=194839675965/\localMoment 8110 3665=0x4a864455f2b4c:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuW:
 rankKerD 8110 3664=194796904625/\localMoment 8110 3664=0x4a80f8f135c9a:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuT:
 rankKerD 8109 3664=194744180715/\localMoment 8109 3664=0x4a79f562c689c:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuS:
 rankKerD 8486 3665=215188178761/\localMoment 8486 3665=0x5550bd9d53eac:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuR:
 rankKerD 8484 3664=215029593090/\localMoment 8484 3664=0x553b55ea39f50:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuQ:
 rankKerD 8108 3664=194691464134/\localMoment 8108 3664=0x4a72f245b2438:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuV:
 rankKerD 10136 3665=316736870236/\localMoment 10136 3665=0x911507305e604:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuU:
 rankKerD 10133 3664=316461860359/\localMoment 10133 3664=0x90e9f1960944c:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -0x272ab091777bebebc52+0x8102f34eb9e244*t+0x14f77994b4df656*n₀+0xa7b8ee3aab7d9e*n₁-0x9a70a5eb27cf5c*n₃+254650592464*nₑ
  else
   -0x272a558bd5127ebd192+0x8102f283b36b18*t+0x14f77fa0ca6622a*n₀+0xa7b95003fe2a6a*n₁-0x9a6d0326605f50*n₃+679068251584*nₑ
 else
  if upper=false then
   -0x4e556121775946b845c+0x10205e6989e47ca*t+0x29eef328a0a22d6*n₀+0x14f71dc6f0e32f2*n₁-0x134e14bd0863e24*n₃+509301184928*nₑ
  else
   -0x4e54ab1632866c5aedc+0x10205e502915972*t+0x29eeff40cbafa7e*n₀+0x14f72a001b38c8a*n₁-0x134da0646f75e0c*n₃+1358136503168*nₑ
private theorem positive (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ R E H:ℕ)
 (part:n₀+n₁+n₃+R+E=2097152) (hi:H<=42*q) (pass:0<row0 t n₀ n₁ n₃ E):
 0<ueB plan q (fund plan R n₃) (t+5242874) H n₀ n₁ n₃ R E:=by
 have reg:(R:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-E:=by omega
 have hw:(fund plan R n₃:ℤ)=16220*1476740+752*(R:ℤ)+4052*(n₃:ℤ)-1:=by
  unfold fund plan A6430
  dsimp only;omega
 have endpoint (upper:Bool):
  ueB plan q (fund plan R n₃) (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ R E=
   ug6 q upper t n₀ n₁ n₃ E:=by
  rw[hw]
  rcases hq with rfl|rfl<;>cases upper<;>
   norm_num[ueB,dim,ug6,uhE,uc6,feeRows,plan,uoy,uov,
    uuX.1,uuX.2,uuW.1,uuW.2,uuT.1,uuT.2,uuS.1,uuS.2,
    uuR.1,uuR.2,uuQ.1,uuQ.2,uuV.1,uuV.2,uuU.1,uuU.2,reg]<;>ring
 have pos (upper:Bool):0<ug6 q upper t n₀ n₁ n₃ E:=by
  unfold row0 at pass
  rcases hq with rfl|rfl<;>cases upper<;>unfold ug6<;>omega
 apply usC plan q _ _ H n₀ n₁ n₃ R E (by omega) hi
 ·have h:=endpoint false
  rw[ite_eq_right Bool.false_ne_true,zero_mul] at h
  exact h.symm ▸ pos false
 ·exact (endpoint true).symm ▸ pos true
end Sh0
namespace Sh1
private def plan:ShortPlan:=⟨8324,3814,408,2104,24666,430288661,39922,430448849,42611512279,351269399⟩
private def witness (q:ℕ):CapWitness:=
 ⟨true,1341,15150758116,180,105,428060,13786556292,(if q=1 then 28935217256 else 50978286216),0,0⟩
private theorem check (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance plan.b plan.B plan.W plan.D q (plan.H*q) (0x52619e72dbac8000*q)
  (witness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
private theorem sizing:valid plan:=by unfold valid;decide
private theorem uow:
 affineMoments 1048575 3814 24667 3815=![7279020,18508121520,0,0x44f2b1e43eb778,0x3027b116757d8ba3a,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uox:
 affineMoments 1048575 3814 24667 24667=![86818974,1151196841670,0,0x10c089aaec4da33a,0x43bb88477e324bdbd10,0,0,0]:=by
 apply udB 1048575 3814 24667 3815 10426 0 3814 0 3815 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uoy:
 moments 1048575 3814 24667=
  (86818974,1151196841670,0x10c089aaec4da33a,0x43bb88477e324bdbd10):=by
 rw[uj1,uox];rfl
private theorem uot:
 affineMoments 1048575 3813 24662 3814=![7275205,18493571110,0,0x44e4d18cebbfc7,0x301ac551259c28334,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uou:
 affineMoments 1048575 3813 24662 24662=![86779053,1150429612222,0,0x10bdadfb4070b337,0x43ac733553ef4c4df34,0,0,0]:=by
 apply udB 1048575 3813 24662 3814 10424 0 3813 0 3814 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uov:
 moments 1048575 3813 24662=
  (86779053,1150429612222,0x10bdadfb4070b337,0x43ac733553ef4c4df34):=by
 rw[uj1,uou];rfl
private theorem uuX:
 rankKerD 8324 3814=213022529985/\localMoment 8324 3814=1475577056590035:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuW:
 rankKerD 8324 3813=212977709030/\localMoment 8324 3813=1475183277709535:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuT:
 rankKerD 8323 3813=212921493273/\localMoment 8323 3813=1474654866905340:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuS:
 rankKerD 8732 3814=236600328357/\localMoment 8732 3814=1701994917402723:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuR:
 rankKerD 8730 3813=236431456739/\localMoment 8730 3813=1700378948121611:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuQ:
 rankKerD 8322 3813=212865285143/\localMoment 8322 3813=1474126583060187:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuV:
 rankKerD 10428 3814=348221600789/\localMoment 10428 3814=2892583711511587:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuU:
 rankKerD 10425 3813=347928582164/\localMoment 10425 3813=2889330990757726:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -0x28424dc0326009b5186+0x84a7864c6ba120*t+0x157b774d9999a4c*n₀+0xabd8e0b2dad0d6*n₁-0x9e4f1a9574c27a*n₃+295067727040*nₑ
  else
   -0x2841fa4501bbfbf7d9e+0x84a785732d9cbe*t+0x157b7e6c5bd70f0*n₀+0xabd953b8748abe*n₁-0x9e4b05149d100e*n₃+793804409680*nₑ
 else
  if upper=false then
   -0x50849b7ed2f8629786e+0x1094f0c93ab1d93*t+0x2af6ee9a5cc4cfa*n₀+0x157b1c15f024ba8*n₁-0x13c9e3524bd51b6*n₃+590135454080*nₑ
  else
   -0x5083f48871b0471d09e+0x1094f0ae12f14cf*t+0x2af6fcd7e13fa42*n₀+0x157b2a76a35bf78*n₁-0x13c960a230decde*n₃+1587608819360*nₑ
private theorem positive (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ R E H:ℕ)
 (part:n₀+n₁+n₃+R+E=2097152) (hi:H<=42*q) (pass:0<row1 t n₀ n₁ n₃ E):
 0<ueB plan q (fund plan R n₃) (t+5242874) H n₀ n₁ n₃ R E:=by
 have reg:(R:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-E:=by omega
 have hw:(fund plan R n₃:ℤ)=16648*1476740+816*(R:ℤ)+4208*(n₃:ℤ)-1:=by
  unfold fund plan A6430
  dsimp only;omega
 have endpoint (upper:Bool):
  ueB plan q (fund plan R n₃) (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ R E=
   ug6 q upper t n₀ n₁ n₃ E:=by
  rw[hw]
  rcases hq with rfl|rfl<;>cases upper<;>
   norm_num[ueB,dim,ug6,uhE,uc6,feeRows,plan,uoy,uov,
    uuX.1,uuX.2,uuW.1,uuW.2,uuT.1,uuT.2,uuS.1,uuS.2,
    uuR.1,uuR.2,uuQ.1,uuQ.2,uuV.1,uuV.2,uuU.1,uuU.2,reg]<;>ring
 have pos (upper:Bool):0<ug6 q upper t n₀ n₁ n₃ E:=by
  unfold row1 at pass
  rcases hq with rfl|rfl<;>cases upper<;>unfold ug6<;>omega
 apply usC plan q _ _ H n₀ n₁ n₃ R E (by omega) hi
 ·have h:=endpoint false
  rw[ite_eq_right Bool.false_ne_true,zero_mul] at h
  exact h.symm ▸ pos false
 ·exact (endpoint true).symm ▸ pos true
end Sh1
namespace Sh2
private def plan:ShortPlan:=⟨7940,3559,378,2028,23495,461105047,37731,461254525,40284455819,327783899⟩
private def witness (q:ℕ):CapWitness:=
 ⟨true,1252,14323361747,180,110,428055,12866216184,(if q=1 then 27187480779 else 47942978878),0,0⟩
private theorem check (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance plan.b plan.B plan.W plan.D q (plan.H*q) (0x52619e72dbac8000*q)
  (witness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
private theorem sizing:valid plan:=by unfold valid;decide
private theorem uow:
 affineMoments 1048575 3559 23496 3560=![6338580,15039337480,0,0x38069bffe0e1f4,0x24838ebb8bb842dde,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uox:
 affineMoments 1048575 3559 23496 23496=![77300772,974980394744,0,0xe3014c0c847f714,0x36a06a03dc3d657152e,0,0,0]:=by
 apply udB 1048575 3559 23496 3560 9968 0 3559 0 3560 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uoy:
 moments 1048575 3559 23496=
  (77300772,974980394744,0xe3014c0c847f714,0x36a06a03dc3d657152e):=by
 rw[uj1,uox];rfl
private theorem uot:
 affineMoments 1048575 3558 23491 3559=![6335020,15026667440,0,0x37fa86bb82e078,0x24790f00f449d8afa,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uou:
 affineMoments 1048575 3558 23491 23491=![77263042,974292705962,0,0xe2d84ec3282c106,0x36939077a3ea67a0dec,0,0,0]:=by
 apply udB 1048575 3558 23491 3559 9966 0 3558 0 3559 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uov:
 moments 1048575 3558 23491=
  (77263042,974292705962,0xe2d84ec3282c106,0x36939077a3ea67a0dec):=by
 rw[uj1,uou];rfl
private theorem uuX:
 rankKerD 7940 3559=181645231550/\localMoment 7940 3559=1194575067859690:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuW:
 rankKerD 7940 3558=181604107009/\localMoment 7940 3558=1194233821814931:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuT:
 rankKerD 7939 3558=181553929490/\localMoment 7939 3558=1193785190691250:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuS:
 rankKerD 8318 3559=201126932159/\localMoment 8318 3559=1372431318602392:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuR:
 rankKerD 8316 3558=200975278645/\localMoment 8316 3558=1371055491374947:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuQ:
 rankKerD 7938 3558=181503759088/\localMoment 7938 3558=1193336672571295:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuV:
 rankKerD 9968 3559=298076900384/\localMoment 9968 3559=2357036376637342:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuU:
 rankKerD 9965 3558=297812863009/\localMoment 9965 3558=2354247709246356:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -0x266fc52e4b1c30a1478+0x7e911dd6151e86*t+0x148c4ed79b306cc*n₀+0xa45f97365e06be*n₁-0x96de6df7e8eb7e*n₃+245028841092*nₑ
  else
   -0x266f762f440b1979628+0x7e911d14a99eb2*t+0x148c54931a7436c*n₀+0xa45ff3e98cb5ca*n₁-0x96dafa899e967e*n₃+647386327224*nₑ
 else
  if upper=false then
   -0x4cdf8a5b3041cd7c1d4+0xfd223ba78f4c4a*t+0x29189dae76fad76*n₀+0x148bf2e66c0f938*n₁-0x12dbcdbea548d4a*n₃+490057682184*nₑ
  else
   -0x4cdeec5d221f9f2c534+0xfd223a24b84ca2*t+0x2918a92575826b6*n₀+0x148bfe7cd1e5750*n₁-0x12db5f50dbfe34a*n₃+1294772654448*nₑ
private theorem positive (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ R E H:ℕ)
 (part:n₀+n₁+n₃+R+E=2097152) (hi:H<=42*q) (pass:0<row2 t n₀ n₁ n₃ E):
 0<ueB plan q (fund plan R n₃) (t+5242874) H n₀ n₁ n₃ R E:=by
 have reg:(R:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-E:=by omega
 have hw:(fund plan R n₃:ℤ)=15880*1476740+756*(R:ℤ)+4056*(n₃:ℤ)-1:=by
  unfold fund plan A6430
  dsimp only;omega
 have endpoint (upper:Bool):
  ueB plan q (fund plan R n₃) (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ R E=
   ug6 q upper t n₀ n₁ n₃ E:=by
  rw[hw]
  rcases hq with rfl|rfl<;>cases upper<;>
   norm_num[ueB,dim,ug6,uhE,uc6,feeRows,plan,uoy,uov,
    uuX.1,uuX.2,uuW.1,uuW.2,uuT.1,uuT.2,uuS.1,uuS.2,
    uuR.1,uuR.2,uuQ.1,uuQ.2,uuV.1,uuV.2,uuU.1,uuU.2,reg]<;>ring
 have pos (upper:Bool):0<ug6 q upper t n₀ n₁ n₃ E:=by
  unfold row2 at pass
  rcases hq with rfl|rfl<;>cases upper<;>unfold ug6<;>omega
 apply usC plan q _ _ H n₀ n₁ n₃ R E (by omega) hi
 ·have h:=endpoint false
  rw[ite_eq_right Bool.false_ne_true,zero_mul] at h
  exact h.symm ▸ pos false
 ·exact (endpoint true).symm ▸ pos true
end Sh2
private theorem selectPlan (q:ℕ) (hq:q=1\/q=2) (t n m v R E H:ℕ)
 (part:n+m+v+R+E=2097152) (pCap:n+m<=243000+2*v)
 (ev:E+3*v<=285962) (top:t<=426756) (hi:H<=42*q)
 (bad:¬1000*t+1300*(2*n+m)<=318339000+1197*v):
 ∃ (a:ShortPlan) (c:CapWitness),valid a/\
  uhe.allowance a.b a.B a.W a.D q (a.H*q) (0x52619e72dbac8000*q) c=true/\
  1048575*(a.J-5)+5242875+t<=fund a R v/\
  0<ueB a q (fund a R v) (t+5242874) H n m v R E:=by
 rcases usD t n m v E R part pCap ev top bad with ⟨h,w⟩|⟨h,w⟩|⟨h,w⟩
 ·exact ⟨Sh0.plan,Sh0.witness q,Sh0.sizing,Sh0.check q hq,w,
   Sh0.positive q hq t n m v R E H part hi h⟩
 ·exact ⟨Sh1.plan,Sh1.witness q,Sh1.sizing,Sh1.check q hq,w,
   Sh1.positive q hq t n m v R E H part hi h⟩
 ·exact ⟨Sh2.plan,Sh2.witness q,Sh2.sizing,Sh2.check q hq,w,
   Sh2.positive q hq t n m v R E H part hi h⟩
private theorem balance (a:ShortPlan) (good:valid a) (wf R v W:ℕ)
 (lo:5242874<=wf) (hi:wf<=5669630) (hv:v<=95320)
 (wt:W+2*a.r*R<=fund a R v+a.s*(wf-1048574)):
 W<=a.W/\∀ (c:ℕ) (ord L:ℤ),(wf:ℤ)-1048574-ord<=92100->
  (c:ℤ)*(2*a.b)+a.s*ord+(v:ℤ)*(2*a.u)<=L->
  (W:ℤ)-L+2*(a.b:ℤ)*((c:ℤ)-A6430)<=a.D:=by
 obtain ⟨hb,_,_,_,_,_,_,_,hW,hD⟩:=good
 have pos:1<=2*a.b*A6430+2*a.r*R+2*a.u*v:=by unfold A6430;omega
 unfold fund at wt
 constructor
 ·have hu:=Nat.mul_le_mul_left (2*a.u) hv
  have hs:=Nat.mul_le_mul_left a.s (show wf-1048574<=4621056 by omega)
  unfold A6430 at wt pos
  omega
 ·intro c ord L gap site
  have hg:=mul_le_mul_of_nonneg_left gap (Int.natCast_nonneg a.s)
  zify [pos,show 1048574<=wf by omega] at wt
  zify at hD
  linarith only[wt,site,hg,hD]
private theorem seedRoom (a:ShortPlan) (good:valid a) (q H:ℕ) (h:H<=42*q):
 let T:=a.T*q
 H<=T/\q*a.J<=T+1/\q*(a.J-5)<=T-H+1/\
 q*(a.s+2*(a.b+a.u))<=T-H/\T+a.s*H<=a.H*q:=by
 obtain ⟨_,_,_,_,_,hj,hd,ht,_⟩:=good
 have h1:=Nat.mul_le_mul_right q hj
 have h2:=Nat.mul_le_mul_right q hd
 have h3:=Nat.mul_le_mul_right q ht
 have h4:=Nat.mul_le_mul_left a.s h
 have h5:=Nat.mul_le_mul_left q (Nat.sub_le a.J 5)
 rw[Nat.add_mul,mul_comm a.J] at h1
 rw[Nat.add_mul,mul_comm (a.s+2*(a.b+a.u))] at h2
 rw[Nat.add_mul,mul_comm 42 a.s,mul_assoc a.s] at h3
 dsimp only
 omega
private theorem dim_eq (W s q T J c:ℕ) (hs:0<s) (room:1048575*J<=W) (grade:q*J<=T+1):
 (linearDimension 1048575 W s q T J c:ℤ)=
  dim (moments 1048575 s (J+1)) ((W:ℤ)+c) T q:=by
 have eq:=ulF 1048575 W s q T J c hs (by decide) room grade
 dsimp only at eq
 unfold dim
 zify at eq
 linear_combination eq
private theorem usG
 {K':Type} [Field K'] [CharP K' 2]
 {I' R':Type*} [Fintype I'] [DecidableEq I'] [Fintype R']
 {w W WF s q T H J:ℕ} (hw:1<w) (hs:1<=s) (hH:H<=T)
 (x:I' ↪ K') (y:I'->K'[X]) (hy: ∀ i,(y i).natDegree<=q)
 (k m b:I'->ℕ) (reg:R'->I') (br:R'->ℕ)
 (R₀:Finset I') (extra:ℕ)
 (cover: ∀ i∈R₀,∃ r,reg r=i/\br r=extra)
 (marks: ∀ i,b i≠0->∃ r,reg r=i/\br r=b i)
 (fc:KerDIdx w WF 1->K'[X]) (F:ContactPoly (Polynomial K'))
 (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
 (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
 (fweight:wdeg w F<=WF) (hwf:w-1<=WF)
 (hirrK:Irreducible (liftCRat F)) (total:totalDegree F=5)
 (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree<=5)
 (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
 (exactOrd: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) fc) a b≠0)
 (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
 (surplus:(∑ i,Fintype.card (Seeds (m i) s q T)) +
  (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
  Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
  Fintype.card (TotalSlots w W s q T J) +
   (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
 ∃ (Q:BiPoly (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<=J+4*s/\
  E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
  ubm Q w+2*extra*R₀.card<=W+s*(WF-(w-1))/\
  (∀ i,resultantOrder (m i) (k i) s<=lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0))/\
  ∀ z ∉ E,∀ (P:K'[X]) (Az:Finset I'),P.natDegree<=w->evalContact (ubu F z) P=0->
   (∀ i,i∈Az↔P.eval (x i)=(y i).eval z)->
   W<(∑ i,if i∈Az then 2*m i else 2*b i)->
   BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let JB:=W/(w-1)
 have exRows:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have hae:
  (∑ i,Fintype.card (Seeds (m i) s q T)) +
   (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
   Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
   Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
  Fintype.card (TotalSlots w W s q T J) +
   (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
   Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,add_zero,add_zero]
  exact surplus
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty->I') br Empty.elim fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=>x.elim) (fun x=>x.elim)
  (fun x=>x.elim) (fun x=>x.elim) hae
 have deg:=udj.uq4 F (source q T u) s J (fdeg 0) quartic.le td
 exact urR hw hs x y reg (Empty.elim:Empty->I')
  R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi=>Or.inl (marks i hi))
  fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
  u v n deg pr re Empty.elim (fun x=>x.elim) (fun x=>x.elim)
private def ufg (a:ShortPlan) {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then a.r else 0
private def ucC (a:ShortPlan) {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 a.b+ufg a f i+(if f.k i=3 then a.u else 0)
private theorem fundingSum {J:Type} [Fintype J] [DecidableEq J] (a:ShortPlan)
 (k:J->ℕ) (reg:Finset J) (hb:1<=a.b) (Az:Finset J)
 (many:A6430<=Az.card) (forced:(Finset.univ.filter fun i=>k i=3) ⊆ Az):
 fund a reg.card (Finset.univ.filter fun i=>k i=3).card <
  ∑ i:J,if i∈Az then 2*(a.b+(if i∈reg then a.r else 0)+(if k i=3 then a.u else 0))
   else 2*(if i∈reg then a.r else 0):=by
 have h:=u9Q.VGV k (fun i=>if i∈reg then a.r else 0) Az a.b a.u A6430 forced
  (Nat.mul_pos hb (by decide)) many
 have hr:(∑ i:J,if i∈reg then a.r else 0)=reg.card*a.r:=by
  simp only[<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
   Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
 rw[hr,mul_comm reg.card,mul_add,mul_add,<- mul_assoc 2 a.b,
  <- mul_assoc 2 a.r,<- mul_assoc 2 a.u] at h
 exact h
private theorem un6 (a:ShortPlan) {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (hb:1<=a.b) (Az:Finset I) (many:A6430<=Az.card) (forced:three f ⊆ Az):
 fund a (regular f).card (three f).card <
  ∑ i:I,if i∈Az then 2*ucC a f i else 2*ufg a f i:=by
 unfold three at forced
 unfold fund ucC ufg three
 exact fundingSum a f.k (regular f) hb Az many forced
private theorem un7 (a:ShortPlan) {u₀ u₁:I->K} {q:ℕ}
 (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
 let exc2:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 (∑ i:I,uc6 a q T H (ucC a f i) (f.k i))=
  uhE a q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
  uc6 a q T H (ucC a f i) (f.k i)=
  (if i∈s0 then uc6 a q T H a.b 0 else 0) +
  (if i∈s1 then uc6 a q T H a.b 1 else 0) +
  (if i∈s2e then uc6 a q T H a.b 2 else 0) +
  (if i∈s2r then uc6 a q T H (a.b+a.r) 2 else 0) +
  (if i∈s3 then uc6 a q T H (a.b+a.u) 3 else 0):=by
  intro i
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC,ufg]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC,ufg]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,ucC,ufg]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC,ufg]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ E:Finset K,E.card<=2097152*(42*q)/\
  ucb.SliceTicket u₀ u₁ q (S \ E) P Az (0x52619e72dbac8000*q)
theorem usB {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669630)
 (height:mixed q f.F<=42*q) (kcap: ∀ i,f.k i<=3)
 (h3:count f.k 3<=f.WF-5242874)
 (pCap:count f.k 0+count f.k 1<=243000+2*count f.k 3)
 (evCap:(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card +
  3*(three f).card<=285962)
 (vCap:(three f).card<=95320)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (deg: ∀ z∈S,(P z).natDegree<=wY)
 (van: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
 (many: ∀ z∈S,A6430<=(Az z).card)
 (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
 (forced: ∀ z∈S,three f ⊆ Az z)
 (gapLo: ∀ z∈S,0<=G_val f.WF f.k (Az z))
 (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)<=92100):
 uj2 u₀ u₁ q S P Az\/
  (1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=318339000+1197*count f.k 3):=by
 let exc2:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 have h3eq:(three f).card=count f.k 3:=rfl
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=by
  have hp: ∀ i:I,
   (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
   (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
   (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i
   have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[notreg (by decide)]
   ·simp[notreg (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have hreg:(Finset.univ.filter fun i:I=>i∈regular f)=regular f:=by ext i;simp
  rw[hreg] at hs
  exact hs
 by_cases short:1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=318339000+1197*count f.k 3
 ·exact Or.inr short
 left
 let H:=mixed q f.F
 have hEv:exc2.card+3*count f.k 3<=285962:=by rw[<-h3eq];exact evCap
 obtain ⟨a,c,good,checked,wide,pos⟩:=selectPlan q hq (f.WF-5242874)
  (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card H
  hpart pCap hEv (by omega) height short
 let T:=a.T*q
 let W:=fund a (regular f).card (three f).card
 have hpos:0<ueB a q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3)
  (regular f).card exc2.card:=by
  rw[show (f.WF:ℤ)=((f.WF-5242874:ℕ):ℤ)+5242874 by omega]
  exact pos
 have ws:1048575*a.J<=W/\1048575*(a.J-5)<=W-f.WF/\f.WF<=W:=by
  dsimp only[W];rw[h3eq]
  clear*-wide wfLo
  omega
 obtain ⟨hsr,hcr,hWle⟩:=ws
 obtain ⟨hT,hrt,hrc,hrm,hseed⟩:=seedRoom a good q H height
 change H<=T at hT
 have hs:2<=a.s:=good.2.1
 have hloc (i:I):
  uc6 a q T H (ucC a f i) (f.k i)=
   (Fintype.card (Seeds (ucC a f i) a.s q T):ℤ) -
    Fintype.card (Seeds (ucC a f i-f.k i) (a.s-1) q (T-H)):=by
  have hd:ucC a f i<=a.b+a.u:=by
   have hu:=good.2.2.1
   by_cases hr:i∈regular f
   ·simp[ucC,ufg,hr,(Finset.mem_filter.mp hr).2.1,hu]
   ·simp only[ucC,ufg,hr,ite_false,add_zero];split_ifs<;>omega
  have hr1:q*(a.s+2*ucC a f i)<=T+1:=
   (Nat.mul_le_mul_left q (by omega)).trans (hrm.trans (by omega))
  have hr2:q*(a.s-1+2*(ucC a f i-f.k i))<=T-H+1:=
   (Nat.mul_le_mul_left q (by omega)).trans (hrm.trans (by omega))
  have src:=udb (ucC a f i) a.s q T hr1
  have cof:=udb (ucC a f i-f.k i) (a.s-1) q (T-H) hr2
  unfold uc6
  zify [hT] at src cof
  linarith only[src,cof]
 have hlow:=(uki wY W a.s q T a.J (by decide) hsr).1
 have hhigh:=(uki wY (W-f.WF) (a.s-1) q (T-H) (a.J-5) (by decide) hcr).2
 have hse:=dim_eq W a.s q T a.J 1 (by omega) hsr hrt
 have hce:=dim_eq (W-f.WF) (a.s-1) q (T-H) (a.J-5) 2 (by omega) hcr hrc
 let R:=↥(regular f)
 have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
 have hRdepth (r:R):ucC a f r.val=a.b+a.r:=by
  have hr:=(Finset.mem_filter.mp r.property).2.1
  simp[ucC,ufg,hr,r.property]
 have hTestsSum:
  (∑ r:R,Fintype.card (ubo.Tests (ucC a f r.val) a.s a.r a.J (T+a.s*H)))=
   (regular f).card*(feeRows (a.b+a.r) a.s a.r a.J*(T+a.s*H+1)):=
  uvr (a.b+a.r) a.s a.r a.J (T+a.s*H) good.2.2.2.1 (by omega) _
   (fun r:R=>ucC a f r.val) hRcard hRdepth
 have hsurp:
  (∑ i,Fintype.card (Seeds (ucC a f i) a.s q T)) +
   (∑ r:R,Fintype.card (ubo.Tests (ucC a f r.val) a.s a.r a.J (T+a.s*H))) +
   Fintype.card (TotalSlots wY (W-wdeg wY f.F) (a.s-1) q (T-H) (a.J-5)) <
  Fintype.card (TotalSlots wY W a.s q T a.J) +
   ∑ i,Fintype.card (Seeds (ucC a f i-f.k i) (a.s-1) q (T-H)):=by
  rw[f.fw,hTestsSum]
  have hlin:(linearDimension wY (W-f.WF) (a.s-1) q (T-H) (a.J-5) 2:ℤ)+
   2*((∑ i,uc6 a q T H (ucC a f i) (f.k i))+
    ((regular f).card:ℤ)*feeRows (a.b+a.r) a.s a.r a.J*((T:ℤ)+a.s*H+1)) <
   (linearDimension wY W a.s q T a.J 1:ℤ):=by
   rw[un7 a f T H kcap]
   change (linearDimension 1048575 (W-f.WF) (a.s-1) q (T-H) (a.J-5) 2:ℤ)+_ <
    (linearDimension 1048575 W a.s q T a.J 1:ℤ)
   rw[hse,hce,Nat.cast_sub hWle,Nat.cast_sub hT,Nat.cast_one,Nat.cast_ofNat]
   unfold ueB at hpos
   dsimp only[T,H,exc2] at hpos ⊢
   linarith only[hpos]
  simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
  have hcast:(((regular f).card*(feeRows (a.b+a.r) a.s a.r a.J*(T+a.s*H+1)):ℕ):ℤ)=
   ((regular f).card:ℤ)*feeRows (a.b+a.r) a.s a.r a.J*((T:ℤ)+a.s*H+1):=by
   push_cast;ring
  omega
 obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
  (w:=wY) (W:=W) (WF:=f.WF) (s:=a.s) (q:=q) (T:=T) (H:=H) (J:=a.J)
  (by decide) (by omega) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (ubx.ugF u₀ u₁ q) f.k (ucC a f) (ufg a f)
  (Subtype.val:R->I) (fun _=>a.r) (regular f) a.r
  (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
  (fun i hi=>by
   by_cases hr:i∈regular f
   ·exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
   ·exact (hi (by simp[ufg,hr])).elim)
  f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
  (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
  (fun r=>(Finset.mem_filter.mp r.property).2.1)
  (fun r=>(Finset.mem_filter.mp r.property).2.2) hsurp
 have hRle:Fintype.card R<=2097152:=by
  rw[hRcard];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
 have bill:=balance a good f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap
  (by simpa only [show wY-1=1048574 by decide] using wt)
 refine ⟨E,exc.trans (Nat.mul_le_mul hRle height),
  ucb.SliceTicket.lineOrder Q a.b a.B (a.H*q) a.W a.D c checked qn
   (qd.trans good.2.2.2.2.1) (fun j x=>(zcap j x).trans hseed) bill.1 ?_ ?_⟩
 ·intro z hz
  obtain ⟨hz,he⟩:=Finset.mem_sdiff.mp hz
  exact roots z he (P z) (Az z) (deg z hz) (van z hz)
   (fun i=>by rw[udz];exact agree z hz i)
   (un6 a f good.1 (Az z) (many z hz) (forced z hz))
 ·intro z hz
  have hz:z∈S:=(Finset.mem_sdiff.mp hz).1
  have hsite (i:I):
   2*(a.b:ℤ)+a.s*ucU.charge (f.k i)+
    (if i∈three f then 2*(a.u:ℤ) else 0)<=
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
   have o:=ord i
   have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   unfold resultantOrder ucC ufg at o
   unfold ucU.charge
   rw[min_eq_left hk]
   interval_cases h:f.k i
   ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   ·by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
   ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
  have hsumL:=Finset.sum_le_sum (fun i (_:i∈Az z)=>hsite i)
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
   Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at hsumL
  simp only[nsmul_eq_mul] at hsumL
  have hgg:=gapHi z hz
  rw[<-urQ f kcap (Az z)] at hgg
  exact bill.2 (Az z).card _ _ hgg hsumL
theorem exc2_card {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card=ucu.exceptionalCount f:=by
 let two:=Finset.univ.filter fun i:I=>f.k i=2
 have sub:regular f ⊆ two:=by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
 have eq:(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f)=two \ regular f:=by
  ext i
  simp [two]
 rw[eq,Finset.card_sdiff_of_subset sub]
 rfl
theorem rawPartition {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (kcap:∀i,f.k i<=3):
 count f.k 0+count f.k 1+count f.k 3+(regular f).card+
  (Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card=2097152:=by
 have hp: ∀ i:I,
  (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
  (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
  (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
  intro i
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·simp[notreg (by decide)]
  ·simp[notreg (by decide)]
  ·by_cases hr:i∈regular f<;>simp[hr]
  ·simp[notreg (by decide)]
 have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
 simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
  Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
 have hreg:(Finset.univ.filter fun i:I=>i∈regular f)=regular f:=by ext i;simp
 rw[hreg] at hs
 exact hs
def rawFail0 (t n m v E:ℤ):Prop:=
 0<=318329239143781960-999971161666*t-2600213738897*n-1300020008947*m+1197068188197*v-7012355*E
def rawFail1 (t n m v E:ℤ):Prop:=
 0<=318220290697676605-999969094011*t-2590988731385*n-1295410430308*m+1193357556938*v-7902179*E
private theorem rawRows (t n m v E R:ℕ)
 (part:n+m+v+R+E=2097152) (pCap:n+m<=243000+2*v)
 (ev:E+3*v<=285962) (top:t<=426756)
 (hit:¬(rawFail0 t n m v E/\rawFail1 t n m v E)):
 (0<row0 t n m v E/\
  1048575*23962+5242875+t<=16220*1476740+752*R+4052*v-1)\/
 (0<row1 t n m v E/\
  1048575*24661+5242875+t<=16648*1476740+816*R+4208*v-1):=by
 by_cases h0:0<row0 t n m v E
 ·exact Or.inl ⟨h0,by omega⟩
 unfold row0 at h0
 unfold rawFail0 rawFail1 at hit
 right
 exact ⟨by unfold row1;omega,by omega⟩
private theorem rawPlan (q:ℕ) (hq:q=1\/q=2) (t n m v R E H:ℕ)
 (part:n+m+v+R+E=2097152) (pCap:n+m<=243000+2*v)
 (ev:E+3*v<=285962) (top:t<=426756) (hi:H<=42*q)
 (hit:¬(rawFail0 t n m v E/\rawFail1 t n m v E)):
 ∃ (a:ShortPlan) (c:CapWitness),valid a/\
  uhe.allowance a.b a.B a.W a.D q (a.H*q) (0x52619e72dbac8000*q) c=true/\
  1048575*(a.J-5)+5242875+t<=fund a R v/\
  0<ueB a q (fund a R v) (t+5242874) H n m v R E:=by
 rcases rawRows t n m v E R part pCap ev top hit with ⟨h,w⟩|⟨h,w⟩
 ·exact ⟨Sh0.plan,Sh0.witness q,Sh0.sizing,Sh0.check q hq,w,
   Sh0.positive q hq t n m v R E H part hi h⟩
 ·exact ⟨Sh1.plan,Sh1.witness q,Sh1.sizing,Sh1.check q hq,w,
   Sh1.positive q hq t n m v R E H part hi h⟩
theorem usB_raw {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669630)
 (height:mixed q f.F<=42*q) (kcap: ∀ i,f.k i<=3)
 (h3:count f.k 3<=f.WF-5242874)
 (pCap:count f.k 0+count f.k 1<=243000+2*count f.k 3)
 (evCap:(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card +
  3*(three f).card<=285962)
 (vCap:(three f).card<=95320)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (deg: ∀ z∈S,(P z).natDegree<=wY)
 (van: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
 (many: ∀ z∈S,A6430<=(Az z).card)
 (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
 (forced: ∀ z∈S,three f ⊆ Az z)
 (gapLo: ∀ z∈S,0<=G_val f.WF f.k (Az z))
 (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)<=92100):
 uj2 u₀ u₁ q S P Az\/
  (rawFail0 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (ucu.exceptionalCount f)/\
   rawFail1 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (ucu.exceptionalCount f)):=by
 let exc2:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 have h3eq:(three f).card=count f.k 3:=rfl
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=
  uAZE.rawPartition f kcap
 have ex:exc2.card=ucu.exceptionalCount f:=uAZE.exc2_card f
 have wtEq:(f.WF:ℤ)-5242874=((f.WF-5242874:ℕ):ℤ):=by omega
 rw[<- ex,wtEq]
 apply or_iff_not_imp_right.mpr
 intro hit
 let H:=mixed q f.F
 have hEv:exc2.card+3*count f.k 3<=285962:=by rw[<-h3eq];exact evCap
 obtain ⟨a,c,good,checked,wide,pos⟩:=rawPlan q hq (f.WF-5242874)
  (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card H
  hpart pCap hEv (by omega) height hit
 let T:=a.T*q
 let W:=fund a (regular f).card (three f).card
 have hpos:0<ueB a q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3)
  (regular f).card exc2.card:=by
  rw[show (f.WF:ℤ)=((f.WF-5242874:ℕ):ℤ)+5242874 by omega]
  exact pos
 have ws:1048575*a.J<=W/\1048575*(a.J-5)<=W-f.WF/\f.WF<=W:=by
  dsimp only[W];rw[h3eq]
  clear*-wide wfLo
  omega
 obtain ⟨hsr,hcr,hWle⟩:=ws
 obtain ⟨hT,hrt,hrc,hrm,hseed⟩:=seedRoom a good q H height
 change H<=T at hT
 have hs:2<=a.s:=good.2.1
 have hloc (i:I):
  uc6 a q T H (ucC a f i) (f.k i)=
   (Fintype.card (Seeds (ucC a f i) a.s q T):ℤ) -
    Fintype.card (Seeds (ucC a f i-f.k i) (a.s-1) q (T-H)):=by
  have hd:ucC a f i<=a.b+a.u:=by
   have hu:=good.2.2.1
   by_cases hr:i∈regular f
   ·simp[ucC,ufg,hr,(Finset.mem_filter.mp hr).2.1,hu]
   ·simp only[ucC,ufg,hr,ite_false,add_zero];split_ifs<;>omega
  have hr1:q*(a.s+2*ucC a f i)<=T+1:=
   (Nat.mul_le_mul_left q (by omega)).trans (hrm.trans (by omega))
  have hr2:q*(a.s-1+2*(ucC a f i-f.k i))<=T-H+1:=
   (Nat.mul_le_mul_left q (by omega)).trans (hrm.trans (by omega))
  have src:=udb (ucC a f i) a.s q T hr1
  have cof:=udb (ucC a f i-f.k i) (a.s-1) q (T-H) hr2
  unfold uc6
  zify [hT] at src cof
  linarith only[src,cof]
 have hlow:=(uki wY W a.s q T a.J (by decide) hsr).1
 have hhigh:=(uki wY (W-f.WF) (a.s-1) q (T-H) (a.J-5) (by decide) hcr).2
 have hse:=dim_eq W a.s q T a.J 1 (by omega) hsr hrt
 have hce:=dim_eq (W-f.WF) (a.s-1) q (T-H) (a.J-5) 2 (by omega) hcr hrc
 let R:=↥(regular f)
 have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
 have hRdepth (r:R):ucC a f r.val=a.b+a.r:=by
  have hr:=(Finset.mem_filter.mp r.property).2.1
  simp[ucC,ufg,hr,r.property]
 have hTestsSum:
  (∑ r:R,Fintype.card (ubo.Tests (ucC a f r.val) a.s a.r a.J (T+a.s*H)))=
   (regular f).card*(feeRows (a.b+a.r) a.s a.r a.J*(T+a.s*H+1)):=
  uvr (a.b+a.r) a.s a.r a.J (T+a.s*H) good.2.2.2.1 (by omega) _
   (fun r:R=>ucC a f r.val) hRcard hRdepth
 have hsurp:
  (∑ i,Fintype.card (Seeds (ucC a f i) a.s q T)) +
   (∑ r:R,Fintype.card (ubo.Tests (ucC a f r.val) a.s a.r a.J (T+a.s*H))) +
   Fintype.card (TotalSlots wY (W-wdeg wY f.F) (a.s-1) q (T-H) (a.J-5)) <
  Fintype.card (TotalSlots wY W a.s q T a.J) +
   ∑ i,Fintype.card (Seeds (ucC a f i-f.k i) (a.s-1) q (T-H)):=by
  rw[f.fw,hTestsSum]
  have hlin:(linearDimension wY (W-f.WF) (a.s-1) q (T-H) (a.J-5) 2:ℤ)+
   2*((∑ i,uc6 a q T H (ucC a f i) (f.k i))+
    ((regular f).card:ℤ)*feeRows (a.b+a.r) a.s a.r a.J*((T:ℤ)+a.s*H+1)) <
   (linearDimension wY W a.s q T a.J 1:ℤ):=by
   rw[un7 a f T H kcap]
   change (linearDimension 1048575 (W-f.WF) (a.s-1) q (T-H) (a.J-5) 2:ℤ)+_ <
    (linearDimension 1048575 W a.s q T a.J 1:ℤ)
   rw[hse,hce,Nat.cast_sub hWle,Nat.cast_sub hT,Nat.cast_one,Nat.cast_ofNat]
   unfold ueB at hpos
   dsimp only[T,H,exc2] at hpos ⊢
   linarith only[hpos]
  simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
  have hcast:(((regular f).card*(feeRows (a.b+a.r) a.s a.r a.J*(T+a.s*H+1)):ℕ):ℤ)=
   ((regular f).card:ℤ)*feeRows (a.b+a.r) a.s a.r a.J*((T:ℤ)+a.s*H+1):=by
   push_cast;ring
  omega
 obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
  (w:=wY) (W:=W) (WF:=f.WF) (s:=a.s) (q:=q) (T:=T) (H:=H) (J:=a.J)
  (by decide) (by omega) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (ubx.ugF u₀ u₁ q) f.k (ucC a f) (ufg a f)
  (Subtype.val:R->I) (fun _=>a.r) (regular f) a.r
  (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
  (fun i hi=>by
   by_cases hr:i∈regular f
   ·exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
   ·exact (hi (by simp[ufg,hr])).elim)
  f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
  (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
  (fun r=>(Finset.mem_filter.mp r.property).2.1)
  (fun r=>(Finset.mem_filter.mp r.property).2.2) hsurp
 have hRle:Fintype.card R<=2097152:=by
  rw[hRcard];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
 have bill:=balance a good f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap
  (by simpa only [show wY-1=1048574 by decide] using wt)
 refine ⟨E,exc.trans (Nat.mul_le_mul hRle height),
  ucb.SliceTicket.lineOrder Q a.b a.B (a.H*q) a.W a.D c checked qn
   (qd.trans good.2.2.2.2.1) (fun j x=>(zcap j x).trans hseed) bill.1 ?_ ?_⟩
 ·intro z hz
  obtain ⟨hz,he⟩:=Finset.mem_sdiff.mp hz
  exact roots z he (P z) (Az z) (deg z hz) (van z hz)
   (fun i=>by rw[udz];exact agree z hz i)
   (un6 a f good.1 (Az z) (many z hz) (forced z hz))
 ·intro z hz
  have hz:z∈S:=(Finset.mem_sdiff.mp hz).1
  have hsite (i:I):
   2*(a.b:ℤ)+a.s*ucU.charge (f.k i)+
    (if i∈three f then 2*(a.u:ℤ) else 0)<=
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
   have o:=ord i
   have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   unfold resultantOrder ucC ufg at o
   unfold ucU.charge
   rw[min_eq_left hk]
   interval_cases h:f.k i
   ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   ·by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
   ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
  have hsumL:=Finset.sum_le_sum (fun i (_:i∈Az z)=>hsite i)
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
   Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at hsumL
  simp only[nsmul_eq_mul] at hsumL
  have hgg:=gapHi z hz
  rw[<-urQ f kcap (Az z)] at hgg
  exact bill.2 (Az z).card _ _ hgg hsumL
end uAZE
end ProximityPrize.SubmissionBinaryLower.ueX
end UnitGateShort41
