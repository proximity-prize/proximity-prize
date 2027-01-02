import ProximityPrize.SubmissionBinaryLower.OuterNative72
import ProximityPrize.SubmissionBinaryLower.GateHighPeak72
import ProximityPrize.SubmissionBinaryLower.GateShort63
import ProximityPrize.SubmissionBinaryLower.TailFinish65
import ProximityPrize.SubmissionBinaryLower.GroupOfLarge0X42Profiles6430
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ubl (wY)
open Ef (tM)
open udD (G_val)
open ubi ubw ucZ ucK
open udj (regular three)
open ucg (count duf)
open ujF (aUK aJI)
open ueX
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 16000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
lemma hUV{a b:I->K}{q:ℕ}(f:Model a b q):
  (Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card+3*(three f).card =
  uc1.charge f:=by
 unfold uc1.charge
 have c:(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f) =
   uc1.exceptions f:=by
  ext i
  simp only[uc1.exceptions,regular,Finset.mem_filter,Finset.mem_univ,true_and]
  tauto
 rw[c]
 rfl
def lpc(q:ℕ):Og.aax:=
 ⟨true,346,10838810981,115,330,427516,3553468826,(if q=1 then 14390182655 else 27004716620),0,0⟩
def mjm(q:ℕ):Og.aax:=
 ⟨true,741,10787281998,251,179,427667,7618855795,(if q=1 then 18404040641 else 32999782653),0,0⟩
def lRd(q:ℕ):Og.aax:=
 ⟨true,929,10806190961,242,148,427698,9551217245,(if q=1 then 20355311054 else 35936139998),0,0⟩
def mnh(q:ℕ):Og.aax:=
 ⟨true,1083,11018017178,240,131,427715,11134457269,(if q=1 then 22150377295 else 38734653339),0,0⟩
def mng(q:ℕ):Og.aax:=
 ⟨true,1127,10949863850,255,129,427717,11589364003,(if q=1 then 22537130701 else 39280711191),0,0⟩
def mbf(q:ℕ):Og.aax:=
 ⟨true,397,10840025916,302,313,427533,4080702760,(if q=1 then 14918631524 else 27798057807),0,0⟩
def meq(q:ℕ):Og.aax:=
 ⟨true,974,11099718790,269,146,427700,10015374811,(if q=1 then 21112996449 else 37219443053),0,0⟩
private lemma maC{a b:I->K}{q:ℕ}(d:q=1\/q=2)
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}
  (paid:hDy a b q S P Az):
  PC a b q S P Az (5940000000000000000*q-500000000*q):=by
 obtain⟨Q,qn,qd,ht,wt,van,arE⟩:=paid
 have c:adN a b q S P Az (5936200000000000000*q):=
  adN.lineOrder Q 4623 17633 (1639382159*q) 19476134209 110899400
   (lpc q) (by rcases d with rfl|rfl<;>decide+kernel) qn qd ht wt van arE
 refine⟨∅,1,fun _=>S,fun _=>5936200000000000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>c,?_⟩
 ·exact fun z e=>Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,e⟩)
 ·rw[Fin.sum_univ_one,Finset.card_empty,zero_add];omega
private lemma maH{a b:I->K}{q:ℕ}(f:q=1\/q=2)
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}
  (paid:fmC.uj2 a b q S P Az):
  PC a b q S P Az (5940000000000000000*q-500000000*q):=by
 obtain⟨Q,E,qn,qd,exc,ht,wt,van,arE⟩:=paid
 have c:adN a b q (S \ E) P Az (5936200000000000000*q):=
  adN.lineOrder Q 10198 39340 (777032103*q) 42306423796 238424100
   (mjm q) (by rcases f with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z d=>van z (Finset.mem_sdiff.mp d).1 (Finset.mem_sdiff.mp d).2)
   (fun z d=>arE z (Finset.mem_sdiff.mp d).1)
 refine⟨E,1,fun _=>S \ E,fun _=>5936200000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>c,?_⟩
 ·intro z d
  by_cases e:z∈E
  ·exact Finset.mem_union_left _ e
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨d,e⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private lemma maD{a b:I->K}{q:ℕ}(f:q=1\/q=2)
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}
  (paid:hDx.uj2 a b q S P Az):
  PC a b q S P Az (5940000000000000000*q-500000000*q):=by
 obtain⟨Q,E,qn,qd,exc,ht,wt,van,arE⟩:=paid
 have c:adN a b q (S \ E) P Az (5936200000000000000*q):=
  adN.lineOrder Q 8738 38297 (621379857*q) 40860917963 302042300
   (lRd q) (by rcases f with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z d=>van z (Finset.mem_sdiff.mp d).1 (Finset.mem_sdiff.mp d).2)
   (fun z d=>arE z (Finset.mem_sdiff.mp d).1)
 refine⟨E,1,fun _=>S \ E,fun _=>5936200000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>c,?_⟩
 ·intro z d
  by_cases e:z∈E
  ·exact Finset.mem_union_left _ e
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨d,e⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private lemma maK{a b:I->K}{q:ℕ}(f:q=1\/q=2)
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}
  (paid:hCU.uj2 a b q S P Az):
  PC a b q S P Az (5940000000000000000*q-500000000*q):=by
 obtain⟨Q,E,qn,qd,exc,ht,wt,van,arE⟩:=paid
 have c:adN a b q (S \ E) P Az (5936200000000000000*q):=
  adN.lineOrder Q 8110 38628 (531847419*q) 41317606019 352206500
   (mnh q) (by rcases f with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z d=>van z (Finset.mem_sdiff.mp d).1 (Finset.mem_sdiff.mp d).2)
   (fun z d=>arE z (Finset.mem_sdiff.mp d).1)
 refine⟨E,1,fun _=>S \ E,fun _=>5936200000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>c,?_⟩
 ·intro z d
  by_cases e:z∈E
  ·exact Finset.mem_union_left _ e
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨d,e⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private lemma maI{a b:I->K}{q:ℕ}(f:q=1\/q=2)
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}
  (paid:hCV.uj2 a b q S P Az):
  PC a b q S P Az (5940000000000000000*q-500000000*q):=by
 obtain⟨Q,E,qn,qd,exc,ht,wt,van,arE⟩:=paid
 have c:adN a b q (S \ E) P Az (5936200000000000000*q):=
  adN.lineOrder Q 7971 40797 (510961966*q) 43628568709 366618000
   (mng q) (by rcases f with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z d=>van z (Finset.mem_sdiff.mp d).1 (Finset.mem_sdiff.mp d).2)
   (fun z d=>arE z (Finset.mem_sdiff.mp d).1)
 refine⟨E,1,fun _=>S \ E,fun _=>5936200000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>c,?_⟩
 ·intro z d
  by_cases e:z∈E
  ·exact Finset.mem_union_left _ e
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨d,e⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private def mf2(q:ℕ):Og.aax:=
 ⟨true,1064,11047622699,241,133,427713,10937883933,(if q=1 then 21983409480 else 38499004918),0,0⟩
private lemma maL{a b:I->K}{q:ℕ}(f:q=1\/q=2)
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}
  (paid:gLQ.uj2 a b q S P Az):
  PC a b q S P Az (5940000000000000000*q-500000000*q):=by
 obtain⟨Q,E,qn,qd,exc,ht,wt,van,arE⟩:=paid
 have c:adN a b q (S \ E) P Az (5936200000000000000*q):=
  adN.lineOrder Q 7662 38985 (542592089*q) 41601381251 345978000
   (mf2 q) (by rcases f with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z d=>van z (Finset.mem_sdiff.mp d).1 (Finset.mem_sdiff.mp d).2)
   (fun z d=>arE z (Finset.mem_sdiff.mp d).1)
 refine⟨E,1,fun _=>S \ E,fun _=>5936200000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>c,?_⟩
 ·intro z d
  by_cases e:z∈E
  ·exact Finset.mem_union_left _ e
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨d,e⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private def lXh(q:ℕ):Og.aax:=
 ⟨true,1018,10924384673,236,137,427709,10460150863,(if q=1 then 21382438384 else 37535926748),0,0⟩
private lemma maE{a b:I->K}{q:ℕ}(f:q=1\/q=2)
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}
  (paid:hCS.uj2 a b q S P Az):
  PC a b q S P Az (5940000000000000000*q-500000000*q):=by
 obtain⟨Q,E,qn,qd,exc,ht,wt,van,arE⟩:=paid
 have c:adN a b q (S \ E) P Az (5936200000000000000*q):=
  adN.lineOrder Q 7483 37999 (567380082*q) 40283884757 330842000
   (lXh q) (by rcases f with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z d=>van z (Finset.mem_sdiff.mp d).1 (Finset.mem_sdiff.mp d).2)
   (fun z d=>arE z (Finset.mem_sdiff.mp d).1)
 refine⟨E,1,fun _=>S \ E,fun _=>5936200000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>c,?_⟩
 ·intro z d
  by_cases e:z∈E
  ·exact Finset.mem_union_left _ e
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨d,e⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private def mmA(q:ℕ):Og.aax:=
 ⟨true,1048,10695235526,245,135,427711,10780466485,(if q=1 then 21473604859 else 37558103143),0,0⟩
private lemma maJ{a b:I->K}{q:ℕ}(f:q=1\/q=2)
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}
  (paid:hCW.uj2 a b q S P Az):
  PC a b q S P Az (5940000000000000000*q-500000000*q):=by
 obtain⟨Q,E,qn,qd,exc,ht,wt,van,arE⟩:=paid
 have c:adN a b q (S \ E) P Az (5936200000000000000*q):=
  adN.lineOrder Q 7526 38490 (549315203*q) 40942897891 340990000
   (mmA q) (by rcases f with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z d=>van z (Finset.mem_sdiff.mp d).1 (Finset.mem_sdiff.mp d).2)
   (fun z d=>arE z (Finset.mem_sdiff.mp d).1)
 refine⟨E,1,fun _=>S \ E,fun _=>5936200000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>c,?_⟩
 ·intro z d
  by_cases e:z∈E
  ·exact Finset.mem_union_left _ e
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨d,e⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private lemma maF{a b:I->K}{q:ℕ}(f:q=1\/q=2)
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}
  (paid:flR.uj2 a b q S P Az):
  PC a b q S P Az (5940000000000000000*q-500000000*q):=by
 obtain⟨Q,E,qn,qd,exc,ht,wt,van,arE⟩:=paid
 have c:adN a b q (S \ E) P Az (5936200000000000000*q):=
  adN.lineOrder Q 14815 48647 (1427372906*q) 51151425395 127428600
   (mbf q) (by rcases f with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z d=>van z (Finset.mem_sdiff.mp d).1 (Finset.mem_sdiff.mp d).2)
   (fun z d=>arE z (Finset.mem_sdiff.mp d).1)
 refine⟨E,1,fun _=>S \ E,fun _=>5936200000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>c,?_⟩
 ·intro z d
  by_cases e:z∈E
  ·exact Finset.mem_union_left _ e
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨d,e⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private lemma maG{a b:I->K}{q:ℕ}(f:q=1\/q=2)
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}
  (paid:uj2 a b q S P Az):
  PC a b q S P Az (5940000000000000000*q-500000000*q):=by
 obtain⟨Q,E,qn,qd,exc,ht,wt,van,arE⟩:=paid
 have c:adN a b q (S \ E) P Az (5936200000000000000*q):=
  adN.lineOrder Q 10445 42915 (591266588*q) 46653605905 316745600
   (meq q) (by rcases f with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z d=>van z (Finset.mem_sdiff.mp d).1 (Finset.mem_sdiff.mp d).2)
   (fun z d=>arE z (Finset.mem_sdiff.mp d).1)
 refine⟨E,1,fun _=>S \ E,fun _=>5936200000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>c,?_⟩
 ·intro z d
  by_cases e:z∈E
  ·exact Finset.mem_union_left _ e
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨d,e⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private lemma mer(t x y:ℕ)
 (a:1000*t+5000*x+2000*y<=537680000):
 t+2*(x+y)<=537680:=by omega
private lemma lRJ(wf x y v:ℕ)
 (e:5242874<=wf)(d:v<=99880)(c:v<=wf-5242874)
 (a:1000*(wf-5242874)+1360*(x+y)<=337685000+1053*v)
 (b:1000*(wf-5242874)+1334*(x+y)<=434716000):
 wf<=5677590/\x+y<=248300+2*v:=by omega
private lemma lRM(wf x y z v:ℕ)
  (j:5242874<=wf)(h:v<=99880)(g:v<=wf-5242874)
  (e:2097152=x+y+z+v)
  (a:1000*(wf-5242874)+1360*(x+y)<=337685000+1053*v)
  (f:1000*(wf-5242874)+1334*(x+y)<=434716000)
  (b:1000*(wf-5242874)+1317*(x+y)<=324779000+1145*v)
  (d:1000*(wf-5242874)+1300*(2*x+y)<=320796000+1197*v)
  (k:wf-5242874+2*(x+y)<=537680)
  (c:1000*(wf-5242874)+1360*(x+y)<337685001+1053*v):
  (3*wf-8*1048575+1<2*(z*2+v*5)) /\
  (wf-5242874+2*(x+y)<537681) /\
  (wf-5242874+2*(x+y)<537681) /\
  (wf-5242874+(x+y)<524288) /\
  (1000*(wf-5242874)+1360*(x+y)<337685001+1053*v):=by
 refine⟨?_,?_,?_,?_,?_⟩<;>omega
private lemma lRK{r s:I->K}{q:ℕ}(f:Model r s q)
  (m: ∀ i,f.k i<=3)(w:5242874<=f.WF)
  (v:count f.k 3<=99880)(u:count f.k 3<=f.WF-5242874)
  (c:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1) <=
   337685000+1053*count f.k 3)
  (o:1000*(f.WF-5242874)+1334*(count f.k 0+count f.k 1)<=434716000)
  (e:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (j:1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=320796000+1197*count f.k 3)
  (a:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=319555000+1210*count f.k 3)
  (d:1000*(f.WF-5242874)+1266*(2*count f.k 0+count f.k 1)<=319953000+1186*count f.k 3)
  (n:1000*(f.WF-5242874)+1275*(2*count f.k 0+count f.k 1)<=319678000+1200*count f.k 3)
  (b:1000*(f.WF-5242874)+1240*(2*count f.k 0+count f.k 1)<=320619000+1170*count f.k 3)
  (t:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (l:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<337685001+1053*count f.k 3)
  (p:2097163+11*count f.k 3<=7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) ->
   (962698*(f.WF-5242874)+1283490*(count f.k 0+count f.k 1)+135650*(tM f+count f.k 3)<=332517884818+1010960*count f.k 3 /\
    932403*(f.WF-5242874)+1200595*(count f.k 0+count f.k 1)+47809*(tM f+count f.k 3)<=301932633084+1104227*count f.k 3 /\
    945591*(f.WF-5242874)+1241726*(count f.k 0+count f.k 1)+71386*(tM f+count f.k 3)<=310848071840+1098115*count f.k 3 /\
    945881*(f.WF-5242874)+1244463*(count f.k 0+count f.k 1)+71490*(tM f+count f.k 3)+23969*(ubQ.ub2.a9u f).card<=310955352844+1101475*count f.k 3)):
  uc1.charge f<299640->aUK f/\aJI f:=by
 intro charge
 have g:=ucg.aUN (Finset.univ:Finset I) f.k m (fun _=>1)
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,ahk.ahW,mul_one] at g
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at g
 obtain⟨det,p₀,p₁,h,derivative⟩:=lRM _ _ _ _ _ w v u g c o e j t l
 refine⟨⟨?_,ubQ.ub2.l4X charge a d n t p,p₀,p₁,c,j,a,n,b,d,e,h⟩,derivative⟩
 unfold duf
 rw[ucg.uAtR f.k m]
 exact det
private lemma lRL{c e:I->K}{q:ℕ}(f:Model c e q)
  (b: ∀ i,f.k i<=3){z:K}{P:K[X]}{Az:Finset I}(d:Hz f z P Az):
  count f.k 3<=f.WF-5242874:=by
 rw[<- (ucg.ueQ d b).2.2.2,<- d.weight]
 have a:=d.D.hBF
 change d.D.n3+2*d.D.nt<=d.D.W_F+1-5242875 at a
 omega
lemma hK4{U V:I->K}{q:ℕ}(x:q=1\/q=2)
  (f:Model U V q)(g:5242874<=f.WF)(T:f.WF<5872020)
  (wf:wYZ q f.F<=1902)(height:mixed q f.F<=42*q)
  (charge:uc1.charge f<299640)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (m: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (O: ∀ z∈S,G_val f.WF f.k (Az z)<(if ul9.shortBand f.WF f.k then 86001 else 96101)):
  PC U V q S P Az (5940000000000000000*q-500000000*q) \/
   ((∀ z∈S,G_val f.WF f.k (Az z)<86001)/\Xo f/\aUK f/\aJI f /\
    f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680):=by
 have o (i:I):f.k i<=3:=
  bg7.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have c:mixed q f.F<=42*q:=by omega
 have W:(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card +
   3*(three f).card<=299639:=by rw[hUV];omega
 have t:(three f).card<=99880:=by omega
 have p (z:K)(hz:z∈S):(P z).natDegree<=wY:=by
  obtain⟨d⟩:=m z hz;exact d.message ▸ d.D.hPdeg
 have r (z:K)(hz:z∈S):evalContact (ubu f.F z) (P z)=0:=by
  obtain⟨d⟩:=m z hz;rw[<- d.message,<- d.aed];unfold lY.kA.F;exact d.D.hFvan
 have e (z:K)(hz:z∈S):1476421<=(Az z).card:=by
  obtain⟨d⟩:=m z hz;rw[<- d.fitSet];exact d.D.hAz_card
 have b (z:K)(hz:z∈S)(i:I):
   i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=U i+z^q*V i:=by
  obtain⟨d⟩:=m z hz;rw[<- d.fitSet,d.fullFits,d.message,d.received]
 have a (z:K)(hz:z∈S):three f⊆Az z:=by
  intro i hi;obtain⟨d⟩:=m z hz;rw[<- d.fitSet]
  exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
 have u (z:K)(hz:z∈S):G_val f.WF f.k (Az z)<=96100:=by
  have h:=O z hz;split at h<;>omega
 have s (z:K)(hz:z∈S):0<=G_val f.WF f.k (Az z):=by
  obtain⟨d⟩:=m z hz
  rw[<- d.fitSet,<- d.weight,<- d.orders,cbV]
  have h1:=d.D.fmT
  have h2:=d.D.hWF_lo
  norm_num[wY] at h1 h2
  omega
 by_cases E:S.Nonempty
 case neg=>
  left
  have wh:=Finset.not_nonempty_iff_eq_empty.mp E
  refine⟨∅,0,Fin.elim0,Fin.elim0,fun i=>i.elim0,?_,fun i=>i.elim0,?_⟩<;>simp[wh]
 obtain⟨z,hz⟩:=E
 obtain⟨d⟩:=m z hz
 have N:=lRL f o d
 rcases lRE x f g T.le c o t N S P Az
   p r e b a u with j | ⟨C,B⟩
 ·exact Or.inl (maC x j)
 rcases fmC.usB x f g C c o N B W t S P Az
   p r e b a s u with j | w
 ·exact Or.inl (maH x j)
 rcases flR.usB x f g C c o N B W t S P Az
   p r e b a s u with j | wd
 ·exact Or.inl (maF x j)
 have v3:count f.k 3<=99880:=t
 obtain⟨hw,hpp0⟩:=lRJ _ _ _ _ g v3 N w wd
 rcases hDx.usB x f g hw c o N hpp0 W t S P Az
   p r e b a s u with j | y
 ·exact Or.inl (maD x j)
 have L:count f.k 0+count f.k 1<=247000+2*count f.k 3:=by omega
 rcases hCU.usB x f g hw c o N L W t S P Az
   p r e b a s u with j | H
 ·exact Or.inl (maK x j)
 have v (z:K)(hz:z∈S):G_val f.WF f.k (Az z)<86001:=by
  have hg:=O z hz
  by_cases wc:ul9.shortBand f.WF f.k
  ·simpa only[if_pos wc] using hg
  by_contra! h
  have wi: ∀ i,f.k i=3->i∈Az z:=fun i hi=>
   a z hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  have we:=ul9.u2k f.WF g f.k o (Az z) (e z hz) wi h
  change 320964+2*count f.k 3<=f.WF-5242874 +
   4*count f.k 0+2*count f.k 1 at we
  apply wc
  constructor
  ·clear*-we H
   omega
  ·change 1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=320796000+1197*count f.k 3
   clear*-H
   omega
 have l (z:K)(hz:z∈S):G_val f.WF f.k (Az z)<=86000:=by
  have:=v z hz;omega
 have wa:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<337685001+1053*count f.k 3:=by
  clear*-w
  omega
 rcases hCV.usB x f g hw c o N L W t S P Az
   p r e b a s l with j | M
 ·exact Or.inl (maI x j)
 rcases gLQ.usB x f g hw c o N L W t S P Az
   p r e b a s l with j | wg
 ·exact Or.inl (maL x j)
 rcases hCS.usB x f g hw c o N L W t S P Az
   p r e b a s l with j | G
 ·exact Or.inl (maE x j)
 rcases hCW.usB x f g hw c o N L W t S P Az
   p r e b a s l with j | R
 ·exact Or.inl (maJ x j)
 rcases usB x f g hw c o N L W t S P Az
   p r e b a s u with j | Q
 ·exact Or.inl (maG x j)
 have pl:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680:=
  mer _ _ _ Q
 have A:Xo f:=⟨g,T,hw.trans (by decide),wf,height,charge⟩
 by_cases a9u:945881*(f.WF-5242874)+1244463*(count f.k 0+count f.k 1)+71490*(tM f+count f.k 3)+23969*(ubQ.ub2.a9u f).card<=310955352844+1101475*count f.k 3
 case neg=>
  obtain⟨A0,n,parts,OZ,sub,cov,tickets,tot⟩:=jd6 x A pl y m v o a9u
  refine Or.inl ⟨A0,n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT acI acH
  omega
 by_cases J:2097163+11*count f.k 3<=7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) ->
   (962698*(f.WF-5242874)+1283490*(count f.k 0+count f.k 1)+135650*(tM f+count f.k 3)<=332517884818+1010960*count f.k 3 /\
    932403*(f.WF-5242874)+1200595*(count f.k 0+count f.k 1)+47809*(tM f+count f.k 3)<=301932633084+1104227*count f.k 3 /\
    945591*(f.WF-5242874)+1241726*(count f.k 0+count f.k 1)+71386*(tM f+count f.k 3)<=310848071840+1098115*count f.k 3)
 ·have wb:=lRK f o g v3 N w wd y H M R wg G pl wa (fun h=>⟨(J h).1,(J h).2.1,(J h).2.2,a9u⟩) charge
  exact Or.inr ⟨v,A,wb.1,wb.2,pl⟩
 obtain⟨up,more⟩:=not_imp.mp J
 obtain⟨A0,n,parts,OZ,sub,cov,tickets,tot⟩:=lbA x A pl y m v o up more
 refine Or.inl ⟨A0,n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
end
section
open ubl (wY jF)
open Fl (ji Ec)
open ubi ubw ucZ lY
open ubx (A ufs)
open udD (G_val)
open LG BE sY
open uqb
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
def dFD(D:kA):Prop:=
 1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
  1107703*(D.n3:ℤ)-74453*((sY.denominator (D.gj 2)).natDegree:ℤ)+
   33295*(Ef.HV D:ℤ)<297493000000
def unx{D:kA}(s:pX D):Prop:=ubQ.uqd s/\dFD D
open ubQ in
def upe{a b:I->K}{q:ℕ}(f:Model a b q)(P:K->K[X])(Az:K->Finset I)
  (test: ∀ {D:kA},pX D->Prop)(z:K):Prop:=
 ∃ d:Hz f z (P z) (Az z),∃ s:pX d.D,test s
open ubQ in
def lgI:Prop:=
 ∀ {u₀ u₁:I->K}{q:ℕ},q=1\/q=2 -> ∀ f:Model u₀ u₁ q,Xo f ->
  ∀ (P:K->K[X])(Az:K->Finset I)(V:Finset K),1000<=V.card ->
   (∀ z∈V,upe f P Az (@unx) z) -> ∀ z,¬ upe f P Az (@ui1) z
open ubQ in
def hEm:Prop:=
 ∀ {u:I->K}(f:Model u (fun _=>0) 1)(U:Finset K)(P:K->K[X])(Az:K->Finset I),
  5242874<=f.WF->(∀z y,ubu f.F z=ubu f.F y)->21000000000<U.card ->
  (∀z∈U,G_val f.WF f.k (Az z)<86001) ->
  (∀z∈U,∃d:Hz f z (P z) (Az z),∃s:pX d.D,
   (∀i,d.D.k i<=3)/\(unx s\/ui1 s)) ->
  (U.image P).card<8000000000000001
private def dzQ:ℕ:=5060013059-3412*A
def lXd(q:ℕ):Og.aax:=
 ⟨true,79,313488697,1033,1500,426346,806960479,(if q=1 then 1081554721 else 1779086081),0,0⟩
private lemma lXg(n:ℕ)(A B C D:ℤ):
  6*(∑ j∈Finset.range n,(A-B*j)*(C-D*j))=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private lemma hNP(n A B C D:ℕ)(c: ∀ j< n,B*j<=A)(d: ∀ j< n,D*j<=C):
  6*((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 have b:((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   ∑ j∈Finset.range n,((A:ℤ)-B*j)*((C:ℤ)-D*j):=by
  rw[Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j e
  have a:=Finset.mem_range.mp e
  rw[Nat.cast_mul,Nat.cast_sub (c j a),Nat.cast_sub (d j a),Nat.cast_mul,Nat.cast_mul]
 rw[b,lXg]
private lemma lXe(q:ℕ)(l:q=1\/q=2):
  Fintype.card (uwO.bGO (fun _:I=>3412) q (11488521*q))<
   Fintype.card (utQ.aJR 1048575 q 5060013059 (11488521*q) 4825):=by
 rw[uwO.hOf,utQ.hGx]
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index]
 have k (j:ℕ)(h:j<=4825):q*j<=11488521*q:=by rw[mul_comm 11488521];exact Nat.mul_le_mul_left q (h.trans (by omega))
 have a (j:ℕ)(h:j< 3412):q*j<=11488521*q:=k j (h.le.trans (by omega))
 have w (j:ℕ)(h:j< 4826):1048575*j<=5060013059:=by omega
 have f:=hNP 4826 5060013060 1048575 (11488521*q+1) q
  (fun j b=>(w j b).trans (Nat.le_succ _)) (fun j b=>(k j (by omega)).trans (Nat.le_succ _))
 have g:=hNP 3412 3412 1 (11488521*q+1) q
  (by intro j b;simpa using b.le) (fun j b=>(a j b).trans (Nat.le_succ _))
 have d (j:ℕ)(b:j∈Finset.range 4826):
   (5060013060-1048575*j)*(11488521*q+1-q*j)=(5060013059-1048575*j+1)*(11488521*q-q*j+1):=by
  have h:=Finset.mem_range.mp b
  have m:=w j h
  have n:=k j (by omega)
  rw[show 5060013060-1048575*j=5060013059-1048575*j+1 by omega,
    show 11488521*q+1-q*j=11488521*q-q*j+1 by omega]
 have c (j:ℕ)(b:j∈Finset.range 3412):
   (3412-1*j)*(11488521*q+1-q*j)=(3412-j)*(11488521*q-q*j+1):=by
  have e:=a j (Finset.mem_range.mp b)
  rw[one_mul,show 11488521*q+1-q*j=11488521*q-q*j+1 by omega]
 rw[Finset.sum_congr rfl d] at f
 rw[Finset.sum_congr rfl c] at g
 apply(Int.ofNat_lt).mp
 rw[Nat.cast_mul]
 generalize (↑(∑ j∈Finset.range 4826,(5060013059-1048575*j+1)*(11488521*q-q*j+1)):ℤ)=v at f ⊢
 generalize (↑(∑ j∈Finset.range 3412,(3412-j)*(11488521*q-q*j+1)):ℤ)=u at g ⊢
 rcases l with rfl|rfl<;>norm_num at f g ⊢<;>omega
lemma lXf{a b:I->K}{q:ℕ}(m:q=1\/q=2)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (t: ∀ z∈S,(P z).natDegree<=wY)(r: ∀ z∈S,1483005<=(Az z).card)
  (h: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=a i+z^q*b i):
  PC a b q S P Az (10000000000000000*q):=by
 classical
 have u:q*4825<=11488521*q:=by omega
 have j:Fintype.card (uwO.bGO (fun _:I=>3412) q (11488521*q))+
   (∅ :Finset I).card*(∑ l:Fin 0,(0-l.val))*(2*(11488521*q+1)+0*(4825+1)) <
   Fintype.card (utQ.aJR wY q 5060013059 (11488521*q) 4825):=by
  rw[show wY=1048575 from rfl]
  simpa only[Finset.card_empty,zero_mul,add_zero] using lXe q m
 let y:=ubx.linePow a b q
 obtain⟨G,Gn,Gd,Gz,Gspace,Gwt,Gord,_⟩:=
  uwO.interpolate (w:=wY) (q:=q) (W:=5060013059) (T:=11488521*q) (d:=4825) (s:=0) (H:=0)
   BinaryIRSProfile.domain y (ubx.ugF _ _ _)
   (fun _=>3412) (∅ :Finset I) (fun _=>1)
   (by simp) (by simp) (by norm_num[wY]) u (by norm_num) (by simp) j
 have f (z:K)(g:z∈S):BCHKSSubstitutionVanish.triEval G z (P z)=0:=by
  refine ecL.capture BinaryIRSProfile.domain y G z (P z) 3412 0 5060013059
   (Az z) ∅ ∅ (by simp) (fun _=>1) ?_ ?_ (by simp) (by simp) (Gspace z (P z) (t z g)) ?_
  ·intro i o
   rw[show (y i).eval z=a i+z^q*b i from ubx.udz ..]
   exact h z g i o
  ·simpa only[ite_self,Nat.mul_zero,Nat.add_zero] using Gord
  ·simp only[zero_mul,add_zero]
   exact(by norm_num:5060013059< 3412*1483005).trans_le (Nat.mul_le_mul_left _ (r z g))
 have c (z:K)(g:z∈S):
   (Fe.Gl.tG G wY:ℤ) -
    (∑ i∈Az z,(Fa.Da G (BinaryIRSProfile.domain i) (y i):ℤ)) +
    2*(1706:ℤ)*((Az z).card-(A:ℤ))<=dzQ:=by
  have p (i:I):3412<=Fa.Da G (BinaryIRSProfile.domain i) (y i):=
   (Fa.aOZ Gn _ _ _).mp (Gord i)
  have n:((Az z).card:ℤ)*3412<= ∑ i∈Az z,(Fa.Da G (BinaryIRSProfile.domain i) (y i):ℤ):=by
   calc
    ((Az z).card:ℤ)*3412 = ∑ _i∈Az z,(3412:ℤ):=by simp
    _<=_:=Finset.sum_le_sum fun i _=>by exact_mod_cast p i
  have k:(5060013059:ℤ)<=(dzQ:ℤ)+3412*A:=by unfold dzQ;omega
  omega
 have e:adN a b q S P Az (10000000000000000*q):=
  adN.lineOrder G 1706 4825 (11488521*q) 5060013059 dzQ
   (lXd q) (by rcases m with rfl|rfl<;>decide+kernel) Gn Gd Gz Gwt f c
 refine⟨∅,1,fun _=>S,fun _=>10000000000000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>e,?_⟩
 ·exact fun z g=>Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,g⟩)
 ·rw[Fin.sum_univ_one,Finset.card_empty,zero_add]
open ubQ in
def uAQj:Prop:=lgI/\hEm /\
 ∀ {u₀ u₁:I->K}{q:ℕ},q=1\/q=2 -> ∀ f:Model u₀ u₁ q,Xo f ->
  ∀ (S:Finset K)(P:K->K[X])(Az:K->Finset I),
   (∀ z∈S,Nonempty (Hz f z (P z) (Az z))) ->
   (∀ z∈S,G_val f.WF f.k (Az z)<86001) ->
  (∃nn:ℕ,∀ z∈S,∀ d:Hz f z (P z) (Az z),(denominator (d.D.gj 2)).natDegree=nn) ->
  (∀z∈S,ufs u₀ u₁ (Az z)) ->
  ∀ W:Finset K,W⊆S->10000000000000000<=W.card ->
  ∀ cap:ℕ,(((∀ z∈W,upe f P Az (@unx) z)/\cap=5929000000000000000) \/
   ((∀ z∈W,upe f P Az (@ui1) z)/\cap=5929000000000000000)) ->
  PC u₀ u₁ q W P Az (cap*q)
end
section
def hDA:Prop:=
 ∀ {u₀ u₁:I->K}{q:ℕ},q=1\/q=2 -> ∀ f:Model u₀ u₁ q,
  Xo f->ujF.aUK f->ujF.aJI f ->
  (f.WF-5242874+2*(ucg.count f.k 0+ucg.count f.k 1)<=537680) ->
  ∀ (S:Finset K)(P:K->K[X])(Az:K->Finset I),
   (∀ z∈S,Nonempty (Hz f z (P z) (Az z))) ->
   (∀ z∈S,G_val f.WF f.k (Az z)<86001) ->
  (428920<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1 ->
    ∀ z∈S,G_val f.WF f.k (Az z)+(((Az z).card-1476421:ℕ):ℤ)<((if 541200<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1 then (44400-((min 8300 (3*((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-541200)/10):ℕ):ℤ)-(ucg.count f.k 3:ℤ)/204) else (56000-(ucg.count f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-428920)/5):ℕ):ℤ)))-(ucg.count f.k 3:ℤ)/3)) ->
   (∀ z∈S,2*(f.WF:ℤ)-6*wY+2< u3U.b02 f.k (Az z)) ->
   ∀ z∈S,∀ d:Hz f z (P z) (Az z),ami d ->
    ∀ s:pX d.D,
     (d.D.gj 1≠0 -> ∃ p qWr r:K[X],qWr≠0 /\
      p^2=(d.D.gj 2*d.D.gj 0).derivative/\qWr^2=(d.D.gj 2*d.D.gj 1).derivative /\
      r^2=(d.D.gj 1*d.D.gj 0).derivative) ->
     ∀ den:K[X][X],IsReduced ((f.F.coeff 1).coeff 4) den ->
     (∀ z∈S,∀ d:Hz f z (P z) (Az z),
      (denominator (d.D.gj 2)).natDegree=den.natDegree) ->
     elI f z->bl6 f z->uiU.al8 f S ->
     PC u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-acI q-acH q) \/
      unx s\/ubQ.ui1 s
def JetStabilizedPricing:Prop:=hDA/\uAQj
private lemma gzx{b c:I->K}{q:ℕ}{S E:Finset K}
  {P:K->K[X]}{Az:K->Finset I}{cap a:ℕ}
  (p:PC b c q (S\E) P Az cap)
  (r:E.card+cap<=a):PC b c q S P Az a:=by
 classical
 obtain⟨E',n,parts,cost,sub,cov,MS,num⟩:=p
 refine⟨E∪E',n,parts,cost,fun i=>(sub i).trans Finset.sdiff_subset,?_,MS,?_⟩
 ·intro z e
  by_cases d:z∈E
  ·exact Finset.mem_union_left _ (Finset.mem_union_left _ d)
  ·rcases Finset.mem_union.mp (cov (Finset.mem_sdiff.mpr ⟨e,d⟩)) with h|h
   ·exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
   ·exact Finset.mem_union_right _ h
 ·have h:=Finset.card_union_le E E'
  omega
open ubQ in
lemma l2Y(o:JetStabilizedPricing)
  {a e:I->K}{q:ℕ}(C:q=1\/q=2)(f:Model a e q)(j:Xo f)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (n: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (A: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (l:(∃nn:ℕ,∀ z∈S,∀ d:Hz f z (P z) (Az z),(denominator (d.D.gj 2)).natDegree=nn))
  (y:∀z∈S,ufs a e (Az z))
  (W:Finset K)(v:W⊆S)
  (m:PC a e q (S \ W) P Az (10000000000000000*q))
  (t: ∀ z∈W,
   PC a e q S P Az (5940000000000000000*q-500000000*q-acI q-acH q) \/
   upe f P Az (@unx) z\/upe f P Az (@ui1) z):
  PC a e q S P Az (5940000000000000000*q-500000000*q-acI q-acH q):=by
 classical
 by_contra g
 let V:=W.filter (upe f P Az (@unx))
 have x:V⊆W:=Finset.filter_subset _ _
 have w (J:Finset K)(inc:J⊆W)(cap:ℕ)
   (cases:((∀z∈J,upe f P Az (@unx) z)/\cap=5929000000000000000) \/
    ((∀z∈J,upe f P Az (@ui1) z)/\cap=5929000000000000000)):
   PC a e q J P Az (cap*q):=by
  by_cases h:10000000000000000<=J.card
  ·exact o.2.2.2 C f j S P Az n A l y J (inc.trans v) h cap cases
  apply uwE
  rcases cases with ⟨_,rfl⟩|⟨_,rfl⟩<;>omega
 have b:=w V x 5929000000000000000 (.inl ⟨fun _ s=>(Finset.mem_filter.mp s).2,rfl⟩)
 have G:=Finset.card_sdiff_add_card_eq_card x
 have B: ∀ z∈W \ V,upe f P Az (@ui1) z:=by
  intro z s
  obtain⟨inc,exc⟩:=Finset.mem_sdiff.mp s
  exact((t z inc).resolve_left g).resolve_left
   (fun p=>exc (Finset.mem_filter.mpr ⟨inc,p⟩))
 have c:=w (W \ V) Finset.sdiff_subset 5929000000000000000 (.inr ⟨B,rfl⟩)
 apply g
 have u:PC a e q W P Az (5929000000000000000*q+1000*q):=by
  by_cases h:1000<=V.card
  ·have H: ∀z∈V,upe f P Az (@unx) z:=fun _ s=>(Finset.mem_filter.mp s).2
   have r:W \ V = ∅ :=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun z s=>o.2.1 C f j P Az V h H z (B z s)
   exact dhL x b (uwE (by rw[r,Finset.card_empty];omega))
  ·rw[Nat.add_comm]
   exact dhL x (uwE (by omega)) c
 apply gzx (E:=∅) (cap:=5929000000000000000*q+1000*q+10000000000000000*q)
 ·rw[Finset.sdiff_empty]
  exact dhL v u m
 ·rw[Finset.card_empty]
  unfold acI acH
  omega
open ubQ in
lemma lZM{a b:I->K}{q:ℕ}{f:Model a b q}
  {P:K->K[X]}{Az:K->Finset I}{z:K}(d:Hz f z (P z) (Az z))
  (s:pX d.D){p:Prop}(c:p\/unx s\/ui1 s):
  p\/upe f P Az (@unx) z\/upe f P Az (@ui1) z:=by
 rcases c with h|h|h
 ·exact .inl h
 ·exact .inr (.inl ⟨d,s,h⟩)
 ·exact .inr (.inr ⟨d,s,h⟩)
lemma hHv{j l:I->K}{q:ℕ}{f:Model j l q}
  {z:K}{P:K[X]}{Az:Finset I}(d:Hz f z P Az)
  (b:ujF.aJI f)
  (g:G_val f.WF f.k Az<86001):
  2*(f.WF:ℤ)-6*wY+2< u3U.b02 f.k Az:=by
 have e (i:I):f.k i<=3:=
  bg7.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have a:=ucg.ueQ d e
 have a3:=ucg.u7M d e
 unfold ujF.aJI at b
 rw[<-d.weight,<-a.1,<-a.2.1] at b
 rw[<-d.fitSet,<-d.weight,<-d.orders,cbV] at g
 rw[<-d.fitSet,<-d.weight,<-d.orders]
 have o:u3U.b02 d.D.k d.D.Az =
   (d.D.a1:ℤ)+2*d.D.a2+4*d.D.a3+d.D.n2+2*d.D.n3:=by
  have m (i:I):min (d.D.k i) 3=1↔d.D.k i=1:=by omega
  have n (i:I):min (d.D.k i) 3=2↔d.D.k i=2:=by omega
  have c (i:I):min (d.D.k i) 3=3↔3<=d.D.k i:=by omega
  unfold u3U.b02 ahk.ctg u9O.count
   kA.a1 kA.a2 kA.a3 kA.n2 kA.n3
  simp only[m,n,c]
 rw[o]
 have p:=d.D.asJ
 have r:=d.D.u9z
 have h:=d.D.hAz_card
 change 1476421<=d.D.Az.card at h
 change d.D.n0+d.D.n1+d.D.n2+d.D.n3=2097152 at p
 push_cast at g
 norm_num[wY]
 omega
lemma l6d(A:JetStabilizedPricing)
  {o p:I->K}{q:ℕ}(L:q=1\/q=2)(f:Model o p q)
  (H:5242874<=f.WF)(upper:f.WF<5872020)
  (seed:wYZ q f.F<=1902)(height:ucK.mixed q f.F<=42*q)
  (charge:uc1.charge f<299640)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (l: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (J: ∀ z∈S,ufs o p (Az z))
  (C: ∀ z∈S,G_val f.WF f.k (Az z)<(if ul9.shortBand f.WF f.k then 86001 else 96101))
  (G:428920<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1 ->
   ∀ z∈S,G_val f.WF f.k (Az z)+(((Az z).card-1476421:ℕ):ℤ)<((if 541200<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1 then (44400-((min 8300 (3*((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-541200)/10):ℕ):ℤ)-(ucg.count f.k 3:ℤ)/204) else (56000-(ucg.count f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-428920)/5):ℕ):ℤ)))-(ucg.count f.k 3:ℤ)/3)):
  PC o p q S P Az (5940000000000000000*q-500000000*q):=by
 classical
 rcases hK4 L f H upper seed height charge S P Az l C with M|⟨t,a,g,b,plane⟩
 ·exact M
 have v (z:K)(e:z∈S):=hHv (Classical.choice (l z e)) b (t z e)
 let D (z:K)(e:z∈S):=Classical.choice (l z e)
 have pd (z:K)(e:z∈S):(P z).natDegree<=wY:=by
  rw[<-(D z e).message]
  exact(D z e).D.hPdeg
 have u (z:K)(e:z∈S)(i:I)(hi:i∈Az z):
   (P z).eval (BinaryIRSProfile.domain i)=o i+z^q*p i:=by
  rw[<-(D z e).message,<-(D z e).received i]
  apply((D z e).fullFits i).mp
  rwa [(D z e).fitSet]
 obtain⟨EE,escapeLoss,avoids⟩:=mkg L f a.seed a.upper S P Az D g.determinant t pd u J
 have y:f.WF<=5677590:=a.weightCap
 have m:ucK.mixed q f.F<106*q:=a.height.trans_lt (by omega)
 obtain⟨den,ED,red,denLoss,stays⟩:=dsG f y m
 obtain⟨EJ,jetLoss,cleanJet⟩:=hS3 f m.le
 obtain⟨EM,midLoss,cleanMid⟩:=hS4 f m.le
 obtain⟨EO,outerLoss,outer⟩:=uiU.ready f y a.height
 let E:=EE∪(ED∪(EJ∪(EM∪EO)))
 have V:E.card<=acI q+acH q:=by
  have c:=Finset.card_union_le EE (ED∪(EJ∪(EM∪EO)))
  have c1:=Finset.card_union_le ED (EJ∪(EM∪EO))
  have c2:=Finset.card_union_le EJ (EM∪EO)
  have c3:=Finset.card_union_le EM EO
  change E.card<=_ at c
  unfold acI acH at *
  omega
 let U:=S\E
 have j (z:K)(h:z∈U):z∈S:=(Finset.mem_sdiff.mp h).1
 have wa:acI q+acH q<=5940000000000000000*q-500000000*q:=by
  unfold acI acH
  omega
 apply gzx (E:=E) (cap:=5940000000000000000*q-500000000*q-acI q-acH q)
 ·let W:=U.filter fun z=>(Az z).card<1483005
  have sw:W⊆U:=Finset.filter_subset _ _
  apply l2Y A L f a U P Az (fun z e=>l z (j z e))
   (fun z e=>t z (j z e))
   ⟨den.natDegree,fun z e d=>stays z
     (fun x=>(Finset.mem_sdiff.mp e).2 (Finset.mem_union_right _ (Finset.mem_union_left _ x))) (P z) (Az z) d⟩
   (fun z e=>J z (j z e)) W sw
  ·have Q (z:K)(e:z∈U \ W):1483005<=(Az z).card:=by
    obtain⟨inc,exc⟩:=Finset.mem_sdiff.mp e
    exact Nat.le_of_not_gt (fun lt=>exc (Finset.mem_filter.mpr ⟨inc,lt⟩))
   exact lXf L (U \ W) P Az
    (fun z e=>pd z (j z (Finset.mem_sdiff.mp e).1)) Q
    (fun z e=>u z (j z (Finset.mem_sdiff.mp e).1))
  ·intro z R
   obtain⟨h,sz⟩:=Finset.mem_filter.mp R
   have O:=j z h
   let r:=D z O
   have B:=hA8 a r sz (t z O) (v z O)
   have dt:3*r.D.W_F-8*wY+1<2*(∑ i:I,kA.a2u (r.D.k i)):=by
    rw[r.weight,r.orders]
    exact g.determinant
   have ft:2*r.D.W_F-6*wY+2<∑ i∈r.D.Az,2*r.D.k i:=
    eeM r.D (r.weight.symm ▸ a.upper)
     (by rw[r.weight,r.orders,r.fitSet];exact t z O)
   obtain⟨s⟩:=(hB6 r.D dt ft).resolve_left
    (avoids z O (fun x=>(Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ x)))
   have cap (i:I):f.k i<=3:=r.orders ▸ B.orderCap i
   have T:=ucg.ueQ r cap
   have n:r.D.W_F+1-5*wY+2*(r.D.n0+r.D.n1)<537681:=by
    rw[r.weight,T.1,T.2.1]
    have pl:=g.plane
    norm_num[wY]
    omega
   apply lZM r s
   exact A.1 L f a g b plane U P Az (fun z e=>l z (j z e))
    (fun z e=>t z (j z e))
    (fun N z e=>G N z (j z e))
    (fun z e=>v z (j z e)) z h r B s
    (fun bn=>ubQ.cLN bn n)
    den red (fun z e d=>stays z
     (fun x=>(Finset.mem_sdiff.mp e).2 (Finset.mem_union_right _ (Finset.mem_union_left _ x))) (P z) (Az z) d)
    (cleanJet z (fun x=>(Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ x)))))
    (cleanMid z (fun x=>(Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ x))))))
    (outer U (fun w hw x=>(Finset.mem_sdiff.mp hw).2
     (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ x))))))
 ·unfold acI acH at *
  omega
