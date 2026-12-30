import ProximityPrize.SubmissionBinaryLower.HighFactor6410
import ProximityPrize.SubmissionBinaryLower.FourthCostLemmas52
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ubY
open ucZ ucK ucz umH ucV
open ubx (A Tg ufs)
open ukA (uep)
open ukB (usp u06)
open udD (VJ u8Y uxs
 uqg uvk)
open ueK (yY leading B4r usK ura uqz)
open uwP (pivot IC9 IC8)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
theorem Sx0 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (lo:5242874<=f.WF) (hi:f.WF<=5872020) (AAq:wYZ q f.F<=1902)
  (height:UT q f.F<=124*q)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (pd:∀ z∈S,(P z).natDegree<=wY)
  (van:∀ z∈S,ABm (ZG f.F z) (P z)=0)
  (pa:∀ z∈S,A<=(Az z).card)
  (agree:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i):
  S.card<=19020+2097152*(124*q)\/
   235680+2*(Finset.univ.filter fun i=>f.k i=3).card<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1:=by
 classical
 let BPi:=f.F.coeff 0
 let f₁:=f.F.coeff 1
 have ne:f₁≠0:=by
  change f.F.coeff 1≠0
  rw[<-f.slope,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr f.irreducible.ne_zero
 obtain ⟨_,_,rel⟩:=u06 f.F f.BCh f.slope (by rw[f.Uu];decide)
 rw[f.Uu] at rel
 let R:=resultant BPi f₁ 5 4
 have Rn:R≠0:=u8Y (f.degree 0) f.Uu ne rel
 have h0:∀ j a,((BPi.coeff j).coeff a).natDegree<=1902:=fun j a=>unG AAq 0 j a
 have h1:∀ j a,((f₁.coeff j).coeff a).natDegree<=1902:=fun j a=>unG AAq 1 j a
 let Do2:=S.filter fun z=>(uep f₁ z).natDegree≠4
 let EJl:=S.filter fun z=>R.map (evalRingHom z)=0
 have c₂:Do2.card<=1902:=by
  simpa only [Do2,show f₁.natDegree=4 from f.Uu] using uxs f₁ ne h1 S
 have AtV:EJl.card<=9*1902:=uqg R Rn
  (uvk BPi f₁ 5 4 1902 h0 h1) S
 let ON:=Finset.univ.filter fun i=>f.k i=3
 let K3:=ON.biUnion fun i=>S.filter fun z=>(leading f i).eval z=0
 have BgG:K3.card<=2097152*(124*q):=by
  have h:ON.card<=2097152:=by
   have h0:=Finset.card_le_univ ON
   rw[BinaryIRSProfile.card_index] at h0
   exact h0
  exact (ueK.M45 f height ON
   (fun i hi=>uqz f i (Finset.mem_filter.mp hi).2) S).trans
    (Nat.mul_le_mul_right _ h)
 by_cases inside:S ⊆ Do2 ∪ EJl ∪ K3
 .have card:=(Finset.card_le_card inside).trans (Finset.card_union_le _ _)
  have sum:=Finset.card_union_le Do2 EJl
  left
  omega
 right
 obtain ⟨z,mem,D1o⟩:=Finset.not_subset.mp inside
 simp only [Finset.mem_union,not_or] at D1o
 have ImJ:z∉Do2:=D1o.1.1
 have ImK:z∉EJl:=D1o.1.2
 have K5:z∉K3:=D1o.2
 simp only [K3,Finset.mem_biUnion,Finset.mem_filter] at K5
 have ACC (i:I) (hi:i∈ON):i∈Az z:=by
  have good:(leading f i).eval z≠0:=fun h=>K5 ⟨i,hi,mem,h⟩
  exact (agree z mem i).mpr (ura f i (Finset.mem_filter.mp hi).2 z good (P z) (van z mem))
 have Ajo:(uep f₁ z).natDegree=4:=by
  by_contra h
  exact ImJ (Finset.mem_filter.mpr ⟨mem,h⟩)
 have hzR:R.map (evalRingHom z)≠0:=fun e=>ImK (Finset.mem_filter.mpr ⟨mem,e⟩)
 have r:resultant (uep BPi z) (uep f₁ z) 5 4≠0:=by
  have e:=resultant_map_map BPi f₁ 5 4 (Polynomial.mapRingHom (evalRingHom z))
  change (resultant BPi f₁ 5 4).map (evalRingHom z)≠0 at hzR
  rw[<-Polynomial.coe_mapRingHom,<-e] at hzR
  simpa only [uep] using hzR
 let SP:∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i:=
  fun i hi=>(agree z mem i).mp hi
 let d:=ujV.G4F f lo hi z (P z) (Az z)
  (pd z mem) (pa z mem) SP (van z mem) Ajo r
 let D:=d.val
 have wt:D.Mg=f.WF:=d.property.1
 have AET:D.n0=ucg.count f.k 0/\D.n1=ucg.count f.k 1:=by
  unfold Mt.n0 Mt.n1 ucg.count
  rw[show D.k=f.k from d.property.2.1]
  exact ⟨rfl,rfl⟩
 have a3:ON.card<=D.a3:=by
  unfold Mt.a3
  rw[show D.k=f.k from d.property.2.1,show D.Az=Az z from d.property.2.2.2.2]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr
   ⟨ACC i hi,le_of_eq (Finset.mem_filter.mp hi).2.symm⟩)
 change 235680+2*ON.card<=_
 have z0:=D.u9z
 have z1:=D.Foi
 have z2:=D.Jin
 have z3:1476660<=D.Az.card:=by rw[show D.Az=Az z from d.property.2.2.2.2];exact pa z mem
 change D.a1+3*D.a2+5*D.a3<=D.Mg-1048575+1 at z2
 omega
end ProximityPrize.SubmissionBinaryLower.ucb
section
namespace ProximityPrize.SubmissionBinaryLower.usg
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucz ueS ubt
open udH udR
open ucF (MG)
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
def depth (k:ℕ):ℕ:=
 if k=0 then 1678 else if k=1 then 1464 else if k=2 then 1250 else 1468
def AWV (t v Ask:ℕ):ℕ:=3751932879+791*v-214*t-214*min 8300 (3*(Ask-541200)/10)
noncomputable def ACq (k:I->ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=>k i=j).card
theorem uoZ (t v Ask:ℕ) (ht:t<=629145):
  (AWV t v Ask:ℤ)=3751932879-214*((min 8300 (3*(Ask-541200)/10):ℕ):ℤ)-214*(t:ℤ)+791*(v:ℤ):=by
 unfold AWV
 omega
private theorem uj1 (w s n:ℕ):
  AiE w s n=
   (PU w s n n 0,PU w s n n 1,
    PU w s n n 3,PU w s n n 4):=by
 have Axc:∀ d∈Finset.range n,
   Bch w s d=
    (ukP w s n d 0,ukP w s n d 1,
     ukP w s n d 3,ukP w s n d 4):=by
  intro d hd
  have hlt:d<n:=Finset.mem_range.mp hd
  have C1N:MG n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
  have hdw:BTe s n d=CCi s d:=by
   simp[BTe,CCi,C1N]
  have hch:uqr w s n d=Cws w s d:=by
   simp[uqr,usn,Cws,C1N,hdw,CCi,
    Nat.mul_comm]
  simp[Bch,ukP,hdw,hch]
 have h1:(AiE w s n).1=PU w s n n 0:=by
  unfold AiE PU
  change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d∈Finset.range n,Bch w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=>by rw[Axc d hd];rfl)
 have h2:(AiE w s n).2.1=PU w s n n 1:=by
  unfold AiE PU
  change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
   (∑ d∈Finset.range n,Bch w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=>by rw[Axc d hd];rfl)
 have h3:(AiE w s n).2.2.1=PU w s n n 3:=by
  unfold AiE PU
  change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,Bch w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=>by rw[Axc d hd];rfl)
 have h4:(AiE w s n).2.2.2=PU w s n n 4:=by
  unfold AiE PU
  change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,Bch w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=>by rw[Axc d hd];rfl)
 ext<;>assumption
private theorem uut:
  Qc 1678 518=1258408978/\Sv 1678 518=1636390727935:=
 O3 (by decide+kernel)
private theorem uuu:
  Qc 1464 518=938430935/\Sv 1464 518=1087812400115:=
 O3 (by decide+kernel)
private theorem uuv:
  Qc 1250 518=665943344/\Sv 1250 518=678286115751:=
 O3 (by decide+kernel)
private theorem uuw:
  Qc 1468 518=943976293/\Sv 1468 518=1096727641035:=
 O3 (by decide+kernel)
private theorem uuH:
  Qc 1678 517=1256326917/\Sv 1678 517=1633217016699:=
 O3 (by decide+kernel)
private theorem uuI:
  Qc 1463 517=935529287/\Sv 1463 517=1083479824504:=
 O3 (by decide+kernel)
private theorem uuJ:
  Qc 1248 517=662574532/\Sv 1248 517=673730884559:=
 O3 (by decide+kernel)
private theorem uuK:
  Qc 1465 517=938292996/\Sv 1465 517=1087916715030:=
 O3 (by decide+kernel)
private def tW (q T H k:ℕ):ℤ:=
 (Qc (depth k) 518:ℤ)*((T:ℤ)+1)-q*Sv (depth k) 518 -
  ((Qc (depth k-k) 517:ℤ)*((T:ℤ)-H+1) -
   q*Sv (depth k-k) 517)
private def BrZ (q T H:ℕ) (n₀ LG v:ℤ):ℤ:=
 let c:=tW q T H 2
 2097152*c+n₀*(tW q T H 0-c)+LG*(tW q T H 1-c)+
  v*(tW q T H 3-c)
private theorem u2F (q T H:ℕ) (k:I->ℕ) (Kw:∀ i,k i<=3):
  (∑ i,tW q T H (k i))=
   BrZ q T H (ACq k 0) (ACq k 1) (ACq k 3):=by
 let c:=tW q T H 2
 have term (i:I):
   tW q T H (k i)=
   c+(if k i=0 then tW q T H 0-c else 0)+
    (if k i=1 then tW q T H 1-c else 0)+
    (if k i=3 then tW q T H 3-c else 0):=by
  have hk:=Kw i
  interval_cases k i<;>simp[c]
 simp only[term,Finset.sum_add_distrib,<-Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,
  ACq,BrZ,c]
 rfl
namespace Low35
private theorem u3A:
  PU 1048575 518 3448 519=
   ![134940,46599280,0,48862816726360,18995420002372450,0,0,0]:=
 AGC (by decide+kernel)
private theorem GTG:
  PU 1048575 518 3448 3447=
   ![1653108,3056368072,0,3204830734971424,7413016802933948554,0,0,0]:=AGB u3A (by decide+kernel)
private theorem u3B:
  PU 1048575 518 3448 3448=
   ![1653626,3058153618,0,3206703013734471,7419470547830171563,0,0,0]:=AG9 GTG (by decide+kernel)
private theorem ufc:
  AiE 1048575 518 3448=
   (1653626,3058153618,3206703013734471,7419470547830171563):=by
 rw[uj1,u3B];rfl
private theorem u1n:
  PU 1048575 517 3443 518=
   ![134421,46330438,0,48580915860631,18849395353924828,0,0,0]:=
 AGC (by decide+kernel)
private theorem G1p:
  PU 1048575 517 3443 3442=
   ![1647591,3041651184,0,3189398976321063,7366574479068212320,0,0,0]:=AGB u1n (by decide+kernel)
private theorem u1o:
  PU 1048575 517 3443 3443=
   ![1648108,3043430698,0,3191264930080227,7372997091907254808,0,0,0]:=AG9 G1p (by decide+kernel)
private theorem ufa:
  AiE 1048575 517 3443=
   (1648108,3043430698,3191264930080227,7372997091907254808):=by
 rw[uj1,u1o];rfl
private def Bxp (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*1653626-q*3058153618) -
  (((T:ℤ)+1)*3206703013734471-q*7419470547830171563)
private def Bxo (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*1648108-q*3043430698) -
  (((T:ℤ)-H+1)*3191264930080227-q*7372997091907254808)
private def Bc5 (q H:ℕ) (W WF n₀ LG v:ℤ):ℤ:=
 let T:=2380619*q
 Bxp q T W-Bxo q T H W WF-2*BrZ q T H n₀ LG v
private theorem uuN (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t n₀ LG v:ℕ) (K2:v<=96471) (lower:0<=t) (O1:541200+0*v<=t+4*n₀+2*LG):
  0<Bc5 q ((if upper then 42 else 0)*q)
   ((3751932879-214*((min 8300 (3*((t+4*n₀+2*LG)-541200)/10):ℕ):ℤ))-214*(t:ℤ)+791*(v:ℤ)) ((t:ℤ)+5242874) n₀ LG v:=by
 have hl:(0:ℤ)<=(t:ℤ):=by exact_mod_cast lower
 have hg:541200+0*(v:ℤ)<=(t:ℤ)+4*(n₀:ℤ)+2*(LG:ℤ):=by
  exact_mod_cast O1
 have Cya:0<=(n₀:ℤ):=by positivity
 have DFi:0<=(LG:ℤ):=by positivity
 have hv:0<=(v:ℤ):=by positivity
 have K6:(v:ℤ)<=96471:=by exact_mod_cast K2
 have LN:5*(3751932879-214*((min 8300 (3*((t+4*n₀+2*LG)-541200)/10):ℕ):ℤ))>=
   5*3751932879-321*((t:ℤ)+4*n₀+2*LG-541200):=by omega
 have K4:(3750156679:ℤ)<=3751932879-214*((min 8300 (3*((t+4*n₀+2*LG)-541200)/10):ℕ):ℤ):=by omega
 generalize (3751932879-214*((min 8300 (3*((t+4*n₀+2*LG)-541200)/10):ℕ):ℤ))=W at LN K4 ⊢
 rcases hq with rfl | rfl<;>cases upper<;>
  norm_num[Bc5,Bxp,Bxo,BrZ,tW,depth,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,uuH.1,uuH.2,
   uuI.1,uuI.2,uuJ.1,uuJ.2,
   uuK.1,uuK.2]<;>
  linarith only[hl,hg,Cya,DFi,hv,K6,LN,K4]
private theorem u2O (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
  (t n₀ LG v:ℕ) (ht:t<=629145) (K2:v<=96471) (lower:0<=t) (O1:541200+0*v<=t+4*n₀+2*LG):
  0<Bc5 q H (AWV t v (t+4*n₀+2*LG)) (t+5242874:ℕ) n₀ LG v:=by
 let M:=fun H=>Bc5 q H (AWV t v (t+4*n₀+2*LG)) (t+5242874:ℕ) n₀ LG v
 have p0:0<M 0:=by
  simpa only [M,uoZ t v (t+4*n₀+2*LG) ht,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using uuN q hq false t n₀ LG v K2 lower O1
 have p1:0<M (42*q):=by
  simpa only [M,uoZ t v (t+4*n₀+2*LG) ht,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   uuN q hq true t n₀ LG v K2 lower O1
 have eq:(42*(q:ℤ))*M H=
   (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M Bc5 Bxp Bxo BrZ tW
  push_cast
  ring
 have h₀:0<=42*(q:ℤ)-H:=by omega
 have ACX:0<=(H:ℤ):=by positivity
 have hp:0<42*(q:ℤ):=by omega
 have hR:0<(42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with h | h
  .exact add_pos_of_nonneg_of_pos (mul_nonneg h₀ p0.le) (mul_pos h p1)
  .exact add_pos_of_pos_of_nonneg (mul_pos h p0) (mul_nonneg ACX p1.le)
 have hpM:0<(42*(q:ℤ))*M H:=by rw[eq];exact hR
 exact pos_of_mul_pos_right hpM hp.le
private theorem upv (W q T:ℕ) (hW:1048575*3447<=W) (r:q*3447<=T+1):
  (AUh 1048575 W 518 q T 3447 1:ℤ)=Bxp q T W:=by
 have h:=ulF 1048575 W 518 q T 3447 1 (by decide) (by decide) hW r
 dsimp only at h
 rw[ufc] at h
 dsimp only at h
 zify at h
 unfold Bxp
 linear_combination h
private theorem upn (W WF q T H:ℕ) (hWF:WF<=W) (hT:H<=T)
  (hW:1048575*3442<=W-WF) (r:q*3442<=T-H+1):
  (AUh 1048575 (W-WF) 517 q (T-H) 3442 2:ℤ)=
   Bxo q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 517 q (T-H) 3442 2
  (by decide) (by decide) hW r
 dsimp only at h
 rw[ufa] at h
 dsimp only at h
 zify [hWF,hT] at h
 unfold Bxo
 linear_combination h
theorem u24 (q H WF:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
  (lo:5242874<=WF) (hl:5242874<=WF) (hi:WF<5872020) (k:I->ℕ) (Kw:∀ i,k i<=3)
  (K2:ACq k 3<=96471)
  (O1:541200+0*ACq k 3<=WF-5242874+4*ACq k 0+2*ACq k 1):
  let W:=AWV (WF-5242874) (ACq k 3) (WF-5242874+4*ACq k 0+2*ACq k 1)
  let T:=2380619*q
  (∑ i,Fintype.card (sS (depth (k i)) 518 q T))+
    Fintype.card (AMF wY (W-WF) 517 q (T-H) 3442)<
   Fintype.card (AMF wY W 518 q T 3447)+
    ∑ i,Fintype.card (sS (depth (k i)-k i) 517 q (T-H)):=by
 dsimp only
 let W:=AWV (WF-5242874) (ACq k 3) (WF-5242874+4*ACq k 0+2*ACq k 1)
 let T:=2380619*q
 change (∑ i,Fintype.card (sS (depth (k i)) 518 q T))+
   Fintype.card (AMF wY (W-WF) 517 q (T-H) 3442)<
  Fintype.card (AMF wY W 518 q T 3447)+
   ∑ i,Fintype.card (sS (depth (k i)-k i) 517 q (T-H))
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hsW:1048575*3447<=W:=by dsimp[W,AWV];omega
 have hcW:1048575*3442<=W-WF:=by dsimp[W,AWV];omega
 have hWF:WF<=W:=by omega
 have hsT:q*3447<=T+1:=by unfold T;rcases hq with rfl | rfl<;>decide
 have hcT:q*3442<=T-H+1:=by unfold T;rcases hq with rfl | rfl<;>omega
 have AxE (i:I):
   tW q T H (k i)=
    (Fintype.card (sS (depth (k i)) 518 q T):ℤ) -
     Fintype.card (sS (depth (k i)-k i) 517 q (T-H)):=by
  have hd:depth (k i)<=1678:=by unfold depth;split_ifs<;>decide
  have hc:=Nat.sub_le (depth (k i)) (k i)
  have hrs:q*(518+2*depth (k i))<=T+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have hrc:q*(517+2*(depth (k i)-k i))<=T-H+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have a:=udb _ _ _ _ hrs
  have b:=udb _ _ _ _ hrc
  unfold tW
  zify [hT] at a b
  linarith only[a,b]
 have low:=(uki 1048575 W 518 q T 3447 (by decide) hsW).1
 have high:=(uki 1048575 (W-WF) 517 q (T-H) 3442 (by decide) hcW).2
 have hp:=u2O q H hq height (WF-5242874) (ACq k 0) (ACq k 1)
  (ACq k 3) (by omega) K2 (by omega) O1
 rw[Nat.sub_add_cancel lo] at hp
 change 0<Bc5 q H W WF (ACq k 0) (ACq k 1) (ACq k 3) at hp
 have ASi:(AUh 1048575 (W-WF) 517 q (T-H) 3442 2:ℤ)+
   2*(∑ i,tW q T H (k i))<(AUh 1048575 W 518 q T 3447 1:ℤ):=by
  rw[upv W q T hsW hsT,upn W WF q T H hWF hT hcW hcT,
   u2F q T H k Kw]
  unfold Bc5 at hp
  dsimp only[T]
  linarith only[hp]
 simp only[AxE,Finset.sum_sub_distrib,<-Nat.cast_sum] at ASi
 change (∑ i,Fintype.card (sS (depth (k i)) 518 q T))+
   Fintype.card (AMF 1048575 (W-WF) 517 q (T-H) 3442)<
  Fintype.card (AMF 1048575 W 518 q T 3447)+
   ∑ i,Fintype.card (sS (depth (k i)-k i) 517 q (T-H))
 omega
end Low35
end ProximityPrize.SubmissionBinaryLower.usg
end
namespace ProximityPrize.SubmissionBinaryLower.usg
section
open ubl (wY)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open udD (VJ)
open ucU (charge)
open uda (ALw)
open scoped BigOperators Classical
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
private theorem uqT (k:I->ℕ) (Az:Finset I) (j:ℕ) (c:ℤ):
  (∑ i∈Az,if k i=j then c else 0)=((Az.filter fun i=>k i=j).card:ℤ)*c:=by
 rw[<-Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
private theorem urF (k:I->ℕ) (Az:Finset I) (ACC:∀ i,k i=3→i∈Az):
  Az.filter (fun i=>k i=3)=Finset.univ.filter (fun i=>k i=3):=by
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 exact ⟨And.right,fun h=>⟨ACC i h,h⟩⟩
theorem upq (WF:ℕ) (k:I->ℕ) (Az:Finset I):
  VJ WF k Az=(WF:ℤ)-1048574 -∑ i∈Az,charge (k i):=by
 have ACa:(∑ i∈Az,charge (k i))=
   (((Az.filter fun i=>k i=1).card+3*(Az.filter fun i=>k i=2).card+
    5*(Az.filter fun i=>3<=k i).card:ℕ):ℤ) -
   ((Az.filter fun i=>k i=0).card:ℤ):=by
  have term (i:I):charge (k i)=(if k i=1 then (1:ℤ) else 0)+
    (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0)-(if k i=0 then 1 else 0):=by
   unfold charge
   split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast
  ring
 unfold VJ
 rw[ACa,show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
theorem CxD (WF:ℕ) (lo:5242874<=WF) (hi:WF<5872020)
  (k:I->ℕ) (Kw:∀ i,k i<=3)
  (Az:Finset I) (many:1476660<=Az.card) (ACC:∀ i,k i=3→i∈Az)
  (O1:((46016-((min 8300 (3*(((WF-5242874+4*ACq k 0+2*ACq k 1))-541200)/10):ℕ):ℤ)-(ACq k 3:ℤ)/204)-(ACq k 3:ℤ)/3)<=VJ WF k Az+((Az.card-1476660:ℕ):ℤ)):
  AWV (WF-5242874) (ACq k 3) (WF-5242874+4*ACq k 0+2*ACq k 1)<∑ i∈Az,2*depth (k i):=by
 have term (i:I):((2*depth (k i):ℕ):ℤ)=
   3142-214*charge (k i)+(if k i=3 then 864 else 0):=by
  have h:=Kw i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have ACa:((∑ i∈Az,2*depth (k i):ℕ):ℤ)=
   3142*(Az.card:ℤ)-214*(∑ i∈Az,charge (k i))+864*(ACq k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,<-Finset.mul_sum,uqT,urF k Az ACC,ACq]
  ring
 have hW:=uoZ (WF-5242874) (ACq k 3) (WF-5242874+4*ACq k 0+2*ACq k 1) (by omega)
 rw[upq] at O1
 omega
private theorem IlJ (WF:ℕ) (hi:WF<5872020) (k:I->ℕ) (Az:Finset I):
  VJ WF k Az<=5872020-1048574+2097152:=by
 have h:=Finset.sum_le_sum (s:=Az) (fun i (_:i∈Az)=>show -1<=charge (k i) by
  unfold charge;omega)
 simp only[Finset.sum_const,nsmul_eq_mul] at h
 have hc:=Finset.card_le_card (Finset.subset_univ Az)
 rw[Finset.card_univ,BinaryIRSProfile.card_index] at hc
 rw[upq]
 omega
theorem EWN (k:I->ℕ) (Kw:∀ i,k i<=3)
  (Az:Finset I) (ACC:∀ i,k i=3→i∈Az) (ord:I->ℕ)
  (AdN:∀ i,ALw (depth (k i)) (k i) 518<=ord i):
  3142*(Az.card:ℤ)+304*(∑ i∈Az,charge (k i))+864*(ACq k 3:ℤ)<=
   ∑ i∈Az,(ord i:ℤ):=by
 have term (i:I):3142+304*charge (k i)+(if k i=3 then 864 else 0)<=
   (ord i:ℤ):=by
  have h:(ALw (depth (k i)) (k i) 518:ℤ)<=(ord i:ℤ):=by
   exact_mod_cast AdN i
  have hk:=Kw i
  interval_cases hki:k i<;>norm_num[charge,depth,ALw] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>term i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,<-Finset.mul_sum,
  uqT,urF k Az ACC] at h
 rw[ACq,mul_comm 3142 (Az.card:ℤ),mul_comm 864]
 exact h
theorem EWB (WF v W:ℕ) {Ask:ℕ} (hi:WF<5872020) (hv:v<=96471)
  (hW:W<=AWV (WF-5242874) v Ask+518*(WF-(wY-1))):
  W<=6192148920:=by
 change W<=AWV (WF-5242874) v Ask+518*(WF-1048574) at hW
 unfold AWV at hW
 omega
theorem AsM (WF W:ℕ) (lo:5242874<=WF) (hi:WF<5872020)
  (k:I->ℕ) (Az:Finset I) (ord:I->ℕ)
  (hW:W<=AWV (WF-5242874) (ACq k 3) (WF-5242874+4*ACq k 0+2*ACq k 1)+518*(WF-(wY-1)))
  (AdN:3142*(Az.card:ℤ)+304*(∑ i∈Az,charge (k i))+864*(ACq k 3:ℤ)<=
   ∑ i∈Az,(ord i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(ord i:ℤ))+2*(1571:ℤ)*((Az.card:ℤ)-1476660)<=
   2113709151:=by
 have hg:=IlJ WF hi k Az
 rw[upq] at hg
 have hWs:=uoZ (WF-5242874) (ACq k 3) (WF-5242874+4*ACq k 0+2*ACq k 1) (by omega)
 change W<=_+518*(WF-1048574) at hW
 omega
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ucK ucz uck udC
open udD (VJ)
open ubx (Tg)
open udH uda
open ucV BCHKSSubstitutionVanish
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem uo3 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):
  f.k i<=3:=
 BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
structure EXR {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (Q:Nd (Polynomial K)):Prop where
 nonzero:Q≠0
 degree:Q.natDegree<=5519
 AAq:∀ j a,((Q.coeff j).coeff a).natDegree<=2402375*q
 BfU:Vi Q wY<=
  AWV (f.WF-5242874) (ACq f.k 3) (f.WF-5242874+4*ACq f.k 0+2*ACq f.k 1)+518*(f.WF-(wY-1))
 order:∀ i,ALw (depth (f.k i)) (f.k i) 518<=
  YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)
 roots:∀ (z:K) (P:K[X]) (Az:Finset I),P.natDegree<=wY ->
  ABm (ZG f.F z) P=0 ->
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z) ->
  1476660<=Az.card->(∀ i,f.k i=3→i∈Az) ->
  ((46016-((min 8300 (3*(((f.WF-5242874+4*ACq f.k 0+2*ACq f.k 1))-541200)/10):ℕ):ℤ)-(ACq f.k 3:ℤ)/204)-(ACq f.k 3:ℤ)/3)<=VJ f.WF f.k Az+((Az.card-1476660:ℕ):ℤ)->triEval Q z P=0
theorem Bx1 {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (lo:5242874<=f.WF) (hi:f.WF<5872020) (hl:5242874<=f.WF) (LN:f.WF<5872020)
  (height:UT q f.F<=42*q) (K2:ACq f.k 3<=96471)
  (Ask:541200+0*ACq f.k 3<=
   f.WF-5242874+4*ACq f.k 0+2*ACq f.k 1):
  ∃ Q,EXR f Q:=by
 let H:=UT q f.F
 let T:=2380619*q
 let W:=AWV (f.WF-5242874) (ACq f.k 3) (f.WF-5242874+4*ACq f.k 0+2*ACq f.k 1)
 let m:=fun i=>depth (f.k i)
 let JB:=W/(wY-1)
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have AKg:=Low35.u24 q H f.WF hq height lo hl LN f.k (uo3 f) K2 Ask
 change (∑ i,Fintype.card (sS (m i) 518 q T))+
   Fintype.card (AMF wY (W-f.WF) 517 q (T-H) 3442)<
  Fintype.card (AMF wY W 518 q T 3447)+
   ∑ i,Fintype.card (sS (m i-f.k i) 517 q (T-H)) at AKg
 have BmV:Fintype.card (Aua Empty 518 JB T H Empty.elim)=0:=by
  simp only[Aua,Fintype.card_sigma,Fintype.sum_empty]
 have BmU:
   Fintype.card (AyE Empty 518 JB T H Empty.elim Empty.elim)=0:=by
  simp only[AyE,Fintype.card_sigma,Fintype.sum_empty]
 have AN3:
   (∑ i,Fintype.card (sS (m i) 518 q T))+
    (∑ r:Empty,Fintype.card (ubo.ATL (m (r.elim:I))
     518 (r.elim:ℕ) 3447 (T+518*H)))+
    Fintype.card (Aua Empty 518 JB T H Empty.elim)+
    Fintype.card (AMF wY (W-AAE wY f.F) 517 q (T-UT q f.F) 3442)<
   Fintype.card (AMF wY W 518 q T 3447)+
    (∑ i,Fintype.card (sS (m i-f.k i) 517 q (T-H)))+
    Fintype.card (AyE Empty 518 JB T H Empty.elim Empty.elim):=by
  rw[BmV,BmU,f.fw]
  simpa only [Finset.sum_empty,Finset.univ_eq_empty,add_zero] using AKg
 obtain ⟨u,v,proper,total,ABd,regular,_⟩:=
  udj.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=518) (q:=q) (T:=T) (H:=H) (J:=3447) (JB:=JB)
   (by decide) (by decide) hT (le_refl JB)
   BinaryIRSProfile.domain (Tg Kc Kl q) (ubx.ugF Kc Kl q)
   f.k m (Empty.elim:Empty->I) (Empty.elim:Empty->I) Empty.elim Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.BCh
   (urD f.F f.slope (f.degree 0) f.Uu) f.degree f.ord f.ATb
   Empty.elim Empty.elim Empty.elim (fun r=>r.elim) (fun r=>r.elim)
   (fun r=>r.elim) (fun r=>r.elim) AN3
 have FDU:=udj.uq4 f.F (source q T u) 518 3447
  (f.degree 0) f.Uu.le total
 obtain ⟨Q,E,nonzero,degree,Doa,AAq,BfU,order,root⟩:=
  urR
   (w:=wY) (W:=W) (WF:=f.WF) (s:=518) (q:=q) (T:=T) (H:=H)
   (J:=3447) (by decide) (by decide)
   BinaryIRSProfile.domain (Tg Kc Kl q)
   (Empty.elim:Empty->I) (Empty.elim:Empty->I)
   ∅ 0 f.k m (fun _=>0) Empty.elim Empty.elim Empty.elim
   (fun _ h=>(Finset.notMem_empty _ h).elim) (fun _ h=>(h rfl).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.Uu f.ord
   (fun r=>r.elim) (fun r=>r.elim) u v proper FDU ABd regular
   Empty.elim (fun r=>r.elim) (fun r=>r.elim)
 have he:E=∅:=by
  apply Finset.card_eq_zero.mp
  simpa only [Fintype.card_empty,zero_mul,nonpos_iff_eq_zero] using Doa
 have AYG:T+518*H<=2402375*q:=by
  calc
   T+518*H<=T+518*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 518 height) _
   _=_:=by unfold T;ring
 refine ⟨Q,?_⟩
 constructor
 .exact nonzero
 .exact degree.trans (by decide)
 .exact fun j a=>(AAq j a).trans AYG
 .simpa only [Nat.mul_zero,zero_mul,Nat.add_zero] using BfU
 .intro i
  simpa only [Finset.notMem_empty,ite_false,Nat.add_zero] using order i
 .intro z P Az pd van agree many ACC O1
  have load:=CxD f.WF lo hi f.k (uo3 f) Az many ACC O1
  apply root z (by simp[he]) P Az pd van agree
  simp only[Nat.mul_zero]
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact load
end
section
open udo (AQc)
def BL9 (q:ℕ):AQc:=⟨true,7678,2032280099,195,39,428046,82865497752,(if q=1 then 84895680699 else 128359672908),0,0⟩
theorem u1f (q:ℕ) (hq:q=1\/q=2):
  uhe.A1e 1571 5519 6192148920 2113709151 q
   (2402375*q) (200000000000000000*q) (BL9 q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK
open udD (VJ)
open ubx (A ufs Tg udz)
open ucb
open ucV BCHKSSubstitutionVanish
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem ABT {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (lo:5242874<=f.WF) (hi:f.WF<5872020)
  (height:UT q f.F<=42*q) (charge:uc1.charge f<289413)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (KG:∀ z∈S,ufs Kc Kl (Az z))
  (hl:5242874<=f.WF) (hu:f.WF<5872020)
  (Ask:541200+0*ACq f.k 3<=
   f.WF-5242874+4*ACq f.k 0+2*ACq f.k 1)
  (O1:∀ z∈S,((46016-((min 8300 (3*(((f.WF-5242874+4*ACq f.k 0+2*ACq f.k 1))-541200)/10):ℕ):ℤ)-(ACq f.k 3:ℤ)/204)-(ACq f.k 3:ℤ)/3)<=VJ f.WF f.k (Az z)+(((Az z).card-1476660:ℕ):ℤ)):
  S.card<=200000000000000000*q:=by
 by_cases nonempty:S.Nonempty
 .obtain ⟨AF7,BIn⟩:=nonempty
  let d (z:K) (hz:z∈S):yK f z (P z) (Az z):=Classical.choice (native z hz)
  have deg (z:K) (hz:z∈S):(P z).natDegree<=wY:=
   (d z hz).message ▸ (d z hz).D.Azg
  have onF (z:K) (hz:z∈S):ABm (ZG f.F z) (P z)=0:=by
   rw[<-(d z hz).message,<-(d z hz).AV0]
   unfold ubY.Mt.F
   exact (d z hz).D.A1m
  have many (z:K) (hz:z∈S):A<=(Az z).card:=
   (d z hz).ARs ▸ (d z hz).D.A5a
  have agree (z:K) (hz:z∈S) (i:I):
    i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i:=by
   rw[<-(d z hz).ARs,(d z hz).BR9,(d z hz).message,(d z hz).Atw]
  have ACC (z:K) (hz:z∈S) (i:I) (h:f.k i=3):i∈Az z:=by
   rw[<-(d z hz).ARs]
   exact (d z hz).BO1 i ((d z hz).orders ▸ h)
  have hv:ACq f.k 3<=96471:=by
   change (uc1.BO0 f).card+3*ACq f.k 3<289413 at charge
   omega
  have Kw:=uo3 f
  obtain ⟨Q,cert⟩:=Bx1 hq f lo hi hl hu height hv Ask
  have van (z:K) (hz:z∈S):triEval Q z (P z)=0:=
   cert.roots z (P z) (Az z) (deg z hz) (onF z hz)
    (fun i=>by rw[udz];exact agree z hz i) (many z hz) (ACC z hz) (O1 z hz)
  have defBound (z:K) (hz:z∈S):
    (Vi Q wY:ℤ) -
     (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
     2*(1571:ℤ)*((Az z).card-(A:ℤ))<=2113709151:=
   AsM f.WF _ lo hi f.k (Az z) _ cert.BfU (EWN f.k Kw (Az z) (ACC z hz) _ cert.order)
  have AOE:AaN Kc Kl q S P Az (200000000000000000*q):=
   .lineOrder Q 1571 5519 (2402375*q) 6192148920 2113709151 (BL9 q)
    (u1f q hq) cert.nonzero cert.degree cert.AAq
    (EWB f.WF _ _ hi hv cert.BfU) van defBound
  exact AOE.card_le hq deg many agree KG
 .rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
