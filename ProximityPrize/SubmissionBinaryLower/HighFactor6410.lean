import ProximityPrize.SubmissionBinaryLower.HasseEliminantRoot6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
namespace u1T
abbrev A:ℕ:=ubx.A
abbrev uhQ:=ubx.uhQ
abbrev un4:=@ubx.un4
end u1T
namespace uBQ0
end uBQ0
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.uAYd
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt uf8 uck ucK ucU
open ucZ BinaryWeightedMultiplicity BCHKSSubstitutionVanish ucT.Weighted
open u1T (A)
open ubx (ufs Tg)
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 3000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private abbrev m:ℕ:=300
private abbrev s:ℕ:=210
private abbrev W:ℕ:=2*m*A-1
private abbrev FKl:ℕ:=5*wY-1
private abbrev FKj:ℕ:=5872020
private abbrev At1 (q:ℕ):ℕ:=q*max (W/(wY-1)) (s+2*m)
private abbrev B:ℕ:=(W+s*(FKj-(wY-1)))/wY
private abbrev Daf (q:ℕ):ℕ:=(s+1)*(1902+q)+At1 q
theorem IDt {w xWt yWt d q T:ℕ} (hw:1<w) (Lx:xWt<=yWt)
  (Kw:q*(yWt/(w-1))<=T+1):
  ArJ w xWt d q T<=ArJ w yWt d q T:=by
 have N9:=(Nat.mul_le_mul_left q (Nat.div_le_div_right Lx)).trans Kw
 rw[<-u25 w xWt d q T hw N9,<-u25 w yWt d q T hw Kw]
 apply Int.ofNat_le.mpr
 let lift (e:UK w xWt d):UK w yWt d:=by
  refine ⟨e.1,?_⟩
  rcases e with ⟨⟨a,b,c,f⟩,he⟩
  have h:=(uew w xWt d (by omega) a b c f).mp he
  exact (uew w yWt d (by omega) a b c f).mpr ⟨h.1,h.2.1,h.2.2.trans Lx⟩
 let incl (e:Bmd w xWt d q T):Bmd w yWt d q T:=⟨lift e.1,e.2⟩
 apply Fintype.card_le_of_injective incl
 rintro ⟨e,i⟩ ⟨f,j⟩ h
 have ef:e=f:=Subtype.ext (congrArg (fun z:Bmd w yWt d q T=>z.1.val) h)
 subst f
 exact congrArg (Sigma.mk e) (Fin.ext (congrArg (fun z:Bmd w yWt d q T=>z.2.val) h))
open ueS
set_option maxRecDepth 8000
private theorem K2:udw wY W s=30478443116285/\ BK5 wY W s=10501299021582160:=by
 rw[Bjv,B1J];decide+kernel
private theorem K3:udw wY (W-5242874) (s-1)=29966733779990/\ BK5 wY (W-5242874) (s-1)=10265737925935940:=by
 rw[Bjv,B1J];decide+kernel
private theorem LI:udw wY (W-5247085) (s-1)=29966409238430/\ BK5 wY (W-5247085) (s-1)=10265585670539220:=by
 rw[Bjv,B1J];decide+kernel
private theorem LL:udw wY (W-5251967) (s-1)=29966032982690/\ BK5 wY (W-5251967) (s-1)=10265409153969200:=by
 rw[Bjv,B1J];decide+kernel
private theorem LP:udw wY (W-5257627) (s-1)=29965596766490/\ BK5 wY (W-5257627) (s-1)=10265204507556600:=by
 rw[Bjv,B1J];decide+kernel
private theorem LR:udw wY (W-5264187) (s-1)=29965091187290/\ BK5 wY (W-5264187) (s-1)=10264967320195000:=by
 rw[Bjv,B1J];decide+kernel
private theorem Lg:udw wY (W-5271791) (s-1)=29964505147010/\ BK5 wY (W-5271791) (s-1)=10264692385332560:=by
 rw[Bjv,B1J];decide+kernel
private theorem Ln:udw wY (W-5280607) (s-1)=29963825697890/\ BK5 wY (W-5280607) (s-1)=10264373628658800:=by
 rw[Bjv,B1J];decide+kernel
private theorem Lo:udw wY (W-5290827) (s-1)=29963038042490/\ BK5 wY (W-5290827) (s-1)=10264004108104600:=by
 rw[Bjv,B1J];decide+kernel
private theorem Lq:udw wY (W-5302673) (s-1)=29962125071270/\ BK5 wY (W-5302673) (s-1)=10263575796902540:=by
 rw[Bjv,B1J];decide+kernel
private theorem K4:udw wY (W-5316405) (s-1)=29961066746030/\ BK5 wY (W-5316405) (s-1)=10263079294334020:=by
 rw[Bjv,B1J];decide+kernel
private theorem K5:udw wY (W-5332323) (s-1)=29959839945770/\ BK5 wY (W-5332323) (s-1)=10262503753416040:=by
 rw[Bjv,B1J];decide+kernel
private theorem K6:udw wY (W-5350775) (s-1)=29958417850130/\ BK5 wY (W-5350775) (s-1)=10261836591648320:=by
 rw[Bjv,B1J];decide+kernel
private theorem K7:udw wY (W-5372165) (s-1)=29956769322830/\ BK5 wY (W-5372165) (s-1)=10261063201760420:=by
 rw[Bjv,B1J];decide+kernel
private theorem K8:udw wY (W-5396961) (s-1)=29954858295110/\ BK5 wY (W-5396961) (s-1)=10260166662458860:=by
 rw[Bjv,B1J];decide+kernel
private theorem K9:udw wY (W-5425705) (s-1)=29952642995030/\ BK5 wY (W-5425705) (s-1)=10259127376861020:=by
 rw[Bjv,B1J];decide+kernel
private theorem Kj:udw wY (W-5459025) (s-1)=29950075022630/\ BK5 wY (W-5459025) (s-1)=10257922638615820:=by
 rw[Bjv,B1J];decide+kernel
private theorem L5:udw wY (W-5497651) (s-1)=29947098116810/\ BK5 wY (W-5497651) (s-1)=10256526053397960:=by
 rw[Bjv,B1J];decide+kernel
private theorem L6:udw wY (W-5542425) (s-1)=29943647384630/\ BK5 wY (W-5542425) (s-1)=10254907177341820:=by
 rw[Bjv,B1J];decide+kernel
private theorem L7:udw wY (W-5594329) (s-1)=29939647143350/\ BK5 wY (W-5594329) (s-1)=10253030504656380:=by
 rw[Bjv,B1J];decide+kernel
private theorem L8:udw wY (W-5654495) (s-1)=29935010149730/\ BK5 wY (W-5654495) (s-1)=10250855106059120:=by
 rw[Bjv,B1J];decide+kernel
private theorem L9:udw wY (W-5724241) (s-1)=29929634825510/\ BK5 wY (W-5724241) (s-1)=10248333327138060:=by
 rw[Bjv,B1J];decide+kernel
private theorem LC:udw wY (W-5805091) (s-1)=29923403716010/\ BK5 wY (W-5805091) (s-1)=10245410065219560:=by
 rw[Bjv,B1J];decide+kernel
private theorem unE:Qc m s=13905115/\ Sv m s=3875864580:=
 ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem u7i:Qc (m-0) (s-1)=13855870/\ Sv (m-0) (s-1)=3856280260:=
 ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem u7j:Qc (m-1) (s-1)=13752115/\ Sv (m-1) (s-1)=3818674015:=
 ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem ump:Qc (m-2) (s-1)=13648779/\ Sv (m-2) (s-1)=3781318332:=
 ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem umL:Qc (m-3) (s-1)=13545862/\ Sv (m-3) (s-1)=3744212373:=
 ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem Nn {q k:ℕ} (hq:q=1\/q=2) (hk:k<=3):
  AWo (m-3) (s-1) q (At1 q)<=AWo (m-k) (s-1) q (At1 q):=by
 rcases hq with rfl | rfl<;>interval_cases k<;>
  simp only[AWo,u7i.1,u7i.2,u7j.1,u7j.2,ump.1,ump.2,umL.1,umL.2]<;>decide+kernel
private def AN3 (q H:ℕ):ℤ:=
 ArJ wY W s q (H+At1 q)-ArJ wY (W-FKl) (s-1) q (At1 q)
  -(N:ℤ)*(AWo m s q (H+At1 q)-AWo (m-3) (s-1) q (At1 q))
private theorem scalar {q H:ℕ} (hq:q=1\/q=2) (hH:124*q+1<=H):0<AN3 q H:=by
 have start:0<AN3 q (124*q+1):=by
  unfold AN3 FKl
  change 0<ArJ wY W s q (124*q+1+At1 q)-ArJ wY (W-5242874) (s-1) q (At1 q) -(N:ℤ)*(AWo m s q (124*q+1+At1 q)-AWo (m-3) (s-1) q (At1 q))
  simp only[ArJ,AWo,K2.1,K2.2,K3.1,K3.2,unE.1,unE.2,umL.1,umL.2]
  rcases hq with rfl | rfl<;>decide+kernel
 let slope:ℤ:=(udw wY W s:ℤ)-(N:ℤ)*Qc m s
 have slope_nonneg:0<=slope:=by dsimp only[slope];rw[K2.1,unE.1];decide+kernel
 have step:AN3 q H=AN3 q (124*q+1)+slope*((H:ℤ)-(124*q+1:ℕ)):=by
  unfold AN3 slope ArJ AWo
  push_cast
  ring
 rw[step]
 have h:(0:ℤ)<=(H:ℤ)-(124*q+1:ℕ):=sub_nonneg.mpr (by exact_mod_cast hH)
 exact add_pos_of_pos_of_nonneg start (mul_nonneg slope_nonneg h)
private theorem NL {q H WF:ℕ} (hq:q=1\/q=2) (high:124*q+1<=H)
  (wf:FKl<=WF) (k:I->ℕ) (hk:∀ i,k i<=3):
  (∑ i,(AWo (mult m 0 (k i)) s q (H+At1 q) -
   AWo (mult m 0 (k i)-k i) (s-1) q (H+At1 q-H)))<
  ArJ wY W s q (H+At1 q)-ArJ wY (W-WF) (s-1) q (H+At1 q-H):=by
 have ht:H+At1 q-H=At1 q:=by omega
 have hm (i:I):mult m 0 (k i)=m:=by simp[mult]
 simp only[ht,hm]
 have EzP:q*((W-FKl)/(wY-1))<=At1 q+1:=by
  exact (((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W FKl))).trans
   (Nat.mul_le_mul_left q (le_max_left _ _)))).trans (Nat.le_succ _)
 have cf:=IDt (w:=wY) (xWt:=W-WF) (yWt:=W-FKl) (d:=s-1) (q:=q) (T:=At1 q)
  (by decide) (Nat.sub_le_sub_left wf W) EzP
 have cost:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset I))=>
  sub_le_sub_left (Nn hq (hk i)) (AWo m s q (H+At1 q)))
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 simp only[Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul] at cost
 have bound:=scalar hq high
 change 0<_-_-_ at bound
 linarith only[cf,cost,bound]
theorem Jji (k:I->ℕ) (S:Finset I):
  (-5*(N:ℤ)<=0-∑ i∈S,charge (k i))/\(0-∑ i∈S,charge (k i)<=(N:ℤ)):=by
 have low (i:I) (_:i∈S):(-1:ℤ)<=charge (k i):=by unfold charge;omega
 have high (i:I) (_:i∈S):charge (k i)<=(5:ℤ):=by unfold charge;omega
 have a:=Finset.sum_le_sum low
 have b:=Finset.sum_le_sum high
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have count:S.card<=N:=card ▸ Finset.card_le_univ S
 simp only[Finset.sum_const,nsmul_eq_mul] at a b
 omega
private theorem IAH {q:ℕ} (hq:q=1\/q=2):
  max (Daf q:ℚ) (u1T.uhQ q B (Daf q))<=
   if q=1 then 3000000000000000000 else 3000000000000000000:=by
 rcases hq with rfl | rfl<;>decide+kernel
attribute [local irreducible] Polynomial.resultant in
private theorem JrQ {L:Type} [Field L] [CharP L 2]
  (F G:Wa (Polynomial L)) (d q H U D:ℕ)
  (hf:UT q F<=H) (hg:UT q G<=H+D) (hu:H<=U) (j a:ℕ):
  (((resultant F G 1 d).coeff j).coeff a).natDegree<=(d+1)*U+D:=by
 let p:=((resultant F G 1 d).coeff j).coeff a
 change p.natDegree<=_
 by_cases zero:p=0
 .rw[zero,Polynomial.natDegree_zero]
  exact Nat.zero_le _
 have ne:p.coeff p.natDegree≠0:=by
  rw[coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr zero
 have hh:=ubo.uv9 F G q H (H+D) d hf hg a j p.natDegree ne
 simp only[zero_mul,zero_add,one_mul] at hh
 have hb:p.natDegree<=(d+1)*H+D:=by
  rw[Nat.add_mul,one_mul]
  clear * - hh
  omega
 exact hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _)
private theorem Ls {q:ℕ} (hq:q=1\/q=2):
  (if q=1 then (3000000000000000000:ℚ) else 3000000000000000000)<3001000000000000000:=by
 rcases hq with rfl | rfl<;>decide+kernel
attribute [local irreducible] ubx.uhQ Polynomial.resultant in
private theorem Lw {Kc Kl:I->K} {q:ℕ} (Dte:1<=q)
  (f:Model Kc Kl q) (AAq:wYZ q f.F<=1902)
  (μ σ weight B08 Eay:ℕ) (hi:f.WF<=Eay) (hs:1<=σ)
  (wc:q*(weight/(wY-1))<=B08+1) (mc:q*(σ+2*μ)<=B08+1)
  (load:(weight:ℤ)<2*(μ:ℤ)*A)
  (budget:let H:=UT q f.F
   (∑ i,(AWo (mult μ 0 (f.k i)) σ q (H+B08) -
    AWo (mult μ 0 (f.k i)-f.k i) (σ-1) q (H+B08-H)))<
   ArJ wY weight σ q (H+B08)-ArJ wY (weight-f.WF) (σ-1) q (H+B08-H))
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg:∀ z∈S,(P z).natDegree<=wY) (many:∀ z∈S,A<=(Az z).card)
  (agree:∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
  (onF:∀ z∈S,ABm (ZG f.F z) (P z)=0)
  (KG:∀ z∈S,ufs Kc Kl (Az z)):
  let β:=(weight+σ*(Eay-(wY-1)))/wY
  let Kw:=(σ+1)*(1902+q)+B08
  (S.card:ℚ)<=max (Kw:ℚ) (u1T.uhQ q β Kw):=by
 classical
 let H:=UT q f.F
 let T:=H+B08
 have hH:H<=1902+q:=(G1Z q f.F).trans (by rw[f.slope,mul_one];omega)
 have ht:H<=T:=Nat.le_add_right _ _
 have tsub:T-H=B08:=by omega
 have AW3:q*(weight/(wY-1))<=T-H+1:=by rwa [tsub]
 have ELy i:q*(σ+2*mult μ 0 (f.k i))<=T-H+1:=by
  simpa only [tsub,mult,Nat.sub_zero,Nat.mul_zero,Nat.add_zero] using mc
 have IfX:(weight:ℤ)<(2*(μ:ℤ)+3*0)*A-0*(0-(-5*(N:ℤ))):=by simpa only [mul_zero,zero_mul,add_zero,sub_zero] using load
 obtain ⟨G,proper,gW,gT,_,AwS⟩:=M4Q (W:=weight) (s:=σ) (m:=μ) (d:=0) (A:=A)
  (by decide:1<wY) hs ht (Nat.zero_le μ)
  BinaryIRSProfile.domain (Tg Kc Kl q) (ubx.ugF Kc Kl q)
  f.k f.fc f.F f.eq f.fw rfl f.slope f.invariant f.irreducible f.BCh f.ord f.ATb
  AW3 ELy budget 0 (-5*(N:ℤ)) (N:ℤ) IfX
 let R:=resultant f.F G 1 σ
 have original:=uu4 f.F G wY f.WF weight 1 σ f.fw.le gW (by simpa using f.lower)
 have Cc0:Vi R wY<=weight+σ*(f.WF-(wY-1)):=by
  simpa only [R,Nat.one_mul] using original
 have vK:=Cc0.trans
  (Nat.add_le_add_left (Nat.mul_le_mul_left σ (Nat.sub_le_sub_right hi (wY-1))) weight)
 have rb:R.natDegree<=(weight+σ*(Eay-(wY-1)))/wY:=by
  have Img:R.coeff R.natDegree≠0:=by
   rw[coeff_natDegree]
   exact leadingCoeff_ne_zero.mpr proper
  have wr:=ukg R wY R.natDegree Img
  apply (Nat.le_div_iff_mul_le (by decide:0<wY)).mpr
  rw[Nat.mul_comm]
  exact (Nat.le_add_left _ _).trans (wr.trans vK)
 have capR j a:((R.coeff j).coeff a).natDegree<=(σ+1)*(1902+q)+B08:=
  JrQ f.F G σ q H (1902+q) B08 le_rfl gT hH j a
 have van z (hz:z∈S):triEval R z (P z)=0:=by
  obtain ⟨low,upper⟩:=Jji f.k (Az z)
  exact (AwS z (P z) (Az z) (deg z hz) (many z hz)
   (fun i hi=>by simpa only [ubx.udz] using agree z hz i hi)
   (onF z hz) low upper).1
 exact u1T.un4 Kc Kl q Dte R _ _ proper rb capR
  S P Az deg van many agree KG
theorem SLV {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (AAq:wYZ q f.F<=1902)
  (lo:5242874<=f.WF) (hi:f.WF<=5872020) (high:124*q+1<=UT q f.F)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg:∀ z∈S,(P z).natDegree<=wY) (many:∀ z∈S,A<=(Az z).card)
  (agree:∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
  (onF:∀ z∈S,ABm (ZG f.F z) (P z)=0)
  (KG:∀ z∈S,ufs Kc Kl (Az z)):
  S.card<3001000000000000000:=by
 have Dte:1<= q:=by clear * - hq;omega
 have hk i:=BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have budget:=NL hq high lo f.k hk
 have wc:q*(W/(wY-1))<=At1 q+1:=
  (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
 have mc:q*(s+2*m)<=At1 q+1:=
  (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
 apply (Nat.cast_lt (α:=ℚ)).mp
 refine lt_of_le_of_lt ?_ (Ls hq)
 refine le_trans ?_ (IAH hq)
 exact Lw Dte f AAq m s W (At1 q) FKj hi (by decide) wc mc
  (by decide+kernel) budget S P Az deg many agree onF KG
def A5Z (AUl AQi q H:ℕ):ℤ:=
 ArJ wY W s q (H+At1 q)-ArJ wY (W-AQi) (s-1) q (At1 q)-
  ((N:ℤ)-(AUl:ℤ))*(AWo m s q (H+At1 q)-AWo (m-2) (s-1) q (At1 q))-
  (AUl:ℤ)*(AWo m s q (H+At1 q)-AWo (m-3) (s-1) q (At1 q))
private def umX (q:ℕ):ℤ:=if q=1 then 49963237 else 99823138
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200
private theorem Jrz {q H:ℕ} (AUl AQi h₀:ℕ) (AE9:ℤ) (start:0<A5Z AUl AQi q ((h₀*q+1))+(AE9:ℤ)*umX q)
  (hq:q=1\/q=2) (high:(h₀*q+1)<=H):
  0<A5Z AUl AQi q H+(AE9:ℤ)*umX q:=by
 let slope:ℤ:=(udw wY W s:ℤ)-(N:ℤ)*Qc m s
 have nonnegative:0<=slope:=by dsimp only[slope];rw[K2.1,unE.1];decide+kernel
 have Ih0:A5Z AUl AQi q H+(AE9:ℤ)*umX q=A5Z AUl AQi q ((h₀*q+1))+(AE9:ℤ)*umX q+slope*((H:ℤ)-((h₀*q+1):ℕ)):=by
  unfold A5Z slope ArJ AWo
  push_cast
  ring
 rw[Ih0]
 exact add_pos_of_pos_of_nonneg start
  (mul_nonneg nonnegative (sub_nonneg.mpr (by exact_mod_cast high)))
private theorem Joi {q j:ℕ} (hq:q=1\/q=2) (hj:j<=3):
  AWo (m-2) (s-1) q (At1 q)-AWo (m-j) (s-1) q (At1 q)<=
   (if j=3 then umX q else 0)
   -(if j=0 then 2*umX q else 0)-(if j=1 then umX q else 0):=by
 rcases hq with rfl|rfl<;>interval_cases j<;>
  simp only[AWo,u7i.1,u7i.2,u7j.1,u7j.2,ump.1,ump.2,umL.1,umL.2]<;>decide+kernel
private theorem uw2 {q H WF:ℕ} (AE9:ℤ) (AQi:ℕ)
  (start:0<A5Z 0 AQi q (40*q+1)+(AE9:ℤ)*umX q)
  (hq:q=1\/q=2) (high:40*q+1<=H) (wf:AQi<=WF) (k:I->ℕ) (hk:∀ i,k i<=3)
  (short:AE9+((Finset.univ.filter fun i=>k i=3).card:ℤ)<=
   2*((Finset.univ.filter fun i=>k i=0).card:ℤ)+(Finset.univ.filter fun i=>k i=1).card):
  (∑ i,(AWo (mult m 0 (k i)) s q (H+At1 q)-
   AWo (mult m 0 (k i)-k i) (s-1) q (H+At1 q-H)))<
   ArJ wY W s q (H+At1 q)-ArJ wY (W-WF) (s-1) q (H+At1 q-H):=by
 have ht:H+At1 q-H=At1 q:=by omega
 have mi (i:I):mult m 0 (k i)=m:=by simp[mult]
 simp only[ht,mi]
 let a:=AWo m s q (H+At1 q)-AWo (m-2) (s-1) q (At1 q)
 let c:=umX q
 have cp:0<=c:=by rcases hq with rfl|rfl<;>decide+kernel
 have site (i:I):
   AWo m s q (H+At1 q)-AWo (m-k i) (s-1) q (At1 q)<=
    a+(if k i=3 then c else 0)-(if k i=0 then 2*c else 0)-(if k i=1 then c else 0):=by
  have hh:=Joi hq (hk i)
  dsimp only[a,c]
  linarith only[hh]
 have total:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i (_:i∈(Finset.univ:Finset I))=>site i)
 conv_rhs at total=>
  rw[Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
   <-Finset.sum_filter,<-Finset.sum_filter,<-Finset.sum_filter]
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card] at total
 have JgP:=mul_le_mul_of_nonneg_right short cp
 have bound:(∑ i:I,(AWo m s q (H+At1 q)-AWo (m-k i) (s-1) q (At1 q)))<=
   (N:ℤ)*a-(AE9:ℤ)*c:=by
  linarith only[total,JgP]
 have EzP:q*((W-AQi)/(wY-1))<=At1 q+1:=
  ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W AQi))).trans
   (Nat.mul_le_mul_left q (le_max_left _ _))).trans (Nat.le_succ _)
 have CxA:=IDt (w:=wY) (xWt:=W-WF) (yWt:=W-AQi) (d:=s-1) (q:=q) (T:=At1 q)
  (by decide) (Nat.sub_le_sub_left wf W) EzP
 have AN3:=Jrz 0 AQi 40 AE9 start hq high
 unfold A5Z at AN3
 dsimp only[a,c] at bound
 push_cast at AN3
 linarith only[bound,CxA,AN3]
private theorem Mr {q:ℕ} (hq:q=1∨q=2):
  0<A5Z 0 5242874 q (40*q+1)+(115735:ℤ)*umX q:=by
 simp only[A5Z,ArJ,AWo,K2.1,K2.2,K3.1,K3.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide+kernel
private theorem Mx {q:ℕ} (hq:q=1∨q=2):
  0<A5Z 0 5247085 q (40*q+1)+(113294:ℤ)*umX q:=by
 simp only[A5Z,ArJ,AWo,K2.1,K2.2,LI.1,LI.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide+kernel
private theorem N0 {q:ℕ} (hq:q=1∨q=2):
  0<A5Z 0 5251967 q (40*q+1)+(110464:ℤ)*umX q:=by
 simp only[A5Z,ArJ,AWo,K2.1,K2.2,LL.1,LL.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide+kernel
private theorem N1 {q:ℕ} (hq:q=1∨q=2):
  0<A5Z 0 5257627 q (40*q+1)+(107184:ℤ)*umX q:=by
 simp only[A5Z,ArJ,AWo,K2.1,K2.2,LP.1,LP.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide+kernel
private theorem N2 {q:ℕ} (hq:q=1∨q=2):
  0<A5Z 0 5264187 q (40*q+1)+(103382:ℤ)*umX q:=by
 simp only[A5Z,ArJ,AWo,K2.1,K2.2,LR.1,LR.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide+kernel
private theorem N4 {q:ℕ} (hq:q=1∨q=2):
  0<A5Z 0 5271791 q (40*q+1)+(98974:ℤ)*umX q:=by
 simp only[A5Z,ArJ,AWo,K2.1,K2.2,Lg.1,Lg.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide+kernel
private theorem N5 {q:ℕ} (hq:q=1∨q=2):
  0<A5Z 0 5280607 q (40*q+1)+(93864:ℤ)*umX q:=by
 simp only[A5Z,ArJ,AWo,K2.1,K2.2,Ln.1,Ln.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide+kernel
private theorem N6 {q:ℕ} (hq:q=1∨q=2):
  0<A5Z 0 5290827 q (40*q+1)+(87941:ℤ)*umX q:=by
 simp only[A5Z,ArJ,AWo,K2.1,K2.2,Lo.1,Lo.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide+kernel
private theorem N7 {q:ℕ} (hq:q=1∨q=2):
  0<A5Z 0 5302673 q (40*q+1)+(81075:ℤ)*umX q:=by
 simp only[A5Z,ArJ,AWo,K2.1,K2.2,Lq.1,Lq.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide+kernel
private theorem N8 {q:ℕ} (hq:q=1∨q=2):
  0<A5Z 0 5316405 q (40*q+1)+(73116:ℤ)*umX q:=by
 simp only[A5Z,ArJ,AWo,K2.1,K2.2,K4.1,K4.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide+kernel
private theorem M5 {q:ℕ} (hq:q=1∨q=2):
  0<A5Z 0 5332323 q (40*q+1)+(63890:ℤ)*umX q:=by
 simp only[A5Z,ArJ,AWo,K2.1,K2.2,K5.1,K5.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide+kernel
private theorem M8 {q:ℕ} (hq:q=1∨q=2):
  0<A5Z 0 5350775 q (40*q+1)+(53195:ℤ)*umX q:=by
 simp only[A5Z,ArJ,AWo,K2.1,K2.2,K6.1,K6.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide+kernel
private theorem M9 {q:ℕ} (hq:q=1∨q=2):
  0<A5Z 0 5372165 q (40*q+1)+(40797:ℤ)*umX q:=by
 simp only[A5Z,ArJ,AWo,K2.1,K2.2,K7.1,K7.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide+kernel
private theorem MM {q:ℕ} (hq:q=1∨q=2):
  0<A5Z 0 5396961 q (40*q+1)+(26425:ℤ)*umX q:=by
 simp only[A5Z,ArJ,AWo,K2.1,K2.2,K8.1,K8.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide+kernel
private theorem MN {q:ℕ} (hq:q=1∨q=2):
  0<A5Z 0 5425705 q (40*q+1)+(9765:ℤ)*umX q:=by
 simp only[A5Z,ArJ,AWo,K2.1,K2.2,K9.1,K9.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide+kernel
private theorem MP {q:ℕ} (hq:q=1∨q=2):
  0<A5Z 0 5459025 q (40*q+1)+(-9548:ℤ)*umX q:=by
 simp only[A5Z,ArJ,AWo,K2.1,K2.2,Kj.1,Kj.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide+kernel
private theorem MT {q:ℕ} (hq:q=1∨q=2):
  0<A5Z 0 5497651 q (40*q+1)+(-31935:ℤ)*umX q:=by
 simp only[A5Z,ArJ,AWo,K2.1,K2.2,L5.1,L5.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide+kernel
private theorem MZ {q:ℕ} (hq:q=1∨q=2):
  0<A5Z 0 5542425 q (40*q+1)+(-57887:ℤ)*umX q:=by
 simp only[A5Z,ArJ,AWo,K2.1,K2.2,L6.1,L6.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide+kernel
private theorem Mc {q:ℕ} (hq:q=1∨q=2):
  0<A5Z 0 5594329 q (40*q+1)+(-87970:ℤ)*umX q:=by
 simp only[A5Z,ArJ,AWo,K2.1,K2.2,L7.1,L7.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide+kernel
private theorem Md {q:ℕ} (hq:q=1∨q=2):
  0<A5Z 0 5654495 q (40*q+1)+(-122843:ℤ)*umX q:=by
 simp only[A5Z,ArJ,AWo,K2.1,K2.2,L8.1,L8.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide+kernel
private theorem Mo {q:ℕ} (hq:q=1∨q=2):
  0<A5Z 0 5724241 q (40*q+1)+(-163268:ℤ)*umX q:=by
 simp only[A5Z,ArJ,AWo,K2.1,K2.2,L9.1,L9.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide+kernel
private theorem Mp {q:ℕ} (hq:q=1∨q=2):
  0<A5Z 0 5805091 q (40*q+1)+(-210129:ℤ)*umX q:=by
 simp only[A5Z,ArJ,AWo,K2.1,K2.2,LC.1,LC.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide+kernel
theorem SLW {Kc Kl:I->K} {q:ℕ}
  (hq:q=1\/q=2)
  (f:Model Kc Kl q) (AAq:wYZ q f.F<=1902)
  (lo:5242874<=f.WF) (hi:f.WF<=5872020) (high:(40*q+1)<=UT q f.F)
  (short:235680+2*(Finset.univ.filter fun i=>f.k i=3).card<=f.WF-5242874+4*(Finset.univ.filter fun i=>f.k i=0).card+
   2*(Finset.univ.filter fun i=>f.k i=1).card)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg:∀ z∈S,(P z).natDegree<=wY) (many:∀ z∈S,A<=(Az z).card)
  (agree:∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
  (onF:∀ z∈S,ABm (ZG f.F z) (P z)=0)
  (KG:∀ z∈S,ufs Kc Kl (Az z)):
  S.card<3001000000000000000:=by
 have Dte:1<=q:=by omega
 have hk i:=BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have budget:
  (∑ i,(AWo (mult m 0 (f.k i)) s q (UT q f.F+At1 q)-
   AWo (mult m 0 (f.k i)-f.k i) (s-1) q (UT q f.F+At1 q-UT q f.F)))<
   ArJ wY W s q (UT q f.F+At1 q)-ArJ wY (W-f.WF) (s-1) q (UT q f.F+At1 q-UT q f.F):=by
  by_cases h0:f.WF<5247085
  ·exact uw2 (115735) 5242874 (Mr hq) hq high (by omega) f.k hk (by omega)
  by_cases h1:f.WF<5251967
  ·exact uw2 (113294) 5247085 (Mx hq) hq high (by omega) f.k hk (by omega)
  by_cases h2:f.WF<5257627
  ·exact uw2 (110464) 5251967 (N0 hq) hq high (by omega) f.k hk (by omega)
  by_cases h3:f.WF<5264187
  ·exact uw2 (107184) 5257627 (N1 hq) hq high (by omega) f.k hk (by omega)
  by_cases h4:f.WF<5271791
  ·exact uw2 (103382) 5264187 (N2 hq) hq high (by omega) f.k hk (by omega)
  by_cases h5:f.WF<5280607
  ·exact uw2 (98974) 5271791 (N4 hq) hq high (by omega) f.k hk (by omega)
  by_cases h6:f.WF<5290827
  ·exact uw2 (93864) 5280607 (N5 hq) hq high (by omega) f.k hk (by omega)
  by_cases h7:f.WF<5302673
  ·exact uw2 (87941) 5290827 (N6 hq) hq high (by omega) f.k hk (by omega)
  by_cases h8:f.WF<5316405
  ·exact uw2 (81075) 5302673 (N7 hq) hq high (by omega) f.k hk (by omega)
  by_cases h9:f.WF<5332323
  ·exact uw2 (73116) 5316405 (N8 hq) hq high (by omega) f.k hk (by omega)
  by_cases TD:f.WF<5350775
  ·exact uw2 (63890) 5332323 (M5 hq) hq high (by omega) f.k hk (by omega)
  by_cases Qr:f.WF<5372165
  ·exact uw2 (53195) 5350775 (M8 hq) hq high (by omega) f.k hk (by omega)
  by_cases UJ:f.WF<5396961
  ·exact uw2 (40797) 5372165 (M9 hq) hq high (by omega) f.k hk (by omega)
  by_cases yR:f.WF<5425705
  ·exact uw2 (26425) 5396961 (MM hq) hq high (by omega) f.k hk (by omega)
  by_cases Zl:f.WF<5459025
  ·exact uw2 (9765) 5425705 (MN hq) hq high (by omega) f.k hk (by omega)
  by_cases vX:f.WF<5497651
  ·exact uw2 (-9548) 5459025 (MP hq) hq high (by omega) f.k hk (by omega)
  by_cases YF:f.WF<5542425
  ·exact uw2 (-31935) 5497651 (MT hq) hq high (by omega) f.k hk (by omega)
  by_cases Vd:f.WF<5594329
  ·exact uw2 (-57887) 5542425 (MZ hq) hq high (by omega) f.k hk (by omega)
  by_cases Qe:f.WF<5654495
  ·exact uw2 (-87970) 5594329 (Mc hq) hq high (by omega) f.k hk (by omega)
  by_cases Wr:f.WF<5724241
  ·exact uw2 (-122843) 5654495 (Md hq) hq high (by omega) f.k hk (by omega)
  by_cases W3:f.WF<5805091
  ·exact uw2 (-163268) 5724241 (Mo hq) hq high (by omega) f.k hk (by omega)
  exact uw2 (-210129) 5805091 (Mp hq) hq high (by omega) f.k hk (by omega)
 have wc:q*(W/(wY-1))<=At1 q+1:=
  (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
 have mc:q*(s+2*m)<=At1 q+1:=
  (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
 apply (Nat.cast_lt (α:=ℚ)).mp
 refine lt_of_le_of_lt ?_ (Ls hq)
 refine le_trans ?_ (IAH hq)
 exact Lw Dte f AAq m s W (At1 q) FKj hi (by decide) wc mc
  (by decide+kernel) budget S P Az deg many agree onF KG
