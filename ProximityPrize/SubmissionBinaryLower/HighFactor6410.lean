import ProximityPrize.SubmissionBinaryLower.HasseEliminantRoot6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
namespace u1T
abbrev A:ℕ:=ubx.A
abbrev uhQ:=ubx.uhQ
abbrev un4:= @ubx.un4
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
open ubx (ufs linePow)
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 3000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private abbrev m:ℕ:=507
private abbrev s:ℕ:=360
private abbrev W:ℕ:=2*m*A-1
private abbrev minWF:ℕ:=5*wY-1
private abbrev maxWF:ℕ:=5872020
private abbrev delay (q:ℕ):ℕ:=q*max (W/(wY-1)) (s+2*m)
private abbrev B:ℕ:=(W+s*(maxWF-(wY-1)))/wY
private abbrev seedCap (q:ℕ):ℕ:=(s+1)*(1902+q)+delay q
theorem uAXM {w xWt yWt d q T:ℕ} (hw:1< w) (hXY:xWt<=yWt)
  (cap:q*(yWt/(w-1))<=T+1):
  sourceSize w xWt d q T<=sourceSize w yWt d q T:=by
 have capX:=(Nat.mul_le_mul_left q (Nat.div_le_div_right hXY)).trans cap
 rw[<-u25 w xWt d q T hw capX,<-u25 w yWt d q T hw cap]
 apply Int.ofNat_le.mpr
 let lift (e:KerDIdx w xWt d):KerDIdx w yWt d:=by
  refine⟨e.1,?_⟩
  rcases e with ⟨⟨a,b,c,f⟩,he⟩
  have h:=(uew w xWt d (by omega) a b c f).mp he
  exact(uew w yWt d (by omega) a b c f).mpr ⟨h.1,h.2.1,h.2.2.trans hXY⟩
 let incl (e:Slots w xWt d q T):Slots w yWt d q T:=⟨lift e.1,e.2⟩
 apply Fintype.card_le_of_injective incl
 rintro⟨e,i⟩ ⟨f,j⟩ h
 have ef:e=f:=Subtype.ext (congrArg (fun z:Slots w yWt d q T=>z.1.val) h)
 subst f
 exact congrArg (Sigma.mk e) (Fin.ext (congrArg (fun z:Slots w yWt d q T=>z.2.val) h))
open ueS
set_option maxRecDepth 8000
private theorem globalCost69_0:udw wY W s=148345586343123/\gMoment wY W s=86626886437059444:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_1:udw wY (W-5242874) (s-1)=146871349400020/\gMoment wY (W-5242874) (s-1)=85475555406409380:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_2:udw wY (W-5250068) (s-1)=146869741080604/\gMoment wY (W-5250068) (s-1)=85474274709853824:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_3:udw wY (W-5258422) (s-1)=146867873426948/\gMoment wY (W-5258422) (s-1)=85472787506764428:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_4:udw wY (W-5268124) (s-1)=146865704409020/\gMoment wY (W-5268124) (s-1)=85471060328840880:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_5:udw wY (W-5279392) (s-1)=146863185289868/\gMoment wY (W-5279392) (s-1)=85469054367096648:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_6:udw wY (W-5292480) (s-1)=146860259284236/\gMoment wY (W-5292480) (s-1)=85466724403721736:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_7:udw wY (W-5307680) (s-1)=146856861111436/\gMoment wY (W-5307680) (s-1)=85464018456036936:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_8:udw wY (W-5325332) (s-1)=146852914759708/\gMoment wY (W-5325332) (s-1)=85460875996265088:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_9:udw wY (W-5345834) (s-1)=146848331250580/\gMoment wY (W-5345834) (s-1)=85457226171302340:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_10:udw wY (W-5369644) (s-1)=146843008191740/\gMoment wY (W-5369644) (s-1)=85452987446672400:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_11:udw wY (W-5397298) (s-1)=146836825752884/\gMoment wY (W-5397298) (s-1)=85448064402114804:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_12:udw wY (W-5429416) (s-1)=146829645324332/\gMoment wY (W-5429416) (s-1)=85442346663447672:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_13:udw wY (W-5466716) (s-1)=146821306387132/\gMoment wY (W-5466716) (s-1)=85435706410247472:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_14:udw wY (W-5510036) (s-1)=146811621594652/\gMoment wY (W-5510036) (s-1)=85427994459345792:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_15:udw wY (W-5560348) (s-1)=146800373642684/\gMoment wY (W-5560348) (s-1)=85419037772509104:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_16:udw wY (W-5618780) (s-1)=146787310351036/\gMoment wY (W-5618780) (s-1)=85408635539935536:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_17:udw wY (W-5686644) (s-1)=146772138403740/\gMoment wY (W-5686644) (s-1)=85396554195614400:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_18:udw wY (W-5765460) (s-1)=146754517983516/\gMoment wY (W-5765460) (s-1)=85382523144777216:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_19:udw wY (W-5856998) (s-1)=146734053382084/\gMoment wY (W-5856998) (s-1)=85366227286937004:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem unE:rankKerD m s=67680018/\localMoment m s=32049933242:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem u7i:rankKerD (m-0) (s-1)=67540362/\localMoment (m-0) (s-1)=31955157178:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem u7j:rankKerD (m-1) (s-1)=67240449/\localMoment (m-1) (s-1)=31770638860:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ump:rankKerD (m-2) (s-1)=66941255/\localMoment (m-2) (s-1)=31586848170:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umL:rankKerD (m-3) (s-1)=66642780/\localMoment (m-3) (s-1)=31403783670:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uCTZ {q k:ℕ} (hq:q=1\/q=2) (hk:k<=3):
  localSize (m-3) (s-1) q (delay q)<=localSize (m-k) (s-1) q (delay q):=by
 rcases hq with rfl | rfl<;>interval_cases k<;>
  simp only[localSize,u7i.1,u7i.2,u7j.1,u7j.2,ump.1,ump.2,umL.1,umL.2]<;>decide +kernel
private def surplus (q H:ℕ):ℤ:=
 sourceSize wY W s q (H+delay q)-sourceSize wY (W-minWF) (s-1) q (delay q)
  - (N:ℤ)*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q))
private theorem scalar {q H:ℕ} (hq:q=1\/q=2) (hH:124*q+1<=H):0< surplus q H:=by
 have start:0< surplus q (124*q+1):=by
  unfold surplus minWF
  change 0<sourceSize wY W s q (124*q+1+delay q)-sourceSize wY (W-5242874) (s-1) q (delay q)-(N:ℤ)*(localSize m s q (124*q+1+delay q)-localSize (m-3) (s-1) q (delay q))
  simp only[sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_1.1,globalCost69_1.2,unE.1,unE.2,umL.1,umL.2]
  rcases hq with rfl | rfl<;>decide +kernel
 let slope:ℤ:=(udw wY W s:ℤ)-(N:ℤ)*rankKerD m s
 have slope_nonneg:0<=slope:=by dsimp only[slope];rw[globalCost69_0.1,unE.1];decide +kernel
 have step:surplus q H=surplus q (124*q+1)+slope*((H:ℤ)-(124*q+1:ℕ)):=by
  unfold surplus slope sourceSize localSize
  push_cast
  ring
 rw[step]
 have h:(0:ℤ)<=(H:ℤ)-(124*q+1:ℕ):=sub_nonneg.mpr (by exact_mod_cast hH)
 exact add_pos_of_pos_of_nonneg start (mul_nonneg slope_nonneg h)
private theorem uCPU {q H WF:ℕ} (hq:q=1\/q=2) (high:124*q+1<=H)
  (wf:minWF<=WF) (k:I→ℕ) (hk: ∀ i,k i<=3):
  (∑ i,(localSize (mult m 0 (k i)) s q (H+delay q) -
   localSize (mult m 0 (k i)-k i) (s-1) q (H+delay q-H))) <
  sourceSize wY W s q (H+delay q)-sourceSize wY (W-WF) (s-1) q (H+delay q-H):=by
 have ht:H+delay q-H=delay q:=by omega
 have hm (i:I):mult m 0 (k i)=m:=by simp[mult]
 simp only[ht,hm]
 have fcap:q*((W-minWF)/(wY-1))<=delay q+1:=by
  exact(((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W minWF))).trans
   (Nat.mul_le_mul_left q (le_max_left _ _)))).trans (Nat.le_succ _)
 have cf:=uAXM (w:=wY) (xWt:=W-WF) (yWt:=W-minWF) (d:=s-1) (q:=q) (T:=delay q)
  (by decide) (Nat.sub_le_sub_left wf W) fcap
 have cost:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset I))=>
  sub_le_sub_left (uCTZ hq (hk i)) (localSize m s q (H+delay q)))
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 simp only[Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul] at cost
 have bound:=scalar hq high
 change 0<_-_-_ at bound
 linarith only[cf,cost,bound]
theorem uAaa (k:I→ℕ) (S:Finset I):
  (-5*(N:ℤ)<=0-∑ i∈S,charge (k i))/\(0-∑ i∈S,charge (k i)<=(N:ℤ)):=by
 have low (i:I) (_:i∈S):(-1:ℤ)<=charge (k i):=by unfold charge;omega
 have high (i:I) (_:i∈S):charge (k i)<=(5:ℤ):=by unfold charge;omega
 have a:=Finset.sum_le_sum low
 have b:=Finset.sum_le_sum high
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have count:S.card<=N:=card ▸ Finset.card_le_univ S
 simp only[Finset.sum_const,nsmul_eq_mul] at a b
 omega
private theorem uARk {q:ℕ} (hq:q=1\/q=2):
  max (seedCap q:ℚ) (u1T.uhQ q B (seedCap q)) <=
   if q=1 then 3000000000000000000 else 3000000000000000000:=by
 rcases hq with rfl | rfl<;>decide +kernel
attribute [local irreducible] Polynomial.resultant in
private theorem uAlJ {L:Type} [Field L] [CharP L 2]
  (F G:ContactPoly (Polynomial L)) (d q H U D:ℕ)
  (hf:mixed q F<=H) (hg:mixed q G<=H+D) (hu:H<=U) (j a:ℕ):
  (((resultant F G 1 d).coeff j).coeff a).natDegree<=(d+1)*U+D:=by
 let p:=((resultant F G 1 d).coeff j).coeff a
 change p.natDegree<=_
 by_cases zero:p=0
 ·rw[zero,Polynomial.natDegree_zero]
  exact Nat.zero_le _
 have ne:p.coeff p.natDegree≠0:=by
  rw[coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr zero
 have hh:=ubo.uv9 F G q H (H+D) d hf hg a j p.natDegree ne
 simp only[zero_mul,zero_add,one_mul] at hh
 have hb:p.natDegree<=(d+1)*H+D:=by
  rw[Nat.add_mul,one_mul]
  clear*-hh
  omega
 exact hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _)
private theorem uApG {q:ℕ} (hq:q=1\/q=2):
  (if q=1 then (3000000000000000000:ℚ) else 3000000000000000000)<3001000000000000000:=by
 rcases hq with rfl | rfl<;>decide +kernel
attribute [local irreducible] ubx.uhQ Polynomial.resultant in
private theorem uApH {u₀ u₁:I->K} {q:ℕ} (qpos:1<=q)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F<=1902)
  (μ σ weight delayCap wfCap:ℕ) (hi:f.WF<=wfCap) (hs:1<=σ)
  (wc:q*(weight/(wY-1))<=delayCap+1) (mc:q*(σ+2*μ)<=delayCap+1)
  (load:(weight:ℤ)<2*(μ:ℤ)*A)
  (budget:let H:=mixed q f.F
   (∑ i,(localSize (mult μ 0 (f.k i)) σ q (H+delayCap) -
    localSize (mult μ 0 (f.k i)-f.k i) (σ-1) q (H+delayCap-H))) <
   sourceSize wY weight σ q (H+delayCap)-sourceSize wY (weight-f.WF) (σ-1) q (H+delayCap-H))
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY) (many: ∀ z∈S,A<=(Az z).card)
  (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (onF: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  let β:=(weight+σ*(wfCap-(wY-1)))/wY
  let cap:=(σ+1)*(1902+q)+delayCap
  (S.card:ℚ)<=max (cap:ℚ) (u1T.uhQ q β cap):=by
 classical
 let H:=mixed q f.F
 let T:=H+delayCap
 have hH:H<=1902+q:=(uADo q f.F).trans (by rw[f.slope,mul_one];omega)
 have ht:H<=T:=Nat.le_add_right _ _
 have tsub:T-H=delayCap:=by omega
 have capW:q*(weight/(wY-1))<=T-H+1:=by rwa [tsub]
 have capM i:q*(σ+2*mult μ 0 (f.k i))<=T-H+1:=by
  simpa only [tsub,mult,Nat.sub_zero,Nat.mul_zero,Nat.add_zero] using mc
 have rootLoad:(weight:ℤ)<(2*(μ:ℤ)+3*0)*A-0*(0-(-5*(N:ℤ))):=by simpa only [mul_zero,zero_mul,add_zero,sub_zero] using load
 obtain⟨G,proper,gW,gT,_,each⟩:=uBEs (W:=weight) (s:=σ) (m:=μ) (d:=0) (A:=A)
  (by decide:1< wY) hs ht (Nat.zero_le μ)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) (ubx.ugF u₀ u₁ q)
  f.k f.fc f.F f.eq f.fw rfl f.slope f.invariant f.irreducible f.lifted f.ord f.exactOrd
  capW capM budget 0 (-5*(N:ℤ)) (N:ℤ) rootLoad
 let R:=resultant f.F G 1 σ
 have original:=uu4 f.F G wY f.WF weight 1 σ f.fw.le gW (by simpa using f.lower)
 have within:ubm R wY<=weight+σ*(f.WF-(wY-1)):=by
  simpa only [R,Nat.one_mul] using original
 have room:=within.trans
  (Nat.add_le_add_left (Nat.mul_le_mul_left σ (Nat.sub_le_sub_right hi (wY-1))) weight)
 have rb:R.natDegree<=(weight+σ*(wfCap-(wY-1)))/wY:=by
  have rcoeff:R.coeff R.natDegree≠0:=by
   rw[coeff_natDegree]
   exact leadingCoeff_ne_zero.mpr proper
  have wr:=ukg R wY R.natDegree rcoeff
  apply(Nat.le_div_iff_mul_le (by decide:0< wY)).mpr
  rw[Nat.mul_comm]
  exact(Nat.le_add_left _ _).trans (wr.trans room)
 have capR j a:((R.coeff j).coeff a).natDegree<=(σ+1)*(1902+q)+delayCap:=
  uAlJ f.F G σ q H (1902+q) delayCap le_rfl gT hH j a
 have van z (hz:z∈S):triEval R z (P z)=0:=by
  obtain⟨low,upper⟩:=uAaa f.k (Az z)
  exact(each z (P z) (Az z) (deg z hz) (many z hz)
   (fun i hi=>by simpa only [ubx.udz] using agree z hz i hi)
   (onF z hz) low upper).1
 exact u1T.un4 u₀ u₁ q qpos R _ _ proper rb capR
  S P Az deg van many agree bad
theorem uCNr {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F<=1902)
  (lo:5242874<=f.WF) (hi:f.WF<=5872020) (high:124*q+1<=mixed q f.F)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY) (many: ∀ z∈S,A<=(Az z).card)
  (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (onF: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  S.card<3001000000000000000:=by
 have qpos:1<=q:=by clear*-hq;omega
 have hk i:=BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have budget:=uCPU hq high lo f.k hk
 have wc:q*(W/(wY-1))<=delay q+1:=
  (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
 have mc:q*(s+2*m)<=delay q+1:=
  (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
 apply(Nat.cast_lt (α:=ℚ)).mp
 refine lt_of_le_of_lt ?_ (uApG hq)
 refine le_trans ?_ (uARk hq)
 exact uApH qpos f seed m s W (delay q) maxWF hi (by decide) wc mc
  (by decide +kernel) budget S P Az deg many agree onF bad
def bandSurplus (v₀ w₀ q H:ℕ):ℤ:=
 sourceSize wY W s q (H+delay q)-sourceSize wY (W-w₀) (s-1) q (delay q)-
  ((N:ℤ)-(v₀:ℤ))*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q))-
  (v₀:ℤ)*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q))
private def umX (q:ℕ):ℤ:=if q=1 then 243157800 else 486017125
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200
private theorem uAmH {q H:ℕ} (v₀ w₀ h₀:ℕ) (r₀:ℤ) (start:0<bandSurplus v₀ w₀ q ((h₀*q+1))+(r₀:ℤ)*umX q)
  (hq:q=1\/q=2) (high:(h₀*q+1)<=H):
  0< bandSurplus v₀ w₀ q H+(r₀:ℤ)*umX q:=by
 let slope:ℤ:=(udw wY W s:ℤ)-(N:ℤ)*rankKerD m s
 have nonnegative:0<=slope:=by dsimp only[slope];rw[globalCost69_0.1,unE.1];decide +kernel
 have changeH:bandSurplus v₀ w₀ q H+(r₀:ℤ)*umX q=bandSurplus v₀ w₀ q ((h₀*q+1))+(r₀:ℤ)*umX q+slope*((H:ℤ)-((h₀*q+1):ℕ)):=by
  unfold bandSurplus slope sourceSize localSize
  push_cast
  ring
 rw[changeH]
 exact add_pos_of_pos_of_nonneg start
  (mul_nonneg nonnegative (sub_nonneg.mpr (by exact_mod_cast high)))
private theorem uAh3 {q j:ℕ} (hq:q=1\/q=2) (hj:j<=3):
  localSize (m-2) (s-1) q (delay q)-localSize (m-j) (s-1) q (delay q) <=
   (if j=3 then umX q else 0)
   - (if j=0 then 2*umX q else 0)-(if j=1 then umX q else 0):=by
 rcases hq with rfl|rfl<;>interval_cases j<;>
  simp only[localSize,u7i.1,u7i.2,u7j.1,u7j.2,ump.1,ump.2,umL.1,umL.2]<;>decide +kernel
private theorem uw2 {q H WF:ℕ} (r₀:ℤ) (w₀:ℕ)
  (start:0<bandSurplus 0 w₀ q (40*q+1)+(r₀:ℤ)*umX q)
  (hq:q=1\/q=2) (high:40*q+1<=H) (wf:w₀<=WF) (k:I→ℕ) (hk:∀ i,k i<=3)
  (short:r₀+((Finset.univ.filter fun i=>k i=3).card:ℤ)<=
   2*((Finset.univ.filter fun i=>k i=0).card:ℤ)+(Finset.univ.filter fun i=>k i=1).card):
  (∑ i,(localSize (mult m 0 (k i)) s q (H+delay q)-
   localSize (mult m 0 (k i)-k i) (s-1) q (H+delay q-H)))<
   sourceSize wY W s q (H+delay q)-sourceSize wY (W-WF) (s-1) q (H+delay q-H):=by
 have ht:H+delay q-H=delay q:=by omega
 have mi (i:I):mult m 0 (k i)=m:=by simp[mult]
 simp only[ht,mi]
 let a:=localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)
 let c:=umX q
 have cp:0<=c:=by rcases hq with rfl|rfl<;>decide +kernel
 have site (i:I):
   localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q)<=
    a+(if k i=3 then c else 0)-(if k i=0 then 2*c else 0)-(if k i=1 then c else 0):=by
  have hh:=uAh3 hq (hk i)
  dsimp only[a,c]
  linarith only[hh]
 have total:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i (_:i∈(Finset.univ:Finset I))=>site i)
 conv_rhs at total =>
  rw[Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
   <-Finset.sum_filter,<-Finset.sum_filter,<-Finset.sum_filter]
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card] at total
 have rpay:=mul_le_mul_of_nonneg_right short cp
 have bound:(∑ i:I,(localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q))) <=
   (N:ℤ)*a-(r₀:ℤ)*c:=by
  linarith only[total,rpay]
 have fcap:q*((W-w₀)/(wY-1))<=delay q+1:=
  ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W w₀))).trans
   (Nat.mul_le_mul_left q (le_max_left _ _))).trans (Nat.le_succ _)
 have cofactor:=uAXM (w:=wY) (xWt:=W-WF) (yWt:=W-w₀) (d:=s-1) (q:=q) (T:=delay q)
  (by decide) (Nat.sub_le_sub_left wf W) fcap
 have surplus:=uAmH 0 w₀ 40 r₀ start hq high
 unfold bandSurplus at surplus
 dsimp only[a,c] at bound
 push_cast at surplus
 linarith only[bound,cofactor,surplus]
private theorem band73_0 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5242874 q (40*q+1)+(114005:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_1.1,globalCost69_1.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_1 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5250068 q (40*q+1)+(109828:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_2.1,globalCost69_2.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_2 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5258422 q (40*q+1)+(104977:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_3.1,globalCost69_3.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_3 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5268124 q (40*q+1)+(99343:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_4.1,globalCost69_4.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_4 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5279392 q (40*q+1)+(92799:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_5.1,globalCost69_5.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_5 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5292480 q (40*q+1)+(85199:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_6.1,globalCost69_6.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_6 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5307680 q (40*q+1)+(76373:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_7.1,globalCost69_7.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_7 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5325332 q (40*q+1)+(66122:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_8.1,globalCost69_8.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_8 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5345834 q (40*q+1)+(54217:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_9.1,globalCost69_9.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_9 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5369644 q (40*q+1)+(40390:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_10.1,globalCost69_10.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_10 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5397298 q (40*q+1)+(24331:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_11.1,globalCost69_11.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_11 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5429416 q (40*q+1)+(5681:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_12.1,globalCost69_12.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_12 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5466716 q (40*q+1)+(-15979:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_13.1,globalCost69_13.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_13 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5510036 q (40*q+1)+(-41135:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_14.1,globalCost69_14.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_14 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5560348 q (40*q+1)+(-70351:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_15.1,globalCost69_15.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_15 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5618780 q (40*q+1)+(-104283:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_16.1,globalCost69_16.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_16 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5686644 q (40*q+1)+(-143691:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_17.1,globalCost69_17.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_17 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5765460 q (40*q+1)+(-189460:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_18.1,globalCost69_18.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_18 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5856998 q (40*q+1)+(-242616:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_19.1,globalCost69_19.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
theorem uCNs {u₀ u₁:I->K} {q:ℕ}
  (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F<=1902)
  (lo:5242874<=f.WF) (hi:f.WF<=5872020) (high:(40*q+1)<=mixed q f.F)
  (short:235203+2*(Finset.univ.filter fun i=>f.k i=3).card<=f.WF-5242874+4*(Finset.univ.filter fun i=>f.k i=0).card+
   2*(Finset.univ.filter fun i=>f.k i=1).card)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY) (many: ∀ z∈S,A<=(Az z).card)
  (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (onF: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  S.card<3001000000000000000:=by
 have qpos:1<=q:=by omega
 have hk i:=BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have budget :
  (∑ i,(localSize (mult m 0 (f.k i)) s q (mixed q f.F+delay q)-
   localSize (mult m 0 (f.k i)-f.k i) (s-1) q (mixed q f.F+delay q-mixed q f.F)))<
   sourceSize wY W s q (mixed q f.F+delay q)-sourceSize wY (W-f.WF) (s-1) q (mixed q f.F+delay q-mixed q f.F):=by
  by_cases h0:f.WF<5250068
  ·exact uw2 (114005) 5242874 (band73_0 hq) hq high (by omega) f.k hk (by omega)
  by_cases h1:f.WF<5258422
  ·exact uw2 (109828) 5250068 (band73_1 hq) hq high (by omega) f.k hk (by omega)
  by_cases h2:f.WF<5268124
  ·exact uw2 (104977) 5258422 (band73_2 hq) hq high (by omega) f.k hk (by omega)
  by_cases h3:f.WF<5279392
  ·exact uw2 (99343) 5268124 (band73_3 hq) hq high (by omega) f.k hk (by omega)
  by_cases h4:f.WF<5292480
  ·exact uw2 (92799) 5279392 (band73_4 hq) hq high (by omega) f.k hk (by omega)
  by_cases h5:f.WF<5307680
  ·exact uw2 (85199) 5292480 (band73_5 hq) hq high (by omega) f.k hk (by omega)
  by_cases h6:f.WF<5325332
  ·exact uw2 (76373) 5307680 (band73_6 hq) hq high (by omega) f.k hk (by omega)
  by_cases h7:f.WF<5345834
  ·exact uw2 (66122) 5325332 (band73_7 hq) hq high (by omega) f.k hk (by omega)
  by_cases h8:f.WF<5369644
  ·exact uw2 (54217) 5345834 (band73_8 hq) hq high (by omega) f.k hk (by omega)
  by_cases h9:f.WF<5397298
  ·exact uw2 (40390) 5369644 (band73_9 hq) hq high (by omega) f.k hk (by omega)
  by_cases h10:f.WF<5429416
  ·exact uw2 (24331) 5397298 (band73_10 hq) hq high (by omega) f.k hk (by omega)
  by_cases h11:f.WF<5466716
  ·exact uw2 (5681) 5429416 (band73_11 hq) hq high (by omega) f.k hk (by omega)
  by_cases h12:f.WF<5510036
  ·exact uw2 (-15979) 5466716 (band73_12 hq) hq high (by omega) f.k hk (by omega)
  by_cases h13:f.WF<5560348
  ·exact uw2 (-41135) 5510036 (band73_13 hq) hq high (by omega) f.k hk (by omega)
  by_cases h14:f.WF<5618780
  ·exact uw2 (-70351) 5560348 (band73_14 hq) hq high (by omega) f.k hk (by omega)
  by_cases h15:f.WF<5686644
  ·exact uw2 (-104283) 5618780 (band73_15 hq) hq high (by omega) f.k hk (by omega)
  by_cases h16:f.WF<5765460
  ·exact uw2 (-143691) 5686644 (band73_16 hq) hq high (by omega) f.k hk (by omega)
  by_cases h17:f.WF<5856998
  ·exact uw2 (-189460) 5765460 (band73_17 hq) hq high (by omega) f.k hk (by omega)
  exact uw2 (-242616) 5856998 (band73_18 hq) hq high (by omega) f.k hk (by omega)
 have wc:q*(W/(wY-1))<=delay q+1:=
  (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
 have mc:q*(s+2*m)<=delay q+1:=
  (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
 apply(Nat.cast_lt (α:=ℚ)).mp
 refine lt_of_le_of_lt ?_ (uApG hq)
 refine le_trans ?_ (uARk hq)
 exact uApH qpos f seed m s W (delay q) maxWF hi (by decide) wc mc
  (by decide +kernel) budget S P Az deg many agree onF bad
