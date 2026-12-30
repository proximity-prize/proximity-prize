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
open ubx (ufs linePow)
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 3000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private abbrev m:ℕ:=300
private abbrev s:ℕ:=210
private abbrev W:ℕ:=2*m*A-1
private abbrev minWF:ℕ:=5*wY-1
private abbrev maxWF:ℕ:=5872020
private abbrev delay (q:ℕ):ℕ:=q*max (W/(wY-1)) (s+2*m)
private abbrev B:ℕ:=(W+s*(maxWF-(wY-1)))/wY
private abbrev seedCap (q:ℕ):ℕ:=(s+1)*(1902+q)+delay q
lemma uAXM {w xWt yWt d q T:ℕ}(k:1< w)(g:xWt<= yWt)(cap:q*(yWt/(w-1))<= T+1):
  sourceSize w xWt d q T<=sourceSize w yWt d q T:=by
 have l:=(Nat.mul_le_mul_left q (Nat.div_le_div_right g)).trans cap;rw[<-u25 w xWt d q T k l,<-u25 w yWt d q T k cap];apply Int.ofNat_le.mpr
 let n (e:KerDIdx w xWt d):KerDIdx w yWt d:=by
  refine ⟨e.1,?_⟩;rcases e with ⟨⟨a,b,c,f⟩,he⟩;have h:=(uew w xWt d (by omega) a b c f).mp he
  exact (uew w yWt d (by omega) a b c f).mpr ⟨h.1,h.2.1,h.2.2.trans g⟩
 let m (e:Slots w xWt d q T):Slots w yWt d q T:=⟨n e.1,e.2⟩;apply Fintype.card_le_of_injective m;rintro ⟨e,i⟩ ⟨f,j⟩ h;have ef:e=f:=Subtype.ext (congrArg (fun z:Slots w yWt d q T=> z.1.val) h)
 subst f;exact congrArg (Sigma.mk e) (Fin.ext (congrArg (fun z:Slots w yWt d q T=> z.2.val) h))
open ueS
set_option maxRecDepth 8000
private lemma globalCost69_0:udw wY W s=30478443116285 ∧ gMoment wY W s=0x254ee035dc8f50:=by rw[fmE_eq,fmG_eq];decide +kernel
private lemma globalCost69_1:udw wY (W-5242874) (s-1)=29966733779990 ∧ gMoment wY (W-5242874) (s-1)=0x2478a25e6ec344:=by rw[fmE_eq,fmG_eq];decide +kernel
private lemma globalCost69_2:udw wY (W-5247085) (s-1)=29966409238430 ∧ gMoment wY (W-5247085) (s-1)=0x24787eeb4dc7d4:=by rw[fmE_eq,fmG_eq];decide +kernel
private lemma globalCost69_3:udw wY (W-5251967) (s-1)=29966032982690 ∧ gMoment wY (W-5251967) (s-1)=0x247855d218ac30:=by rw[fmE_eq,fmG_eq];decide +kernel
private lemma globalCost69_4:udw wY (W-5257627) (s-1)=29965596766490 ∧ gMoment wY (W-5257627) (s-1)=0x2478262c383af8:=by rw[fmE_eq,fmG_eq];decide +kernel
private lemma globalCost69_5:udw wY (W-5264187) (s-1)=29965091187290 ∧ gMoment wY (W-5264187) (s-1)=0x2477eef2c04fb8:=by rw[fmE_eq,fmG_eq];decide +kernel
private lemma globalCost69_6:udw wY (W-5271791) (s-1)=29964505147010 ∧ gMoment wY (W-5271791) (s-1)=0x2477aeef5b3d50:=by rw[fmE_eq,fmG_eq];decide +kernel
private lemma globalCost69_7:udw wY (W-5280607) (s-1)=29963825697890 ∧ gMoment wY (W-5280607) (s-1)=0x247764b7fa6470:=by rw[fmE_eq,fmG_eq];decide +kernel
private lemma globalCost69_8:udw wY (W-5290827) (s-1)=29963038042490 ∧ gMoment wY (W-5290827) (s-1)=0x24770eaed63398:=by rw[fmE_eq,fmG_eq];decide +kernel
private lemma globalCost69_9:udw wY (W-5302673) (s-1)=29962125071270 ∧ gMoment wY (W-5302673) (s-1)=0x2476aaf57fea8c:=by rw[fmE_eq,fmG_eq];decide +kernel
private lemma globalCost69_10:udw wY (W-5316405) (s-1)=29961066746030 ∧ gMoment wY (W-5316405) (s-1)=0x2476375ba3f444:=by rw[fmE_eq,fmG_eq];decide +kernel
private lemma globalCost69_11:udw wY (W-5332323) (s-1)=29959839945770 ∧ gMoment wY (W-5332323) (s-1)=0x2475b15aba7d68:=by rw[fmE_eq,fmG_eq];decide +kernel
private lemma globalCost69_12:udw wY (W-5350775) (s-1)=29958417850130 ∧ gMoment wY (W-5350775) (s-1)=0x24751604c9ce40:=by rw[fmE_eq,fmG_eq];decide +kernel
private lemma globalCost69_13:udw wY (W-5372165) (s-1)=29956769322830 ∧ gMoment wY (W-5372165) (s-1)=0x247461f328a4a4:=by rw[fmE_eq,fmG_eq];decide +kernel
private lemma globalCost69_14:udw wY (W-5396961) (s-1)=29954858295110 ∧ gMoment wY (W-5396961) (s-1)=0x24739135408dec:=by rw[fmE_eq,fmG_eq];decide +kernel
private lemma globalCost69_15:udw wY (W-5425705) (s-1)=29952642995030 ∧ gMoment wY (W-5425705) (s-1)=0x24729f3b00d75c:=by rw[fmE_eq,fmG_eq];decide +kernel
private lemma globalCost69_16:udw wY (W-5459025) (s-1)=29950075022630 ∧ gMoment wY (W-5459025) (s-1)=0x247186bb02150c:=by rw[fmE_eq,fmG_eq];decide +kernel
private lemma globalCost69_17:udw wY (W-5497651) (s-1)=29947098116810 ∧ gMoment wY (W-5497651) (s-1)=0x247041900ad5c8:=by rw[fmE_eq,fmG_eq];decide +kernel
private lemma globalCost69_18:udw wY (W-5542425) (s-1)=29943647384630 ∧ gMoment wY (W-5542425) (s-1)=0x246ec8a382937c:=by rw[fmE_eq,fmG_eq];decide +kernel
private lemma globalCost69_19:udw wY (W-5594329) (s-1)=29939647143350 ∧ gMoment wY (W-5594329) (s-1)=0x246d13b119edfc:=by rw[fmE_eq,fmG_eq];decide +kernel
private lemma globalCost69_20:udw wY (W-5654495) (s-1)=29935010149730 ∧ gMoment wY (W-5654495) (s-1)=0x246b19313d9b70:=by rw[fmE_eq,fmG_eq];decide +kernel
private lemma globalCost69_21:udw wY (W-5724241) (s-1)=29929634825510 ∧ gMoment wY (W-5724241) (s-1)=0x2468ce0b80fd0c:=by rw[fmE_eq,fmG_eq];decide +kernel
private lemma globalCost69_22:udw wY (W-5805091) (s-1)=29923403716010 ∧ gMoment wY (W-5805091) (s-1)=0x2466256b83ffe8:=by rw[fmE_eq,fmG_eq];decide +kernel
private lemma unE:rankKerD m s=13905115 /\ localMoment m s=3875864580:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private lemma u7i:rankKerD (m-0) (s-1)=13855870 /\ localMoment (m-0) (s-1)=3856280260:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private lemma u7j:rankKerD (m-1) (s-1)=13752115 /\ localMoment (m-1) (s-1)=3818674015:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private lemma ump:rankKerD (m-2) (s-1)=13648779 /\ localMoment (m-2) (s-1)=3781318332:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private lemma umL:rankKerD (m-3) (s-1)=13545862 /\ localMoment (m-3) (s-1)=3744212373:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private lemma uCTZ {q k:ℕ}(a:q=1\/q=2)(b:k<=3):
  localSize (m-3) (s-1) q (delay q)<=localSize (m-k) (s-1) q (delay q):=by
 rcases a with rfl | rfl<;>interval_cases k<;>
  simp only[localSize,u7i.1,u7i.2,u7j.1,u7j.2,ump.1,ump.2,umL.1,umL.2] <;> decide +kernel
private def surplus (q H:ℕ):ℤ:=
 sourceSize wY W s q (H+delay q)-sourceSize wY (W-minWF) (s-1) q (delay q)
  - (N:ℤ)*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q))
private lemma scalar {q H:ℕ}(f:q=1\/q=2)(e:124*q+1<= H):0< surplus q H:=by
 have c:0< surplus q (124*q+1):=by
  unfold surplus minWF;change 0<sourceSize wY W s q (124*q+1+delay q)-sourceSize wY (W-5242874) (s-1) q (delay q) - (N:ℤ)*(localSize m s q (124*q+1+delay q)-localSize (m-3) (s-1) q (delay q));simp only[sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_1.1,globalCost69_1.2,unE.1,unE.2,umL.1,umL.2];rcases f with rfl | rfl<;>decide +kernel
 let a:ℤ:=(udw wY W s:ℤ)-(N:ℤ)*rankKerD m s;have b:0<= a:=by dsimp only[a];rw[globalCost69_0.1,unE.1];decide +kernel
 have d:surplus q H=surplus q (124*q+1)+a*((H:ℤ)-(124*q+1:ℕ)):=by
  unfold surplus a sourceSize localSize
  push_cast
  ring
 rw[d];have h:(0:ℤ)<=(H:ℤ)-(124*q+1:ℕ):=sub_nonneg.mpr (by exact_mod_cast e)
 exact add_pos_of_pos_of_nonneg c (mul_nonneg b h)
private lemma uCPU {q H WF:ℕ}(b:q=1\/q=2)(e:124*q+1<= H)(l:minWF<= WF)(k:I->ℕ)(g: ∀ i,k i<=3):
  (∑ i,(localSize (mult m 0 (k i)) s q (H+delay q) -
   localSize (mult m 0 (k i)-k i) (s-1) q (H+delay q-H))) <
  sourceSize wY W s q (H+delay q)-sourceSize wY (W-WF) (s-1) q (H+delay q-H):=by
 have j:H+delay q-H=delay q:=by omega
 have h (i:I):mult m 0 (k i)=m:=by simp[mult]
 simp only[j,h]
 have c:q*((W-minWF)/(wY-1))<= delay q+1:=by
  exact (((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W minWF))).trans
   (Nat.mul_le_mul_left q (le_max_left _ _)))).trans (Nat.le_succ _)
 have f:=uAXM (w:=wY) (xWt:=W-WF) (yWt:=W-minWF) (d:=s-1) (q:=q) (T:=delay q)
  (by decide) (Nat.sub_le_sub_left l W) c
 have a:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset I))=>
  sub_le_sub_left (uCTZ b (g i)) (localSize m s q (H+delay q)))
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 simp only[Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul] at a;have bound:=scalar b e;change 0<_-_-_ at bound;linarith only[f,a,bound]
lemma uAaa (k:I->ℕ)(S:Finset I):
  (-5*(N:ℤ)<=0-∑ i∈S,charge (k i))/\(0-∑ i∈S,charge (k i)<=(N:ℤ)):=by
 have d (i:I) (_:i∈S):(-1:ℤ)<= charge (k i):=by unfold charge;omega
 have c (i:I) (_:i∈S):charge (k i)<=(5:ℤ):=by unfold charge;omega
 have a:=Finset.sum_le_sum d;have b:=Finset.sum_le_sum c;have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have e:S.card<= N:=card ▸ Finset.card_le_univ S;simp only[Finset.sum_const,nsmul_eq_mul] at a b;omega
private lemma uARk {q:ℕ}(a:q=1\/q=2):
  max (seedCap q:ℚ) (u1T.uhQ q B (seedCap q)) <=
   if q=1 then 0x29a2241af62c0000 else 0x29a2241af62c0000:=by
 rcases a with rfl | rfl<;>decide +kernel
attribute [local irreducible] Polynomial.resultant in
private lemma uAlJ {L:Type} [Field L] [CharP L 2](F G:ContactPoly (Polynomial L))(d q H U D:ℕ)(f:mixed q F<= H)(g:mixed q G<= H+D)(h:H<= U)(j a:ℕ):
  (((resultant F G 1 d).coeff j).coeff a).natDegree<=(d+1)*U+D:=by
 let p:=((resultant F G 1 d).coeff j).coeff a;change p.natDegree<=_
 by_cases b:p=0
 .rw[b,Polynomial.natDegree_zero]
  exact Nat.zero_le _
 have i:p.coeff p.natDegree≠0:=by
  rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr b
 have c:=ubo.uv9 F G q H (H+D) d f g a j p.natDegree i;simp only[zero_mul,zero_add,one_mul] at c
 have e:p.natDegree<=(d+1)*H+D:=by
  rw[Nat.add_mul,one_mul];clear*-c;omega
 exact e.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)
private lemma uApG {q:ℕ}(a:q=1\/q=2):
  (if q=1 then (0x29a2241af62c0000:ℚ) else 0x29a2241af62c0000)<0x29a5b1999af28000:=by
 rcases a with rfl | rfl<;>decide +kernel
attribute [local irreducible] ubx.uhQ Polynomial.resultant in
private lemma uApH {u₀ u₁:I->K} {q:ℕ}(v:1<= q)(f:Model u₀ u₁ q)(aa:wYZ q f.F<=1902)(μ σ weight delayCap wfCap:ℕ)(b:f.WF<= wfCap)(hs:1<=σ)(wc:q*(weight/(wY-1))<= delayCap+1)(mc:q*(σ+2*μ)<= delayCap+1)(t:(weight:ℤ)<2*(μ:ℤ)*A)(h:let H:=mixed q f.F
   (∑ i,(localSize (mult μ 0 (f.k i)) σ q (H+delayCap) -
    localSize (mult μ 0 (f.k i)-f.k i) (σ-1) q (H+delayCap-H))) <
   sourceSize wY weight σ q (H+delayCap)-sourceSize wY (weight-f.WF) (σ-1) q (H+delayCap-H))
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<= wY) (many: ∀ z∈S,A<=(Az z).card)
  (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (onF: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  let β:=(weight+σ*(wfCap-(wY-1)))/wY;let cap:=(σ+1)*(1902+q)+delayCap
  (S.card:ℚ)<=max (cap:ℚ) (u1T.uhQ q β cap):=by
 classical
 let H:=mixed q f.F;let T:=H+delayCap;have y:H<=1902+q:=(uADo q f.F).trans (by rw[f.slope,mul_one];omega)
 have ht:H<= T:=Nat.le_add_right _ _;have c:T-H=delayCap:=by omega
 have r:q*(weight/(wY-1))<= T-H+1:=by rwa[c]
 have o i:q*(σ+2*mult μ 0 (f.k i))<= T-H+1:=by
  simpa only[c,mult,Nat.sub_zero,Nat.mul_zero,Nat.add_zero] using mc
 have g:(weight:ℤ)<(2*(μ:ℤ)+3*0)*A-0*(0-(-5*(N:ℤ))):=by simpa only[mul_zero,zero_mul,add_zero,sub_zero] using t
 obtain ⟨G,proper,gW,gT,_,each⟩:=uBEs (W:=weight) (s:=σ) (m:=μ) (d:=0) (A:=A)
  (by decide:1< wY) hs ht (Nat.zero_le μ)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) (ubx.ugF u₀ u₁ q)
  f.k f.fc f.F f.eq f.fw rfl f.slope f.invariant f.irreducible f.lifted f.ord f.exactOrd
  r o h 0 (-5*(N:ℤ)) (N:ℤ) g
 let R:=resultant f.F G 1 σ;have e:=uu4 f.F G wY f.WF weight 1 σ f.fw.le gW (by simpa using f.lower)
 have n:ubm R wY<=weight+σ*(f.WF-(wY-1)):=by
  simpa only[R,Nat.one_mul] using e
 have w:=n.trans
  (Nat.add_le_add_left (Nat.mul_le_mul_left σ (Nat.sub_le_sub_right b (wY-1))) weight)
 have rb:R.natDegree<=(weight+σ*(wfCap-(wY-1)))/wY:=by
  have l:R.coeff R.natDegree≠0:=by
   rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr proper
  have wr:=ukg R wY R.natDegree l;apply (Nat.le_div_iff_mul_le (by decide:0< wY)).mpr
  rw[Nat.mul_comm];exact (Nat.le_add_left _ _).trans (wr.trans w)
 have p j a:((R.coeff j).coeff a).natDegree<=(σ+1)*(1902+q)+delayCap:=
  uAlJ f.F G σ q H (1902+q) delayCap le_rfl gT y j a
 have x z (hz:z∈S):triEval R z (P z)=0:=by
  obtain ⟨low,upper⟩:=uAaa f.k (Az z)
  exact (each z (P z) (Az z) (deg z hz) (many z hz)
   (fun i b=> by simpa only[ubx.udz] using agree z hz i b)
   (onF z hz) low upper).1
 exact u1T.un4 u₀ u₁ q v R _ _ proper rb p
  S P Az deg x many agree bad
lemma uCNr {u₀ u₁:I->K} {q:ℕ}(a:q=1\/q=2)(f:Model u₀ u₁ q)(h:wYZ q f.F<=1902)(p:5242874<= f.WF)(n:f.WF<=5872020)(d:124*q+1<= mixed q f.F)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(deg: ∀ z∈S,(P z).natDegree<= wY)(e: ∀ z∈S,A<=(Az z).card)(c: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)(l: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)(j: ∀ z∈S,ufs u₀ u₁ (Az z)):
  S.card<0x29a5b1999af28000:=by
 have g:1<= q:=by clear*-a;omega
 have o i:=BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have b:=uCPU a d p f.k o
 have wc:q*(W/(wY-1))<= delay q+1:=
  (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
 have mc:q*(s+2*m)<= delay q+1:=
  (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
 apply (Nat.cast_lt (α:=ℚ)).mp;refine lt_of_le_of_lt ?_ (uApG a);refine le_trans ?_ (uARk a)
 exact uApH g f h m s W (delay q) maxWF n (by decide) wc mc
  (by decide +kernel) b S P Az deg e c l j
def bandSurplus (a b q H:ℕ):ℤ:=
 sourceSize wY W s q (H+delay q)-sourceSize wY (W-b) (s-1) q (delay q)-
  ((N:ℤ)-(a:ℤ))*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q))-
  (a:ℤ)*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q))
private def umX (q:ℕ):ℤ:=if q=1 then 49963237 else 99823138
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200
private lemma uAmH {q H:ℕ}(d e b:ℕ)(c:ℤ)(h:0<bandSurplus d e q ((b*q+1))+(c:ℤ)*umX q)(j:q=1\/q=2)(i:(b*q+1)<= H):
  0< bandSurplus d e q H+(c:ℤ)*umX q:=by
 let a:ℤ:=(udw wY W s:ℤ)-(N:ℤ)*rankKerD m s;have f:0<= a:=by dsimp only[a];rw[globalCost69_0.1,unE.1];decide +kernel
 have g:bandSurplus d e q H+(c:ℤ)*umX q=bandSurplus d e q ((b*q+1))+(c:ℤ)*umX q+a*((H:ℤ)-((b*q+1):ℕ)):=by
  unfold bandSurplus a sourceSize localSize
  push_cast
  ring
 rw[g]
 exact add_pos_of_pos_of_nonneg h
  (mul_nonneg f (sub_nonneg.mpr (by exact_mod_cast i)))
private lemma uAh3 {q j:ℕ}(a:q=1\/q=2)(b:j<=3):
  localSize (m-2) (s-1) q (delay q)-localSize (m-j) (s-1) q (delay q) <=
   (if j=3 then umX q else 0)
   - (if j=0 then 2*umX q else 0)-(if j=1 then umX q else 0):=by
 rcases a with rfl|rfl<;>interval_cases j<;>
  simp only[localSize,u7i.1,u7i.2,u7j.1,u7j.2,ump.1,ump.2,umL.1,umL.2] <;> decide +kernel
private lemma uw2 {q H WF:ℕ}(e:ℤ)(b:ℕ)(n:0<bandSurplus 0 b q (40*q+1)+(e:ℤ)*umX q)(h:q=1\/q=2)(p:40*q+1<= H)(wf:b<= WF)(k:I->ℕ)(y:∀ i,k i<=3)(l:e+((Finset.univ.filter fun i=> k i=3).card:ℤ)<=
   2*((Finset.univ.filter fun i=> k i=0).card:ℤ)+(Finset.univ.filter fun i=> k i=1).card):
  (∑ i,(localSize (mult m 0 (k i)) s q (H+delay q)-
   localSize (mult m 0 (k i)-k i) (s-1) q (H+delay q-H)))<
   sourceSize wY W s q (H+delay q)-sourceSize wY (W-WF) (s-1) q (H+delay q-H):=by
 have z:H+delay q-H=delay q:=by omega
 have mi (i:I):mult m 0 (k i)=m:=by simp[mult]
 simp only[z,mi];let a:=localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q);let c:=umX q;have v:0<=c:=by rcases h with rfl|rfl<;>decide +kernel
 have t (i:I):
   localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q)<=
    a+(if k i=3 then c else 0)-(if k i=0 then 2*c else 0)-(if k i=1 then c else 0):=by
  have x:=uAh3 h (y i);dsimp only[a,c];linarith only[x]
 have g:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i (_:i∈(Finset.univ:Finset I))=> t i)
 conv_rhs at g =>
  rw[Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
   <-Finset.sum_filter,<-Finset.sum_filter,<-Finset.sum_filter]
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card] at g;have r:=mul_le_mul_of_nonneg_right l v
 have bound:(∑ i:I,(localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q))) <=
   (N:ℤ)*a-(e:ℤ)*c:=by
  linarith only[g,r]
 have o:q*((W-b)/(wY-1))<= delay q+1:=
  ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W b))).trans
   (Nat.mul_le_mul_left q (le_max_left _ _))).trans (Nat.le_succ _)
 have j:=uAXM (w:=wY) (xWt:=W-WF) (yWt:=W-b) (d:=s-1) (q:=q) (T:=delay q)
  (by decide) (Nat.sub_le_sub_left wf W) o
 have f:=uAmH 0 b 40 e n h p;unfold bandSurplus at f;dsimp only[a,c] at bound
 push_cast at f
 linarith only[bound,j,f]
private lemma band73_0 {q:ℕ}(a:q=1∨q=2):
  0<bandSurplus 0 5242874 q (40*q+1)+(115735:ℤ)*umX q:=by simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_1.1,globalCost69_1.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2];rcases a with rfl | rfl<;>decide +kernel
private lemma band73_1 {q:ℕ}(a:q=1∨q=2):
  0<bandSurplus 0 5247085 q (40*q+1)+(113294:ℤ)*umX q:=by simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_2.1,globalCost69_2.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2];rcases a with rfl | rfl<;>decide +kernel
private lemma band73_2 {q:ℕ}(a:q=1∨q=2):
  0<bandSurplus 0 5251967 q (40*q+1)+(110464:ℤ)*umX q:=by simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_3.1,globalCost69_3.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2];rcases a with rfl | rfl<;>decide +kernel
private lemma band73_3 {q:ℕ}(a:q=1∨q=2):
  0<bandSurplus 0 5257627 q (40*q+1)+(107184:ℤ)*umX q:=by simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_4.1,globalCost69_4.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2];rcases a with rfl | rfl<;>decide +kernel
private lemma band73_4 {q:ℕ}(a:q=1∨q=2):
  0<bandSurplus 0 5264187 q (40*q+1)+(103382:ℤ)*umX q:=by simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_5.1,globalCost69_5.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2];rcases a with rfl | rfl<;>decide +kernel
private lemma band73_5 {q:ℕ}(a:q=1∨q=2):
  0<bandSurplus 0 5271791 q (40*q+1)+(98974:ℤ)*umX q:=by simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_6.1,globalCost69_6.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2];rcases a with rfl | rfl<;>decide +kernel
private lemma band73_6 {q:ℕ}(a:q=1∨q=2):
  0<bandSurplus 0 5280607 q (40*q+1)+(93864:ℤ)*umX q:=by simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_7.1,globalCost69_7.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2];rcases a with rfl | rfl<;>decide +kernel
private lemma band73_7 {q:ℕ}(a:q=1∨q=2):
  0<bandSurplus 0 5290827 q (40*q+1)+(87941:ℤ)*umX q:=by simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_8.1,globalCost69_8.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2];rcases a with rfl | rfl<;>decide +kernel
private lemma band73_8 {q:ℕ}(a:q=1∨q=2):
  0<bandSurplus 0 5302673 q (40*q+1)+(81075:ℤ)*umX q:=by simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_9.1,globalCost69_9.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2];rcases a with rfl | rfl<;>decide +kernel
private lemma band73_9 {q:ℕ}(a:q=1∨q=2):
  0<bandSurplus 0 5316405 q (40*q+1)+(73116:ℤ)*umX q:=by simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_10.1,globalCost69_10.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2];rcases a with rfl | rfl<;>decide +kernel
private lemma band73_10 {q:ℕ}(a:q=1∨q=2):
  0<bandSurplus 0 5332323 q (40*q+1)+(63890:ℤ)*umX q:=by simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_11.1,globalCost69_11.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2];rcases a with rfl | rfl<;>decide +kernel
private lemma band73_11 {q:ℕ}(a:q=1∨q=2):
  0<bandSurplus 0 5350775 q (40*q+1)+(53195:ℤ)*umX q:=by simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_12.1,globalCost69_12.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2];rcases a with rfl | rfl<;>decide +kernel
private lemma band73_12 {q:ℕ}(a:q=1∨q=2):
  0<bandSurplus 0 5372165 q (40*q+1)+(40797:ℤ)*umX q:=by simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_13.1,globalCost69_13.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2];rcases a with rfl | rfl<;>decide +kernel
private lemma band73_13 {q:ℕ}(a:q=1∨q=2):
  0<bandSurplus 0 5396961 q (40*q+1)+(26425:ℤ)*umX q:=by simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_14.1,globalCost69_14.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2];rcases a with rfl | rfl<;>decide +kernel
private lemma band73_14 {q:ℕ}(a:q=1∨q=2):
  0<bandSurplus 0 5425705 q (40*q+1)+(9765:ℤ)*umX q:=by simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_15.1,globalCost69_15.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2];rcases a with rfl | rfl<;>decide +kernel
private lemma band73_15 {q:ℕ}(a:q=1∨q=2):
  0<bandSurplus 0 5459025 q (40*q+1)+(-9548:ℤ)*umX q:=by simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_16.1,globalCost69_16.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2];rcases a with rfl | rfl<;>decide +kernel
private lemma band73_16 {q:ℕ}(a:q=1∨q=2):
  0<bandSurplus 0 5497651 q (40*q+1)+(-31935:ℤ)*umX q:=by simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_17.1,globalCost69_17.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2];rcases a with rfl | rfl<;>decide +kernel
private lemma band73_17 {q:ℕ}(a:q=1∨q=2):
  0<bandSurplus 0 5542425 q (40*q+1)+(-57887:ℤ)*umX q:=by simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_18.1,globalCost69_18.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2];rcases a with rfl | rfl<;>decide +kernel
private lemma band73_18 {q:ℕ}(a:q=1∨q=2):
  0<bandSurplus 0 5594329 q (40*q+1)+(-87970:ℤ)*umX q:=by simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_19.1,globalCost69_19.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2];rcases a with rfl | rfl<;>decide +kernel
private lemma band73_19 {q:ℕ}(a:q=1∨q=2):
  0<bandSurplus 0 5654495 q (40*q+1)+(-122843:ℤ)*umX q:=by simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_20.1,globalCost69_20.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2];rcases a with rfl | rfl<;>decide +kernel
private lemma band73_20 {q:ℕ}(a:q=1∨q=2):
  0<bandSurplus 0 5724241 q (40*q+1)+(-163268:ℤ)*umX q:=by simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_21.1,globalCost69_21.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2];rcases a with rfl | rfl<;>decide +kernel
private lemma band73_21 {q:ℕ}(a:q=1∨q=2):
  0<bandSurplus 0 5805091 q (40*q+1)+(-210129:ℤ)*umX q:=by simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_22.1,globalCost69_22.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2];rcases a with rfl | rfl<;>decide +kernel
lemma uCNs {u₀ u₁:I->K} {q:ℕ}(a:q=1\/q=2)(f:Model u₀ u₁ q)(j:wYZ q f.F<=1902)(r:5242874<= f.WF)(o:f.WF<=5872020)(b:(40*q+1)<= mixed q f.F)(p:235680+2*(Finset.univ.filter fun i=> f.k i=3).card<= f.WF-5242874+4*(Finset.univ.filter fun i=> f.k i=0).card+
   2*(Finset.univ.filter fun i=> f.k i=1).card)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(deg: ∀ z∈S,(P z).natDegree<= wY)(g: ∀ z∈S,A<=(Az z).card)(e: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)(n: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)(l: ∀ z∈S,ufs u₀ u₁ (Az z)):
  S.card<0x29a5b1999af28000:=by
 have h:1<= q:=by omega
 have c i:=BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have d :
  (∑ i,(localSize (mult m 0 (f.k i)) s q (mixed q f.F+delay q)-
   localSize (mult m 0 (f.k i)-f.k i) (s-1) q (mixed q f.F+delay q-mixed q f.F)))<
   sourceSize wY W s q (mixed q f.F+delay q)-sourceSize wY (W-f.WF) (s-1) q (mixed q f.F+delay q-mixed q f.F):=by
  by_cases h0:f.WF<5247085
  .exact uw2 (115735) 5242874 (band73_0 a) a b (by omega) f.k c (by omega)
  by_cases h1:f.WF<5251967
  .exact uw2 (113294) 5247085 (band73_1 a) a b (by omega) f.k c (by omega)
  by_cases h2:f.WF<5257627
  .exact uw2 (110464) 5251967 (band73_2 a) a b (by omega) f.k c (by omega)
  by_cases h3:f.WF<5264187
  .exact uw2 (107184) 5257627 (band73_3 a) a b (by omega) f.k c (by omega)
  by_cases h4:f.WF<5271791
  .exact uw2 (103382) 5264187 (band73_4 a) a b (by omega) f.k c (by omega)
  by_cases h5:f.WF<5280607
  .exact uw2 (98974) 5271791 (band73_5 a) a b (by omega) f.k c (by omega)
  by_cases h6:f.WF<5290827
  .exact uw2 (93864) 5280607 (band73_6 a) a b (by omega) f.k c (by omega)
  by_cases h7:f.WF<5302673
  .exact uw2 (87941) 5290827 (band73_7 a) a b (by omega) f.k c (by omega)
  by_cases h8:f.WF<5316405
  .exact uw2 (81075) 5302673 (band73_8 a) a b (by omega) f.k c (by omega)
  by_cases h9:f.WF<5332323
  .exact uw2 (73116) 5316405 (band73_9 a) a b (by omega) f.k c (by omega)
  by_cases h10:f.WF<5350775
  .exact uw2 (63890) 5332323 (band73_10 a) a b (by omega) f.k c (by omega)
  by_cases h11:f.WF<5372165
  .exact uw2 (53195) 5350775 (band73_11 a) a b (by omega) f.k c (by omega)
  by_cases h12:f.WF<5396961
  .exact uw2 (40797) 5372165 (band73_12 a) a b (by omega) f.k c (by omega)
  by_cases h13:f.WF<5425705
  .exact uw2 (26425) 5396961 (band73_13 a) a b (by omega) f.k c (by omega)
  by_cases h14:f.WF<5459025
  .exact uw2 (9765) 5425705 (band73_14 a) a b (by omega) f.k c (by omega)
  by_cases h15:f.WF<5497651
  .exact uw2 (-9548) 5459025 (band73_15 a) a b (by omega) f.k c (by omega)
  by_cases h16:f.WF<5542425
  .exact uw2 (-31935) 5497651 (band73_16 a) a b (by omega) f.k c (by omega)
  by_cases h17:f.WF<5594329
  .exact uw2 (-57887) 5542425 (band73_17 a) a b (by omega) f.k c (by omega)
  by_cases h18:f.WF<5654495
  .exact uw2 (-87970) 5594329 (band73_18 a) a b (by omega) f.k c (by omega)
  by_cases h19:f.WF<5724241
  .exact uw2 (-122843) 5654495 (band73_19 a) a b (by omega) f.k c (by omega)
  by_cases h20:f.WF<5805091
  .exact uw2 (-163268) 5724241 (band73_20 a) a b (by omega) f.k c (by omega)
  exact uw2 (-210129) 5805091 (band73_21 a) a b (by omega) f.k c (by omega)
 have wc:q*(W/(wY-1))<= delay q+1:=
  (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
 have mc:q*(s+2*m)<= delay q+1:=
  (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
 apply (Nat.cast_lt (α:=ℚ)).mp;refine lt_of_le_of_lt ?_ (uApG a);refine le_trans ?_ (uARk a)
 exact uApH h f j m s W (delay q) maxWF o (by decide) wc mc
  (by decide +kernel) d S P Az deg g e n l
