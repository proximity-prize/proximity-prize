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
private abbrev m:ℕ:=300
private abbrev s:ℕ:=210
private abbrev W:ℕ:=2*m*A-1
private abbrev ai:ℕ:=5*wY-1
private abbrev ap:ℕ:=5872020
private abbrev delay (q:ℕ):ℕ:=q*max (W/(wY-1)) (s+2*m)
private abbrev B:ℕ:=(W+s*(ap-(wY-1)))/wY
private abbrev ak (q:ℕ):ℕ:=(s+1)*(1902+q)+delay q
theorem zzV {w xWt yWt d q T:ℕ} (hw:1< w) (ba:xWt<=yWt)
  (cap:q*(yWt/(w-1))<=T+1):
  JXB w xWt d q T<=JXB w yWt d q T:=by
 have capX:=(Nat.mul_le_mul_left q (Nat.div_le_div_right ba)).trans cap
 rw[←u25 w xWt d q T hw capX,←u25 w yWt d q T hw cap]
 apply Int.ofNat_le.mpr
 let lift (e:Jsx w xWt d):Jsx w yWt d:=by
  refine ⟨e.1,?_⟩
  rcases e with ⟨⟨a,b,c,f⟩,he⟩
  have h:=(uew w xWt d (by omega) a b c f).mp he
  exact (uew w yWt d (by omega) a b c f).mpr ⟨h.1,h.2.1,h.2.2.trans ba⟩
 let incl (e:YMX w xWt d q T):YMX w yWt d q T:=⟨lift e.1,e.2⟩
 apply Fintype.card_le_of_injective incl
 rintro ⟨e,i⟩ ⟨f,j⟩ h
 have ef:e=f:=Subtype.ext (congrArg (fun z:YMX w yWt d q T=> z.1.val) h)
 subst f
 exact congrArg (Sigma.mk e) (Fin.ext (congrArg (fun z:YMX w yWt d q T=> z.2.val) h))
open ueS
set_option maxRecDepth 8000
private theorem a8:udw wY W s=30489672266435/\JXN wY W s=0x2553b2cc91e19e:=by
 rw[JXW,JY3];decide +kernel
private theorem aJ:udw wY (W-5242874) (s-1)=29977841707077/\JXN wY (W-5242874) (s-1)=0x247d608a20ea7c:=by
 rw[JXW,JY3];decide +kernel
private theorem aq:udw wY (W-5266027) (s-1)=29976054886089/\JXN wY (W-5266027) (s-1)=0x247c9d27ebc390:=by
 rw[JXW,JY3];decide +kernel
private theorem av:udw wY (W-5292883) (s-1)=29973982287717/\JXN wY (W-5292883) (s-1)=0x247bba85fdc520:=by
 rw[JXW,JY3];decide +kernel
private theorem aw:udw wY (W-5324033) (s-1)=29971578302042/\JXN wY (W-5324033) (s-1)=0x247ab3a796644c:=by
 rw[JXW,JY3];decide +kernel
private theorem aA:udw wY (W-5360165) (s-1)=29968792242830/\JXN wY (W-5360165) (s-1)=0x247983370def64:=by
 rw[JXW,JY3];decide +kernel
private theorem aB:udw wY (W-5402075) (s-1)=29965562239130/\JXN wY (W-5402075) (s-1)=0x24782266bbe778:=by
 rw[JXW,JY3];decide +kernel
private theorem aC:udw wY (W-5450685) (s-1)=29961815866430/\JXN wY (W-5450685) (s-1)=0x2476892f3b1a34:=by
 rw[JXW,JY3];decide +kernel
private theorem aD:udw wY (W-5507069) (s-1)=29957470351550/\JXN wY (W-5507069) (s-1)=0x2474ae85f731b4:=by
 rw[JXW,JY3];decide +kernel
private theorem aF:udw wY (W-5572469) (s-1)=29952429973550/\JXN wY (W-5572469) (s-1)=0x247287f64d38c4:=by
 rw[JXW,JY3];decide +kernel
private theorem al:udw wY (W-5648325) (s-1)=29946583751630/\JXN wY (W-5648325) (s-1)=0x24700960e46c24:=by
 rw[JXW,JY3];decide +kernel
private theorem am:udw wY (W-5736311) (s-1)=29939802670610/\JXN wY (W-5736311) (s-1)=0x246d24ae18cf40:=by
 rw[JXW,JY3];decide +kernel
private theorem ao:udw wY (W-5838365) (s-1)=29931937368830/\JXN wY (W-5838365) (s-1)=0x2469c98d53fd74:=by
 rw[JXW,JY3];decide +kernel
private theorem a9:Jcl m s=13905115/\JQS m s=3875864580:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem aK:Jcl (m-0) (s-1)=13855870/\JQS (m-0) (s-1)=3856280260:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem aL:Jcl (m-1) (s-1)=13752115/\JQS (m-1) (s-1)=3818674015:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ump:Jcl (m-2) (s-1)=13648779/\JQS (m-2) (s-1)=3781318332:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem a7:Jcl (m-3) (s-1)=13545862/\JQS (m-3) (s-1)=3744212373:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem aY {q k:ℕ} (hq:q=1\/q=2) (hk:k<=3):
  JXx (m-3) (s-1) q (delay q)<=JXx (m-k) (s-1) q (delay q):=by
 rcases hq with rfl|rfl<;>interval_cases k<;>
  simp only[JXx,aK.1,aK.2,aL.1,aL.2,ump.1,ump.2,a7.1,a7.2] <;> decide +kernel
private def surplus (q H:ℕ):ℤ:=
 JXB wY W s q (H+delay q)-JXB wY (W-ai) (s-1) q (delay q)
  - (N:ℤ)*(JXx m s q (H+delay q)-JXx (m-3) (s-1) q (delay q))
private theorem scalar {q H:ℕ} (hq:q=1\/q=2) (hH:124*q+1<=H):0< surplus q H:=by
 have start:0< surplus q (124*q+1):=by
  unfold surplus ai
  change 0<JXB wY W s q (124*q+1+delay q)-JXB wY (W-5242874) (s-1) q (delay q) - (N:ℤ)*(JXx m s q (124*q+1+delay q)-JXx (m-3) (s-1) q (delay q))
  simp only[JXB,JXx,a8.1,a8.2,aJ.1,aJ.2,a9.1,a9.2,a7.1,a7.2]
  rcases hq with rfl|rfl<;>decide +kernel
 let slope:ℤ:=(udw wY W s:ℤ)-(N:ℤ)*Jcl m s
 have slope_nonneg:0<=slope:=by dsimp only[slope];rw[a8.1,a9.1];decide +kernel
 have step:surplus q H=surplus q (124*q+1)+slope*((H:ℤ)-(124*q+1:ℕ)):=by
  unfold surplus slope JXB JXx
  push_cast
  ring
 rw[step]
 have h:(0:ℤ)<=(H:ℤ)-(124*q+1:ℕ):=sub_nonneg.mpr (by exact_mod_cast hH)
 exact add_pos_of_pos_of_nonneg start (mul_nonneg slope_nonneg h)
private theorem aZ {q H WF:ℕ} (hq:q=1\/q=2) (high:124*q+1<=H)
  (wf:ai<=WF) (k:I->ℕ) (hk: ∀ i,k i<=3):
  (∑ i,(JXx (mult m 0 (k i)) s q (H+delay q) -
   JXx (mult m 0 (k i)-k i) (s-1) q (H+delay q-H))) <
  JXB wY W s q (H+delay q)-JXB wY (W-WF) (s-1) q (H+delay q-H):=by
 have ht:H+delay q-H=delay q:=by omega
 have hm (i:I):mult m 0 (k i)=m:=by simp[mult]
 simp only[ht,hm]
 have fcap:q*((W-ai)/(wY-1))<=delay q+1:=by
  exact (((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W ai))).trans
   (Nat.mul_le_mul_left q (le_max_left _ _)))).trans (Nat.le_succ _)
 have cf:=zzV (w:=wY) (xWt:=W-WF) (yWt:=W-ai) (d:=s-1) (q:=q) (T:=delay q)
  (by decide) (Nat.sub_le_sub_left wf W) fcap
 have cost:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset I))=>
  sub_le_sub_left (aY hq (hk i)) (JXx m s q (H+delay q)))
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 simp only[Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul] at cost
 have bound:=scalar hq high
 change 0<_-_-_ at bound
 linarith only[cf,cost,bound]
theorem zzW (k:I->ℕ) (S:Finset I):
  (-5*(N:ℤ)<=0-∑ i∈S,charge (k i))/\(0-∑ i∈S,charge (k i)<=(N:ℤ)):=by
 have low (i:I) (_:i∈S):(-1:ℤ)<=charge (k i):=by unfold charge;omega
 have high (i:I) (_:i∈S):charge (k i)<=(5:ℤ):=by unfold charge;omega
 have a:=Finset.sum_le_sum low
 have b:=Finset.sum_le_sum high
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have count:S.card<=N:=card ▸ Finset.card_le_univ S
 simp only[Finset.sum_const,nsmul_eq_mul] at a b
 omega
private theorem aV {q:ℕ} (hq:q=1\/q=2):
  max (ak q:ℚ) (u1T.uhQ q B (ak q))<=
   if q=1 then 0x29a2241af62c0000 else 0x29a2241af62c0000:=by
 rcases hq with rfl|rfl<;>decide +kernel
attribute [local irreducible] Polynomial.resultant in
private theorem a_ {L:Type} [Field L] [CharP L 2]
  (F G:Jf9 (Polynomial L)) (d q H U D:ℕ)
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
  clear * - hh
  omega
 exact hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _)
private theorem aW {q:ℕ} (hq:q=1\/q=2):
  (if q=1 then (0x29a2241af62c0000:ℚ) else 0x29a2241af62c0000)<0x29a5b1999af28000:=by
 rcases hq with rfl|rfl<;>decide +kernel
attribute [local irreducible] ubx.uhQ Polynomial.resultant in
private theorem aX {u₀ u₁:I->K} {q:ℕ} (qpos:1<=q)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F<=1902)
  (μ σ weight delayCap wfCap:ℕ) (hi:f.WF<=wfCap) (hs:1<=σ)
  (wc:q*(weight/(wY-1))<=delayCap+1) (mc:q*(σ+2*μ)<=delayCap+1)
  (load:(weight:ℤ)<2*(μ:ℤ)*A)
  (budget:let H:=mixed q f.F
   (∑ i,(JXx (mult μ 0 (f.k i)) σ q (H+delayCap) -
    JXx (mult μ 0 (f.k i)-f.k i) (σ-1) q (H+delayCap-H))) <
   JXB wY weight σ q (H+delayCap)-JXB wY (weight-f.WF) (σ-1) q (H+delayCap-H))
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY) (many: ∀ z∈S,A<=(Az z).card)
  (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (onF: ∀ z∈S,Jsy (ubu f.F z) (P z)=0)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  let β:=(weight+σ*(wfCap-(wY-1)))/wY
  let cap:=(σ+1)*(1902+q)+delayCap
  (S.card:ℚ)<=max (cap:ℚ) (u1T.uhQ q β cap):=by
 classical
 let H:=mixed q f.F
 let T:=H+delayCap
 have hH:H<=1902+q:=(kGX q f.F).trans (by rw[f.slope,mul_one];omega)
 have ht:H<=T:=Nat.le_add_right _ _
 have tsub:T-H=delayCap:=by omega
 have capW:q*(weight/(wY-1))<=T-H+1:=by rwa [tsub]
 have capM i:q*(σ+2*mult μ 0 (f.k i))<=T-H+1:=by
  simpa only [tsub,mult,Nat.sub_zero,Nat.mul_zero,Nat.add_zero] using mc
 have rootLoad:(weight:ℤ)<(2*(μ:ℤ)+3*0)*A-0*(0-(-5*(N:ℤ))):=by simpa only [mul_zero,zero_mul,add_zero,sub_zero] using load
 obtain ⟨G,proper,gW,gT,_,each⟩:=kEL (W:=weight) (s:=σ) (m:=μ) (d:=0) (A:=A)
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
  apply (Nat.le_div_iff_mul_le (by decide:0< wY)).mpr
  rw[Nat.mul_comm]
  exact (Nat.le_add_left _ _).trans (wr.trans room)
 have capR j a:((R.coeff j).coeff a).natDegree<=(σ+1)*(1902+q)+delayCap:=
  a_ f.F G σ q H (1902+q) delayCap le_rfl gT hH j a
 have van z (hz:z∈S):triEval R z (P z)=0:=by
  obtain ⟨low,upper⟩:=zzW f.k (Az z)
  exact (each z (P z) (Az z) (deg z hz) (many z hz)
   (fun i hi=> by simpa only [ubx.udz] using agree z hz i hi)
   (onF z hz) low upper).1
 exact u1T.un4 u₀ u₁ q qpos R _ _ proper rb capR
  S P Az deg van many agree bad
theorem Kbc {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F<=1902)
  (lo:5242874<=f.WF) (hi:f.WF<=5872020) (high:124*q+1<=mixed q f.F)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY) (many: ∀ z∈S,A<=(Az z).card)
  (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (onF: ∀ z∈S,Jsy (ubu f.F z) (P z)=0)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  S.card<0x29a5b1999af28000:=by
 have qpos:1<=q:=by clear * - hq;omega
 have hk i:=BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have budget:=aZ hq high lo f.k hk
 have wc:q*(W/(wY-1))<=delay q+1:=
  (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
 have mc:q*(s+2*m)<=delay q+1:=
  (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
 apply (Nat.cast_lt (α:=ℚ)).mp
 refine lt_of_le_of_lt ?_ (aW hq)
 refine le_trans ?_ (aV hq)
 exact aX qpos f seed m s W (delay q) ap hi (by decide) wc mc
  (by decide +kernel) budget S P Az deg many agree onF bad
def zzU (v₀ w₀ q H:ℕ):ℤ:=
 JXB wY W s q (H+delay q)-JXB wY (W-w₀) (s-1) q (delay q)-
  ((N:ℤ)-(v₀:ℤ))*(JXx m s q (H+delay q)-JXx (m-2) (s-1) q (delay q))-
  (v₀:ℤ)*(JXx m s q (H+delay q)-JXx (m-3) (s-1) q (delay q))
private def ab (q:ℕ):ℤ:=if q=1 then 50066573 else 100029810
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200
private theorem b7 {q H:ℕ} (v₀ w₀ h₀:ℕ) (r₀:ℤ) (start:0<zzU v₀ w₀ q ((h₀*q+1))+(r₀:ℤ)*ab q)
  (hq:q=1\/q=2) (high:(h₀*q+1)<=H):
  0< zzU v₀ w₀ q H+(r₀:ℤ)*ab q:=by
 let slope:ℤ:=(udw wY W s:ℤ)-(N:ℤ)*Jcl m s
 have nonnegative:0<=slope:=by dsimp only[slope];rw[a8.1,a9.1];decide +kernel
 have changeH:zzU v₀ w₀ q H+(r₀:ℤ)*ab q=zzU v₀ w₀ q ((h₀*q+1))+(r₀:ℤ)*ab q+slope*((H:ℤ)-((h₀*q+1):ℕ)):=by
  unfold zzU slope JXB JXx
  push_cast
  ring
 rw[changeH]
 exact add_pos_of_pos_of_nonneg start
  (mul_nonneg nonnegative (sub_nonneg.mpr (by exact_mod_cast high)))
private theorem b9 {q j:ℕ} (hq:q=1\/q=2) (hj:j<=3):
  JXx (m-2) (s-1) q (delay q)-JXx (m-j) (s-1) q (delay q)<=
   (if j=3 then ab q else 0)
   - (if j=0 then 2*ab q else 0)-(if j=1 then ab q else 0):=by
 rcases hq with rfl|rfl<;>interval_cases j<;>
  simp only[JXx,aK.1,aK.2,aL.1,aL.2,ump.1,ump.2,a7.1,a7.2] <;> decide +kernel
private theorem aj {q H WF:ℕ} (r₀:ℤ) (w₀:ℕ)
  (start:0<zzU 0 w₀ q (40*q+1)+(r₀:ℤ)*ab q)
  (hq:q=1\/q=2) (high:40*q+1<=H) (wf:w₀<=WF) (k:I->ℕ) (hk:∀ i,k i<=3)
  (short:r₀+((Finset.univ.filter fun i=> k i=3).card:ℤ)<=
   2*((Finset.univ.filter fun i=> k i=0).card:ℤ)+(Finset.univ.filter fun i=> k i=1).card):
  (∑ i,(JXx (mult m 0 (k i)) s q (H+delay q)-
   JXx (mult m 0 (k i)-k i) (s-1) q (H+delay q-H)))<
   JXB wY W s q (H+delay q)-JXB wY (W-WF) (s-1) q (H+delay q-H):=by
 have ht:H+delay q-H=delay q:=by omega
 have mi (i:I):mult m 0 (k i)=m:=by simp[mult]
 simp only[ht,mi]
 let a:=JXx m s q (H+delay q)-JXx (m-2) (s-1) q (delay q)
 let c:=ab q
 have cp:0<=c:=by rcases hq with rfl|rfl<;>decide +kernel
 have site (i:I):
   JXx m s q (H+delay q)-JXx (m-k i) (s-1) q (delay q)<=
    a+(if k i=3 then c else 0)-(if k i=0 then 2*c else 0)-(if k i=1 then c else 0):=by
  have hh:=b9 hq (hk i)
  dsimp only[a,c]
  linarith only[hh]
 have total:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i (_:i∈(Finset.univ:Finset I))=> site i)
 conv_rhs at total =>
  rw[Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
   ←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_filter]
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card] at total
 have rpay:=mul_le_mul_of_nonneg_right short cp
 have bound:(∑ i:I,(JXx m s q (H+delay q)-JXx (m-k i) (s-1) q (delay q)))<=
   (N:ℤ)*a-(r₀:ℤ)*c:=by
  linarith only[total,rpay]
 have fcap:q*((W-w₀)/(wY-1))<=delay q+1:=
  ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W w₀))).trans
   (Nat.mul_le_mul_left q (le_max_left _ _))).trans (Nat.le_succ _)
 have cofactor:=zzV (w:=wY) (xWt:=W-WF) (yWt:=W-w₀) (d:=s-1) (q:=q) (T:=delay q)
  (by decide) (Nat.sub_le_sub_left wf W) fcap
 have surplus:=b7 0 w₀ 40 r₀ start hq high
 unfold zzU at surplus
 dsimp only[a,c] at bound
 push_cast at surplus
 linarith only[bound,cofactor,surplus]
private theorem aM {q:ℕ} (hq:q=1\/q=2):
  0<zzU 0 5242874 q (40*q+1)+(106624:ℤ)*ab q:=by
 simp only[zzU,JXB,JXx,a8.1,a8.2,aJ.1,aJ.2,a9.1,a9.2,ump.1,ump.2,a7.1,a7.2]
 rcases hq with rfl|rfl<;>decide +kernel
private theorem aN {q:ℕ} (hq:q=1\/q=2):
  0<zzU 0 5266027 q (40*q+1)+(93196:ℤ)*ab q:=by
 simp only[zzU,JXB,JXx,a8.1,a8.2,aq.1,aq.2,a9.1,a9.2,ump.1,ump.2,a7.1,a7.2]
 rcases hq with rfl|rfl<;>decide +kernel
private theorem aO {q:ℕ} (hq:q=1\/q=2):
  0<zzU 0 5292883 q (40*q+1)+(77621:ℤ)*ab q:=by
 simp only[zzU,JXB,JXx,a8.1,a8.2,av.1,av.2,a9.1,a9.2,ump.1,ump.2,a7.1,a7.2]
 rcases hq with rfl|rfl<;>decide +kernel
private theorem aP {q:ℕ} (hq:q=1\/q=2):
  0<zzU 0 5324033 q (40*q+1)+(59555:ℤ)*ab q:=by
 simp only[zzU,JXB,JXx,a8.1,a8.2,aw.1,aw.2,a9.1,a9.2,ump.1,ump.2,a7.1,a7.2]
 rcases hq with rfl|rfl<;>decide +kernel
private theorem aQ {q:ℕ} (hq:q=1\/q=2):
  0<zzU 0 5360165 q (40*q+1)+(38600:ℤ)*ab q:=by
 simp only[zzU,JXB,JXx,a8.1,a8.2,aA.1,aA.2,a9.1,a9.2,ump.1,ump.2,a7.1,a7.2]
 rcases hq with rfl|rfl<;>decide +kernel
private theorem aR {q:ℕ} (hq:q=1\/q=2):
  0<zzU 0 5402075 q (40*q+1)+(14295:ℤ)*ab q:=by
 simp only[zzU,JXB,JXx,a8.1,a8.2,aB.1,aB.2,a9.1,a9.2,ump.1,ump.2,a7.1,a7.2]
 rcases hq with rfl|rfl<;>decide +kernel
private theorem aS {q:ℕ} (hq:q=1\/q=2):
  0<zzU 0 5450685 q (40*q+1)+(-13897:ℤ)*ab q:=by
 simp only[zzU,JXB,JXx,a8.1,a8.2,aC.1,aC.2,a9.1,a9.2,ump.1,ump.2,a7.1,a7.2]
 rcases hq with rfl|rfl<;>decide +kernel
private theorem aT {q:ℕ} (hq:q=1\/q=2):
  0<zzU 0 5507069 q (40*q+1)+(-46597:ℤ)*ab q:=by
 simp only[zzU,JXB,JXx,a8.1,a8.2,aD.1,aD.2,a9.1,a9.2,ump.1,ump.2,a7.1,a7.2]
 rcases hq with rfl|rfl<;>decide +kernel
private theorem aU {q:ℕ} (hq:q=1\/q=2):
  0<zzU 0 5572469 q (40*q+1)+(-84525:ℤ)*ab q:=by
 simp only[zzU,JXB,JXx,a8.1,a8.2,aF.1,aF.2,a9.1,a9.2,ump.1,ump.2,a7.1,a7.2]
 rcases hq with rfl|rfl<;>decide +kernel
private theorem aG {q:ℕ} (hq:q=1\/q=2):
  0<zzU 0 5648325 q (40*q+1)+(-128518:ℤ)*ab q:=by
 simp only[zzU,JXB,JXx,a8.1,a8.2,al.1,al.2,a9.1,a9.2,ump.1,ump.2,a7.1,a7.2]
 rcases hq with rfl|rfl<;>decide +kernel
private theorem aH {q:ℕ} (hq:q=1\/q=2):
  0<zzU 0 5736311 q (40*q+1)+(-179545:ℤ)*ab q:=by
 simp only[zzU,JXB,JXx,a8.1,a8.2,am.1,am.2,a9.1,a9.2,ump.1,ump.2,a7.1,a7.2]
 rcases hq with rfl|rfl<;>decide +kernel
private theorem aI {q:ℕ} (hq:q=1\/q=2):
  0<zzU 0 5838365 q (40*q+1)+(-238731:ℤ)*ab q:=by
 simp only[zzU,JXB,JXx,a8.1,a8.2,ao.1,ao.2,a9.1,a9.2,ump.1,ump.2,a7.1,a7.2]
 rcases hq with rfl|rfl<;>decide +kernel
theorem Kbd {u₀ u₁:I->K} {q:ℕ}
  (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F<=1902)
  (lo:5242874<=f.WF) (hi:f.WF<=5872020) (high:(40*q+1)<=mixed q f.F)
  (short:236400+2*(Finset.univ.filter fun i=> f.k i=3).card<=f.WF-5242874+4*(Finset.univ.filter fun i=> f.k i=0).card+
   2*(Finset.univ.filter fun i=> f.k i=1).card)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY) (many: ∀ z∈S,A<=(Az z).card)
  (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (onF: ∀ z∈S,Jsy (ubu f.F z) (P z)=0)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  S.card<0x29a5b1999af28000:=by
 have qpos:1<=q:=by omega
 have hk i:=BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have budget :
  (∑ i,(JXx (mult m 0 (f.k i)) s q (mixed q f.F+delay q)-
   JXx (mult m 0 (f.k i)-f.k i) (s-1) q (mixed q f.F+delay q-mixed q f.F)))<
   JXB wY W s q (mixed q f.F+delay q)-JXB wY (W-f.WF) (s-1) q (mixed q f.F+delay q-mixed q f.F):=by
  by_cases h1:f.WF<5266027
  ·exact aj (106624) 5242874 (aM hq) hq high (by omega) f.k hk (by omega)
  by_cases h2:f.WF<5292883
  ·exact aj (93196) 5266027 (aN hq) hq high (by omega) f.k hk (by omega)
  by_cases h3:f.WF<5324033
  ·exact aj (77621) 5292883 (aO hq) hq high (by omega) f.k hk (by omega)
  by_cases h4:f.WF<5360165
  ·exact aj (59555) 5324033 (aP hq) hq high (by omega) f.k hk (by omega)
  by_cases h5:f.WF<5402075
  ·exact aj (38600) 5360165 (aQ hq) hq high (by omega) f.k hk (by omega)
  by_cases h6:f.WF<5450685
  ·exact aj (14295) 5402075 (aR hq) hq high (by omega) f.k hk (by omega)
  by_cases h7:f.WF<5507069
  ·exact aj (-13897) 5450685 (aS hq) hq high (by omega) f.k hk (by omega)
  by_cases h8:f.WF<5572469
  ·exact aj (-46597) 5507069 (aT hq) hq high (by omega) f.k hk (by omega)
  by_cases h9:f.WF<5648325
  ·exact aj (-84525) 5572469 (aU hq) hq high (by omega) f.k hk (by omega)
  by_cases h10:f.WF<5736311
  ·exact aj (-128518) 5648325 (aG hq) hq high (by omega) f.k hk (by omega)
  by_cases h11:f.WF<5838365
  ·exact aj (-179545) 5736311 (aH hq) hq high (by omega) f.k hk (by omega)
  exact aj (-238731) 5838365 (aI hq) hq high (by omega) f.k hk (by omega)
 have wc:q*(W/(wY-1))<=delay q+1:=
  (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
 have mc:q*(s+2*m)<=delay q+1:=
  (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
 apply (Nat.cast_lt (α:=ℚ)).mp
 refine lt_of_le_of_lt ?_ (aW hq)
 refine le_trans ?_ (aV hq)
 exact aX qpos f seed m s W (delay q) ap hi (by decide) wc mc
  (by decide +kernel) budget S P Az deg many agree onF bad
