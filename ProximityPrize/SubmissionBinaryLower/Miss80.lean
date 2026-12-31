import ProximityPrize.SubmissionBinaryLower.Lift80
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.UgZAFuCore
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
open UgZCore UgZUtiCore
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem liftSum(p q x y a b c d:ℕ)(i:ℤ)
 (t:(x:ℤ)-y<=i)(m:2*(2*(a:ℤ)-b)+2*((p:ℤ)-q+i)<2*(2*(c:ℤ)-d)):
 p+x+d+2*a<2*c+b+q+y:=by omega
private theorem hAeq:A=1476501:=rfl
private theorem hApos:0 < 1476501:=by decide+kernel
private theorem hwYsub:(wY-1:ℕ)=1048574:=by decide+kernel
private theorem hwY1:1 < wY:=by decide+kernel
private theorem charge_gap(wf:ℕ)(k:I->ℕ)(Az:Finset I) :
    (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
  classical
  have hsum:(∑ i∈Az,ucU.charge (k i)) =
      (((Az.filter fun i=>k i=1).card+3*(Az.filter fun i=>k i=2).card +
        5*(Az.filter fun i=>3<=k i).card:ℕ):ℤ) -
      ((Az.filter fun i=>k i=0).card:ℤ):=by
    have term (i:I):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
        (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0) -
        (if k i=0 then 1 else 0):=by
      unfold ucU.charge;split_ifs<;>omega
    simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
      Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
    push_cast;ring
  unfold G_val;rw [hsum];ring
private theorem ugs(c:Cfg)(hb:1<=c.b){u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
    (Az:Finset I)(many:A<=Az.card)(forced:three f⊆Az) :
    c.weight f < ∑ i:I,if i∈Az then 2*c.primaryDepth f i else 2*c.missDepth f i:=by
  classical
  have split (i:I) :
      (if i∈Az then 2*c.primaryDepth f i else 2*c.missDepth f i) =
       (if i∈Az then 2*c.b else 0) +
       (if i∈regular f then 2*c.r else 0) +
       (if i∈three f then 2*c.t else 0) +
       (if i∈excTwo f then 2*c.e else 0):=by
    by_cases hA:i∈Az
    · by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f<;>
       simp only[hA,hR,hT,hE,ite_true,ite_false,Cfg.primaryDepth]<;>ring
    · have nt:i ∉ three f:=fun ht=>hA (forced ht)
      by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f<;>
       simp only[hA,hR,nt,hE,ite_true,ite_false,Cfg.missDepth]<;>ring
  have hsum (S:Finset I)(k:ℕ):(∑ i:I,if i∈S then k else 0)=S.card*k:=by
    rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
  simp only[split,Finset.sum_add_distrib,hsum]
  unfold Cfg.weight;rw [hAeq] at many ⊢
  have hba:c.b*1476501<=c.b*Az.card:=Nat.mul_le_mul_left c.b many
  have hpos:1<=c.b*1476501:=Nat.mul_pos hb hApos
  have hmA:Az.card*(2*c.b)=2*(c.b*Az.card):=by ring
  have hmR:(regular f).card*(2*c.r)=2*(c.r*(regular f).card):=by ring
  have hmT:(three f).card*(2*c.t)=2*(c.t*(three f).card):=by ring
  have hmE:(excTwo f).card*(2*c.e)=2*(c.e*(excTwo f).card):=by ring
  rw [hmA,hmR,hmT,hmE]
  exact(fun bA bAz rR tT eE (h1:bA<=bAz)(h2:1<=bA) =>
    (by omega:2*(bA+rR+tT+eE)-1 < 2*bAz+2*rR+2*tT+2*eE))
    _ _ _ _ _ hba hpos
private theorem order_at(b s k r t e l:ℕ)(hk:k<=3)
  (eq:resultantOrder (b+r+t+e) k s<=l+2*r) :
  (2*(b:ℤ))+2*t+2*e+s*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp [resultantOrder] at eq ⊢<;>omega
private theorem missing80{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}{z:K}
    {P:K[X]}{Az:Finset I}(d:NativeAt f z P Az) :
    (exceptionalCount f:ℤ)-((Az∩excTwo f).card:ℤ)<=G_val f.WF f.k Az:=by
  classical
  let M:=excTwo f \ Az
  let m:I→ℕ:=fun i=>if i∈Az then 2*f.k i-1 else 1
  have dv (i:I)(h:i∈Az∪M):
      (Polynomial.X-Polynomial.C (BinaryIRSProfile.domain i))^m i∣d.D.f1.eval d.D.P:=by
    by_cases hi:i∈Az
    ·rw[show m i=2*f.k i-1 from if_pos hi,<-d.orders]
     exact d.D.uABc i (d.fitSet.symm ▸ hi)
    ·have he:=((Finset.mem_filter.mp (Finset.mem_sdiff.mp
       ((Finset.mem_union.mp h).resolve_left hi)).1).2).2
     have hz:=(d.slopeFibre i).mpr he
     rw[show m i=1 from if_neg hi,pow_one]
     apply dvd_iff_isRoot.mpr
     change (evalRingHom (BinaryIRSProfile.domain i)) (d.D.f1.eval d.D.P)=0
     rw[<-Polynomial.eval_map_apply,hz,eval_zero]
  have tot:=(utE (Az∪M) BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
    (d.D.f1.eval d.D.P) d.D.u0K m dv).trans d.D.uAGb
  have dis:Disjoint Az M:=Finset.disjoint_left.mpr fun _ a b=>(Finset.mem_sdiff.mp b).2 a
  have mm:∑ i∈M,m i=M.card:=by
    calc
      _ = ∑ _i∈M,(1:ℕ):=Finset.sum_congr rfl fun i h=>if_neg (Finset.mem_sdiff.mp h).2
      _=_:=by simp
  rw[Finset.sum_union dis,mm,d.weight] at tot
  have aa:(∑ i∈Az,ucU.charge (f.k i))<=((∑ i∈Az,m i:ℕ):ℤ):=by
    rw[Nat.cast_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw[show m i=2*f.k i-1 from if_pos hi]
    unfold ucU.charge
    omega
  have count80:M.card+(Az∩excTwo f).card=exceptionalCount f:=by
    rw[Finset.inter_comm,<-ud4 f]
    exact Finset.card_sdiff_add_card_inter _ _
  have lo:=d.D.hWF_lo
  rw[d.weight] at lo
  rw[<-charge_gap]
  unfold wY at lo tot ⊢
  omega
private lemma ufv80(c:Cfg)(hb:1<=c.b)(D:ℕ)
    {u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}{Q:BiPoly (Polynomial K)}
    {Az:Finset I}(j : ∀ i,f.k i<=3)(o:three f⊆Az)(aa:(excTwo f).card<=296264)(wt:ubm Q wY+2*c.r*(regular f).card<=c.weight f+c.s*(f.WF-(wY-1)))(y : ∀ i,resultantOrder (c.primaryDepth f i) (f.k i) c.s <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*c.r else 0))(g:2*(c.e:ℤ)*((exceptionalCount f:ℤ)-((Az∩excTwo f).card:ℤ))+c.s*G_val f.WF f.k Az<=(D:ℤ)+1)(ab:A<=Az.card) :
    (ubm Q wY:ℤ) -
     (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
     2*(c.b:ℤ)*((Az.card:ℤ)-(A:ℤ))<=D:=by
  classical
  have z (i:I) :
      (2*(c.b:ℤ))+(if i∈three f then (2*(c.t:ℤ)) else 0) +
       (if i∈excTwo f then (2*(c.e:ℤ)) else 0)+(c.s:ℤ)*(2*(f.k i:ℤ)-1) <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have h:=order_at c.b c.s (f.k i) (if i∈regular f then c.r else 0)
      (if i∈three f then c.t else 0) (if i∈excTwo f then c.e else 0)
      (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (j i)
      (by simpa only[Cfg.primaryDepth,mul_ite,mul_zero] using y i)
    push_cast [mul_ite,mul_zero] at h ⊢
    split_ifs at h ⊢<;>linarith
  have a:=Finset.sum_le_sum (s:=Az) (fun i _=>z i)
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    <- Finset.sum_filter,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr o,
    Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at a
  simp only[nsmul_eq_mul] at a
  have n:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i) :=
    (charge_gap f.WF f.k Az).symm
  have w:(∑ i∈Az,ucU.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
    apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (j i)]
  rw[w,hwYsub] at n
  have wI:(ubm Q wY:ℤ)+2*(c.r:ℤ)*((regular f).card:ℤ) <=
      2*((c.b:ℤ)*1476501+c.r*((regular f).card:ℤ)+c.t*((three f).card:ℤ) +
        c.e*((excTwo f).card:ℤ))-1+c.s*((f.WF:ℤ)-1048574):=by
    have h:=Int.ofNat_le.mpr wt;have m:=f.lower;rw[hwYsub] at h m
    have x:1<=2*(c.b*1476501+c.r*(regular f).card+c.t*(three f).card+c.e*(excTwo f).card) :=
      Nat.le_trans (Nat.mul_pos hb hApos) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_left _ (by decide)))))
    have hW:(c.weight f:ℤ)=2*((c.b:ℤ)*1476501+c.r*((regular f).card:ℤ) +
        c.t*((three f).card:ℤ)+c.e*((excTwo f).card:ℤ))-1:=by
      unfold Cfg.weight;rw[hAeq,Nat.cast_sub x];push_cast;ring
    push_cast [Nat.cast_sub m] at h;linarith only[h,hW]
  have l:=congrArg (fun G:ℤ=>(c.s:ℤ)*G) n
  rw[<- ud4 f] at g;have d:(0:ℤ)<=((Az∩excTwo f).card:ℤ)*(2*(c.e:ℤ)):=by positivity
  have p:(Az.card:ℤ)*(2*(c.b:ℤ))=2*(c.b:ℤ)*(Az.card:ℤ):=by ring
  have v:((three f).card:ℤ)*(2*(c.t:ℤ))=2*(c.t:ℤ)*((three f).card:ℤ):=by ring
  rw[hAeq];push_cast at a l d ⊢
  linarith only[wI,a,l,d,g,p,v]
theorem finish80Miss{c:Cfg}(cert:Cert c){u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
    (f:Model u₀ u₁ q)(window:ResidualWindow f)(kcap : ∀ i,f.k i<=3)(hi:f.WF<=5675552)
    (S:Finset K)(P:K->K[X])(Az:K->Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z) < 86001)
    (W D budget:ℕ)(price:CapWitness)
    (paid:uhe.allowance c.b c.pDeg W D q (c.pSeed1*q) (budget*q) price=true)
    (weight78:2*((c.b:ℤ)*1476501+c.t*(count f.k 3:ℤ)+c.e*(exceptionalCount f:ℤ))-1 +
      c.s*((f.WF:ℤ)-1048574)<=W)
    (gap78:(2*(c.e:ℤ)+c.s)*86000<=(D:ℤ)+1)
    (Q:BiPoly (Polynomial K))(E:Finset K)
    (proper:Q≠0)(qcap:Q.natDegree<=c.J+4*c.s)
    (ec:E.card<=Fintype.card (Fin (regular f).card)*mixed q f.F)
    (sc : ∀ j a,((Q.coeff j).coeff a).natDegree<=c.aux1*q+c.s*mixed q f.F)
    (wt:ubm Q wY+2*c.r*(regular f).card<=c.weight f+c.s*(f.WF-(wY-1)))
    (ordQ : ∀ i,resultantOrder (c.primaryDepth f i) (f.k i) c.s <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*c.r else 0))
    (capQ : ∀ z ∉ E, ∀ (P₀:K[X])(fits:Finset I),P₀.natDegree<=wY->evalContact (ubu f.F z) P₀=0 ->
      (∀ i,i∈fits↔P₀.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
      c.weight f < (∑ i,if i∈fits then 2*c.primaryDepth f i else 2*c.missDepth f i) ->
      BCHKSSubstitutionVanish.triEval Q z P₀=0) :
    FamilyPayment u₀ u₁ q S P Az (budget*q+2097152*(42*q)):=by
  classical
  have ok:=of_decide_eq_true cert.hok
  have hb:1<=c.b:=ok.1
  have hseed1:c.aux1+c.s*42<=c.pSeed1:=ok.2.2.2.2.2.2.2.2.2.2.2.1
  have hpDeg:c.J+4*c.s<=c.pDeg:=ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpWt:=ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpGap:=ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have height:mixed q f.F<=42*q:=window.height
  have hexc:(excTwo f).card<=296264:=by
    have hc:=window.charge;unfold uc1.charge at hc;rw [ue9]
    exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
  obtain⟨_,h3⟩ := ugn f kcap
  have rcard:(regular f).card<=2097152:=by
    have:=Finset.card_le_univ (regular f);rw [BinaryLargeGap.index_card] at this;exact this
  rw [Fintype.card_fin] at ec
  have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
  have upper : ∀ j a,((Q.coeff j).coeff a).natDegree<=c.pSeed1*q:=fun j a=>by
    have h1:=sc j a
    have h2:c.s*mixed q f.F<=c.s*(42*q):=Nat.mul_le_mul_left c.s height
    have h3':(c.aux1+c.s*42)*q<=c.pSeed1*q:=Nat.mul_le_mul_right q hseed1
    have h4:c.aux1*q+c.s*(42*q)=(c.aux1+c.s*42)*q:=by ring
    omega
  have hcharge:(excTwo f).card+3*(three f).card<=296264:=by
    rw [ue9,h3]
    have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
    rw [he];have ch:=window.charge;unfold uc1.charge at ch;omega
  have wI:(ubm Q wY:ℤ)+2*(c.r:ℤ)*((regular f).card:ℤ) <=
      2*((c.b:ℤ)*1476501+c.r*((regular f).card:ℤ)+c.t*((three f).card:ℤ) +
        c.e*((excTwo f).card:ℤ))-1+c.s*((f.WF:ℤ)-1048574):=by
    have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw [hwYsub] at h hwf
    have hpos:1<=2*(c.b*1476501+c.r*(regular f).card+c.t*(three f).card+c.e*(excTwo f).card) :=
      Nat.le_trans (Nat.mul_pos hb hApos) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_left _ (by decide)))))
    have hW:(c.weight f:ℤ)=2*((c.b:ℤ)*1476501+c.r*((regular f).card:ℤ) +
        c.t*((three f).card:ℤ)+c.e*((excTwo f).card:ℤ))-1:=by
      unfold Cfg.weight;rw [hAeq,Nat.cast_sub hpos];push_cast;ring
    push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
  rw [<- h3, <- ud4 f] at weight78
  have qw:ubm Q wY<=W:=by
    apply Int.ofNat_le.mp;linarith only[wI,weight78]
  have forced (z:K)(hz:z∈S):three f⊆Az z:=by
    obtain⟨dz⟩ := native z hz;intro i hi'
    rw [<- dz.fitSet];apply dz.forcedFits i;rw [dz.orders];exact three_mem f hi'
  have roots : ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
    intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain⟨dz⟩ := native z hzS
    have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
    have root:evalContact (ubu f.F z) (P z)=0:=by
      rw [<- dz.message, <- dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
    have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
      rw [ubx.udz, <- dz.fitSet,dz.fullFits,dz.message,dz.received]
    have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
    exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit (ugs c hb f (Az z) many (forced z hzS))
  have deficit (z:K)(hz:z∈S \ E) :
      (ubm Q wY:ℤ)-(∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
      2*(c.b:ℤ)*((Az z).card-(A:ℤ))<=D :=
    by
      have hzS:=(Finset.mem_sdiff.mp hz).1
      obtain⟨dz⟩ := native z hzS
      have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
      refine ufv80 c hb D kcap (forced z hzS) hexc wt ordQ ?_ many
      have g:G_val f.WF f.k (Az z)<=86000:=by have:=gap z hzS;omega
      have mg:=mul_le_mul_of_nonneg_left g (Int.natCast_nonneg c.s)
      have a:=mul_le_mul_of_nonneg_left ((missing80 dz).trans g) (show (0:ℤ)<=2*c.e by positivity)
      rw[add_mul] at gap78
      exact(add_le_add a mg).trans gap78
  let cost:=budget*q
  have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost :=
    SliceTicket.lineOrder Q c.b c.pDeg (c.pSeed1*q) W D
      price paid proper (qcap.trans hpDeg) upper qw roots deficit
  refine⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset, ?_,fun _=>ticket, ?_⟩
  . intro z hz
    by_cases zz:z∈E
    . exact Finset.mem_union_left _ zz
    . exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
  . rw [Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
theorem ugZLiftMiss{c:Cfg}(cert:Cert c)(htight:c.isTight=false)(hr:c.r=0)(hstep:c.excStep=2)
    {u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
    (f:Model u₀ u₁ q)(window:ResidualWindow f)
    (kcap : ∀ i,f.k i<=3)(hi:f.WF<=5675552)(_n3:(three f).card<=98754)
    (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
    (S:Finset K)(P:K->K[X])(Az:K->Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z) < 86001)
    (W D budget:ℕ)(price:CapWitness)
    (paid:uhe.allowance c.b c.pDeg W D q (c.pSeed1*q) (budget*q) price=true)
    (weight78:2*((c.b:ℤ)*1476501+c.t*(count f.k 3:ℤ)+c.e*(exceptionalCount f:ℤ))-1 +
      c.s*((f.WF:ℤ)-1048574)<=W)
    (gap78:(2*(c.e:ℤ)+c.s)*86000<=(D:ℤ)+1)
    (pass:c.passLift q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (budget*q+2097152*(42*q)):=by
  classical
  have ok:=of_decide_eq_true cert.hok
  have hs1:1<=c.s:=by omega
  have hJs2:2<=c.J+c.s:=by omega
  let H:=mixed q f.F;let h:=seedDegree d;let T:=c.aux1*q
  obtain⟨hT,hw,n,hbud⟩:=liftBudget cert hq f window kcap hi d red pass
  have hr0:c.regFee=0:=by simp[Cfg.regFee,feeRows,hr]
  simp only[hr0,htight,Bool.false_eq_true,↓reduceIte,Nat.cast_zero,zero_mul,sub_zero,mul_zero,add_zero,<-Nat.cast_sum] at hbud
  have td:=(tail_debt_uti c hstep hJs2 (excTwo f).card T H hT).trans_eq (by rw [ud4])
  obtain⟨e,emem,eonto⟩:=uex (excTwo f)
  choose L Ln Lb Lf using fun i=>exc_tail c f le_rfl (e i) (emem i)
  have mark (i:I)(non:c.missDepth f i≠0):∃j,e j=i/\c.e=c.missDepth f i:=by
    by_cases he:i∈excTwo f
    .obtain⟨j,hj⟩:=eonto i he
     exact⟨j,hj,(exc_site c f i he).2.2.symm⟩
    .simp[Cfg.missDepth,he,hr] at non
  have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  have hfw:wdeg wY f.F<=c.weight f:=f.fw.le.trans hw
  have hj:4<=c.J:=by omega
  obtain⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=liftInterp
    (n:=n) (T:=T) (H:=H) (J:=c.J) (JB:=c.J+c.s) (by decide:1<wY) hs1 hT le_rfl
    BinaryIRSProfile.domain (linePow u₀ u₁ q) e f.k (c.primaryDepth f) (c.missDepth f)
    (fun _=>c.e) (fun _=>3) hj mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
    d red.1 red.2.1 cd hfw
    L (fun _=>2) (fun _=>hJs2) Ln (fun _=>by decide) Lb Lf (fun j=>(exc_site c f (e j) (emem j)).2.1) (by
      rw[f.fw,show c.weight f+2*n-f.WF=c.weight f-f.WF+2*n by omega,
        show c.weight f+2*n+2*n-f.WF=c.weight f-f.WF+2*n+2*n by omega]
      exact liftSum _ _ _ _ _ _ _ _ _ td hbud)
  refine finish80Miss cert hq f window kcap hi S P Az native gap W D budget price paid weight78 gap78 Q E proper qcap
    (ec.trans (Nat.zero_le _)) sc ?_ ?_ capQ
  .simpa only [hr,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using wt
  .intro i
   exact(ordQ i).trans (Nat.le_add_right _ _)
end ProximityPrize.SubmissionBinaryLower.UgZAFuCore
