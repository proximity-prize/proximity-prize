import ProximityPrize.SubmissionBinaryLower.Lift80
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ass
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW (TB MY qJ)
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
open sN ctB
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open a8i
private lemma eyE(p q x y a b c d:ℕ)(i j k:ℤ)
 (t:(x:ℤ)-y+j*k<=i)(m:2*(2*(a:ℤ)-b)+2*((p:ℤ)-q+i)-2*j*k<2*(2*(c:ℤ)-d)):
 p+x+d+2*a<2*c+b+q+y:=by zify;linarith only[t,m]
private lemma aY5:A=1476421:=rfl
private lemma aRx:0 < 1476421:=by decide+kernel
private lemma bgT:(wY-1:ℕ)=1048574:=by decide+kernel
private lemma hwY1:1 < wY:=by decide+kernel
private lemma aWv(wf:ℕ)(k:I->ℕ)(Az:Finset I):
    (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
  classical
  have a:(∑ i∈Az,ucU.charge (k i)) =
      (((Az.filter fun i=>k i=1).card+3*(Az.filter fun i=>k i=2).card +
        5*(Az.filter fun i=>3<=k i).card:ℕ):ℤ) -
      ((Az.filter fun i=>k i=0).card:ℤ):=by
    have b (i:I):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
        (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0) -
        (if k i=0 then 1 else 0):=by
      unfold ucU.charge;split_ifs<;>omega
    simp only[b,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
      Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
    push_cast;ring
  unfold G_val;rw[a];ring
private lemma ugs(c:qZ)(E:1<=c.b){l m:I->K}{q:ℕ}(f:Model l m q)
    (Az:Finset I)(d:A<=Az.card)(a:three f⊆Az):
    c.weight f < ∑ i:I,if i∈Az then 2*c.Ie f i else 2*c.abZ f i:=by
  classical
  have split (i:I):
      (if i∈Az then 2*c.Ie f i else 2*c.abZ f i) =
       (if i∈Az then 2*c.b else 0) +
       (if i∈regular f then 2*c.r else 0) +
       (if i∈three f then 2*c.t else 0) +
       (if i∈OL f then 2*c.e else 0):=by
    by_cases o:i∈Az
    · by_cases s:i∈regular f<;>by_cases D:i∈three f<;>by_cases p:i∈OL f<;>
       simp only[o,s,D,p,ite_true,ite_false,qZ.Ie]<;>ring
    · have H:i ∉ three f:=fun G=>o (a G)
      by_cases s:i∈regular f<;>by_cases p:i∈OL f<;>
       simp only[o,s,H,p,ite_true,ite_false,qZ.abZ]<;>ring
  have j (S:Finset I)(k:ℕ):(∑ i:I,if i∈S then k else 0)=S.card*k:=by
    rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
  simp only[split,Finset.sum_add_distrib,j]
  unfold qZ.weight;rw[aY5] at d ⊢
  have u:c.b*1476421<=c.b*Az.card:=Nat.mul_le_mul_left c.b d
  have h:1<=c.b*1476421:=Nat.mul_pos E aRx
  have v:Az.card*(2*c.b)=2*(c.b*Az.card):=by ring
  have x:(regular f).card*(2*c.r)=2*(c.r*(regular f).card):=by ring
  have y:(three f).card*(2*c.t)=2*(c.t*(three f).card):=by ring
  have w:(OL f).card*(2*c.e)=2*(c.e*(OL f).card):=by ring
  rw[v,x,y,w]
  exact(fun n g B C z (h1:n<=g)(h2:1<=n) =>
    (by omega:2*(n+B+C+z)-1 < 2*g+2*B+2*C+2*z))
    _ _ _ _ _ u h
private lemma aHh(b s k r t e l:ℕ)(c:k<=3)
  (a:UL (b+r+t+e) k s<=l+2*r):
  (2*(b:ℤ))+2*t+2*e+s*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[UL] at a ⊢<;>omega
private lemma iGL{j l:I->K}{q:ℕ}{f:Model j l q}{z:K}
    {P:K[X]}{Az:Finset I}(d:Hz f z P Az):
    (tM f:ℤ)-((Az∩OL f).card:ℤ)<=G_val f.WF f.k Az:=by
  classical
  let M:=OL f \ Az
  let m:I->ℕ:=fun i=>if i∈Az then 2*f.k i-1 else 1
  have p (i:I)(h:i∈Az∪M):
      (Polynomial.X-Polynomial.C (BinaryIRSProfile.domain i))^m i∣d.D.f1.eval d.D.P:=by
    by_cases c:i∈Az
    ·rw[show m i=2*f.k i-1 from if_pos c,<-d.orders]
     exact d.D.cpb i (d.fitSet.symm ▸ c)
    ·have r:=((Finset.mem_filter.mp (Finset.mem_sdiff.mp
       ((Finset.mem_union.mp h).resolve_left c)).1).2).2
     have s:=(d.slopeFibre i).mpr r
     rw[show m i=1 from if_neg c,pow_one]
     apply dvd_iff_isRoot.mpr
     change (evalRingHom (BinaryIRSProfile.domain i)) (d.D.f1.eval d.D.P)=0
     rw[<-Polynomial.eval_map_apply,s,eval_zero]
  have g:=(utE (Az∪M) BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
    (d.D.f1.eval d.D.P) d.D.u0K m p).trans d.D.cMR
  have n:Disjoint Az M:=Finset.disjoint_left.mpr fun _ a b=>(Finset.mem_sdiff.mp b).2 a
  have t:∑ i∈M,m i=M.card:=by
    calc
      _ = ∑ _i∈M,(1:ℕ):=Finset.sum_congr rfl fun i h=>if_neg (Finset.mem_sdiff.mp h).2
      _=_:=by simp
  rw[Finset.sum_union n,t,d.weight] at g
  have u:(∑ i∈Az,ucU.charge (f.k i))<=((∑ i∈Az,m i:ℕ):ℤ):=by
    rw[Nat.cast_sum]
    apply Finset.sum_le_sum
    intro i c
    rw[show m i=2*f.k i-1 from if_pos c]
    unfold ucU.charge
    omega
  have e:M.card+(Az∩OL f).card=tM f:=by
    rw[Finset.inter_comm,<-ud4 f]
    exact Finset.card_sdiff_add_card_inter _ _
  have o:=d.D.hWF_lo
  rw[d.weight] at o
  rw[<-aWv]
  unfold wY at o g ⊢
  omega
private lemma jWE(c:qZ)(E:1<=c.b)(D:ℕ)
    {u B:I->K}{q:ℕ}{f:Model u B q}{Q:BiPoly (Polynomial K)}
    {Az:Finset I}(j: ∀ i,f.k i<=3)(o:three f⊆Az)(L:(OL f).card<=299639)(J:tG Q wY+2*c.r*(regular f).card<=c.weight f+c.s*(f.WF-(wY-1)))(y: ∀ i,UL (c.Ie f i) (f.k i) c.s <=
      Da Q (BinaryIRSProfile.domain i) (linePow u B q i)+(if i∈regular f then 2*c.r else 0))(g:2*(c.e:ℤ)*((tM f:ℤ)-((Az∩OL f).card:ℤ))+c.s*G_val f.WF f.k Az<=(D:ℤ)+1)(M:A<=Az.card):
    (tG Q wY:ℤ) -
     (∑ i∈Az,(Da Q (BinaryIRSProfile.domain i) (linePow u B q i):ℤ)) +
     2*(c.b:ℤ)*((Az.card:ℤ)-(A:ℤ))<=D:=by
  classical
  have z (i:I):
      (2*(c.b:ℤ))+(if i∈three f then (2*(c.t:ℤ)) else 0) +
       (if i∈OL f then (2*(c.e:ℤ)) else 0)+(c.s:ℤ)*(2*(f.k i:ℤ)-1) <=
      Da Q (BinaryIRSProfile.domain i) (linePow u B q i):=by
    have h:=aHh c.b c.s (f.k i) (if i∈regular f then c.r else 0)
      (if i∈three f then c.t else 0) (if i∈OL f then c.e else 0)
      (Da Q (BinaryIRSProfile.domain i) (linePow u B q i)) (j i)
      (by simpa only[qZ.Ie,mul_ite,mul_zero] using y i)
    push_cast [mul_ite,mul_zero] at h ⊢
    split_ifs at h ⊢<;>linarith
  have a:=Finset.sum_le_sum (s:=Az) (fun i _=>z i)
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    <- Finset.sum_filter,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr o,
    Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at a
  simp only[nsmul_eq_mul] at a
  have n:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
    (aWv f.WF f.k Az).symm
  have w:(∑ i∈Az,ucU.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
    apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (j i)]
  rw[w,bgT] at n
  have H:(tG Q wY:ℤ)+2*(c.r:ℤ)*((regular f).card:ℤ) <=
      2*((c.b:ℤ)*1476421+c.r*((regular f).card:ℤ)+c.t*((three f).card:ℤ) +
        c.e*((OL f).card:ℤ))-1+c.s*((f.WF:ℤ)-1048574):=by
    have h:=Int.ofNat_le.mpr J;have m:=f.lower;rw[bgT] at h m
    have x:1<=2*(c.b*1476421+c.r*(regular f).card+c.t*(three f).card+c.e*(OL f).card):=
      Nat.le_trans (Nat.mul_pos E aRx) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_left _ (by decide)))))
    have C:(c.weight f:ℤ)=2*((c.b:ℤ)*1476421+c.r*((regular f).card:ℤ) +
        c.t*((three f).card:ℤ)+c.e*((OL f).card:ℤ))-1:=by
      unfold qZ.weight;rw[aY5,Nat.cast_sub x];push_cast;ring
    push_cast [Nat.cast_sub m] at h;linarith only[h,C]
  have l:=congrArg (fun G:ℤ=>(c.s:ℤ)*G) n
  rw[<- ud4 f] at g;have d:(0:ℤ)<=((Az∩OL f).card:ℤ)*(2*(c.e:ℤ)):=by positivity
  have p:(Az.card:ℤ)*(2*(c.b:ℤ))=2*(c.b:ℤ)*(Az.card:ℤ):=by ring
  have v:((three f).card:ℤ)*(2*(c.t:ℤ))=2*(c.t:ℤ)*((three f).card:ℤ):=by ring
  rw[aY5];push_cast at a l d ⊢
  linarith only[H,a,l,d,g,p,v]
lemma ioB{c:qZ}(V:Cert c){d l:I->K}{q:ℕ}(hq:q=1\/q=2)
    (f:Model d l q)(p:Xo f)(M: ∀ i,f.k i<=3)(hi:f.WF<=5677590)
    (S:Finset K)(P:K->K[X])(Az:K->Finset I)
    (o: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
    (wj: ∀ z∈S,G_val f.WF f.k (Az z) < 86001)
    (W D n:ℕ)(B:aax)
    (paid:uhe.ail c.b c.pDeg W D q (c.pSeed1*q) (n*q) B=true)
    (m:2*((c.b:ℤ)*1476421+c.t*(count f.k 3:ℤ)+c.e*(tM f:ℤ))-1 +
      c.s*((f.WF:ℤ)-1048574)<=W)
    (x:(2*(c.e:ℤ)+c.s)*86000<=(D:ℤ)+1)
    (Q:BiPoly (Polynomial K))(E:Finset K)
    (G:Q≠0)(wf:Q.natDegree<=c.J+4*c.s)
    (ec:E.card<=Fintype.card (Fin (regular f).card)*mixed q f.F)
    (sc: ∀ j a,((Q.coeff j).coeff a).natDegree<=c.aux1*q+c.s*mixed q f.F)
    (wt:tG Q wY+2*c.r*(regular f).card<=c.weight f+c.s*(f.WF-(wY-1)))
    (we: ∀ i,UL (c.Ie f i) (f.k i) c.s <=
      Da Q (BinaryIRSProfile.domain i) (linePow d l q i)+(if i∈regular f then 2*c.r else 0))
    (U: ∀ z ∉ E, ∀ (P₀:K[X])(fits:Finset I),P₀.natDegree<=wY->evalContact (ubu f.F z) P₀=0 ->
      (∀ i,i∈fits↔P₀.eval (BinaryIRSProfile.domain i)=(linePow d l q i).eval z) ->
      c.weight f < (∑ i,if i∈fits then 2*c.Ie f i else 2*c.abZ f i) ->
      BCHKSSubstitutionVanish.triEval Q z P₀=0):
    PC d l q S P Az (n*q+2097152*(42*q)):=by
  classical
  have ok:=of_decide_eq_true V.hok
  have hb:1<=c.b:=ok.1
  have C:c.aux1+c.s*42<=c.pSeed1:=ok.2.2.2.2.2.2.2.2.2.2.2.1
  have N:c.J+4*c.s<=c.pDeg:=ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have wm:=ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have wl:=ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have height:mixed q f.F<=42*q:=p.height
  have wb:(OL f).card<=299639:=by
    have hc:=p.charge;unfold uc1.charge at hc;rw[ue9]
    exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
  obtain⟨_,h3⟩ := ugn f M
  have O:(regular f).card<=2097152:=by
    have:=Finset.card_le_univ (regular f);rw[ahk.ahW] at this;exact this
  rw[Fintype.card_fin] at ec
  have wh:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul O height)
  have T: ∀ j a,((Q.coeff j).coeff a).natDegree<=c.pSeed1*q:=fun j a=>by
    have h1:=sc j a
    have h2:c.s*mixed q f.F<=c.s*(42*q):=Nat.mul_le_mul_left c.s height
    have wn:(c.aux1+c.s*42)*q<=c.pSeed1*q:=Nat.mul_le_mul_right q C
    have h4:c.aux1*q+c.s*(42*q)=(c.aux1+c.s*42)*q:=by ring
    omega
  have wa:(OL f).card+3*(three f).card<=299639:=by
    rw[ue9,h3]
    have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
    rw[he];have ch:=p.charge;unfold uc1.charge at ch;omega
  have wI:(tG Q wY:ℤ)+2*(c.r:ℤ)*((regular f).card:ℤ) <=
      2*((c.b:ℤ)*1476421+c.r*((regular f).card:ℤ)+c.t*((three f).card:ℤ) +
        c.e*((OL f).card:ℤ))-1+c.s*((f.WF:ℤ)-1048574):=by
    have h:=Int.ofNat_le.mpr wt;have wd:=f.lower;rw[bgT] at h wd
    have wc:1<=2*(c.b*1476421+c.r*(regular f).card+c.t*(three f).card+c.e*(OL f).card):=
      Nat.le_trans (Nat.mul_pos hb aRx) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_left _ (by decide)))))
    have hW:(c.weight f:ℤ)=2*((c.b:ℤ)*1476421+c.r*((regular f).card:ℤ) +
        c.t*((three f).card:ℤ)+c.e*((OL f).card:ℤ))-1:=by
      unfold qZ.weight;rw[aY5,Nat.cast_sub wc];push_cast;ring
    push_cast [Nat.cast_sub wd] at h;linarith only[h,hW]
  rw[<- h3, <- ud4 f] at m
  have qw:tG Q wY<=W:=by
    apply Int.ofNat_le.mp;linarith only[wI,m]
  have forced (z:K)(L:z∈S):three f⊆Az z:=by
    obtain⟨dz⟩ := o z L;intro i wk
    rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact a5u f wk
  have R: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
    intro z L;have u:=(Finset.mem_sdiff.mp L).1;obtain⟨dz⟩ := o z u
    have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
    have wg:evalContact (ubu f.F z) (P z)=0:=by
      rw[<- dz.message, <- dz.aed];unfold lY.kA.F;exact dz.D.hFvan
    have wi (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow d l q i).eval z:=by
      rw[ubx.udz, <- dz.fitSet,dz.fullFits,dz.message,dz.received]
    have y:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
    exact U z (Finset.mem_sdiff.mp L).2 (P z) (Az z) pd wg wi (ugs c hb f (Az z) y (forced z u))
  have w (z:K)(L:z∈S \ E):
      (tG Q wY:ℤ)-(∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow d l q i):ℤ)) +
      2*(c.b:ℤ)*((Az z).card-(A:ℤ))<=D:=
    by
      have u:=(Finset.mem_sdiff.mp L).1
      obtain⟨dz⟩ := o z u
      have y:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
      refine jWE c hb D M (forced z u) wb wt we ?_ y
      have g:G_val f.WF f.k (Az z)<=86000:=by have:=wj z u;omega
      have mg:=mul_le_mul_of_nonneg_left g (Int.natCast_nonneg c.s)
      have a:=mul_le_mul_of_nonneg_left ((iGL dz).trans g) (show (0:ℤ)<=2*c.e by positivity)
      rw[add_mul] at x
      exact(add_le_add a mg).trans x
  let v:=n*q
  have H:adN d l q (S \ E) P Az v:=
    adN.lineOrder Q c.b c.pDeg (c.pSeed1*q) W D
      B paid G (wf.trans N) T qw R w
  refine⟨E,1,fun _=>S \ E,fun _=>v,fun _=>Finset.sdiff_subset, ?_,fun _=>H, ?_⟩
  . intro z L
    by_cases zz:z∈E
    . exact Finset.mem_union_left _ zz
    . exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨L,zz⟩⟩)
  . rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left wh v
lemma iun{c:qZ}(p:Cert c)(v:c.isTight=false)(V:c.r=0)(G:c.excStep=2)
    {g l:I->K}{q:ℕ}(hq:q=1\/q=2)
    (f:Model g l q)(m:Xo f)
    (A: ∀ i,f.k i<=3)(hi:f.WF<=5677590)(_n3:(three f).card<=99879)
    (d:K[X][X])(x:IsReduced ((f.F.coeff 1).coeff 4) d)
    (S:Finset K)(P:K->K[X])(Az:K->Finset I)
    (w: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
    (R: ∀ z∈S,G_val f.WF f.k (Az z) < 86001)
    (W D a:ℕ)(u:aax)
    (paid:uhe.ail c.b c.pDeg W D q (c.pSeed1*q) (a*q) u=true)
    (o:2*((c.b:ℤ)*1476421+c.t*(count f.k 3:ℤ)+c.e*(tM f:ℤ))-1 +
      c.s*((f.WF:ℤ)-1048574)<=W)
    (C:(2*(c.e:ℤ)+c.s)*86000<=(D:ℤ)+1)
    (O:c.gaB (2*(((OL f).filter (bNu f)).card:ℤ)*aeP c (c.aux1*q)) q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
    PC g l q S P Az (a*q+2097152*(42*q)):=by
  classical
  have ok:=of_decide_eq_true p.hok
  have wb:1<=c.s:=by omega
  have M:2<=c.J+c.s:=by omega
  let H:=mixed q f.F;let h:=TS d;let T:=c.aux1*q
  obtain⟨hT,hw,n,hbud⟩:=fOd _ p hq f m A hi d x O
  have wa:c.aPe=0:=by simp[qZ.aPe,MY,V]
  simp only[wa,v,Bool.false_eq_true,↓reduceIte,Nat.cast_zero,zero_mul,sub_zero,mul_zero,add_zero,<-Nat.cast_sum] at hbud
  let e:↥(OL f)->I:=Subtype.val
  have y (i:↥(OL f)):e i∈OL f:=i.property
  have B (i:I)(h:i∈OL f):∃ j,e j=i:=⟨⟨i,h⟩,rfl⟩
  choose L db st er Ln Lb he Lf sp kO using fun i:↥(OL f)=>f8Z c f le_rfl (e i) (y i)
  have hd (i:↥(OL f)):db i<=c.J+c.s:=by
   rcases kO i with ⟨dh,_⟩|⟨dh,_⟩|⟨dh,_⟩<;>omega
  have td:=dGO c G M T H hT (OL f) (bNu f) db st kO
  rw[ud4] at td
  have N (i:I)(non:c.abZ f i≠0):∃j,e j=i/\c.e=c.abZ f i:=by
    by_cases he:i∈OL f
    .obtain⟨j,hj⟩:=B i he
     exact⟨j,hj,(ax4 c f i he).2.2.symm⟩
    .simp[qZ.abZ,he,V] at non
  have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d x).1
  have U:wdeg wY f.F<=c.weight f:=f.fw.le.trans hw
  have hj:4<=c.J:=by omega
  obtain⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=fOe
    (n:=n) (T:=T) (H:=H) (J:=c.J) (JB:=c.J+c.s) (by decide:1<wY) wb hT le_rfl
    BinaryIRSProfile.domain (linePow g l q) e f.k (c.Ie f) (c.abZ f)
    (fun _=>c.e) er hj N f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF g l q)
    d x.1 x.2.1 cd U
    L db st sp hd Ln he Lb Lf (fun j=>(ax4 c f (e j) (y j)).2.1) (by
      rw[f.fw,show c.weight f+2*n-f.WF=c.weight f-f.WF+2*n by omega,
        show c.weight f+2*n+2*n-f.WF=c.weight f-f.WF+2*n+2*n by omega]
      exact eyE _ _ _ _ _ _ _ _ _ _ _ td hbud)
  refine ioB p hq f m A hi S P Az w R W D a u paid o C Q E proper qcap
    (ec.trans (Nat.zero_le _)) sc ?_ ?_ capQ
  .simpa only[V,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using wt
  .intro i
   exact(ordQ i).trans (Nat.le_add_right _ _)
