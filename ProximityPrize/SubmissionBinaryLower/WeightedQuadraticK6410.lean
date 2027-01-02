import ProximityPrize.SubmissionBinaryLower.Derivations68
import ProximityPrize.SubmissionBinaryLower.B6401KerD2
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.uzo
open Polynomial ubi BCHKSSubstitutionVanish
set_option maxHeartbeats 1500000
variable {K:Type*} [Field K] [Fintype K]
lemma count(p:BiPoly (Polynomial K))(t:p≠0)(h:ℕ)
  (cap: ∀ j a,((p.coeff j).coeff a).natDegree<=h)(E:Finset K)(k:E.card+h< Fintype.card K)
  (T:Finset (K[X]))(b: ∀ z∉E,∀ Q∈T,BCHKSSubstitutionVanish.triEval p z Q=0):
  T.card<=p.natDegree:=by
 classical
 let j:=p.natDegree
 let a:=(p.coeff j).natDegree
 let c:=(p.coeff j).coeff a
 have u:p.coeff j≠0:=by simpa only[j,coeff_natDegree] using leadingCoeff_ne_zero.mpr t
 have o:c≠0:=by simpa only[c,a,coeff_natDegree] using leadingCoeff_ne_zero.mpr u
 let d:=E∪c.roots.toFinset
 have w:d.card< Fintype.card K:=(Finset.card_union_le _ _).trans_lt
  ((Nat.add_le_add_left ((Multiset.toFinset_card_le _).trans ((card_roots' c).trans (cap j a))) _).trans_lt k)
 obtain⟨z,_,hz⟩:=Finset.exists_mem_notMem_of_card_lt_card (show d.card<(Finset.univ:Finset K).card by simpa using w)
 have x:z∉E:=fun r=>hz (Finset.mem_union_left _ r)
 have e:c.eval z≠0:=fun l=>hz (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots o).mpr l)))
 let q:=BCHKSSubstitutionVanish.aqI p z
 have v:q≠0:=by
  intro n
  have h:=congrArg (fun g:BiPoly K=>(g.coeff j).coeff a) n
  apply e
  simpa only[q,BCHKSSubstitutionVanish.aqI,coeff_map,coe_mapRingHom,coe_evalRingHom,coeff_zero,c] using h
 have m:T⊆q.roots.toFinset:=by
  intro f s
  rw[Multiset.mem_toFinset,mem_roots v]
  exact b z x f s
 calc
  T.card<=q.roots.toFinset.card:=Finset.card_le_card m
  _<=q.roots.card:=Multiset.toFinset_card_le _
  _<=q.natDegree:=card_roots' _
  _<=p.natDegree:=natDegree_map_le
end ProximityPrize.SubmissionBinaryLower.uzo
namespace ProximityPrize.SubmissionBinaryLower.up4
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq ukp NQ
open ukB (u1H usp)
open ucz uf8 uck ucK
open lK urK Fe.Gl BCHKSSubstitutionVanish
open ubx (A linePow ufs)
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
structure Model (u₀ u₁:I->K) where
 WF:ℕ
 fc:KerDIdx wY WF 2->K[X]
 F:ContactPoly (Polynomial K)
 eq:F=∑ e,cC (fc e)*ucS e.1
 weight:wdeg wY F=WF
 slope:F.natDegree=2
 invariant:contactDeriv F=0
 irreducible:Irreducible F
 lifted:Irreducible (adY F)
 k:I->ℕ
 ord: ∀ i,twOrdGE (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ 1 i) fc) (k i)
 exactOrd: ∀ i,∃ a b,a+b=k i/\acO (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ 1 i) fc) a b≠0
 lower:2*(wY-1)<=WF
end ProximityPrize.SubmissionBinaryLower.up4
end
namespace ProximityPrize.SubmissionBinaryLower.ukM
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq ukp NQ
open ukB (u1H usp)
open ucz uf8 uck ucK
open lK urK Fe.Gl BCHKSSubstitutionVanish
open ubx (linePow ufs)
open up4 (Model)
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def A:ℕ:=1476421
def mult(m d a k:ℕ):ℕ:=
 if a<2 then m else m-d+(a-min k a)*d
lemma azh(m d a k:ℕ)(b:d<=m):
  mult m d a k<=m+(a-1)*d:=by
 unfold mult
 split_ifs with h
 ·exact Nat.le_add_right _ _
 ·have c:a*d=(a-1)*d+d:=by
   calc
    a*d=(a-1+1)*d:=by rw[show a-1+1=a by omega]
    _=(a-1)*d+d:=by rw[Nat.add_mul,one_mul]
  have e:=Nat.mul_le_mul_right d (Nat.sub_le a (min k a))
  omega
lemma iGS(m d a k:ℕ)(b:d<=m):
  2*m+(2*a-3)*d<=2*mult m d a k+d*(2*k-1):=by
 unfold mult
 split_ifs with h
 ·rw[show 2*a-3=0 by omega,zero_mul,add_zero]
  exact Nat.le_add_right _ _
 ·by_cases c:k<=a
  ·rw[Nat.min_eq_left c]
   by_cases g:k=0
   ·subst k
    simp only[Nat.sub_zero,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
    apply Int.ofNat_le.mp
    push_cast [Nat.cast_sub (show 3<=2*a by omega),Nat.cast_sub b]
    nlinarith [Nat.cast_nonneg (α:=ℤ) d]
   ·apply Int.ofNat_le.mp
    push_cast [Nat.cast_sub c,Nat.cast_sub b,Nat.cast_sub (show 1<=2*k by omega),
     Nat.cast_sub (show 3<=2*a by omega)]
    ring_nf
    exact le_rfl
  ·rw[Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero]
   have e:(2*a-3)*d+2*d=(2*a-1)*d:=by
    rw[<- Nat.add_mul,show 2*a-3+2=2*a-1 by omega]
   have f:=Nat.mul_le_mul_right d (show 2*a-1<=2*k-1 by omega)
   rw[Nat.mul_comm d (2*k-1)]
   omega
private lemma fmW{E:Type*} [Fintype E](μ k:E->ℕ)
  (W WF s T H:ℕ)
  (g:1*(W/(wY-1))<=T+1)(f:1*((W-WF)/(wY-1))<=T-H+1)
  (d: ∀ i,1*(s+2*μ i)<=T+1)(e: ∀ i,1*(s-2+2*(μ i-k i))<=T-H+1)
  (a:(∑ i,(acu (μ i) s 1 T-acu (μ i-k i) (s-2) 1 (T-H))) <
   agu wY W s 1 T-agu wY (W-WF) (s-2) 1 (T-H)):
  (∑ i,Fintype.card (FC (μ i) s 1 T))+Fintype.card (aCU wY (W-WF) (s-2) 1 (T-H)) <
  Fintype.card (aCU wY W s 1 T)+(∑ i,Fintype.card (FC (μ i-k i) (s-2) 1 (T-H))):=by
 have b (i:E):=u7k (μ i) s 1 T (d i)
 have c (i:E):=u7k (μ i-k i) (s-2) 1 (T-H) (e i)
 simp_rw[<-b,<-c] at a
 rw[Finset.sum_sub_distrib,<-u25 _ _ _ _ _ (by decide) g,
  <-u25 _ _ _ _ _ (by decide) f] at a
 apply Int.ofNat_lt.mp
 push_cast
 omega
lemma cNu{o p:I->K}(f:Model o p)
  {g:ℕ}(m s d l W T n:ℕ)(hd:d<=m)(hs:2<=s)
  (J:f.WF<=n)(hw:n<=W)
  (E:mixed 1 f.F<=g)(ht:mixed 1 f.F<=T)
  (O:W/(wY-1)<=T-mixed 1 f.F+1)
  (wk:s+2*(m+(l-1)*d)<=T-mixed 1 f.F+1)
  (x:let H:=mixed 1 f.F
   (∑ i,(acu (mult m d l (f.k i)) s 1 T -
    acu (mult m d l (f.k i)-f.k i) (s-2) 1 (T-H))) <
    agu wY W s 1 T-agu wY (W-f.WF) (s-2) 1 (T-H))
  (wa:W+d*(n-(wY-1))<(2*m+(2*l-3)*d)*A):
  ∃ R:BiPoly (Polynomial K),R≠0 /\
   R.natDegree<=(2*W+s*(n-2*(wY-1)))/wY /\
   (∀ j a,((R.coeff j).coeff a).natDegree<=2*T+s*g) /\
   ∀ (z:K)(P:K[X])(S:Finset I),P.natDegree<=wY->A<=S.card ->
    (∀ i∈S,P.eval (BinaryIRSProfile.domain i)=o i+z*p i) ->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 classical
 let H:=mixed 1 f.F
 let μ (i:I):=mult m d l (f.k i)
 let auu:=BinaryIRSProfile.domain
 let y:=linePow o p 1
 have μle i:μ i<=m+(l-1)*d:=azh m d l _ hd
 have cG:1*(W/(wY-1))<=T+1:=by simp only[one_mul];omega
 have cF:1*((W-f.WF)/(wY-1))<=T-H+1:=by
  simp only[one_mul]
  exact(Nat.div_le_div_right (Nat.sub_le W f.WF)).trans O
 have L i:1*(s+2*μ i)<=T+1:=by
  simp only[one_mul]
  have:=μle i
  omega
 have M i:1*(s-2+2*(μ i-f.k i))<=T-H+1:=by
  simp only[one_mul]
  have:=μle i
  omega
 have dimension:=fmW μ f.k W f.WF s T H cG cF L M x
 obtain⟨u,v,_,_,proper,primary,_,gS,gW,gT⟩:=dgW.interpolate
  (β:=Fin 0) (ε:=Fin 0) (by decide:0< wY) hs ht μ f.k auu y
  (ubx.ugF o p 1) f.fc f.F f.eq le_rfl f.irreducible (by rw[f.slope];decide)
  f.invariant f.lifted f.ord f.exactOrd 0 (fun z _=>funext fun j=>Fin.elim0 j)
  (by simpa only[f.weight,f.slope,Fintype.card_fin,add_zero] using dimension)
 let G:=source 1 T u
 let R:=resultant f.F G 2 s
 rw[f.slope] at proper
 have weight:=uu4 f.F G wY f.WF W 2 s f.weight.le gW f.lower
 have wd:tG R wY<=2*W+s*(n-2*(wY-1)):=
  weight.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right J _)) _)
 have B:R.natDegree<=(2*W+s*(n-2*(wY-1)))/wY:=by
  have c:R.coeff R.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr proper
  have bound:=ukg R wY R.natDegree c
  apply(Nat.le_div_iff_mul_le (by decide:0< wY)).mpr
  rw[Nat.mul_comm]
  exact(Nat.le_add_left _ _).trans (bound.trans wd)
 have hZ: ∀ j a,((R.coeff j).coeff a).natDegree<=2*T+s*g:=by
  have t: ∀ j a b,(((f.F.coeff j).coeff a).coeff b).natDegree<=g:=by
   rw[ujW] at E
   intro j a b
   by_cases zero:((f.F.coeff j).coeff a).coeff b=0
   ·simp[zero]
   ·exact(Nat.le_add_right _ _).trans (E j a b zero)
  have q: ∀ j a b,(((G.coeff j).coeff a).coeff b).natDegree<=T:=by
   change mixed 1 G<=T at gT
   rw[ujW] at gT
   intro j a b
   by_cases zero:((G.coeff j).coeff a).coeff b=0
   ·simp[zero]
   ·exact(Nat.le_add_right _ _).trans (gT j a b zero)
  exact dhQ f.F G 2 s g T t q
 refine⟨R,proper,B,hZ,?_⟩
 intro z P S N wb U we w
 let fz:=ubu f.F z
 have V:(fz.coeff 1).eval P≠0:=by
  simpa only[fz,ubu,coeff_map,coe_mapRingHom,triEval] using w
 have wj:wdeg wY fz<=f.WF:=uzR wY f.WF f.F f.weight.le z
 have D i:ave (auu i) ((y i).eval z) (fz.coeff 1) (2*f.k i-1):=by
  have loc:=u1H (auu i) (y i) f.fc z (f.ord i)
  have h:=ega (by decide:0< wY) (auu i) ((y i).eval z) (fun e=>(f.fc e).eval z) loc
  have wi:fz=∑ e,cC ((f.fc e).eval z)*ucS e.1:=by
   change ubu f.F z=_
   rw[f.eq,usp]
  rw[wi]
  exact h.2.1
 have wh:(∑ i∈S,(2*f.k i-1))<=f.WF-(wY-1):=by
  refine u8v auu S wY (f.WF-(wY-1)) (fz.coeff 1) P
   (fun i=>2*f.k i-1) N ?_ V ?_
  ·simpa only[one_mul] using hTG wj 1
  ·intro i J
   have Q:(y i).eval z=P.eval (auu i):=by
    simpa only[y,auu,ubx.udz,pow_one] using (U i J).symm
   rw[<-Q]
   exact D i
 have r:W<∑ i∈S,2*μ i:=by
  have pts:=Finset.sum_le_sum (s:=S) (fun i _=>iGS m d l (f.k i) hd)
  simp only[Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,<-Finset.mul_sum] at pts
  simp only[Nat.cast_id] at pts
  rw[Nat.mul_comm S.card] at pts
  have a:=Nat.mul_le_mul_left (2*m+(2*l-3)*d) wb
  have b:=Nat.mul_le_mul_left d (wh.trans (Nat.sub_le_sub_right J (wY-1)))
  rw[<-Finset.mul_sum]
  change W<2*∑ i∈S,mult m d l (f.k i)
  clear*-pts a b wa
  omega
 have wf:evalContact (ubu G z) P=0:=by
  by_contra no
  have wc (i:I)(J:i∈S):(Polynomial.X-C (auu i))^(2*μ i)∣evalContact (ubu G z) P:=by
   apply al6 (auu i) (y i) z P f.fc (decode (width 1 T) u) _ _ (primary i) (f.eq ▸ we)
   simpa only[y,auu,ubx.udz,pow_one] using U i J
  have le:=uxL auu S _ no _ wc
  have wg:=uy6 wY W (by decide) (ubu G z) P N (uzR _ _ _ gW z)
  exact(not_lt_of_ge (le.trans wg)) r
 exact uxP f.F G 2 s f.slope.le gS (by omega) z P we wf
end ProximityPrize.SubmissionBinaryLower.ukM
namespace ProximityPrize.SubmissionBinaryLower.urM
open Polynomial PolynomialDifferential ReedSolomon ukA
open ubl
open ukM (A)
open BCHKSSubstitutionVanish Fa unf uiw usk
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubx (ufs)
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
def uhQ(q B H:ℕ):ℚ:=
 let a:ℚ:=((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)
 let b:ℚ:=1+(2*(wY:ℚ)-1)*(2*(B:ℚ)-1)+2*((B-(2*wY+1):ℕ):ℚ)
 (2*(B:ℚ)-1)*(H:ℚ)+a*((q:ℚ)*(B:ℚ)+(H:ℚ)*b) +
  (q:ℚ)*((N-wY-1:ℕ):ℚ)*(B:ℚ)
lemma djo(q B H:ℕ):
  ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY+1) <=
   max (H:ℚ) (uhQ q B H):=by
 rcases Nat.eq_zero_or_pos B with rfl | e
 ·rw[ordinaryUnifiedPowerFactorAtOrHeight_zero]
  exact le_max_left _ _
 ·rw[ordinaryUnifiedPowerFactorAtOrHeight_of_pos N wY q B H A (wY+1) e]
  rw[ordinaryUnifiedPowerFactorAt_succ_eq N wY q B H A (by norm_num[wY,A]) (by norm_num[N,A])]
  have c:ordinaryUnifiedPowerFactorRaw (((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) N wY q B H =
    uhQ q B H:=by
   unfold ordinaryUnifiedPowerFactorRaw uhQ ordinaryPsi
   have a:B-2*wY-1=B-(2*wY+1):=by omega
   have b:1<=2*B:=by omega
   have d:1<=2*wY:=by norm_num[wY]
   rw[a]
   push_cast
   rw[Nat.cast_sub b,Nat.cast_sub d]
   push_cast
   ring
  rw[c]
  exact le_max_right _ _
lemma un4
  (p s:Idx->Fld)(q:ℕ)(hq:1<=q)
  (R:Tri)(B H:ℕ)(hR:R≠0)(hB:R.natDegree<=B)
  (hH: ∀ j a,((R.coeff j).coeff a).natDegree<=H)
  (x:Finset Fld)(P:Fld->Fld[X])(Az:Fld->Finset Idx)
  (hP: ∀ z∈x,(P z).natDegree<=wY)
  (w: ∀ z∈x,triEval R z (P z)=0)
  (D: ∀ z∈x,A<=(Az z).card)
  (e: ∀ z∈x,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=p i+z^q*s i)
  (L: ∀ z∈x,ufs p s (Az z)):
  (x.card:ℚ)<=max (H:ℚ) (uhQ q B H):=by
 let d:Fin BinaryIRSProfile.domainSize ↪ Fld:=BinaryIRSProfile.domain
 let r:Fin BinaryIRSProfile.domainSize->Fld:=p
 let u:Fin BinaryIRSProfile.domainSize->Fld:=s
 let c:Fin (q+1)->Fin BinaryIRSProfile.domainSize->Fld:=
  fun t=>if t.val=0 then r else if t.val=q then u else 0
 have o: ∀ z:Fld,powerBatchedWord (ℓ:=q) c z=fun i=>r i+z^q*u i:=by
  intro z
  funext i
  unfold powerBatchedWord
  rw[Fin.sum_univ_succ]
  simp only[c,Fin.val_zero, ↓reduceIte,pow_zero,one_mul,Fin.val_succ,Nat.succ_ne_zero]
  congr 1
  let last:Fin q:=⟨q-1,by omega⟩
  rw[Finset.sum_eq_single last]
  ·have S:last.val+1=q:=by dsimp[last];omega
   simp[S]
  ·intro b _ hb
   have wa:b.val+1≠q:=by
    intro h;apply hb;exact Fin.ext (by dsimp[last];omega)
   simp[wa]
  ·intro h;exact absurd (Finset.mem_univ last) h
 have J:ulR R≠0:=fmz hR
 have M:(ulR R).degreeOf (some 0)<=B:=
  (fpM R).trans hB
 have V:MvPolynomial.CoeffNatDegreeLE (ulR R) H:=
  fnQ R hH
 obtain⟨ex,hexcard,hgood⟩:=ReedSolomon.exists_baseExceptional_ordinaryPowerEquation
  (n:=BinaryIRSProfile.domainSize) (ℓ:=q) d c
  (ulR R) wY H B (wY+1) A
  J (by norm_num[wY]) (by norm_num[wY]) (by norm_num[wY,A]) V M
 have Q:x⊆ex:=by
  intro z G
  by_contra T
  have C:(P z).degree<(wY+1:ℕ):=by
   by_cases U:P z=0
   ·simp[U]
   ·exact(Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm=>
     Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP z G) (by omega))
  have E:differentialSpecialization (challengeSpecialization (ulR R) z) (P z)=0:=by
   rw[fo5]
   exact w z G
  have v:A<=(polynomialAgreementSet d
    (powerBatchedWord (ℓ:=q) c z) (P z)).card:=by
   refine(D z G).trans (Finset.card_le_card ?_)
   intro i W
   exact(ReedSolomon.mem_polynomialAgreementSet d
    (powerBatchedWord (ℓ:=q) c z) (P z) i).mpr (by rw[o];exact e z G i W)
  obtain⟨Pvec,hPvec_deg,_,hPvec_ag⟩:=hgood z T (P z) C E v
  apply L z G
  refine⟨Pvec 0,Pvec ⟨q,by omega⟩, ?_, ?_, ?_⟩
  ·exact uzz.u4u (hPvec_deg 0) le_rfl
  ·exact uzz.u4u (hPvec_deg ⟨q,by omega⟩) le_rfl
  ·intro i W
   have y:(i:Fin BinaryIRSProfile.domainSize)∈polynomialAgreementSet d
     (powerBatchedWord (ℓ:=q) c z) (P z):=
    (ReedSolomon.mem_polynomialAgreementSet d
     (powerBatchedWord (ℓ:=q) c z) (P z) i).mpr (by rw[o];exact e z G i W)
   have g: ∀ h,d.trans ⟨RingHom.id Fld,h⟩=d:=fun _=>by ext j;rfl
   have l:(fun t j=>(RingHom.id Fld) (c t j))=c:=rfl
   rw[g,l] at hPvec_ag
   rw[hPvec_ag] at y
   have k:=(ReedSolomon.mem_commonCurveAgreementSet d c Pvec i).mp y
   have U:=k 0
   have O:=k ⟨q,by omega⟩
   simp only[c,Fin.val_zero, ↓reduceIte,show q≠0 by omega] at U O
   exact⟨U,O⟩
 have F:(x.card:ℚ)<=(ex.card:ℚ):=by exact_mod_cast Finset.card_le_card Q
 have f:(ex.card:ℚ)<=ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY+1):=by
  simpa only[show BinaryIRSProfile.domainSize=N from rfl] using hexcard
 exact F.trans (f.trans (djo q B H))
