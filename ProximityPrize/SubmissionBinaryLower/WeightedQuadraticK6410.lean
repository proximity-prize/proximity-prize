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
lemma count (p:BiPoly (Polynomial K))(n:p≠0)(h:ℕ)(cap: ∀ j a,((p.coeff j).coeff a).natDegree<= h)(E:Finset K)(i:E.card+h< Fintype.card K)(T:Finset (K[X]))(d: ∀ z∉E,∀ Q∈T,BCHKSSubstitutionVanish.triEval p z Q=0):
  T.card<= p.natDegree:=by
 classical
 let j:=p.natDegree
 let a:=(p.coeff j).natDegree
 let c:=(p.coeff j).coeff a
 have o:p.coeff j≠0:=by simpa only [j,coeff_natDegree] using leadingCoeff_ne_zero.mpr n
 have m:c≠0:=by simpa only [c,a,coeff_natDegree] using leadingCoeff_ne_zero.mpr o
 let b:=E∪c.roots.toFinset
 have s:b.card< Fintype.card K:=(Finset.card_union_le _ _).trans_lt
  ((Nat.add_le_add_left ((Multiset.toFinset_card_le _).trans ((card_roots' c).trans (cap j a))) _).trans_lt i)
 obtain ⟨z,_,hz⟩:=Finset.exists_mem_notMem_of_card_lt_card (show b.card<(Finset.univ:Finset K).card by simpa using s)
 have ze:z∉E:=fun he=> hz (Finset.mem_union_left _ he)
 have e:c.eval z≠0:=fun hz'=> hz (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots m).mpr hz')))
 let q:=BCHKSSubstitutionVanish.specializeZ p z
 have r:q≠0:=by
  intro l
  have h:=congrArg (fun g:BiPoly K=> (g.coeff j).coeff a) l
  apply e
  simpa only [q,BCHKSSubstitutionVanish.specializeZ,coeff_map,coe_mapRingHom,coe_evalRingHom,coeff_zero,c] using h
 have k:T ⊆ q.roots.toFinset:=by
  intro f hf
  rw[Multiset.mem_toFinset,mem_roots r]
  exact d z ze f hf
 calc
  T.card<= q.roots.toFinset.card:=Finset.card_le_card k
  _<=q.roots.card:=Multiset.toFinset_card_le _
  _<=q.natDegree:=card_roots' _
  _<=p.natDegree:=natDegree_map_le
end ProximityPrize.SubmissionBinaryLower.uzo
namespace ProximityPrize.SubmissionBinaryLower.up4
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq ukp ucn
open ukB (u1H usp)
open ucz uf8 uck ucK
open ubt urK ucT.Weighted BCHKSSubstitutionVanish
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
 lifted:Irreducible (liftCRat F)
 k:I->ℕ
 ord: ∀ i,twOrdGE (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ 1 i) fc) (k i)
 exactOrd: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ 1 i) fc) a b≠0
 lower:2*(wY-1)<= WF
end ProximityPrize.SubmissionBinaryLower.up4
end
namespace ProximityPrize.SubmissionBinaryLower.ukM
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq ukp ucn
open ukB (u1H usp)
open ucz uf8 uck ucK
open ubt urK ucT.Weighted BCHKSSubstitutionVanish
open ubx (linePow ufs)
open up4 (Model)
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def A:ℕ:=1476660
def mult (m d a k:ℕ):ℕ:=
 if a<2 then m else m-d+(a-min k a)*d
lemma mult_le (m d a k:ℕ)(b:d<=m):
  mult m d a k<=m+(a-1)*d:=by
 unfold mult
 split_ifs with h
 .exact Nat.le_add_right _ _
 .have he:a*d=(a-1)*d+d:=by
   calc
    a*d=(a-1+1)*d:=by rw[show a-1+1=a by omega]
    _=(a-1)*d+d:=by rw[Nat.add_mul,one_mul]
  have c:=Nat.mul_le_mul_right d (Nat.sub_le a (min k a))
  omega
lemma mult_load (m d a k:ℕ)(b:d<=m):
  2*m+(2*a-3)*d<=2*mult m d a k+d*(2*k-1):=by
 unfold mult;split_ifs with h
 .rw[show 2*a-3=0 by omega,zero_mul,add_zero]
  exact Nat.le_add_right _ _
 .by_cases c:k<=a
  .rw[Nat.min_eq_left c]
   by_cases f:k=0
   .subst k
    simp only[Nat.sub_zero,Nat.zero_mul,Nat.mul_zero,Nat.add_zero];apply Int.ofNat_le.mp
    push_cast [Nat.cast_sub (show 3<=2*a by omega),Nat.cast_sub b]
    nlinarith [Nat.cast_nonneg (α:=ℤ) d]
   .apply Int.ofNat_le.mp
    push_cast [Nat.cast_sub c,Nat.cast_sub b,Nat.cast_sub (show 1<=2*k by omega),
     Nat.cast_sub (show 3<=2*a by omega)]
    ring_nf
    exact le_rfl
  .rw[Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero]
   have he:(2*a-3)*d+2*d=(2*a-1)*d:=by
    rw[<- Nat.add_mul,show 2*a-3+2=2*a-1 by omega]
   have e:=Nat.mul_le_mul_right d (show 2*a-1<=2*k-1 by omega)
   rw[Nat.mul_comm d (2*k-1)];omega
private lemma uAZW {E:Type*} [Fintype E](μ k:E->ℕ)(W WF s T H:ℕ)(g:1*(W/(wY-1))<= T+1)(f:1*((W-WF)/(wY-1))<= T-H+1)(d: ∀ i,1*(s+2*μ i)<= T+1)(e: ∀ i,1*(s-2+2*(μ i-k i))<= T-H+1)(a:(∑ i,(localSize (μ i) s 1 T-localSize (μ i-k i) (s-2) 1 (T-H))) <
   sourceSize wY W s 1 T-sourceSize wY (W-WF) (s-2) 1 (T-H)):
  (∑ i,Fintype.card (Seeds (μ i) s 1 T))+Fintype.card (Slots wY (W-WF) (s-2) 1 (T-H)) <
  Fintype.card (Slots wY W s 1 T)+(∑ i,Fintype.card (Seeds (μ i-k i) (s-2) 1 (T-H))):=by
 have b (i:E):=u7k (μ i) s 1 T (d i);have c (i:E):=u7k (μ i-k i) (s-2) 1 (T-H) (e i)
 simp_rw[<-b,<-c] at a
 rw[Finset.sum_sub_distrib,<-u25 _ _ _ _ _ (by decide) g,
  <-u25 _ _ _ _ _ (by decide) f] at a
 apply Int.ofNat_lt.mp
 push_cast
 omega
lemma uBEr {u₀ u₁:I->K}(f:Model u₀ u₁)
  {q:ℕ}(m s d l W T n:ℕ)(w:d<= m)(hs:2<= s)(p:f.WF<= n)(hw:n<= W)(t:mixed 1 f.F<= q)(ht:mixed 1 f.F<= T)(ai:W/(wY-1)<= T-mixed 1 f.F+1)(aq:s+2*(m+(l-1)*d)<= T-mixed 1 f.F+1)(ad:let H:=mixed 1 f.F
   (∑ i,(localSize (mult m d l (f.k i)) s 1 T -
    localSize (mult m d l (f.k i)-f.k i) (s-2) 1 (T-H))) <
    sourceSize wY W s 1 T-sourceSize wY (W-f.WF) (s-2) 1 (T-H))
  (load:W+d*(n-(wY-1))<(2*m+(2*l-3)*d)*A):
  ∃ R:BiPoly (Polynomial K),R≠0 /\
   R.natDegree<=(2*W+s*(n-2*(wY-1)))/wY /\
   (∀ j a,((R.coeff j).coeff a).natDegree<=2*T+s*q) /\
   ∀ (z:K) (P:K[X]) (S:Finset I),P.natDegree<= wY→A<= S.card ->
    (∀ i∈S,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) ->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 classical
 let H:=mixed 1 f.F;let μ (i:I):=mult m d l (f.k i);let g:=BinaryIRSProfile.domain;let y:=linePow u₀ u₁ 1;have μle i:μ i<=m+(l-1)*d:=mult_le m d l _ w;have cG:1*(W/(wY-1))<= T+1:=by simp only[one_mul];omega
 have cF:1*((W-f.WF)/(wY-1))<= T-H+1:=by
  simp only[one_mul];exact (Nat.div_le_div_right (Nat.sub_le W f.WF)).trans ai
 have ag i:1*(s+2*μ i)<= T+1:=by
  simp only[one_mul];have:=μle i;omega
 have ah i:1*(s-2+2*(μ i-f.k i))<= T-H+1:=by
  simp only[one_mul];have:=μle i;omega
 have x:=uAZW μ f.k W f.WF s T H cG cF ag ah ad
 obtain ⟨u,v,_,_,proper,primary,_,gS,gW,gT⟩:=uACr.interpolate
  (β:=Fin 0) (ε:=Fin 0) (by decide:0< wY) hs ht μ f.k g y
  (ubx.ugF u₀ u₁ 1) f.fc f.F f.eq le_rfl f.irreducible (by rw[f.slope];decide)
  f.invariant f.lifted f.ord f.exactOrd 0 (fun z _=> funext fun j=> Fin.elim0 j)
  (by simpa only [f.weight,f.slope,Fintype.card_fin,add_zero] using x)
 let G:=source 1 T u;let R:=resultant f.F G 2 s;rw[f.slope] at proper;have weight:=uu4 f.F G wY f.WF W 2 s f.weight.le gW f.lower
 have al:ubm R wY<=2*W+s*(n-2*(wY-1)):=
  weight.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right p _)) _)
 have ae:R.natDegree<=(2*W+s*(n-2*(wY-1)))/wY:=by
  have c:R.coeff R.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr proper
  have bound:=ukg R wY R.natDegree c;apply (Nat.le_div_iff_mul_le (by decide:0< wY)).mpr
  rw[Nat.mul_comm];exact (Nat.le_add_left _ _).trans (bound.trans al)
 have hZ: ∀ j a,((R.coeff j).coeff a).natDegree<=2*T+s*q:=by
  have ac: ∀ j a b,(((f.F.coeff j).coeff a).coeff b).natDegree<= q:=by
   rw[ujW] at t;intro j a b
   by_cases zero:((f.F.coeff j).coeff a).coeff b=0
   .simp[zero]
   .exact (Nat.le_add_right _ _).trans (t j a b zero)
  have aa: ∀ j a b,(((G.coeff j).coeff a).coeff b).natDegree<= T:=by
   change mixed 1 G<= T at gT;rw[ujW] at gT;intro j a b
   by_cases zero:((G.coeff j).coeff a).coeff b=0
   .simp[zero]
   .exact (Nat.le_add_right _ _).trans (gT j a b zero)
  exact uAEf f.F G 2 s q T ac aa
 refine ⟨R,proper,ae,hZ,?_⟩;intro z P S deg many hit van nonzero;let o:=ubu f.F z
 have lead:(o.coeff 1).eval P≠0:=by
  simpa only [o,ubu,coeff_map,coe_mapRingHom,triEval] using nonzero
 have ap:wdeg wY o<= f.WF:=uzR wY f.WF f.F f.weight.le z
 have af i:biMultGE (g i) ((y i).eval z) (o.coeff 1) (2*f.k i-1):=by
  have loc:=u1H (g i) (y i) f.fc z (f.ord i);have h:=uAUX (by decide:0< wY) (g i) ((y i).eval z) (fun e=> (f.fc e).eval z) loc
  have ao:o=∑ e,cC ((f.fc e).eval z)*ucS e.1:=by
   change ubu f.F z=_;rw[f.eq,usp]
  rw[ao];exact h.2.1
 have an:(∑ i∈S,(2*f.k i-1))<= f.WF-(wY-1):=by
  refine u8v g S wY (f.WF-(wY-1)) (o.coeff 1) P
   (fun i=> 2*f.k i-1) deg ?_ lead ?_
  .simpa only [one_mul] using uBP9 ap 1
  .intro i p
   have aj:(y i).eval z=P.eval (g i):=by
    simpa only [y,g,ubx.udz,pow_one] using (hit i p).symm
   rw[<-aj];exact af i
 have ab:W<∑ i∈S,2*μ i:=by
  have r:=Finset.sum_le_sum (s:=S) (fun i _=> mult_load m d l (f.k i) w)
  simp only[Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,<-Finset.mul_sum] at r;simp only[Nat.cast_id] at r;rw[Nat.mul_comm S.card] at r;have a:=Nat.mul_le_mul_left (2*m+(2*l-3)*d) many;have b:=Nat.mul_le_mul_left d (an.trans (Nat.sub_le_sub_right p (wY-1)));rw[<-Finset.mul_sum];change W<2*∑ i∈S,mult m d l (f.k i);clear*-r a b load;omega
 have am:evalContact (ubu G z) P=0:=by
  by_contra no
  have ak (i:I) (p:i∈S):(Polynomial.X-C (g i))^(2*μ i)∣evalContact (ubu G z) P:=by
   apply fitted (g i) (y i) z P f.fc (decode (width 1 T) u) _ _ (primary i) (f.eq ▸ van);simpa only [y,g,ubx.udz,pow_one] using hit i p
  have le:=uxL g S _ no _ ak;have cap:=uy6 wY W (by decide) (ubu G z) P deg (uzR _ _ _ gW z)
  exact (not_lt_of_ge (le.trans cap)) ab
 exact uxP f.F G 2 s f.slope.le gS (by omega) z P van am
end ProximityPrize.SubmissionBinaryLower.ukM
namespace ProximityPrize.SubmissionBinaryLower.urM
open Polynomial PolynomialDifferential ReedSolomon ukA
open ubl
open ukM (A)
open BCHKSSubstitutionVanish ucV unf uiw usk
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubx (ufs)
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
def uhQ (q B H:ℕ):ℚ:=
 let a:ℚ:=((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ);let b:ℚ:=1+(2*(wY:ℚ)-1)*(2*(B:ℚ)-1)+2*((B-(2*wY+1):ℕ):ℚ)
 (2*(B:ℚ)-1)*(H:ℚ)+a*((q:ℚ)*(B:ℚ)+(H:ℚ)*b) +
  (q:ℚ)*((N-wY-1:ℕ):ℚ)*(B:ℚ)
lemma uAGy (q B H:ℕ):
  ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY+1) <=
   max (H:ℚ) (uhQ q B H):=by
 rcases Nat.eq_zero_or_pos B with rfl | hB
 .rw[ordinaryUnifiedPowerFactorAtOrHeight_zero]
  exact le_max_left _ _
 .rw[ordinaryUnifiedPowerFactorAtOrHeight_of_pos N wY q B H A (wY+1) hB]
  rw[ordinaryUnifiedPowerFactorAt_succ_eq N wY q B H A (by norm_num[wY,A]) (by norm_num[N,A])]
  have c:ordinaryUnifiedPowerFactorRaw (((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) N wY q B H =
    uhQ q B H:=by
   unfold ordinaryUnifiedPowerFactorRaw uhQ ordinaryPsi;have a:B-2*wY-1=B-(2*wY+1):=by omega
   have b:1<=2*B:=by omega
   have d:1<=2*wY:=by norm_num[wY]
   rw[a]
   push_cast
   rw[Nat.cast_sub b,Nat.cast_sub d]
   push_cast
   ring
  rw[c];exact le_max_right _ _
lemma un4
  (u₀ u₁:Idx->Fld)(q:ℕ)(hq:1<=q)(R:Tri)(B H:ℕ)(hR:R≠0)(hB:R.natDegree<=B)(hH: ∀ j a,((R.coeff j).coeff a).natDegree<=H)(d:Finset Fld)(P:Fld->Fld[X])(Az:Fld->Finset Idx)(hP: ∀ z∈d,(P z).natDegree<=wY)(w: ∀ z∈d,triEval R z (P z)=0)(y: ∀ z∈d,A<=(Az z).card)(f: ∀ z∈d,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)(ac: ∀ z∈d,ufs u₀ u₁ (Az z)):
  (d.card:ℚ)<=max (H:ℚ) (uhQ q B H):=by
 let dom:Fin BinaryIRSProfile.domainSize ↪ Fld:=BinaryIRSProfile.domain;let u₀':Fin BinaryIRSProfile.domainSize->Fld:=u₀;let u₁':Fin BinaryIRSProfile.domainSize->Fld:=u₁
 let c:Fin (q+1)->Fin BinaryIRSProfile.domainSize->Fld:=
  fun t=> if t.val=0 then u₀' else if t.val=q then u₁' else 0
 have k: ∀ z:Fld,powerBatchedWord (ℓ:=q) c z=fun i=> u₀' i+z^q*u₁' i:=by
  intro z;funext i;unfold powerBatchedWord;rw[Fin.sum_univ_succ];simp only[c,Fin.val_zero,↓reduceIte,pow_zero,one_mul,Fin.val_succ,Nat.succ_ne_zero];congr 1;let e:Fin q:=⟨q-1,by omega⟩
  rw[Finset.sum_eq_single e]
  .have af:e.val+1=q:=by dsimp[e];omega
   simp[af]
  .intro b _ hb
   have ai:b.val+1≠q:=by
    intro h;apply hb;exact Fin.ext (by dsimp[e];omega)
   simp[ai]
  .intro h;exact absurd (Finset.mem_univ e) h
 have ab:ulR R≠0:=uAZ8 hR
 have ad:(ulR R).degreeOf (some 0)<=B:=
  (uAcu R).trans hB
 have ag:MvPolynomial.CoeffNatDegreeLE (ulR R) H:=
  uAan R hH
 obtain ⟨ex,hexcard,hgood⟩:=ReedSolomon.exists_baseExceptional_ordinaryPowerEquation
  (n:=BinaryIRSProfile.domainSize) (ℓ:=q) dom c
  (ulR R) wY H B (wY+1) A
  ab (by norm_num[wY]) (by norm_num[wY]) (by norm_num[wY,A]) ag ad
 have ae:d ⊆ ex:=by
  intro z hz
  by_contra hzex
  have x:(P z).degree<(wY+1:ℕ):=by
   by_cases h0:P z=0
   .simp[h0]
   .exact (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm=>
     Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP z hz) (by omega))
  have aa:differentialSpecialization (challengeSpecialization (ulR R) z) (P z)=0:=by
   rw[uAc9];exact w z hz
  have v:A<=(polynomialAgreementSet dom
    (powerBatchedWord (ℓ:=q) c z) (P z)).card:=by
   refine (y z hz).trans (Finset.card_le_card ?_);intro i hi
   exact (ReedSolomon.mem_polynomialAgreementSet dom
    (powerBatchedWord (ℓ:=q) c z) (P z) i).mpr (by rw[k];exact f z hz i hi)
  obtain ⟨Pvec,hPvec_deg,_,hPvec_ag⟩:=hgood z hzex (P z) x aa v;apply ac z hz;refine ⟨Pvec 0,Pvec ⟨q,by omega⟩,?_,?_,?_⟩
  .exact uzz.u4u (hPvec_deg 0) le_rfl
  .exact uzz.u4u (hPvec_deg ⟨q,by omega⟩) le_rfl
  .intro i hi
   have l:(i:Fin BinaryIRSProfile.domainSize)∈polynomialAgreementSet dom
     (powerBatchedWord (ℓ:=q) c z) (P z):=
    (ReedSolomon.mem_polynomialAgreementSet dom
     (powerBatchedWord (ℓ:=q) c z) (P z) i).mpr (by rw[k];exact f z hz i hi)
   have r: ∀ h,dom.trans ⟨RingHom.id Fld,h⟩=dom:=fun _=> by ext j;rfl
   have s:(fun t j=> (RingHom.id Fld) (c t j))=c:=rfl
   rw[r,s] at hPvec_ag;rw[hPvec_ag] at l;have g:=(ReedSolomon.mem_commonCurveAgreementSet dom c Pvec i).mp l;have h0:=g 0;have o:=g ⟨q,by omega⟩
   simp only[c,Fin.val_zero,↓reduceIte,show q≠0 by omega] at h0 o
   exact ⟨h0,o⟩
 have ah:(d.card:ℚ)<=(ex.card:ℚ):=by exact_mod_cast Finset.card_le_card ae
 have p:(ex.card:ℚ)<=ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY+1):=by
  simpa only [show BinaryIRSProfile.domainSize=N from rfl] using hexcard
 exact ah.trans (p.trans (uAGy q B H))
