import ProximityPrize.SubmissionBinaryLower.Derivations68
import ProximityPrize.SubmissionBinaryLower.B6401KerD2
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
set_option Elab.async false
set_option linter.all false
noncomputable section
section
section
namespace ProximityPrize.SubmissionBinaryLower.uzo
open Polynomial ubi BCHKSSubstitutionVanish
set_option maxHeartbeats 1500000
variable {K:Type*} [Field K] [Fintype K]
theorem count (p:BiPoly (Polynomial K)) (hn:p≠0) (h:ℕ)
  (cap: ∀ j a,((p.coeff j).coeff a).natDegree<= h) (E:Finset K) (room:E.card+h< Fintype.card K)
  (T:Finset (K[X])) (vanish: ∀ z∉E,∀ Q∈T,BCHKSSubstitutionVanish.triEval p z Q=0):
  T.card<= p.natDegree:=by
 classical
 let j:=p.natDegree
 let a:=(p.coeff j).natDegree
 let c:=(p.coeff j).coeff a
 have hp:p.coeff j≠0:=by simpa only [j,coeff_natDegree] using leadingCoeff_ne_zero.mpr hn
 have hc:c≠0:=by simpa only [c,a,coeff_natDegree] using leadingCoeff_ne_zero.mpr hp
 let bad:=E∪c.roots.toFinset
 have lt:bad.card< Fintype.card K:=(Finset.card_union_le _ _).trans_lt
  ((Nat.add_le_add_left ((Multiset.toFinset_card_le _).trans ((card_roots' c).trans (cap j a))) _).trans_lt room)
 obtain ⟨z,_,hz⟩:=Finset.exists_mem_notMem_of_card_lt_card (show bad.card<(Finset.univ:Finset K).card by simpa using lt)
 have ze:z∉E:=fun he=> hz (Finset.mem_union_left _ he)
 have good:c.eval z≠0:=fun hz'=> hz (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots hc).mpr hz')))
 let q:=BCHKSSubstitutionVanish.specializeZ p z
 have hq:q≠0:=by
  intro eq
  have h:=congrArg (fun g:BiPoly K=> (g.coeff j).coeff a) eq
  apply good
  simpa only [q,BCHKSSubstitutionVanish.specializeZ,coeff_map,coe_mapRingHom,coe_evalRingHom,coeff_zero,c] using h
 have sub:T ⊆ q.roots.toFinset:=by
  intro f hf
  rw[Multiset.mem_toFinset,mem_roots hq]
  exact vanish z ze f hf
 calc
  T.card<= q.roots.toFinset.card:=Finset.card_le_card sub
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
noncomputable def A:ℕ:=1476820
def mult (m d knee k:ℕ):ℕ:=
 if knee<2 then m else m-d+(knee-min k knee)*d
theorem mult_le (m d knee k:ℕ) (hd:d<=m):
  mult m d knee k<=m+(knee-1)*d:=by
 unfold mult
 split_ifs with h
 ·exact Nat.le_add_right _ _
 ·have he:knee*d=(knee-1)*d+d:=by
   calc
    knee*d=(knee-1+1)*d:=by rw[show knee-1+1=knee by omega]
    _=(knee-1)*d+d:=by rw[Nat.add_mul,one_mul]
  have hm:=Nat.mul_le_mul_right d (Nat.sub_le knee (min k knee))
  omega
theorem mult_load (m d knee k:ℕ) (hd:d<=m):
  2*m+(2*knee-3)*d<=2*mult m d knee k+d*(2*k-1):=by
 unfold mult
 split_ifs with h
 ·rw[show 2*knee-3=0 by omega,zero_mul,add_zero]
  exact Nat.le_add_right _ _
 ·by_cases hk:k<=knee
  ·rw[Nat.min_eq_left hk]
   by_cases hz:k=0
   ·subst k
    simp only[Nat.sub_zero,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
    apply Int.ofNat_le.mp
    push_cast [Nat.cast_sub (show 3<=2*knee by omega),Nat.cast_sub hd]
    nlinarith [Nat.cast_nonneg (α:=ℤ) d]
   ·apply Int.ofNat_le.mp
    push_cast [Nat.cast_sub hk,Nat.cast_sub hd,Nat.cast_sub (show 1<=2*k by omega),
     Nat.cast_sub (show 3<=2*knee by omega)]
    ring_nf
    exact le_rfl
  ·rw[Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero]
   have he:(2*knee-3)*d+2*d=(2*knee-1)*d:=by
    rw[<- Nat.add_mul,show 2*knee-3+2=2*knee-1 by omega]
   have hm:=Nat.mul_le_mul_right d (show 2*knee-1<=2*k-1 by omega)
   rw[Nat.mul_comm d (2*k-1)]
   omega
private theorem uAZW {E:Type*} [Fintype E] (μ k:E->ℕ)
  (W WF s T H:ℕ)
  (cG:1*(W/(wY-1))<= T+1) (cF:1*((W-WF)/(wY-1))<= T-H+1)
  (c₀: ∀ i,1*(s+2*μ i)<= T+1) (c₁: ∀ i,1*(s-2+2*(μ i-k i))<= T-H+1)
  (budget:(∑ i,(localSize (μ i) s 1 T-localSize (μ i-k i) (s-2) 1 (T-H))) <
   sourceSize wY W s 1 T-sourceSize wY (W-WF) (s-2) 1 (T-H)):
  (∑ i,Fintype.card (Seeds (μ i) s 1 T))+Fintype.card (Slots wY (W-WF) (s-2) 1 (T-H)) <
  Fintype.card (Slots wY W s 1 T)+(∑ i,Fintype.card (Seeds (μ i-k i) (s-2) 1 (T-H))):=by
 have dim₀ (i:E):=u7k (μ i) s 1 T (c₀ i)
 have dim₁ (i:E):=u7k (μ i-k i) (s-2) 1 (T-H) (c₁ i)
 simp_rw[<-dim₀,<-dim₁] at budget
 rw[Finset.sum_sub_distrib,<-u25 _ _ _ _ _ (by decide) cG,
  <-u25 _ _ _ _ _ (by decide) cF] at budget
 apply Int.ofNat_lt.mp
 push_cast
 omega
theorem uBEr {u₀ u₁:I->K} (f:Model u₀ u₁)
  {seedCap:ℕ} (m s d knee W T WFhi:ℕ) (hd:d<= m) (hs:2<= s)
  (hi:f.WF<= WFhi) (hw:WFhi<= W)
  (seed:mixed 1 f.F<= seedCap) (ht:mixed 1 f.F<= T)
  (gcap:W/(wY-1)<= T-mixed 1 f.F+1)
  (lcap:s+2*(m+(knee-1)*d)<= T-mixed 1 f.F+1)
  (budget:let H:=mixed 1 f.F
   (∑ i,(localSize (mult m d knee (f.k i)) s 1 T -
    localSize (mult m d knee (f.k i)-f.k i) (s-2) 1 (T-H))) <
    sourceSize wY W s 1 T-sourceSize wY (W-f.WF) (s-2) 1 (T-H))
  (load:W+d*(WFhi-(wY-1))<(2*m+(2*knee-3)*d)*A):
  ∃ R:BiPoly (Polynomial K),R≠0 /\
   R.natDegree<=(2*W+s*(WFhi-2*(wY-1)))/wY /\
   (∀ j a,((R.coeff j).coeff a).natDegree<=2*T+s*seedCap) /\
   ∀ (z:K) (P:K[X]) (S:Finset I),P.natDegree<= wY->A<= S.card ->
    (∀ i∈S,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) ->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 classical
 let H:=mixed 1 f.F
 let μ (i:I):=mult m d knee (f.k i)
 let axis:=BinaryIRSProfile.domain
 let y:=linePow u₀ u₁ 1
 have μle i:μ i<=m+(knee-1)*d:=mult_le m d knee _ hd
 have cG:1*(W/(wY-1))<= T+1:=by simp only[one_mul];omega
 have cF:1*((W-f.WF)/(wY-1))<= T-H+1:=by
  simp only[one_mul]
  exact (Nat.div_le_div_right (Nat.sub_le W f.WF)).trans gcap
 have c₀ i:1*(s+2*μ i)<= T+1:=by
  simp only[one_mul]
  have:=μle i
  omega
 have c₁ i:1*(s-2+2*(μ i-f.k i))<= T-H+1:=by
  simp only[one_mul]
  have:=μle i
  omega
 have dimension:=uAZW μ f.k W f.WF s T H cG cF c₀ c₁ budget
 obtain ⟨u,v,_,_,proper,primary,_,gS,gW,gT⟩:=uACr.interpolate
  (β:=Fin 0) (ε:=Fin 0) (by decide:0< wY) hs ht μ f.k axis y
  (ubx.ugF u₀ u₁ 1) f.fc f.F f.eq le_rfl f.irreducible (by rw[f.slope];decide)
  f.invariant f.lifted f.ord f.exactOrd 0 (fun z _=> funext fun j=> Fin.elim0 j)
  (by simpa only [f.weight,f.slope,Fintype.card_fin,add_zero] using dimension)
 let G:=source 1 T u
 let R:=resultant f.F G 2 s
 rw[f.slope] at proper
 have weight:=uu4 f.F G wY f.WF W 2 s f.weight.le gW f.lower
 have room:ubm R wY<=2*W+s*(WFhi-2*(wY-1)):=
  weight.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hi _)) _)
 have degree:R.natDegree<=(2*W+s*(WFhi-2*(wY-1)))/wY:=by
  have c:R.coeff R.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr proper
  have bound:=ukg R wY R.natDegree c
  apply (Nat.le_div_iff_mul_le (by decide:0< wY)).mpr
  rw[Nat.mul_comm]
  exact (Nat.le_add_left _ _).trans (bound.trans room)
 have hZ: ∀ j a,((R.coeff j).coeff a).natDegree<=2*T+s*seedCap:=by
  have leftCap: ∀ j a b,(((f.F.coeff j).coeff a).coeff b).natDegree<= seedCap:=by
   rw[ujW] at seed
   intro j a b
   by_cases zero:((f.F.coeff j).coeff a).coeff b=0
   ·simp[zero]
   ·exact (Nat.le_add_right _ _).trans (seed j a b zero)
  have rightCap: ∀ j a b,(((G.coeff j).coeff a).coeff b).natDegree<= T:=by
   change mixed 1 G<= T at gT
   rw[ujW] at gT
   intro j a b
   by_cases zero:((G.coeff j).coeff a).coeff b=0
   ·simp[zero]
   ·exact (Nat.le_add_right _ _).trans (gT j a b zero)
  exact uAEf f.F G 2 s seedCap T leftCap rightCap
 refine ⟨R,proper,degree,hZ,?_⟩
 intro z P S deg many hit van nonzero
 let fz:=ubu f.F z
 have lead:(fz.coeff 1).eval P≠0:=by
  simpa only [fz,ubu,coeff_map,coe_mapRingHom,triEval] using nonzero
 have wFz:wdeg wY fz<= f.WF:=uzR wY f.WF f.F f.weight.le z
 have orders i:biMultGE (axis i) ((y i).eval z) (fz.coeff 1) (2*f.k i-1):=by
  have loc:=u1H (axis i) (y i) f.fc z (f.ord i)
  have h:=uAUX (by decide:0< wY) (axis i) ((y i).eval z) (fun e=> (f.fc e).eval z) loc
  have rep:fz=∑ e,cC ((f.fc e).eval z)*ucS e.1:=by
   change ubu f.F z=_
   rw[f.eq,usp]
  rw[rep]
  exact h.2.1
 have gap:(∑ i∈S,(2*f.k i-1))<= f.WF-(wY-1):=by
  refine u8v axis S wY (f.WF-(wY-1)) (fz.coeff 1) P
   (fun i=> 2*f.k i-1) deg ?_ lead ?_
  ·simpa only [one_mul] using uBP9 wFz 1
  ·intro i hi
   have hfit:(y i).eval z=P.eval (axis i):=by
    simpa only [y,axis,ubx.udz,pow_one] using (hit i hi).symm
   rw[<-hfit]
   exact orders i
 have hbudget:W<∑ i∈S,2*μ i:=by
  have pts:=Finset.sum_le_sum (s:=S) (fun i _=> mult_load m d knee (f.k i) hd)
  simp only[Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,<-Finset.mul_sum] at pts
  simp only[Nat.cast_id] at pts
  rw[Nat.mul_comm S.card] at pts
  have a:=Nat.mul_le_mul_left (2*m+(2*knee-3)*d) many
  have b:=Nat.mul_le_mul_left d (gap.trans (Nat.sub_le_sub_right hi (wY-1)))
  rw[<-Finset.mul_sum]
  change W<2*∑ i∈S,mult m d knee (f.k i)
  clear * - pts a b load
  omega
 have vanG:evalContact (ubu G z) P=0:=by
  by_contra no
  have ords (i:I) (hi:i∈S):(Polynomial.X-C (axis i))^(2*μ i)∣evalContact (ubu G z) P:=by
   apply fitted (axis i) (y i) z P f.fc (decode (width 1 T) u) _ _ (primary i) (f.eq ▸ van)
   simpa only [y,axis,ubx.udz,pow_one] using hit i hi
  have le:=uxL axis S _ no _ ords
  have cap:=uy6 wY W (by decide) (ubu G z) P deg (uzR _ _ _ gW z)
  exact (not_lt_of_ge (le.trans cap)) hbudget
 exact uxP f.F G 2 s f.slope.le gS (by omega) z P van vanG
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
 let theta:ℚ:=((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)
 let psi:ℚ:=1+(2*(wY:ℚ)-1)*(2*(B:ℚ)-1)+2*((B-(2*wY+1):ℕ):ℚ)
 (2*(B:ℚ)-1)*(H:ℚ)+theta*((q:ℚ)*(B:ℚ)+(H:ℚ)*psi) +
  (q:ℚ)*((N-wY-1:ℕ):ℚ)*(B:ℚ)
lemma uAGy (q B H:ℕ):
  ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY+1) <=
   max (H:ℚ) (uhQ q B H):=by
 rcases Nat.eq_zero_or_pos B with rfl | hB
 ·rw[ordinaryUnifiedPowerFactorAtOrHeight_zero]
  exact le_max_left _ _
 ·rw[ordinaryUnifiedPowerFactorAtOrHeight_of_pos N wY q B H A (wY+1) hB]
  rw[ordinaryUnifiedPowerFactorAt_succ_eq N wY q B H A (by norm_num[wY,A]) (by norm_num[N,A])]
  have heq:ordinaryUnifiedPowerFactorRaw (((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) N wY q B H =
    uhQ q B H:=by
   unfold ordinaryUnifiedPowerFactorRaw uhQ ordinaryPsi
   have hsub:B-2*wY-1=B-(2*wY+1):=by omega
   have hB1:1<=2*B:=by omega
   have hw1:1<=2*wY:=by norm_num[wY]
   rw[hsub]
   push_cast
   rw[Nat.cast_sub hB1,Nat.cast_sub hw1]
   push_cast
   ring
  rw[heq]
  exact le_max_right _ _
theorem un4
  (u₀ u₁:Idx->Fld) (q:ℕ) (hq:1<=q)
  (R:Tri) (B H:ℕ) (hR:R≠0) (hB:R.natDegree<=B)
  (hH: ∀ j a,((R.coeff j).coeff a).natDegree<=H)
  (Vs:Finset Fld) (P:Fld->Fld[X]) (Az:Fld->Finset Idx)
  (hP: ∀ z∈Vs,(P z).natDegree<=wY)
  (hcurve: ∀ z∈Vs,triEval R z (P z)=0)
  (hcard: ∀ z∈Vs,A<=(Az z).card)
  (hmatch: ∀ z∈Vs,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (hbad: ∀ z∈Vs,ufs u₀ u₁ (Az z)):
  (Vs.card:ℚ)<=max (H:ℚ) (uhQ q B H):=by
 let dom:Fin BinaryIRSProfile.domainSize ↪ Fld:=BinaryIRSProfile.domain
 let u₀':Fin BinaryIRSProfile.domainSize->Fld:=u₀
 let u₁':Fin BinaryIRSProfile.domainSize->Fld:=u₁
 let values:Fin (q+1)->Fin BinaryIRSProfile.domainSize->Fld:=
  fun t=> if t.val=0 then u₀' else if t.val=q then u₁' else 0
 have hword: ∀ z:Fld,powerBatchedWord (ℓ:=q) values z=fun i=> u₀' i+z^q*u₁' i:=by
  intro z
  funext i
  unfold powerBatchedWord
  rw[Fin.sum_univ_succ]
  simp only[values,Fin.val_zero, ↓reduceIte,pow_zero,one_mul,Fin.val_succ,Nat.succ_ne_zero]
  congr 1
  let last:Fin q:=⟨q-1,by omega⟩
  rw[Finset.sum_eq_single last]
  ·have hval:last.val+1=q:=by dsimp[last];omega
   simp[hval]
  ·intro b _ hb
   have hne:b.val+1≠q:=by
    intro h;apply hb;exact Fin.ext (by dsimp[last];omega)
   simp[hne]
  ·intro h;exact absurd (Finset.mem_univ last) h
 have hQne:ulR R≠0:=uAZ8 hR
 have hdeg:(ulR R).degreeOf (some 0)<=B:=
  (uAcu R).trans hB
 have hht:MvPolynomial.CoeffNatDegreeLE (ulR R) H:=
  uAan R hH
 obtain ⟨ex,hexcard,hgood⟩:=ReedSolomon.exists_baseExceptional_ordinaryPowerEquation
  (n:=BinaryIRSProfile.domainSize) (ℓ:=q) dom values
  (ulR R) wY H B (wY+1) A
  hQne (by norm_num[wY]) (by norm_num[wY]) (by norm_num[wY,A]) hht hdeg
 have hsub:Vs ⊆ ex:=by
  intro z hz
  by_contra hzex
  have hPdeg:(P z).degree<(wY+1:ℕ):=by
   by_cases h0:P z=0
   ·simp[h0]
   ·exact (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm=>
     Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP z hz) (by omega))
  have hdiff:differentialSpecialization (challengeSpecialization (ulR R) z) (P z)=0:=by
   rw[uAc9]
   exact hcurve z hz
  have hagree:A<=(polynomialAgreementSet dom
    (powerBatchedWord (ℓ:=q) values z) (P z)).card:=by
   refine (hcard z hz).trans (Finset.card_le_card ?_)
   intro i hi
   exact (ReedSolomon.mem_polynomialAgreementSet dom
    (powerBatchedWord (ℓ:=q) values z) (P z) i).mpr (by rw[hword];exact hmatch z hz i hi)
  obtain ⟨Pvec,hPvec_deg,_,hPvec_ag⟩:=hgood z hzex (P z) hPdeg hdiff hagree
  apply hbad z hz
  refine ⟨Pvec 0,Pvec ⟨q,by omega⟩, ?_, ?_, ?_⟩
  ·exact uzz.u4u (hPvec_deg 0) le_rfl
  ·exact uzz.u4u (hPvec_deg ⟨q,by omega⟩) le_rfl
  ·intro i hi
   have hmem:(i:Fin BinaryIRSProfile.domainSize)∈polynomialAgreementSet dom
     (powerBatchedWord (ℓ:=q) values z) (P z):=
    (ReedSolomon.mem_polynomialAgreementSet dom
     (powerBatchedWord (ℓ:=q) values z) (P z) i).mpr (by rw[hword];exact hmatch z hz i hi)
   have hdom_eq: ∀ h,dom.trans ⟨RingHom.id Fld,h⟩=dom:=fun _=> by ext j;rfl
   have hval_eq:(fun t j=> (RingHom.id Fld) (values t j))=values:=rfl
   rw[hdom_eq,hval_eq] at hPvec_ag
   rw[hPvec_ag] at hmem
   have hmem':=(ReedSolomon.mem_commonCurveAgreementSet dom values Pvec i).mp hmem
   have h0:=hmem' 0
   have hq':=hmem' ⟨q,by omega⟩
   simp only[values,Fin.val_zero, ↓reduceIte,show q≠0 by omega] at h0 hq'
   exact ⟨h0,hq'⟩
 have hle:(Vs.card:ℚ)<=(ex.card:ℚ):=by exact_mod_cast Finset.card_le_card hsub
 have hexcard':(ex.card:ℚ)<=ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY+1):=by
  simpa only [show BinaryIRSProfile.domainSize=N from rfl] using hexcard
 exact hle.trans (hexcard'.trans (uAGy q B H))
end ProximityPrize.SubmissionBinaryLower.urM
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.uAnk
open ubw
theorem uCBo {K I J B:Type*} [Field K] [Fintype I] [Fintype J] [Fintype B]
  (source:(I-> K)→ₗ[K](J-> K)) (multipliers:(B-> K)→ₗ[K](J-> K))
  (injective:Function.Injective multipliers)
  (surplus:Fintype.card J<Fintype.card I+Fintype.card B):
  ∃ u:I-> K,u≠0/\∃ v:B-> K,source u=multipliers v:=by
 let L:(I⊕B-> K)→ₗ[K](J-> K):=
  {toFun:=fun v=> source (fun i=> v (.inl i))-multipliers (fun b=> v (.inr b))
   map_add':=by
    intro a b
    change source ((fun i=> a (.inl i))+(fun i=> b (.inl i)))-
      multipliers ((fun j=> a (.inr j))+(fun j=> b (.inr j)))=_
    rw[map_add,map_add]
    abel
   map_smul':=by
    intro a v
    change source (a • fun i=> v (.inl i))-multipliers (a • fun b=> v (.inr b))=_
    rw[map_smul,map_smul,smul_sub]
    rfl }
 have count:Fintype.card J< Fintype.card (I⊕B):=by simpa only [Fintype.card_sum] using surplus
 obtain ⟨w,hn,eq⟩:=uAAg L count
 let u (i:I):=w (.inl i)
 let v (b:B):=w (.inr b)
 have e:source u=multipliers v:=sub_eq_zero.mp eq
 refine ⟨u,?_ ,v,e⟩
 intro zero
 have ze:v=0:=injective (by rw[<-e,zero,map_zero,map_zero])
 apply hn
 funext i
 cases i with
 | inl j=> exact congrFun zero j
 | inr b=> exact congrFun ze b
end ProximityPrize.SubmissionBinaryLower.uAnk
namespace ProximityPrize.SubmissionBinaryLower.urL
open Polynomial
open scoped BigOperators
variable {K:Type*} [Field K]
def InBox (P:Polynomial K[X]) (D H:ℕ):Prop:=
 P.natDegree<= D/\∀ j,(P.coeff j).natDegree<= H
noncomputable abbrev Box (D H:ℕ):=Fin (D+1) × Fin (H+1)
theorem box_mul {P Q:Polynomial K[X]} {D H d h:ℕ}
  (p:InBox P D H) (q:InBox Q d h):InBox (P*Q) (D+d) (H+h):=by
 refine ⟨natDegree_mul_le.trans (Nat.add_le_add p.1 q.1),?_⟩
 intro j
 rw[coeff_mul]
 apply natDegree_sum_le_of_forall_le
 intro i _
 exact natDegree_mul_le.trans (Nat.add_le_add (p.2 i.1) (q.2 i.2))
theorem box_pow {P:Polynomial K[X]} {D H:ℕ} (p:InBox P D H) (e:ℕ):
  InBox (P^e) (e*D) (e*H):=by
 induction e with
 | zero=>
  simp only[pow_zero,zero_mul]
  refine ⟨by simp,?_⟩
  intro j
  by_cases zj:j=0<;>simp[coeff_one,zj]
 | succ e ih=>
  simpa only [pow_succ,Nat.succ_mul] using box_mul ih p
noncomputable def decode {D H:ℕ} (v:Box D H-> K):Polynomial K[X]:=
 ∑ j:Fin (D+1),monomial j.val (∑ a:Fin (H+1),monomial a.val (v (j,a)))
private theorem uAAY {D H:ℕ} (v:Box D H-> K) (j:Fin (D+1)) (a:Fin (H+1)):
  ((decode v).coeff j.val).coeff a.val=v (j,a):=by
 classical
 unfold decode
 rw[Polynomial.finsetSum_coeff,Finset.sum_eq_single j]
 ·rw[coeff_monomial,Finsupp.single_eq_same,Polynomial.finsetSum_coeff,Finset.sum_eq_single a]
  ·simp
  ·intro i _ ne
   have h:i.val≠a.val:=fun e=> ne (Fin.ext e)
   simp[coeff_monomial,Finsupp.single_apply,h]
  ·exact fun n=> (n (Finset.mem_univ _)).elim
 ·intro i _ ne
  have h:i.val≠j.val:=fun e=> ne (Fin.ext e)
  simp[coeff_monomial,Finsupp.single_apply,h]
 ·exact fun n=> (n (Finset.mem_univ _)).elim
theorem decode_box {D H:ℕ} (v:Box D H-> K):InBox (decode v) D H:=by
 constructor
 ·unfold decode
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_monomial_le _).trans (by have:=j.isLt;omega)
 ·intro n
  unfold decode
  rw[Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro j _
  rw[coeff_monomial,Finsupp.single_apply]
  split
  ·apply natDegree_sum_le_of_forall_le
   intro a _
   exact (natDegree_monomial_le _).trans (by have:=a.isLt;omega)
  ·simp
private theorem boxed_ext {D H:ℕ} {P Q:Polynomial K[X]}
  (p:InBox P D H) (q:InBox Q D H)
  (same: ∀ j:Fin (D+1),∀ a:Fin (H+1),(P.coeff j.val).coeff a.val=(Q.coeff j.val).coeff a.val):
  P=Q:=by
 apply Polynomial.ext
 intro j
 by_cases high:D< j
 ·rw[coeff_eq_zero_of_natDegree_lt (p.1.trans_lt high),coeff_eq_zero_of_natDegree_lt (q.1.trans_lt high)]
 apply Polynomial.ext
 intro a
 by_cases h:H< a
 ·rw[coeff_eq_zero_of_natDegree_lt ((p.2 j).trans_lt h),coeff_eq_zero_of_natDegree_lt ((q.2 j).trans_lt h)]
 exact same ⟨j,by omega⟩ ⟨a,by omega⟩
theorem uAsu (D H:ℕ):Function.Injective (decode (K:=K) (D:=D) (H:=H)):=by
 intro a b equal
 funext u
 rcases u with ⟨j,i⟩
 rw[<-uAAY a j i,<-uAAY b j i,equal]
noncomputable def mulRows (T:Polynomial K[X]) (D H d h:ℕ):
  (Box D H-> K)→ₗ[K](Box (D+d) (H+h)-> K) where
 toFun v i:=((decode v*T).coeff i.1.val).coeff i.2.val
 map_add' a b:=by
  have eq:decode (a+b)=decode a+decode b:=by
   unfold decode
   simp only[Pi.add_apply,map_add,Finset.sum_add_distrib]
  funext i
  simp only[eq,add_mul,coeff_add,Pi.add_apply]
 map_smul' a b:=by
  have eq:decode (a•b)=a•decode b:=by
   unfold decode
   simp only[Pi.smul_apply,Finset.smul_sum,smul_monomial]
  funext i
  simp only[eq,smul_mul_assoc,Polynomial.coeff_smul,Pi.smul_apply,RingHom.id_apply]
theorem uCYy (T:Polynomial K[X]) (D H d h:ℕ) (nz:T≠0) (cap:InBox T d h):
  Function.Injective (mulRows T D H d h):=by
 intro a b same
 apply uAsu D H
 apply mul_right_cancel₀ nz
 apply boxed_ext (box_mul (decode_box a) cap) (box_mul (decode_box b) cap)
 intro j i
 exact congrFun same (j,i)
theorem uBEb (D H d h:ℕ) (dd:d<= D) (hh:h<= H):
  (D+1)*(H+1)<=((D-d+1)*(H-h+1))+d*(H+1)+h*(D+1):=by
 obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le dd
 obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le hh
 rw[Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
 nlinarith only[Nat.zero_le (d*h)]
theorem uAd9 {I J L:Type*} [Fintype I] [Fintype J] [Fintype L]
  (ord:(I-> K)→ₗ[K](J-> K)) (jet:L->(I-> K)→ₗ[K]Polynomial K[X])
  (tail:L-> Polynomial K[X]) (D H d h:L->ℕ)
  (ne: ∀ j,tail j≠0) (cap: ∀ j,InBox (tail j) (d j) (h j))
  (jets: ∀ j u,InBox (jet j u) (D j+d j) (H j+h j))
  (surplus:Fintype.card J+(∑ j,(D j+d j+1)*(H j+h j+1)) <
   Fintype.card I+(∑ j,(D j+1)*(H j+1))):
  ∃ u:I-> K,u≠0/\ord u=0/\∀ j,tail j∣jet j u:=by
 classical
 let Rows:=J ⊕ (Σ j:L,Box (D j+d j) (H j+h j))
 let Extras:=Σ j:L,Box (D j) (H j)
 let left:(I-> K)→ₗ[K](Rows-> K):=
  {toFun:=fun u r=> match r with
    | .inl j=> ord u j
    | .inr ⟨j,a⟩=> ((jet j u).coeff a.1.val).coeff a.2.val
   map_add':=fun u v=> by
    funext r
    cases r<;>simp[Polynomial.coeff_add]
   map_smul':=fun c u=> by
    funext r
    cases r<;>simp[Polynomial.coeff_smul] }
 let right:(Extras-> K)→ₗ[K](Rows-> K):=
  {toFun:=fun u r=> match r with
    | .inl _=> 0
    | .inr ⟨j,a⟩=> mulRows (tail j) (D j) (H j) (d j) (h j) (fun b=> u ⟨j,b⟩) a
   map_add':=fun u v=> by
    funext r
    cases r with
    | inl j=> simp
    | inr j=>
     rcases j with ⟨j,b⟩
     change mulRows (tail j) (D j) (H j) (d j) (h j)
      ((fun a=> u ⟨j,a⟩)+(fun a=> v ⟨j,a⟩)) b=_
     simp
   map_smul':=fun c u=> by
    funext r
    cases r with
    | inl j=> simp
    | inr j=>
     rcases j with ⟨j,b⟩
     change mulRows (tail j) (D j) (H j) (d j) (h j) (c • fun a=> u ⟨j,a⟩) b=_
     simp }
 have inj:Function.Injective right:=by
  intro u v e
  funext ⟨j,a⟩
  have equal:mulRows (tail j) (D j) (H j) (d j) (h j) (fun b=> u ⟨j,b⟩) =
    mulRows (tail j) (D j) (H j) (d j) (h j) (fun b=> v ⟨j,b⟩):=by
   funext b
   exact congrFun e (.inr ⟨j,b⟩)
  exact congrFun ((uCYy (tail j) (D j) (H j) (d j) (h j) (ne j) (cap j)) equal) a
 have cards:Fintype.card Rows< Fintype.card I+Fintype.card Extras:=by
  simpa only [Rows,Extras,Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin] using surplus
 obtain ⟨u,hu,v,eq⟩:=uAnk.uCBo left right inj cards
 refine ⟨u,hu,?_,?_⟩
 ·funext j
  exact congrFun eq (.inl j)
 ·intro j
  let b:Box (D j) (H j)-> K:=fun a=> v ⟨j,a⟩
  have equal:jet j u=decode b*tail j:=by
   apply boxed_ext (jets j u) (box_mul (decode_box b) (cap j))
   intro k a
   exact congrFun eq (.inr ⟨j,k,a⟩)
  refine ⟨decode b,?_⟩
  rw[equal,mul_comm]
end ProximityPrize.SubmissionBinaryLower.urL
section
namespace ProximityPrize.SubmissionBinaryLower.ueK
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq ucZ ucK
open ujb ucV BCHKSSubstitutionVanish
open ubx (linePow udz)
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def exceptional {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):Prop:=
 evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)=0
noncomputable def leading {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):K[X]:=
 (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).leadingCoeff
private theorem lower {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (j:ℕ)
  (small:j<2*f.k i-1):
  (ordinateHom (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (f.F.coeff 0)).coeff j=0 /\
   (ordinateHom (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (f.F.coeff 1)).coeff j=0:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 have h:=uADv (by decide:0< wY) x y f.fc (f.ord i)
 rw[<-f.eq] at h
 rw[uABU,uABU]
 exact ⟨h.1 0 j (by simpa using small),h.2 0 j (by simpa using small)⟩
theorem uqz {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q) (i:I)
  (three:f.k i=3):exceptional f i:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 1)
 have degree:g.natDegree<=4:=by
  change (taylor y (evalXAt (f.F.coeff 1) x)).natDegree<=4
  rw[natDegree_taylor]
  exact natDegree_map_le.trans f.quartic.le
 have zg:g=0:=by
  apply Polynomial.ext
  intro j
  rw[coeff_zero]
  by_cases small:j<5
  ·exact (lower f i j (by simpa [three] using small)).2
  ·exact coeff_eq_zero_of_natDegree_lt (degree.trans_lt (by omega))
 exact (taylor_eq_zero _ _).mp zg
theorem leading_ne {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q) (i:I)
  (exception:exceptional f i):leading f i≠0:=by
 have h:=uAi6 (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
  f.F f.irreducible f.slope exception
 apply leadingCoeff_ne_zero.mpr
 exact fun z=> h ((taylor_eq_zero _ _).mpr z)
theorem usK {u₀ u₁:I-> K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<= H) (i:I):(leading f i).natDegree<= H:=by
 let x:=BinaryIRSProfile.domain i
 let g:=evalXAt (f.F.coeff 0) x
 let b:=(f.F.coeff 0).coeff g.natDegree
 change g.leadingCoeff.natDegree<= H
 rw[<-coeff_natDegree,show g.coeff g.natDegree=Polynomial.eval (C x) b by
  unfold g at ⊢
  simp only[evalXAt,coeff_map,Polynomial.coe_evalRingHom]
  rfl]
 rw[b.eval_eq_sum_range' (Nat.lt_succ_self b.natDegree)]
 apply natDegree_sum_le_of_forall_le
 intro j _
 apply natDegree_mul_le.trans
 have hp:((C x:K[X])^j).natDegree=0:=by rw[<-map_pow,natDegree_C]
 rw[hp,add_zero]
 by_cases n:b.coeff j=0
 ·simp[n]
 exact ((ujW q H f.F).mp height 0 g.natDegree j n).trans' (Nat.le_add_right _ _)
private theorem map_fibre {E:Type*} [Field E] (g:BiPoly (Polynomial E)) (x z:E):
  (evalXAt g x).map (evalRingHom z)=(specializeZ g z).map (evalRingHom x):=by
 apply Polynomial.ext
 intro j
 simpa only [evalXAt,specializeZ,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
  Polynomial.coe_evalRingHom,eval_C] using
  (Polynomial.eval_map_apply (p:=g.coeff j) (evalRingHom z) (C x)).symm
private theorem slope_cap (F:ContactPoly (Polynomial K)) (z:K):
  (ubu F z).natDegree<= F.natDegree:=natDegree_map_le
private theorem root_shift {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q) (i:I)
  (exception:exceptional f i) (z:K) (P:K[X])
  (van:evalContact (ubu f.F z) P=0):
  (((ordinateHom (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (f.F.coeff 0)).map (evalRingHom z))).eval
   (P.eval (BinaryIRSProfile.domain i)-(linePow u₀ u₁ q i).eval z)=0:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let F:=ubu f.F z
 have deg:F.natDegree<=1:=(slope_cap f.F z).trans f.slope.le
 have h:=congrArg (Polynomial.eval x) ((uAnn.uAuP F deg P).symm.trans van)
 have coeff (j:ℕ):F.coeff j=specializeZ (f.F.coeff j) z:=by
  simp only[F,ubu,specializeZ,coeff_map,Polynomial.coe_mapRingHom]
 have ev (j:ℕ):((F.coeff j).eval P).eval x=
   ((evalXAt (f.F.coeff j) x).map (evalRingHom z)).eval (P.eval x):=by
  rw[map_fibre,<-coeff]
  exact (Polynomial.eval_map_apply (p:=F.coeff j) (evalRingHom x) P).symm
 rw[eval_add,eval_mul,eval_zero,ev 0,ev 1] at h
 have ex:evalXAt (f.F.coeff 1) x=0:=exception
 rw[ex,Polynomial.map_zero,eval_zero,zero_mul,add_zero] at h
 change ((taylor y (evalXAt (f.F.coeff 0) x)).map (evalRingHom z)).eval (P.eval x-y.eval z)=0
 simpa only [map_taylor,Polynomial.coe_evalRingHom,taylor_eval_sub] using h
theorem tail_data {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q) (i:I)
  (exception:exceptional f i):
  ∃ T:Polynomial K[X],T.natDegree<=5-(2*f.k i-1)/\T.leadingCoeff=leading f i /\
   ordinateHom (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (f.F.coeff 0)
    =X^(2*f.k i-1)*T:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let n:=2*f.k i-1
 have nz:g≠0:=uAi6 x y f.F f.irreducible f.slope exception
 have gd:g.natDegree<=5:=by
  change (taylor y (evalXAt (f.F.coeff 0) x)).natDegree<=5
  rw[natDegree_taylor]
  exact natDegree_map_le.trans (f.degree 0)
 have div:X^n∣g:=by
  rw[X_pow_dvd_iff]
  exact fun j small=> (lower f i j small).1
 obtain ⟨T,eq⟩:=div
 have nn:T≠0:=by intro e;exact nz (by rw[eq,e,mul_zero])
 have td:T.natDegree<=5-n:=by
  have d:=natDegree_mul (pow_ne_zero n Polynomial.X_ne_zero) nn
  rw[<-eq,natDegree_X_pow] at d
  omega
 have gl:g.leadingCoeff=leading f i:=leadingCoeff_taylor _ _
 have tL:T.leadingCoeff=leading f i:=by
  rw[eq,leadingCoeff_mul,leadingCoeff_X_pow,one_mul] at gl
  exact gl
 exact ⟨T,td,tL,eq⟩
theorem u1F {u₀ u₁:I-> K} {q H:ℕ} (f:Model u₀ u₁ q) (i:I)
  (height:mixed q f.F<= H) (exception:exceptional f i) (T:Polynomial K[X])
  (tail:ordinateHom (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (f.F.coeff 0)
   =X^(2*f.k i-1)*T) (j:ℕ):(T.coeff j).natDegree<= H:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let n:=2*f.k i-1
 have eq:g=X^n*T:=tail
 have zero:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  have hz:evalXAt (f.F.coeff 1) x=0:=exception
  rw[hz,map_zero]
 have ep:(ucz.localized x y f.fc).coeff 0=g.map Polynomial.C:=by
  rw[u2N,<-f.eq,u2M x y f.F f.slope.le,zero,Polynomial.map_zero,zero_mul,add_zero]
 have support:=umH.uAeL (by decide:0< wY) x y
  (ubx.ugF u₀ u₁ q i) f.fc f.F f.eq height f.degree 0
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro a high
 by_contra hn
 have h3:ufW.c3 ((ucz.localized x y f.fc).coeff 0) 0 (j+n) a≠0:=by
  rw[ep,ufW.c3,coeff_map,coeff_C_zero,eq,coeff_X_pow_mul',
   if_pos (by omega:n<= j+n),Nat.add_sub_cancel]
  exact hn
 have sz:=support.seed 0 (j+n) a h3
 simp only[one_mul,zero_mul,zero_add] at sz
 omega
theorem uAjO {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q) (i:I)
  (exception:exceptional f i):
  ∃ T:Polynomial K[X],T.natDegree<=5-(2*f.k i-1)/\T.leadingCoeff=leading f i /\
   ordinateHom (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (f.F.coeff 0)=X^(2*f.k i-1)*T /\
   ∀ z:K,(leading f i).eval z≠0 ->
    (T.map (evalRingHom z))≠0 /\
    ∀ P:K[X],evalContact (ubu f.F z) P=0 ->
     P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i \/
     (T.map (evalRingHom z)).eval (P.eval (BinaryIRSProfile.domain i)-(u₀ i+z^q*u₁ i))=0:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 obtain ⟨T,td,tL,eq⟩:=tail_data f i exception
 refine ⟨T,td,tL,eq,?_⟩
 intro z zne
 have tz:T.map (evalRingHom z)≠0:=by
  intro e
  have h:=congrArg (fun p:K[X]=> p.coeff T.natDegree) e
  rw[coeff_map,coeff_natDegree,coeff_zero,Polynomial.coe_evalRingHom,tL] at h
  exact zne h
 refine ⟨tz,?_⟩
 intro P hp
 by_cases fit:P.eval x=y.eval z
 ·exact Or.inl (by simpa only [y,udz] using fit)
 ·right
  have root:=root_shift f i exception z P hp
  change (g.map (evalRingHom z)).eval (P.eval x-y.eval z)=0 at root
  rw[show g=X^(2*f.k i-1)*T from eq,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,eval_mul,eval_pow,eval_X] at root
  exact (by
   simpa only [y,udz] using
    (mul_eq_zero.mp root).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr fit)))
theorem ura {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q) (i:I)
  (three:f.k i=3) (z:K) (good:(leading f i).eval z≠0)
  (P:K[X]) (root:evalContact (ubu f.F z) P=0):
  P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
 obtain ⟨T,td,_,_,holds⟩:=uAjO f i (uqz f i three)
 obtain ⟨nz,alt⟩:=holds z good
 rcases alt P root with ok|bad
 ·exact ok
 have d:(T.map (evalRingHom z)).natDegree=0:=Nat.eq_zero_of_le_zero
  (natDegree_map_le.trans (by simpa [three] using td))
 have identity:=eq_C_of_natDegree_eq_zero d
 rw[identity,eval_C] at bad
 exact False.elim (nz (by rw[identity,bad,Polynomial.C_0]))
theorem uBFo {u₀ u₁:I-> K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<= H) (sites:Finset I) (ex: ∀ i∈sites,exceptional f i)
  (labels:Finset K):
  (sites.biUnion fun i=> labels.filter fun z=> (leading f i).eval z=0).card<= sites.card*H:=by
 classical
 calc
  _ <= ∑ i∈sites,(labels.filter fun z=> (leading f i).eval z=0).card:=Finset.card_biUnion_le
  _ <= ∑ _i∈sites,H:=by
   apply Finset.sum_le_sum
   intro i hi
   have sub:(labels.filter fun z=> (leading f i).eval z=0)⊆(leading f i).roots.toFinset:=by
    intro z hz
    exact Multiset.mem_toFinset.mpr ((mem_roots (leading_ne f i (ex i hi))).mpr (Finset.mem_filter.mp hz).2)
   exact (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (usK f height i)))
  _=_:=by simp
end ProximityPrize.SubmissionBinaryLower.ueK
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAQS
open Polynomial ubi BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1000000
local notation (priority := high) "X" => Polynomial.X
theorem uA8M {A R:Type*} [CommSemiring A] [CommSemiring R]
  (Q:Polynomial A) (phi:A→+*R) (x:R) (tail:A) (s:ℕ)
  (root:x∣phi tail) (jet: ∀ l< s,tail^(s-l)∣Q.coeff l):
  x^s∣Q.eval₂ phi x:=by
 rw[Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self Q.natDegree)]
 apply Finset.dvd_sum
 intro l _
 by_cases low:l< s
 ·have c:x^(s-l)∣phi (Q.coeff l):=by
   apply (pow_dvd_pow_of_dvd root _).trans
   simpa only [map_pow] using _root_.map_dvd phi (jet l low)
  have m:=mul_dvd_mul c (dvd_refl (x^l))
  rw[<-pow_add,show s-l+l=s by omega] at m
  exact m
 ·exact dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.le_of_not_gt low)) _
private theorem uDhH {K:Type*} [Field K] (G:BiPoly (Polynomial K))
  (z:K) (P:K[X]):
  (Polynomial.Bivariate.swap G).eval₂
    (eval₂RingHom (Polynomial.C.comp (evalRingHom z)) P) X=triEval G z P:=by
 induction G using Polynomial.induction_on' with
 | add p q pih qih=>
  rw[map_add,eval₂_add,pih,qih]
  simp[triEval]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add a b ah bh=>
   rw[map_add,map_add,eval₂_add,ah,bh]
   simp[triEval]
  | monomial i a=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[triEval,specializeZ,Polynomial.map_monomial,Polynomial.coe_mapRingHom,
    Polynomial.eval_monomial,Polynomial.eval₂_monomial,Polynomial.coe_eval₂RingHom,RingHom.comp_apply]
   rw[<-C_mul_X_pow_eq_monomial]
   ac_rfl
theorem uBE8 {K:Type*} [Field K] (G:BiPoly (Polynomial K)) (x z:K)
  (y P:K[X]) (T:Polynomial K[X]) (s:ℕ)
  (root:(T.map (evalRingHom z)).eval (P.eval x-y.eval z)=0)
  (jet: ∀ l< s,T^(s-l)∣(Polynomial.Bivariate.swap (ucV.lineShift G x y)).coeff l):
  (X-C x)^s∣triEval G z P:=by
 let V:=P.comp (X+C x)-C (y.eval z)
 let phi:Polynomial K[X]→+*K[X]:=eval₂RingHom (Polynomial.C.comp (evalRingHom z)) V
 have rt:(X:K[X])∣phi T:=by
  apply Polynomial.X_dvd_iff.mpr
  have ep:phi T=((T.map (evalRingHom z)).map Polynomial.C).eval V:=by
   dsimp only[phi]
   rw[Polynomial.coe_eval₂RingHom,eval₂_eq_eval_map,map_map]
  rw[ep,coeff_zero_eq_eval_zero]
  have ev:=Polynomial.eval_map_apply (p:=(T.map (evalRingHom z)).map
   (Polynomial.C:K→+*K[X])) (evalRingHom (0:K)) V
  have mm:(((T.map (evalRingHom z)).map (Polynomial.C:K→+*K[X])).map (evalRingHom 0)) =
    (T.map (evalRingHom z)):=by
   have e:(evalRingHom (0:K)).comp (Polynomial.C:K→+*K[X])=RingHom.id K:=by ext a;simp
   rw[map_map,e,Polynomial.map_id]
  rw[mm,Polynomial.coe_evalRingHom] at ev
  rw[<-ev]
  simpa only [V,eval_sub,eval_comp,eval_add,eval_X,eval_C,zero_add] using root
 have h:=uA8M (Polynomial.Bivariate.swap (ucV.lineShift G x y)) phi X T s rt jet
 have hs:(X:K[X])^s∣triEval (ucV.lineShift G x y) z V:=
  (uDhH (ucV.lineShift G x y) z V) ▸ h
 have eq:=uAmL G (C x) y z
 rw[eval_C] at eq
 have comp_eq:=uAsB (specializeZ G z) P x (y.eval z)
 rw[<-eq] at comp_eq
 have comp:(triEval G z P).comp (X+C x)=triEval (ucV.lineShift G x y) z V:=comp_eq
 rw[<-comp] at hs
 let ψ:K[X]→+*K[X]:=compRingHom (X-C x)
 have d:=_root_.map_dvd ψ hs
 change (X^s).comp (X-C x)∣((triEval G z P).comp (X+C x)).comp (X-C x) at d
 simpa only [pow_comp,X_comp,comp_assoc,add_comp,C_comp,sub_add_cancel,comp_X] using d
private theorem sum_on {I:Type*} [Fintype I] [DecidableEq I] (S:Finset I) (a:ℕ):
  (∑ i:I,if i∈S then a else 0)=S.card*a:=by
 rw[<-Finset.sum_filter,show Finset.univ.filter (·∈S)=S by ext i;simp,Finset.sum_const]
 simp
theorem capture {K I:Type*} [Field K] [Fintype I] [DecidableEq I]
  (x:I↪K) (y:I-> K[X]) (G:BiPoly (Polynomial K)) (z:K) (P:K[X])
  (m s W:ℕ) (fit tailSites forcedSites:Finset I) (forced:forcedSites⊆fit)
  (tails:I-> Polynomial K[X])
  (agreement: ∀ i∈fit,P.eval (x i)=(y i).eval z)
  (ord: ∀ i,ucV.OrdGE G (x i) (y i)
   (m+(if i∈tailSites then s else 0)+(if i∈forcedSites then 3*s else 0)))
  (jets: ∀ i∈tailSites,∀ l< s,(tails i)^(s-l)∣
   (Polynomial.Bivariate.swap (ucV.lineShift G (x i) (y i))).coeff l)
  (miss: ∀ i∈tailSites,i∉fit ->
   ((tails i).map (evalRingHom z)).eval (P.eval (x i)-(y i).eval z)=0)
  (degree:(triEval G z P).natDegree<= W)
  (load:W< m*fit.card+s*(tailSites.card+3*forcedSites.card)):
  triEval G z P=0:=by
 classical
 by_contra ne
 let power (i:I):=(if i∈fit then m else 0)+(if i∈tailSites then s else 0)+
  (if i∈forcedSites then 3*s else 0)
 have div (i:I) (_:i∈(Finset.univ:Finset I)):(X-C (x i))^(power i)∣triEval G z P:=by
  by_cases h:i∈fit
  ·have r:=ucV.uAF2 G (x i) z (y i) P _
    (ord i) (agreement i h) ne
   apply (le_rootMultiplicity_iff (p:=triEval G z P) ne).mp
   change power i<=(triEval G z P).rootMultiplicity (x i)
   rw[show power i=m+(if i∈tailSites then s else 0)+(if i∈forcedSites then 3*s else 0) by
    simp only[power,ite_eq_left h]]
   exact r
  have hf:i∉forcedSites:=fun f=> h (forced f)
  by_cases t:i∈tailSites
  ·simpa only [power,ite_eq_right h,ite_eq_right hf,ite_eq_left t,zero_add,add_zero] using
    uBE8 G (x i) z (y i) P (tails i) s (miss i t h) (jets i t)
  ·simp only[power,ite_eq_right h,ite_eq_right hf,ite_eq_right t,zero_add,pow_zero,one_dvd]
 have cap:=(ubY.utE Finset.univ x x.injective
  (triEval G z P) ne power div).trans degree
 have tall:(∑ i:I,power i)=m*fit.card+s*(tailSites.card+3*forcedSites.card):=by
  simp only[power,Finset.sum_add_distrib,sum_on]
  ring
 rw[tall] at cap
 exact (not_le_of_gt load) cap
end ProximityPrize.SubmissionBinaryLower.uAQS
end
section
namespace ProximityPrize.SubmissionBinaryLower.utQ
open Polynomial ubi ucq BCHKSSubstitutionVanish
open urL (Box InBox)
open scoped BigOperators
set_option maxHeartbeats 1000000
local notation (priority := high) "X" => Polynomial.X
abbrev Columns (w q W T d:ℕ):=
 Σ j:Fin (d+1),Box (W-w*j.val) (T-q*j.val)
theorem uAr7 (w q W T d:ℕ):
  Fintype.card (Columns w q W T d)=
   ∑ j∈Finset.range (d+1),(W-w*j+1)*(T-q*j+1):=by
 simp only[Columns,Fintype.card_sigma,Box,Fintype.card_prod,Fintype.card_fin]
 exact Fin.sum_univ_eq_sum_range (fun j=> (W-w*j+1)*(T-q*j+1)) (d+1)
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def poly {w q W T d:ℕ} (v:Columns w q W T d-> K):BiPoly (Polynomial K):=
 ∑ j:Fin (d+1),monomial j.val (urL.decode
  (D:=W-w*j.val) (H:=T-q*j.val) (fun i=> v ⟨j,i⟩))
private theorem poly_coeff {w q W T d:ℕ} (v:Columns w q W T d-> K) (j:Fin (d+1)):
  (poly v).coeff j.val=urL.decode (fun i=> v ⟨j,i⟩):=by
 classical
 unfold poly
 rw[Polynomial.finsetSum_coeff,Finset.sum_eq_single j]
 ·simp
 ·intro i _ ne
  have n:i.val≠j.val:=fun e=> ne (Fin.ext e)
  simp[coeff_monomial,Finsupp.single_apply,n]
 ·exact fun h=> (h (Finset.mem_univ _)).elim
theorem uBB1 (w q W T d:ℕ):Function.Injective (poly (K:=K) (w:=w) (q:=q) (W:=W) (T:=T) (d:=d)):=by
 intro a b eq
 funext ⟨j,i⟩
 have e:=congrArg (fun p:BiPoly (Polynomial K)=> p.coeff j.val) eq
 rw[poly_coeff,poly_coeff] at e
 exact congrFun (urL.uAsu _ _ e) i
theorem uAWL {w q W T d:ℕ} (v:Columns w q W T d-> K):(poly v).natDegree<= d:=by
 unfold poly
 apply natDegree_sum_le_of_forall_le
 intro j _
 exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp j.isLt)
theorem uABb {w q W T d:ℕ} (v:Columns w q W T d-> K) (spatial:w*d<= W):
  (∀ y x,(((poly v).coeff y).coeff x).natDegree<= T) /\
   (∀ y x,((poly v).coeff y).coeff x≠0->x+w*y<= W):=by
 have small (y x:ℕ) (h:y<= d):
   ((poly v).coeff y).natDegree<= W-w*y/\(((poly v).coeff y).coeff x).natDegree<= T-q*y:=by
  let j:Fin (d+1):=⟨y,by omega⟩
  have cap:=urL.decode_box (D:=W-w*j.val) (H:=T-q*j.val) (fun i=> v ⟨j,i⟩)
  rw[<-poly_coeff v j] at cap
  exact ⟨cap.1,cap.2 x⟩
 have large (y:ℕ) (h:d< y):(poly v).coeff y=0:=
  coeff_eq_zero_of_natDegree_lt ((uAWL v).trans_lt h)
 constructor
 ·intro y x
  rcases le_or_gt y d with h | h
  ·exact (small y x h).2.trans (Nat.sub_le ..)
  ·simp[large y h]
 ·intro y x ne
  have h:y<= d:=by by_contra r;exact ne (by simp[large y (by omega)])
  have weight:w*y<= W:=(Nat.mul_le_mul_left w h).trans spatial
  have hd:=(le_natDegree_of_ne_zero ne).trans (small y x h).1
  omega
noncomputable def polyLinear (w q W T d:ℕ):
  (Columns w q W T d-> K)→ₗ[K]BiPoly (Polynomial K) where
 toFun:=poly
 map_add' a b:=by
  simp only[poly,urL.decode,Pi.add_apply,map_add,Finset.sum_add_distrib]
 map_smul' a b:=by
  simp only[poly,urL.decode,Pi.smul_apply,Finset.smul_sum,smul_monomial,RingHom.id_apply]
private theorem uDLa {D H:ℕ} (p:Polynomial K[X]) (b:InBox p D H) (x:K) (i:ℕ):
  ((p.comp (X+C (C x))).coeff i).natDegree<= H:=by
 change ((taylor (C x) p).coeff i).natDegree<= H
 rw[p.as_sum_range,map_sum,Polynomial.finsetSum_coeff]
 apply natDegree_sum_le_of_forall_le
 intro j _
 rw[taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]
 rw[<-map_pow]
 have r:(C (x^(j-i))*(j.choose i:K[X])).natDegree=0:=by
  rw[<-map_natCast (Polynomial.C:K→+*K[X]),<-C_mul,natDegree_C]
 exact natDegree_mul_le.trans (by rw[r,add_zero];exact b.2 j)
private theorem uDLb {w q W T d:ℕ} (v:Columns w q W T d-> K)
  (x:K) (y:K[X]) (hy:y.natDegree<= q) (seed:q*d<= T) (j:Fin (d+1)) (l i:ℕ):
  (((uiq x y) (monomial j.val (urL.decode
   (D:=W-w*j.val) (H:=T-q*j.val) (fun k=> v ⟨j,k⟩)))).coeff l |>.coeff i).natDegree<= T-q*l:=by
 let g:=urL.decode (D:=W-w*j.val) (H:=T-q*j.val) (fun k=> v ⟨j,k⟩)
 have h:InBox g (W-w*j.val) (T-q*j.val):=urL.decode_box _
 rw[<-C_mul_X_pow_eq_monomial,map_mul,map_pow,uA28,uAUi,coeff_C_mul,coeff_X_add_C_pow]
 have cchoose (a:ℕ):(a:Polynomial K[X])=C (C (a:K)):=by
  rw[map_natCast,map_natCast]
 rw[cchoose,<-map_pow,<-C_mul,coeff_mul_C]
 by_cases high:j.val< l
 ·rw[Nat.choose_eq_zero_of_lt high]
  simp
 have le:=uDLa g h x i
 have ye:(y^(j.val-l)*(C (j.val.choose l:K))).natDegree<=(j.val-l)*q:=by
  apply natDegree_mul_le.trans
  rw[natDegree_C,add_zero]
  exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ hy)
 apply natDegree_mul_le.trans
 have jcap:q*j.val<= T:=(Nat.mul_le_mul_left q (Nat.lt_succ_iff.mp j.isLt)).trans seed
 have sub:=Nat.add_le_add le ye
 have eq:(T-q*j.val)+(j.val-l)*q=T-q*l:=by
  rw[mul_comm (j.val-l),Nat.mul_sub_left_distrib]
  have h:=Nat.mul_le_mul_left q (Nat.le_of_not_gt high)
  omega
 exact sub.trans eq.le
theorem uAlx {w q W T d:ℕ} (v:Columns w q W T d-> K)
  (x:K) (y:K[X]) (hy:y.natDegree<= q) (seed:q*d<= T) (l i:ℕ):
  ((((ucV.lineShift (poly v) x y).coeff l).coeff i)).natDegree<= T-q*l:=by
 rw[<-u0S,poly,map_sum,Polynomial.finsetSum_coeff,Polynomial.finsetSum_coeff]
 exact natDegree_sum_le_of_forall_le _ _ (fun j _=> uDLb v x y hy seed j l i)
end ProximityPrize.SubmissionBinaryLower.utQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwO
open Polynomial ubi utQ
open urL (InBox box_pow uAd9 uBEb)
open scoped BigOperators
set_option maxHeartbeats 1000000
local notation (priority := high) "X" => Polynomial.X
abbrev OrdRows {I:Type*} (r:I->ℕ) (q T:ℕ):=
 Σ i:I,Σ j:Fin (r i),Fin (r i-j.val) × Fin (T-q*j.val+1)
theorem uBAR {I:Type*} [Fintype I] (r:I->ℕ) (q T:ℕ):
  Fintype.card (OrdRows r q T)=∑ i,∑ j∈Finset.range (r i),(r i-j)*(T-q*j+1):=by
 simp only[OrdRows,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 apply Finset.sum_congr rfl
 intro i _
 exact Fin.sum_univ_eq_sum_range (fun j=> (r i-j)*(T-q*j+1)) (r i)
private theorem coeff_swap {R:Type*} [CommRing R] (P:Polynomial R[X]) (a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=> simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=> simp only[map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]
variable {K:Type*} [Field K] [CharP K 2]
private theorem uDLi {w q W T d:ℕ} (v:Columns w q W T d-> K)
  (x:K) (y:K[X]):(ucV.lineShift (poly v) x y).natDegree<= d:=by
 change (((taylor (C y) (poly v)).map (Polynomial.compRingHom (X+C (C x))))).natDegree<= d
 apply natDegree_map_le.trans
 rw[natDegree_taylor]
 exact uAWL v
theorem jet_box {w q W T d:ℕ} (v:Columns w q W T d-> K)
  (x:K) (y:K[X]) (hy:y.natDegree<= q) (hseed:q*d<= T) (l:ℕ):
  InBox ((Polynomial.Bivariate.swap (ucV.lineShift (poly v) x y)).coeff l) d T:=by
 constructor
 ·apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw[coeff_swap,coeff_eq_zero_of_natDegree_lt ((uDLi v x y).trans_lt hj),coeff_zero]
 ·intro j
  rw[coeff_swap]
  exact (uAlx v x y hy hseed j l).trans (Nat.sub_le _ _)
noncomputable def swappedShift (x:K) (y:K[X]):
  BiPoly (Polynomial K)→ₗ[K]BiPoly (Polynomial K):=
 ((Polynomial.Bivariate.swap (R:=Polynomial K)).toLinearMap.restrictScalars K).comp
  (u9i.uAF8 x y)
theorem uAjK {w q W T d r:ℕ} (v:Columns w q W T d-> K)
  (x:K) (y:K[X]) (hy:y.natDegree<= q) (seed:q*d<= T)
  (zero: ∀ (j:Fin r) (i:Fin (r-j.val)) (a:Fin (T-q*j.val+1)),
   (((ucV.lineShift (poly v) x y).coeff j.val).coeff i.val).coeff a.val=0):
  ucV.OrdGE (poly v) x y r:=by
 intro i j hj
 apply Polynomial.ext
 intro a
 rw[coeff_zero]
 by_cases large:T-q*j< a
 ·exact coeff_eq_zero_of_natDegree_lt ((uAlx v x y hy seed j i).trans_lt large)
 ·have jn:j< r:=by omega
  have in':i< r-j:=by omega
  have an:a< T-q*j+1:=by omega
  exact zero ⟨j,jn⟩ ⟨i,in'⟩ ⟨a,an⟩
theorem interpolate {I:Type*} [Fintype I] {w q W T d s H:ℕ}
  (x:I-> K) (y:I-> K[X]) (hy: ∀ i,(y i).natDegree<= q) (r:I->ℕ)
  (E:Finset I) (tail:I-> Polynomial K[X])
  (nonzero: ∀ i∈E,tail i≠0)
  (bounded: ∀ i∈E,InBox (tail i) 2 H)
  (span:w*d<= W) (seed:q*d<= T)
  (width:2*s<= d) (height:H*s<= T)
  (fee:Fintype.card (OrdRows r q T)+E.card*(∑ l:Fin s,(s-l.val))*(2*(T+1)+H*(d+1)) <
   Fintype.card (Columns w q W T d)):
  ∃ G:BiPoly (Polynomial K),G≠0/\G.natDegree<= d /\
   (∀ j i,((G.coeff j).coeff i).natDegree<= T) /\
   (∀ z (P:K[X]),P.natDegree<= w->(triEval G z P).natDegree<= W) /\
   ucT.Weighted.ubm G w<= W /\
   (∀ i,ucV.OrdGE G (x i) (y i) (r i)) /\
   ∀ i∈E,∀ l< s,(tail i)^(s-l)∣(Polynomial.Bivariate.swap (ucV.lineShift G (x i) (y i))).coeff l:=by
 classical
 let C₀:=Columns w q W T d
 let R₀:=OrdRows r q T
 let L:=E × Fin s
 let b (j:L):=s-j.2.val
 let dh (j:L):=2*b j
 let sh (j:L):=H*b j
 let D (j:L):=d-dh j
 let ZH (j:L):=T-sh j
 have bd (j:L):dh j<= d:=(Nat.mul_le_mul_left 2 (Nat.sub_le ..)).trans width
 have bs (j:L):sh j<= T:=(Nat.mul_le_mul_left H (Nat.sub_le ..)).trans height
 have completeD (j:L):D j+dh j=d:=Nat.sub_add_cancel (bd j)
 have completeH (j:L):ZH j+sh j=T:=Nat.sub_add_cancel (bs j)
 let shifted (i:I):(C₀-> K)→ₗ[K]BiPoly (Polynomial K):=
  (u9i.uAF8 (x i) (y i)).comp (polyLinear w q W T d)
 let O:(C₀-> K)→ₗ[K](R₀-> K):=
  {toFun:=fun v ⟨i,j,k,a⟩=> (((shifted i v).coeff j.val).coeff k.val).coeff a.val
   map_add':=fun u v=> by funext ⟨i,j,k,a⟩;simp[coeff_add]
   map_smul':=fun a v=> by funext ⟨i,j,k,l⟩;simp[Polynomial.coeff_smul] }
 let J (j:L):(C₀-> K)→ₗ[K]Polynomial K[X]:=
  ((Polynomial.lcoeff (Polynomial K[X]) j.2.val).restrictScalars K).comp
   ((swappedShift (x j.1) (y j.1)).comp (polyLinear w q W T d))
 let Q (j:L):=(tail j.1)^(b j)
 have qcap (j:L):InBox (Q j) (dh j) (sh j):=by
  simpa only [Q,dh,sh,Nat.mul_comm 2,Nat.mul_comm H] using box_pow (bounded j.1 j.1.property) (b j)
 have jq (j:L) (v:C₀-> K):InBox (J j v) (D j+dh j) (ZH j+sh j):=by
  rw[completeD,completeH]
  exact jet_box v (x j.1) (y j.1) (hy j.1) seed j.2.val
 have growth (j:L):
   (D j+dh j+1)*(ZH j+sh j+1)<=(D j+1)*(ZH j+1)+b j*(2*(T+1)+H*(d+1)):=by
  rw[completeD,completeH]
  calc
   _<=(D j+1)*(ZH j+1)+dh j*(T+1)+sh j*(d+1):=
    uBEb d T (dh j) (sh j) (bd j) (bs j)
   _=_:=by dsimp only[dh,sh];ring
 have all:=Finset.sum_le_sum (fun j (_:j∈Finset.univ)=> growth j)
 simp only[Finset.sum_add_distrib,<-Finset.sum_mul] at all
 have sites:(∑ j:L,b j)=E.card*(∑ l:Fin s,(s-l.val)):=by
  rw[Fintype.sum_prod_type]
  simp[L,b,nsmul_eq_mul]
 rw[sites] at all
 have sc:Fintype.card R₀+(∑ j:L,(D j+dh j+1)*(ZH j+sh j+1)) <
   Fintype.card C₀+(∑ j:L,(D j+1)*(ZH j+1)):=by
  have fee':Fintype.card R₀+E.card*(∑ l:Fin s,(s-l.val))*(2*(T+1)+H*(d+1))<
    Fintype.card C₀:=fee
  omega
 obtain ⟨v,vne,vord,vjets⟩:=uAd9 O J Q D ZH dh sh
  (fun j=> pow_ne_zero _ (nonzero _ j.1.property)) qcap jq sc
 have pzero:poly (0:C₀-> K)=0:=(polyLinear w q W T d).map_zero
 refine ⟨poly v,fun h=> vne (uBB1 w q W T d (h.trans pzero.symm)),uAWL v,
  (uABb v span).1, ?_, ?_, ?_, ?_⟩
 ·intro z P hp
  exact BCHKSSubstitutionVanish.uAm3 (poly v) z P w W hp (uABb v span).2
 ·unfold ucT.Weighted.ubm
  apply Finset.sup_le
  intro j hj
  have hne:(poly v).coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have hd:=(uABb v span).2 j ((poly v).coeff j).natDegree
   (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hne)
  omega
 ·intro i
  apply uAjK v _ _ (hy i) seed
  intro j k l
  exact congrFun vord ⟨i,j,k,l⟩
 ·intro i hi l ls
  exact vjets (⟨i,hi⟩,⟨l,ls⟩)
end ProximityPrize.SubmissionBinaryLower.uwO
end
end
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
section
open Polynomial ubi ucn
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
structure Deck (L:Type*) where
 keys:Finset (List L)
 wt:List L -> ℕ
 pos:∀e∈keys,e≠[]
 unit:∀e∈keys,10000<= wt e/\5∣wt e
variable {L:Type*} [Field L] [CharP L 2]
noncomputable def Deck.cost (d:Deck L):ℕ := ∑k∈d.keys,(d.wt k)^2
noncomputable def Deck.reward (d:Deck L) (P:L[X]):ℕ :=
 ∑k∈d.keys,if keyMatches k P then d.wt k else 0
noncomputable def Deck.count (d:Deck L) (P:L[X]):ℕ :=
 ∑k∈d.keys,if keyMatches k P then 1 else 0
end
section
open Polynomial ubi ucn ubY
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
namespace N47
noncomputable abbrev ι:K →+* L:=algebraMap K L
noncomputable abbrev x (i:I):=ι (BinaryIRSProfile.domain i)
noncomputable abbrev y (D:ubN) (i:I):=ι (D.y i)
noncomputable abbrev a (D:ubN) (i:I):=ι ((D.gj 2).eval (BinaryIRSProfile.domain i))
noncomputable abbrev f (D:ubN):BiPoly L:=D.f0.map (mapRingHom ι)
noncomputable abbrev h (D:ubN):BiPoly L:=D.f1.map (mapRingHom ι)
noncomputable abbrev H (D:ubN):=D.W_F-1048574
abbrev R (D:ubN):=4*D.W_F+5*H D-20*1048575
noncomputable abbrev sf (D:ubN) (i:I):=shiftBi (x i) (y D i) (f D)
noncomputable abbrev sh (D:ubN) (i:I):=shiftBi (x i) (y D i) (h D)
end N47
open N47
structure ChartNative47 (D:ubN):Prop where
 fc:(f D).natDegree<=5
 hc:(h D).natDegree=4
 rn:resultant (f D) (h D) 5 4≠0
 rd:(resultant (f D) (h D) 5 4).natDegree<= R D
 fw:WeightedCap 1048575 D.W_F (f D)
 hw:WeightedCap 1048575 (H D) (h D)
 inf:residue (infinityChart 1048575 D.W_F (f D))≠0\/residue (infinityChart 1048575 (H D) (h D))≠0
 prim:∀z:L,residue (shiftBi z 0 (f D))≠0\/residue (shiftBi z 0 (h D))≠0
 low:∀i:I,D.k i<=1 -> ∃m:ℕ,(m=2*D.k i-1\/m=2*D.k i) /\
  OrdinaryOrder (sf D i) m/\OrdinaryOrder (sh D i) m /\
  (¬OrdinaryOrder (sf D i) (m+1)\/¬OrdinaryOrder (sh D i) (m+1))
 hodd:∀(i:I) (j:ℕ),j%2=1 -> (sh D i).coeff j=0
 fodd:∀(i:I) (a b:ℕ),a%2=1 -> b%2=1 -> ((sf D i).coeff b).coeff a=0
 two:∀i:I,D.k i=2 -> residue (sh D i)=monomial 4 (a D i) /\
  OrdinaryOrder (sf D i) 3/\OrdinaryOrder (sh D i) 3 /\
  OrdinaryOrder (corrected (sf D i) (sh D i)) 5 /\
  (¬OrdinaryOrder (sf D i) 5\/¬OrdinaryOrder (sh D i) 5)
 fr:∀i:I,residue (sh D i)=0 -> residue (sf D i)≠0
 fe:∀(i:I) (j:ℕ),(sf D i).coeff (2*j+1)=((sh D i).coeff (2*j)).derivative
 ec:∀(i:I) (j:ℕ),((sf D i).coeff (2*j)).derivative=0
 three:∀i:I,D.k i=3 -> OrdinaryOrder (sh D i) 5/\¬OrdinaryOrder (sh D i) 6 /\
  OrdinaryOrder (corrected (sf D i) (sh D i)) 7
 force:∀i:I,D.k i=3 -> ∀P:L[X],(f D).eval P=(h D).eval P*P.derivative ->
  P.eval (x i)=y D i
end
section
open Polynomial ubi ucn
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
variable {L:Type*} [Field L] [CharP L 2]
section
theorem u8R (E:List (Event L)) (distinct:E.Pairwise (fun x y=>x.1≠y.1))
  (pos:∀e∈E,0< e.2) (nonempty:∀e∈E,e.1≠[]) :
  ∃ d:Deck L,d.cost=10000^2*eventCost E /\
   (∀P:L[X],d.reward P=10000*eventReward E P/\d.count P<=eventReward E P) /\
   (∀k,k∈d.keys↔∃ n,(k,n)∈E)/\(∀e∈E,d.wt e.1=10000*e.2):=by
 induction E with
 | nil =>
  refine ⟨⟨∅,fun _=>0,by simp,by simp⟩,?_⟩
  simp[Deck.cost,Deck.count,Deck.reward,eventReward,eventCost]
 | cons e E ih =>
  obtain ⟨diff,rest⟩:=List.pairwise_cons.mp distinct
  obtain ⟨d,c,r,key,wt⟩:=ih rest (fun j hj => pos j (List.mem_cons_of_mem _ hj))
   (fun j hj => nonempty j (List.mem_cons_of_mem _ hj))
  have no:e.1 ∉ d.keys:=by
   intro h
   obtain ⟨n,hn⟩:=(key e.1).mp h
   exact diff _ hn rfl
  let w (k:List L):=if k=e.1 then 10000*e.2 else d.wt k
  have old (k:List L) (hk:k∈d.keys):w k=d.wt k:=by
   exact if_neg (by rintro rfl; exact no hk)
  have new:w e.1=10000*e.2:=if_pos rfl
  have base:=pos e (List.mem_cons_self ..)
  let d':Deck L:={
   keys:=insert e.1 d.keys
   wt:=w
   pos:=by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    ·exact nonempty _ (List.mem_cons_self ..)
    ·exact d.pos _ hk
   unit:=by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    ·rw[new]
     exact ⟨by omega,⟨2000*e.2,by ring⟩⟩
    ·rw[old k hk]
     exact d.unit _ hk }
  refine ⟨d',?_,?_,?_,?_⟩
  ·have h:(∑k∈d.keys,(w k)^2)=d.cost :=
    Finset.sum_congr rfl fun k hk => by rw[old k hk]
   change (∑k∈insert e.1 d.keys,(w k)^2)=_
   rw[Finset.sum_insert no,h,new,c]
   simp only[eventCost,List.map_cons,List.sum_cons]
   ring
  ·intro P
   have h:(∑k∈d.keys,if keyMatches k P then w k else 0)=d.reward P :=
    Finset.sum_congr rfl fun k hk => by rw[old k hk]
   obtain ⟨rr,dc⟩:=r P
   have z:eventReward (e::E) P=(if keyMatches e.1 P then e.2 else 0)+eventReward E P:=rfl
   constructor
   ·change (∑k∈insert e.1 d.keys,if keyMatches k P then w k else 0)=_
    rw[Finset.sum_insert no,h,new,rr,z]
    split_ifs<;>ring
   ·change (∑k∈insert e.1 d.keys,if keyMatches k P then 1 else 0)<=_
    rw[Finset.sum_insert no,z]
    unfold Deck.count at dc
    split_ifs<;>omega
  ·intro k
   change k∈insert e.1 d.keys↔_
   rw[Finset.mem_insert,key]
   constructor
   ·rintro (rfl | ⟨n,hn⟩)
    ·exact ⟨e.2,List.mem_cons_self ..⟩
    ·exact ⟨n,List.mem_cons_of_mem _ hn⟩
   ·rintro ⟨n,hn⟩
    rcases List.mem_cons.mp hn with he | hn
    ·exact Or.inl (congrArg Prod.fst he)
    ·exact Or.inr ⟨n,hn⟩
  ·intro j hj
   change w j.1=_
   rcases List.mem_cons.mp hj with rfl | hj
   ·exact new
   ·exact (old _ ((key j.1).mpr ⟨j.2,hj⟩)).trans (wt _ hj)
end
namespace Deck
noncomputable def overlay (d e:Deck L):Deck L where
 keys:=d.keys ∪ e.keys
 wt:=fun k => (if k∈d.keys then d.wt k else 0)+(if k∈e.keys then e.wt k else 0)
 pos:=by
  intro k hk
  rcases Finset.mem_union.mp hk with h|h
  ·exact d.pos _ h
  ·exact e.pos _ h
 unit:=by
  intro k hk
  constructor
  ·rcases Finset.mem_union.mp hk with h|h
   ·rw[if_pos h]
    exact (d.unit _ h).1.trans (Nat.le_add_right _ _)
   ·rw[if_pos h]
    exact (e.unit _ h).1.trans (Nat.le_add_left _ _)
  ·refine dvd_add ?_ ?_
   ·split_ifs with h
    ·exact (d.unit _ h).2
    ·exact dvd_zero 5
   ·split_ifs with h
    ·exact (e.unit _ h).2
    ·exact dvd_zero 5
theorem sum_extend {J:Type*} {s t:Finset J} (h:s⊆t) (f:J->ℕ) :
  (∑k∈t,if k∈s then f k else 0)=∑k∈s,f k:=by
 rw[<- Finset.sum_filter]
 have u:t.filter (fun k=> k∈s)=s:=by
  ext k
  exact Finset.mem_filter.trans (and_iff_right_of_imp fun x=>h x)
 rw[u]
theorem u7x (d e:Deck L) :
  (d.overlay e).cost=d.cost+e.cost+2*(∑ k∈e.keys,if k∈d.keys then d.wt k*e.wt k else 0):=by
 unfold cost
 let t:=d.keys ∪ e.keys
 have a:d.keys⊆t:=Finset.subset_union_left
 have b:e.keys⊆t:=Finset.subset_union_right
 conv_rhs =>
  rw[<-sum_extend a (fun k=>(d.wt k)^2),<-sum_extend b (fun k=>(e.wt k)^2),
   <-sum_extend b (fun k=>if k∈d.keys then d.wt k*e.wt k else 0),Finset.mul_sum,
   <-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro k _
 simp only[overlay]
 split_ifs<;>ring
theorem u49 (d e:Deck L) (P:L[X]) :
  (d.overlay e).reward P=d.reward P+e.reward P:=by
 unfold reward
 let t:=d.keys ∪ e.keys
 have a:d.keys⊆t:=Finset.subset_union_left
 have b:e.keys⊆t:=Finset.subset_union_right
 conv_rhs =>
  rw[<-sum_extend a (fun k=>if keyMatches k P then d.wt k else 0),
   <-sum_extend b (fun k=>if keyMatches k P then e.wt k else 0),<-Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro k _
 simp only[overlay]
 split_ifs<;>ring
theorem u48 (d e:Deck L) (P:L[X]) :
  (d.overlay e).count P<= d.count P+e.count P:=by
 unfold count
 let t:=d.keys ∪ e.keys
 have a:d.keys⊆t:=Finset.subset_union_left
 have b:e.keys⊆t:=Finset.subset_union_right
 conv_rhs =>
  rw[<-sum_extend a (fun k=>if keyMatches k P then 1 else 0),
   <-sum_extend b (fun k=>if keyMatches k P then 1 else 0),<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k hk
 rcases Finset.mem_union.mp hk with h|h
 ·rw[if_pos h]
  exact Nat.le_add_right _ _
 ·rw[if_pos h]
  exact Nat.le_add_left _ _
end Deck
end
end ProximityPrize.SubmissionBinaryLower.ucD
end
namespace ProximityPrize.SubmissionBinaryLower.ucD.Tip52
open Polynomial ubi ucn
open scoped Classical BigOperators
section
set_option maxHeartbeats 650000
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
private theorem span60 (H T U:L[X]) (m:ℕ) (v:(X:L[X])^m∣H) (un:U.eval 0≠0)
  (eq:(H*T).derivative=T^2*U):(X:L[X])^(m-1)∣T:=by
 by_cases z:T=0
 ·rw[z];exact dvd_zero _
 have n:U≠0:=by intro h;apply un;simp[h]
 let j:=rootMultiplicity 0 T
 have r:(X:L[X])^j∣T:=by simpa using (le_rootMultiplicity_iff z).mp (le_rfl:j<=_)
 have d:(X:L[X])^(m+j)∣H*T:=by rw[pow_add];exact mul_dvd_mul v r
 have t:(X:L[X])^(m+j-1)∣(H*T).derivative:=by
  obtain ⟨q,e⟩:=d
  rw[e,derivative_mul,derivative_X_pow]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
 rw[eq] at t
 have a:=(le_rootMultiplicity_iff (mul_ne_zero (pow_ne_zero 2 z) n) (a:=0)).mpr
    (show (X-C 0)^(m+j-1)∣T^2*U by simpa using t)
 rw[rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 z) n),rootMultiplicity_eq_zero un,pow_two,rootMultiplicity_mul (mul_ne_zero z z)] at a
 exact dvd_trans (pow_dvd_pow _ (show m-1<=j by unfold j at *;omega)) r
theorem meet60 (f h:BiPoly L) (fc:f.natDegree<=5) (hc:h.natDegree<=5)
  (hodd:∀j:ℕ,j%2=1->h.coeff j=0)
  (fe:∀j,f.coeff (2*j+1)=(h.coeff (2*j)).derivative)
  (P Q:L[X]) (pg:f.eval P=h.eval P*P.derivative) (qg:f.eval Q=h.eval Q*Q.derivative)
  (p0:P.eval 0=0) (q0:Q.eval 0=0) (unit:(f.coeff 2).coeff 0≠(h.coeff 2).coeff 0*Q.coeff 1)
  (m:ℕ) (v:(X:L[X])^m∣h.eval P):(X:L[X])^(m-1)∣Q-P:=by
 rw[CharTwo.sub_eq_add]
 let U:=f.coeff 2+f.coeff 3*Q+(f.coeff 4+f.coeff 5*Q)*(Q+P)^2+(h.coeff 2+h.coeff 4*(Q+P)^2)*Q.derivative
 refine span60 (h.eval P) _ U m v ?_ ?_
 ·simp only[U,eval_add,eval_mul,eval_pow,q0,p0,zero_add,mul_zero,add_zero,ne_eq,<-coeff_zero_eq_eval_zero,coeff_derivative]
  simpa [<-CharTwo.sub_eq_add,sub_eq_zero] using unit
 have he (T:L[X]):h.eval T=h.coeff 0+h.coeff 2*T^2+h.coeff 4*T^4:=by
  rw[eval_eq_sum_range' (n:=6) (by omega)]
  simp[Finset.sum_range_succ,hodd 1 rfl,hodd 3 rfl,hodd 5 rfl]
 have hp:(h.eval P).derivative=f.coeff 1+f.coeff 3*P^2+f.coeff 5*P^4:=by
  have d2:(P^2).derivative=0:=by simp[pow_two,CharTwo.add_self_eq_zero,mul_comm]
  have d4:(P^4).derivative=0:=by rw[show 4=2*2 by decide,pow_mul,pow_two (P^2),derivative_mul];simp[d2]
  rw[he,derivative_add,derivative_add,derivative_mul,derivative_mul,d2,d4,
   <-show f.coeff 1=(h.coeff 0).derivative from fe 0,<-show f.coeff 3=(h.coeff 2).derivative from fe 1,<-show f.coeff 5=(h.coeff 4).derivative from fe 2]
  ring
 have e:h.eval P*P.derivative+h.eval Q*Q.derivative=f.eval P+f.eval Q:=by rw[pg,qg]
 rw[he,he,eval_eq_sum_range' (n:=6) (by omega),eval_eq_sum_range' (n:=6) (by omega)] at e
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at e
 rw[derivative_mul,hp,he,derivative_add]
 unfold U
 rw[CharTwo.add_sq]
 have zz:(2:L[X])=0:=CharTwo.two_eq_zero
 linear_combination e+(f.coeff 0+f.coeff 1*(Q+P)+f.coeff 3*P^3+f.coeff 5*P^5-(f.coeff 4+f.coeff 5*Q)*P^2*Q^2-
  (h.coeff 2*Q^2+h.coeff 4*Q^4+h.coeff 4*P^2*Q^2)*Q.derivative)*zz
end
section
set_option maxHeartbeats 600000
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L]
noncomputable def weight (d:Deck L) (k:List L):ℕ:=if k∈d.keys then d.wt k else 0
theorem key60 {d:Deck L} {y z:L} {m lc:ℕ} (l:0<lc) (P:L[X]) (py:P.eval 0=y) (pz:P.coeff 1=z)
  (raw:d.reward P=lc*m) (big:4<=m) (a:weight d [y]=2*lc) (b:weight d [y,z]=2*lc)
  (wf:∀k:List L,k.head?=some y->weight d k=0\/weight d k=lc\/weight d k=2*lc):
  ∃c:List L,3<=c.length/\weight d c<=lc/\(∀Q:L[X],keyMatches c Q->Q.coeff 1=z)/\∀Q:L[X],(X:L[X])^(m-1)∣Q-P->keyMatches c Q:=by
 let k (j:ℕ):=List.ofFn (fun i:Fin (j+1)=>P.coeff i.val)
 have size (j:ℕ):(k j).length=j+1:=by simp[k]
 have fit (j:ℕ):keyMatches (k j) P:=by
  intro i
  exact (List.get_ofFn (fun i:Fin (j+1)=>P.coeff i.val) i).symm
 have one (j:ℕ):(k j).head?=some y:=by simp[k,List.ofFn_succ,coeff_zero_eq_eval_zero,py]
 suffices ∃j∈Finset.range (m-1),weight d (k j)<=lc by
  obtain ⟨j,hj,lj⟩:=this
  have hi:2<=j:=by
   by_contra! t
   interval_cases j
   ·rw[show k 0=[y] by simp[k,List.ofFn_succ,coeff_zero_eq_eval_zero,py],a] at lj;omega
   ·rw[show k 1=[y,z] by simp[k,List.ofFn_succ,coeff_zero_eq_eval_zero,py,pz],b] at lj;omega
  refine ⟨k j,by rw[size];omega,lj,?_,?_⟩
  ·intro Q hq
   let i:Fin (k j).length:=⟨1,by rw[size];omega⟩
   exact (hq i).trans (((fit j i).symm).trans pz)
  intro Q hQ i
  have lt:=Finset.mem_range.mp hj
  have le:=i.isLt
  have jl:=size j
  have c:=X_pow_dvd_iff.mp hQ i.val (by omega)
  rw[coeff_sub,sub_eq_zero] at c
  exact c.trans (fit j i)
 by_contra! no
 have e (j:ℕ) (hj:j∈Finset.range (m-1)):weight d (k j)=2*lc:=by
  have t:=no j hj
  have v:=wf _ (one j)
  omega
 have sub:(Finset.range (m-1)).image k⊆d.keys:=by
  intro q hq
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hq
  by_contra nn
  have t:=no j hj
  simp[weight,nn] at t
 have inj:Function.Injective k:=by
  intro i j h
  have u:=congrArg List.length h
  simpa only [size,Nat.add_right_cancel_iff] using u
 have lim:=(Finset.sum_le_sum_of_subset (f:=fun q=>if keyMatches q P then d.wt q else 0) sub)
 rw[Finset.sum_image inj.injOn] at lim
 change (∑j∈Finset.range (m-1),if keyMatches (k j) P then d.wt (k j) else 0)<=d.reward P at lim
 have eq (j:ℕ) (hj:j∈Finset.range (m-1)):(if keyMatches (k j) P then d.wt (k j) else 0)=2*lc:=by
  rw[if_pos (fit j),<-e j hj,weight,if_pos (sub (Finset.mem_image_of_mem k hj))]
 rw[Finset.sum_congr rfl eq,Finset.sum_const,Finset.card_range,smul_eq_mul,raw] at lim
 have x:=Nat.mul_lt_mul_of_pos_right (show m<(m-1)*2 by omega) l
 rw[Nat.mul_assoc,Nat.mul_comm m] at x
 exact x.not_ge lim
end
end ProximityPrize.SubmissionBinaryLower.ucD.Tip52
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial ubi ucn
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
variable {L:Type*} [Field L] [CharP L 2]
local notation (priority := high) "X" => Polynomial.X
namespace Tip52
private theorem cm0 (a b:L[X]): (a*b).coeff 0=a.coeff 0*b.coeff 0:=by
 simp[coeff_zero_eq_eval_zero]
private theorem cm1 (a b:L[X]): (a*b).coeff 1=a.coeff 0*b.coeff 1+a.coeff 1*b.coeff 0:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp[Finset.sum_range_succ]
private theorem cm2 (a b:L[X]): (a*b).coeff 2 =
  a.coeff 0*b.coeff 2+a.coeff 1*b.coeff 1+a.coeff 2*b.coeff 0:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp[Finset.sum_range_succ]
private theorem cm3 (a b:L[X]): (a*b).coeff 3 =
  a.coeff 0*b.coeff 3+a.coeff 1*b.coeff 2+a.coeff 2*b.coeff 1+a.coeff 3*b.coeff 0:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp[Finset.sum_range_succ]
private theorem cm4 (a b:L[X]): (a*b).coeff 4 =
  a.coeff 0*b.coeff 4+a.coeff 1*b.coeff 3+a.coeff 2*b.coeff 2+a.coeff 3*b.coeff 1+a.coeff 4*b.coeff 0:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp[Finset.sum_range_succ]
private theorem coeffs (p:BiPoly L) (P:L[X]) (pn:p.natDegree<=5)
  (ord:OrdinaryOrder p 2) (p11:(p.coeff 1).coeff 1=0) (p13:(p.coeff 1).coeff 3=0)
  (p31:(p.coeff 3).coeff 1=0) (hz:P.coeff 0=0):
  (p.eval P).coeff 0=0/\(p.eval P).coeff 1=0 /\
  (p.eval P).coeff 2=(p.coeff 0).coeff 2+(p.coeff 2).coeff 0*(P.coeff 1)^2 /\
  (p.eval P).coeff 3=(p.coeff 0).coeff 3+(p.coeff 1).coeff 2*P.coeff 1+
   (p.coeff 2).coeff 1*(P.coeff 1)^2+(p.coeff 3).coeff 0*(P.coeff 1)^3 /\
  (p.eval P).coeff 4=(p.coeff 0).coeff 4+(p.coeff 2).coeff 2*(P.coeff 1)^2+
   (p.coeff 4).coeff 0*(P.coeff 1)^4+(p.coeff 2).coeff 0*(P.coeff 2)^2+
   ((p.coeff 1).coeff 2+(p.coeff 3).coeff 0*(P.coeff 1)^2)*P.coeff 2:=by
 have p00:=ord 0 0 (by decide)
 have p10:=ord 1 0 (by decide)
 have p01:=ord 0 1 (by decide)
 have pp: (P*P).coeff 3=0:=by
  rw[cm3,hz,zero_mul,mul_zero,add_zero,mul_comm (P.coeff 2),zero_add,CharTwo.add_self_eq_zero]
 have sq:(P*P).coeff 4=(P.coeff 2)^2:=by
  rw[cm4,hz,zero_mul,mul_zero,zero_add,add_zero,mul_comm (P.coeff 3),add_right_comm,
   CharTwo.add_self_eq_zero,zero_add,pow_two]
 rw[eval_eq_sum_range' (n:=6) (by omega)]
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_succ,pow_zero,one_mul,mul_one,
  coeff_add,pp,sq,cm2,cm3,cm4,cm0,cm1,hz,p00,p01,p10,p11,p13,p31,
  zero_mul,mul_zero,add_zero,zero_add]
 ring_nf
 simp
private def leading (p:BiPoly L) (z:L):L:=(p.coeff 0).coeff 2+(p.coeff 2).coeff 0*z^2
private def side (p:BiPoly L) (z:L):L:=(p.coeff 0).coeff 4+(p.coeff 2).coeff 2*z^2+(p.coeff 4).coeff 0*z^4
private theorem contact (p q:BiPoly L) (pn:p.natDegree<=5) (qn:q.natDegree<=5)
  (fo:OrdinaryOrder p 2) (ho:OrdinaryOrder q 2)
  (hodd:∀j:ℕ,j%2=1->q.coeff j=0)
  (fodd:∀a b:ℕ,a%2=1->b%2=1->(p.coeff b).coeff a=0)
  (fe:∀j,p.coeff (2*j+1)=(q.coeff (2*j)).derivative)
  (P:L[X]) (hz:P.coeff 0=0) (g:p.eval P=q.eval P*P.derivative):
  leading p (P.coeff 1)=leading q (P.coeff 1)*P.coeff 1 /\
  (q.eval P).coeff 2=leading q (P.coeff 1) /\
  ((q.eval P).coeff 2=0->(q.eval P).coeff 3=0->
   side p (P.coeff 1)+(p.coeff 2).coeff 0*(P.coeff 2)^2=
   (side q (P.coeff 1)+(q.coeff 2).coeff 0*(P.coeff 2)^2)*P.coeff 1):=by
 obtain ⟨_,_,f2,_,f4⟩:=coeffs p P pn fo (fodd 1 1 rfl rfl) (fodd 3 1 rfl rfl) (fodd 1 3 rfl rfl) hz
 have h1:=hodd 1 rfl
 have h3:=hodd 3 rfl
 obtain ⟨a,b,h2,hc,h4⟩:=coeffs q P qn ho (by rw[h1,coeff_zero]) (by rw[h1,coeff_zero])
  (by rw[h3,coeff_zero]) hz
 have der:P.derivative.coeff 0=P.coeff 1:=by simp[coeff_derivative]
 refine ⟨?_,h2,?_⟩
 ·change _=leading q (P.coeff 1)*_
  unfold leading
  rw[<-f2,g,cm2,a,b,der,h2,zero_mul,zero_mul,zero_add,zero_add]
 intro c d
 have f12:(p.coeff 1).coeff 2=(q.coeff 0).coeff 3:=by
  rw[show p.coeff 1=(q.coeff 0).derivative from fe 0,coeff_derivative]
  simp[CharTwo.two_eq_zero]
 have f30:(p.coeff 3).coeff 0=(q.coeff 2).coeff 1:=by
  rw[show p.coeff 3=(q.coeff 2).derivative from fe 1,coeff_derivative]
  simp
 rw[h1,h3] at hc h4
 simp only[coeff_zero,zero_mul,add_zero] at hc h4
 rw[f12,f30,<-hc,d,zero_mul,add_zero] at f4
 unfold side
 rw[<-f4,<-h4,g,cm4,a,b,c,d,der]
 simp
private theorem sqinj {z w:L} (e:z^2=w^2):z=w:=by
 have t:(z-w)^2=0:=by
  rw[sub_sq,e,show (2:L)=0 from CharTwo.two_eq_zero,zero_mul,zero_mul,sub_zero,CharTwo.add_self_eq_zero]
 exact sub_eq_zero.mp (by by_contra n;exact pow_ne_zero 2 n t)
private theorem stiff (p q:BiPoly L)
  (fo:OrdinaryOrder p 2) (ho:OrdinaryOrder q 2)
  (ex:¬OrdinaryOrder p 3\/¬OrdinaryOrder q 3)
  (f11:(p.coeff 1).coeff 1=0) (h11:(q.coeff 1).coeff 1=0)
  {z w:L} (ne:z≠w) (h:leading q z=0) (f:leading p z=leading q z*z)
  (g:leading p w=leading q w*w):
  leading q w≠0/\(p.coeff 2).coeff 0≠(q.coeff 2).coeff 0*z:=by
 rw[h,zero_mul] at f
 have zz:w^2-z^2≠0:=sub_ne_zero.mpr (fun e=>ne (sqinj e.symm))
 have step (a:BiPoly L) (a0:leading a z=0):leading a w=(a.coeff 2).coeff 0*(w^2-z^2):=by
  unfold leading at *
  linear_combination a0
 have next (a:BiPoly L) (o:OrdinaryOrder a 2) (one:(a.coeff 1).coeff 1=0)
   (az:leading a z=0) (aw:leading a w=0):OrdinaryOrder a 3:=by
  have v:(a.coeff 2).coeff 0=0:=by
   rw[step a az] at aw
   exact (mul_eq_zero.mp aw).resolve_right zz
  unfold leading at az
  rw[v,zero_mul,add_zero] at az
  intro i j ij
  by_cases lo:i+j<2
  ·exact o i j lo
  rcases (show (i=0/\j=2)\/(i=1/\j=1)\/(i=2/\j=0) by omega) with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>assumption
 have n:leading q w≠0:=by
  intro m
  rw[m,zero_mul] at g
  exact ex.elim (fun v=>v (next p fo f11 f g)) (fun v=>v (next q ho h11 h m))
 refine ⟨n,?_⟩
 intro a
 have d:leading q w*z=leading q w*w:=by
  rw[<-g,step p f,step q h,a]
  ring
 exact ne (mul_left_cancel₀ n d)
theorem uDfv (f h:BiPoly L) (x y:L) (fc:f.natDegree<=5) (hc:h.natDegree=4)
  (fo:OrdinaryOrder (shiftBi x y f) 2) (ho:OrdinaryOrder (shiftBi x y h) 2)
  (ex:¬OrdinaryOrder (shiftBi x y f) 3\/¬OrdinaryOrder (shiftBi x y h) 3)
  (hodd:∀j:ℕ,j%2=1->(shiftBi x y h).coeff j=0)
  (fodd:∀a b:ℕ,a%2=1->b%2=1->((shiftBi x y f).coeff b).coeff a=0)
  (fe:∀j,(shiftBi x y f).coeff (2*j+1)=((shiftBi x y h).coeff (2*j)).derivative)
  {P W:L[X]} (p0:(taylor x P).eval 0=y) (w0:(taylor x W).eval 0=y)
  (pg:f.eval P=h.eval P*P.derivative) (wg:f.eval W=h.eval W*W.derivative)
  (ne:(taylor x P).coeff 1≠(taylor x W).coeff 1)
  (p2:(taylor x (h.eval P)).coeff 2=0):
  (taylor x (h.eval W)).coeff 2≠0 /\
  ((shiftBi x y f).coeff 2).coeff 0≠((shiftBi x y h).coeff 2).coeff 0*(taylor x P).coeff 1:=by
 let a:=shiftBi x y f
 let b:=shiftBi x y h
 have contact' (R:L[X]) (r0:(taylor x R).eval 0=y) (rg:f.eval R=h.eval R*R.derivative):
   leading a ((taylor x R).coeff 1)=leading b ((taylor x R).coeff 1)*(taylor x R).coeff 1 /\
   (taylor x (h.eval R)).coeff 2=leading b ((taylor x R).coeff 1) /\
   ((taylor x (h.eval R)).coeff 2=0->(taylor x (h.eval R)).coeff 3=0->
    side a ((taylor x R).coeff 1)+(a.coeff 2).coeff 0*((taylor x R).coeff 2)^2=
    (side b ((taylor x R).coeff 1)+(b.coeff 2).coeff 0*((taylor x R).coeff 2)^2)*(taylor x R).coeff 1):=by
  have c:=contact a b ((uo8 f x y).le.trans fc)
   ((uo8 h x y).le.trans (by omega)) fo ho hodd fodd fe (taylor x R-C y)
   (by rw[coeff_zero_eq_eval_zero,eval_sub,r0,eval_C,sub_self]) (by
    unfold a b
    rw[unu,unu,rg,taylor_mul,taylor_derivative,derivative_sub,derivative_C,sub_zero])
  unfold b at c
  rw[unu] at c
  simpa only [coeff_sub,coeff_C,ite_eq_right (show (1:ℕ)≠0 by decide),ite_eq_right (show (2:ℕ)≠0 by decide),sub_zero] using c
 obtain ⟨pf,ph,pd⟩:=contact' P p0 pg
 obtain ⟨wf,wh,_⟩:=contact' W w0 wg
 obtain ⟨n,c⟩:=stiff a b fo ho ex (fodd 1 1 rfl rfl) (by unfold b;rw[hodd 1 rfl,coeff_zero])
  ne (ph.symm.trans p2) pf wf
 exact ⟨wh ▸ n,c⟩
private theorem take (d:Deck L) (e:Deck L):
  (d.overlay e).cost=d.cost+e.cost+2*(∑ k∈e.keys,weight d k*e.wt k):=by
 rw[Deck.u7x]
 simp only[weight,ite_mul,zero_mul]
theorem uApj (d:Deck L) {y z:L} {P:L[X]} (py:P.eval 0=y) (pz:P.coeff 1=z):
  weight d [y]+weight d [y,z]<=d.reward P:=by
 have h:keyMatches [y] P:=by simp[keyMatches,coeff_zero_eq_eval_zero,py]
 have g:keyMatches [y,z] P:=by
  rw[us6]
  simp only[keyMatches,List.length_singleton,Fin.forall_fin_one,Fin.val_zero,u2w,zero_add]
  simp[py,pz]
 let U:Finset (List L):={[y],[y,z]}
 have sub:U.filter (·∈d.keys) ⊆ d.keys:=fun _ t=>(Finset.mem_filter.mp t).2
 unfold Deck.reward
 refine le_trans ?_ (Finset.sum_le_sum_of_subset sub)
 rw[Finset.sum_filter]
 unfold U
 rw[Finset.sum_insert (by simp),Finset.sum_singleton]
 simp[h,g,weight]
private theorem two (P:L[X]) (y z:L):keyMatches [y,z] P↔P.eval 0=y/\P.coeff 1=z:=by
 rw[us6]
 simp only[keyMatches,List.length_singleton,Fin.forall_fin_one,Fin.val_zero,
  u2w,zero_add]
 simp[eq_comm]
private theorem one (P:L[X]) (y:L):keyMatches [y] P↔P.eval 0=y:=by
 simp[keyMatches,coeff_zero_eq_eval_zero]
private noncomputable def uAB3 (y:L):Deck L where
 keys:={[y]}
 wt:=fun _=>40500
 pos:=by intro k hk;simp at hk;subst k;simp
 unit:=by intro k _;exact ⟨by decide,by decide⟩
theorem ufk (d:Deck L) (y:L) (sm:weight d [y]<=10000):
 ∃e:Deck L,e.cost<=d.cost+2450250000/\[y]∈e.keys/\40500<=e.wt [y]/\∀P:L[X],
  d.reward P+(if P.eval 0=y then 40500 else 0)<=e.reward P/\e.count P<=d.count P+2:=by
 refine ⟨d.overlay (uAB3 y),?_,Finset.mem_union.mpr (Or.inr (by simp[uAB3])),?_,?_⟩
 ·rw[take]
  simp only[Deck.cost,uAB3,Finset.sum_singleton]
  omega
 ·simp[Deck.overlay,uAB3]
 intro P
 constructor
 ·rw[Deck.u49]
  simp only[Deck.reward,uAB3,Finset.sum_singleton,one,le_refl]
 refine (Deck.u48 _ _ _).trans (Nat.add_le_add_left ?_ _)
 simp only[Deck.count,uAB3,Finset.sum_singleton]
 split <;> decide
private noncomputable def twin (y w:L) (c:List L) (len:2<=c.length):Deck L where
 keys:={[y],c,[y,w]}
 wt:=fun k=>if k=[y] then 27000 else 13500
 pos:=by
  intro k hk
  simp at hk
  rcases hk with rfl|rfl|rfl
  ·simp
  ·intro h;simp[h] at len
  ·simp
 unit:=by intro k _;split<;>exact ⟨by decide,by decide⟩
theorem branch (f h:BiPoly L) (x y:L) (fc:f.natDegree<=5) (hc:h.natDegree=4)
  (fo:OrdinaryOrder (shiftBi x y f) 2) (ho:OrdinaryOrder (shiftBi x y h) 2)
  (ex:¬OrdinaryOrder (shiftBi x y f) 3\/¬OrdinaryOrder (shiftBi x y h) 3)
  (hodd:∀j:ℕ,j%2=1->(shiftBi x y h).coeff j=0)
  (fodd:∀a b:ℕ,a%2=1->b%2=1->((shiftBi x y f).coeff b).coeff a=0)
  (fe:∀j,(shiftBi x y f).coeff (2*j+1)=((shiftBi x y h).coeff (2*j)).derivative)
  (V:Finset L) (size:V.card=2) (d:Deck L)
  (weight_eq:∀k:List L,k.head?=some y-> weight d k=0\/weight d k=10000\/weight d k=20000)
  (F:L[X]->Prop)
  (graph:∀P,F P-> h.eval P≠0/\f.eval P=h.eval P*P.derivative)
  (raw:∀P,F P-> d.reward (taylor x P)=10000*rootMultiplicity x (h.eval P))
  (full:∀z∈V,∃P,F P/\(taylor x P).eval 0=y/\(taylor x P).coeff 1=z)
  (hit:∀P,F P->(taylor x P).eval 0=y->(taylor x P).coeff 1∈V):
  ∃e:Deck L,e.cost<=d.cost+2450250000/\[y]∈e.keys/\40500<=e.wt [y]/\∀P,F P->
   d.reward (taylor x P)+(if (taylor x P).eval 0=y then 40500 else 0)<=e.reward (taylor x P) /\
   e.count (taylor x P)<=d.count (taylor x P)+2:=by
 by_cases sm:weight d [y]<=10000
 ·obtain ⟨e,c,k,w,pay⟩:=ufk d y sm
  exact ⟨e,c,k,w,fun P _=>pay (taylor x P)⟩
 have lo:=weight_eq [y] rfl
 have main70:weight d [y]=20000:=by omega
 have v (P:L[X]) (hp:F P) (py:(taylor x P).eval 0=y) {z:L} (pz:(taylor x P).coeff 1=z)
   (i:ℕ) (budget:10000*i<weight d [y]+weight d [y,z]):(taylor x (h.eval P)).coeff i=0:=by
  have a:=uApj d py pz
  rw[raw P hp] at a
  have ne:= (graph P hp).1
  have lb:i+1<=rootMultiplicity x (h.eval P):=by omega
  have b:=(le_rootMultiplicity_iff ne).mp lb
  obtain ⟨c,e⟩:=b
  apply X_pow_dvd_iff.mp _ _ (show i < i+1 by omega)
  rw[e,taylor_mul,taylor_pow]
  simp[taylor_apply,add_comm]
 obtain ⟨z,w,ne,eq,larger⟩:∃z w:L,z≠w/\V={z,w}/\weight d [y,w]<=weight d [y,z]:=by
  obtain ⟨z,w,ne,eq⟩:=Finset.card_eq_two.mp size
  obtain a|a:=le_total (weight d [y,w]) (weight d [y,z])
  ·exact ⟨z,w,ne,eq,a⟩
  ·exact ⟨w,z,ne.symm,eq.trans (Finset.pair_comm z w),a⟩
 have zc:=weight_eq [y,z] rfl
 have wc:=weight_eq [y,w] rfl
 obtain ⟨c,len,neq,cap,atZ,onZ⟩:∃c:List L,2<=c.length/\c≠[y,w]/\
   2*weight d [y]+weight d c+weight d [y,w]<=50000/\
   (∀Q:L[X],keyMatches c Q->Q.coeff 1=z)/\
   ∀Q,F Q->(taylor x Q).eval 0=y->(taylor x Q).coeff 1=z->keyMatches c (taylor x Q):=by
  by_cases easy:2*weight d [y]+weight d [y,z]+weight d [y,w]<=50000
  ·exact ⟨[y,z],le_rfl,by simp[ne],easy,fun Q h=>((two _ _ _).mp h).2,fun Q _ hy hz=>(two _ _ _).mpr ⟨hy,hz⟩⟩
  obtain ⟨P,hp,py,pz⟩:=full z (by simp[eq])
  obtain ⟨W,hw,wy,wz⟩:=full w (by simp[eq])
  have n:(taylor x P).coeff 1≠(taylor x W).coeff 1:=by rwa [pz,wz]
  obtain ⟨r,u⟩:=uDfv f h x y fc hc fo ho ex hodd fodd fe py wy (graph P hp).2
   (graph W hw).2 n (v P hp py pz 2 (by omega))
  have h0:weight d [y]=20000/\weight d [y,z]=20000/\weight d [y,w]=0:=by
   have hw0:weight d [y]+weight d [y,w]<=20000:=by
    by_contra! hg
    exact r (v W hw wy wz 2 (by omega))
   omega
  have br:=uApj d py pz
  rw[raw P hp] at br
  obtain ⟨c,len,cost,atZ,common⟩:=key60 (lc:=10000) (by decide) _ py pz (raw P hp) (by omega) h0.1 h0.2.1 weight_eq
  have neq:c≠[y,w]:=by intro a;rw[a] at len;simp at len
  refine ⟨c,by omega,neq,by omega,atZ,?_⟩
  intro Q hq qy qz
  apply common
  have conv (S:L[X]) (hs:F S):(shiftBi x y f).eval (taylor x S-C y)=(shiftBi x y h).eval (taylor x S-C y)*(taylor x S-C y).derivative:=by
   rw[unu,unu,(graph S hs).2,taylor_mul,taylor_derivative,derivative_sub,derivative_C,sub_zero]
  rw[<-sub_sub_sub_cancel_right (taylor x Q) (taylor x P) (C y)]
  apply meet60 _ _ ((uo8 f x y).le.trans fc) ((uo8 h x y).le.trans (by omega))
   hodd fe _ _ (conv P hp) (conv Q hq)
  ·simp[py]
  ·simp[qy]
  ·simpa [coeff_sub,pz,qz] using u
  ·rw[unu,uqU]
   exact (le_rootMultiplicity_iff (graph P hp).1).mp le_rfl
 have a:c≠[y]:=by intro e;rw[e] at len;simp at len
 refine ⟨d.overlay (twin y w c len),?_,Finset.mem_union.mpr (Or.inr (by simp[twin])),?_,?_⟩
 ·rw[take]
  unfold Deck.cost
  simp[twin,a,Ne.symm a,neq]
  omega
 ·simp only[Deck.overlay,twin,Finset.mem_insert,Finset.mem_singleton,true_or,↓reduceIte]
  unfold weight at main70
  omega
 intro P hp
 have choose:(taylor x P).eval 0=y->(taylor x P).coeff 1=z\/(taylor x P).coeff 1=w:=by
  intro h
  simpa [eq] using hit P hp h
 constructor
 ·rw[Deck.u49]
  apply Nat.add_le_add_left
  unfold Deck.reward
  by_cases h:(taylor x P).eval 0=y
  ·rcases choose h with r|r
   ·simp[twin,a,Ne.symm a,neq,h,one,two,onZ P hp h r];omega
   ·simp[twin,a,Ne.symm a,neq,h,one,two,r];omega
  ·simp[h]
 refine (Deck.u48 _ _ _).trans (Nat.add_le_add_left ?_ _)
 change (∑k∈({[y],c,[y,w]}:Finset (List L)),if keyMatches k (taylor x P) then 1 else 0)<=_
 rw[Finset.sum_insert (by simp[Ne.symm a]),Finset.sum_insert (by simp[neq]),Finset.sum_singleton]
 by_cases h:keyMatches c (taylor x P)
 ·have r:=(atZ _ h).trans_ne ne
  rw[if_pos h,if_neg (fun v=>r ((two _ _ _).mp v).2)]
  split<;>decide
 ·rw[if_neg h]
  split_ifs<;>decide
end Tip52
end ProximityPrize.SubmissionBinaryLower.ucD
end
end
