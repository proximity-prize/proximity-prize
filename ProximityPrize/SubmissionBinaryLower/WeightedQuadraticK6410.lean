import ProximityPrize.SubmissionBinaryLower.Derivations68
import ProximityPrize.SubmissionBinaryLower.B6401KerD2
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
set_option Elab.async false

set_option linter.all false

section
namespace ProximityPrize.SubmissionBinaryLower.B6402ScalarEquation
open Polynomial B6401ContactKerD BCHKSSubstitutionVanish
set_option maxHeartbeats 1500000
variable {K:Type*} [Field K] [Fintype K]
theorem count (p:BiPoly (Polynomial K)) (hn:p≠0) (h:ℕ)
  (cap: ∀ j a,((p.coeff j).coeff a).natDegree≤ h) (E:Finset K) (room:E.card+h< Fintype.card K)
  (T:Finset (K[X])) (vanish: ∀ z∉E,∀ Q∈T,BCHKSSubstitutionVanish.triEval p z Q=0):
  T.card≤ p.natDegree:=by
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
  T.card≤ q.roots.toFinset.card:=Finset.card_le_card sub
  _≤q.roots.card:=Multiset.toFinset_card_le _
  _≤q.natDegree:=card_roots' _
  _≤p.natDegree:=natDegree_map_le
end ProximityPrize.SubmissionBinaryLower.B6402ScalarEquation
namespace ProximityPrize.SubmissionBinaryLower.B6407WeightedQuadratic
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401KerD2 B6401KerDOrders
open B6401PointSurplus (twOrdGE_evalZLocal_sum evalZContact_sum_kerD)
open B6402PrimarySystem B6402QuotientSpace B6402SeedCoordinates B6402MixedDegree
open B6402DimensionBudget B6402WitnessRootLoad P64Caps.Weighted BCHKSSubstitutionVanish
open B6407HybridP64 (A linePow BadOn6407)
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
structure Model (u₀ u₁:I→K) where
 WF:ℕ
 fc:KerDIdx wY WF 2→K[X]
 F:ContactPoly (Polynomial K)
 eq:F=∑ e,cC (fc e)*kerDBasisPoly e.1
 weight:wdeg wY F=WF
 slope:F.natDegree=2
 invariant:contactDeriv F=0
 irreducible:Irreducible F
 lifted:Irreducible (liftCRat F)
 k:I→ℕ
 ord: ∀ i,twOrdGE (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ 1 i) fc) (k i)
 exactOrd: ∀ i,∃ a b,a+b=k i∧twCoeff (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ 1 i) fc) a b≠0
 lower:2*(wY-1)≤ WF
end ProximityPrize.SubmissionBinaryLower.B6407WeightedQuadratic
end
namespace ProximityPrize.SubmissionBinaryLower.B6410WeightedQuadratic
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401KerD2 B6401KerDOrders
open B6401PointSurplus (twOrdGE_evalZLocal_sum evalZContact_sum_kerD)
open B6402PrimarySystem B6402QuotientSpace B6402SeedCoordinates B6402MixedDegree
open B6402DimensionBudget B6402WitnessRootLoad P64Caps.Weighted BCHKSSubstitutionVanish
open B6407HybridP64 (linePow BadOn6407)
open B6407WeightedQuadratic (Model)
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def A:ℕ:=1477140
def mult (m d knee k:ℕ):ℕ:=
 if knee<2 then m else m-d+(knee-min k knee)*d
theorem mult_le (m d knee k:ℕ) (hd:d≤m):
  mult m d knee k≤m+(knee-1)*d:=by
 unfold mult
 split_ifs with h
 ·exact Nat.le_add_right _ _
 ·have he:knee*d=(knee-1)*d+d:=by
   calc
    knee*d=(knee-1+1)*d:=by rw[show knee-1+1=knee by omega]
    _=(knee-1)*d+d:=by rw[Nat.add_mul,one_mul]
  have hm:=Nat.mul_le_mul_right d (Nat.sub_le knee (min k knee))
  omega
theorem mult_load (m d knee k:ℕ) (hd:d≤m):
  2*m+(2*knee-3)*d≤2*mult m d knee k+d*(2*k-1):=by
 unfold mult
 split_ifs with h
 ·rw[show 2*knee-3=0 by omega,zero_mul,add_zero]
  exact Nat.le_add_right _ _
 ·by_cases hk:k≤knee
  ·rw[Nat.min_eq_left hk]
   by_cases hz:k=0
   ·subst k
    simp only[Nat.sub_zero,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
    apply Int.ofNat_le.mp
    push_cast [Nat.cast_sub (show 3≤2*knee by omega),Nat.cast_sub hd]
    nlinarith [Nat.cast_nonneg (α:=ℤ) d]
   ·apply Int.ofNat_le.mp
    push_cast [Nat.cast_sub hk,Nat.cast_sub hd,Nat.cast_sub (show 1≤2*k by omega),
     Nat.cast_sub (show 3≤2*knee by omega)]
    ring_nf
    exact le_rfl
  ·rw[Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero]
   have he:(2*knee-3)*d+2*d=(2*knee-1)*d:=by
    rw[← Nat.add_mul,show 2*knee-3+2=2*knee-1 by omega]
   have hm:=Nat.mul_le_mul_right d (show 2*knee-1≤2*k-1 by omega)
   rw[Nat.mul_comm d (2*k-1)]
   omega
private theorem actual_dimensions {E:Type*} [Fintype E] (μ k:E→ℕ)
  (W WF s T H:ℕ)
  (cG:1*(W/(wY-1))≤ T+1) (cF:1*((W-WF)/(wY-1))≤ T-H+1)
  (c₀: ∀ i,1*(s+2*μ i)≤ T+1) (c₁: ∀ i,1*(s-2+2*(μ i-k i))≤ T-H+1)
  (budget:(∑ i,(localSize (μ i) s 1 T-localSize (μ i-k i) (s-2) 1 (T-H))) <
   sourceSize wY W s 1 T-sourceSize wY (W-WF) (s-2) 1 (T-H)):
  (∑ i,Fintype.card (Seeds (μ i) s 1 T))+Fintype.card (Slots wY (W-WF) (s-2) 1 (T-H)) <
  Fintype.card (Slots wY W s 1 T)+(∑ i,Fintype.card (Seeds (μ i-k i) (s-2) 1 (T-H))):=by
 have dim₀ (i:E):=localSize_eq (μ i) s 1 T (c₀ i)
 have dim₁ (i:E):=localSize_eq (μ i-k i) (s-2) 1 (T-H) (c₁ i)
 simp_rw[←dim₀,←dim₁] at budget
 rw[Finset.sum_sub_distrib,←sourceSize_eq _ _ _ _ _ (by decide) cG,
  ←sourceSize_eq _ _ _ _ _ (by decide) cF] at budget
 apply Int.ofNat_lt.mp
 push_cast
 omega
theorem resultant_bound {u₀ u₁:I→K} (f:Model u₀ u₁)
  {seedCap:ℕ} (m s d knee W T WFhi:ℕ) (hd:d≤ m) (hs:2≤ s)
  (hi:f.WF≤ WFhi) (hw:WFhi≤ W)
  (seed:mixed 1 f.F≤ seedCap) (ht:mixed 1 f.F≤ T)
  (gcap:W/(wY-1)≤ T-mixed 1 f.F+1)
  (lcap:s+2*(m+(knee-1)*d)≤ T-mixed 1 f.F+1)
  (budget:let H:=mixed 1 f.F
   (∑ i,(localSize (mult m d knee (f.k i)) s 1 T -
    localSize (mult m d knee (f.k i)-f.k i) (s-2) 1 (T-H))) <
    sourceSize wY W s 1 T-sourceSize wY (W-f.WF) (s-2) 1 (T-H))
  (load:W+d*(WFhi-(wY-1))<(2*m+(2*knee-3)*d)*A):
  ∃ R:BiPoly (Polynomial K),R≠0 ∧
   R.natDegree≤(2*W+s*(WFhi-2*(wY-1)))/wY ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤2*T+s*seedCap) ∧
   ∀ (z:K) (P:K[X]) (S:Finset I),P.natDegree≤ wY→A≤ S.card →
    (∀ i∈S,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    evalContact (evalZContact f.F z) P=0→triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 classical
 let H:=mixed 1 f.F
 let μ (i:I):=mult m d knee (f.k i)
 let axis:=BinaryIRSProfile.domain
 let y:=linePow u₀ u₁ 1
 have μle i:μ i≤m+(knee-1)*d:=mult_le m d knee _ hd
 have cG:1*(W/(wY-1))≤ T+1:=by simp only[one_mul];omega
 have cF:1*((W-f.WF)/(wY-1))≤ T-H+1:=by
  simp only[one_mul]
  exact (Nat.div_le_div_right (Nat.sub_le W f.WF)).trans gcap
 have c₀ i:1*(s+2*μ i)≤ T+1:=by
  simp only[one_mul]
  have:=μle i
  omega
 have c₁ i:1*(s-2+2*(μ i-f.k i))≤ T-H+1:=by
  simp only[one_mul]
  have:=μle i
  omega
 have dimension:=actual_dimensions μ f.k W f.WF s T H cG cF c₀ c₁ budget
 obtain ⟨u,v,_,_,proper,primary,_,gS,gW,gT⟩:=B6402CombinedInterpolation.interpolate
  (β:=Fin 0) (ε:=Fin 0) (by decide:0< wY) hs ht μ f.k axis y
  (B6407HybridP64.linePow_natDegree_le u₀ u₁ 1) f.fc f.F f.eq le_rfl f.irreducible (by rw[f.slope];decide)
  f.invariant f.lifted f.ord f.exactOrd 0 (fun z _=> funext fun j=> Fin.elim0 j)
  (by simpa only [f.weight,f.slope,Fintype.card_fin,add_zero] using dimension)
 let G:=source 1 T u
 let R:=resultant f.F G 2 s
 rw[f.slope] at proper
 have weight:=weightedSupportDegree_resultant_le f.F G wY f.WF W 2 s f.weight.le gW f.lower
 have room:weightedSupportDegree R wY≤2*W+s*(WFhi-2*(wY-1)):=
  weight.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hi _)) _)
 have degree:R.natDegree≤(2*W+s*(WFhi-2*(wY-1)))/wY:=by
  have c:R.coeff R.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr proper
  have bound:=coeffWeight_le_of_ne R wY R.natDegree c
  apply (Nat.le_div_iff_mul_le (by decide:0< wY)).mpr
  rw[Nat.mul_comm]
  exact (Nat.le_add_left _ _).trans (bound.trans room)
 have hZ: ∀ j a,((R.coeff j).coeff a).natDegree≤2*T+s*seedCap:=by
  have leftCap: ∀ j a b,(((f.F.coeff j).coeff a).coeff b).natDegree≤ seedCap:=by
   rw[mixed_le_iff] at seed
   intro j a b
   by_cases zero:((f.F.coeff j).coeff a).coeff b=0
   ·simp[zero]
   ·exact (Nat.le_add_right _ _).trans (seed j a b zero)
  have rightCap: ∀ j a b,(((G.coeff j).coeff a).coeff b).natDegree≤ T:=by
   change mixed 1 G≤ T at gT
   rw[mixed_le_iff] at gT
   intro j a b
   by_cases zero:((G.coeff j).coeff a).coeff b=0
   ·simp[zero]
   ·exact (Nat.le_add_right _ _).trans (gT j a b zero)
  exact degZ_resultant_le f.F G 2 s seedCap T leftCap rightCap
 refine ⟨R,proper,degree,hZ,?_⟩
 intro z P S deg many hit van nonzero
 let fz:=evalZContact f.F z
 have lead:(fz.coeff 1).eval P≠0:=by
  simpa only [fz,evalZContact,coeff_map,coe_mapRingHom,triEval] using nonzero
 have wFz:wdeg wY fz≤ f.WF:=specialize_degree wY f.WF f.F f.weight.le z
 have orders i:biMultGE (axis i) ((y i).eval z) (fz.coeff 1) (2*f.k i-1):=by
  have loc:=twOrdGE_evalZLocal_sum (axis i) (y i) f.fc z (f.ord i)
  have h:=kerD2_local_ords (by decide:0< wY) (axis i) ((y i).eval z) (fun e=> (f.fc e).eval z) loc
  have rep:fz=∑ e,cC ((f.fc e).eval z)*kerDBasisPoly e.1:=by
   change evalZContact f.F z=_
   rw[f.eq,evalZContact_sum_kerD]
  rw[rep]
  exact h.2.1
 have gap:(∑ i∈S,(2*f.k i-1))≤ f.WF-(wY-1):=by
  refine sum_biMultGE_eval_le axis S wY (f.WF-(wY-1)) (fz.coeff 1) P
   (fun i=> 2*f.k i-1) deg ?_ lead ?_
  ·simpa only [one_mul] using wdegBi_coeff_le wFz 1
  ·intro i hi
   have hfit:(y i).eval z=P.eval (axis i):=by
    simpa only [y,axis,B6407HybridP64.eval_linePow,pow_one] using (hit i hi).symm
   rw[←hfit]
   exact orders i
 have hbudget:W<∑ i∈S,2*μ i:=by
  have pts:=Finset.sum_le_sum (s:=S) (fun i _=> mult_load m d knee (f.k i) hd)
  simp only[Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum] at pts
  simp only[Nat.cast_id] at pts
  rw[Nat.mul_comm S.card] at pts
  have a:=Nat.mul_le_mul_left (2*m+(2*knee-3)*d) many
  have b:=Nat.mul_le_mul_left d (gap.trans (Nat.sub_le_sub_right hi (wY-1)))
  rw[←Finset.mul_sum]
  change W<2*∑ i∈S,mult m d knee (f.k i)
  clear * - pts a b load
  omega
 have vanG:evalContact (evalZContact G z) P=0:=by
  by_contra no
  have ords (i:I) (hi:i∈S):(Polynomial.X-C (axis i))^(2*μ i)∣evalContact (evalZContact G z) P:=by
   apply fitted (axis i) (y i) z P f.fc (decode (width 1 T) u) _ _ (primary i) (f.eq ▸ van)
   simpa only [y,axis,B6407HybridP64.eval_linePow,pow_one] using hit i hi
  have le:=sum_ord_univariate_le axis S _ no _ ords
  have cap:=natDegree_evalContact_le wY W (by decide) (evalZContact G z) P deg (specialize_degree _ _ _ gW z)
  exact (not_lt_of_ge (le.trans cap)) hbudget
 exact triEval_resultant_eq_zero f.F G 2 s f.slope.le gS (by omega) z P van vanG
end ProximityPrize.SubmissionBinaryLower.B6410WeightedQuadratic
namespace ProximityPrize.SubmissionBinaryLower.B6410ArkLib
open Polynomial PolynomialDifferential ReedSolomon B6401ListAndMCA
open B6401Params
open B6410WeightedQuadratic (A)
open BCHKSSubstitutionVanish P64LineOrder P64Incidence P64Cofactor P64Charging
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407HybridP64 (BadOn6407)
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
def arklibBoundPowQ (q B H:ℕ):ℚ:=
 let theta:ℚ:=((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)
 let psi:ℚ:=1+(2*(wY:ℚ)-1)*(2*(B:ℚ)-1)+2*((B-(2*wY+1):ℕ):ℚ)
 (2*(B:ℚ)-1)*(H:ℚ)+theta*((q:ℚ)*(B:ℚ)+(H:ℚ)*psi) +
  (q:ℚ)*((N-wY-1:ℕ):ℚ)*(B:ℚ)
lemma ordinaryUnifiedPowerFactorAtOrHeight_le_pow (q B H:ℕ):
  ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY+1) ≤
   max (H:ℚ) (arklibBoundPowQ q B H):=by
 rcases Nat.eq_zero_or_pos B with rfl | hB
 ·rw[ordinaryUnifiedPowerFactorAtOrHeight_zero]
  exact le_max_left _ _
 ·rw[ordinaryUnifiedPowerFactorAtOrHeight_of_pos N wY q B H A (wY+1) hB]
  rw[ordinaryUnifiedPowerFactorAt_succ_eq N wY q B H A (by norm_num[wY,A]) (by norm_num[N,A])]
  have heq:ordinaryUnifiedPowerFactorRaw (((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) N wY q B H =
    arklibBoundPowQ q B H:=by
   unfold ordinaryUnifiedPowerFactorRaw arklibBoundPowQ ordinaryPsi
   have hsub:B-2*wY-1=B-(2*wY+1):=by omega
   have hB1:1≤2*B:=by omega
   have hw1:1≤2*wY:=by norm_num[wY]
   rw[hsub]
   push_cast
   rw[Nat.cast_sub hB1,Nat.cast_sub hw1]
   push_cast
   ring
  rw[heq]
  exact le_max_right _ _
theorem card_le_of_biPoly_pow
  (u₀ u₁:Idx→Fld) (q:ℕ) (hq:1≤q)
  (R:Tri) (B H:ℕ) (hR:R≠0) (hB:R.natDegree≤B)
  (hH: ∀ j a,((R.coeff j).coeff a).natDegree≤H)
  (Vs:Finset Fld) (P:Fld→Fld[X]) (Az:Fld→Finset Idx)
  (hP: ∀ z∈Vs,(P z).natDegree≤wY)
  (hcurve: ∀ z∈Vs,triEval R z (P z)=0)
  (hcard: ∀ z∈Vs,A≤(Az z).card)
  (hmatch: ∀ z∈Vs,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (hbad: ∀ z∈Vs,BadOn6407 u₀ u₁ (Az z)):
  (Vs.card:ℚ)≤max (H:ℚ) (arklibBoundPowQ q B H):=by
 let dom:Fin BinaryIRSProfile.domainSize ↪ Fld:=BinaryIRSProfile.domain
 let u₀':Fin BinaryIRSProfile.domainSize→Fld:=u₀
 let u₁':Fin BinaryIRSProfile.domainSize→Fld:=u₁
 let values:Fin (q+1)→Fin BinaryIRSProfile.domainSize→Fld:=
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
 have hQne:biPolyToDiffPoly R≠0:=biPolyToDiffPoly_ne_zero hR
 have hdeg:(biPolyToDiffPoly R).degreeOf (some 0)≤B:=
  (degreeOf_biPolyToDiffPoly_le R).trans hB
 have hht:MvPolynomial.CoeffNatDegreeLE (biPolyToDiffPoly R) H:=
  coeffNatDegreeLE_biPolyToDiffPoly R hH
 obtain ⟨ex,hexcard,hgood⟩:=ReedSolomon.exists_baseExceptional_ordinaryPowerEquation
  (n:=BinaryIRSProfile.domainSize) (ℓ:=q) dom values
  (biPolyToDiffPoly R) wY H B (wY+1) A
  hQne (by norm_num[wY]) (by norm_num[wY]) (by norm_num[wY,A]) hht hdeg
 have hsub:Vs ⊆ ex:=by
  intro z hz
  by_contra hzex
  have hPdeg:(P z).degree<(wY+1:ℕ):=by
   by_cases h0:P z=0
   ·simp[h0]
   ·exact (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm=>
     Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP z hz) (by omega))
  have hdiff:differentialSpecialization (challengeSpecialization (biPolyToDiffPoly R) z) (P z)=0:=by
   rw[differentialSpecialization_biPolyToDiffPoly]
   exact hcurve z hz
  have hagree:A≤(polynomialAgreementSet dom
    (powerBatchedWord (ℓ:=q) values z) (P z)).card:=by
   refine (hcard z hz).trans (Finset.card_le_card ?_)
   intro i hi
   exact (ReedSolomon.mem_polynomialAgreementSet dom
    (powerBatchedWord (ℓ:=q) values z) (P z) i).mpr (by rw[hword];exact hmatch z hz i hi)
  obtain ⟨Pvec,hPvec_deg,_,hPvec_ag⟩:=hgood z hzex (P z) hPdeg hdiff hagree
  apply hbad z hz
  refine ⟨Pvec 0,Pvec ⟨q,by omega⟩, ?_, ?_, ?_⟩
  ·exact P64Shorten.natDegree_le_of_degree_lt_nat (hPvec_deg 0) le_rfl
  ·exact P64Shorten.natDegree_le_of_degree_lt_nat (hPvec_deg ⟨q,by omega⟩) le_rfl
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
 have hle:(Vs.card:ℚ)≤(ex.card:ℚ):=by exact_mod_cast Finset.card_le_card hsub
 have hexcard':(ex.card:ℚ)≤ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY+1):=by
  simpa only [show BinaryIRSProfile.domainSize=N from rfl] using hexcard
 exact hle.trans (hexcard'.trans (ordinaryUnifiedPowerFactorAtOrHeight_le_pow q B H))
