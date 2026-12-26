import ProximityPrize.SubmissionBinaryLower.B6401KerD2
import ProximityPrize.SubmissionBinaryLower.Derivations68
/- Private Binary 64.70 development; Apache-2.0. Generic lemmas adapted from Proximity Prize Contributors (public #913 commit 4456876687b36f168dbb89ba3944d5de01f152f1), earlier #910 sources, and private 64.69 work. Preserves upstream attribution. -/
/- Generic affirmative tilted quadratic interpolation, port of #910 with agreement count as a parameter. -/
import ProximityPrize.SubmissionBinaryLower.BinaryQuadModel6470
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadTilt6470
open BinaryQuadMultipliers6470 (mult mult_le mult_load)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401KerD2 B6401KerDOrders
open B6401PointSurplus (twOrdGE_evalZLocal_sum evalZContact_sum_kerD)
open B6402PrimarySystem B6402QuotientSpace B6402SeedCoordinates B6402MixedDegree
open B6402DimensionBudget B6402WitnessRootLoad P64Caps.Weighted BCHKSSubstitutionVanish
open B6407HybridP64 (linePow BadOn6407)
open BinaryQuadModel6470 (Model)
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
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
theorem resultant_bound_at (A:ℕ) {u₀ u₁:I→K} (f:Model u₀ u₁)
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
end ProximityPrize.SubmissionBinaryLower.BinaryQuadTilt6470
#print axioms ProximityPrize.SubmissionBinaryLower.BinaryQuadTilt6470.resultant_bound_at
