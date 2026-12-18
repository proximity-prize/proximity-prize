import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleLabels6407
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407QuarticPencil
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
section
open B6401ContactKerD B6401ResLineOrd B6401QuotInterp B6402PrimarySystem B6402HardFactor
open B6407HybridP64 (A linePow)
open P64LineOrder
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "R" => Polynomial K
local notation (priority := high) "X" => Polynomial.X
end
section
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6407Table4Common B6402HardFactor
open B6407HybridP64 (A linePow)
open B6407Table4Common.KerD45Data
open B6407HardScalarResidual (fits)
open B6401PointSurplus (twOrdGE_evalZLocal_sum evalZContact_sum_kerD)
open B6401FactorBound (cLiftZ evalZContact_cLiftZ)
open B6401ListAndMCA (evalZBiPoly)
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private lemma isCoprime_of_forall_dvd_isUnit_poly {L:Type*} [Field L] [DecidableEq L]
  {a b:L[X]} (h: ∀ d:L[X],d ∣ a→d ∣ b→IsUnit d):IsCoprime a b:=by
 have hu:=h (EuclideanDomain.gcd a b) (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b)
 obtain ⟨u,hu'⟩:=hu
 have hbez:=EuclideanDomain.gcd_eq_gcd_ab a b
 rw [← hu'] at hbez
 refine ⟨EuclideanDomain.gcdA a b*(u⁻¹:L[X]ˣ),EuclideanDomain.gcdB a b*(u⁻¹:L[X]ˣ), ?_⟩
 calc
  EuclideanDomain.gcdA a b * ↑u⁻¹*a+EuclideanDomain.gcdB a b * ↑u⁻¹*b
   = (a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b) * ↑u⁻¹:=by ring
  _ = ↑u * ↑u⁻¹:=by rw [← hbez]
  _=1:=Units.mul_inv u
theorem zero_first_impossible (D:KerD45Data)
  (load:2*D.W_F-6*wY+2 < ∑ i∈D.Az,2*D.k i)
  {c b:K[X]} (hne:c≠0∨b≠0)
  (hcop: ∀ d:K[X],d∣c→d∣b→IsUnit d)
  (hsyz: ∀ j:Fin 3,c*D.Cj j+b*D.Bj j=0):False:=by
 have hcb_cop:IsCoprime c b:=isCoprime_of_forall_dvd_isUnit_poly hcop
 have hK: ∀ j:Fin 3, ∃ aux:K[X],D.Cj j=b*aux∧D.Bj j=c*aux:=by
  intro j
  have heq:c*D.Cj j=b*D.Bj j:=by
   have h:=hsyz j
   have hadd:=congrArg (· + b*D.Bj j) h
   have hc:=CharTwo.add_self_eq_zero (b*D.Bj j)
   linear_combination hadd - hc
  by_cases hb0:b=0
  ·subst hb0
   have hc0:c≠0:=hne.resolve_right (by simp)
   rw [zero_mul] at heq
   have hC0:D.Cj j=0:=(mul_eq_zero.mp heq).resolve_left hc0
   -- c is a unit since gcd(c, 0) = 1!
   have hc_u:IsUnit c:=hcop c dvd_rfl (dvd_zero c)
   obtain ⟨u,rfl⟩:=hc_u
   exact ⟨(u⁻¹:K[X]ˣ)*D.Bj j,by rw [hC0,zero_mul],by rw [← mul_assoc,Units.mul_inv,one_mul]⟩
  ·have hb_dvd:b ∣ D.Cj j:=hcb_cop.symm.dvd_of_dvd_mul_left ⟨D.Bj j,heq⟩
   rcases hb_dvd with ⟨aux,hK⟩
   refine ⟨aux,hK, ?_⟩
   apply mul_left_cancel₀ hb0
   rw [← heq,hK];ring
 let Kj:Fin 3→K[X]:=fun j=> Classical.choose (hK j)
 have hKj: ∀ j:Fin 3,D.Cj j=b*Kj j∧D.Bj j=c*Kj j:=fun j=> Classical.choose_spec (hK j)
 let R:K[X]:=b.comp (X^2)+X*c.comp (X^2)
 have hR_ne:R≠0:=by
  intro h0;rcases (even_odd_pair_eq_zero_iff b c).mp h0 with ⟨rfl,rfl⟩
  exact hne.elim (fun h=> h rfl) (fun h=> h rfl)
 have hgj_eq: ∀ j:Fin 3,D.gj j=R*(Kj j).comp (X^2):=by
  intro j;unfold gj R
  rw [(hKj j).1,(hKj j).2,mul_comp,mul_comp];ring
 have hR_deg:R.natDegree≤D.W_F+1 - 5*wY:=by
  have hg2:D.gj 2=R*(Kj 2).comp (X^2):=hgj_eq 2
  have hK2_ne:(Kj 2).comp (X^2)≠0:=by
   intro h0;rw [h0,mul_zero] at hg2;exact D.g2_ne_zero hg2
  have hle:R.natDegree≤(D.gj 2).natDegree:=by
   rw [hg2,natDegree_mul hR_ne hK2_ne];omega
  exact hle.trans (D.natDegree_gj_le 2)
 let S:K[X]:= ∑ j:Fin 3,sqrtPoly (Kj j)*D.P^j.val
 have hRS_sq:R*D.f1.eval D.P=(R*S)^2:=by
  have hf1_eq:D.f1.eval D.P=R*S^2:=by
   have hev_sum:D.f1.eval D.P = ∑ j:Fin 3,(C (D.gj j)*X^(2*j.val)).eval D.P:=by
    rw [D.f1_eq_sum];exact map_sum (Polynomial.evalRingHom D.P) _ _
   rw [hev_sum]
   have hS2:S^2 = ∑ j:Fin 3,(Kj j).comp (X^2)*D.P^(2*j.val):=by
    dsimp only [S]
    have h2p:(2:K[X])=0:=CharTwo.two_eq_zero
    have hfr: ∀ (f:Fin 3→K[X]),(∑ j:Fin 3,f j)^2 = ∑ j:Fin 3,f j^2:=fun f=> by
     rw [Fin.sum_univ_three,Fin.sum_univ_three]
     calc
      (f 0+f 1+f 2)^2
       = f 0^2+f 1^2+f 2^2+2*(f 0*f 1+f 0*f 2+f 1*f 2):=by ring
      _=f 0^2+f 1^2+f 2^2:=by rw [h2p];ring
    rw [hfr];apply Finset.sum_congr rfl;intro j _
    rw [mul_pow,sqrtPoly_sq, ← pow_mul,mul_comm j.val 2]
   rw [hS2,Finset.mul_sum];apply Finset.sum_congr rfl;intro j _
   rw [eval_mul,eval_C,eval_pow,eval_X,hgj_eq j];ring
  rw [hf1_eq];ring
 have hRS_ne:(R*S)^2≠0:=by rw [← hRS_sq];exact mul_ne_zero hR_ne D.f1_eval_P_ne_zero
 have hRS_deg:((R*S)^2).natDegree≤2*D.W_F - 6*wY+2:=by
  rw [← hRS_sq,natDegree_mul hR_ne D.f1_eval_P_ne_zero]
  have h1:=hR_deg;have h2:=D.natDegree_f1_eval_P_le;have h5:=D.hWF_lo
  omega
 have hdvd: ∀ i∈D.Az,(X-C (BinaryIRSProfile.domain i))^(2*D.k i)∣(R*S)^2:=by
  intro i hi
  set x:=BinaryIRSProfile.domain i
  have hd1:(X-C x)^(2*D.k i-1)∣(R*S)^2:=by
   rw [←hRS_sq]
   exact dvd_mul_of_dvd_right (D.pow_dvd_f1_eval_P i hi) R
  have o:=(le_rootMultiplicity_iff hRS_ne).mpr hd1
  have nr:R*S≠0:=fun h=> hRS_ne (by simp [h])
  have even:((R*S)^2).rootMultiplicity x=2*(R*S).rootMultiplicity x:=by
   rw [sq,rootMultiplicity_mul (mul_ne_zero nr nr)]
   omega
  exact (le_rootMultiplicity_iff hRS_ne).mp (by omega)
 have h:=sum_ord_le_natDegree_of_dvd D.Az BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  ((R*S)^2) hRS_ne _ hdvd
 exact (Nat.not_le_of_gt load) (h.trans hRS_deg)
theorem det_excess (D:KerD45Data)
  (load:3*D.W_F-8*wY+1<2*(∑ i:I,detOrd (D.k i))):D.detM=0:=by
 by_contra ne
 have total:=sum_ord_le_natDegree_of_dvd Finset.univ (fun i:I=> BinaryIRSProfile.domain i^2)
  domain_sq_injective D.detM ne _ (fun i _=> D.pow_dvd_detM i)
 have deg:=D.two_mul_natDegree_detM_le
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6407QuarticPencil
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.B6407QuarticPencil
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401ResLineOrd B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6407Table4Common B6407Table4Common.KerD45Data P64LineOrder
open B6407HybridP64 (A linePow BadOn6407)
open B6401ListAndMCA (evalZBiPoly)
open B6401PointSurplus (resY_f0_f1_ne_zero_of_irred_deg1)
open B6401FactorBound (resultant_54_ne_zero card_evalZBiPoly_natDegree_lt_le
 card_evalZ_poly_eq_zero_le degZ_resultant_biPoly_le)
open scoped Classical BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 1800
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "R" => Polynomial K
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] B6407ZeroMiddle.retained_data
end ProximityPrize.SubmissionBinaryLower.B6407QuarticPencil
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407OffPlaneTangent
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6401QuotInterp B6401KerDOrders B6407Table4Common B6407Table4Common.KerD45Data
open B6407Prefix
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.B6407OffPlaneTangent
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407OffPlaneTangent
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6401QuotInterp B6401KerDOrders B6407Table4Common B6407Table4Common.KerD45Data
open B6407Prefix
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
open P64LineOrder B6402MixedDegree
open B6401ListAndMCA (evalZBiPoly)
theorem seed_line_shift {L:Type*} [Field L]
  (P:BiPoly (Polynomial L)) (x:L) (y:L[X]) (z:L):
  evalZBiPoly (lineShift P x y) z=shiftBi x (y.eval z) (evalZBiPoly P z):=by
 let e:=evalRingHom z
 let f:=Polynomial.mapRingHom e
 have hx:f.comp (compRingHom ((X:Polynomial (Polynomial L))+C (C x)))=
   (compRingHom (C x+X)).comp f:=by
  apply RingHom.ext
  intro Q
  change (Q.comp ((X:Polynomial (Polynomial L))+C (C x))).map e=
   (Q.map e).comp (C x+X)
  simp [Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,e,add_comm]
 change ((P.comp (X+C (C y))).map (compRingHom (X+C (C x)))).map f=
  ((P.map f).map (compRingHom (C x+X))).comp (C (C (y.eval z))+X)
 rw [Polynomial.map_map,hx,←Polynomial.map_map]
 simp only [Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,
  Polynomial.coe_mapRingHom,e,Polynomial.coe_evalRingHom,eval_C]
 rw [add_comm (X:BiPoly L)]
 simp [f,e,coe_compRingHom,C_comp]
open B6402HardFactor
open B6407HybridP64 (linePow eval_linePow)
end ProximityPrize.SubmissionBinaryLower.B6407OffPlaneTangent
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation
open Polynomial B6401ContactKerD B6407GradedTailSource B6407GradedTailInterpolation
open B6407GradedTailBox B6407OffPlaneTangent BCHKSSubstitutionVanish
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
end ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation
open Polynomial B6401ContactKerD BCHKSSubstitutionVanish B6407OffPlaneTangent
open B6407GradedTailRoot (local_tail_root)
open scoped BigOperators
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation
end
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6407Table4Common B6407OffPlaneTangent
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open B6407GradedTailBox (InBox)
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree B6402PrimarySystem
open B6407Table4Common B6401ResLineOrd B6402LocalInput
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open B6401ListAndMCA (evalZBiPoly)
open B6401PointSurplus (evalZContact_sum_kerD resY_f0_f1_ne_zero_of_irred_deg1)
open B6401FactorBound (PjZ CjZ BjZ resultant_54_ne_zero card_evalZBiPoly_natDegree_lt_le
 card_evalZ_poly_eq_zero_le degZ_resultant_biPoly_le)
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation "Fld" => BinaryIRSProfile.Field
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
lemma map_PjZ {W_F:ℕ} (f_coord:KerDIdx wY W_F 1→Polynomial Fld) (j:Fin 3) (z:Fld)
  (D:KerD45Data) (hWF:D.W_F=W_F)
  (hfc: ∀ e:KerDIdx wY W_F 1,(f_coord e).eval z=D.f_coord ⟨e.1,hWF ▸ e.2⟩):
  (PjZ f_coord j).map (Polynomial.evalRingHom z)=D.Pj j:=by
 subst hWF
 unfold PjZ KerD45Data.Pj
 rw [Polynomial.map_sum]
 apply Finset.sum_congr rfl;intro e _
 split_ifs
 ·rw [Polynomial.map_monomial,Polynomial.coe_evalRingHom,hfc e]
 ·rw [Polynomial.map_zero]
lemma map_CjZ {W_F:ℕ} (f_coord:KerDIdx wY W_F 1→Polynomial Fld) (j:Fin 3) (z:Fld)
  (D:KerD45Data) (hWF:D.W_F=W_F)
  (hfc: ∀ e:KerDIdx wY W_F 1,(f_coord e).eval z=D.f_coord ⟨e.1,hWF ▸ e.2⟩):
  (CjZ f_coord j).map (Polynomial.evalRingHom z)=D.Cj j:=by
 subst hWF
 unfold CjZ KerD45Data.Cj
 rw [Polynomial.map_sum]
 apply Finset.sum_congr rfl;intro e _
 split_ifs
 ·rw [Polynomial.map_monomial,Polynomial.coe_evalRingHom,hfc e]
 ·rw [Polynomial.map_zero]
lemma map_BjZ {W_F:ℕ} (f_coord:KerDIdx wY W_F 1→Polynomial Fld) (j:Fin 3) (z:Fld)
  (D:KerD45Data) (hWF:D.W_F=W_F)
  (hfc: ∀ e:KerDIdx wY W_F 1,(f_coord e).eval z=D.f_coord ⟨e.1,hWF ▸ e.2⟩):
  (BjZ f_coord j).map (Polynomial.evalRingHom z)=D.Bj j:=by
 subst hWF
 unfold BjZ KerD45Data.Bj
 rw [Polynomial.map_sum]
 apply Finset.sum_congr rfl;intro e _
 split_ifs
 ·rw [Polynomial.map_monomial,Polynomial.coe_evalRingHom,hfc e]
 ·rw [Polynomial.map_zero]
noncomputable def pivot {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (a b j:ℕ):K[X]:=
 (twCoeff (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc) a b).coeff j
theorem pivot_exists {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):
  ∃ a b j:I→ℕ,∀ i,a i+b i=f.k i∧pivot f i (a i) (b i) (j i)≠0:=by
 have each (i:I): ∃ a b j,a+b=f.k i∧pivot f i a b j≠0:=by
  obtain ⟨a,b,sum,ne⟩:=f.exactOrd i
  by_contra! no
  apply ne
  apply Polynomial.ext
  intro j
  exact (no a b j sum).trans (coeff_zero _).symm
 choose a b j h using each
 exact ⟨a,b,j,h⟩
theorem pivot_degree {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q) (hf:mixed q f.F≤ H)
  (i:I) (a b j:ℕ):(pivot f i a b j).natDegree≤ H:=by
 unfold pivot twCoeff
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro n hn
 by_contra nz
 have cap:=factor_series (by decide:0< wY) (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
  (B6407HybridP64.linePow_natDegree_le u₀ u₁ q i) f.fc f.F f.eq hf f.degree a
 have goal:=cap.seed j b n nz
 simp only [zero_mul,zero_add,one_mul] at goal
 omega
end ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation
end
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6407Table4Common
open B6402HardFactor B6402MixedDegree B6402PrimarySystem B6402LocalInput P64LineOrder
open B6407HybridP64 (A linePow BadOn6407)
open B6401ListAndMCA (evalZBiPoly)
open B6401PointSurplus (evalZContact_sum_kerD resY_f0_f1_ne_zero_of_irred_deg1)
open B6401FactorBound (G_val resultant_54_ne_zero card_evalZBiPoly_natDegree_lt_le
 card_evalZ_poly_eq_zero_le degZ_resultant_biPoly_le)
open B6407LabelFibre (exceptional leading leading_ne leading_seed_cap order_three_fits order_three_exceptional)
open B6407TangentInterpolation (pivot pivot_exists pivot_degree)
open scoped Classical BigOperators
set_option maxHeartbeats 2600000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
/-- Native inputs for one actual retained witness. The profile, fit set, and
specialization are fixed by the generic factor and the chosen label. -/
structure NativeAt {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
  (z:K) (P:K[X]) (Az:Finset I) where
 D:KerD45Data
 weight:D.W_F=f.WF
 orders:D.k=f.k
 received: ∀ i,D.y i=u₀ i+z^q*u₁ i
 contact:D.F=evalZContact f.F z
 coord: ∀ e:KerDIdx wY f.WF 1,
  (f.fc e).eval z=D.f_coord ⟨e.val,by rw [weight];exact e.property⟩
 message:D.P=P
 fitSet:D.Az=Az
 exactOrder: ∀ i,¬twOrdGE
  (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1)
 slopeFibre: ∀ i,D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0↔exceptional f i
 primitiveFibre: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0
 oddStable: ∀ i j,j=3∨j=5 →
  ((D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff j=0 ↔
   (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff j=0)
 oddStable4: ∀ i,((D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0 ↔
   (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 4=0)
 forcedFits: ∀ i,D.k i=3→i∈D.Az
 fullFits: ∀ i,i∈D.Az↔D.P.eval (BinaryIRSProfile.domain i)=D.y i
private theorem fibre_swap {F:Type*} [Field F] (g:BiPoly (Polynomial F)) (x z:F):
  (evalXAt g x).map (evalRingHom z)=(evalZBiPoly g z).map (evalRingHom x):=by
 apply Polynomial.ext_iff.mpr
 intro j
 simpa only [evalXAt,evalZBiPoly,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
  Polynomial.coe_evalRingHom,eval_C] using
  (Polynomial.eval_map_apply (p:=g.coeff j) (evalRingHom z) (C x)).symm
private theorem odd_seed_cap {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (x:K) (j:ℕ):
  ((evalXAt (f.F.coeff 0) x).coeff j).natDegree≤ H:=by
 let g:=evalXAt (f.F.coeff 0) x
 let b:=(f.F.coeff 0).coeff j
 change (g.coeff j).natDegree≤ H
 rw [show g.coeff j=Polynomial.eval (C x) b by
  unfold g at ⊢
  simp only [evalXAt,coeff_map,Polynomial.coe_evalRingHom]
  rfl]
 rw [b.eval_eq_sum_range' (Nat.lt_succ_self b.natDegree)]
 apply natDegree_sum_le_of_forall_le
 intro k _
 apply natDegree_mul_le.trans
 have hp:((C x:K[X])^k).natDegree=0:=by rw [←map_pow,natDegree_C]
 rw [hp,add_zero]
 by_cases n:b.coeff k=0
 ·simp [n]
 exact ((mixed_le_iff q H f.F).mp height 0 j k n).trans' (Nat.le_add_right _ _)
private theorem slope_seed_cap {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (x:K):
  (evalXAt (f.F.coeff 1) x).leadingCoeff.natDegree≤ H:=by
 let g:=evalXAt (f.F.coeff 1) x
 let b:=(f.F.coeff 1).coeff g.natDegree
 change g.leadingCoeff.natDegree≤ H
 rw [←coeff_natDegree,show g.coeff g.natDegree=Polynomial.eval (C x) b by
  unfold g at ⊢
  simp only [evalXAt,coeff_map,Polynomial.coe_evalRingHom]
  rfl]
 rw [b.eval_eq_sum_range' (Nat.lt_succ_self b.natDegree)]
 apply natDegree_sum_le_of_forall_le
 intro j _
 apply natDegree_mul_le.trans
 have hp:((C x:K[X])^j).natDegree=0:=by rw [←map_pow,natDegree_C]
 rw [hp,add_zero]
 by_cases n:b.coeff j=0
 ·simp [n]
 exact ((mixed_le_iff q H f.F).mp height 1 g.natDegree j n).trans' (Nat.le_add_right _ _)
private theorem nonzero_mapped_of_coeff {p:K[X][X]} {z:K}
  (live:p.leadingCoeff.eval z≠0):p.map (evalRingHom z)≠0:=by
 intro hz
 have h:=congrArg (fun a:K[X]=> a.coeff p.natDegree) hz
 rw [coeff_map,coeff_zero,Polynomial.coe_evalRingHom,coeff_natDegree] at h
 exact live h
private theorem roots_union_count (p:I→ K[X]) (q:ℕ)
  (h: ∀ i,(p i).natDegree≤42*q):
  (Finset.univ.biUnion fun i=> (p i).roots.toFinset).card≤2097152*(42*q):=by
 classical
 calc
  _ ≤ ∑ i:I,(p i).roots.toFinset.card:=Finset.card_biUnion_le
  _ ≤ ∑ _i:I,42*q:=by
   apply Finset.sum_le_sum
   intro i _
   exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (h i))
  _=_:=by simp [BinaryIRSProfile.card_index,nsmul_eq_mul]
private theorem exact_local_of_pivot {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
  (lo:5242874≤ f.WF) (hi:f.WF≤5872020)
  (z:K) (P:K[X]) (Az:Finset I)
  (pd:P.natDegree≤ wY) (pa:A≤ Az.card)
  (fit: ∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (van:evalContact (evalZContact f.F z) P=0)
  (quart:(evalZBiPoly (f.F.coeff 1) z).natDegree=4)
  (res:resultant (evalZBiPoly (f.F.coeff 0) z) (evalZBiPoly (f.F.coeff 1) z) 5 4≠0)
  (i:I) (j₁ j₂ j₃:ℕ) (tot:j₁+j₂=f.k i) (pivotLive:(pivot f i j₁ j₂ j₃).eval z≠0):
  let D:=(B6407ZeroMiddle.retained_data f lo hi z P Az pd pa fit van quart res).val
  ¬twOrdGE (∑ e,locC (D.f_coord e)*kerDLocalPoly
   (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1):=by
 let D:=(B6407ZeroMiddle.retained_data f lo hi z P Az pd pa fit van quart res).val
 have kd:D.k i=f.k i:=rfl
 have evalLocal:
   evalZLocal (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc) z=
    ∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val:=by
  unfold localized
  rw [show (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val)=
    ∑ e:KerDIdx wY f.WF 1,locC ((f.fc e).eval z)*
     kerDLocalPoly (BinaryIRSProfile.domain i) (u₀ i+z^q*u₁ i) e.val from rfl]
  unfold evalZLocal
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro e _
  change evalZLocal (locC (f.fc e)*kerDLocalPoly (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q i) e.val) z=_
  rw [evalZLocal_mul,evalZLocal_locC,
   evalZLocal_kerDLocalPoly,B6407HybridP64.eval_linePow]
 have ep:=congrArg (fun Q:LocalPoly K=> (twCoeff Q j₁ j₂).coeff j₃) evalLocal
 have px:
   (pivot f i j₁ j₂ j₃).eval z=
    (twCoeff (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val)
     j₁ j₂).coeff j₃:=by
  simpa only [evalZLocal,twCoeff,pivot,coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom] using ep
 change ¬twOrdGE _ (D.k i+1)
 intro o
 apply pivotLive
 rw [px,o j₁ j₂ (by rw [kd,←tot];omega),coeff_zero]
private theorem live_of_no_union_root {F J:Type*} [Field F] [Fintype J] [DecidableEq F]
  (p:J→ F[X]) (z:F) (out:z∉Finset.univ.biUnion (fun i=> (p i).roots.toFinset))
  (i:J) (pn:p i≠0):(p i).eval z≠0:=by
 classical
 intro e
 exact out (Finset.mem_biUnion.mpr
  ⟨i,Finset.mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots pn).mpr e)⟩)
private theorem avoid_four {F:Type*} [DecidableEq F] (z:F) (A B C D:Finset F)
  (h:z∉(A∪B)∪(C∪D)):z∉A∧z∉B∧z∉C∧z∉D:=by
 simpa [not_or] using h
/-- Simultaneous seed exclusions for the quartic, resultant, local pivots,
and the surviving generic fibre coefficient at each original site. -/
theorem retained_supply {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (lo:5242874≤ f.WF) (hi:f.WF≤5872020) (seed:wYZ q f.F≤1902) (ht:mixed q f.F≤42*q)
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (pd: ∀ z∈S,(P z).natDegree≤ wY)
  (van: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (pa: ∀ z∈S,A≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i):
  ∃ E:Finset K,E.card≤500000000*q ∧ ∀ z∈S\E,Nonempty (NativeAt f z (P z) (Az z)):=by
 classical
 obtain ⟨a,b,j,piv⟩:=pivot_exists f
 let α (i:I):=pivot f i (a i) (b i) (j i)
 let β (i:I):=if exceptional f i then leading f i
  else (evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)).leadingCoeff
 have βne (i:I):β i≠0:=by
  unfold β
  split_ifs with h
  ·exact leading_ne f i h
  ·exact leadingCoeff_ne_zero.mpr h
 have βcap (i:I):(β i).natDegree≤42*q:=by
  unfold β
  split_ifs
  ·exact leading_seed_cap f ht i
  ·exact slope_seed_cap f ht _
 let B₀:=Finset.univ.biUnion fun i=> (α i).roots.toFinset
 let B₁:=Finset.univ.biUnion fun i=> (β i).roots.toFinset
 have c₀:B₀.card≤2097152*(42*q):=roots_union_count α q (fun i=> pivot_degree f ht i _ _ _)
 have c₁:B₁.card≤2097152*(42*q):=roots_union_count β q βcap
 let f₀:=f.F.coeff 0
 let f₁:=f.F.coeff 1
 have ne:f₁≠0:=by
  change f.F.coeff 1≠0
  rw [←f.slope,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr f.irreducible.ne_zero
 obtain ⟨_,_,rel⟩:=resY_f0_f1_ne_zero_of_irred_deg1 f.F f.lifted f.slope (by rw [f.quartic];decide)
 rw [f.quartic] at rel
 let R:=resultant f₀ f₁ 5 4
 have Rn:R≠0:=resultant_54_ne_zero (f.degree 0) f.quartic ne rel
 have h0: ∀ j a,((f₀.coeff j).coeff a).natDegree≤1902:=fun j a=> natDegree_Z_le_of_wYZ seed 0 j a
 have h1: ∀ j a,((f₁.coeff j).coeff a).natDegree≤1902:=fun j a=> natDegree_Z_le_of_wYZ seed 1 j a
 let B₂:=S.filter fun z=> (evalZBiPoly f₁ z).natDegree≠4
 let B₃:=S.filter fun z=> R.map (evalRingHom z)=0
 have c₂:B₂.card≤1902:=by
  simpa only [B₂,show f₁.natDegree=4 from f.quartic] using card_evalZBiPoly_natDegree_lt_le f₁ ne h1 S
 have c₃:B₃.card≤9*1902:=card_evalZ_poly_eq_zero_le R Rn
  (degZ_resultant_biPoly_le f₀ f₁ 5 4 1902 h0 h1) S
 let test (j:ℕ) (i:I):=(evalXAt f₀ (BinaryIRSProfile.domain i)).coeff j
 let forbid (j:ℕ):=Finset.univ.biUnion fun i=> (test j i).roots.toFinset
 have size (j:ℕ):(forbid j).card≤2097152*(42*q):=
  roots_union_count (test j) q (fun i=> odd_seed_cap f ht _ _)
 let main:=(B₀∪B₁)∪(B₂∪B₃)
 let E:=main∪((forbid 3∪forbid 5)∪forbid 4)
 refine ⟨E,?_,?_⟩
 ·have e:=(Finset.card_union_le (B₀∪B₁) (B₂∪B₃)).trans
   (Nat.add_le_add (Finset.card_union_le B₀ B₁) (Finset.card_union_le B₂ B₃))
  change main.card≤_ at e
  have e':E.card≤main.card+((2097152*(42*q)+2097152*(42*q))+2097152*(42*q)):=by
   exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
     ((Finset.card_union_le _ _).trans (Nat.add_le_add (size 3) (size 5))) (size 4))) _)
  omega
 intro z hz
 have mem:=(Finset.mem_sdiff.mp hz).1
 have outside:z ∉ main∪((forbid 3∪forbid 5)∪forbid 4):=(Finset.mem_sdiff.mp hz).2
 simp only [Finset.mem_union,not_or] at outside
 have out:=outside.1
 have no (j:ℕ) (hj:j=3∨j=5):z ∉ forbid j:=by
  rcases hj with rfl|rfl
  ·exact outside.2.1.1
  ·exact outside.2.1.2
 obtain ⟨out₀,out₁,out₂,out₃⟩:=avoid_four z B₀ B₁ B₂ B₃ out
 have live₀ (i:I):(α i).eval z≠0:=live_of_no_union_root α z out₀ i (piv i).2
 have live₁ (i:I):(β i).eval z≠0:=live_of_no_union_root β z out₁ i (βne i)
 have quart:(evalZBiPoly f₁ z).natDegree=4:=by
  by_contra h
  exact out₂ (Finset.mem_filter.mpr ⟨mem,h⟩)
 have hzR:R.map (evalRingHom z)≠0:=fun e=> out₃ (Finset.mem_filter.mpr ⟨mem,e⟩)
 have r:resultant (evalZBiPoly f₀ z) (evalZBiPoly f₁ z) 5 4≠0:=by
  have e:=resultant_map_map f₀ f₁ 5 4 (Polynomial.mapRingHom (evalRingHom z))
  change (resultant f₀ f₁ 5 4).map (evalRingHom z)≠0 at hzR
  rw [←Polynomial.coe_mapRingHom,←e] at hzR
  simpa only [evalZBiPoly] using hzR
 let fit: ∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=
  fun i hi=> (agree z mem i).mp hi
 let d:=B6407ZeroMiddle.retained_data f lo hi z (P z) (Az z)
  (pd z mem) (pa z mem) fit (van z mem) quart r
 let D:=d.val
 have eqF:D.F=evalZContact f.F z:=by
  rw [f.eq,evalZContact_sum_kerD,KerD45Data.F]
  rfl
 have eq₀:D.f0=evalZBiPoly f₀ z:=by
  rw [KerD45Data.f0,eqF]
  simp only [evalZContact,evalZBiPoly,coeff_map,Polynomial.coe_mapRingHom]
  rfl
 have eq₁:D.f1=evalZBiPoly f₁ z:=d.property.2.2.1
 have slope (i:I):D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0↔exceptional f i:=by
  rw [eq₁,←fibre_swap]
  constructor
  ·intro z0
   by_contra h
   have l:=live₁ i
   simp only [β,ite_eq_right h] at l
   exact (nonzero_mapped_of_coeff l) z0
  ·intro h
   change evalXAt f₁ (BinaryIRSProfile.domain i)=0 at h
   rw [h,Polynomial.map_zero]
 refine ⟨{
  D:=D,weight:=d.property.1,orders:=d.property.2.1,
  received:=fun _=> rfl,contact:=eqF,coord:=fun _=> rfl,message:=d.property.2.2.2.1,fitSet:=d.property.2.2.2.2,
  exactOrder:=fun i=> exact_local_of_pivot f lo hi z (P z) (Az z)
   (pd z mem) (pa z mem) fit (van z mem) quart r i (a i) (b i) (j i) (piv i).1 (live₀ i),
  slopeFibre:=slope,
  oddStable:=?_,oddStable4:=?_,
  primitiveFibre:=?_,forcedFits:=?_,fullFits:=fun i=> agree z mem i }⟩
 ·intro i
  by_cases ex:exceptional f i
  ·left
   rw [eq₀,←fibre_swap]
   exact nonzero_mapped_of_coeff (by simpa only [β,ite_eq_left ex,leading,f₀] using live₁ i)
  ·exact Or.inr (fun e=> ex ((slope i).mp e))
 ·intro i j hj
  rw [eq₀,←fibre_swap,coeff_map,Polynomial.coe_evalRingHom]
  change (test j i).eval z=0↔test j i=0
  exact ⟨fun h=> by
   by_contra hn
   exact live_of_no_union_root (test j) z (no j hj) i hn h,fun h=> by rw [h,eval_zero]⟩
 ·intro i
  rw [eq₀,←fibre_swap,coeff_map,Polynomial.coe_evalRingHom]
  change (test 4 i).eval z=0↔test 4 i=0
  exact ⟨fun h=> by
   by_contra hn
   exact live_of_no_union_root (test 4) z outside.2.2 i hn h,fun h=> by rw [h,eval_zero]⟩
 ·intro i th
  have t:f.k i=3:=by rw [←d.property.2.1];exact th
  have be:=order_three_exceptional f i t
  have lead:(leading f i).eval z≠0:=by simpa only [β,ite_eq_left be] using live₁ i
  exact (agree z mem i).mpr (order_three_fits f i t z lead (P z) (van z mem))
end
section
open B6401Params (wY)
open B6401ContactKerD BCHKSSubstitutionVanish P64LineOrder
open B6407IntFarkas P64Caps.Weighted
open B6407HybridP64 (A BadOn6407 linePow arklibBoundPowQ)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
/-- The geometric output of a price construction. Both ordinary and
line-order equations are paid by the checked native original-label bounds. -/
inductive SliceTicket (u₀ u₁:I→ K) (q:ℕ) (S:Finset K)
  (P:K→ K[X]) (Az:K→ Finset I) (budget:ℕ):Prop
 | ordinary (Q:BiPoly (Polynomial K)) (degree height:ℕ)
   (nonzero:Q≠0) (deg:Q.natDegree≤ degree)
   (seed: ∀ j x,((Q.coeff j).coeff x).natDegree≤ height)
   (capture: ∀ z∈S,triEval Q z (P z)=0)
   (paid:max (height:ℚ) (arklibBoundPowQ q degree height)≤ budget)
 | lineOrder (Q:BiPoly (Polynomial K)) (m degree height weight gap:ℕ)
   (witness:CapWitness)
   (check:Binary6407NativeCaps.allowance m degree weight gap q height budget witness=true)
   (nonzero:Q≠0) (deg:Q.natDegree≤ degree)
   (seed: ∀ j x,((Q.coeff j).coeff x).natDegree≤ height)
   (spatial:weightedSupportDegree Q wY≤ weight)
   (capture: ∀ z∈S,triEval Q z (P z)=0)
   (deficit: ∀ z∈S,(weightedSupportDegree Q wY:ℤ)-
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
    (2*(m:ℤ))*((Az z).card-(A:ℤ))≤(gap:ℤ))
theorem SliceTicket.card_le {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {budget:ℕ}
  (t:SliceTicket u₀ u₁ q S P Az budget)
  (deg: ∀ z∈S,(P z).natDegree≤ wY)
  (many: ∀ z∈S,A≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):S.card≤ budget:=by
 cases t with
 | ordinary Q d T qn qd hs van paid=>
  have qp:1≤ q:=by omega
  have h:=B6407HybridP64.card_le_of_biPoly_pow u₀ u₁ q qp Q d T qn qd hs S P Az
   deg van many (fun z hz i hi=> (agree z hz i).mp hi) bad
  exact (Nat.cast_le (α:=ℚ)).mp (h.trans paid)
 | lineOrder Q m d T W g wit chk qn qd hs qw van dg=>
  exact (Nat.cast_le (α:=ℚ)).mp
   (B6407CapSound.priced_labels u₀ u₁ m d T W g q budget wit hq chk Q qn qw qd hs
    S P Az deg van many agree bad dg)
/-- A representative may choose one equation or several equations covering
subfamilies. The prices, including the explicit exceptions, share one budget. -/
def FamilyPayment (u₀ u₁:I→ K) (q:ℕ) (S:Finset K)
  (P:K→ K[X]) (Az:K→ Finset I) (budget:ℕ):Prop:=
 ∃ (E:Finset K) (n:ℕ) (parts:Fin n→ Finset K) (cost:Fin n→ℕ),
  (∀ i,parts i⊆S)∧S⊆E∪Finset.univ.biUnion parts ∧
   (∀ i,SliceTicket u₀ u₁ q (parts i) P Az (cost i))∧E.card+(∑ i,cost i)≤ budget
theorem card_le_of_family_payment {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {budget:ℕ}
  (pay:FamilyPayment u₀ u₁ q S P Az budget)
  (deg: ∀ z∈S,(P z).natDegree≤ wY)
  (many: ∀ z∈S,A≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  S.card≤ budget:=by
 classical
 obtain ⟨E,n,parts,cost,sub,cover,tickets,total⟩:=pay
 have prices: ∀ i,(parts i).card≤ cost i:=fun i=>
  (tickets i).card_le hq (fun z hz=> deg z (sub i hz)) (fun z hz=> many z (sub i hz))
   (fun z hz=> agree z (sub i hz)) (fun z hz=> bad z (sub i hz))
 calc
  _≤(E∪Finset.univ.biUnion parts).card:=Finset.card_le_card cover
  _≤ E.card+(Finset.univ.biUnion parts).card:=Finset.card_union_le _ _
  _≤ E.card+(∑ i,(parts i).card):=Nat.add_le_add_left Finset.card_biUnion_le _
  _≤ E.card+(∑ i,cost i):=Nat.add_le_add_left (Finset.sum_le_sum (fun i _=> prices i)) _
  _≤_:=total
end
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6407Table4Common B6407Table4Common.KerD45Data
open B6407HybridP64 (A BadOn6407 linePow)
open B6401FactorBound (G_val)
open scoped Classical BigOperators
set_option maxHeartbeats 2600000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
/-- Keeping the exact cofactor rebate for low orders rules out heights
above 36 in the range needed for the beta projection. -/
def HeightWindow53 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):Prop :=
 (Finset.univ.filter fun i=> f.k i=3).card≤4000 →
 260000≤f.WF-5242874+2*(Finset.univ.filter fun i=> f.k i=0).card+
  (Finset.univ.filter fun i=> f.k i=1).card → mixed q f.F≤36*q
/-- The profile gate left by the existing kernel-checked factor reductions. -/
structure ResidualWindow {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Prop where
 lower:5242874≤ f.WF
 upper:f.WF<5872020
 weightCap:f.WF≤5621000
 seed:wYZ q f.F≤1902
 height:mixed q f.F≤42*q
 charge:B6407LabelAlphabet.charge f<201801
 height53:HeightWindow53 f
theorem gap_native (D:KerD45Data):
  G_val D.W_F D.k D.Az=(D.W_F:ℤ)-1048574-(D.a1+3*D.a2+5*D.a3:ℕ)+(D.a0:ℤ):=by
 unfold G_val
 simp only [KerD45Data.a0,KerD45Data.a1,KerD45Data.a2,KerD45Data.a3]
 rfl
private theorem weight_from_shell (D:KerD45Data) (few:D.Az.card≤1483004)
  (gap:G_val D.W_F D.k D.Az<65601):
  D.W_F≤5563186+2*D.n3:=by
 have a:=D.a_sum_eq_card
 have b:=D.a_le_n.2.2.2
 rw [gap_native] at gap
 push_cast at gap
 omega
private theorem nonnegative_gap (D:KerD45Data):0≤ G_val D.W_F D.k D.Az:=by
 have a:=D.a1_3a2_5a3_le
 have lo:=D.hWF_lo
 have ww:wY≤ D.W_F:=by norm_num [wY] at lo ⊢;omega
 have a':=Int.ofNat_le.mpr a
 push_cast [Nat.cast_sub ww] at a'
 rw [gap_native]
 norm_num [wY] at a'
 push_cast
 omega
/-- A genuine single native representative in the low agreement shell. The
ordinary high-agreement ticket handles the case where no such seed exists. -/
structure LowRepresentative {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):Prop where
 shell:d.D.Az.card≤1483004
 gapLo:0≤ G_val d.D.W_F d.D.k d.D.Az
 gapHi:G_val d.D.W_F d.D.k d.D.Az≤65600
 density:2*(d.D.W_F:ℤ)-6*wY+2< B6407Density.density d.D.k d.D.Az
 orderCap: ∀ i,d.D.k i≤3
 weightHi:d.D.W_F≤5563186+2*d.D.n3
 n3Cap:d.D.n3≤67267
 degreeHi:d.D.W_F≤5621000
theorem make_low_representative {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (window:ResidualWindow f) (d:NativeAt f z P Az)
  (low:Az.card<1483005) (gap:G_val f.WF f.k Az<65601)
  (dense:2*(f.WF:ℤ)-6*wY+2< B6407Density.density f.k Az):
  LowRepresentative d:=by
 have low':d.D.Az.card≤1483004:=by rw [d.fitSet];omega
 have gp:G_val d.D.W_F d.D.k d.D.Az<65601:=by rw [d.weight,d.orders,d.fitSet];exact gap
 have dense':2*(d.D.W_F:ℤ)-6*wY+2< B6407Density.density d.D.k d.D.Az:=by
  rw [d.weight,d.orders,d.fitSet]
  exact dense
 have kcap (i:I):d.D.k i≤3:=by
  rw [d.orders]
  exact BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have n3:d.D.n3=(B6407LabelAlphabet.forced f).card:=by
  unfold KerD45Data.n3 B6407LabelAlphabet.forced
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,←d.orders]
  have cap:=kcap i
  omega
 have n3cap:d.D.n3≤67267:=by
  have a:=window.charge
  unfold B6407LabelAlphabet.charge at a
  omega
 have hi:=weight_from_shell d.D low' gp
 have degHi:d.D.W_F≤5621000:=d.weight.symm ▸ window.weightCap
 exact ⟨low',nonnegative_gap d.D,by omega,dense',kcap,hi,n3cap,degHi⟩
/-- The determinant and first-component inequalities supply a genuine native
primitive syzygy or its escape branch; neither object is a caller premise. -/
theorem native_plane_or_escape (D:KerD45Data)
  (detLoad:3*D.W_F-8*wY+1<2*(∑ i:I,detOrd (D.k i)))
  (fitLoad:2*D.W_F-6*wY+2<∑ i∈D.Az,2*D.k i):
  EscapeUZero D∨Nonempty (KerD45Syzygy D):=by
 obtain ⟨p,c,b,ne,cop,rel⟩:=D.exists_coprime_syzygy (B6407QuarticPencil.det_excess D detLoad)
 have pn:p≠0:=by
  intro hz
  subst p
  exact B6407QuarticPencil.zero_first_impossible D fitLoad
   (ne.resolve_left (not_not.mpr rfl)) (fun d=> cop d (dvd_zero _))
   (fun j=> by simpa using rel j)
 by_cases h:p.comp (X^2)*D.P+b.comp (X^2)+X*c.comp (X^2)=0
 ·exact Or.inl ⟨p,c,b,pn,cop,rel,h⟩
 ·exact Or.inr ⟨⟨p,c,b,pn,cop,rel,h⟩⟩
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6402HardFactor
open B6407GradedTailSource B6407GradedTailInterpolation
open BCHKSSubstitutionVanish P64LineOrder
open B6407HybridP64 (linePow eval_linePow arklibBoundPowQ)
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 5100
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
end
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401FactorBound (G_val)
open B6402HardFactor B6407Table4Common
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
structure GeometricRepresentative {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):Prop where
 gapLo:0≤ G_val d.D.W_F d.D.k d.D.Az
 degreeHi:d.D.W_F≤5621000
 orderCap: ∀ i,d.D.k i≤3
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407ExactP0Weight
open Polynomial B6401Params B6407Table4Common
set_option maxHeartbeats 600000
end ProximityPrize.SubmissionBinaryLower.B6407ExactP0Weight
end
