import ProximityPrize.SubmissionBinaryLower.B6401KerD2
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
import Mathlib.FieldTheory.Minpoly.Field
import ProximityPrize.SubmissionBinaryLower.ProfileSecant
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Defs
set_option Elab.async false

set_option linter.all false

section UnitGroupOfTerminalNativeResultant6407
namespace ProximityPrize.SubmissionBinaryLower.B6402EndpointBudget
structure Plan where
 W:ℕ
 WFhi:ℕ
 m:ℕ
 s:ℕ
 b:ℕ
 J:ℕ
 q:ℕ
 cap:ℕ
 lo:ℚ
 hi:ℚ
deriving Repr
end ProximityPrize.SubmissionBinaryLower.B6402EndpointBudget
section
namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open B6401Params
open B6407Table4Common B6407Table4Common.KerD45Data
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def spatialContent (D:KerD45Data):K[X]:=
 EuclideanDomain.gcd (D.gj 2) (EuclideanDomain.gcd (D.gj 1) (D.gj 0))
theorem content_dvd_g2 (D:KerD45Data):spatialContent D∣D.gj 2:=
 EuclideanDomain.gcd_dvd_left _ _
end
section
open B6401Params B6401ContactKerD B6401QuotInterp B6407Table4Common
open B6407ExteriorHasse B6407MixedRegular B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable abbrev ι:K→+*L:=algebraMap K L
theorem syzygy_derivative {D:KerD45Data} (S:KerD45Syzygy D) (j:Fin 3):
  (D.gj j*S.R).derivative=(S.p.comp (X^2))*((D.Pj j).comp (X^2)):=by
 have h:=congrArg (fun f:K[X]=> f.comp (X^2)) (S.hsyz j)
 simp only[add_comp,mul_comp,zero_comp] at h
 unfold KerD45Data.gj KerD45Syzygy.R
 rw[derivative_mul,syzygy_numerator_derivative,syzygy_numerator_derivative]
 have two:(2:K[X])=0:=CharP.cast_eq_zero _ 2
 linear_combination h-two*((S.p.comp (X^2))*((D.Pj j).comp (X^2)))+
  two*(X*(D.Bj j).comp (X^2)*S.c.comp (X^2))
theorem gj_derivative (D:KerD45Data) (j:Fin 3):
  (D.gj j).derivative=(D.Bj j).comp (X^2):=
 syzygy_numerator_derivative _ _
theorem map_locator_at (x:L) (outside: ∀ i:I,ι (BinaryIRSProfile.domain i)≠x):
  (Ndom.map ι).eval x≠0:=by
 unfold Ndom
 rw[Polynomial.map_prod,eval_prod]
 apply Finset.prod_ne_zero_iff.mpr
 intro i _
 simp only[Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,eval_sub,eval_X,eval_C]
 exact sub_ne_zero.mpr (Ne.symm (outside i))
end
end ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative
namespace ProximityPrize.SubmissionBinaryLower.B6402PriceCells
set_option maxHeartbeats 1500000
end ProximityPrize.SubmissionBinaryLower.B6402PriceCells
namespace ProximityPrize.SubmissionBinaryLower.B6402PriceTarget
open B6402EndpointBudget
set_option maxHeartbeats 1500000
structure Values where
 f0:ℚ
 f1:ℚ
 f2:ℚ
 f3:ℚ
 excess:ℚ
 c:ℚ
 v:ℚ
 bound:ℚ
 deriving DecidableEq,Repr
end ProximityPrize.SubmissionBinaryLower.B6402PriceTarget
namespace ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
open B6401Params B6401ContactKerD B6402LocalMoments B6402DimensionBudget B6402OrderProfile
open B6402ProfileCosts B6402EndpointBudget
open scoped BigOperators
set_option maxHeartbeats 2000000
end ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
section
/-! Apply the retuned ArkLib or P64 certificate to original labels. The two
branch implications are adapted from the published 6401 integer verifier. -/
namespace ProximityPrize.SubmissionBinaryLower
namespace B6407CapSound
open B6401Params B6401ContactKerD B6401ResultantOrd B6407FarkasVerifier B6407HybridP64 B6407IntFarkas
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary BCHKSSubstitutionVanish P64Cofactor P64LineOrder
open scoped BigOperators
set_option maxHeartbeats 1600000
private lemma checkSideP64_card_le
  (u₀ u₁:Idx→Fld) (d m B H W_Phi DeltaMax q₀:ℕ) (w:CapWitness)
  (hq₀:q₀=1∨q₀=2)
  (hside_b:checkSideP64 d m B W_Phi DeltaMax q₀ w=true)
  (Φ:Polynomial (Polynomial (Polynomial Fld)))
  (hΦ:Φ≠0)
  (hWΦ:P64Caps.Weighted.weightedSupportDegree Φ wY≤W_Phi)
  (hB:Φ.natDegree≤B)
  (hH: ∀ j a,((Φ.coeff j).coeff a).natDegree≤H)
  (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree≤wY)
  (hcurve: ∀ z∈S,triEval Φ z (P z)=0)
  (hcard: ∀ z∈S,B6407HybridP64.A≤(Az z).card)
  (hmatch: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q₀*u₁ i)
  (hbad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
  (hΦgap: ∀ z∈S,
   (P64Caps.Weighted.weightedSupportDegree Φ wY:ℤ) -
    (∑ i∈Az z,(P64LineOrder.lineOrd Φ (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i):ℤ)) +
    (2*m:ℤ)*((Az z).card-(B6407HybridP64.A:ℤ))≤(DeltaMax:ℤ)):
  (S.card:ℚ) ≤
   (((w.Cd+max ((4*W_Phi)/wY) (4*B)+B+1:ℕ):ℚ)/(1:ℕ))*(H:ℚ) +
   ((((w.Cd+max ((4*W_Phi)/wY) (4*B)+B)*q₀*B+w.Ch*B:ℕ):ℚ)/(1:ℕ)):=by
 unfold checkSideP64 at hside_b
 simp only[Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hside_b
 rcases hside_b with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,hFΦ⟩,hFaux⟩,hh0⟩,hqaux⟩,hM0pos⟩,hBmul⟩,hC0h⟩,h4Bq⟩,
  hslack⟩,hP0⟩,hM0eq⟩,hMh⟩,hCd_ark⟩,hCd_light⟩,hCd_c7⟩,hCd_c6⟩,hCh_aux⟩,
  hCh_ark⟩,hCh_c7⟩,hCh_c6⟩
 set M_W:ℕ:=(4*W_Phi)/wY
 set M_B:ℕ:=max M_W (4*B)
 set N_eff:ℕ:=(B6407HybridP64.A-wY)+DeltaMax
 set tNum:ℕ:=N-wY
 set tDen:ℕ:=B6407HybridP64.A-wY
 have htDen:0<tDen:=by norm_num[tDen,B6407HybridP64.A,wY]
 have htDenQ:(0:ℚ)<(tDen:ℚ):=by exact_mod_cast htDen
 have hM0Q:(0:ℚ)<(w.M0:ℚ):=by exact_mod_cast hM0pos
 have hFld:Fintype.card Fld=2^192:=BF64.card_ext3
 have hFΦ':2*B*W_Phi<Fintype.card Fld:=by
  rw[hFld];exact lt_trans hFΦ (by norm_num)
 have hFaux':(4*W_Phi/wY+B)*(4*W_Phi)<Fintype.card Fld:=by
  rw[hFld];exact lt_trans hFaux (by norm_num)
 have hP0Z:8*(wY:ℤ)*w.slack*(w.h0+1:ℤ)^2 +
   16*(wY:ℤ)*((B6407HybridP64.A:ℤ)-wY+10000)*(w.h0+1:ℤ)+((wY:ℤ)+2)^2 ≤
   64*(wY:ℤ)*w.P0*(w.h0+1:ℤ)^2:=by
  have hsub:((B6407HybridP64.A-wY:ℕ):ℤ)=(B6407HybridP64.A:ℤ)-wY:=by norm_num[B6407HybridP64.A,wY]
  have hZ:((8*wY*w.slack*(w.h0+1)^2 +
    16*wY*(B6407HybridP64.A-wY+10000)*(w.h0+1)+(wY+2)^2:ℕ):ℤ) ≤
    ((64*wY*w.P0*(w.h0+1)^2:ℕ):ℤ):=by exact_mod_cast hP0
  push_cast [hsub] at hZ;exact hZ
 have hM0Z:(w.M0:ℤ)+w.P0=(B6407HybridP64.A:ℤ)-wY:=by
  have hsub:((B6407HybridP64.A-wY:ℕ):ℤ)=(B6407HybridP64.A:ℤ)-wY:=by norm_num[B6407HybridP64.A,wY]
  have hZ:((w.M0+w.P0:ℕ):ℤ)=((B6407HybridP64.A-wY:ℕ):ℤ):=by exact_mod_cast hM0eq
  push_cast [hsub] at hZ;exact hZ
 have hNeffZ:(N_eff:ℤ)=(B6407HybridP64.A:ℤ)-wY+DeltaMax:=by
  dsimp only[N_eff];push_cast [show ((B6407HybridP64.A-wY:ℕ):ℤ)=(B6407HybridP64.A:ℤ)-wY by norm_num[B6407HybridP64.A,wY]];rfl
 have hCd_arkQ:(2*(w.h0:ℚ)-1)+(((N-wY:ℕ):ℚ)/((B6407HybridP64.A-wY:ℕ):ℚ)) *
   (1+(2*(wY:ℚ)-1)*(2*(w.h0:ℚ)-1)+2*((w.h0-(2*wY+1):ℕ):ℚ))≤(w.Cd:ℚ):=by
  have h2h:1≤2*w.h0:=by linarith
  have h2w:1≤2*wY:=by norm_num[wY]
  have hQ:(((2*w.h0-1)*tDen+tNum*(1+(2*wY-1)*(2*w.h0-1)+2*(w.h0-(2*wY+1))):ℕ):ℚ) ≤
    (w.Cd:ℚ)*(tDen:ℚ):=by exact_mod_cast hCd_ark
  push_cast [Nat.cast_sub h2h,Nat.cast_sub h2w] at hQ
  change (2*(w.h0:ℚ)-1)+((tNum:ℚ)/(tDen:ℚ))*_≤(w.Cd:ℚ)
  have hne:(tDen:ℚ)≠0:=htDenQ.ne'
  rw[show (2*(w.h0:ℚ)-1)+((tNum:ℚ)/(tDen:ℚ)) *
     (1+(2*(wY:ℚ)-1)*(2*(w.h0:ℚ)-1)+2*((w.h0-(2*wY+1):ℕ):ℚ)) =
    ((2*(w.h0:ℚ)-1)*(tDen:ℚ)+(tNum:ℚ) *
     (1+(2*(wY:ℚ)-1)*(2*(w.h0:ℚ)-1)+2*((w.h0-(2*wY+1):ℕ):ℚ)))/(tDen:ℚ) by
   rw[add_div,mul_div_cancel_right₀ _ hne,mul_div_right_comm]]
  rw[div_le_iff₀ htDenQ];linarith
 have hCd_c7Q:((2*N_eff*N*4:ℕ):ℚ)/(w.M0:ℚ)+(N:ℚ)≤(w.Cd:ℚ):=by
  have hQ:((2*N_eff*N*4+N*w.M0:ℕ):ℚ)≤(w.Cd:ℚ)*(w.M0:ℚ):=by exact_mod_cast hCd_c7
  rw[show ((2*N_eff*N*4:ℕ):ℚ)/(w.M0:ℚ)+(N:ℚ) =
    (((2*N_eff*N*4:ℕ):ℚ)+(N:ℚ)*(w.M0:ℚ))/(w.M0:ℚ) by
   rw[add_div,mul_div_cancel_right₀ _ hM0Q.ne']]
  rw[div_le_iff₀ hM0Q];push_cast at hQ ⊢;linarith
 have hCd_c6Q:((16*N_eff*N:ℕ):ℚ)/(10000^2:ℚ)+(N:ℚ)≤(w.Cd:ℚ):=by
  have hQ:((16*N_eff*N+N*10000^2:ℕ):ℚ)≤(w.Cd:ℚ)*(10000^2:ℚ):=by exact_mod_cast hCd_c6
  rw[show ((16*N_eff*N:ℕ):ℚ)/(10000^2:ℚ)+(N:ℚ) =
    (((16*N_eff*N:ℕ):ℚ)+(N:ℚ)*(10000^2:ℚ))/(10000^2:ℚ) by ring]
  rw[div_le_iff₀ (by norm_num)];push_cast at hQ ⊢;linarith
 have hCh_arkQ:(q₀:ℚ)*((((N-wY:ℕ):ℚ)/((B6407HybridP64.A-wY:ℕ):ℚ))+((N-wY-1:ℕ):ℚ))≤(w.Ch:ℚ):=by
  have hQ:((q₀*(tNum+(N-wY-1)*tDen):ℕ):ℚ)≤(w.Ch:ℚ)*(tDen:ℚ):=by exact_mod_cast hCh_ark
  change (q₀:ℚ)*(((tNum:ℚ)/(tDen:ℚ))+((N-wY-1:ℕ):ℚ))≤(w.Ch:ℚ)
  rw[show (q₀:ℚ)*(((tNum:ℚ)/(tDen:ℚ))+((N-wY-1:ℕ):ℚ)) =
    ((q₀:ℚ)*((tNum:ℚ)+((N-wY-1:ℕ):ℚ)*(tDen:ℚ)))/(tDen:ℚ) by field_simp[htDenQ.ne']]
  rw[div_le_iff₀ htDenQ];push_cast at hQ;linarith
 have hCh_c7Q:((2*N_eff*N*(2*q₀+2):ℕ):ℚ)/(w.M0:ℚ)≤(w.Ch:ℚ):=by
  rw[div_le_iff₀ hM0Q];exact_mod_cast hCh_c7
 have hCh_c6Q:((2*N_eff*(4*q₀+1):ℕ):ℚ)/(10000:ℚ)≤(w.Ch:ℚ):=by
  rw[div_le_iff₀ (by norm_num)];exact_mod_cast hCh_c6
 have hMhQ : 2 * N_eff ≤ w.M0 * (w.h0 + 1) ∨
   (2 * (B6407HybridP64.A - wY) ≤ w.M0 * (w.h0 + 1) ∧
    (2 * (w.h0 : ℚ) - 1) + (((N - wY : ℕ) : ℚ) / ((B6407HybridP64.A - wY : ℕ) : ℚ)) *
     (1 + (2 * (wY : ℚ) - 1) * (2 * (w.h0 : ℚ) - 1) + 2 * ((w.h0 - (2 * wY + 1) : ℕ) : ℚ)) +
     ((max (4 * W_Phi / wY) (4 * B) : ℕ) : ℚ) ≤ (w.Cd : ℚ) ∧
    (1 : ℚ) + ((max (4 * W_Phi / wY) (4 * B) : ℕ) : ℚ) ≤ (w.Cd : ℚ) ∧
    ((2 * N_eff * N * 4 : ℕ) : ℚ) / (w.M0 : ℚ) + (N : ℚ) +
     ((max (4 * W_Phi / wY) (4 * B) : ℕ) : ℚ) ≤ (w.Cd : ℚ) ∧
    (q₀ : ℚ) * ((((N - wY : ℕ) : ℚ) / ((B6407HybridP64.A - wY : ℕ) : ℚ)) + ((N - wY - 1 : ℕ) : ℚ)) +
     (q₀ : ℚ) * ((w.q_aux : ℚ) + (4 * W_Phi / wY : ℕ)) ≤ (w.Ch : ℚ) ∧
    ((2 * N_eff * N * (2 * q₀ + 2) : ℕ) : ℚ) / (w.M0 : ℚ) +
     (q₀ : ℚ) * ((w.q_aux : ℚ) + (4 * W_Phi / wY : ℕ)) ≤ (w.Ch : ℚ)) := by
  rcases hMh with h1 | ⟨⟨⟨⟨⟨hA, hCa⟩, hC1⟩, hC7⟩, hHa⟩, hH7⟩
  · exact Or.inl h1
  · right
    refine ⟨hA, ?_, ?_, ?_, ?_, ?_⟩
    · have h2h : 1 ≤ 2 * w.h0 := by linarith
      have h2w : 1 ≤ 2 * wY := by norm_num [wY]
      have hQ : (((2 * w.h0 - 1) * tDen + tNum * (1 + (2 * wY - 1) * (2 * w.h0 - 1) + 2 * (w.h0 - (2 * wY + 1))) +
        M_B * tDen : ℕ) : ℚ) ≤ (w.Cd : ℚ) * (tDen : ℚ) := by exact_mod_cast hCa
      push_cast [Nat.cast_sub h2h, Nat.cast_sub h2w] at hQ
      change (2 * (w.h0 : ℚ) - 1) + ((tNum : ℚ) / (tDen : ℚ)) * _ + (M_B : ℚ) ≤ (w.Cd : ℚ)
      apply le_of_mul_le_mul_right _ htDenQ
      rw [add_mul, add_mul, mul_right_comm ((tNum : ℚ) / (tDen : ℚ)), div_mul_cancel₀ _ htDenQ.ne']
      linarith
    · exact_mod_cast hC1
    · have hQ : ((2 * N_eff * N * 4 + (N + M_B) * w.M0 : ℕ) : ℚ) ≤ (w.Cd : ℚ) * (w.M0 : ℚ) := by
       exact_mod_cast hC7
      change ((2 * N_eff * N * 4 : ℕ) : ℚ) / (w.M0 : ℚ) + (N : ℚ) + (M_B : ℚ) ≤ (w.Cd : ℚ)
      apply le_of_mul_le_mul_right _ hM0Q
      rw [add_mul, add_mul, div_mul_cancel₀ _ hM0Q.ne']
      push_cast at hQ ⊢; linarith
    · have hQ : ((q₀ * (tNum + (N - wY - 1) * tDen) + q₀ * (w.q_aux + M_W) * tDen : ℕ) : ℚ) ≤
        (w.Ch : ℚ) * (tDen : ℚ) := by exact_mod_cast hHa
      change (q₀ : ℚ) * (((tNum : ℚ) / (tDen : ℚ)) + ((N - wY - 1 : ℕ) : ℚ)) +
        (q₀ : ℚ) * ((w.q_aux : ℚ) + (M_W : ℚ)) ≤ (w.Ch : ℚ)
      apply le_of_mul_le_mul_right _ htDenQ
      rw [add_mul, mul_assoc, add_mul, div_mul_cancel₀ _ htDenQ.ne']
      push_cast at hQ; linarith
    · have hQ : ((2 * N_eff * N * (2 * q₀ + 2) + q₀ * (w.q_aux + M_W) * w.M0 : ℕ) : ℚ) ≤
        (w.Ch : ℚ) * (w.M0 : ℚ) := by exact_mod_cast hH7
      change ((2 * N_eff * N * (2 * q₀ + 2) : ℕ) : ℚ) / (w.M0 : ℚ) +
        (q₀ : ℚ) * ((w.q_aux : ℚ) + (M_W : ℚ)) ≤ (w.Ch : ℚ)
      apply le_of_mul_le_mul_right _ hM0Q
      rw [add_mul, div_mul_cancel₀ _ hM0Q.ne']
      push_cast at hQ ⊢; linarith
 have hp64:=hybrid_p64_card_le u₀ u₁ q₀ hq₀ Φ B H W_Phi m DeltaMax hΦ hB hH hWΦ hFΦ' hFaux'
  S P Az hP hcurve hcard hmatch hbad hΦgap
  w.h0 w.q_aux w.slack w.P0 w.M0 N_eff hh0 hqaux hM0pos hBmul hC0h h4Bq hslack hP0Z hM0Z hNeffZ
  (w.Cd:ℚ) (w.Ch:ℚ) hMhQ hCd_arkQ (by exact_mod_cast hCd_light) hCd_c7Q hCd_c6Q
  (by exact_mod_cast hCh_aux) hCh_arkQ hCh_c7Q hCh_c6Q
 dsimp only at hp64
 have hrew':(w.Cd:ℚ)*((H:ℚ)+(q₀:ℚ)*(B:ℚ)) +
   ((max (4*W_Phi/wY:ℕ) (4*B):ℕ)+(B:ℚ))*((H:ℚ)+(q₀:ℚ)*(B:ℚ)) +
   (w.Ch:ℚ)*(B:ℚ)+(H:ℚ) =
   (((w.Cd+M_B+B+1:ℕ):ℚ)/(1:ℕ))*(H:ℚ) +
   ((((w.Cd+M_B+B)*q₀*B+w.Ch*B:ℕ):ℚ)/(1:ℕ)):=by
  dsimp only[M_B,M_W];push_cast;ring
 rw[hrew'] at hp64
 exact hp64
private lemma arklib_alg (B H q₀ tNum tDen psi c0:ℚ) (htDen:tDen≠0):
  (2*B-1)*H+(tNum/tDen)*(q₀*B+H*psi)+q₀*c0*B =
  (((2*B-1)*tDen+tNum*psi)/tDen)*H +
  ((tNum*q₀*B+q₀*c0*B*tDen)/tDen):=by
 field_simp[htDen];ring
private lemma arklib_eq_ratio (wY_ N_ A_ B H q₀:ℕ)
  (hB1:1≤B) (h2wY1:1≤2*wY_) (htDen:0<A_-wY_):
  let tNum:ℕ:=N_-wY_
  let tDen:ℕ:=A_-wY_
  let psi:ℕ:=1+(2*wY_-1)*(2*B-1)+2*(B-(2*wY_+1))
  let kHNum:ℕ:=(2*B-1)*tDen+tNum*psi
  let k0Num:ℕ:=tNum*q₀*B+q₀*(N_-wY_-1)*B*tDen
  (2*(B:ℚ)-1)*(H:ℚ) +
   (((tNum:ℕ):ℚ)/((tDen:ℕ):ℚ))*((q₀:ℚ)*(B:ℚ)+(H:ℚ) *
    (1+(2*(wY_:ℚ)-1)*(2*(B:ℚ)-1)+2*((B-(2*wY_+1):ℕ):ℚ))) +
   (q₀:ℚ)*((N_-wY_-1:ℕ):ℚ)*(B:ℚ) =
  (((kHNum:ℕ):ℚ)/(tDen:ℚ))*(H:ℚ)+(((k0Num:ℕ):ℚ)/(tDen:ℚ)):=by
 intro tNum tDen psi kHNum k0Num
 have htDenQ:(0:ℚ)<(tDen:ℚ):=by exact_mod_cast htDen
 have h2B1:1≤2*B:=by omega
 have hpsiQ:1+(2*(wY_:ℚ)-1)*(2*(B:ℚ)-1)+2*((B-(2*wY_+1):ℕ):ℚ)=(psi:ℚ):=by
  dsimp only[psi]
  push_cast [Nat.cast_sub h2wY1,Nat.cast_sub h2B1]
  ring
 have hkH_cast:(kHNum:ℚ)=(2*(B:ℚ)-1)*(tDen:ℚ)+(tNum:ℚ)*(psi:ℚ):=by
  dsimp only[kHNum]
  rw[Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h2B1,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
 have hk0_cast:(k0Num:ℚ) =
   (tNum:ℚ)*(q₀:ℚ)*(B:ℚ)+(q₀:ℚ)*((N_-wY_-1:ℕ):ℚ)*(B:ℚ)*(tDen:ℚ):=by
  dsimp only[k0Num]
  simp only[Nat.cast_add,Nat.cast_mul]
 rw[hpsiQ,hkH_cast,hk0_cast]
 exact arklib_alg (B:ℚ) (H:ℚ) (q₀:ℚ) (tNum:ℚ) (tDen:ℚ) (psi:ℚ) ((N_-wY_-1:ℕ):ℚ) htDenQ.ne'
private lemma arklib_H_le_ratio (wY_ N_ A_ B H q₀:ℕ)
  (hB1:1≤B) (htDen:0<A_-wY_):
  let tNum:ℕ:=N_-wY_
  let tDen:ℕ:=A_-wY_
  let psi:ℕ:=1+(2*wY_-1)*(2*B-1)+2*(B-(2*wY_+1))
  let kHNum:ℕ:=(2*B-1)*tDen+tNum*psi
  let k0Num:ℕ:=tNum*q₀*B+q₀*(N_-wY_-1)*B*tDen
  (H:ℚ)≤(((kHNum:ℕ):ℚ)/(tDen:ℚ))*(H:ℚ)+(((k0Num:ℕ):ℚ)/(tDen:ℚ)):=by
 intro tNum tDen psi kHNum k0Num
 have htDenQ:(0:ℚ)<(tDen:ℚ):=by exact_mod_cast htDen
 have h1:(1:ℚ)≤((kHNum:ℕ):ℚ)/(tDen:ℚ):=by
  rw[le_div_iff₀ htDenQ,one_mul]
  have h2B_ge:1≤2*B-1:=by omega
  have:tDen≤kHNum:=Nat.le_trans (Nat.le_mul_of_pos_left tDen h2B_ge) (Nat.le_add_right _ _)
  exact_mod_cast this
 have h2:(0:ℚ)≤((k0Num:ℕ):ℚ)/(tDen:ℚ):=by positivity
 have hH0:(0:ℚ)≤(H:ℚ):=by positivity
 calc
  (H:ℚ)=1*(H:ℚ)+0:=by ring
  _≤(((kHNum:ℕ):ℚ)/(tDen:ℚ))*(H:ℚ)+(((k0Num:ℕ):ℚ)/(tDen:ℚ)):=
   add_le_add (mul_le_mul_of_nonneg_right h1 hH0) h2
private lemma checkArklib_card_le
  (u₀ u₁:Idx→Fld) (B H q₀:ℕ) (hq₀pos:1≤q₀) (hB1:1≤B)
  (Φ:Polynomial (Polynomial (Polynomial Fld)))
  (hΦ:Φ≠0) (hB:Φ.natDegree≤B) (hH: ∀ j a,((Φ.coeff j).coeff a).natDegree≤H)
  (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree≤wY)
  (hcurve: ∀ z∈S,triEval Φ z (P z)=0)
  (hcard: ∀ z∈S,B6407HybridP64.A≤(Az z).card)
  (hmatch: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q₀*u₁ i)
  (hbad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  let tNum:ℕ:=N-wY
  let tDen:ℕ:=B6407HybridP64.A-wY
  let psi:ℕ:=1+(2*wY-1)*(2*B-1)+2*(B-(2*wY+1))
  let kHNum:ℕ:=(2*B-1)*tDen+tNum*psi
  let k0Num:ℕ:=tNum*q₀*B+q₀*(N-wY-1)*B*tDen
  (S.card:ℚ)≤(((kHNum:ℕ):ℚ)/(tDen:ℚ))*(H:ℚ)+(((k0Num:ℕ):ℚ)/(tDen:ℚ)):=by
 have hark:=card_le_of_biPoly_pow u₀ u₁ q₀ hq₀pos Φ B H hΦ hB hH S P Az
  hP hcurve hcard (fun z hz i hi=> (hmatch z hz i).mp hi) hbad
 have htDen:0<B6407HybridP64.A-wY:=by norm_num[B6407HybridP64.A,wY]
 have h2wY1:1≤2*wY:=by norm_num[wY]
 have hark_eq:arklibBoundPowQ q₀ B H=_:=arklib_eq_ratio wY N B6407HybridP64.A B H q₀ hB1 h2wY1 htDen
 rw[hark_eq] at hark
 exact hark.trans (max_le (arklib_H_le_ratio wY N B6407HybridP64.A B H q₀ hB1 htDen) le_rfl)
theorem priced_labels
  (u₀ u₁:Idx→Fld) (m B H W_Phi DeltaMax q₀ cap:ℕ) (w:CapWitness)
  (hq₀:q₀=1∨q₀=2)
  (checked:Binary6407NativeCaps.allowance m B W_Phi DeltaMax q₀ H cap w=true)
  (Φ:Polynomial (Polynomial (Polynomial Fld)))
  (hΦ:Φ≠0)
  (hWΦ:P64Caps.Weighted.weightedSupportDegree Φ wY≤W_Phi)
  (hB:Φ.natDegree≤B)
  (hH: ∀ j a,((Φ.coeff j).coeff a).natDegree≤H)
  (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree≤wY)
  (hcurve: ∀ z∈S,triEval Φ z (P z)=0)
  (hcard: ∀ z∈S,B6407HybridP64.A≤(Az z).card)
  (hmatch: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q₀*u₁ i)
  (hbad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
  (hΦgap: ∀ z∈S,
   (P64Caps.Weighted.weightedSupportDegree Φ wY:ℤ) -
    (∑ i∈Az z,(P64LineOrder.lineOrd Φ (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i):ℤ)) +
    (2*m:ℤ)*((Az z).card-(B6407HybridP64.A:ℤ))≤(DeltaMax:ℤ)):
  (S.card:ℚ)≤(cap:ℚ):=by
 by_cases hh:w.useP64=true
 ·simp only[Binary6407NativeCaps.allowance,hh,if_true,Bool.and_eq_true,decide_eq_true_eq] at checked
  have hside:=checkSideP64_card_le u₀ u₁ 1 m B H W_Phi DeltaMax q₀ w hq₀ checked.1 Φ hΦ hWΦ hB hH S P Az hP hcurve hcard hmatch hbad hΦgap
  simp only[Nat.cast_one,div_one] at hside
  apply hside.trans
  have hbudget:=checked.2
  rw[Nat.add_assoc] at hbudget
  exact_mod_cast hbudget
 ·simp only[Binary6407NativeCaps.allowance,if_neg hh,decide_eq_true_eq] at checked
  have hq:1≤ q₀:=by omega
  have hark:=checkArklib_card_le u₀ u₁ B H q₀ hq checked.1 Φ hΦ hB hH S P Az hP hcurve hcard hmatch hbad
  apply hark.trans
  let den:=B6407HybridP64.A-wY
  let num:=N-wY
  let psi:=1+(2*wY-1)*(2*B-1)+2*(B-(2*wY+1))
  let k:=(2*B-1)*den+num*psi
  let c:=num*q₀*B+q₀*(N-wY-1)*B*den
  change ((k:ℚ)/(den:ℚ))*(H:ℚ)+(c:ℚ)/(den:ℚ)≤(cap:ℚ)
  rw[div_mul_eq_mul_div,←add_div]
  apply (div_le_iff₀ (by decide:(0:ℚ)<(den:ℚ))).mpr
  have hprice:k*H+c≤ cap*den:=by
   simpa only [k,c,den,num,psi,N,wY,B6407HybridP64.A,Nat.add_assoc] using checked.2
  exact_mod_cast hprice
end B6407CapSound
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402MixedDegree B6402EndpointBudget
open B6402OrderProfile B6402ResidualGap P64LineOrder P64Caps.Weighted BCHKSSubstitutionVanish
open B6407HybridP64 (A linePow BadOn6407)
open scoped BigOperators
set_option maxHeartbeats 2000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
structure Ticket where
 plan:Plan
 d:ℕ
 WP:ℕ
 B:ℕ
 D:ℕ
 witness:B6407IntFarkas.CapWitness
def slotBudget (q:ℕ):=q*2100000000000000000
def soundTicketBand (gapLo gapHi budget:ℕ) (t:Ticket) (q:ℕ):Bool:=
 let p:=t.plan
 let h:=1902+q
 decide (p.q=q∧0< p.m∧t.d≤ p.m∧1≤ p.s∧p.lo< p.hi∧p.hi*wY≤ p.WFhi ∧
  p.WFhi≤ p.W∧p.s*h+h+q*max (p.W/(wY-1)) (p.s+2*(p.m+2*t.d))≤ p.cap ∧
  (p.W:ℤ)<(2*(p.m:ℤ)+3*t.d)*A-t.d*((p.WFhi:ℤ)-(wY-1:ℕ)-(gapLo:ℤ)) ∧
  p.W+p.s*(p.WFhi-(wY-1))≤ t.WP∧t.WP/wY≤ t.B∧p.s*gapHi≤ t.D) &&
 Binary6407NativeCaps.allowance (p.m-t.d) t.B t.WP t.D q p.cap budget t.witness
def soundTicketFor (gapHi:ℕ) (t:Ticket) (q:ℕ):Bool:=
 soundTicketBand 20972 gapHi (slotBudget q) t q
end ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
section
namespace ProximityPrize.SubmissionBinaryLower.BinaryRowFive
open BinaryWeightedMultiplicity
open B6407T4Rows B6407IntFarkas
set_option maxHeartbeats 2000000
end ProximityPrize.SubmissionBinaryLower.BinaryRowFive
end
section
namespace ProximityPrize.SubmissionBinaryLower.BinaryLargeGap
open BinaryWeightedMultiplicity
open B6402EndpointBudget
end ProximityPrize.SubmissionBinaryLower.BinaryLargeGap
end
section
namespace ProximityPrize.SubmissionBinaryLower.BinaryLargeGap
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp
open B6407HybridP64 (A BadOn6407)
open B6401FactorBound (G_val)
open BinaryWeightedMultiplicity B6402OrderProfile B6402ResidualGap B6402MixedDegree
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def fittedCount (k:I→ℕ) (S:Finset I) (j:ℕ):ℕ:=
 (S.filter fun i=> min (k i) 3=j).card
theorem index_card:Fintype.card I=N:=by
 rw[BinaryIRSProfile.card_index]
 rfl
def profileOf (sites fitted:ℕ→ℕ) (W:ℕ) (j:Fin 23):ℚ:=
 if j.val<4 then (sites j.val:ℚ)/N
 else if 5≤j.val∧j.val≤8 then (fitted (j.val-5):ℚ)/N
 else if j.val=22 then (W:ℚ)/wY else 0
noncomputable def profile (k:I→ℕ) (S:Finset I) (W:ℕ):Fin 23→ℚ:=
 profileOf (count k) (fittedCount k S) W
end ProximityPrize.SubmissionBinaryLower.BinaryLargeGap
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Density
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6402OrderProfile B6402ResidualGap
open BinaryWeightedMultiplicity
open BinaryLargeGap (fittedCount profile profileOf index_card)
open scoped BigOperators
set_option maxRecDepth 2500
set_option maxHeartbeats 800000
local notation "I" => BinaryIRSProfile.Index
noncomputable def density (k:I→ℕ) (U:Finset I):ℤ:=
 (fittedCount k U 1:ℤ)+2*fittedCount k U 2+4*fittedCount k U 3+count k 2+2*count k 3
structure Suitable (q:ℕ) (t:Ticket):Prop where
 sound:soundTicketFor 20971 t q=true
 uniform:t.d=0
 degree:t.B≤1314
 fieldRoom:t.plan.cap<2^192
 lo:t.plan.lo=5242874/1048575
 hi:t.plan.hi=28/5
end ProximityPrize.SubmissionBinaryLower.B6407Density
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407RegularMissResultant
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open scoped BigOperators
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
local notation (priority := high) "X" => Polynomial.X
theorem padded_taylor {R:Type*} [CommRing R] (h g:R[X]) (p:R) (hd:h.natDegree=4)
  (gd:g.natDegree≤5):
  (taylor p h).resultant (taylor p g) 4 5=h.resultant g 4 5:=by
 obtain ⟨k,e⟩:=Nat.exists_eq_add_of_le gd
 have th:(taylor p h).natDegree=4:=(natDegree_taylor _ _).trans hd
 have tg:(taylor p g).natDegree=g.natDegree:=natDegree_taylor _ _
 conv_lhs=> arg 4;rw[e,←tg]
 conv_rhs=> arg 4;rw[e]
 rw[resultant_add_right_deg _ _ _ _ k le_rfl,resultant_add_right_deg _ _ _ _ k le_rfl]
 have e1:(taylor p h).coeff 4=h.coeff 4:=by
  calc
   _=(taylor p h).leadingCoeff:=by rw[←th,coeff_natDegree]
   _=h.leadingCoeff:=leadingCoeff_taylor _ _
   _=_:=by rw[←coeff_natDegree,hd]
 rw[e1]
 have commute:=resultant_taylor h g p
 rw[natDegree_taylor,natDegree_taylor,hd] at commute
 rw[tg,commute]
end ProximityPrize.SubmissionBinaryLower.B6407RegularMissResultant
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407RegularMissNative
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401KerDOrders B6401KerD2 B6407Table4Common
open B6407RegularMissResultant
open scoped BigOperators
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.B6407RegularMissNative
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407TerminalResultant
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
section Ring
variable {R:Type*} [CommRing R]
noncomputable def quartic (a b c:R):R[X]:=C a*X^4+C b*X^2+C c
theorem quartic_degree (a b c:R):(quartic a b c).natDegree≤4:=by
 unfold quartic
 apply (natDegree_add_le _ _).trans
 apply max_le
 ·apply (natDegree_add_le _ _).trans
  exact max_le (natDegree_C_mul_X_pow_le a 4) ((natDegree_C_mul_X_pow_le b 2).trans (by decide))
 ·simp
private def block (a b c A B D:R):Matrix (Fin 4) (Fin 4) R:=
 Matrix.of ![![D,0,c,0],![B,D,b,c],![A,B,a,b],![0,A,0,a]]
private def order8:Fin 4 ⊕ Fin 4 ≃ Fin 8 where
 toFun:=Sum.elim (fun i=> ⟨2*i.val,by omega⟩) (fun i=> ⟨2*i.val+1,by omega⟩)
 invFun i:=if i.val % 2=0 then Sum.inl ⟨i.val/2,by omega⟩
  else Sum.inr ⟨i.val/2,by omega⟩
 left_inv:=by rintro (i|i)<;>fin_cases i<;>decide
 right_inv:=by intro i;fin_cases i<;>decide
private theorem block_exact (a b c A B D:R):
  Matrix.reindex order8.symm order8.symm
   (Polynomial.sylvester (quartic a b c) (quartic A B D) 4 4)=
   Matrix.fromBlocks (block a b c A B D) 0 0 (block a b c A B D):=by
 ext i j
 rcases i with i|i<;>rcases j with j|j<;>fin_cases i<;>fin_cases j <;>
  norm_num[Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.fromBlocks,order8,
   Polynomial.sylvester,Fin.addCases,block,quartic,Matrix.of_apply,coeff_C_mul_X_pow,
   coeff_add,coeff_C,Set.mem_Icc]
variable [CharP R 2]
private theorem block_det (a b c A B D:R):
  (block a b c A B D).det=(a*D+c*A)^2+(a*B+b*A)*(b*D+c*B):=by
 rw[Matrix.det_succ_row_zero]
 simp[Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,block,Matrix.of_apply,
  show Fin.succAbove (2:Fin 4) (2:Fin 3)=3 by decide]
 have htwo:(2:R)=0:=CharP.cast_eq_zero R 2
 linear_combination -htwo*(a*b*B*D+2*a*c*A*D+b*c*A*B)
theorem even_quartic_resultant (a b c A B D:R):
  resultant (quartic a b c) (quartic A B D) 4 4=
   ((a*D+c*A)^2+(a*B+b*A)*(b*D+c*B))^2:=by
 rw[resultant,←Matrix.det_reindex_self order8.symm,block_exact,
  Matrix.det_fromBlocks_zero₂₁,block_det]
 ring
end Ring
theorem quartic_X_factor {R:Type*} [CommRing R] [Nontrivial R] (h v:R[X])
  (hd:h.natDegree≤4) (vd:v.natDegree≤4):
  h.resultant (X*v) 4 5=(h.coeff 0)*(h.resultant v 4 4):=by
 obtain ⟨l,e⟩:=Nat.exists_eq_add_of_le vd
 have dx:(X*v).natDegree≤1+v.natDegree:=natDegree_mul_le.trans (by simp)
 have hg:=resultant_mul_right h (Polynomial.X:R[X]) v 4 hd
 simp only[natDegree_X] at hg
 have hx:h.resultant Polynomial.X 4 1=h.coeff 0:=by
  calc
   _=h.resultant ((Polynomial.X:R[X])^(1:ℕ)) 4 1:=by rw[pow_one]
   _=(-1:R)^(4*1:ℕ)*(h.coeff 0)^(1:ℕ):=resultant_X_pow_right h 4 1 hd
   _=_:=by ring
 rw[hx] at hg
 calc
  _=(h.coeff 4)^l*h.resultant (X*v) 4 (1+v.natDegree):=by
   have num:(5:ℕ)=(1+v.natDegree)+l:=by omega
   conv_lhs=> arg 4;rw[num]
   exact resultant_add_right_deg _ _ _ _ _ dx
  _=_:=by
   have pad:h.resultant v 4 4=(h.coeff 4)^l*h.resultant v 4 v.natDegree:=by
    conv_lhs=> arg 4;rw[e]
    exact resultant_add_right_deg _ _ _ _ l le_rfl
   rw[pad,hg]
   ring
section Domain
variable {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
omit [IsDomain R] in
private theorem shifted_quartic (a b c v:R):
  taylor v (quartic a b c)=quartic a b (c+b*v^2+a*v^4):=by
 have f4:(X+C v:R[X])^4=X^4+(C v)^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,←pow_mul,←pow_mul]
 unfold quartic
 simp only[map_add,taylor_mul,taylor_C,taylor_X_pow]
 rw[f4,add_pow_char _ _ 2]
 simp only[←map_pow,map_mul]
 ring
omit [IsDomain R] [CharP R 2] in
private theorem quartic_degree_eq (a b c:R) (an:a≠0):(quartic a b c).natDegree=4:=by
 apply le_antisymm (quartic_degree _ _ _)
 apply le_natDegree_of_ne_zero
 simpa [quartic,coeff_C_mul_X_pow,coeff_add,coeff_C] using an
theorem contact_resultant (a b c A B D v w p q r M k:R)
  (an:a≠0)
  (pa:a*D+c*A=p^2) (qb:a*B+b*A=q^2) (rc:b*D+c*B=r^2)
  (keq:p^2+q*r=M^2*k):
  let h:=quartic a b c
  let g:=quartic A B D
  let f:=(X+C v)*g+C w*h
  h.resultant f 4 5=(c+b*v^2+a*v^4)*M^8*k^4:=by
 dsimp only
 let h:=quartic a b c
 let g:=quartic A B D
 let f:=(X+C v)*g+C w*h
 change h.resultant f 4 5=_
 have hD:h.natDegree=4:=quartic_degree_eq _ _ _ an
 have fd:f.natDegree≤5:=by
  apply (natDegree_add_le _ _).trans
  apply max_le
  ·exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_add_C v).le (quartic_degree _ _ _))
  ·exact natDegree_mul_le.trans (by rw[natDegree_C,hD];decide)
 let d:=c+b*v^2+a*v^4
 let E:=D+B*v^2+A*v^4
 let h1:=quartic a b d
 let g1:=quartic A B E
 have f1:taylor v f=X*g1+C w*h1:=by
  have dv:(C v+C v:R[X])=0:=CharTwo.add_self_eq_zero _
  unfold f
  simp only[map_add,taylor_mul,taylor_X,taylor_C,add_assoc,dv,add_zero,h,g,
   shifted_quartic,h1,g1,d,E]
 have clean:h1.resultant (X*g1+C w*h1) 4 5=h1.resultant (X*g1) 4 5:=by
  rw[mul_comm (C w) h1]
  exact resultant_add_mul_right h1 _ (C w) 4 5 (by rw[natDegree_C];decide) (quartic_degree _ _ _)
 have transform:h.resultant f 4 5=h1.resultant (X*g1) 4 5:=by
  rw[←B6407RegularMissResultant.padded_taylor h f v hD fd,f1]
  change (taylor v (quartic a b c)).resultant _ _ _=_
  rw[shifted_quartic]
  exact clean
 rw[transform,quartic_X_factor _ _ (quartic_degree _ _ _) (quartic_degree _ _ _)]
 have zeroCoeff:h1.coeff 0=d:=by simp[h1,quartic,coeff_C]
 rw[zeroCoeff,show h1.resultant g1 4 4=_ from even_quartic_resultant _ _ _ _ _ _]
 have p':a*E+d*A=p^2+q^2*v^2:=by
  unfold E d
  linear_combination pa+v^2*qb+CharTwo.add_self_eq_zero (a*A*v^4)
 have r':b*E+d*B=r^2+q^2*v^4:=by
  unfold E d
  linear_combination rc+v^4*qb+CharTwo.add_self_eq_zero (b*B*v^2)
 rw[p',r',qb]
 have e:(p^2+q^2*v^2)^2+q^2*(r^2+q^2*v^4)=(p^2+q*r)^2:=by
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
  linear_combination CharTwo.add_self_eq_zero (q^4*v^4)
 rw[e,keq]
 ring
end Domain
section Field
variable {K:Type*} [Field K] [CharP K 2]
end Field
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary B6407Table4Common
open B6407ExteriorNative B6407ExteriorHasse
local notation "K" => BinaryIRSProfile.Field
end ProximityPrize.SubmissionBinaryLower.B6407TerminalResultant
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407TerminalResultant
open Polynomial B6407Table4Common B6407ExteriorNative B6407ExteriorHasse
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
noncomputable abbrev planeMap:K[X] →+* E:=algebraMap K[X] E
noncomputable abbrev planeValue {D:KerD45Data} (S:KerD45Syzygy D):E:=
 planeMap S.R/planeMap (S.p.comp (X^2))
noncomputable abbrev planeDerivative {D:KerD45Data} (S:KerD45Syzygy D):E:=
 planeMap S.R.derivative/planeMap (S.p.comp (X^2))
private theorem quotient_coefficient {F:Type*} [Field F] (d r rp a ap p:F)
  (dn:d≠0) (line:ap*r+a*rp=d*p):
  p=ap*(r/d)+a*(rp/d):=by
 field_simp
 linear_combination -line
theorem mapped_native_contact_forms {D:KerD45Data} (S:KerD45Syzygy D):
  D.f1.map planeMap=quartic (planeMap (D.gj 2)) (planeMap (D.gj 1)) (planeMap (D.gj 0)) ∧
  D.f0.map planeMap=(X+C (planeValue S))*
    quartic (planeMap (D.gj 2).derivative) (planeMap (D.gj 1).derivative)
     (planeMap (D.gj 0).derivative)+C (planeDerivative S)*(D.f1.map planeMap):=by
 have form:D.f1.map planeMap=quartic (planeMap (D.gj 2)) (planeMap (D.gj 1)) (planeMap (D.gj 0)):=by
  rw[D.f1_eq_sum,Fin.sum_univ_three]
  simp[quartic]
  ring
 have δn:S.p.comp (X^2)≠0:=fun z=> S.hp ((comp_X_sq_eq_zero_iff _).mp z)
 have dn:planeMap (S.p.comp (X^2))≠0:=fun h=>
  δn ((IsFractionRing.injective K[X] E) (h.trans (map_zero planeMap).symm))
 have pj (j:Fin 3):planeMap ((D.Pj j).comp (X^2))=
   planeMap (D.gj j).derivative*planeValue S+planeMap (D.gj j)*planeDerivative S:=by
  have e:=congrArg planeMap (syzygy_derivative S j)
  rw[derivative_mul,map_add,map_mul,map_mul,map_mul] at e
  exact quotient_coefficient _ _ _ _ _ _ dn e
 refine ⟨form,?_⟩
 rw[form,D.f0_eq_sum,Fin.sum_univ_three]
 simp only[Fin.val_zero,Fin.val_one,Fin.val_two,Polynomial.map_add,Polynomial.map_mul,
  Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,pj,←gj_derivative,quartic,
  map_add,map_mul]
 norm_num
 ring
private theorem mapped_resultant_of_forms {F:Type*} [Field F] [CharP F 2]
  (h f:F[X]) (a b c a' b' c' v vd p q r M k:F)
  (hf:h=quartic a b c) (ff:f=(X+C v)*quartic a' b' c'+C vd*h)
  (an:a≠0) (pa:a*c'+c*a'=p^2) (qb:a*b'+b*a'=q^2) (rc:b*c'+c*b'=r^2)
  (keq:p^2+q*r=M^2*k):
  resultant f h 5 4=(h.eval v)*M^8*k^4:=by
 rw[resultant_comm,show (5*4:ℕ)=20 by decide,show (-1:F)^20=1 by ring,one_mul,ff,hf]
 rw[contact_resultant a b c a' b' c' v vd p q r M k an pa qb rc keq]
 simp only[quartic,eval_add,eval_mul,eval_C,eval_pow,eval_X]
 ring
theorem mapped_native_resultant {D:KerD45Data} (S:KerD45Syzygy D)
  (p q r M k:E)
  (pa:planeMap (D.gj 2*D.gj 0).derivative=p^2)
  (qb:planeMap (D.gj 2*D.gj 1).derivative=q^2)
  (rc:planeMap (D.gj 1*D.gj 0).derivative=r^2)
  (keq:p^2+q*r=M^2*k):
  planeMap D.ResY=((D.f1.map planeMap).eval (planeValue S))*M^8*k^4:=by
 obtain ⟨h,f⟩:=mapped_native_contact_forms S
 have an:planeMap (D.gj 2)≠0:=fun z=>
  D.g2_ne_zero ((IsFractionRing.injective K[X] E) (z.trans (map_zero planeMap).symm))
 have ap (u v:K[X]):planeMap (u*v).derivative=
   planeMap u*planeMap v.derivative+planeMap v*planeMap u.derivative:=by
  rw[derivative_mul,map_add,map_mul,map_mul]
  ring
 rw[ap] at pa qb rc
 have e:=mapped_resultant_of_forms (D.f1.map planeMap) (D.f0.map planeMap)
  (planeMap (D.gj 2)) (planeMap (D.gj 1)) (planeMap (D.gj 0))
  (planeMap (D.gj 2).derivative) (planeMap (D.gj 1).derivative) (planeMap (D.gj 0).derivative)
  (planeValue S) (planeDerivative S) p q r M k h f an pa qb rc keq
 unfold KerD45Data.ResY
 rw[←resultant_map_map]
 exact e
theorem mapped_native_terminal_factorization {D:KerD45Data} (S:KerD45Syzygy D)
  (p q r M k lam U T₁:E)
  (pa:planeMap (D.gj 2*D.gj 0).derivative=p^2)
  (qb:planeMap (D.gj 2*D.gj 1).derivative=q^2)
  (rc:planeMap (D.gj 1*D.gj 0).derivative=r^2)
  (keq:p^2+q*r=M^2*k)
  (van:(D.f1.map planeMap).eval (planeValue S)=lam*planeMap (D.gj 2)*M^3*U*T₁^4):
  planeMap D.ResY=lam*M^11*planeMap (D.gj 2)*U*(k*T₁)^4:=by
 rw[mapped_native_resultant S p q r M k pa qb rc keq,van]
 ring
end ProximityPrize.SubmissionBinaryLower.B6407TerminalResultant
end
end
end UnitGroupOfTerminalNativeResultant6407

section UnitHasseEliminantRoot6407
section
section
namespace ProximityPrize.SubmissionBinaryLower.B6407P0Derivative
open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data
open B6407Table4Common.KerD45Syzygy B6407ExteriorHasse
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.B6407P0Derivative
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorDegenerateHits
open Polynomial B6401Params B6401ContactKerD B6401KerDOrders
open B6407Table4Common B6407Table4Common.KerD45Data
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.B6407ExteriorDegenerateHits
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407P0Resultant
open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data
open B6407Table4Common.KerD45Syzygy B6407ExteriorHasse B6407ExteriorNative B6407MixedRegular
open B6407ExteriorDegenerateHits
open scoped Classical BigOperators
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.B6407P0Resultant
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407P0Resultant
open Polynomial B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407Table4Common.KerD45Syzygy B6407ExteriorNative B6407ExteriorDegenerateHits
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407ScaledShearPullback B6407ExteriorHasse
open scoped Classical BigOperators
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.B6407P0Resultant
end
namespace ProximityPrize.SubmissionBinaryLower.B6407OrderOneProfile
open Polynomial B6407Table4Common B6401ContactKerD B6401QuotInterp B6401KerDOrders B6407Prefix
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 5300
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem shifted_constant (f:BiPoly K) (x y:K):
  (f.eval (C y)).comp (C x+X)=(shiftBi x y f).coeff 0:=by
 rw[coeff_zero_eq_eval_zero]
 unfold shiftBi
 rw[eval_comp,eval_add,eval_C,eval_X,add_zero]
 have e:=(Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=f) (C y)).symm
 simpa only [coe_compRingHom,C_comp] using e
section Field
variable {F:Type*} [Field F] [CharP F 2]
private theorem derivative_odd_order (p:F[X]) (x:F) (pn:p≠0)
  (odd:p.rootMultiplicity x%2=1):
  p.derivative≠0∧p.derivative.rootMultiplicity x+1=p.rootMultiplicity x:=by
 let m:=p.rootMultiplicity x
 let ell:=X-C x
 obtain ⟨g,e,gd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn x
 have gn:g.eval x≠0:=fun z=> gd (dvd_iff_isRoot.mpr z)
 have mc:(m:F)≠0:=by
  intro zero
  have d:=(CharP.cast_eq_zero_iff F 2 m).mp zero
  have t:=Nat.mod_eq_zero_of_dvd d
  change m%2=1 at odd
  omega
 have mp:m-1+1=m:=by change m%2=1 at odd;omega
 let H:=C (m:F)*g+ell*g.derivative
 have Hx:H.eval x≠0:=by
  simpa [H,ell,eval_add,eval_mul] using (mul_ne_zero mc gn)
 have Hn:H≠0:=fun z=> Hx (by simp[z])
 have h:p.derivative=ell^(m-1)*H:=by
  rw[e,derivative_mul,derivative_X_sub_C_pow]
  change C (m:F)*ell^(m-1)*g+ell^m*g.derivative=_
  conv_lhs=> arg 2;arg 1;rw[←mp,pow_succ]
  unfold H
  ring
 have en:p.derivative≠0:=by
  rw[h]
  exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn
 refine ⟨en,?_⟩
 rw[h,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn),
  rootMultiplicity_eq_zero Hx]
 change ((X-C x)^(m-1)).rootMultiplicity x+0+1=m
 rw[rootMultiplicity_X_sub_C_pow,add_zero,mp]
theorem matched_order_of_simple_contact (a c δ U f:F[X]) (x:F)
  (ax:a.eval x≠0) (cn:c≠0) (cx:c.rootMultiplicity x=1) (dn:δ≠0)
  (origin:f.eval x=0) (linear:δ∣(a*U).derivative)
  (constant:(c*U).derivative=δ*f):
  U=0∨δ.rootMultiplicity x< U.rootMultiplicity x:=by
 by_cases un:U=0
 ·exact Or.inl un
 right
 by_contra! le
 have an:a≠0:=fun z=> ax (by simp[z])
 have aU:=rootMultiplicity_mul (x:=x) (mul_ne_zero an un)
 rw[rootMultiplicity_eq_zero ax,zero_add] at aU
 have even:U.rootMultiplicity x%2=0:=by
  rcases Nat.mod_two_eq_zero_or_one (U.rootMultiplicity x) with he|ho
  ·exact he
  ·have ⟨ne,ord⟩:=derivative_odd_order (a*U) x (mul_ne_zero an un) (by rwa [aU])
   have dl:=rootMultiplicity_le_rootMultiplicity_of_dvd ne linear x
   omega
 have cU:=rootMultiplicity_mul (x:=x) (mul_ne_zero cn un)
 rw[cx] at cU
 have ⟨ne,ord⟩:=derivative_odd_order (c*U) x (mul_ne_zero cn un) (by rw[cU];omega)
 have fn:f≠0:=fun z=> ne (by rw[constant,z,mul_zero])
 have fpos:0< f.rootMultiplicity x:=(rootMultiplicity_pos fn).mpr origin
 rw[constant,rootMultiplicity_mul (mul_ne_zero dn fn),cU] at ord
 omega
end Field
open B6407ExteriorNative B6407ExteriorHasse
theorem native_horizontal_derivative_contact {D:KerD45Data} (S:KerD45Syzygy D) (y:K):
  ((D.f1.eval (C y))*(S.R+(S.p.comp (X^2))*C y)).derivative=
   (S.p.comp (X^2))*(D.f0.eval (C y)):=by
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*C y
 have flat:δ.derivative=0:=derivative_comp_square _
 have each (j:Fin 3):(D.gj j*U).derivative=
   δ*((D.Pj j).comp (X^2)+(D.gj j).derivative*C y):=by
  unfold U
  rw[mul_add,derivative_add,syzygy_derivative S j]
  simp only[derivative_mul,flat,derivative_C,zero_mul,mul_zero,add_zero]
  ring
 change ((D.f1.eval (C y))*U).derivative=δ*(D.f0.eval (C y))
 rw[D.f1_eq_sum,D.f0_eq_sum,Fin.sum_univ_three,Fin.sum_univ_three]
 simp only[Fin.val_zero,Fin.val_one,Fin.val_two,eval_add,eval_mul,eval_C,eval_pow,eval_X,
  ←gj_derivative]
 norm_num only [Nat.reduceMul,Nat.reduceAdd,pow_zero,pow_one,mul_one]
 have de0:=each 0
 have de1:=each 1
 have de2:=each 2
 have eq:(D.gj 0+D.gj 1*(C y)^2+D.gj 2*(C y)^4)*U=
   D.gj 0*U+(D.gj 1*U)*(C y)^2+(D.gj 2*U)*(C y)^4:=by ring
 rw[eq,derivative_add,derivative_add,derivative_mul (f:=D.gj 1*U) (g:=(C y)^2),
  derivative_mul (f:=D.gj 2*U) (g:=(C y)^4),de0,de1,de2]
 simp only[derivative_square,derivative_fourth,mul_zero,add_zero]
 ring
theorem native_matched_order_of_simple_contact_at_unit {D:KerD45Data} (S:KerD45Syzygy D)
  (i:I) (one:D.k i=1) (j:Fin 3) (reg:(D.gj j).eval (BinaryIRSProfile.domain i)≠0)
  (cn:D.f1.eval (C (D.y i))≠0)
  (simple:(D.f1.eval (C (D.y i))).rootMultiplicity (BinaryIRSProfile.domain i)=1):
  let δ:=S.p.comp (X^2)
  let U:=S.R+δ*C (D.y i)
  U=0∨δ.rootMultiplicity (BinaryIRSProfile.domain i)< U.rootMultiplicity (BinaryIRSProfile.domain i):=by
 dsimp only
 let x:=BinaryIRSProfile.domain i
 let y:=D.y i
 let a:=D.gj j
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*C y
 have v:(D.f0.eval (C y)).eval x=0:=by
  have e:=(D.local_biMult_f0_f1 i).1 0 0 (by rw[one];decide)
  rw[←shifted_constant,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero] at e
  exact e
 have dn:δ≠0:=fun z=> S.hp ((comp_X_sq_eq_zero_iff _).mp z)
 have d:δ∣(a*U).derivative:=by
  unfold U
  rw[mul_add,derivative_add,show (a*S.R).derivative=δ*((D.Pj j).comp (X^2)) from syzygy_derivative S j]
  apply dvd_add (dvd_mul_right _ _)
  simp only[derivative_mul,show δ.derivative=0 from derivative_comp_square _,
   derivative_C,zero_mul,mul_zero,add_zero]
  rw[show a.derivative*(δ*C y)=δ*(a.derivative*C y) by ring]
  exact dvd_mul_right _ _
 exact matched_order_of_simple_contact a (D.f1.eval (C y)) δ U (D.f0.eval (C y)) x
  reg cn simple dn v d (native_horizontal_derivative_contact S y)
theorem native_matched_order_of_simple_contact {D:KerD45Data} (S:KerD45Syzygy D)
  (i:I) (one:D.k i=1) (reg:(D.gj 2).eval (BinaryIRSProfile.domain i)≠0)
  (cn:D.f1.eval (C (D.y i))≠0)
  (simple:(D.f1.eval (C (D.y i))).rootMultiplicity (BinaryIRSProfile.domain i)=1):
  let δ:=S.p.comp (X^2)
  let U:=S.R+δ*C (D.y i)
  U=0∨δ.rootMultiplicity (BinaryIRSProfile.domain i)< U.rootMultiplicity (BinaryIRSProfile.domain i):=
 native_matched_order_of_simple_contact_at_unit S i one 2 reg cn simple
section NormalForm
variable {F:Type*} [Field F] [CharP F 2]
private theorem root_pow (p:F[X]) (pn:p≠0) (x:F) (n:ℕ):
  (p^n).rootMultiplicity x=n*p.rootMultiplicity x:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ pn) pn),ih,Nat.succ_mul]
private theorem sum_order_of_dvd_above (p q:F[X]) (x:F) (pn:p≠0)
  (d:(X-C x)^(p.rootMultiplicity x+1)∣q):
  p+q≠0∧(p+q).rootMultiplicity x=p.rootMultiplicity x:=by
 have sub (u:ℕ) (e:(X-C x)^u∣p+q) (f:(X-C x)^u∣q):(X-C x)^u∣p:=by
  simpa using dvd_sub e f
 have h:=pow_rootMultiplicity_not_dvd pn x
 have hn:p+q≠0:=fun z=> h (sub _ (z.symm ▸ dvd_zero _) d)
 refine ⟨hn,le_antisymm ((rootMultiplicity_le_iff hn _ _).mpr (fun e=> h (sub _ e d))) ?_⟩
 apply (le_rootMultiplicity_iff hn).mpr
 exact dvd_add (pow_rootMultiplicity_dvd _ _) ((pow_dvd_pow _ (Nat.le_succ _)).trans d)
private theorem normal_form_order_mod_four (M A B:F[X]) (x:F)
  (M1:M.rootMultiplicity x=1) (Mn:M≠0)
  (nz:M^3*A^4+M^4*B^4≠0):
  (M^3*A^4+M^4*B^4).rootMultiplicity x%4=0 ∨
   (M^3*A^4+M^4*B^4).rootMultiplicity x%4=3:=by
 by_cases na:A=0
 ·have nb:B≠0:=fun z=> nz (by simp[na,z])
  left
  rw[na,zero_pow (by decide:4≠0),mul_zero,zero_add,
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ nb)),
   root_pow M Mn,root_pow B nb,M1]
  omega
 by_cases nb:B=0
 ·right
  rw[nb,zero_pow (by decide:4≠0),mul_zero,add_zero,
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ na)),
   root_pow M Mn,root_pow A na,M1]
  omega
 let p:=M^3*A^4
 let q:=M^4*B^4
 have pn:p≠0:=mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ na)
 have qn:q≠0:=mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ nb)
 have mp:p.rootMultiplicity x=3+4*A.rootMultiplicity x:=by
  unfold p
  rw[rootMultiplicity_mul pn,root_pow M Mn,root_pow A na,M1]
 have mq:q.rootMultiplicity x=4+4*B.rootMultiplicity x:=by
  unfold q
  rw[rootMultiplicity_mul qn,root_pow M Mn,root_pow B nb,M1]
 by_cases lt:p.rootMultiplicity x< q.rootMultiplicity x
 ·right
  have e:=(sum_order_of_dvd_above p q x pn ((le_rootMultiplicity_iff qn).mp (by omega))).2
  change (p+q).rootMultiplicity x%4=3
  rw[e,mp]
  omega
 ·left
  have e:=(sum_order_of_dvd_above q p x qn ((le_rootMultiplicity_iff pn).mp (by omega))).2
  change (p+q).rootMultiplicity x%4=0
  rw[add_comm,e,mq]
  omega
theorem matched_contact_numerator_order (a b c δ U:F[X]) (x:F)
  (cn:c≠0) (dn:δ≠0)
  (matched:U=0∨δ.rootMultiplicity x< U.rootMultiplicity x)
  (simple:c.rootMultiplicity x=1):
  let h:=δ^4*c+b*δ^2*U^2+a*U^4
  h≠0∧h.rootMultiplicity x=4*δ.rootMultiplicity x+1:=by
 let p:=δ^4*c
 let h:=δ^4*c+b*δ^2*U^2+a*U^4
 have pn:p≠0:=mul_ne_zero (pow_ne_zero _ dn) cn
 have pm:p.rootMultiplicity x=4*δ.rootMultiplicity x+1:=by
  unfold p
  rw[rootMultiplicity_mul pn,root_pow δ dn,simple]
 have hd:h≠0∧h.rootMultiplicity x=p.rootMultiplicity x:=by
  rcases matched with z|lt
  ·simpa [h,p,z] using (show p≠0∧p.rootMultiplicity x=p.rootMultiplicity x from ⟨pn,rfl⟩)
  let n:=p.rootMultiplicity x+1
  have hU:(X-C x)^(δ.rootMultiplicity x+1)∣U:=
   (pow_dvd_pow _ (Nat.succ_le_of_lt lt)).trans (pow_rootMultiplicity_dvd _ _)
  have hd:(X-C x)^δ.rootMultiplicity x∣δ:=pow_rootMultiplicity_dvd _ _
  have d1:(X-C x)^n∣b*δ^2*U^2:=by
   have e:=mul_dvd_mul (pow_dvd_pow_of_dvd hd 2) (pow_dvd_pow_of_dvd hU 2)
   rw[←pow_mul,←pow_mul,←pow_add] at e
   have en:n≤δ.rootMultiplicity x*2+(δ.rootMultiplicity x+1)*2:=by unfold n;omega
   have q:=(pow_dvd_pow _ en).trans e
   simpa only [mul_assoc] using (dvd_mul_of_dvd_right q b)
  have d2:(X-C x)^n∣a*U^4:=by
   have e:=pow_dvd_pow_of_dvd hU 4
   rw[←pow_mul] at e
   exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by unfold n;omega)).trans e) _
  have h₁:=sum_order_of_dvd_above p (b*δ^2*U^2+a*U^4) x pn (dvd_add d1 d2)
  simpa only [p,h,add_assoc] using h₁
 exact ⟨hd.1,hd.2.trans pm⟩
theorem normal_form_excludes_simple_contact
  (a b c δ U M A B Q:F[X]) (x:F) (ax:a.eval x≠0)
  (cn:c≠0) (dn:δ≠0) (Qn:Q≠0) (Mn:M≠0) (M1:M.rootMultiplicity x=1)
  (matched:U=0∨δ.rootMultiplicity x< U.rootMultiplicity x)
  (simple:c.rootMultiplicity x=1)
  (form:Q^4*(δ^4*c+b*δ^2*U^2+a*U^4)=a*δ^4*(M^3*A^4+M^4*B^4)):False:=by
 let h:=δ^4*c+b*δ^2*U^2+a*U^4
 have hd:=matched_contact_numerator_order a b c δ U x cn dn matched simple
 have an:a≠0:=fun z=> ax (by simp[z])
 have nonzero:M^3*A^4+M^4*B^4≠0:=by
  intro z
  rw[z,mul_zero] at form
  exact (mul_ne_zero (pow_ne_zero _ Qn) hd.1) form
 have e:=congrArg (Polynomial.rootMultiplicity x) form
 change (Q^4*h).rootMultiplicity x=_
  at e
 rw[rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Qn) hd.1),root_pow Q Qn,hd.2,
  rootMultiplicity_mul (mul_ne_zero (mul_ne_zero an (pow_ne_zero _ dn)) nonzero),
  rootMultiplicity_mul (mul_ne_zero an (pow_ne_zero _ dn)),rootMultiplicity_eq_zero ax,
  zero_add,root_pow δ dn] at e
 rcases normal_form_order_mod_four M A B x M1 Mn nonzero with e₀|e₃<;>omega
end NormalForm
open B6401Params
private theorem native_locator_simple (i:I):
  Ndom≠0∧Ndom.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 let x:=BinaryIRSProfile.domain i
 obtain ⟨line,mu,_⟩:=locator_structure
 have dn:Ndom.derivative≠0:=by rw[line];exact C_ne_zero.mpr mu
 have nn:Ndom≠0:=fun z=> dn (by rw[z,derivative_zero])
 have dm:Ndom.derivative.rootMultiplicity x=0:=by rw[line,rootMultiplicity_C]
 have lo:0< Ndom.rootMultiplicity x:=(rootMultiplicity_pos nn).mpr (locator_root i)
 have hi:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Ndom x dn
 rw[dm] at hi
 refine ⟨nn,?_⟩
 change Ndom.rootMultiplicity x=1
 omega
theorem order_one_double_of_cleared_normal_form {D:KerD45Data} (S:KerD45Syzygy D)
  (i:I) (one:D.k i=1) (reg:(D.gj 2).eval (BinaryIRSProfile.domain i)≠0)
  (A B Q:K[X]) (Qn:Q≠0)
  (form:
   let a:=D.gj 2
   let b:=D.gj 1
   let c:=D.f1.eval (C (D.y i))
   let δ:=S.p.comp (X^2)
   let U:=S.R+δ*C (D.y i)
   Q^4*(δ^4*c+b*δ^2*U^2+a*U^4)=a*δ^4*(Ndom^3*A^4+Ndom^4*B^4)):
  (X-C (BinaryIRSProfile.domain i))^2∣D.f1.eval (C (D.y i)):=by
 let x:=BinaryIRSProfile.domain i
 let y:=D.y i
 let c:=D.f1.eval (C y)
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*C y
 by_cases cn:c=0
 ·change _∣c
  rw[cn]
  exact dvd_zero _
 by_contra h
 have root:c.eval x=0:=by
  have e:=(D.local_biMult_f0_f1 i).2 0 0 (by rw[one];decide)
  rw[←shifted_constant,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero] at e
  exact e
 have lo:0< c.rootMultiplicity x:=(rootMultiplicity_pos cn).mpr root
 have hi: ¬2≤ c.rootMultiplicity x:=fun e=> h ((le_rootMultiplicity_iff cn).mp e)
 have simple:c.rootMultiplicity x=1:=by omega
 obtain ⟨Mn,M1⟩:=native_locator_simple i
 have dn:δ≠0:=fun z=> S.hp ((comp_X_sq_eq_zero_iff _).mp z)
 exact normal_form_excludes_simple_contact (D.gj 2) (D.gj 1) c δ U Ndom A B Q x
  reg cn dn Qn Mn M1 (native_matched_order_of_simple_contact S i one reg cn simple) simple form
open B6407TerminalResultant
local notation "E" => FractionRing K[X]
private theorem rational_clearing {F:Type*} [Field F] [CharP F 2] (d r a b c y M A B Q:F)
  (dn:d≠0) (an:a≠0) (qn:Q≠0)
  (normal:(a*(r/d)^4+b*(r/d)^2+c)/a=M^3*(A/Q)^4+M^4*(B/Q)^4):
  Q^4*(d^4*(a*y^4+b*y^2+c)+b*d^2*(r+d*y)^2+a*(r+d*y)^4)=
   a*d^4*(M^3*A^4+M^4*B^4):=by
 have eq (u v:F):(u+v)^4=u^4+v^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,←pow_mul,←pow_mul]
 rw[eq,add_pow_char _ _ 2]
 have rest:d^4*(a*y^4+b*y^2+c)+b*d^2*(r^2+(d*y)^2)+a*(r^4+(d*y)^4)=
   a*r^4+b*d^2*r^2+d^4*c:=by
  linear_combination CharTwo.add_self_eq_zero (d^4*a*y^4+d^4*b*y^2)
 rw[rest]
 calc
  _=Q^4*d^4*a*((a*(r/d)^4+b*(r/d)^2+c)/a):=by field_simp<;>ring
  _=_:=by rw[normal];field_simp<;>ring
theorem order_one_double_of_fourth_normal_form {D:KerD45Data} (S:KerD45Syzygy D)
  (i:I) (one:D.k i=1) (reg:(D.gj 2).eval (BinaryIRSProfile.domain i)≠0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  (X-C (BinaryIRSProfile.domain i))^2∣D.f1.eval (C (D.y i)):=by
 let y:=D.y i
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*C y
 obtain ⟨A,Q₁,Q₁n,r⟩:=IsFractionRing.div_surjective K[X] R
 obtain ⟨B,Q₂,Q₂n,t⟩:=IsFractionRing.div_surjective K[X] T
 let Q:=Q₁*Q₂
 have Qn:Q≠0:=mul_ne_zero (nonZeroDivisors.ne_zero Q₁n) (nonZeroDivisors.ne_zero Q₂n)
 have inj:=IsFractionRing.injective K[X] E
 have nz (q:K[X]) (qn:q≠0):planeMap q≠0:=
  fun z=> qn (inj (z.trans (map_zero planeMap).symm))
 have q1:=nz Q₁ (nonZeroDivisors.ne_zero Q₁n)
 have q2:=nz Q₂ (nonZeroDivisors.ne_zero Q₂n)
 have R':planeMap (A*Q₂)/planeMap Q=R:=by
  rw[←r]
  simp only[Q,map_mul]
  field_simp
 have T':planeMap (B*Q₁)/planeMap Q=T:=by
  rw[←t]
  simp only[Q,map_mul]
  field_simp
 have form1:=(mapped_native_contact_forms S).1
 have eq:D.f1.eval (C y)=a*(C y)^4+b*(C y)^2+c:=by
  rw[D.f1_eq_sum,Fin.sum_univ_three]
  simp[eval_add,eval_mul,eval_C,eval_pow,eval_X,a,b,c]
  ring
 have dn:planeMap δ≠0:=nz δ (fun z=> S.hp ((comp_X_sq_eq_zero_iff _).mp z))
 have an:planeMap a≠0:=nz a D.g2_ne_zero
 rw[form1,←R',←T'] at normal
 simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C] at normal
 apply order_one_double_of_cleared_normal_form S i one reg (A*Q₂) (B*Q₁) Q Qn
 dsimp only
 apply inj
 change planeMap (Q^4*(δ^4*D.f1.eval (C y)+b*δ^2*U^2+a*U^4))=
  planeMap (a*δ^4*(Ndom^3*(A*Q₂)^4+Ndom^4*(B*Q₁)^4))
 rw[eq]
 simp only[U,map_add,map_mul,map_pow]
 simpa only [map_mul] using rational_clearing (planeMap δ) (planeMap S.R) (planeMap a) (planeMap b) (planeMap c)
  (planeMap (C y)) (planeMap Ndom) (planeMap (A*Q₂)) (planeMap (B*Q₁)) (planeMap Q)
  dn an (nz Q Qn) normal
open B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
end ProximityPrize.SubmissionBinaryLower.B6407OrderOneProfile
namespace ProximityPrize.SubmissionBinaryLower.B6407HighThreeProfile
open Polynomial B6407Table4Common B6401ContactKerD B6401KerDOrders B6407Prefix
open B6407ExteriorNative B6407ExteriorHasse
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem order_three_fibre {D:KerD45Data} (i:I) (three:D.k i=3)
  (primitive:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  let x:=BinaryIRSProfile.domain i
  let y:=D.y i
  D.f1.map (evalRingHom x)=0 ∧
  taylor y (D.f0.map (evalRingHom x))=monomial 5 ((D.gj 2).derivative.eval x) ∧
  (D.gj 2).derivative.eval x≠0∧(D.gj 2).rootMultiplicity x=1:=by
 dsimp only
 let x:=BinaryIRSProfile.domain i
 let y:=D.y i
 let sf:=shiftBi x y D.f0
 let sh:=shiftBi x y D.f1
 have raw:=D.local_biMult_f0_f1 i
 have h0 (j:ℕ) (lo:j<5):(sh.coeff j).coeff 0=0:=
  raw.2 0 j (by rw[three];simpa using lo)
 have f0 (j:ℕ) (lo:j<5):(sf.coeff j).coeff 0=0:=
  raw.1 0 j (by rw[three];simpa using lo)
 have hc:sh.natDegree≤4:=(shift_degree _ _ _).le.trans D.f1_natDegree_eq.le
 have fc:sf.natDegree≤5:=(shift_degree _ _ _).le.trans D.f0_natDegree_le
 have zero:residue sh=0:=by
  apply Polynomial.ext_iff.mpr
  intro j
  rw[residue,coeff_map,coeff_zero]
  change (sh.coeff j).eval 0=0
  by_cases ht:j<5
  ·rw[←coeff_zero_eq_eval_zero,h0 _ ht]
  ·rw[coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
 have zr:D.f1.map (evalRingHom x)=0:=by
  change residue (shiftBi x y D.f1)=0 at zero
  rw[shifted_fibre] at zero
  exact (taylorEquiv y).injective (by simpa using zero)
 have top:(residue sf).coeff 5=(D.gj 2).derivative.eval x:=by
  change (residue (shiftBi x y D.f0)).coeff 5=_
  rw[residue,coeff_map,D.shiftBi_f0_eq,Fin.sum_univ_three]
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow]
  norm_num[gj_derivative,KerD45Data.Bsh,eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_pow]
 have e:residue sf=monomial 5 ((D.gj 2).derivative.eval x):=by
  apply Polynomial.ext_iff.mpr
  intro j
  by_cases h:j=5
  ·simpa [h] using top
  ·rw[coeff_monomial,Finsupp.single_eq_of_ne h]
   change (residue sf).coeff j=0
   rw[residue,coeff_map]
   change (sf.coeff j).eval 0=0
   by_cases ht:j<5
   ·rw[←coeff_zero_eq_eval_zero,f0 _ ht]
   ·rw[coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
 have dn:(D.gj 2).derivative.eval x≠0:=by
  intro z
  rw[z,monomial_zero_right] at e
  change residue (shiftBi x y D.f0)=0 at e
  rw[shifted_fibre] at e
  have ff:=(taylorEquiv y).injective (by simpa using e)
  exact ((primitive.resolve_right (fun nz=> nz zr)) ff)
 have az:(D.gj 2).eval x=0:=by
  have z:=congrArg (fun p:K[X]=> p.coeff 4) zr
  rw[coeff_map,coeff_zero,D.f1_eq_sum,Fin.sum_univ_three] at z
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow] at z
  norm_num at z
  exact z
 have dd:(D.gj 2).derivative≠0:=fun z=> dn (by simp[z])
 have dl:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (D.gj 2) x dd
 rw[rootMultiplicity_eq_zero dn] at dl
 have pos:=(rootMultiplicity_pos D.g2_ne_zero).mpr az
 change 0<(D.gj 2).rootMultiplicity x at pos
 change residue (shiftBi x y D.f0)=_ at e
 rw[shifted_fibre] at e
 refine ⟨zr,e,dn,?_⟩
 change (D.gj 2).rootMultiplicity x=1
 omega
private theorem spatial_shift_coeff {F:Type*} [Field F] (f:BiPoly F) (x y:F) (j:ℕ):
  ((taylor (C y) f).coeff j).comp (C x+X)=(shiftBi x y f).coeff j:=by
 let j₀:=compRingHom (C x+X)
 have inside:(X+C (C y):BiPoly F).map j₀=C (C y)+X:=by
  rw[Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  change X+C ((C y).comp (C x+X))=C (C y)+X
  rw[C_comp,add_comm]
 have e:(taylor (C y) f).map j₀=shiftBi x y f:=by
  rw[taylor_apply,Polynomial.map_comp,inside]
  rfl
 have h:=congrArg (fun p:BiPoly F=> p.coeff j) e
 rw[coeff_map] at h
 exact h
private theorem horizontal_shift_odd_zero (D:KerD45Data) (x y:K) (j n:ℕ):
  ((shiftBi x y D.f0).coeff j).coeff (2*n+1)=0:=by
 rw[D.shiftBi_f0_eq,finsetSum_coeff,finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro k _
 rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
 split_ifs<;>simp only[coeff_add,coeff_zero,zero_add,add_zero] <;>
  first | exact comp_X_sq_coeff_odd _ n | rw[comp_X_sq_coeff_odd,comp_X_sq_coeff_odd,add_zero]
private theorem order_three_even_ordinate_coefficient {D:KerD45Data}
  (i:I) (three:D.k i=3) (j:ℕ) (j₀:j=0∨j=2∨j=4):
  (X-C (BinaryIRSProfile.domain i))^(6-j)∣(taylor (C (D.y i)) D.f0).coeff j:=by
 apply pow_dvd_of_shift_coeff_zero
 intro n hn
 rw[spatial_shift_coeff]
 by_cases lo:n+j<5
 ·exact (D.local_biMult_f0_f1 i).1 n j (by rw[three];exact lo)
 ·have e:n=2*(n/2)+1:=by omega
  rw[e]
  exact horizontal_shift_odd_zero D _ _ j (n/2)
theorem native_even_ordinate_contact {D:KerD45Data} (i:I) (j:ℕ)
  (hj:j=0∨j=2∨j=4):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-j)∣(taylor (C (D.y i)) D.f0).coeff j:=by
 apply pow_dvd_of_shift_coeff_zero
 intro n hn
 rw[spatial_shift_coeff]
 by_cases lo:n+j<2*D.k i-1
 ·exact (D.local_biMult_f0_f1 i).1 n j lo
 ·have e:n=2*(n/2)+1:=by rcases hj with rfl|rfl|rfl<;>omega
  rw[e]
  exact horizontal_shift_odd_zero D _ _ j (n/2)
private theorem taylor_coeff_congr_dvd {R:Type*} [CommRing R] (P:R[X])
  (liftY y z:R) (j:ℕ) (divides:z∣liftY-y) (h:z∣(taylor y P).coeff j):
  z∣(taylor liftY P).coeff j:=by
 rw[taylor_coeff] at h ⊢
 let H:=hasseDeriv j P
 change z∣H.eval y at h
 have d:=_root_.map_dvd (evalRingHom liftY) (X_sub_C_dvd_sub_C_eval (p:=H) (a:=y))
 have e:liftY-y∣H.eval liftY-H.eval y:=by
  simpa only [map_sub,coe_evalRingHom,eval_X,eval_C] using d
 have e':=dvd_add (divides.trans e) h
 simpa only [sub_add_cancel] using e'
theorem native_even_ordinate_contact_flat_lift {D:KerD45Data} (i:I) (j:ℕ)
  (hj:j=0∨j=2∨j=4) (small:D.k i≤4) (liftY:K[X])
  (lift:(X-C (BinaryIRSProfile.domain i))^8∣liftY-C (D.y i)):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-j)∣(taylor liftY D.f0).coeff j:=by
 exact taylor_coeff_congr_dvd D.f0 liftY (C (D.y i)) _ j
  ((pow_dvd_pow _ (by omega)).trans lift) (native_even_ordinate_contact i j hj)
theorem order_three_horizontal_orders {D:KerD45Data} (i:I) (three:D.k i=3):
  let x:=BinaryIRSProfile.domain i
  let y:=D.y i
  (X-C x)^5∣D.f1.eval (C y) ∧
  (X-C x)^6∣D.f0.eval (C y) ∧
  (X-C x)^4∣(taylor (C y) D.f0).coeff 2 ∧
  (X-C x)^2∣(taylor (C y) D.f0).coeff 4:=by
 dsimp only
 have eq (f:BiPoly K):(taylor (C (D.y i)) f).coeff 0=f.eval (C (D.y i)):=by
  rw[coeff_zero_eq_eval_zero,taylor_eval,zero_add]
 refine ⟨?_,?_,?_,?_⟩
 ·rw[←eq]
  apply pow_dvd_of_shift_coeff_zero
  intro n hn
  rw[spatial_shift_coeff]
  exact (D.local_biMult_f0_f1 i).2 n 0 (by rw[three];simpa using hn)
 ·rw[←eq]
  exact order_three_even_ordinate_coefficient i three 0 (Or.inl rfl)
 ·exact order_three_even_ordinate_coefficient i three 2 (Or.inr (Or.inl rfl))
 ·exact order_three_even_ordinate_coefficient i three 4 (Or.inr (Or.inr rfl))
theorem native_middle_contact {D:KerD45Data} (i:I):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-3)∣D.gj 1:=by
 let y:=D.y i
 have sq:(X+C (C y):BiPoly K)^2=X^2+C ((C y)^2):=by
  rw[add_pow_char _ _ 2,map_pow]
 have fourth:(X+C (C y):BiPoly K)^4=X^4+C ((C y)^4):=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,sq,add_pow_char _ _ 2,← pow_mul,← map_pow,
   ← pow_mul]
 have mid:(taylor (C y) D.f1).coeff 2=D.gj 1:=by
  have constCoeff (n:ℕ):(((C (C y):BiPoly K)^n).coeff 2)=0:=by
   rw[← map_pow (C:K[X] →+* BiPoly K),coeff_C]
   rfl
  rw[taylor_apply,D.f1_eq_sum,Fin.sum_univ_three]
  simp only[add_comp,mul_comp,pow_comp,C_comp,X_comp,Fin.val_zero,Fin.val_one,Fin.val_two]
  norm_num[sq,fourth,mul_add,coeff_add,coeff_C_mul_X_pow]
  rw[constCoeff,constCoeff,mul_zero,mul_zero,add_zero,add_zero]
 rw[← mid]
 apply pow_dvd_of_shift_coeff_zero
 intro n hn
 rw[spatial_shift_coeff]
 exact (D.local_biMult_f0_f1 i).2 n 2 (by omega)
theorem order_three_middle_dvd {D:KerD45Data} (i:I) (three:D.k i=3):
  (X-C (BinaryIRSProfile.domain i))^3∣D.gj 1:=by
 have h:=native_middle_contact (D:=D) i
 rw[three] at h
 exact h
theorem native_horizontal_slope_contact_flat_lift {D:KerD45Data} (i:I)
  (small:D.k i≤4) (liftY:K[X])
  (lift:(X-C (BinaryIRSProfile.domain i))^8∣liftY-C (D.y i)):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣D.f1.eval liftY:=by
 rw[← taylor_coeff_zero]
 apply taylor_coeff_congr_dvd D.f1 liftY (C (D.y i)) _ 0 ((pow_dvd_pow _ (by omega)).trans lift)
 apply pow_dvd_of_shift_coeff_zero
 intro n hn
 rw[spatial_shift_coeff]
 exact (D.local_biMult_f0_f1 i).2 n 0 (by omega)
private theorem shifted_f0_coefficients (D:KerD45Data) (y:K):
  (taylor (C y) D.f0).coeff 2=(D.Pj 1).comp (X^2)+(D.gj 1).derivative*C y ∧
  (taylor (C y) D.f0).coeff 4=(D.Pj 2).comp (X^2)+(D.gj 2).derivative*C y:=by
 have noShift (j:ℕ):(taylor (C y) D.f0).coeff j=(shiftBi 0 y D.f0).coeff j:=by
  have e:=spatial_shift_coeff D.f0 0 y j
  simpa only [map_zero,zero_add,comp_X] using e
 rw[noShift 2,noShift 4,D.shiftBi_f0_eq,Fin.sum_univ_three]
 constructor <;>
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow] <;>
  norm_num[gj_derivative,KerD45Data.A0sh,KerD45Data.Bsh,add_comp,mul_comp,C_comp]<;>ring
theorem native_derivative_contacts_of_flat_lift {D:KerD45Data} (S:KerD45Syzygy D)
  (i:I) (small:D.k i≤4) (liftY:K[X]) (flat:liftY.derivative=0)
  (lift:(X-C (BinaryIRSProfile.domain i))^8∣liftY-C (D.y i)):
  let z:=X-C (BinaryIRSProfile.domain i)
  let δ:=S.p.comp (X^2)
  let U:=S.R+δ*liftY
  (z^(2*D.k i)*δ∣((D.f1.eval liftY)*U).derivative) ∧
  (z^(2*D.k i-2)*δ∣(D.gj 1*U).derivative) ∧
  (z^(2*D.k i-4)*δ∣(D.gj 2*U).derivative):=by
 dsimp only
 let z:=X-C (BinaryIRSProfile.domain i)
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*liftY
 have each (j:Fin 3):(D.gj j*U).derivative =
   δ*((D.Pj j).comp (X^2)+(D.gj j).derivative*liftY):=by
  unfold U
  rw[mul_add,derivative_add,syzygy_derivative S j]
  simp only[derivative_mul,show δ.derivative=0 from derivative_comp_square _,flat,
   zero_mul,mul_zero,add_zero]
  ring
 have main:((D.f1.eval liftY)*U).derivative=δ*(D.f0.eval liftY):=by
  rw[D.f1_eq_sum,D.f0_eq_sum,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,eval_add,eval_mul,eval_C,eval_pow,
   eval_X,← gj_derivative]
  norm_num only [Nat.reduceMul,Nat.reduceAdd,pow_zero,pow_one,mul_one]
  have eq:(D.gj 0+D.gj 1*liftY^2+D.gj 2*liftY^4)*U =
    D.gj 0*U+(D.gj 1*U)*liftY^2+(D.gj 2*U)*liftY^4:=by ring
  rw[eq,derivative_add,derivative_add,derivative_mul (f:=D.gj 1*U),
   derivative_mul (f:=D.gj 2*U),each 0,each 1,each 2]
  simp only[derivative_square,derivative_fourth,mul_zero,add_zero]
  ring
 have dc:=native_even_ordinate_contact_flat_lift i 0 (Or.inl rfl) small liftY lift
 rw[taylor_coeff_zero,Nat.sub_zero] at dc
 obtain ⟨h1,h2⟩:=shifted_f0_coefficients D (D.y i)
 have dm (j:Fin 3) (n:ℕ) (nle:n≤8)
   (h:z^n∣(D.Pj j).comp (X^2)+(D.gj j).derivative*C (D.y i)):
   z^n∣(D.Pj j).comp (X^2)+(D.gj j).derivative*liftY:=by
  have d:z^n∣(D.gj j).derivative*(liftY-C (D.y i)):=
   dvd_mul_of_dvd_right ((pow_dvd_pow z nle).trans lift) _
  convert dvd_add h d using 1<;>ring
 refine ⟨?_, ?_, ?_⟩
 ·rw[main,mul_comm (z^(2*D.k i)) δ]
  exact mul_dvd_mul_left _ dc
 ·rw[each 1,mul_comm (z^(2*D.k i-2)) δ]
  apply mul_dvd_mul_left δ
  apply dm 1 _ (by omega)
  rw[← h1]
  exact native_even_ordinate_contact i 2 (Or.inr (Or.inl rfl))
 ·rw[each 2,mul_comm (z^(2*D.k i-4)) δ]
  apply mul_dvd_mul_left δ
  apply dm 2 _ (by omega)
  rw[← h2]
  exact native_even_ordinate_contact i 4 (Or.inr (Or.inr rfl))
section Chart
variable {F:Type*} [Field F] [CharP F 2]
end Chart
section OriginalChart
variable {F:Type*} [Field F] [CharP F 2]
end OriginalChart
end ProximityPrize.SubmissionBinaryLower.B6407HighThreeProfile
namespace ProximityPrize.SubmissionBinaryLower.B6407HasseEliminant
open Polynomial B6407ExteriorHasse
section
open scoped Classical BigOperators
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
section Field
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def L (κ T:K[X]):K[X]:=
 hasseDeriv 2 T+κ*T.derivative
end Field
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407ExteriorNative
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end
section
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5700
section Field
variable {K:Type*} [Field K] [CharP K 2]
theorem derivative_hasse2 (T:K[X]):(hasseDeriv 2 T).derivative=hasseDeriv 3 T:=by
 have e:=LinearMap.congr_fun (hasseDeriv_comp (R:=K) 1 2) T
 simp only[LinearMap.comp_apply,LinearMap.smul_apply,hasseDeriv_one] at e
 change (hasseDeriv 2 T).derivative=_
 have three:(3:K[X])=1:=by
  have two:(2:K[X])=0:=CharP.cast_eq_zero _ 2
  linear_combination two
 change _=3 • _ at e
 have h:((3:ℕ):K[X])=1:=by exact_mod_cast three
 simpa only [nsmul_eq_mul,h,one_mul] using e
end Field
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407ExteriorNative
local notation "K" => BinaryIRSProfile.Field
local notation "E" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end
end ProximityPrize.SubmissionBinaryLower.B6407HasseEliminant
end
end UnitHasseEliminantRoot6407
