import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertFiber51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionYield51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionPrice44
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushTrial51
import ProximityPrize.SubmissionBinaryLower.DarbouxM4Lift51
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthProjectiveGrid47
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertLow51
import ProximityPrize.SubmissionBinaryLower.DarbouxMotionNode51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushFinish51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushTaylor51
import ProximityPrize.SubmissionBinaryLower.BlockFourthTNodeLedger50
set_option autoImplicit false
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401KerDOrders B6407Prefix B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}

theorem bottom3 (p q:BiPoly L) (hp:OrdinaryOrder q 5)
    (hu:OrdinaryOrder (corrected p q) 7):OrdinaryOrder p 3:=by
   intro i j ij
   have e:=hu (i+1) j (by omega)
   rw [corrected,coeff_add,coeff_C_mul,coeff_add,coeff_X_mul] at e
   rcases j with _|k
   · simpa only [coeff_X_mul_zero,coeff_zero,add_zero] using e
   rw [coeff_X_mul,hp _ _ (by omega),add_zero] at e
   exact e

theorem lead_res (x:L) (p q:BiPoly L) (r:ℕ) (u:BiPoly L)
   (eq:p.map (shifted x)=C (X^(r+1))*u)
   (odd:∀j:ℕ,p.coeff (2*j+1)=0)
   (d:∀j:ℕ,q.coeff (2*j+1)=(p.coeff (2*j)).derivative):
   (q.map (evalRingHom x)).derivative=(if r=0 then u.map (evalRingHom 0) else 0):=by
   apply Polynomial.ext
   intro j
   rw [coeff_derivative,coeff_map]
   rcases Nat.even_or_odd j with ⟨k,e⟩|⟨k,e⟩
   · rw [←two_mul] at e
     subst j
     rw [d,coe_evalRingHom,Nat.cast_mul,Nat.cast_two,
        CharTwo.two_eq_zero (R:=L),zero_mul,zero_add,mul_one]
     have h:=congrArg (fun z:BiPoly L=>z.coeff (2*k)) eq
     simp only [coeff_map,coeff_C_mul] at h
     change taylor x (p.coeff (2*k))= _ at h
     rw [←taylor_coeff_zero,taylor_derivative,h,coeff_derivative]
     simp only [zero_add,Nat.cast_zero,mul_one]
     split
     · rename_i r0
       rw [r0,pow_one,coeff_X_mul,coeff_map,coe_evalRingHom,coeff_zero_eq_eval_zero]
     rename_i ne
     rw [coeff_zero]
     exact X_pow_dvd_iff.mp (dvd_mul_right (X^(r+1)) (u.coeff (2*k))) 1 (by omega)
   · subst j
     simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_two,Nat.cast_one,CharTwo.two_eq_zero,
        zero_mul,zero_add,show (1:L)+1=0 from CharTwo.add_self_eq_zero _,mul_zero]
     split
     · have h:=congrArg (fun z:BiPoly L=>z.coeff (2*k+1)) eq
       simp only [coeff_map,coeff_C_mul,odd,map_zero] at h
       have t:u.coeff (2*k+1)=0:=(mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ X_ne_zero)
       rw [coeff_map,t,map_zero]
     rw [coeff_zero]
#print axioms lead_res
#print axioms bottom3

end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51 hiding derivative_square
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)

open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51

open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y

namespace Field44

variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}

namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
include NL in
theorem geometry (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
    (j:I) (kj:2≤ D.k j) {r:ℕ} {u:BiPoly L}
    (hfac:chart W₀ H₀ h₀ (some (point j))=C (X^(r+1))*u):
    ∃f₀:L[X],f₀≠0∧f₀.natDegree≤5∧(X-C (ι (D.y j)))^3∣f₀ ∧
      (r=0→ f₀.derivative=u.map (evalRingHom 0))∧(r≠0→ f₀.derivative=0) ∧
      ∃y:↥t.labels→ L,∀i,
        (up W₀ t.P t.Q (some (point j)) i).eval 0=y i*(dn t.Q (some (point j)) i).eval 0 ∧
        (dn t.Q (some (point j)) i).eval 0≠0∧f₀.eval (y i)=0:=by
   let f:=D.f0.map μ
   let x:=point j
   let α:=ι (D.y j)
   have hp:(h₀).map (shifted x)=C (X^(r+1))*u:=hfac
   have hy:(h₀).map (evalRingHom x)=0:=by
      rw [←slope_residue,hp,Polynomial.map_mul,map_C,coe_evalRingHom,eval_pow,eval_X,
          zero_pow (Nat.succ_ne_zero r),C_0,zero_mul]
   have flat (p:BiPoly L):residue (shiftBi x 0 p)=p.map (evalRingHom x):=by
      rw [shiftBi,peelShift,C_0,C_0,zero_add,comp_X]
      exact slope_residue x p
   have e:f.map (evalRingHom x)≠0:=by
      have m:=t.ct.prim x
      rw [flat,flat] at m
      exact m.resolve_right (not_not.mpr hy)
   have b:OrdinaryOrder (shiftBi x α f) 3:=by
      by_cases k:D.k j=2
      · exact (t.ct.two j k).2.1
      have l:=t.cap j
      have z:=t.ct.three j (by omega)
      exact bottom3 _ _ z.1 z.2.2
   have l:=lead_res x h₀ f r u hp (fun z=>(Mirror51.native D z).2.2)
       (fun z=>(Mirror51.native D z).1)
   refine ⟨_,e,natDegree_map_le.trans t.ct.fc,triple x α f b,
       fun y=>by rw [l,if_pos y],fun y=>by rw [l,if_neg y],?_⟩
   have tc:(μ T).eval x≠0:=by
      change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0
      rw [eval_map_apply]
      exact (_root_.map_ne_zero_iff ι (ι).injective).mpr (clear j kj)
   have nh:((h₀).coeff 4).eval x=0:=by
      have k:=congrArg (fun q:L[X]=>q.coeff 4) hy
      simpa only [coeff_map,coe_evalRingHom,coeff_zero] using k
   refine ⟨fun i=>(t.P i).eval x/(t.Q i).eval x,fun i=>?_⟩
   have qn:(t.Q i).eval x≠0:=by
      obtain ⟨R,br,_,_,cp⟩:=t.clean i
      have rn:R.eval x≠0:=(pair_good cp x).resolve_right (by rw [eval_mul,nh,zero_mul];simp)
      have bz:(R*μ T).eval x≠0:=by rw [eval_mul];exact mul_ne_zero rn tc
      obtain ⟨m,hm⟩:=br
      rw [hm,eval_mul] at bz
      exact left_ne_zero_of_mul bz
   have z (P:L[X]):eval 0 (uni 0 P (some x))=P.eval x:=by
      change eval 0 (taylor x P)=_
      rw [←coeff_zero_eq_eval_zero,taylor_coeff_zero]
   refine ⟨(z (t.P i)).trans ?_,(z _).symm ▸ qn,slope_zero NL t.ct.hc.le t.ct.fc x qn hy (t.eq i).1⟩
   change (t.P i).eval x=_*eval 0 (uni 0 (t.Q i) (some x))
   rw [z,div_mul_cancel₀ _ qn]
#print axioms geometry
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51 hiding derivative_square
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)

open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51

open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y

namespace Field44

variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}

noncomputable section
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
def excess44 (z:ℝ) (x:Option L):ℝ:=
  let n:ℝ:=Fintype.card (↥t.labels)
  let p:=wage t.P t.Q (target D) (marksLow D T)
  let η:=z*141/200-3
  6*(z/n)*(∑i,(valueG W₀ H₀ 4 h₀ t.P t.Q x i:ℝ))+
  6*(z/n)*η*(∑i,(p x i:ℝ))+(29-3*(z*141/200)^2)*(token D x:ℝ)+
  (38/3+4*z*(1-141/200)-2*(t.tier.e:ℝ)/3)*(varG W₀ t.tier.G a x:ℝ)-
  (varRes W₀ H₀ t.tier.J t.tier.e h₀ A x:ℝ)-
  3*(z/n)^2*(∑i,∑j,metricW W₀ t.tier.G H₀ a h₀ t.P t.Q p (token D) x i j)
theorem totalMetricW:
    let p:=wage t.P t.Q (target D) (marksLow D T)
    (∑x∈places t.W,∑i,∑j,metricW W₀ t.tier.G H₀ a h₀ t.P t.Q p (token D) x i j)≤
    3*massV H₀ 4 t.Q+2*(Fintype.card (↥t.labels):ℝ)*t.tier.G+
       2*massK t.W p+(Fintype.card (↥t.labels):ℝ)*(2097152-(D.n0:ℝ)-D.n1)+areaD W₀ t.Q:=by
   intro p
   have e:=t.frame.totalMetricW t.W t.ig t.ih p (token D)
   rwa [t.totalToken] at e
#print axioms totalMetricW

end Survey
end
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51 hiding derivative_square
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)

open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51

open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y

namespace Field44

variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}

namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
section
def tr51 (j:I):K[X]→+* L[X]:=(shifted (point j)).comp μ
theorem tr_dvd51 (j:I) (m:ℕ) (u:K[X]):
    X^m∣tr51 j u↔(X-C (BinaryIRSProfile.domain j))^m∣u:=by
  change X^m∣taylor (ι (BinaryIRSProfile.domain j)) (u.map ι)↔_
  rw [taylor_power_dvd,←Polynomial.map_dvd_map' ι (x:=(X-C (BinaryIRSProfile.domain j))^m)]
  simp only [Polynomial.map_pow,Polynomial.map_sub,map_X,map_C]
theorem tr_src51 (j:I):
    chart W₀ H₀ h₀ (some (point j))=
        C (tr51 j (D.gj 2))*X^4+C (tr51 j (D.gj 1))*X^2+C (tr51 j (D.gj 0)):=by
   rw [Push.chart,Projective47.h0]
   simp only [Polynomial.map_add,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,tr51,
      RingHom.comp_apply]
theorem tr_eval51 (j:I):
    (Push.chart W₀ H₀ h₀ (some (point j))).eval (C (ι (D.y j)))=
    tr51 j (D.gj 2*C (D.y j)^4+D.gj 1*C (D.y j)^2+D.gj 0):=by
   have e:tr51 j (C (D.y j))=C (ι (D.y j)):=by
     change taylor _ ((C (D.y j)).map ι)=_
     rw [map_C,taylor_C]
   rw [tr_src51]
   simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X,_root_.map_add,_root_.map_mul,_root_.map_pow,e]
theorem tr_deg51 (j:I) {d:ℕ} {u:BiPoly L}
    (fac:Push.chart W₀ H₀ h₀ (some (point j))=C (X^d)*u):
    ∀k,(X-C (BinaryIRSProfile.domain j))^d∣D.gj k:=by
    intro k
    rw [←tr_dvd51]
    have div(k:ℕ):X^d ∣ (Push.chart W₀ H₀ h₀ (some (point j))).coeff k:=by
      rw [fac,coeff_C_mul];exact dvd_mul_right _ _
    have c:=div (2*k.val)
    rw [tr_src51] at c
    fin_cases k <;> simpa [coeff_C_mul,coeff_X_pow,coeff_C] using c
theorem tr_ready51 (j:I) (kj:2≤ D.k j):
    X∣tr51 j (D.gj 1)∧X∣(Push.chart W₀ H₀ h₀ (some (point j))).eval (C (ι (D.y j))):=by
   rw [tr_eval51,←pow_one (X:L[X]),tr_dvd51,tr_dvd51]
   exact ⟨(pow_dvd_pow _ (by omega:1≤2*D.k j-3)).trans
            (B6407HighThreeProfile.native_middle_contact (D:=D) j),
          (pow_dvd_pow _ (by omega:1≤2*D.k j-1)).trans (recv47 D j)⟩
theorem tr_type51 (j:I):
    (X^2∣tr51 j (D.gj 1)∧X^4∣(Push.chart W₀ H₀ h₀ (some (point j))).eval
      (C (ι (D.y j))))↔markFour51 D j:=by
   rw [tr_eval51,tr_dvd51,tr_dvd51]
   rfl
theorem fees51 (j:I) (kj:2≤ D.k j) (i:↥t.labels):
    wage t.P t.Q (target D) (marksLow D T) (some (point j)) i =
    if (t.P i).eval (point j)=ι (D.y j)*(t.Q i).eval (point j) then 1 else 0:=by
  rw [wage,target_eq,marksLow_eq,badgeLow,if_pos (Or.inl kj)]
end
section
include NL in
theorem bench44 (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
    (j:I) (kj:2≤ D.k j):
    let x:=some (point j)
    Bench (Push.chart W₀ H₀ h₀ x) (Push.chart W₀ t.tier.J A x) t.tier.e
     (up W₀ t.P t.Q x) (dn t.Q x)
     (valueG W₀ H₀ 4 h₀ t.P t.Q x)
     (wage t.P t.Q (target D) (marksLow D T) x) (ι (D.y j)) (varG W₀ t.tier.G a x):=by
   intro x
   apply t.frame.bench51 _ _ _ t.tier.low (t.fees51 j kj)
   intro i
   have b:=t.raw NL x i
   have tp:tord (μ T) x=0:=by
      apply rootMultiplicity_eq_zero
      change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0
      rw [eval_map_apply]
      exact (_root_.map_ne_zero_iff ι (ι).injective).mpr (clear j kj)
   rw [tp,mul_zero,pow_zero,one_mul] at b
   exact b
include NL in
theorem paint44 (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
    (j:I) (kj:2≤ D.k j) {d:ℕ} {u:BiPoly L}
    (fac:Push.chart W₀ H₀ h₀ (some (point j))=C (X^d)*u) (lo:0< d):
    let x:=some (point j)
    Nonempty (Paint (up W₀ t.P t.Q x) (dn t.Q x)
      (wage t.P t.Q (target D) (marksLow D T) x) u (ι (D.y j)) d):=by
   intro x
   obtain ⟨r,er⟩:=Nat.exists_eq_succ_of_ne_zero lo.ne'
   subst d
   obtain ⟨f₀,fn,fd,fc,fr,fl,y,yp⟩:=t.geometry NL clear j kj fac
   refine ⟨⟨y,f₀,fn,fd,fc,(fun c=>fr (by omega)),(fun c=>fl (by omega)),yp,?_⟩⟩
   intro i
   simpa only [x,up,dn,uni,taylor_eval,zero_add] using t.fees51 j kj i
theorem scope_eq51 (z:ℝ) (j:I) (kj:2≤ D.k j):
    let x:=some (point j)
    t.excess44 z x=
    scope (Push.chart W₀ H₀ h₀ x) (Push.chart W₀ t.tier.J A x) t.tier.e
     (up W₀ t.P t.Q x) (dn t.Q x) (valueG W₀ H₀ 4 h₀ t.P t.Q x)
      (wage t.P t.Q (target D) (marksLow D T) x) (varG W₀ t.tier.G a x) z:=by
   simp only [excess44,scope,metricW,varRes,token,marks_eq,badge,if_pos kj,Nat.cast_one,mul_one]
include NL in
theorem single44 (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
    (z:ℝ) (hz:z=13/2∨z=7) {s:KerD45Syzygy D} (f:Twin s) (j:I) (hj:2≤ D.k j):
    t.excess44 z (some (point j))≤
     2*(if j∈tags47 D then (1:ℝ) else 0)+
      16*(((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):ℝ)-
        11*(if 3≤ D.k j then 1 else 0))+
       28*(if 3≤ D.k j then 1 else 0):=by
   letI:Nonempty (↥t.labels):=Finset.card_pos.mp (lt_of_lt_of_le (by decide:0<2000000) t.n) |>.to_subtype
   let x:=some (point j)
   have b:=t.bench44 NL clear j hj
   obtain ⟨d,u,fac,pr⟩:=primitiveFactor b.hn
   have p:=t.paint44 NL clear j hj fac
   obtain ⟨rk,y,ye,sl,recov⟩:=t.frame.graph51 (point j) (f:=D.f0.map μ) NL t.eq
   obtain ⟨b0,h0⟩:=tr_ready51 (D:=D) (ix:=ix) j hj
   have q:=b.quote NL hz fac pr p (tr_src51 j) b0 h0 (natDegree_map_le.trans t.ct.fc) rk y ye sl recov
   simp only [tr_type51] at q
   rw [t.scope_eq51 z j hj]
   exact q.trans (f.m4All t.ct j hj (t.cap j) d (tr_deg51 j fac))
#print axioms single44

include NL in
theorem lowSingle44 (z:ℝ) (hz:z=13/2∨z=7) (j:I) (hj:D.k j=1)
    (cl:T.eval (BinaryIRSProfile.domain j)≠0):
    ∃d:ℕ,(C (X^d):BiPoly L)∣Push.chart W₀ H₀ h₀ (some (point j))∧
      t.excess44 z (some (point j))≤lowCharge z+48*d+
        (if d=0 ∧ markFour51 D j then 16 else 0):=by
   letI:Nonempty (↥t.labels):=Finset.card_pos.mp
      (lt_of_lt_of_le (by decide:0<2000000) t.n) |>.to_subtype
   let x:=some (point j)
   have b:Bench (Push.chart W₀ H₀ h₀ x) (Push.chart W₀ t.tier.J A x) t.tier.e
       (up W₀ t.P t.Q x) (dn t.Q x)
       (valueG W₀ H₀ 4 h₀ t.P t.Q x)
       (wage t.P t.Q (target D) (marksLow D T) x) (ι (D.y j)) (varG W₀ t.tier.G a x):=by
     apply t.frame.bench51 _ _ _ t.tier.low
     · intro i
       rw [wage,target_eq,marksLow_eq,badgeLow,if_pos (Or.inr ⟨hj,cl⟩)]
     intro i
     have r:=t.raw NL x i
     have tp:tord (μ T) x=0:=by
       apply rootMultiplicity_eq_zero
       change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0
       rw [eval_map_apply]
       exact (_root_.map_ne_zero_iff ι (ι).injective).mpr cl
     rw [tp,mul_zero,pow_zero,one_mul] at r
     exact r
   obtain ⟨d,u,fac,pr⟩:=primitiveFactor b.hn
   obtain ⟨rk,y,ye,sl,recov⟩:=t.frame.graph51 (point j) (f:=D.f0.map μ) NL t.eq
   have q:=b.lowQuote NL hz fac pr (tr_src51 j) (natDegree_map_le.trans t.ct.fc) rk y ye sl recov
   dsimp only [x] at q fac
   simp only [tr_type51] at q
   refine ⟨d,⟨u,fac⟩,?_⟩
   have H:¬2≤D.k j:=by omega
   simpa only [excess44,lowScope,metricW,varRes,token,marks_eq,badge,if_neg H,Nat.cast_zero,
      mul_zero,add_zero] using q
end
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51 hiding derivative_square
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)

open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51

open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y

namespace Field44

variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}

noncomputable section
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)

include t in
theorem excessSum44 (z:ℝ):
    let n:ℝ:=Fintype.card (↥t.labels)
    let p:=wage t.P t.Q (target D) (marksLow D T)
    let η:=z*141/200-3
    let N₀:=2097152-(D.n0:ℝ)-D.n1
    6*(z/n)*massV H₀ 4 t.Q+6*(z/n)*η*massK t.W p+(29-3*(z*141/200)^2)*N₀+
    (38/3+4*z*(1-141/200)-2*(t.tier.e:ℝ)/3)*(t.tier.G:ℝ)-
    ((t.tier.e:ℝ)*(H₀:ℕ)+4*t.tier.J-4*t.tier.e*(W₀:ℕ))-
    3*(z/n)^2*(3*massV H₀ 4 t.Q+2*n*t.tier.G+2*massK t.W p+n*N₀+areaD W₀ t.Q) ≤
     ∑x∈places t.W,t.excess44 z x:=by
   intro n p η N₀
   simp only [excess44,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
     t.totalA,t.totalG,t.totalToken]
   apply sub_le_sub
   · exact sub_le_sub le_rfl t.totalRes
   · exact mul_le_mul_of_nonneg_left t.totalMetricW (by positivity)
#print axioms excessSum44

end Survey
end
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51 hiding derivative_square
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)

open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51

open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y

namespace Field44

variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}

noncomputable section
namespace Survey
variable {s:KerD45Syzygy D} {r U:K[X]} {ix:ℕ} {a A:BiPoly L} (t:Survey D T ix r.natDegree dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)

open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
include t in
theorem impossible44 (fund:Funds44 (cost D) r.natDegree T.natDegree ix)
    (price:2400*cost D+26200*D.n0+8160*D.n1+51042*r.natDegree+51042*T.natDegree+
          30281*ix+36200*Tloss47 D T<809691425)
    (quota520:98000*cost D+155720*D.n0+131003*D.n1+2000*(tags47 D).card+43435*Tloss47 D T <
         29668410000+148000*D.n3+78500*r.natDegree+129500*T.natDegree+120250*ix)
    (quota521:101390*cost D+165208*D.n0+130938*D.n1+2000*(tags47 D).card+82540*Tloss47 D T <
         30708800000+148000*D.n3+50000*r.natDegree+101000*T.natDegree+113795*ix)
    (prices:∀ z:ℝ,z=13/2∨z=7→ (∑x∈places t.W,t.excess44 z x) ≤48*((U.natDegree:ℝ)+T.natDegree)+145*ix+13*T.natDegree+16*r.natDegree+
      16*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
        (12*(r.natDegree:ℝ)+3*U.natDegree+18*T.natDegree+18*ix+2*HeightSlack47 D ix+
         5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Tloss47 D T)+
      2*(tags47 D).card+28*D.n3+lowCharge z*D.n1):False:=by
  let budget:ℝ:=48*((U.natDegree:ℝ)+T.natDegree)+145*ix+13*T.natDegree+16*r.natDegree+
      16*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
        (12*(r.natDegree:ℝ)+3*U.natDegree+18*T.natDegree+18*ix+2*HeightSlack47 D ix+
         5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Tloss47 D T)+
      2*(tags47 D).card+28*D.n3
  have xx:13≤ t.tier.e:=t.tier.low
  have xy:t.tier.e≤15:=t.tier.high
  have eu:(t.tier.e:ℝ)=13∨(t.tier.e:ℝ)=14∨(t.tier.e:ℝ)=15:=by
    exact_mod_cast (show t.tier.e=13∨t.tier.e=14∨t.tier.e=15 by omega)
  have pl:2400*(cost D:ℝ)+26200*D.n0+8160*D.n1+51042*r.natDegree+51042*T.natDegree+
          30281*ix+36200*Tloss47 D T<809691425:=by exact_mod_cast price
  apply price520 (cost D) D.n0 D.n1 D.n3 r.natDegree T.natDegree ix U.natDegree (Tloss47 D T)
     (tags47 D).card t.tier.e t.tier.G t.tier.J budget
     (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) eu (by positivity)
  · intro l
    exact_mod_cast t.tier.lower (by exact_mod_cast l)
  · exact_mod_cast t.tier.le
  · exact_mod_cast quota520
  · exact_mod_cast quota521
  · unfold budget
    linarith only [Nat.cast_nonneg (α:=ℝ) (HeightSlack47 D ix),
      Nat.cast_nonneg (α:=ℝ) (EuclideanDomain.gcd T (D.gj 0)).natDegree]
  intro z hz
  have z1:13/2≤ z:=by rcases hz with h|h<;> linarith
  have z2:z≤7:=by rcases hz with h|h<;> linarith
  have bound:=(t.excessSum44 z).trans (prices z hz)
  let p:=wage t.P t.Q (target D) (marksLow D T)
  have ne:2000000≤(Fintype.card (↥t.labels):ℝ):=by
    rw [Fintype.card_coe]
    exact_mod_cast t.n
  have au:0≤ need D T:=by
    unfold need
    linarith only [pl,Nat.cast_nonneg (α:=ℝ) ix,Nat.cast_nonneg (α:=ℝ) r.natDegree,
      Nat.cast_nonneg (α:=ℝ) T.natDegree,Nat.cast_nonneg (α:=ℝ) D.n0,Nat.cast_nonneg (α:=ℝ) D.n1,
      Nat.cast_nonneg (α:=ℝ) (cost D),Nat.cast_nonneg (α:=ℝ) (Tloss47 D T)]
  have ll:0≤2097152-(D.n0:ℝ)-D.n1:=by linarith
  have nu:2097152-(D.n0:ℝ)-D.n1≤2097152:=by linarith
  have high:need D T≤1478821:=by unfold need;linarith
  have maxh:4*(1048575+(ix:ℝ))+(cost D:ℝ)≤4505000:=by
    have d1:(ix:ℝ)≤900:=by exact_mod_cast fund.ilo
    have d2:(cost D:ℝ)≤305000:=by exact_mod_cast fund.thi
    linarith only [d1,d2]
  dsimp only
  apply scale519 z (Fintype.card (↥t.labels)) _ _ t.tier.G _ (massK t.W p) _ (need D T)
    _ _ z1 z2 ne (by positivity) (by positivity) maxh (by positivity) ll nu au high
    (by exact_mod_cast fund.mix) _ t.totalQ t.totalP
  · norm_num only [massV,areaD,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at bound
    dsimp only [budget,p]
    unfold lowCharge at bound
    linarith only [bound]
  · exact Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _
#print axioms impossible44

end Survey
end
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51 hiding derivative_square
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)

open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51

open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y

namespace Field44

variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}

namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
include NL in
theorem unsite (z:ℝ) (ze:z=13/2∨z=7) (x:Option L) (hx:¬token D x=1)
    (zero:∀y,x=some y→ marksLow D T y=0):
    ∃c:ℕ,(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ x∧t.excess44 z x≤29*c+13*tord (μ T) x:=by
   have tx:token D x=0:=by have:=token_le D x;omega
   let p:=wage t.P t.Q (target D) (marksLow D T)
   have px:p x=fun _=>0:=by
     funext i
     cases x with
     | none=>rfl
     | some y=>simp only [p,wage,zero y rfl,ite_self]
   have n:0< Fintype.card (↥t.labels):=by
     rw [Fintype.card_coe]
     exact lt_of_lt_of_le (by decide:0<2000000) t.n
   obtain ⟨c,div,fee⟩:=t.frame.unmarked n ze t.tier.low t.tier.high x (μ T) (t.raw NL x) p px
   refine ⟨c,div,?_⟩
   unfold excess44
   simp only [←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,tx,
      Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero]
   simp only [metric,px] at fee
   exact fee
#print axioms unsite
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51 hiding derivative_square
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)

open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51

open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y

namespace Field44

variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}

variable {ix c:ℕ}
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
section
theorem refl_le (ct:ChartNative47 D)
    (div:(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ none)
    (i:Fin 3) (z:D.gj i≠0):
    (D.gj i).natDegree+2*i.val*(1048575+ix)+c≤4*(1048575+ix)+cost D:=by
   have n:(h₀).coeff (2*i.val)≠0:=by
      rw [coeff_map,f1_coeff_even]
      exact (_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr z
   have l:=(capNative51 ct ix).2.2.1 (2*i.val) n
   change ((h₀).coeff (2*i.val)).natDegree+2*i.val*W₀≤ H₀ at l
   have hc:=((C_dvd_iff_dvd_coeff _ _).mp div) (2*i.val)
   rw [coeChart] at hc
   let d:ℕ:=H₀-2*i.val*W₀
   have a:((h₀).coeff (2*i.val)).natDegree≤ d:=Nat.le_sub_of_add_le l
   have v:c≤ rootMultiplicity 0 (uni d ((h₀).coeff (2*i.val)) none):=by
      rw [le_rootMultiplicity_iff (uni_ne n d none),C_0,sub_zero];exact hc
   rw [uni,reflection_order _ _ n a] at v
   have r:((h₀).coeff (2*i.val)).natDegree+2*i.val*W₀+c≤ H₀:=by unfold d at a v;omega
   rwa [coeff_map,f1_coeff_even,coe_mapRingHom,natDegree_map] at r

theorem upper_inc (ct:ChartNative47 D)
    (div:(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ none)
    (i:Fin 3):
    (D.gj i).natDegree+2*i.val*(1048575+ix)+c≤4*(1048575+ix)+cost D:=by
   by_cases n:D.gj i=0
   · have d:=refl_le ct div 2 D.g2_ne_zero
     rw [n,natDegree_zero]
     fin_cases i <;> norm_num at d ⊢<;> omega
   exact refl_le ct div i n
#print axioms upper_inc
end
section
open B6430Wall1R Projective47
local notation "ordK("x","P")" => rootMultiplicity x (μ P)

theorem divides_h (x:L) (div:(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ (some x))
    (i:Fin 3):(X-C x)^c∣μ (D.gj i):=by
   have b:=(C_dvd_iff_dvd_coeff _ _).mp div (2*i.val)
   rw [coeChart,uni,coeff_map,f1_coeff_even] at b
   exact (taylor_power_dvd _ _ _).mp b

theorem vanDiv {x:L} {p q:K[X]} (a:zmap x p=0) (h:p∣q):zmap x q=0:=by
   obtain ⟨r,rfl⟩:=h
   rw [map_mul,a,zero_mul]

theorem smallT (ct:ChartNative47 D) (tp:TInput47 D T)
    (x:L) (div:(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ (some x))
    (z:zmap x T=0):c≤ ordK(x,T):=by
   obtain ⟨m2,m1,a,b,ea,eb,_⟩:=tp.charges
   have tn:μ T≠0:=(_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr tp.tn
   have pos:0< ordK(x,T):=(rootMultiplicity_pos tn).mpr z
   by_contra! h
   have l:(X-C x)^2∣μ (D.gj 0):=(pow_dvd_pow _ (by omega:2≤ c)).trans (divides_h x div 0)
   have nz:zmap x (D.gj 0).derivative≠0:=by
      refine primitive_at ct x ?_ ?_ (dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans l)) ?_ ?_
         (vanDiv z m1) (vanDiv z ((dvd_pow_self _ (by decide:3≠0)).trans m2))
      · rw [ea,map_mul,map_pow,z];simp
      · rw [eb,map_mul,map_pow,z];simp
      · rw [ea,derivative_mul,derivative_fourth,zero_mul,zero_add,map_mul,map_pow,z];simp
      · rw [eb,derivative_mul,derivative_square,zero_mul,zero_add,map_mul,map_pow,z];simp
   apply nz
   change eval x ((D.gj 0).derivative.map ι)=0
   rw [←derivative_map]
   obtain ⟨v,k⟩:=l
   change (D.gj 0).map ι=_ at k
   rw [k,derivative_mul,derivative_square,zero_mul,zero_add,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self]
   simp

theorem smallR {r U:K[X]} (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
    (x:L) (div:(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ (some x))
    (z:zmap x r=0):c≤ ordK(x,U):=by
   obtain ⟨V,eq,cp⟩:=aux
   have n:μ (D.gj 2)≠0:=(_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr D.g2_ne_zero
   have e:=(le_rootMultiplicity_iff n).mpr (divides_h x div 2)
   have vn:(μ V).eval x≠0:=((zcop _ _).mp cp x).resolve_left (not_not.mpr z)
   rw [eq,map_mul] at n e
   rwa [rootMultiplicity_mul n,rootMultiplicity_eq_zero vn,add_zero] at e
#print axioms smallR
#print axioms smallT
end
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
