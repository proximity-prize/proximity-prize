import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionBudgets6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaCompanion6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstDegrees6407

-- Source unit NativePlaceGeneralRdegree6407.lean
section UnitOfNativePlaceGeneralRdegree6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 6800

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem Mn : planeMap Ndom≠0 := nz _ (fun z => by
  have h := locator_degree
  rw [z,natDegree_zero] at h
  omega)

theorem native_slope_spatial_cap {D : KerD45Data} (S : KerD45Syzygy D)
    (hn : (D.f1.map planeMap).eval (planeValue S)≠0) :
    spatialDegree ((D.f1.map planeMap).eval (planeValue S))≤
      ((D.W_F:ℤ)-5242874)+4*wY+4*max 0 (spatialDegree (planeValue S)-wY) := by
  let v := planeValue S
  let ε := max 0 (spatialDegree v-wY)
  let t : ℤ := (D.W_F:ℤ)-5242874
  let a := planeMap (D.gj 2)
  let b := planeMap (D.gj 1)
  let c := planeMap (D.gj 0)
  have wf := D.hWF_lo
  change 5242875≤ D.W_F+1 at wf
  have w : (wY:ℤ)=1048575 := by decide
  have A := D.natDegree_gj_le 2
  have B := D.natDegree_gj_le 1
  have C := D.natDegree_gj_le 0
  change (D.gj 2).natDegree≤ D.W_F+1-5242875 at A
  change (D.gj 1).natDegree≤ D.W_F+1-3145725 at B
  change (D.gj 0).natDegree≤ D.W_F+1-1048575 at C
  have va : spatialDegree v≤(wY:ℤ)+ε := by
    have e := le_max_right (0:ℤ) (spatialDegree v-wY)
    unfold ε
    omega
  have ep : 0≤ε := le_max_left _ _
  have p₁ : a*v^4=0 ∨ spatialDegree (a*v^4)≤ t+4*wY+4*ε := by
    by_cases z : v=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (4:ℕ)≠0),mul_zero])
    right
    rw [spatialDegree_mul (nz _ D.g2_ne_zero) (pow_ne_zero _ z),spatialDegree_pow z]
    rw [spatialDegree_algebraMap]
    unfold t
    omega
  have p₂ : b*v^2=0 ∨ spatialDegree (b*v^2)≤ t+4*wY+4*ε := by
    by_cases z : v=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
    by_cases b0 : D.gj 1=0
    · exact Or.inl (by dsimp only [b]; rw [b0,map_zero,zero_mul])
    right
    rw [spatialDegree_mul (nz _ b0) (pow_ne_zero _ z),spatialDegree_pow z]
    rw [spatialDegree_algebraMap]
    unfold t
    omega
  have p₃ : c=0 ∨ spatialDegree c≤ t+4*wY+4*ε := by
    right
    dsimp only [c]
    rw [spatialDegree_algebraMap]
    unfold t
    omega
  have form : (D.f1.map planeMap).eval (planeValue S)=a*v^4+b*v^2+c := by
    rw [(mapped_native_contact_forms S).1]
    simp only [quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,a,b,c,v]
  rw [form] at hn ⊢
  exact (three_term_degree p₁ p₂ p₃ hn).trans (by rw [max_self,max_self])

private theorem unequal_degrees_forbidden (a k t l ε T H : ℤ)
    (gate : 3*t+4*l<1048576) (l0 : 0≤ l) (acap : a≤ t)
    (tPole : -2*T≤2*k+a+6*l)
    (kCap : k+ε+5≤2*t)
    (hCap : H≤ t+4194300+4*ε)
    (hLower : a+8388608+4*T≤ H) : False := by
  omega

theorem native_R_degree_lower {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0≠0) (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R T : E) (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3)
    (gate : 3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576) :
    R≠0 ∧
    2097152≤4*spatialDegree R+4*spatialDegree (nativeDeterminantValue p q r)+
      2*((D.gj 2).natDegree:ℤ)+12*((D.n0+D.n1:ℕ):ℤ) := by
  let a := planeMap (D.gj 2)
  let M := planeMap Ndom
  let H := (D.f1.map planeMap).eval (planeValue S)
  let k := nativeDeterminantValue p q r
  let U := M*T^4
  let w := R^4+U
  let t : ℤ := (D.W_F:ℤ)-5242874
  let l : ℤ := (D.n0+D.n1:ℕ)
  let ε := max 0 (spatialDegree (planeValue S)-wY)
  have aN := nz _ D.g2_ne_zero
  have mn : M≠0 := Mn
  have Md := locator_structure.2.1
  have md : rationalDerivative M=planeMap (C (Ndom.coeff 1)) := by
    dsimp only [M]
    rw [rationalDerivative_algebraMap,locator_structure.1]
  have mDn : rationalDerivative M≠0 := md.symm ▸ nz _ (C_ne_zero.mpr Md)
  have mU : ord (0:K) (rationalDerivative M)=0 := by rw [md,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
  have HN : H≠0 := (general_quartic_T_upper_order (0:K) aN mn Tn mDn mU norm).1
  have UN : U≠0 := mul_ne_zero mn (pow_ne_zero _ Tn)
  have form : H/a=M^3*w := by
    unfold w U
    rw [norm]
    ring
  have wn : w≠0 := fun z => div_ne_zero HN aN (by rw [form,z,mul_zero])
  have h := native_slope_spatial_cap S HN
  change spatialDegree H≤ t+4194300+4*ε at h
  have hT : -2*spatialDegree T≤2*spatialDegree k+((D.gj 2).natDegree:ℤ)+6*l :=
    native_T_degree_lower S p0 bn p q r qn p2 q2 r2 R T Tn norm cap
  have kN : k≠0 := native_determinant_nonzero S p q r p2 q2 r2
  have kcap' := native_wronskian_quotient_cap S kN p2 q2 r2
  change spatialDegree k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at kcap'
  have kcap : spatialDegree k+ε+5≤2*t := by unfold t; omega
  have A := D.natDegree_gj_le 2
  have wf := D.hWF_lo
  change (D.gj 2).natDegree≤ D.W_F+1-5242875 at A
  change 5242875≤ D.W_F+1 at wf
  have acap : ((D.gj 2).natDegree:ℤ)≤ t := by unfold t; omega
  have dw := congrArg spatialDegree form
  rw [spatialDegree_div HN aN,spatialDegree_mul (pow_ne_zero _ mn) wn,spatialDegree_pow mn] at dw
  dsimp only [a,M] at dw
  rw [spatialDegree_algebraMap,spatialDegree_algebraMap,locator_degree] at dw
  have dU : spatialDegree U=2097152+4*spatialDegree T := by
    unfold U
    rw [spatialDegree_mul mn (pow_ne_zero _ Tn),spatialDegree_pow Tn]
    dsimp only [M]
    rw [spatialDegree_algebraMap,locator_degree]
    rfl
  have dominant (b : spatialDegree U≤ spatialDegree w) : False := by
    have hLower : ((D.gj 2).natDegree:ℤ)+8388608+4*spatialDegree T≤ spatialDegree H := by omega
    exact unequal_degrees_forbidden _ _ _ _ _ _ _ gate (by positivity) acap hT kcap h hLower
  have Rn : R≠0 := by
    intro z
    apply dominant
    unfold w
    rw [z,zero_pow (by decide : (4:ℕ)≠0),zero_add]
  have same : 4*spatialDegree R=2097152+4*spatialDegree T := by
    by_contra h
    have p : spatialDegree (R^4)≠spatialDegree U := by
      rw [spatialDegree_pow Rn,dU]
      exact h
    rcases lt_or_gt_of_ne p with left|right
    · have d := (spatialDegree_add_of_lt (pow_ne_zero _ Rn) UN left).2
      apply dominant
      change spatialDegree U≤ spatialDegree (R^4+U)
      rw [d]
    · have d := (spatialDegree_add_of_lt UN (pow_ne_zero _ Rn) right).2
      apply dominant
      change spatialDegree U≤ spatialDegree (R^4+U)
      rw [add_comm,d]
      exact right.le
  refine ⟨Rn,?_⟩
  change 2097152≤4*spatialDegree R+4*spatialDegree k+2*((D.gj 2).natDegree:ℤ)+12*l
  omega

theorem native_R_degree_lower_tight {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0≠0) (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R T : E) (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3)
    (gate : 3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576) :
    R≠0 ∧
    1572864≤3*spatialDegree R+3*spatialDegree (nativeDeterminantValue p q r)+
      ((D.gj 2).natDegree:ℤ)+9*((D.n0+D.n1:ℕ):ℤ) := by
  let a := planeMap (D.gj 2)
  let M := planeMap Ndom
  let H := (D.f1.map planeMap).eval (planeValue S)
  let k := nativeDeterminantValue p q r
  let U := M*T^4
  let w := R^4+U
  let t : ℤ := (D.W_F:ℤ)-5242874
  let l : ℤ := (D.n0+D.n1:ℕ)
  let ε := max 0 (spatialDegree (planeValue S)-wY)
  have aN := nz _ D.g2_ne_zero
  have mn : M≠0 := Mn
  have Md := locator_structure.2.1
  have md : rationalDerivative M=planeMap (C (Ndom.coeff 1)) := by
    dsimp only [M]
    rw [rationalDerivative_algebraMap,locator_structure.1]
  have mDn : rationalDerivative M≠0 := md.symm ▸ nz _ (C_ne_zero.mpr Md)
  have mU : ord (0:K) (rationalDerivative M)=0 := by rw [md,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
  have HN : H≠0 := (general_quartic_T_upper_order (0:K) aN mn Tn mDn mU norm).1
  have UN : U≠0 := mul_ne_zero mn (pow_ne_zero _ Tn)
  have form : H/a=M^3*w := by
    unfold w U
    rw [norm]
    ring
  have wn : w≠0 := fun z => div_ne_zero HN aN (by rw [form,z,mul_zero])
  have h := native_slope_spatial_cap S HN
  change spatialDegree H≤ t+4194300+4*ε at h
  have hT := native_T_degree_lower S p0 bn p q r qn p2 q2 r2 R T Tn norm cap
  have hT3 := native_T_degree_lower_tight S p0 bn p q r qn p2 q2 r2 R T Tn norm cap
  change -3*spatialDegree T≤3*spatialDegree k+((D.gj 2).natDegree:ℤ)+9*l at hT3
  have kN : k≠0 := native_determinant_nonzero S p q r p2 q2 r2
  have kcap' := native_wronskian_quotient_cap S kN p2 q2 r2
  change spatialDegree k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at kcap'
  have kcap : spatialDegree k+ε+5≤2*t := by unfold t; omega
  have A := D.natDegree_gj_le 2
  have wf := D.hWF_lo
  change (D.gj 2).natDegree≤ D.W_F+1-5242875 at A
  change 5242875≤ D.W_F+1 at wf
  have acap : ((D.gj 2).natDegree:ℤ)≤ t := by unfold t; omega
  have dw := congrArg spatialDegree form
  rw [spatialDegree_div HN aN,spatialDegree_mul (pow_ne_zero _ mn) wn,spatialDegree_pow mn] at dw
  dsimp only [a,M] at dw
  rw [spatialDegree_algebraMap,spatialDegree_algebraMap,locator_degree] at dw
  have dU : spatialDegree U=2097152+4*spatialDegree T := by
    unfold U
    rw [spatialDegree_mul mn (pow_ne_zero _ Tn),spatialDegree_pow Tn]
    dsimp only [M]
    rw [spatialDegree_algebraMap,locator_degree]
    rfl
  have dominant (b : spatialDegree U≤ spatialDegree w) : False := by
    have hLower : ((D.gj 2).natDegree:ℤ)+8388608+4*spatialDegree T≤ spatialDegree H := by omega
    exact unequal_degrees_forbidden _ _ _ _ _ _ _ gate (by positivity) acap hT kcap h hLower
  have Rn : R≠0 := by
    intro z
    apply dominant
    unfold w
    rw [z,zero_pow (by decide : (4:ℕ)≠0),zero_add]
  have same : 4*spatialDegree R=2097152+4*spatialDegree T := by
    by_contra h
    have p : spatialDegree (R^4)≠spatialDegree U := by
      rw [spatialDegree_pow Rn,dU]
      exact h
    rcases lt_or_gt_of_ne p with left|right
    · have d := (spatialDegree_add_of_lt (pow_ne_zero _ Rn) UN left).2
      apply dominant
      change spatialDegree U≤ spatialDegree (R^4+U)
      rw [d]
    · have d := (spatialDegree_add_of_lt UN (pow_ne_zero _ Rn) right).2
      apply dominant
      change spatialDegree U≤ spatialDegree (R^4+U)
      rw [add_comm,d]
      exact right.le
  refine ⟨Rn,?_⟩
  change 1572864≤3*spatialDegree R+3*spatialDegree k+((D.gj 2).natDegree:ℤ)+9*l
  omega

theorem native_R_degree_lower_no_a {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0≠0) (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R T : E) (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3)
    (gate : 3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576) :
    R≠0 ∧
    524288≤ spatialDegree R+spatialDegree (nativeDeterminantValue p q r)+
      3*((D.n0+D.n1:ℕ):ℤ) := by
  let a := planeMap (D.gj 2)
  let M := planeMap Ndom
  let H := (D.f1.map planeMap).eval (planeValue S)
  let k := nativeDeterminantValue p q r
  let U := M*T^4
  let w := R^4+U
  let t : ℤ := (D.W_F:ℤ)-5242874
  let l : ℤ := (D.n0+D.n1:ℕ)
  let ε := max 0 (spatialDegree (planeValue S)-wY)
  have aN := nz _ D.g2_ne_zero
  have mn : M≠0 := Mn
  have Md := locator_structure.2.1
  have md : rationalDerivative M=planeMap (C (Ndom.coeff 1)) := by
    dsimp only [M]
    rw [rationalDerivative_algebraMap,locator_structure.1]
  have mDn : rationalDerivative M≠0 := md.symm ▸ nz _ (C_ne_zero.mpr Md)
  have mU : ord (0:K) (rationalDerivative M)=0 := by rw [md,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
  have HN : H≠0 := (general_quartic_T_upper_order (0:K) aN mn Tn mDn mU norm).1
  have UN : U≠0 := mul_ne_zero mn (pow_ne_zero _ Tn)
  have form : H/a=M^3*w := by
    unfold w U
    rw [norm]
    ring
  have wn : w≠0 := fun z => div_ne_zero HN aN (by rw [form,z,mul_zero])
  have h := native_slope_spatial_cap S HN
  change spatialDegree H≤ t+4194300+4*ε at h
  have hT := native_T_degree_lower S p0 bn p q r qn p2 q2 r2 R T Tn norm cap
  have hT1 := native_T_degree_lower_no_a S p0 bn p q r qn p2 q2 r2 R T Tn norm cap
  change -spatialDegree T≤ spatialDegree k+3*l at hT1
  have kN : k≠0 := native_determinant_nonzero S p q r p2 q2 r2
  have kcap' := native_wronskian_quotient_cap S kN p2 q2 r2
  change spatialDegree k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at kcap'
  have kcap : spatialDegree k+ε+5≤2*t := by unfold t; omega
  have A := D.natDegree_gj_le 2
  have wf := D.hWF_lo
  change (D.gj 2).natDegree≤ D.W_F+1-5242875 at A
  change 5242875≤ D.W_F+1 at wf
  have acap : ((D.gj 2).natDegree:ℤ)≤ t := by unfold t; omega
  have dw := congrArg spatialDegree form
  rw [spatialDegree_div HN aN,spatialDegree_mul (pow_ne_zero _ mn) wn,spatialDegree_pow mn] at dw
  dsimp only [a,M] at dw
  rw [spatialDegree_algebraMap,spatialDegree_algebraMap,locator_degree] at dw
  have dU : spatialDegree U=2097152+4*spatialDegree T := by
    unfold U
    rw [spatialDegree_mul mn (pow_ne_zero _ Tn),spatialDegree_pow Tn]
    dsimp only [M]
    rw [spatialDegree_algebraMap,locator_degree]
    rfl
  have dominant (b : spatialDegree U≤ spatialDegree w) : False := by
    have hLower : ((D.gj 2).natDegree:ℤ)+8388608+4*spatialDegree T≤ spatialDegree H := by omega
    exact unequal_degrees_forbidden _ _ _ _ _ _ _ gate (by positivity) acap hT kcap h hLower
  have Rn : R≠0 := by
    intro z
    apply dominant
    unfold w
    rw [z,zero_pow (by decide : (4:ℕ)≠0),zero_add]
  have same : 4*spatialDegree R=2097152+4*spatialDegree T := by
    by_contra h
    have p : spatialDegree (R^4)≠spatialDegree U := by
      rw [spatialDegree_pow Rn,dU]
      exact h
    rcases lt_or_gt_of_ne p with left|right
    · have d := (spatialDegree_add_of_lt (pow_ne_zero _ Rn) UN left).2
      apply dominant
      change spatialDegree U≤ spatialDegree (R^4+U)
      rw [d]
    · have d := (spatialDegree_add_of_lt UN (pow_ne_zero _ Rn) right).2
      apply dominant
      change spatialDegree U≤ spatialDegree (R^4+U)
      rw [add_comm,d]
      exact right.le
  refine ⟨Rn,?_⟩
  change 524288≤ spatialDegree R+spatialDegree k+3*l
  omega

theorem native_R_degree_lower_no_a_three {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0≠0) (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R T : E) (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3)
    (gate : 3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576+(D.n3:ℤ)) :
    R≠0 ∧
    524288+4*(D.n3:ℤ)≤ spatialDegree R+spatialDegree (nativeDeterminantValue p q r)+
      3*((D.n0+D.n1:ℕ):ℤ) := by
  let a := planeMap (D.gj 2)
  let M := planeMap Ndom
  let H := (D.f1.map planeMap).eval (planeValue S)
  let k := nativeDeterminantValue p q r
  let U := M*T^4
  let w := R^4+U
  let t : ℤ := (D.W_F:ℤ)-5242874
  let l : ℤ := (D.n0+D.n1:ℕ)
  let ε := max 0 (spatialDegree (planeValue S)-wY)
  have aN := nz _ D.g2_ne_zero
  have mn : M≠0 := Mn
  have Md := locator_structure.2.1
  have md : rationalDerivative M=planeMap (C (Ndom.coeff 1)) := by
    dsimp only [M]
    rw [rationalDerivative_algebraMap,locator_structure.1]
  have mDn : rationalDerivative M≠0 := md.symm ▸ nz _ (C_ne_zero.mpr Md)
  have mU : ord (0:K) (rationalDerivative M)=0 := by rw [md,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
  have HN : H≠0 := (general_quartic_T_upper_order (0:K) aN mn Tn mDn mU norm).1
  have UN : U≠0 := mul_ne_zero mn (pow_ne_zero _ Tn)
  have form : H/a=M^3*w := by
    unfold w U
    rw [norm]
    ring
  have wn : w≠0 := fun z => div_ne_zero HN aN (by rw [form,z,mul_zero])
  have h := native_slope_spatial_cap S HN
  change spatialDegree H≤ t+4194300+4*ε at h
  have hT := native_T_degree_lower S p0 bn p q r qn p2 q2 r2 R T Tn norm cap
  have hT3 := native_T_degree_lower_no_a_three S p0 bn p q r qn p2 q2 r2 R T Tn norm cap
  change -spatialDegree T+4*(D.n3:ℤ)≤ spatialDegree k+3*l at hT3
  have kN : k≠0 := native_determinant_nonzero S p q r p2 q2 r2
  have kcap' := native_wronskian_quotient_cap S kN p2 q2 r2
  change spatialDegree k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at kcap'
  have kcap : spatialDegree k+ε+5≤2*t := by unfold t; omega
  have A := D.natDegree_gj_le 2
  have wf := D.hWF_lo
  change (D.gj 2).natDegree≤ D.W_F+1-5242875 at A
  change 5242875≤ D.W_F+1 at wf
  have acap : ((D.gj 2).natDegree:ℤ)≤ t := by unfold t; omega
  have dw := congrArg spatialDegree form
  rw [spatialDegree_div HN aN,spatialDegree_mul (pow_ne_zero _ mn) wn,spatialDegree_pow mn] at dw
  dsimp only [a,M] at dw
  rw [spatialDegree_algebraMap,spatialDegree_algebraMap,locator_degree] at dw
  have dU : spatialDegree U=2097152+4*spatialDegree T := by
    unfold U
    rw [spatialDegree_mul mn (pow_ne_zero _ Tn),spatialDegree_pow Tn]
    dsimp only [M]
    rw [spatialDegree_algebraMap,locator_degree]
    rfl
  have dominant (b : spatialDegree U≤ spatialDegree w) : False := by
    have hLower : ((D.gj 2).natDegree:ℤ)+8388608+4*spatialDegree T≤ spatialDegree H := by omega
    change 3*t+4*l<1048576+(D.n3:ℤ) at gate
    have v0 : 0≤(D.n3:ℤ) := by positivity
    have l0 : 0≤ l := by unfold l; positivity
    clear * - hT3 kcap h hLower acap gate v0 l0
    omega
  have Rn : R≠0 := by
    intro z
    apply dominant
    unfold w
    rw [z,zero_pow (by decide : (4:ℕ)≠0),zero_add]
  have same : 4*spatialDegree R=2097152+4*spatialDegree T := by
    by_contra h
    have p : spatialDegree (R^4)≠spatialDegree U := by
      rw [spatialDegree_pow Rn,dU]
      exact h
    rcases lt_or_gt_of_ne p with left|right
    · have d := (spatialDegree_add_of_lt (pow_ne_zero _ Rn) UN left).2
      apply dominant
      change spatialDegree U≤ spatialDegree (R^4+U)
      rw [d]
    · have d := (spatialDegree_add_of_lt UN (pow_ne_zero _ Rn) right).2
      apply dominant
      change spatialDegree U≤ spatialDegree (R^4+U)
      rw [add_comm,d]
      exact right.le
  refine ⟨Rn,?_⟩
  change 524288+4*(D.n3:ℤ)≤ spatialDegree R+spatialDegree k+3*l
  omega

theorem native_polar_degree_comparison {D : KerD45Data} (S : KerD45Syzygy D)
    (p q r : K[X]) (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R T : E) (Rn : R≠0) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4) :
    2*((D.gj 2).natDegree:ℤ)+4*spatialDegree R≤
      max (spatialDegree (nativeDeterminantValue p q r))
        (spatialDegree (planeMap q*nativeShiftedQuotient S q r)) := by
  let k := nativeDeterminantValue p q r
  let u := planeMap q*nativeShiftedQuotient S q r
  let a := planeMap (D.gj 2)
  let lam := planeMap (C (Ndom.coeff 1))
  let b := lam*a^2*R^4
  have h : u=k+b := native_shifted_main_polar_relation S p q r p2 q2 r2 R T norm
  have z : k+u=b := by rw [h,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  have ln : lam≠0 := nz _ (C_ne_zero.mpr locator_structure.2.1)
  have an : a≠0 := nz _ D.g2_ne_zero
  have nn : b≠0 := mul_ne_zero (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ Rn)
  have d := spatialDegree_add_le (z.symm ▸ nn)
  rw [z,spatialDegree_mul (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ Rn),
    spatialDegree_mul ln (pow_ne_zero _ an),spatialDegree_pow an,spatialDegree_pow Rn] at d
  dsimp only [a,lam] at d
  rw [spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C] at d
  simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_add,k,u] using d


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceGeneralRdegree6407

-- Source unit NativeAlphaSecondInfinity6407.lean
section UnitOfNativeAlphaSecondInfinity6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5800

local notation (priority := high) "X" => Polynomial.X

universe u
variable {F : Type u} [Field F] [CharP F 2]
local notation "EF" => FractionRing F[X]
local notation "ι" => algebraMap F[X] EF

private theorem mapped_nonzero (a : F[X]) (h : a≠0) : ι a≠0 :=
  fun z => h ((IsFractionRing.injective F[X] EF) (by simpa using z))

private theorem low_degree (c : F[X]) (hc : c.natDegree=0) :
    (X+c^2*X^2 : F[X]).natDegree=1 ∨ (X+c^2*X^2 : F[X]).natDegree=2 := by
  by_cases z : c=0
  · left
    simp [z,natDegree_X]
  · right
    have d : (c^2*(X:F[X])^2).natDegree=2 := by
      rw [natDegree_mul (pow_ne_zero _ z) (pow_ne_zero _ X_ne_zero),natDegree_pow,natDegree_pow,hc,natDegree_X]
    rw [natDegree_add_eq_right_of_natDegree_lt (by rw [d,natDegree_X]; decide),d]

private theorem low_nonzero (c : F[X]) (hc : c.natDegree=0) : (X+c^2*X^2 : F[X])≠0 := by
  intro z
  have h := low_degree c hc
  rw [z,natDegree_zero] at h
  omega

/-- Distinct residues of degrees modulo four preclude cancellation. -/
private theorem fourth_degree_separation (u v L : EF) (vn : v≠0) (Ln : L≠0)
    (ldeg : spatialDegree L=1 ∨ spatialDegree L=2) :
    u^4+L*v^4≠0 ∧
      4*spatialDegree v≤ spatialDegree (u^4+L*v^4) ∧
      (u=0 ∨ 4*spatialDegree u≤ spatialDegree (u^4+L*v^4)) := by
  have lv := mul_ne_zero Ln (pow_ne_zero 4 vn)
  have d : spatialDegree (L*v^4)=spatialDegree L+4*spatialDegree v := by
    rw [spatialDegree_mul Ln (pow_ne_zero 4 vn),spatialDegree_pow vn]
    omega
  by_cases h : u=0
  · rw [h,zero_pow (by decide),zero_add]
    rcases ldeg with h|h <;> exact ⟨lv,by omega,Or.inl rfl⟩
  have uu := pow_ne_zero 4 h
  have e : spatialDegree (u^4)=4*spatialDegree u := by rw [spatialDegree_pow h]; omega
  have unequal : spatialDegree (u^4)≠spatialDegree (L*v^4) := by
    rw [d,e]
    rcases ldeg with z|z <;> omega
  rcases lt_or_gt_of_ne unequal with small|large
  · obtain ⟨n,eq⟩ := spatialDegree_add_of_lt uu lv small
    exact ⟨n,by omega,Or.inr (by omega)⟩
  · obtain ⟨n,eq⟩ := spatialDegree_add_of_lt lv uu large
    rw [add_comm] at n eq
    exact ⟨n,by omega,Or.inr (by omega)⟩

theorem alphaY_degree_lower (c n d : F[X]) (hc : c.natDegree=0) (dn : d≠0) :
    4*max n.natDegree d.natDegree≤(alphaY c n d).natDegree := by
  have e := fourth_degree_separation (ι n) (ι d) (ι (X+c^2*X^2))
    (mapped_nonzero d dn) (mapped_nonzero _ (low_nonzero c hc)) (by
      rw [spatialDegree_algebraMap]
      rcases low_degree c hc with h|h <;> simp [h])
  have form : ι (alphaY c n d)=(ι n)^4+ι (X+c^2*X^2)*(ι d)^4 := by
    simp only [alphaY,map_add,map_mul,map_pow]
    ring
  have a := e.2.1
  have b := e.2.2
  rw [←form,spatialDegree_algebraMap,spatialDegree_algebraMap] at a
  have bd : (4*n.natDegree:ℤ)≤(alphaY c n d).natDegree := by
    rcases b with z|z
    · have nn : n=0 := (IsFractionRing.injective F[X] EF) (by simpa using z)
      rw [nn,natDegree_zero]
      positivity
    · rw [←form,spatialDegree_algebraMap,spatialDegree_algebraMap] at z
      exact z
  rcases le_total n.natDegree d.natDegree with h|h
  · rw [max_eq_right h]
    exact_mod_cast a
  · rw [max_eq_left h]
    exact_mod_cast bd

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom

namespace NativeAlphaData

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

theorem second_layer_degree_eq (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) :
    spatialDegree A.layer.next=2*spatialDegree B.next+(alphaY (C A.eta) B.num B.den).natDegree := by
  have nn := mapped_nonzero _ (alphaY_separable (c:=C A.eta) B.coprime).ne_zero
  have eq := congrArg spatialDegree B.factor
  rw [spatialDegree_mul (pow_ne_zero 2 B.next_ne) nn,spatialDegree_pow B.next_ne,
    spatialDegree_algebraMap] at eq
  omega

theorem second_layer_degree_lower (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) :
    4*(max B.num.natDegree B.den.natDegree:ℤ)+2*spatialDegree B.next≤
      spatialDegree A.layer.next := by
  have b := alphaY_degree_lower (C A.eta) B.num B.den (natDegree_C _) B.den_ne
  have b' : 4*(max B.num.natDegree B.den.natDegree:ℤ)≤(alphaY (C A.eta) B.num B.den).natDegree := by
    exact_mod_cast b
  have eq := A.second_layer_degree_eq B
  omega

noncomputable def bound4 (D : KerD45Data) (s : KerD45Syzygy D) : ℤ :=
  let t := (D.W_F:ℤ)-5242874
  let a := ((D.gj 2).natDegree:ℤ)
  let h := ((D.gj 1).natDegree:ℤ)-2097152
  let e := max 0 (spatialDegree (planeValue s)-wY)
  max (t-a-4) (max (4*e-4) (h-a+2*e-2))

private theorem quartic_split_degree (A : NativeAlphaData s p q R T) (Tn : T≠0) :
    let V := R^4+planeMap Ndom*T^4
    V≠0 ∧ 4*spatialDegree T≤ spatialDegree V ∧
      (R+planeMap A.nu*T=0 ∨ 4*spatialDegree (R+planeMap A.nu*T)≤ spatialDegree V) := by
  let m := planeMap Ndom
  let u := R+planeMap A.nu*T
  let L := (X+(C A.eta)^2*X^2 : K[X])
  let γ := planeMap (C A.gamma)
  let V := R^4+m*T^4
  have gn : γ≠0 := mapped_nonzero _ (C_ne_zero.mpr A.gamma_ne)
  have Ln : planeMap L≠0 := mapped_nonzero _ (low_nonzero (C A.eta) (natDegree_C _))
  have ld : spatialDegree (γ^4*planeMap L)=1 ∨ spatialDegree (γ^4*planeMap L)=2 := by
    rw [spatialDegree_mul (pow_ne_zero _ gn) Ln,spatialDegree_pow gn]
    dsimp only [γ]
    rw [spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,mul_zero,zero_add,spatialDegree_algebraMap]
    rcases low_degree (C A.eta) (natDegree_C _) with h|h
    · left; change (L.natDegree:ℤ)=1; exact_mod_cast h
    · right; change (L.natDegree:ℤ)=2; exact_mod_cast h
  have split : V=u^4+(γ^4*planeMap L)*T^4 := by
    have pre : Ndom=A.nu^4+(C A.gamma)^4*L := A.loc
    have eq : m=(planeMap A.nu)^4+γ^4*planeMap L := by
      change planeMap Ndom=_
      exact (congrArg planeMap pre).trans (by simp only [map_add,map_pow,map_mul,γ])
    unfold V u
    have four (x y : E) : (x+y)^4=x^4+y^4 := by
      simp only [show 4=2*2 by decide,pow_mul,add_pow_char _ _ 2]
    rw [four,mul_pow,eq]
    ring
  have sep := fourth_degree_separation u T (γ^4*planeMap L) Tn (mul_ne_zero (pow_ne_zero _ gn) Ln) ld
  rw [←split] at sep
  exact sep

private theorem quartic_spatial_cap (V : E) (Vn : V≠0)
    (factored : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*V) :
    spatialDegree V≤ bound4 D s-2097152 := by
  let a := planeMap (D.gj 2)
  let b := planeMap (D.gj 1)
  let c := planeMap (D.gj 0)
  let v := planeValue s
  let m := planeMap Ndom
  have An : a≠0 := mapped_nonzero _ D.g2_ne_zero
  have Mn : m≠0 := mapped_nonzero _ (fun z => by have h := locator_degree; rw [z,natDegree_zero] at h; omega)
  have form : a*v^4+b*v^2+c=a*(m^3*V) := by
    have e : (D.f1.map planeMap).eval (planeValue s)=a*v^4+b*v^2+c := by
      rw [(mapped_native_contact_forms s).1]
      simp only [quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,a,b,c,v]
    rw [e] at factored
    exact ((div_eq_iff An).1 factored).trans (mul_comm _ _)
  have non : a*(m^3*V)≠0 := mul_ne_zero An (mul_ne_zero (pow_ne_zero 3 Mn) Vn)
  have dn : a*v^4+b*v^2+c≠0 := fun zero => non (form.symm.trans zero)
  let t : ℤ := (D.W_F:ℤ)-5242874
  let ad : ℤ := (D.gj 2).natDegree
  let h : ℤ := ((D.gj 1).natDegree:ℤ)-2097152
  let e := max 0 (spatialDegree v-wY)
  have capv : spatialDegree v≤1048575+e := by
    have w := le_max_right 0 (spatialDegree v-wY)
    change spatialDegree v-1048575≤ e at w
    omega
  have pa : a*v^4=0 ∨ spatialDegree (a*v^4)≤ ad+4194300+4*e := by
    by_cases z : v=0
    · exact Or.inl (by rw [z,zero_pow (by decide),mul_zero])
    right
    rw [spatialDegree_mul An (pow_ne_zero _ z),spatialDegree_pow z]
    change spatialDegree (planeMap (D.gj 2))+_≤_
    rw [spatialDegree_algebraMap]
    omega
  have pb : b*v^2=0 ∨ spatialDegree (b*v^2)≤4194302+h+2*e := by
    by_cases z : v=0
    · exact Or.inl (by rw [z,zero_pow (by decide),mul_zero])
    by_cases z' : b=0
    · exact Or.inl (by rw [z',zero_mul])
    right
    rw [spatialDegree_mul z' (pow_ne_zero _ z),spatialDegree_pow z]
    change spatialDegree (planeMap (D.gj 1))+_≤_
    rw [spatialDegree_algebraMap]
    unfold h
    omega
  have pc : c=0 ∨ spatialDegree c≤4194300+t := by
    right
    change spatialDegree (planeMap (D.gj 0))≤_
    rw [spatialDegree_algebraMap]
    have cap := D.natDegree_gj_le 0
    have lo := D.hWF_lo
    change (D.gj 0).natDegree≤ D.W_F+1-1048575 at cap
    change 5242875≤ D.W_F+1 at lo
    unfold t
    omega
  have upper := three_term_degree pa pb pc dn
  rw [form,spatialDegree_mul An (mul_ne_zero (pow_ne_zero _ Mn) Vn),
    spatialDegree_mul (pow_ne_zero _ Mn) Vn,spatialDegree_pow Mn] at upper
  change spatialDegree (planeMap (D.gj 2))+(3*spatialDegree (planeMap Ndom)+spatialDegree V)≤_ at upper
  rw [spatialDegree_algebraMap,spatialDegree_algebraMap,locator_degree] at upper
  change ad+(3*2097152+spatialDegree V)≤_ at upper
  unfold bound4
  change spatialDegree V≤ max (t-ad-4) (max (4*e-4) (h-ad+2*e-2))-2097152
  rcases le_max_iff.mp upper with ab|c
  · rcases le_max_iff.mp ab with a|b
    · have q := le_max_left (4*e-4) (h-ad+2*e-2)
      have q' := le_max_right (t-ad-4) (max (4*e-4) (h-ad+2*e-2))
      omega
    · have q := le_max_right (4*e-4) (h-ad+2*e-2)
      have q' := le_max_right (t-ad-4) (max (4*e-4) (h-ad+2*e-2))
      omega
  · have q := le_max_left (t-ad-4) (max (4*e-4) (h-ad+2*e-2))
    omega

theorem quartic_infinity (A : NativeAlphaData s p q R T) (Tn : T≠0)
    (normal : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4) :
    4*spatialDegree T≤ bound4 D s-2097152 ∧
      (R+planeMap A.nu*T=0 ∨ 4*spatialDegree (R+planeMap A.nu*T)≤ bound4 D s-2097152) := by
  let V := R^4+planeMap Ndom*T^4
  obtain ⟨vn,tc,uc⟩ := A.quartic_split_degree Tn
  have factored : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=(planeMap Ndom)^3*V := by
    rw [normal]
    unfold V
    ring
  have vc := quartic_spatial_cap V vn factored
  exact ⟨tc.trans vc,uc.imp_right (fun b => b.trans vc)⟩

theorem second_phi_infinity (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (Tn : T≠0) (phi : A.secondPhi B≠0)
    (normal : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4) :
    2097152-bound4 D s-4*(max B.num.natDegree B.den.natDegree:ℤ)≤
      -4*spatialDegree (A.secondPhi B) := by
  let u := R+planeMap A.nu*T
  let d := planeMap B.den
  let n := planeMap B.num
  let g := planeMap (C A.gamma)
  let dz : ℤ := max B.num.natDegree B.den.natDegree
  have pair := A.quartic_infinity Tn normal
  have eq : A.secondPhi B=d*u+g*n*T := by
    unfold secondPhi secondG alphaG
    rw [map_add,map_mul,map_mul]
    unfold d u g n
    ring
  have first (hn : d*u≠0) : 4*spatialDegree (d*u)≤ bound4 D s-2097152+4*dz := by
    have un := right_ne_zero_of_mul hn
    rw [spatialDegree_mul (left_ne_zero_of_mul hn) un]
    change 4*(spatialDegree (planeMap B.den)+spatialDegree u)≤_
    rw [spatialDegree_algebraMap]
    have b := pair.2.resolve_left un
    change 4*spatialDegree u≤ bound4 D s-2097152 at b
    have m : (B.den.natDegree:ℤ)≤ dz := le_max_right _ _
    omega
  have second (hn : g*n*T≠0) : 4*spatialDegree (g*n*T)≤ bound4 D s-2097152+4*dz := by
    have gn' := left_ne_zero_of_mul hn
    rw [spatialDegree_mul gn' Tn,spatialDegree_mul (left_ne_zero_of_mul gn') (right_ne_zero_of_mul gn')]
    change 4*(spatialDegree (planeMap (C A.gamma))+spatialDegree (planeMap B.num)+spatialDegree T)≤_
    rw [spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
    have m : (B.num.natDegree:ℤ)≤ dz := le_max_left _ _
    have b := pair.1
    omega
  have nn : d*u+g*n*T≠0 := eq ▸ phi
  have b : 4*spatialDegree (d*u+g*n*T)≤ bound4 D s-2097152+4*dz := by
    by_cases l : d*u=0
    · rw [l,zero_add]
      exact second (fun r => nn (by rw [l,r,zero_add]))
    by_cases r : g*n*T=0
    · rw [r,add_zero]
      exact first l
    rcases le_max_iff.mp (spatialDegree_add_le nn) with z|z
    · have t := first l
      omega
    · have t := second r
      omega
  rw [←eq] at b
  omega

end NativeAlphaData

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativeAlphaSecondInfinity6407
