import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionBudgets6407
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
  change 5242875≤D.W_F+1 at wf
  have w : (wY:ℤ)=1048575 := by decide
  have A := D.natDegree_gj_le 2
  have B := D.natDegree_gj_le 1
  have C := D.natDegree_gj_le 0
  change (D.gj 2).natDegree≤D.W_F+1-5242875 at A
  change (D.gj 1).natDegree≤D.W_F+1-3145725 at B
  change (D.gj 0).natDegree≤D.W_F+1-1048575 at C
  have va : spatialDegree v≤(wY:ℤ)+ε := by
    have e := le_max_right (0:ℤ) (spatialDegree v-wY)
    unfold ε
    omega
  have ep : 0≤ε := le_max_left _ _
  have p₁ : a*v^4=0 ∨ spatialDegree (a*v^4)≤t+4*wY+4*ε := by
    by_cases z : v=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (4:ℕ)≠0),mul_zero])
    right
    rw [spatialDegree_mul (nz _ D.g2_ne_zero) (pow_ne_zero _ z),spatialDegree_pow z]
    rw [spatialDegree_algebraMap]
    unfold t
    omega
  have p₂ : b*v^2=0 ∨ spatialDegree (b*v^2)≤t+4*wY+4*ε := by
    by_cases z : v=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
    by_cases b0 : D.gj 1=0
    · exact Or.inl (by dsimp only [b]; rw [b0,map_zero,zero_mul])
    right
    rw [spatialDegree_mul (nz _ b0) (pow_ne_zero _ z),spatialDegree_pow z]
    rw [spatialDegree_algebraMap]
    unfold t
    omega
  have p₃ : c=0 ∨ spatialDegree c≤t+4*wY+4*ε := by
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
    (gate : 3*t+4*l<1048576) (l0 : 0≤l) (acap : a≤t)
    (tPole : -2*T≤2*k+a+6*l)
    (kCap : k+ε+5≤2*t)
    (hCap : H≤t+4194300+4*ε)
    (hLower : a+8388608+4*T≤H) : False := by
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
  change spatialDegree H≤t+4194300+4*ε at h
  have hT : -2*spatialDegree T≤2*spatialDegree k+((D.gj 2).natDegree:ℤ)+6*l :=
    native_T_degree_lower S p0 bn p q r qn p2 q2 r2 R T Tn norm cap
  have kN : k≠0 := native_determinant_nonzero S p q r p2 q2 r2
  have kcap' := native_wronskian_quotient_cap S kN p2 q2 r2
  change spatialDegree k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at kcap'
  have kcap : spatialDegree k+ε+5≤2*t := by unfold t; omega
  have A := D.natDegree_gj_le 2
  have wf := D.hWF_lo
  change (D.gj 2).natDegree≤D.W_F+1-5242875 at A
  change 5242875≤D.W_F+1 at wf
  have acap : ((D.gj 2).natDegree:ℤ)≤t := by unfold t; omega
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
  have dominant (b : spatialDegree U≤spatialDegree w) : False := by
    have hLower : ((D.gj 2).natDegree:ℤ)+8388608+4*spatialDegree T≤spatialDegree H := by omega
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
      change spatialDegree U≤spatialDegree (R^4+U)
      rw [d]
    · have d := (spatialDegree_add_of_lt UN (pow_ne_zero _ Rn) right).2
      apply dominant
      change spatialDegree U≤spatialDegree (R^4+U)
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
  change spatialDegree H≤t+4194300+4*ε at h
  have hT := native_T_degree_lower S p0 bn p q r qn p2 q2 r2 R T Tn norm cap
  have hT3 := native_T_degree_lower_tight S p0 bn p q r qn p2 q2 r2 R T Tn norm cap
  change -3*spatialDegree T≤3*spatialDegree k+((D.gj 2).natDegree:ℤ)+9*l at hT3
  have kN : k≠0 := native_determinant_nonzero S p q r p2 q2 r2
  have kcap' := native_wronskian_quotient_cap S kN p2 q2 r2
  change spatialDegree k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at kcap'
  have kcap : spatialDegree k+ε+5≤2*t := by unfold t; omega
  have A := D.natDegree_gj_le 2
  have wf := D.hWF_lo
  change (D.gj 2).natDegree≤D.W_F+1-5242875 at A
  change 5242875≤D.W_F+1 at wf
  have acap : ((D.gj 2).natDegree:ℤ)≤t := by unfold t; omega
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
  have dominant (b : spatialDegree U≤spatialDegree w) : False := by
    have hLower : ((D.gj 2).natDegree:ℤ)+8388608+4*spatialDegree T≤spatialDegree H := by omega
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
      change spatialDegree U≤spatialDegree (R^4+U)
      rw [d]
    · have d := (spatialDegree_add_of_lt UN (pow_ne_zero _ Rn) right).2
      apply dominant
      change spatialDegree U≤spatialDegree (R^4+U)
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
    524288≤spatialDegree R+spatialDegree (nativeDeterminantValue p q r)+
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
  change spatialDegree H≤t+4194300+4*ε at h
  have hT := native_T_degree_lower S p0 bn p q r qn p2 q2 r2 R T Tn norm cap
  have hT1 := native_T_degree_lower_no_a S p0 bn p q r qn p2 q2 r2 R T Tn norm cap
  change -spatialDegree T≤spatialDegree k+3*l at hT1
  have kN : k≠0 := native_determinant_nonzero S p q r p2 q2 r2
  have kcap' := native_wronskian_quotient_cap S kN p2 q2 r2
  change spatialDegree k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at kcap'
  have kcap : spatialDegree k+ε+5≤2*t := by unfold t; omega
  have A := D.natDegree_gj_le 2
  have wf := D.hWF_lo
  change (D.gj 2).natDegree≤D.W_F+1-5242875 at A
  change 5242875≤D.W_F+1 at wf
  have acap : ((D.gj 2).natDegree:ℤ)≤t := by unfold t; omega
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
  have dominant (b : spatialDegree U≤spatialDegree w) : False := by
    have hLower : ((D.gj 2).natDegree:ℤ)+8388608+4*spatialDegree T≤spatialDegree H := by omega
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
      change spatialDegree U≤spatialDegree (R^4+U)
      rw [d]
    · have d := (spatialDegree_add_of_lt UN (pow_ne_zero _ Rn) right).2
      apply dominant
      change spatialDegree U≤spatialDegree (R^4+U)
      rw [add_comm,d]
      exact right.le
  refine ⟨Rn,?_⟩
  change 524288≤spatialDegree R+spatialDegree k+3*l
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
    524288+4*(D.n3:ℤ)≤spatialDegree R+spatialDegree (nativeDeterminantValue p q r)+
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
  change spatialDegree H≤t+4194300+4*ε at h
  have hT := native_T_degree_lower S p0 bn p q r qn p2 q2 r2 R T Tn norm cap
  have hT3 := native_T_degree_lower_no_a_three S p0 bn p q r qn p2 q2 r2 R T Tn norm cap
  change -spatialDegree T+4*(D.n3:ℤ)≤spatialDegree k+3*l at hT3
  have kN : k≠0 := native_determinant_nonzero S p q r p2 q2 r2
  have kcap' := native_wronskian_quotient_cap S kN p2 q2 r2
  change spatialDegree k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at kcap'
  have kcap : spatialDegree k+ε+5≤2*t := by unfold t; omega
  have A := D.natDegree_gj_le 2
  have wf := D.hWF_lo
  change (D.gj 2).natDegree≤D.W_F+1-5242875 at A
  change 5242875≤D.W_F+1 at wf
  have acap : ((D.gj 2).natDegree:ℤ)≤t := by unfold t; omega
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
  have dominant (b : spatialDegree U≤spatialDegree w) : False := by
    have hLower : ((D.gj 2).natDegree:ℤ)+8388608+4*spatialDegree T≤spatialDegree H := by omega
    change 3*t+4*l<1048576+(D.n3:ℤ) at gate
    have v0 : 0≤(D.n3:ℤ) := by positivity
    have l0 : 0≤l := by unfold l; positivity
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
      change spatialDegree U≤spatialDegree (R^4+U)
      rw [d]
    · have d := (spatialDegree_add_of_lt UN (pow_ne_zero _ Rn) right).2
      apply dominant
      change spatialDegree U≤spatialDegree (R^4+U)
      rw [add_comm,d]
      exact right.le
  refine ⟨Rn,?_⟩
  change 524288+4*(D.n3:ℤ)≤spatialDegree R+spatialDegree k+3*l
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
