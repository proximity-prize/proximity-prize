import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPoleDegree6407
import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareLow6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data
open B6407TerminalResultant B6407ExteriorNative B6407NativeLabelAssembly B6402HardFactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6900

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem Mn : planeMap Ndom≠0 := nz _ (fun z => by
  have h := locator_degree
  rw [z,natDegree_zero] at h
  omega)

private theorem differentiated_degree_contradiction (t l a φ d k ε r b v : ℤ)
    (strict : 3*t+4*l<1048576+v) (finite : 1048576+v+φ≤b+d+4*l)
    (acap : a≤t) (φcap : φ≤t) (dcap : d≤t+φ) (kcap : k+ε+5≤2*t) (ε0 : 0≤ε)
    (degree : b≤φ+t-4 ∨ b≤2*φ+2*ε-2)
    (polar : b≤k ∨ (b≤2*a+4*r ∧ 2*r+d≤k-1)) : False := by
  rcases polar with kB | ⟨pB,rB⟩
  · omega
  rcases degree with e|e
  · omega
  · omega

theorem native_shifted_degree_max {D : KerD45Data} (S : KerD45Syzygy D)
    (q r : K[X]) (qn : q≠0) (un : nativeShiftedQuotient S q r≠0)
    (degq : (q.natDegree:ℤ)=1048576+spatialDegree (rationalOdd (nativeBetaCoefficient D)))
    (capr : (r.natDegree:ℤ)≤(D.W_F:ℤ)-5242874+3*wY-1) :
    let φ := spatialDegree (rationalOdd (nativeBetaCoefficient D))
    let t := (D.W_F:ℤ)-5242874
    let ε := max 0 (spatialDegree (planeValue S)-wY)
    let E₀ := spatialDegree (planeMap q*nativeShiftedQuotient S q r)
    E₀≤φ+t-4 ∨ E₀≤2*φ+2*ε-2 := by
  let v := planeValue S
  let p := planeMap r+planeMap q*v^2
  have pn : p≠0 := fun z => un (by change p/(planeMap Ndom)^2=0; rw [z,zero_div])
  have de : spatialDegree (planeMap q*nativeShiftedQuotient S q r)=
      (q.natDegree:ℤ)+spatialDegree p-4194304 := by
    rw [spatialDegree_mul (nz _ qn) un,spatialDegree_algebraMap]
    change (q.natDegree:ℤ)+spatialDegree (p/(planeMap Ndom)^2)=_
    rw [spatialDegree_div pn (pow_ne_zero _ Mn),spatialDegree_pow Mn,spatialDegree_algebraMap,locator_degree]
    norm_num
    ring
  dsimp only
  rw [de]
  have nn : (wY:ℤ)=1048575 := by decide
  have hp : spatialDegree p≤r.natDegree ∨
      spatialDegree p≤q.natDegree+2*spatialDegree v := by
    by_cases vn : v=0
    · left
      unfold p
      rw [vn,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero,spatialDegree_algebraMap]
    · have h := spatialDegree_add_le pn
      change spatialDegree p≤max (spatialDegree (planeMap r)) (spatialDegree (planeMap q*v^2)) at h
      rw [spatialDegree_algebraMap,spatialDegree_mul (nz _ qn) (pow_ne_zero _ vn),
        spatialDegree_algebraMap,spatialDegree_pow vn] at h
      exact le_max_iff.mp h
  rcases hp with first|second
  · left; omega
  · right
    have h := le_max_right (0:ℤ) (spatialDegree v-wY)
    change (q.natDegree:ℤ)+spatialDegree p-4194304≤
      2*spatialDegree (rationalOdd (nativeBetaCoefficient D))+
        2*max 0 (spatialDegree v-wY)-2
    linarith only [second,h,degq,nn]

theorem native_r_wronskian_degree_cap {D : KerD45Data} (S : KerD45Syzygy D)
    (r : K[X]) (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    (r.natDegree:ℤ)≤(D.W_F:ℤ)-5242874+3*wY-1 := by
  have w : (wY:ℤ)=1048575 := by decide
  have ht := D.hWF_lo
  change 5242875≤D.W_F+1 at ht
  by_cases rz : r=0
  · rw [rz,natDegree_zero,Nat.cast_zero]
    omega
  have h := native_wronskian_cap_with_excess S 1 0 r rz r2
  change 2*(r.natDegree:ℤ)+max 0 (spatialDegree (planeValue S)-wY)≤
    2*(D.W_F:ℤ)+1-2*(1:ℤ)*wY-2*(0:ℤ)*wY-2*wY at h
  have e := le_max_left (0:ℤ) (spatialDegree (planeValue S)-wY)
  omega

/-- The native derivative gate eliminates every genuine nonzero-P₀
specialization for which the differentiated product is nonzero. -/
theorem native_differentiated_branch_excluded {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0≠0) (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R T : E) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3) (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<457000)
    (gate : 3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576+(D.n3:ℤ))
    (ds : nativeDifferentiatedProduct D q≠0) : False := by
  let t : ℤ := (D.W_F:ℤ)-5242874
  let l : ℤ := (D.n0+D.n1:ℕ)
  let a : ℤ := (D.gj 2).natDegree
  let ε := max 0 (spatialDegree (planeValue S)-wY)
  let φ := spatialDegree (rationalOdd (nativeBetaCoefficient D))
  let d := spatialDegree (nativeDifferentiatedProduct D q)
  let k := nativeDeterminantValue p q r
  let U := nativeShiftedQuotient S q r
  let E₀ := planeMap q*U
  have On : rationalOdd (nativeBetaCoefficient D)≠0 :=
    fun z => ds (by unfold nativeDifferentiatedProduct; rw [z,mul_zero,general_derivative_zero])
  have qdeg := native_nonsquare_q_degree bn q qn q2 width On
  have kN : k≠0 := native_determinant_nonzero S p q r p2 q2 r2
  have uN : U≠0 := native_shifted_quotient_nonzero S p0 q r q2 r2
  have EN : E₀≠0 := mul_ne_zero (nz _ qn) uN
  have Efinite : 1048576+(D.n3:ℤ)+φ≤spatialDegree E₀+d+4*l :=
    native_differentiated_pole_degree S p0 bn p q r qn p2 q2 r2 R T norm ds cap width
  have dcap : d≤t+φ := native_differentiated_degree_upper bn q q2 ds
  have A := D.natDegree_gj_le 2
  change (D.gj 2).natDegree≤D.W_F+1-5242875 at A
  have wf := D.hWF_lo
  change 5242875≤D.W_F+1 at wf
  have acap : a≤t := by unfold a t; omega
  have t0 : 0≤t := by unfold t; omega
  have fdeg := native_beta_coefficient_degree bn
  have df : rationalDerivative (nativeBetaCoefficient D)=(rationalOdd (nativeBetaCoefficient D))^2 := rfl
  have hΦ := rational_derivative_spatial_degree_le _ (df.symm ▸ pow_ne_zero 2 On)
  rw [df,spatialDegree_pow On] at hΦ
  change 2*φ≤spatialDegree (nativeBetaCoefficient D)-1 at hΦ
  change spatialDegree (nativeBetaCoefficient D)≤2*t-2 at fdeg
  have phicap : φ≤t := by omega
  have kcap : spatialDegree k+ε+5≤2*t := by
    have h := native_wronskian_quotient_cap S kN p2 q2 r2
    change spatialDegree k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at h
    unfold t
    omega
  have rcap : (r.natDegree:ℤ)≤t+3*wY-1 := by
    have wg : (wY:ℤ)=1048575 := by decide
    by_cases rz : r=0
    · rw [rz,natDegree_zero,Nat.cast_zero]
      omega
    have h := native_wronskian_cap_with_excess S 1 0 r rz r2
    change 2*(r.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-2*(1:ℤ)*wY-2*(0:ℤ)*wY-2*wY at h
    have e : 0≤ε := le_max_left _ _
    unfold t
    omega
  have Emax : spatialDegree E₀≤φ+t-4 ∨ spatialDegree E₀≤2*φ+2*ε-2 :=
    native_shifted_degree_max S q r qn uN qdeg rcap
  have relation : E₀=k+planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4 :=
    native_shifted_main_polar_relation S p q r p2 q2 r2 R T norm
  have polar : spatialDegree E₀≤spatialDegree k ∨
      (spatialDegree E₀≤2*a+4*spatialDegree R ∧ 2*spatialDegree R+d≤spatialDegree k-1) := by
    by_cases Rn : R=0
    · left
      rw [relation,Rn,zero_pow (by decide : (4:ℕ)≠0),mul_zero,add_zero]
    · let lam := planeMap (C (Ndom.coeff 1))
      have ln : lam≠0 := nz _ (C_ne_zero.mpr locator_structure.2.1)
      have an : planeMap (D.gj 2)≠0 := nz _ D.g2_ne_zero
      have b := spatialDegree_add_le (relation ▸ EN)
      rw [←relation,spatialDegree_mul (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ Rn)] at b
      rw [spatialDegree_mul ln (pow_ne_zero _ an),spatialDegree_pow an,spatialDegree_pow Rn,
        spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add] at b
      have B := le_max_iff.mp b
      rcases B with h|h
      · exact Or.inl h
      · right
        refine ⟨?_,native_differentiated_polar_cap S p q r p2 q2 r2 R T norm ds Rn⟩
        exact h
  exact differentiated_degree_contradiction t l a φ d (spatialDegree k) ε (spatialDegree R)
    (spatialDegree E₀) (D.n3:ℤ) gate Efinite acap phicap dcap kcap (le_max_left _ _) Emax polar


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
