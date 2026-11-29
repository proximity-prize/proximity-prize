import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPolarMass6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelNonzeroBoundRows
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 7300

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom

private theorem nz (a : K[X]) (an : a≠0) : planeMap a≠0 :=
  fun z => an ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem mn₀ : Ndom≠0 := fun z => by
  have d := locator_degree
  rw [z,natDegree_zero] at d
  omega

private theorem mn : planeMap Ndom≠0 := nz _ mn₀

private theorem pure_polar_arithmetic (t l a φ ρ k Δ : ℤ)
    (strict : 3*t+4*l<1048576) (l0 : 0≤l) (aCap : a≤t)
    (φMin : -l≤φ) (kMin : -2*l≤k) (Jmin : -Δ≤a+2*ρ)
    (mass : 2*Δ≤k+4*l) (res : a+4*ρ+4*k+2097152≤9*t-24)
    (degree : 1048576+2*φ+2*ρ≤k ∨ 1048576+2*φ+2*ρ≤2*a+4*ρ) : False := by
  rcases degree with h|h <;> omega

theorem native_odd_degree_lower {D : KerD45Data}
    (On : rationalOdd (nativeBetaCoefficient D)≠0) :
    -((D.n0+D.n1:ℕ):ℤ)≤spatialDegree (rationalOdd (nativeBetaCoefficient D)) := by
  let a := D.gj 2
  let b := D.gj 1
  let O := rationalOdd (nativeBetaCoefficient D)
  let H := (nativeHighSites D).map BinaryIRSProfile.domain
  have roots (x : K) (hx : x∈H) : (a*b).eval x=0 := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    unfold b
    rw [eval_mul,native_middle_root_of_high_site i (Finset.mem_filter.mp hi).2,mul_zero]
  have rootsM (x : K) (hx : x∈H) : Ndom.eval x=0 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact locator_root i
  have e := degree_of_quotient_derivative_square_root (a*b) Ndom mn₀ O On rfl H roots rootsM
  simp only [H,Finset.card_map,nativeHighSites_card,locator_degree] at e
  have part := D.n_sum_eq_N
  change D.n0+D.n1+D.n2+D.n3=2097152 at part
  change ((D.n2+D.n3:ℕ):ℤ)≤2097152+spatialDegree O at e
  change -((D.n0+D.n1:ℕ):ℤ)≤spatialDegree O
  omega

theorem native_determinant_degree_lower {D : KerD45Data} (S : KerD45Syzygy D)
    (p q r : K[X]) (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    -2*((D.n0+D.n1:ℕ):ℤ)≤spatialDegree (nativeDeterminantValue p q r) := by
  have h := BetaKernel.Table.NonzeroFields.determinant_degree S p q r p2 q2 r2
  change (S.Q2.natDegree:ℤ)=spatialDegree (nativeDeterminantValue p q r)+4194304-2*S.p.natDegree at h
  have p := D.n_sum_eq_N
  change D.n0+D.n1+D.n2+D.n3=2097152 at p
  have g := S.Q2_U_bound
  have s₂ := S.U_counts_ineqs.2.1
  have s₃ := S.U_counts_ineqs.2.2.1
  omega

/-- The nonsquare, nonzero-P₀ branch cannot have a pure M³ plane value.
The true resultant degree and the summed native polar mass suffice. -/
theorem native_nonsquare_Tzero_excluded {D : KerD45Data} (S : KerD45Syzygy D)
    (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R : E) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4)
    (O_ne : rationalOdd (nativeBetaCoefficient D)≠0)
    (cap : ∀ i,D.k i≤3) (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (gate : 3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576) : False := by
  let a := planeMap (D.gj 2)
  let M := planeMap Ndom
  let Q := planeMap q
  let k := nativeDeterminantValue p q r
  let O := rationalOdd (nativeBetaCoefficient D)
  let H := (D.f1.map planeMap).eval (planeValue S)
  let u := nativeShiftedQuotient S q r
  let J := nativePolarQuotient S p q
  let Δ : ℤ := nativePolarDenDegree S p q
  let t : ℤ := (D.W_F:ℤ)-5242874
  let l : ℤ := (D.n0+D.n1:ℕ)
  have aN : a≠0 := nz _ D.g2_ne_zero
  have Qn : Q≠0 := nz _ qn
  have kN : k≠0 := native_determinant_nonzero S p q r p2 q2 r2
  have Hform : H=a*(M^3*R^4) := ((div_eq_iff aN).mp norm).trans (mul_comm _ _)
  have det : (planeMap p)^2+Q*planeMap r=M^2*k := by
    unfold M k nativeDeterminantValue
    rw [mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ mn)]
  have res := mapped_native_resultant S (planeMap p) Q (planeMap r) M k
    (by rw [←map_pow,p2]) (by unfold Q; rw [←map_pow,q2]) (by rw [←map_pow,r2]) det
  change planeMap D.ResY=H*M^8*k^4 at res
  have Rn : R≠0 := fun z => nz _ D.ResY_ne_zero (by
    simp only [res,Hform,z,zero_pow (by decide : (4:ℕ)≠0),mul_zero,zero_mul])
  have result : planeMap D.ResY=a*M^11*R^4*k^4 := by rw [res,Hform]; ring
  have dRes := congrArg spatialDegree result
  rw [spatialDegree_algebraMap,
    spatialDegree_mul (mul_ne_zero (mul_ne_zero aN (pow_ne_zero _ mn)) (pow_ne_zero _ Rn)) (pow_ne_zero _ kN),
    spatialDegree_mul (mul_ne_zero aN (pow_ne_zero _ mn)) (pow_ne_zero _ Rn),
    spatialDegree_mul aN (pow_ne_zero _ mn),spatialDegree_pow mn,spatialDegree_pow Rn,spatialDegree_pow kN] at dRes
  change (D.ResY.natDegree:ℤ)=spatialDegree (planeMap (D.gj 2))+11*spatialDegree (planeMap Ndom)+
    4*spatialDegree R+4*spatialDegree k at dRes
  rw [spatialDegree_algebraMap,spatialDegree_algebraMap,locator_degree] at dRes
  have rp := D.natDegree_ResY_le
  have wf := D.hWF_lo
  change 5242875≤D.W_F+1 at wf
  change D.ResY.natDegree≤9*D.W_F-26214375+5 at rp
  have resCap : ((D.gj 2).natDegree:ℤ)+4*spatialDegree R+4*spatialDegree k+2097152≤9*t-24 := by
    unfold t
    omega
  have aB := D.natDegree_gj_le 2
  change (D.gj 2).natDegree≤D.W_F+1-5242875 at aB
  have aCap : ((D.gj 2).natDegree:ℤ)≤t := by unfold t; omega
  have norm0 : H/a=M^3*R^4+M^4*(0:E)^4 := by
    change (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=_
    rw [norm,zero_pow (by decide : (4:ℕ)≠0),mul_zero,add_zero]
  obtain ⟨γ,g4,gl⟩ := native_normalized_plane_fourth S p q p2 q2 R 0 norm0
  let g := planeMap (C γ)
  have gn : g≠0 := nz _ (C_ne_zero.mpr (fun z => locator_structure.2.1
    (by rw [←g4,z,zero_pow (by decide : (4:ℕ)≠0)])))
  have gl' : J=a*(g*R)^2 := by
    unfold J nativePolarQuotient
    change (Q*planeValue S+planeMap p)/M=_
    rw [show Q*planeValue S+planeMap p=M*a*(g*R)^2 from gl]
    rw [mul_assoc M a,mul_comm M, mul_div_cancel_right₀ _ mn]
  have Jn : J≠0 := gl'.symm ▸ mul_ne_zero aN (pow_ne_zero _ (mul_ne_zero gn Rn))
  have degJ : spatialDegree J=((D.gj 2).natDegree:ℤ)+2*spatialDegree R := by
    rw [gl',spatialDegree_mul aN (pow_ne_zero _ (mul_ne_zero gn Rn)),spatialDegree_pow (mul_ne_zero gn Rn),
      spatialDegree_mul gn Rn]
    dsimp only [a,g]
    rw [spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
    norm_num
  have Jlower : -Δ≤((D.gj 2).natDegree:ℤ)+2*spatialDegree R := by
    rw [←degJ,←spatialDegree_extend jK J Jn]
    change -((ratModel (ext J)).denom.natDegree:ℤ)≤
      ((ratModel (ext J)).num.natDegree:ℤ)-(ratModel (ext J)).denom.natDegree
    have n : 0≤((ratModel (ext J)).num.natDegree:ℤ) := by positivity
    omega
  have mass : 2*Δ≤spatialDegree k+4*l := native_polar_mass_signed_degree S p q r bn qn p2 q2 r2 cap
  have kMin : -2*l≤spatialDegree k := native_determinant_degree_lower S p q r p2 q2 r2
  have φMin : -l≤spatialDegree O := native_odd_degree_lower O_ne
  have uq := (native_general_companion S p q r p2 q2 r2 R 0 norm0).1
  have uEq : u=O*R^2 := by
    unfold u nativeShiftedQuotient
    rw [add_comm (planeMap r),uq]
    change (M^2*(O*R^2+Q*(0:E)^2))/M^2=_
    rw [zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero,mul_comm (M^2),
      mul_div_cancel_right₀ _ (pow_ne_zero _ mn)]
  have eqE : spatialDegree (Q*u)=1048576+2*spatialDegree O+2*spatialDegree R := by
    rw [uEq,spatialDegree_mul Qn (mul_ne_zero O_ne (pow_ne_zero _ Rn)),
      spatialDegree_mul O_ne (pow_ne_zero _ Rn),spatialDegree_pow Rn]
    dsimp only [Q]
    rw [spatialDegree_algebraMap,native_nonsquare_q_degree bn q qn q2 width O_ne]
    ring
  have Eu : Q*u ≠0 := by rw [uEq]; exact mul_ne_zero Qn (mul_ne_zero O_ne (pow_ne_zero _ Rn))
  have rel : Q*u=k+planeMap (C (Ndom.coeff 1))*a^2*R^4 :=
    native_shifted_main_polar_relation S p q r p2 q2 r2 R 0 norm0
  have Ln : planeMap (C (Ndom.coeff 1))≠0 := nz _ (C_ne_zero.mpr locator_structure.2.1)
  have b := spatialDegree_add_le (rel ▸ Eu)
  rw [←rel,eqE,spatialDegree_mul (mul_ne_zero Ln (pow_ne_zero _ aN)) (pow_ne_zero _ Rn),
    spatialDegree_mul Ln (pow_ne_zero _ aN),spatialDegree_pow aN,spatialDegree_pow Rn] at b
  dsimp only [a] at b
  rw [spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C] at b
  have castb : 1048576+2*spatialDegree O+2*spatialDegree R≤
      max (spatialDegree k) (2*((D.gj 2).natDegree:ℤ)+4*spatialDegree R) := by
    simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_add] using b
  exact pure_polar_arithmetic t l _ _ _ _ Δ gate (by unfold l; positivity) aCap
    φMin kMin Jlower mass resCap (le_max_iff.mp castb)


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
