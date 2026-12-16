import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaFirstPayerNative6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaFirstPayers6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data
open B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 6600

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem Mn : planeMap Ndom≠0 := nz _ (fun z => by
  have h := locator_degree
  rw [z,natDegree_zero] at h
  omega)

theorem rationalOdd_spatial_cap (v : E) (on : rationalOdd v≠0) :
    2*spatialDegree (rationalOdd v)+1≤ spatialDegree v := by
  have c := rational_derivative_spatial_degree_le v (pow_ne_zero 2 on)
  change spatialDegree ((rationalOdd v)^2)≤_ at c
  rw [spatialDegree_pow on] at c
  omega

private theorem even_spatial_cap (v : E) (on : rationalOdd v≠0) (en : rationalEven v≠0)
    (vn : v≠0) : 2*spatialDegree (rationalEven v)≤ spatialDegree v := by
  let X₀ := planeMap (X:K[X])
  have Xn : X₀≠0 := nz _ X_ne_zero
  have xc : spatialDegree X₀=1 := by dsimp only [X₀]; rw [spatialDegree_algebraMap,natDegree_X]; rfl
  have e : (rationalEven v)^2=v+X₀*(rationalOdd v)^2 := by
    have h : v=(rationalEven v)^2+X₀*(rationalOdd v)^2 := rational_even_add_odd v
    linear_combination -h-(X₀*(rationalOdd v)^2)*CharTwo.two_eq_zero (R:=E)
  have cap := rationalOdd_spatial_cap v on
  have f := spatialDegree_add_le (e ▸ pow_ne_zero 2 en)
  rw [←e,spatialDegree_pow en,spatialDegree_mul Xn (pow_ne_zero _ on),xc,spatialDegree_pow on] at f
  change 2*spatialDegree (rationalEven v)≤ max (spatialDegree v) (1+2*spatialDegree (rationalOdd v)) at f
  have q : 1+2*spatialDegree (rationalOdd v)≤ spatialDegree v := by omega
  rw [max_eq_left q] at f
  exact f

namespace NativeAlphaData

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

theorem first_cross_degree (A : NativeAlphaData s p q R T) (bn : D.gj 1≠0) (Pn : A.P≠0) :
    2*spatialDegree A.P≤((D.gj 2).natDegree:ℤ)+((D.gj 1).natDegree:ℤ)-2097152-
      spatialDegree A.layer.next-1 := by
  have fN : nativeBetaCoefficient D≠0 := div_ne_zero (nz _ (mul_ne_zero D.g2_ne_zero bn)) Mn
  have mult : A.layer.next*planeMap A.Y=nativeBetaCoefficient D/A.layer.next := by
    have qq : nativeBetaCoefficient D=A.layer.next^2*planeMap A.Y := A.layer.factor
    apply (eq_div_iff A.layer.next_ne).mpr
    calc
      _ = A.layer.next^2*planeMap A.Y := by ring
      _ = _ := qq.symm
  change rationalOdd (A.layer.next*planeMap A.Y)≠0 at Pn
  have d := rationalOdd_spatial_cap _ Pn
  have dEq : spatialDegree (A.layer.next*planeMap A.Y)=
      spatialDegree (nativeBetaCoefficient D)-spatialDegree A.layer.next := by
    rw [mult,spatialDegree_div fN A.layer.next_ne]
  rw [dEq] at d
  have fdeg : spatialDegree (nativeBetaCoefficient D)=
      ((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152 := by
    unfold nativeBetaCoefficient
    rw [spatialDegree_div (nz _ (mul_ne_zero D.g2_ne_zero bn)) Mn,spatialDegree_algebraMap,
      spatialDegree_algebraMap,natDegree_mul D.g2_ne_zero bn,locator_degree]
    push_cast
    ring
  rw [fdeg] at d
  change 2*spatialDegree (rationalOdd (A.layer.next*planeMap A.Y))≤_
  omega

theorem discriminant_degree_cap (A : NativeAlphaData s p q R T) (Cn : A.discriminant≠0) :
    4*spatialDegree A.discriminant≤ spatialDegree A.layer.next+
      2*spatialDegree (rationalOdd A.layer.next) := by
  let f := A.layer.next
  let U := rationalOdd f
  let H := rationalEven f
  let η := planeMap (C A.eta)
  let v := H+η*planeMap (X:K[X])*U
  have di : A.discriminant=rationalOdd (v*U) := rfl
  have Un : U≠0 := A.nextOdd_ne
  let d := rationalDerivative (H*U)
  let h := η*U^2
  have same : A.discriminant^2=d+h := by
    rw [di]
    change rationalDerivative (v*U)=_
    have e : v*U=H*U+(η*planeMap (X:K[X]))*U^2 := by unfold v; ring
    have ηd : rationalDerivative η=0 := by dsimp only [η]; rw [rationalDerivative_algebraMap,derivative_C,map_zero]
    have ηX : rationalDerivative (η*planeMap (X:K[X]))=η := by
      rw [rationalDerivative_mul,ηd,rationalDerivative_algebraMap,derivative_X,map_one,zero_mul,mul_one,zero_add]
    rw [e,rationalDerivative_add,rationalDerivative_mul _ (U^2),rationalDerivative_square,ηX,mul_zero,add_zero]
  have both : d+h≠0 := same ▸ pow_ne_zero 2 Cn
  have capU : 2*spatialDegree U+1≤ spatialDegree f := rationalOdd_spatial_cap _ Un
  have capD (dn : d≠0) : 2*spatialDegree d≤ spatialDegree f+2*spatialDegree U := by
    have Hn : H≠0 := fun z => dn (by unfold d; rw [z,zero_mul,general_derivative_zero])
    have c := rational_derivative_spatial_degree_le (H*U) dn
    rw [spatialDegree_mul Hn Un] at c
    have e := even_spatial_cap f Un Hn A.layer.next_ne
    change spatialDegree d≤ spatialDegree H+spatialDegree U-1 at c
    change 2*spatialDegree H≤ spatialDegree f at e
    linarith only [c,e]
  have capH (hn : h≠0) : 2*spatialDegree h≤ spatialDegree f+2*spatialDegree U := by
    have en := left_ne_zero_of_mul hn
    unfold h
    rw [spatialDegree_mul en (pow_ne_zero _ Un),spatialDegree_pow Un]
    dsimp only [η]
    rw [spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add]
    omega
  have compare : 2*spatialDegree (d+h)≤ spatialDegree f+2*spatialDegree U := by
    by_cases d0 : d=0
    · rw [d0,zero_add]
      exact capH (fun z => both (by rw [d0,z,zero_add]))
    by_cases h0 : h=0
    · rw [h0,add_zero]
      exact capD d0
    have c := le_max_iff.mp (spatialDegree_add_le both)
    rcases c with c|c
    · have e := capD d0
      omega
    · have e := capH h0
      omega
  rw [←same,spatialDegree_pow Cn] at compare
  change 4*spatialDegree A.discriminant≤ spatialDegree f+2*spatialDegree U
  omega

theorem first_plane_degree_cap (A : NativeAlphaData s p q R T)
    (bn : D.gj 1≠0) (qn : q≠0) (Pn : A.P≠0) (Rn : R≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000)
    (On : rationalOdd (nativeBetaCoefficient D)≠0) :
    let dp := spatialDegree A.P
    let dy : ℤ := A.layer.den.natDegree
    let t : ℤ := (D.W_F:ℤ)-5242874
    let h : ℤ := ((D.gj 1).natDegree:ℤ)-2097152
    let φ := spatialDegree (rationalOdd (nativeBetaCoefficient D))
    let ε := max 0 (spatialDegree (planeValue s)-wY)
    2*(dp+spatialDegree R)≤2*dy+t-4 ∨
      4*(dp+spatialDegree R)≤4*dy+2*(h+t-φ)-ε-7 := by
  let b := planeMap (D.gj 1)
  let v := planeValue s
  let v0 := planeMap p/planeMap q
  let P := A.P
  let G := planeMap A.G
  let γ := planeMap (C A.gamma)
  let left := rationalOdd (b*v)
  let right := rationalOdd (b*v0)
  let term := γ*planeMap Ndom*R/G*P
  have eq : left=right+term := (A.plane_equations qn).1
  have sum : term=left+right := by
    rw [eq,add_comm right term,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have w : (wY:ℤ)=1048575 := by decide
  have γn := nz _ (C_ne_zero.mpr A.gamma_ne)
  have Gn : G≠0 := by
    have e : planeMap q=A.layer.next*G^2 := A.layer.wronskian
    intro z
    exact nz _ qn (by rw [e,z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
  have termN : term≠0 := mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) Gn) Pn
  have gd := A.G_degree bn qn q2 width
  have td : spatialDegree term=(1572864:ℤ)-(A.layer.den.natDegree:ℤ)+spatialDegree R+spatialDegree P := by
    unfold term
    rw [spatialDegree_mul (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) Gn) Pn,
      spatialDegree_div (mul_ne_zero (mul_ne_zero γn Mn) Rn) Gn,
      spatialDegree_mul (mul_ne_zero γn Mn) Rn,spatialDegree_mul γn Mn]
    dsimp only [γ,G]
    rw [spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,locator_degree,gd]
    push_cast
    ring
  have leftB (ln : left≠0) :
      2*spatialDegree left≤(D.W_F:ℤ)-2*wY := by
    have ld : left^2=planeMap ((D.Pj 1).comp (X^2)) := native_plane_coefficient_derivative s 1
    have h := congrArg spatialDegree ld
    rw [spatialDegree_pow ln,spatialDegree_algebraMap,natDegree_comp_X_sq] at h
    have f := D.two_mul_natDegree_Pj_le 1
    change 2*(D.Pj 1).natDegree≤ D.W_F-2*wY at f
    have wf : 5*wY≤ D.W_F+1 := D.hWF_lo
    omega
  have rightB (rn : right≠0) :
      2*spatialDegree right≤((D.gj 1).natDegree:ℤ)+p.natDegree-q.natDegree-1 := by
    have pN : p≠0 := fun z => rn (by
      unfold right v0
      rw [z,map_zero,zero_div,mul_zero]
      exact alpha_odd_zero_of_flat general_derivative_zero)
    have d := rationalOdd_spatial_cap (b*v0) rn
    unfold v0 at d
    rw [spatialDegree_mul (nz _ bn) (div_ne_zero (nz _ pN) (nz _ qn)),
      spatialDegree_div (nz _ pN) (nz _ qn),spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap] at d
    change 2*spatialDegree right+1≤((D.gj 1).natDegree:ℤ)+(p.natDegree-q.natDegree:ℤ) at d
    omega
  have plane : (left≠0 ∧ spatialDegree term≤ spatialDegree left) ∨
      (right≠0 ∧ spatialDegree term≤ spatialDegree right) := by
    by_cases lz : left=0
    · have rn : right≠0 := fun z => termN (by rw [sum,lz,z,zero_add])
      right
      refine ⟨rn,?_⟩
      rw [sum,lz,zero_add]
    by_cases rz : right=0
    · left
      refine ⟨lz,?_⟩
      rw [sum,rz,add_zero]
    have h := spatialDegree_add_le (sum ▸ termN)
    rw [←sum] at h
    exact (le_max_iff.mp h).elim (fun h => Or.inl ⟨lz,h⟩) (fun h => Or.inr ⟨rz,h⟩)
  rcases plane with ⟨ln,h⟩|⟨rn,h⟩
  · left
    have k := leftB ln
    change 2*(spatialDegree P+spatialDegree R)≤2*(A.layer.den.natDegree:ℤ)+((D.W_F:ℤ)-5242874)-4
    omega
  · right
    have pN : p≠0 := fun z => rn (by
      unfold right v0
      rw [z,map_zero,zero_div,mul_zero]
      exact alpha_odd_zero_of_flat general_derivative_zero)
    have pc := native_wronskian_cap_with_excess s 2 0 p pN p2
    change 2*(p.natDegree:ℤ)+max 0 (spatialDegree v-wY)≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(0:ℤ)*wY-2*wY at pc
    have qd := native_nonsquare_q_degree bn q qn q2 width On
    have rb := rightB rn
    change 4*(spatialDegree P+spatialDegree R)≤4*(A.layer.den.natDegree:ℤ)+
      2*((((D.gj 1).natDegree:ℤ)-2097152)+((D.W_F:ℤ)-5242874)-
          spatialDegree (rationalOdd (nativeBetaCoefficient D)))-max 0 (spatialDegree v-wY)-7
    omega

end NativeAlphaData

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
