import ProximityPrize.SubmissionBinaryLower.FourthRoofShift48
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


open Fourth47 Fourth47.Family47 Fourth47.Family47.LinearJet.Pencil.Reduced.Roof47
namespace NativeAlphaData

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}
theorem first_plane_degree_cap48 (A : NativeAlphaData s p q R T) {ix:ℕ} (H:JetRoof48 D ix)
    (bn : D.gj 1≠0) (qn : q≠0) (Pn : A.P≠0) (Rn : R≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<471100)
    (On : rationalOdd (nativeBetaCoefficient D)≠0) :
    let dp := spatialDegree A.P
    let dy : ℤ := A.layer.den.natDegree
    let t : ℤ := (D.W_F:ℤ)-5242874
    let h : ℤ := ((D.gj 1).natDegree:ℤ)-2097152
    let φ := spatialDegree (rationalOdd (nativeBetaCoefficient D))
    let ε := max 0 (spatialDegree (planeValue s)-wY)
    2*(dp+spatialDegree R)+ix≤2*dy+t-4 ∨
      4*(dp+spatialDegree R)+3*ix≤4*dy+2*(h+t-φ)-ε-7 := by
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
      2*spatialDegree left+ix≤(D.W_F:ℤ)-2*wY := by
    have ld : left^2=planeMap ((D.Pj 1).comp (X^2)) := native_plane_coefficient_derivative s 1
    have h := congrArg spatialDegree ld
    rw [spatialDegree_pow ln,spatialDegree_algebraMap,natDegree_comp_X_sq] at h
    have f:=H.2.2.1
    rw [Mi,natDegree_comp_X_sq] at f
    change 2*(D.Pj 1).natDegree+2*wY+ix≤ D.W_F at f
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
    change 2*(spatialDegree P+spatialDegree R)+ix≤2*(A.layer.den.natDegree:ℤ)+((D.W_F:ℤ)-5242874)-4
    omega
  · right
    have pN : p≠0 := fun z => rn (by
      unfold right v0
      rw [z,map_zero,zero_div,mul_zero]
      exact alpha_odd_zero_of_flat general_derivative_zero)
    have pc := native_wronskian_cap48 s H 2 0 p pN p2
    change 2*(p.natDegree:ℤ)+2*(2:ℤ)*ix+2*(0:ℤ)*ix+max 0 (spatialDegree v-wY)≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(0:ℤ)*wY-2*wY+ix at pc
    have qd := native_nonsquare_q_degree bn q qn q2 width On
    have rb := rightB rn
    change 4*(spatialDegree P+spatialDegree R)+3*ix≤4*(A.layer.den.natDegree:ℤ)+
      2*((((D.gj 1).natDegree:ℤ)-2097152)+((D.W_F:ℤ)-5242874)-
          spatialDegree (rationalOdd (nativeBetaCoefficient D)))-max 0 (spatialDegree v-wY)-7
    omega

end NativeAlphaData

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
