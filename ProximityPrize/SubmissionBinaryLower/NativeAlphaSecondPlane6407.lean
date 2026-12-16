import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaCompanion6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstDegrees6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData

open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data
open B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa using z))

private theorem Mn : planeMap Ndom≠0 := nz _ (fun z => by
  have h := locator_degree
  rw [z,natDegree_zero] at h
  omega)

theorem second_Q_degree (A : NativeAlphaData s p q R T) (bn : D.gj 1≠0)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<471100) :
    A.Q≠0 ∧ spatialDegree A.Q=1048576+spatialDegree (rationalOdd A.layer.next) := by
  let M := planeMap Ndom
  let lam := planeMap (C (Ndom.coeff 1))
  let f := A.layer.next
  let u := rationalOdd f
  have un : u≠0 := A.nextOdd_ne
  have fn : f≠0 := A.layer.next_ne
  have ln : lam≠0 := nz _ (C_ne_zero.mpr locator_structure.2.1)
  have eq : A.Q^2=lam*f+M*u^2 := by
    change rationalDerivative (M*f)=_
    rw [rationalDerivative_mul]
    change rationalDerivative (planeMap Ndom)*f+M*u^2=_
    rw [rationalDerivative_algebraMap,locator_structure.1]
  have ed : spatialDegree (lam*f)=spatialDegree f := by
    rw [spatialDegree_mul ln fn]
    dsimp only [lam]
    rw [spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add]
  have ud : spatialDegree (M*u^2)=2097152+2*spatialDegree u := by
    rw [spatialDegree_mul Mn (pow_ne_zero _ un),spatialDegree_pow un]
    rw [spatialDegree_algebraMap,locator_degree]
    rfl
  have fcap := native_beta_coefficient_degree bn
  have fa : nativeBetaCoefficient D=f^2*planeMap A.Y := A.layer.factor
  have yn : planeMap A.Y≠0 := nz _ (alphaY_separable (c:=C A.eta) A.layer.coprime).ne_zero
  rw [fa,spatialDegree_mul (pow_ne_zero _ fn) yn,spatialDegree_pow fn,spatialDegree_algebraMap] at fcap
  have fmin := A.odd_source_degree_lower bn
  change -((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree u at fmin
  have lo := D.hWF_lo
  change 5242875≤ D.W_F+1 at lo
  change D.W_F+1-5242875+2*(D.n0+D.n1)<471100 at width
  have step : spatialDegree (lam*f)< spatialDegree (M*u^2) := by
    rw [ed,ud]
    omega
  have h := spatialDegree_add_of_lt (mul_ne_zero ln fn) (mul_ne_zero Mn (pow_ne_zero _ un)) step
  have qn : A.Q≠0 := fun z => h.1 (by rw [←eq,z,zero_pow (by decide)])
  have dd := h.2
  rw [←eq,spatialDegree_pow qn,ud] at dd
  refine ⟨qn,?_⟩
  change spatialDegree A.Q=1048576+spatialDegree u
  omega

theorem second_G_degree (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (bn : D.gj 1≠0) (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<471100) :
    A.secondG B≠0 ∧ (A.secondG B).natDegree=524288+B.den.natDegree := by
  obtain ⟨qn,eq⟩ := A.second_Q_degree bn width
  have e : A.Q=B.next*(planeMap (A.secondG B))^2 := B.wronskian
  have gn : A.secondG B≠0 := fun z => qn (by rw [e,z,map_zero,zero_pow (by decide),mul_zero])
  have qd := congrArg spatialDegree e
  rw [spatialDegree_mul B.next_ne (pow_ne_zero _ (nz _ gn)),
    spatialDegree_pow (nz _ gn),spatialDegree_algebraMap] at qd
  have od := congrArg spatialDegree B.odd_eq
  rw [spatialDegree_mul B.next_ne (pow_ne_zero _ (nz _ B.den_ne)),
    spatialDegree_pow (nz _ B.den_ne),spatialDegree_algebraMap] at od
  exact ⟨gn,by omega⟩

theorem second_plane_degree_cap (A : NativeAlphaData s p q R T)
    (bn : D.gj 1≠0) (qn : q≠0) (Rn : R≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<471100) :
    let a : ℤ := (D.gj 2).natDegree
    let t : ℤ := (D.W_F:ℤ)-5242874
    let d1 := spatialDegree A.layer.next
    let dy : ℤ := A.layer.den.natDegree
    let fo := spatialDegree (rationalOdd A.layer.next)
    let phi := spatialDegree (rationalOdd (nativeBetaCoefficient D))
    let e := max 0 (spatialDegree (planeValue s)-wY)
    let x := a+spatialDegree R+fo-d1-dy
    2*x≤ t-2 ∨ 4*x≤2*(a+t-phi)-e-7 := by
  let a := planeMap (D.gj 2)
  let v := planeValue s
  let v₀ := planeMap p/planeMap q
  let γ := planeMap (C A.gamma)
  let G := planeMap A.G
  let left := rationalOdd (a*v)
  let right := rationalOdd (a*v₀)
  let term := γ*a*R/(A.layer.next*G)*A.Q
  have eq : left=right+term := (A.plane_equations qn).2
  have sum : term=left+right := by rw [eq,add_comm right term,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have an := nz _ D.g2_ne_zero
  have γn := nz _ (C_ne_zero.mpr A.gamma_ne)
  have gn : G≠0 := by
    have e : planeMap q=A.layer.next*G^2 := A.layer.wronskian
    intro z
    exact nz _ qn (by rw [e,z,zero_pow (by decide),mul_zero])
  obtain ⟨Qn,Qd⟩ := A.second_Q_degree bn width
  have tn : term≠0 := mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero γn an) Rn)
    (mul_ne_zero A.layer.next_ne gn)) Qn
  have dg := A.G_degree bn qn q2 width
  have td : spatialDegree term=524288+((D.gj 2).natDegree:ℤ)+spatialDegree R+
      spatialDegree (rationalOdd A.layer.next)-spatialDegree A.layer.next-A.layer.den.natDegree := by
    unfold term
    rw [spatialDegree_mul (div_ne_zero (mul_ne_zero (mul_ne_zero γn an) Rn)
      (mul_ne_zero A.layer.next_ne gn)) Qn,
      spatialDegree_div (mul_ne_zero (mul_ne_zero γn an) Rn) (mul_ne_zero A.layer.next_ne gn),
      spatialDegree_mul (mul_ne_zero γn an) Rn,spatialDegree_mul γn an,
      spatialDegree_mul A.layer.next_ne gn,Qd]
    dsimp only [γ,a,G]
    rw [spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,dg]
    push_cast
    ring
  have w : (wY:ℤ)=1048575 := by decide
  have On : rationalOdd (nativeBetaCoefficient D)≠0 := by
    rw [A.layer.odd_eq]
    exact mul_ne_zero A.layer.next_ne (pow_ne_zero 2 (nz _ A.layer.den_ne))
  have leftB (ln : left≠0) : 2*spatialDegree left≤(D.W_F:ℤ)-4*wY := by
    have ld : left^2=planeMap ((D.Pj 2).comp (X^2)) := native_plane_coefficient_derivative s 2
    have h := congrArg spatialDegree ld
    rw [spatialDegree_pow ln,spatialDegree_algebraMap,natDegree_comp_X_sq] at h
    have f := D.two_mul_natDegree_Pj_le 2
    change 2*(D.Pj 2).natDegree≤ D.W_F-4*wY at f
    have wf := D.hWF_lo
    change 5242875≤ D.W_F+1 at wf
    omega
  have p_nonzero (rn : right≠0) : p≠0 := fun z => rn (by
    unfold right v₀
    rw [z,map_zero,zero_div,mul_zero]
    exact alpha_odd_zero_of_flat general_derivative_zero)
  have rightB (rn : right≠0) :
      2*spatialDegree right≤((D.gj 2).natDegree:ℤ)+p.natDegree-q.natDegree-1 := by
    have pN := p_nonzero rn
    have d := rationalOdd_spatial_cap (a*v₀) rn
    unfold v₀ at d
    rw [spatialDegree_mul an (div_ne_zero (nz _ pN) (nz _ qn)),
      spatialDegree_div (nz _ pN) (nz _ qn),spatialDegree_algebraMap,
      spatialDegree_algebraMap,spatialDegree_algebraMap] at d
    change 2*spatialDegree right+1≤((D.gj 2).natDegree:ℤ)+(p.natDegree-q.natDegree:ℤ) at d
    omega
  have maxB : (left≠0 ∧ spatialDegree term≤ spatialDegree left) ∨
      (right≠0 ∧ spatialDegree term≤ spatialDegree right) := by
    by_cases lz : left=0
    · have rn : right≠0 := fun z => tn (by rw [sum,lz,z,zero_add])
      exact Or.inr ⟨rn,by rw [sum,lz,zero_add]⟩
    by_cases rz : right=0
    · exact Or.inl ⟨lz,by rw [sum,rz,add_zero]⟩
    have h := spatialDegree_add_le (sum ▸ tn)
    rw [←sum] at h
    exact (le_max_iff.mp h).elim (fun h => Or.inl ⟨lz,h⟩) (fun h => Or.inr ⟨rz,h⟩)
  rcases maxB with ⟨ln,h⟩|⟨rn,h⟩
  · left
    have l := leftB ln
    omega
  · right
    have pc := native_wronskian_cap_with_excess s 2 0 p (p_nonzero rn) p2
    change 2*(p.natDegree:ℤ)+max 0 (spatialDegree (planeValue s)-wY)≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(0:ℤ)*wY-2*wY at pc
    have qd := native_nonsquare_q_degree bn q qn q2 width On
    have rb := rightB rn
    omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
