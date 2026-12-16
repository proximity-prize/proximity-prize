import ProximityPrize.SubmissionBinaryLower.NativePlaceNonzeroSquareMass6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonzeroSquareDegree6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407ExteriorNative
open B6407TerminalResultant B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem mn : planeMap Ndom≠0 := nz _ (fun e => by
  have d := locator_degree
  rw [e,natDegree_zero] at d
  omega)

/-- Every nonzero coefficient Wronskian pays the plane excess in addition
to its squared degree. -/
theorem native_wronskian_cap_with_excess {D : KerD45Data} (S : KerD45Syzygy D)
    (i j : Fin 3) (u : K[X]) (un : u≠0) (sq : u^2=(D.gj i*D.gj j).derivative) :
    2*(u.natDegree:ℤ)+max 0 (spatialDegree (planeValue S)-wY)≤
      2*(D.W_F:ℤ)+1-2*(i.val:ℤ)*wY-2*(j.val:ℤ)*wY-2*wY := by
  let w := wY
  let I := 2*i.val*w
  let J := 2*j.val*w
  change 2*(u.natDegree:ℤ)+max 0 (spatialDegree (planeValue S)-w)≤
    2*(D.W_F:ℤ)+1-(2*(i.val:ℤ)*w)-(2*(j.val:ℤ)*w)-2*w
  have iEq : (I:ℤ)=2*(i.val:ℤ)*w := by unfold I; push_cast; rfl
  have jEq : (J:ℤ)=2*(j.val:ℤ)*w := by unfold J; push_cast; rfl
  rw [←iEq,←jEq]
  have wf : 5*w≤ D.W_F+1 := D.hWF_lo
  have il : I+w≤5*w := by
    have h : 2*i.val+1≤5 := by have e := i.isLt; omega
    simpa only [Nat.add_mul,one_mul,I] using Nat.mul_le_mul_right w h
  have jl : J+w≤5*w := by
    have h : 2*j.val+1≤5 := by have e := j.isLt; omega
    simpa only [Nat.add_mul,one_mul,J] using Nat.mul_le_mul_right w h
  have ip : I≤ D.W_F := by
    have pos : 0< w := by decide
    omega
  have jp : J≤ D.W_F := by
    have pos : 0< w := by decide
    omega
  have gNat (k : Fin 3) := D.natDegree_gj_le k
  have gi : ((D.gj i).natDegree:ℤ)≤(D.W_F:ℤ)+1-I-w := by
    have h : (D.gj i).natDegree≤ D.W_F+1-(I+w) := by
      simpa only [Nat.add_mul,one_mul,I] using gNat i
    omega
  have gj : ((D.gj j).natDegree:ℤ)≤(D.W_F:ℤ)+1-J-w := by
    have h : (D.gj j).natDegree≤ D.W_F+1-(J+w) := by
      simpa only [Nat.add_mul,one_mul,J] using gNat j
    omega
  have plain : 2*(u.natDegree:ℤ)≤2*(D.W_F:ℤ)+1-I-J-2*w := by
    have hn : (D.gj i*D.gj j).derivative≠0 := fun z => pow_ne_zero _ un (sq.trans z)
    have hl : (D.gj i*D.gj j).natDegree≠0 := fun z => hn (derivative_of_natDegree_zero z)
    have l := natDegree_derivative_lt hl
    rw [←sq,natDegree_pow] at l
    have m : (D.gj i*D.gj j).natDegree≤(D.gj i).natDegree+(D.gj j).natDegree := natDegree_mul_le
    omega
  by_cases pos : w< spatialDegree (planeValue S)
  · have vn : planeValue S≠0 := fun z => by
      rw [z,show spatialDegree (0:E)=0 by simp [spatialDegree]] at pos
      omega
    let Cᵢ := (D.Pj i).comp (X^2)
    let Cⱼ := (D.Pj j).comp (X^2)
    have ci : (Cᵢ.natDegree:ℤ)≤(D.W_F:ℤ)-I := by
      have d := D.two_mul_natDegree_Pj_le i
      change 2*(D.Pj i).natDegree≤ D.W_F-I at d
      have h : Cᵢ.natDegree=2*(D.Pj i).natDegree := natDegree_comp_X_sq _
      omega
    have cj : (Cⱼ.natDegree:ℤ)≤(D.W_F:ℤ)-J := by
      have d := D.two_mul_natDegree_Pj_le j
      change 2*(D.Pj j).natDegree≤ D.W_F-J at d
      have h : Cⱼ.natDegree=2*(D.Pj j).natDegree := natDegree_comp_X_sq _
      omega
    have rel := native_plane_wronskian_product S i j
    change planeMap (D.gj i*D.gj j).derivative*planeValue S=
      planeMap (D.gj i*Cⱼ+D.gj j*Cᵢ) at rel
    rw [←sq,map_pow] at rel
    have deg := congrArg spatialDegree rel
    rw [spatialDegree_mul (pow_ne_zero _ (nz _ un)) vn,spatialDegree_pow (nz _ un),
      spatialDegree_algebraMap,spatialDegree_algebraMap] at deg
    have h : ((D.gj i*Cⱼ+D.gj j*Cᵢ).natDegree:ℤ)≤
        max (((D.gj i).natDegree:ℤ)+Cⱼ.natDegree) (((D.gj j).natDegree:ℤ)+Cᵢ.natDegree) := by
      exact_mod_cast (natDegree_add_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le)
    have b : (max (((D.gj i).natDegree:ℤ)+Cⱼ.natDegree)
        (((D.gj j).natDegree:ℤ)+Cᵢ.natDegree))≤2*(D.W_F:ℤ)+1-I-J-w :=
      max_le (by omega) (by omega)
    rw [max_eq_right (by omega)]
    omega
  · rw [max_eq_left (by omega),add_zero]
    exact plain

theorem native_wronskian_sum_cap {D : KerD45Data} (S : KerD45Syzygy D)
    {p q r : K[X]} (det_ne : p^2+q*r≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    ((p^2+q*r).natDegree:ℤ)+max 0 (spatialDegree (planeValue S)-wY)≤
      2*(D.W_F:ℤ)+1-6*wY := by
  let ε := max 0 (spatialDegree (planeValue S)-wY)
  change ((p^2+q*r).natDegree:ℤ)+ε≤_
  have eps (u : K[X]) (i j : Fin 3) (un : u≠0) (sq : u^2=(D.gj i*D.gj j).derivative) :=
    native_wronskian_cap_with_excess S i j u un sq
  have pBound : p=0 ∨ (2*(p.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-6*wY) := by
    by_cases z : p=0
    · exact Or.inl z
    right
    have h := eps p 2 0 z p2
    change 2*(p.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(0:ℤ)*wY-2*wY at h
    linarith only [h]
  have qrBound : q*r=0 ∨ (((q.natDegree:ℤ)+r.natDegree)+ε≤2*(D.W_F:ℤ)+1-6*wY) := by
    by_cases z : q*r=0
    · exact Or.inl z
    right
    have hq := eps q 2 1 (left_ne_zero_of_mul z) q2
    have hr := eps r 1 0 (right_ne_zero_of_mul z) r2
    change 2*(q.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at hq
    change 2*(r.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-2*(1:ℤ)*wY-2*(0:ℤ)*wY-2*wY at hr
    linarith only [hq,hr]
  have sumBound : ((p^2+q*r).natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-6*wY := by
    rcases pBound with z|h <;> rcases qrBound with e|k
    · exact False.elim (det_ne (by rw [z,e,zero_pow (by decide : (2:ℕ)≠0),zero_add]))
    · rw [z,zero_pow (by decide : (2:ℕ)≠0),zero_add]
      have b : ((q*r).natDegree:ℤ)≤(q.natDegree:ℤ)+r.natDegree := by exact_mod_cast natDegree_mul_le
      linarith only [b,k]
    · rw [e,add_zero,natDegree_pow]
      push_cast
      linarith only [h]
    · have l : ((p^2+q*r).natDegree:ℤ)≤ max (2*(p.natDegree:ℤ)) ((q.natDegree:ℤ)+r.natDegree) := by
        exact_mod_cast (natDegree_add_le _ _).trans (max_le_max (by rw [natDegree_pow]) natDegree_mul_le)
      have le : ((p^2+q*r).natDegree:ℤ)+ε≤
          max (2*(p.natDegree:ℤ)) ((q.natDegree:ℤ)+r.natDegree)+ε :=
        add_le_add l le_rfl
      rw [←max_add_add_right] at le
      exact le.trans (max_le h k)
  exact sumBound

theorem native_wronskian_quotient_cap {D : KerD45Data} (S : KerD45Syzygy D)
    {p q r : K[X]} (nonzero : ((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    spatialDegree (((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2)+
      max 0 (spatialDegree (planeValue S)-wY)+5≤2*((D.W_F:ℤ)+1-5*wY) := by
  have eq : ((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2=
      planeMap (p^2+q*r)/(planeMap Ndom)^2 := by simp only [map_add,map_mul,map_pow]
  have det_ne : p^2+q*r≠0 := fun h => nonzero (by rw [eq,h,map_zero,zero_div])
  have cap := native_wronskian_sum_cap S det_ne p2 q2 r2
  rw [eq,spatialDegree_div (nz _ det_ne) (pow_ne_zero _ mn),spatialDegree_pow mn,
    spatialDegree_algebraMap,spatialDegree_algebraMap,locator_degree]
  have w : (2:ℤ)*wY+2=2097152 := by decide
  push_cast
  linarith only [cap,w]

theorem native_square_determinant_size {D : KerD45Data} (S : KerD45Syzygy D)
    {p q r : K[X]} (d : NativeNonzeroSquareData S p q r)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    d.determinant≠0 ∧
      2*spatialDegree d.determinant+max 0 (spatialDegree (planeValue S)-wY)+5≤
        2*((D.W_F:ℤ)+1-5*wY) := by
  let κ := d.determinant
  have kn : κ≠0 := by
    have val := mapped_native_k_square S (planeMap p) (planeMap q) (planeMap r) (planeMap Ndom) (κ^2)
      (by rw [←map_pow,p2]) (by rw [←map_pow,q2]) (by rw [←map_pow,r2]) d.determinant_sq.symm
    intro z
    simp only [z,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at val
    exact mul_ne_zero (pow_ne_zero 2 (nz _ (mt (comp_X_sq_eq_zero_iff _).mp S.hp)))
      (nz _ (mt (comp_X_sq_eq_zero_iff _).mp S.Q2_ne_zero)) val.symm
  refine ⟨kn,?_⟩
  have eq : planeMap (p^2+q*r)=(planeMap Ndom)^2*κ^2 := by simpa only [map_add,map_pow,map_mul] using d.determinant_sq
  have deg := congrArg spatialDegree eq
  rw [spatialDegree_algebraMap,spatialDegree_mul (pow_ne_zero _ mn) (pow_ne_zero _ kn),
    spatialDegree_pow mn,spatialDegree_pow kn,spatialDegree_algebraMap,locator_degree] at deg
  have det_ne : p^2+q*r≠0 := fun z =>
    (mul_ne_zero (pow_ne_zero _ mn) (pow_ne_zero _ kn)) (by rw [←eq,z,map_zero])
  have sumBound := native_wronskian_sum_cap S det_ne p2 q2 r2
  have w : (2:ℤ)*wY+2=2097152 := by decide
  push_cast at deg
  linarith only [sumBound,deg,w]

/-- The P₀ companion has the exact signed degree of qT squared. -/
theorem native_square_companion_value {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}
    (d : NativeNonzeroSquareData S p q r) :
    planeMap q*((planeMap r+planeMap q*(planeValue S)^2)/(planeMap Ndom)^2)=(planeMap q*d.T)^2 := by
  rw [add_comm (planeMap r) _, d.centre,mul_pow]
  rw [show planeMap q*(planeMap Ndom)^2*d.T^2=
      (planeMap q*d.T^2)*(planeMap Ndom)^2 by ring,
    mul_div_cancel_right₀ _ (pow_ne_zero _ mn)]
  ring


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
