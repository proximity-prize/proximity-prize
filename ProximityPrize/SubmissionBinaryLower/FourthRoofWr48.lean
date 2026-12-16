import ProximityPrize.SubmissionBinaryLower.FourthRoofJet48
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


open Fourth47 Fourth47.Family47 Fourth47.Family47.LinearJet.Pencil.Reduced.Roof47

theorem roofheight48 {D:KerD45Data} {ix:ℕ} (H:JetRoof48 D ix) (i:Fin 3) :
    (D.gj i).natDegree + (2*i.val*wY+wY) + 2*i.val*ix ≤ D.W_F+1 ∧
    (Mi D i).natDegree + 2*i.val*wY + 2*i.val*ix ≤ D.W_F+ix := by
  obtain ⟨a,b,c,d,_⟩:=H
  fin_cases i
  · have l:=D.natDegree_gj_le 0
    have u:=D.hWF_lo
    have m:=mf_cap48 D 0
    simp [wY] at *
    lia
  · simp [wY] at *
    lia
  · simp [wY] at *
    lia

theorem roofheight_int48 {D:KerD45Data} {ix:ℕ} (H:JetRoof48 D ix) (i:Fin 3) :
    ((D.gj i).natDegree:ℤ)+ (2*i.val*wY+wY) + 2*i.val*ix ≤ D.W_F+1 ∧
    ((Mi D i).natDegree:ℤ) + 2*i.val*wY + 2*i.val*ix ≤ D.W_F+ix := by
  exact_mod_cast roofheight48 H i


theorem native_wronskian_ax49 {D : KerD45Data} {ix:ℕ} (H : JetRoof48 D ix)
    (i j : Fin 3) (u : K[X]) (un : u≠0) (sq : u^2=(D.gj i*D.gj j).derivative) :
    2*(u.natDegree:ℤ)+2*(i.val:ℤ)*ix+2*(j.val:ℤ)*ix+2*ix≤
      2*(D.W_F:ℤ)+1-2*(i.val:ℤ)*wY-2*(j.val:ℤ)*wY-2*wY+ix := by
  let I := 2*i.val*wY
  let J := 2*j.val*wY
  have iEq : (I:ℤ)=2*(i.val:ℤ)*wY := by unfold I; push_cast; rfl
  have jEq : (J:ℤ)=2*(j.val:ℤ)*wY := by unfold J; push_cast; rfl
  rw [←iEq,←jEq]
  have gi:=(roofheight_int48 H i).1
  have gj:=(roofheight_int48 H j).1
  rw [←iEq] at gi
  rw [←jEq] at gj
  rcases H.2.2.2.2 with he | ⟨U,un0,wide⟩
  · have hn : (D.gj i*D.gj j).derivative≠0 := fun z => pow_ne_zero _ un (sq.trans z)
    have hl : (D.gj i*D.gj j).natDegree≠0 := fun z => hn (derivative_of_natDegree_zero z)
    have l := natDegree_derivative_lt hl
    rw [←sq,natDegree_pow] at l
    have m : (D.gj i*D.gj j).natDegree≤(D.gj i).natDegree+(D.gj j).natDegree := natDegree_mul_le
    omega
  have w (i:Fin 3) : ((U*D.gj i).derivative.natDegree:ℤ)+(wY+ix)+
      2*(i.val:ℤ)*(wY+ix)≤ D.W_F+U.natDegree := by exact_mod_cast wide i
  have wi:=w i
  have wj:=w j
  rw [mul_add,←iEq] at wi
  rw [mul_add,←jEq] at wj
  have rel:U*u^2=D.gj i*(U*D.gj j).derivative+D.gj j*(U*D.gj i).derivative:=by
    simp only [sq,derivative_mul]
    linear_combination -(D.gj i*D.gj j*U.derivative)*CharTwo.two_eq_zero (R:=K[X])
  have b:=(congrArg natDegree rel).le.trans ((natDegree_add_le _ _).trans
    (max_le_max natDegree_mul_le natDegree_mul_le))
  rw [natDegree_mul un0 (pow_ne_zero _ un),natDegree_pow] at b
  omega

theorem native_wronskian_cap48 {D : KerD45Data} (S : KerD45Syzygy D) {ix:ℕ} (H : JetRoof48 D ix)
    (i j : Fin 3) (u : K[X]) (un : u≠0) (sq : u^2=(D.gj i*D.gj j).derivative) :
    2*(u.natDegree:ℤ)+2*(i.val:ℤ)*ix+2*(j.val:ℤ)*ix+max 0 (spatialDegree (planeValue S)-wY)≤
      2*(D.W_F:ℤ)+1-2*(i.val:ℤ)*wY-2*(j.val:ℤ)*wY-2*wY+ix := by
  let w := wY
  let I := 2*i.val*w
  let J := 2*j.val*w
  change 2*(u.natDegree:ℤ)+2*(i.val:ℤ)*ix+2*(j.val:ℤ)*ix+max 0 (spatialDegree (planeValue S)-w)≤
    2*(D.W_F:ℤ)+1-(2*(i.val:ℤ)*w)-(2*(j.val:ℤ)*w)-2*w+ix
  have iEq : (I:ℤ)=2*(i.val:ℤ)*w := by unfold I; push_cast; rfl
  have jEq : (J:ℤ)=2*(j.val:ℤ)*w := by unfold J; push_cast; rfl
  rw [←iEq,←jEq]
  have gi:=roofheight_int48 H i
  have gj:=roofheight_int48 H j
  change ((D.gj i).natDegree:ℤ)+(2*i.val*w+w)+2*i.val*ix≤ D.W_F+1 ∧
    ((Mi D i).natDegree:ℤ)+2*i.val*w+2*i.val*ix≤ D.W_F+ix at gi
  change ((D.gj j).natDegree:ℤ)+(2*j.val*w+w)+2*j.val*ix≤ D.W_F+1 ∧
    ((Mi D j).natDegree:ℤ)+2*j.val*w+2*j.val*ix≤ D.W_F+ix at gj
  rw [←iEq] at gi
  rw [←jEq] at gj
  have plain : 2*(u.natDegree:ℤ)+2*(i.val:ℤ)*ix+2*(j.val:ℤ)*ix≤2*(D.W_F:ℤ)+1-I-J-2*w := by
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
    let Cᵢ := Mi D i
    let Cⱼ := Mi D j
    have ci:(Cᵢ.natDegree:ℤ)+(I:ℤ)+2*(i.val:ℤ)*ix≤ D.W_F+ix:=gi.2
    have cj:(Cⱼ.natDegree:ℤ)+(J:ℤ)+2*(j.val:ℤ)*ix≤ D.W_F+ix:=gj.2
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
        (((D.gj j).natDegree:ℤ)+Cᵢ.natDegree))≤2*(D.W_F:ℤ)+1-I-J-w+ix-2*(i.val:ℤ)*ix-2*(j.val:ℤ)*ix :=
      max_le (by omega) (by omega)
    rw [max_eq_right (by omega)]
    omega
  · rw [max_eq_left (by omega),add_zero]
    omega


theorem native_wronskian_mx49 {D : KerD45Data} (S : KerD45Syzygy D) {ix:ℕ} (H : JetRoof48 D ix)
    (i j : Fin 3) (u : K[X]) (un : u≠0) (sq : u^2=(D.gj i*D.gj j).derivative) :
    2*(u.natDegree:ℤ)+2*(i.val:ℤ)*ix+2*(j.val:ℤ)*ix+max (2*(ix:ℤ)) (max 0 (spatialDegree (planeValue S)-wY))≤
      2*(D.W_F:ℤ)+1-2*(i.val:ℤ)*wY-2*(j.val:ℤ)*wY-2*wY+ix := by
  rw [←max_add_add_left]
  exact max_le (native_wronskian_ax49 H i j u un sq) (native_wronskian_cap48 S H i j u un sq)

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
