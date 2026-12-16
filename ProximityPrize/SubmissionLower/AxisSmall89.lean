import ProximityPrize.SubmissionLower.AxisQuot89
import ProximityPrize.SubmissionLower.AxisGrades89
import ProximityPrize.SubmissionLower.AxisProjection89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {q : Surface} {H F : Equation} {P Q : Jet}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

variable {G:Pade.Row SeedField} {b j x y k:ℕ}

theorem nativePower (N:Native G) (gp:G.primitive) (t:ℕ) :
    jetDegree (N.poly^t) = t*G.graphDegree ∧ (N.poly^t).natDegree=t := by
  constructor
  · induction t with
    | zero => rw [pow_zero,zero_mul];simp [jetDegree]
    | succ t ih =>
      rw [pow_succ,jetDegree_mul (pow_ne_zero _ N.primitive.ne_zero) N.primitive.ne_zero,
        ih,HelperWeightCap.native_degree N gp,Nat.succ_mul]
  · rw [natDegree_pow,NativeGraphMarks.slope_degree N gp,mul_one]

theorem reduced (N:Native G) (gp:G.primitive) (t:ℕ)
    (sh:Rows P b j x y) (eq:P=N.poly^t*Q) (qn:Q≠0) :
    t≤j ∧ t*G.graphDegree≤b ∧ t*axis N.poly 1≤y ∧
    Rows Q (b-t*G.graphDegree) (j-t) x (y-t*axis N.poly 1) := by
  have pn:=pow_ne_zero t N.primitive.ne_zero
  have a:=sh.tot
  have z:=sh.top
  have c:=sh.fst
  have d:=sh.snd
  rw [eq,jetDegree_mul pn qn,(nativePower N gp t).1] at a
  rw [eq,natDegree_mul pn qn,(nativePower N gp t).2] at z
  rw [eq,axis_mul pn qn] at c
  rw [eq,axis_mul pn qn,PadeNativeQuotient.axis_pow N.primitive.ne_zero] at d
  refine ⟨by omega,by omega,by omega,?_,?_,?_,?_⟩ <;>omega

theorem small_once (N:Native G) (gp:G.primitive) (h:NativeWitnessBank.witnessed N {q} H)
    {e r:ℕ} (hz:e≤axisDegree H 1) (tiny:60000+900*axis N.poly 1<(r+1)*e) (sh:Rows P 4145 900 431000 60000)
    (ord:OrderAt q P k) (hard:r<k) : N.poly∣P := by
  apply proj_zero N gp sh.top
  by_contra nz
  have pc: H^k ∣ proj N 900 P :=
    h.2 P 900 k sh.top (by simpa using ord)
  obtain ⟨D0,eq⟩:=pc
  have dn:D0≠0:=right_ne_zero_of_mul (eq ▸ nz)
  have cut := (proj_width N gp sh le_rfl).2.2
  rw [eq,axisDegree_mul (pow_ne_zero _ h.1.primitive.ne_zero) dn,axisDegree_pow h.1.primitive.ne_zero] at cut
  have cost:=Nat.mul_le_mul_left k hz
  have rcost:=Nat.mul_le_mul_right e (show r+1≤k from hard)
  omega

theorem power_small (N:Native G) (gp:G.primitive) (h:NativeWitnessBank.witnessed N {q} H)
    {e r:ℕ} (hz:e≤axisDegree H 1) (tiny:60000+900*axis N.poly 1<(r+1)*e) (sh:Rows P 4145 900 431000 60000)
    (ord:OrderAt q P k) (t:ℕ) (less:t≤k-r) : N.poly^t∣P := by
  induction t with
  | zero=>simp
  | succ t ih=>
    obtain ⟨Q,eq⟩:=ih (by omega)
    by_cases qn:Q=0
    · simp [eq,qn]
    have c := (reduced N gp t sh eq qn).2.2.2
    have d:=small_once N gp h hz tiny (c.mono (Nat.sub_le ..) (Nat.sub_le ..) le_rfl (Nat.sub_le ..))
      (N.remaining_order gp t k eq ord) (by omega)
    rw [eq,pow_succ]
    exact mul_dvd_mul_left _ d

theorem small_cut (N:Native G) (gp:G.primitive) (h:NativeWitnessBank.witnessed N {q} H)
    {e r c a l:ℕ} (hz:e≤axisDegree H 1)
    (tiny:60000+900*axis N.poly 1<(r+1)*e) (minA:a≤axis N.poly 0)
    (minD:l≤axis N.poly 1) (grade:c≤G.graphDegree)
    (V:Submodule FX Jet) (shape:∀ P∈V,Rows P 4145 900 431000 60000)
    (ord:∀ P∈V,OrderAt q P k) :
    finrank FX V ≤ low c r a l k := by
  let t:=k-r
  obtain ⟨f,inj,eq⟩:= quotient_map V.subtype V.subtype_injective (pow_ne_zero t N.primitive.ne_zero)
    (fun p=>power_small N gp h hz tiny (shape p.val p.property) (ord p.val p.property) t le_rfl)
  rw [←LinearMap.finrank_range_of_inj inj]
  have bnd (p:V) (pn:f p≠0) : a*t + axis (f p) 0 ≤ 431000 ∧ l*t + axis (f p) 1 ≤ 60000 := by
    have fst:=(shape p.val p.property).fst
    have snd:=(shape p.val p.property).snd
    change axis (V.subtype p) 0 ≤ 431000 at fst
    change axis (V.subtype p) 1 ≤ 60000 at snd
    rw [eq p,axis_mul (pow_ne_zero _ N.primitive.ne_zero) pn,
       PadeNativeQuotient.axis_pow N.primitive.ne_zero] at fst snd
    have lb:=Nat.mul_le_mul_left t minD
    have ac:=Nat.mul_le_mul_left t minA
    rw [Nat.mul_comm t l] at lb
    rw [Nat.mul_comm t a] at ac
    omega
  by_cases out:900<t ∨ 60000<l*t ∨ 431000<a*t
  · have z:∀ Q∈f.range,Q=0 := by
      rintro _ ⟨p,rfl⟩
      by_contra pn
      have:=bnd p pn
      have:=(reduced N gp t (shape p.val p.property) (eq p) pn).1
      omega
    rw [done_zero z];omega
  have cap:∀ Q∈f.range,Rows Q (4145-c*t) (900-t) (431000-a*t) (60000-l*t):=by
    rintro _ ⟨p,rfl⟩
    by_cases pn:f p=0
    · rw [pn];exact Rows.zero
    have m:=(reduced N gp t (shape p.val p.property) (eq p) pn).2.2.2
    have lb:=Nat.mul_le_mul_left t grade
    rw [Nat.mul_comm t c] at lb
    have:=bnd p pn
    exact ⟨m.tot.trans (by omega),m.top,by omega,by omega⟩
  change finrank FX f.range ≤ (431001-a*t)*(60001-l*t)*(∑ i∈range (901-t),(4146-c*t-i))
  rw [show 431001-a*t=431000-a*t+1 by omega,show 60001-l*t=60000-l*t+1 by omega]
  refine grade_bound f.range cap (901-t) (by omega) (fun i=>4146-c*t-i) ?_
  rintro _ ⟨p,rfl⟩ i _ nz
  have pn:f p≠0:=by intro he;rw [he] at nz;simp at nz
  have d:=(reduced N gp t (shape p.val p.property) (eq p) pn).2.1
  have lb:=Nat.mul_le_mul_left t grade
  rw [Nat.mul_comm t c] at lb
  have m:=(cap _ ⟨p,rfl⟩).cap i nz
  omega

end Research6966.AxisWitness89
end
