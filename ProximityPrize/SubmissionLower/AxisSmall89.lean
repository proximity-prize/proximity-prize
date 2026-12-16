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
    (hz:3400≤axisDegree H 1) (tiny:axis N.poly 1≤160) (sh:Rows P 4104 900 401000 90000)
    (ord:OrderAt q P k) (hard:68<k) : N.poly∣P := by
  apply proj_zero N gp sh.top
  by_contra nz
  have pc: H^k ∣ proj N 900 P :=
    h.2 P 900 k sh.top (by simpa using ord)
  obtain ⟨D0,eq⟩:=pc
  have dn:D0≠0:=right_ne_zero_of_mul (eq ▸ nz)
  have cut := (proj_width N gp sh le_rfl).2.2
  rw [eq,axisDegree_mul (pow_ne_zero _ h.1.primitive.ne_zero) dn,axisDegree_pow h.1.primitive.ne_zero] at cut
  have cost:=Nat.mul_le_mul_left k hz
  omega

theorem power_small (N:Native G) (gp:G.primitive) (h:NativeWitnessBank.witnessed N {q} H)
    (hz:3400≤axisDegree H 1) (tiny:axis N.poly 1≤160) (sh:Rows P 4104 900 401000 90000)
    (ord:OrderAt q P k) (t:ℕ) (less:t≤k-68) : N.poly^t∣P := by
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
    (hz:3400≤axisDegree H 1) (tiny:axis N.poly 1≤160) (grade:7≤G.graphDegree)
    (V:Submodule FX Jet) (shape:∀ P∈V,Rows P 4104 900 401000 90000)
    (ord:∀ P∈V,OrderAt q P k) :
    finrank FX V ≤ area*low k := by
  let t:=k-68
  obtain ⟨f,inj,eq⟩:= quotient_map V.subtype V.subtype_injective (pow_ne_zero t N.primitive.ne_zero)
    (fun p=>power_small N gp h hz tiny (shape p.val p.property) (ord p.val p.property) t le_rfl)
  rw [←LinearMap.finrank_range_of_inj inj]
  by_cases out:900<t
  · have z:∀ Q∈f.range,Q=0 := by
      rintro _ ⟨p,rfl⟩
      by_contra pn
      exact out.not_ge (reduced N gp t (shape p.val p.property) (eq p) pn).1
    rw [done_zero z];omega
  have cap:∀ Q∈f.range,Rows Q (4104-7*t) (900-t) 401000 90000:=by
    rintro _ ⟨p,rfl⟩
    by_cases pn:f p=0
    · rw [pn];exact Rows.zero
    have m:=(reduced N gp t (shape p.val p.property) (eq p) pn).2.2.2
    have lb:=Nat.mul_le_mul_left t grade
    rw [Nat.mul_comm t 7] at lb
    exact m.mono (by omega) le_rfl le_rfl (by omega)
  change finrank FX f.range ≤ area*(∑ i∈range (901-t),(4105-7*t-i))
  refine grade_bound f.range cap (901-t) (by omega) (fun i=>4105-7*t-i) ?_
  rintro _ ⟨p,rfl⟩ i _ nz
  have pn:f p≠0:=by intro he;rw [he] at nz;simp at nz
  have d:=(reduced N gp t (shape p.val p.property) (eq p) pn).2.1
  have lb:=Nat.mul_le_mul_left t grade
  have m:=(cap _ ⟨p,rfl⟩).cap i nz
  omega

end Research6966.AxisWitness89
end

