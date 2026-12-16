import ProximityPrize.SubmissionBinaryLower.PrefixRawProfile6407
import ProximityPrize.SubmissionBinaryLower.TerminalNativeResultant6407
import ProximityPrize.SubmissionBinaryLower.P0Content6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407OrderOneProfile

open Polynomial B6407Table4Common B6401ContactKerD B6401QuotInterp B6401KerDOrders B6407Prefix
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5300
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem shifted_constant (f : BiPoly K) (x y : K) :
    (f.eval (C y)).comp (C x+X)=(shiftBi x y f).coeff 0 := by
  rw [coeff_zero_eq_eval_zero]
  unfold shiftBi
  rw [eval_comp,eval_add,eval_C,eval_X,add_zero]
  have e := (Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=f) (C y)).symm
  simpa only [coe_compRingHom,C_comp] using e

private theorem free_shift_spatial_linear (D : KerD45Data) (x y : K) :
    ((shiftBi x y D.f0).coeff 0).coeff 1=0 := by
  rw [D.shiftBi_f0_eq,finsetSum_coeff,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,ite_eq_right (by omega : ¬0=2*j.val+1),add_zero]
  split_ifs
  · exact comp_X_sq_coeff_odd _ 0
  · simp

private theorem coupled_shift_linear (D : KerD45Data) (x y : K) :
    ((shiftBi x y D.f0).coeff 1).coeff 0=((shiftBi x y D.f1).coeff 0).coeff 1 := by
  rw [D.shiftBi_f0_eq,D.shiftBi_f1_eq,Fin.sum_univ_three,Fin.sum_univ_three]
  norm_num [coeff_add,coeff_C_mul_X_pow,coeff_even_odd_pair]
  exact comp_X_sq_coeff_odd _ 0

theorem raw_double_of_order_one {D : KerD45Data} (i : I) (one : D.k i=1)
    (dbl : (X-C (BinaryIRSProfile.domain i))^2∣D.f1.eval (C (D.y i))) :
    OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0) 2 ∧
      OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1) 2 := by
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  have sh : ((shiftBi x y D.f1).coeff 0).coeff 1=0 := by
    rw [←shifted_constant]
    exact shift_coeff_zero_of_pow_dvd _ _ _ dbl 1 (by decide)
  constructor
  · intro a b ab
    have cases : (a=0 ∧ b=0) ∨ (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (D.local_biMult_f0_f1 i).1 0 0 (by rw [one]; decide)
    · rw [coupled_shift_linear]
      exact sh
    · exact free_shift_spatial_linear D x y
  · intro a b ab
    have cases : (a=0 ∧ b=0) ∨ (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (D.local_biMult_f0_f1 i).2 0 0 (by rw [one]; decide)
    · rw [native_shift_slope_parity D i 1 (by decide),coeff_zero]
    · exact sh


section Field
variable {F : Type*} [Field F] [CharP F 2]

private theorem derivative_odd_order (p : F[X]) (x : F) (pn : p≠0)
    (odd : p.rootMultiplicity x%2=1) :
    p.derivative≠0 ∧ p.derivative.rootMultiplicity x+1=p.rootMultiplicity x := by
  let m := p.rootMultiplicity x
  let ell := X-C x
  obtain ⟨g,e,gd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn x
  have gn : g.eval x≠0 := fun z => gd (dvd_iff_isRoot.mpr z)
  have mc : (m:F)≠0 := by
    intro zero
    have d := (CharP.cast_eq_zero_iff F 2 m).mp zero
    have t := Nat.mod_eq_zero_of_dvd d
    change m%2=1 at odd
    omega
  have mp : m-1+1=m := by change m%2=1 at odd; omega
  let H := C (m:F)*g+ell*g.derivative
  have Hx : H.eval x≠0 := by
    simpa [H,ell,eval_add,eval_mul] using (mul_ne_zero mc gn)
  have Hn : H≠0 := fun z => Hx (by simp [z])
  have h : p.derivative=ell^(m-1)*H := by
    rw [e,derivative_mul,derivative_X_sub_C_pow]
    change C (m:F)*ell^(m-1)*g+ell^m*g.derivative=_
    conv_lhs => arg 2; arg 1; rw [←mp,pow_succ]
    unfold H
    ring
  have en : p.derivative≠0 := by
    rw [h]
    exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn
  refine ⟨en,?_⟩
  rw [h,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn),
    rootMultiplicity_eq_zero Hx]
  change ((X-C x)^(m-1)).rootMultiplicity x+0+1=m
  rw [rootMultiplicity_X_sub_C_pow,add_zero,mp]

/-- At a simple horizontal root, the native two derivative contacts force
the rational displacement to vanish, rather than allowing a pole or a wrong value. -/
theorem matched_order_of_simple_contact (a c δ U f : F[X]) (x : F)
    (ax : a.eval x≠0) (cn : c≠0) (cx : c.rootMultiplicity x=1) (dn : δ≠0)
    (origin : f.eval x=0) (linear : δ∣(a*U).derivative)
    (constant : (c*U).derivative=δ*f) :
    U=0 ∨ δ.rootMultiplicity x<U.rootMultiplicity x := by
  by_cases un : U=0
  · exact Or.inl un
  right
  by_contra! le
  have an : a≠0 := fun z => ax (by simp [z])
  have aU := rootMultiplicity_mul (x:=x) (mul_ne_zero an un)
  rw [rootMultiplicity_eq_zero ax,zero_add] at aU
  have even : U.rootMultiplicity x%2=0 := by
    rcases Nat.mod_two_eq_zero_or_one (U.rootMultiplicity x) with he|ho
    · exact he
    · have ⟨ne,ord⟩ := derivative_odd_order (a*U) x (mul_ne_zero an un) (by rwa [aU])
      have dl := rootMultiplicity_le_rootMultiplicity_of_dvd ne linear x
      omega
  have cU := rootMultiplicity_mul (x:=x) (mul_ne_zero cn un)
  rw [cx] at cU
  have ⟨ne,ord⟩ := derivative_odd_order (c*U) x (mul_ne_zero cn un) (by rw [cU]; omega)
  have fn : f≠0 := fun z => ne (by rw [constant,z,mul_zero])
  have fpos : 0<f.rootMultiplicity x := (rootMultiplicity_pos fn).mpr origin
  rw [constant,rootMultiplicity_mul (mul_ne_zero dn fn),cU] at ord
  omega

end Field

open B6407ExteriorNative B6407ExteriorHasse

theorem native_horizontal_derivative_contact {D : KerD45Data} (S : KerD45Syzygy D) (y : K) :
    ((D.f1.eval (C y))*(S.R+(S.p.comp (X^2))*C y)).derivative=
      (S.p.comp (X^2))*(D.f0.eval (C y)) := by
  let δ := S.p.comp (X^2)
  let U := S.R+δ*C y
  have flat : δ.derivative=0 := derivative_comp_square _
  have each (j : Fin 3) : (D.gj j*U).derivative=
      δ*((D.Pj j).comp (X^2)+(D.gj j).derivative*C y) := by
    unfold U
    rw [mul_add,derivative_add,syzygy_derivative S j]
    simp only [derivative_mul,flat,derivative_C,zero_mul,mul_zero,add_zero]
    ring
  change ((D.f1.eval (C y))*U).derivative=δ*(D.f0.eval (C y))
  rw [D.f1_eq_sum,D.f0_eq_sum,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,eval_add,eval_mul,eval_C,eval_pow,eval_X,
    ←gj_derivative]
  norm_num only [Nat.reduceMul,Nat.reduceAdd,pow_zero,pow_one,mul_one]
  have de0 := each 0
  have de1 := each 1
  have de2 := each 2
  have eq : (D.gj 0+D.gj 1*(C y)^2+D.gj 2*(C y)^4)*U=
      D.gj 0*U+(D.gj 1*U)*(C y)^2+(D.gj 2*U)*(C y)^4 := by ring
  rw [eq,derivative_add,derivative_add,derivative_mul (f:=D.gj 1*U) (g:=(C y)^2),
    derivative_mul (f:=D.gj 2*U) (g:=(C y)^4),de0,de1,de2]
  simp only [derivative_square,derivative_fourth,mul_zero,add_zero]
  ring

theorem native_matched_order_of_simple_contact_at_unit {D : KerD45Data} (S : KerD45Syzygy D)
    (i : I) (one : D.k i=1) (j : Fin 3) (reg : (D.gj j).eval (BinaryIRSProfile.domain i)≠0)
    (cn : D.f1.eval (C (D.y i))≠0)
    (simple : (D.f1.eval (C (D.y i))).rootMultiplicity (BinaryIRSProfile.domain i)=1) :
    let δ := S.p.comp (X^2)
    let U := S.R+δ*C (D.y i)
    U=0 ∨ δ.rootMultiplicity (BinaryIRSProfile.domain i)<U.rootMultiplicity (BinaryIRSProfile.domain i) := by
  dsimp only
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  let a := D.gj j
  let δ := S.p.comp (X^2)
  let U := S.R+δ*C y
  have v : (D.f0.eval (C y)).eval x=0 := by
    have e := (D.local_biMult_f0_f1 i).1 0 0 (by rw [one]; decide)
    rw [←shifted_constant,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero] at e
    exact e
  have dn : δ≠0 := fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z)
  have d : δ∣(a*U).derivative := by
    unfold U
    rw [mul_add,derivative_add,show (a*S.R).derivative=δ*((D.Pj j).comp (X^2)) from syzygy_derivative S j]
    apply dvd_add (dvd_mul_right _ _)
    simp only [derivative_mul,show δ.derivative=0 from derivative_comp_square _,
      derivative_C,zero_mul,mul_zero,add_zero]
    rw [show a.derivative*(δ*C y)=δ*(a.derivative*C y) by ring]
    exact dvd_mul_right _ _
  exact matched_order_of_simple_contact a (D.f1.eval (C y)) δ U (D.f0.eval (C y)) x
    reg cn simple dn v d (native_horizontal_derivative_contact S y)

theorem native_matched_order_of_simple_contact {D : KerD45Data} (S : KerD45Syzygy D)
    (i : I) (one : D.k i=1) (reg : (D.gj 2).eval (BinaryIRSProfile.domain i)≠0)
    (cn : D.f1.eval (C (D.y i))≠0)
    (simple : (D.f1.eval (C (D.y i))).rootMultiplicity (BinaryIRSProfile.domain i)=1) :
    let δ := S.p.comp (X^2)
    let U := S.R+δ*C (D.y i)
    U=0 ∨ δ.rootMultiplicity (BinaryIRSProfile.domain i)<U.rootMultiplicity (BinaryIRSProfile.domain i) :=
  native_matched_order_of_simple_contact_at_unit S i one 2 reg cn simple

section NormalForm
variable {F : Type*} [Field F] [CharP F 2]

private theorem root_pow (p : F[X]) (pn : p≠0) (x : F) (n : ℕ) :
    (p^n).rootMultiplicity x=n*p.rootMultiplicity x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ pn) pn),ih,Nat.succ_mul]

private theorem sum_order_of_dvd_above (p q : F[X]) (x : F) (pn : p≠0)
    (d : (X-C x)^(p.rootMultiplicity x+1)∣q) :
    p+q≠0 ∧ (p+q).rootMultiplicity x=p.rootMultiplicity x := by
  have sub (u : ℕ) (e : (X-C x)^u∣p+q) (f : (X-C x)^u∣q) : (X-C x)^u∣p := by
    simpa using dvd_sub e f
  have h := pow_rootMultiplicity_not_dvd pn x
  have hn : p+q≠0 := fun z => h (sub _ (z.symm ▸ dvd_zero _) d)
  refine ⟨hn, le_antisymm ((rootMultiplicity_le_iff hn _ _).mpr (fun e => h (sub _ e d))) ?_⟩
  apply (le_rootMultiplicity_iff hn).mpr
  exact dvd_add (pow_rootMultiplicity_dvd _ _) ((pow_dvd_pow _ (Nat.le_succ _)).trans d)

private theorem normal_form_order_mod_four (M A B : F[X]) (x : F)
    (M1 : M.rootMultiplicity x=1) (Mn : M≠0)
    (nz : M^3*A^4+M^4*B^4≠0) :
    (M^3*A^4+M^4*B^4).rootMultiplicity x%4=0 ∨
      (M^3*A^4+M^4*B^4).rootMultiplicity x%4=3 := by
  by_cases na : A=0
  · have nb : B≠0 := fun z => nz (by simp [na,z])
    left
    rw [na,zero_pow (by decide : 4≠0),mul_zero,zero_add,
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ nb)),
      root_pow M Mn,root_pow B nb,M1]
    omega
  by_cases nb : B=0
  · right
    rw [nb,zero_pow (by decide : 4≠0),mul_zero,add_zero,
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ na)),
      root_pow M Mn,root_pow A na,M1]
    omega
  let p := M^3*A^4
  let q := M^4*B^4
  have pn : p≠0 := mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ na)
  have qn : q≠0 := mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ nb)
  have mp : p.rootMultiplicity x=3+4*A.rootMultiplicity x := by
    unfold p
    rw [rootMultiplicity_mul pn,root_pow M Mn,root_pow A na,M1]
  have mq : q.rootMultiplicity x=4+4*B.rootMultiplicity x := by
    unfold q
    rw [rootMultiplicity_mul qn,root_pow M Mn,root_pow B nb,M1]
  by_cases lt : p.rootMultiplicity x<q.rootMultiplicity x
  · right
    have e := (sum_order_of_dvd_above p q x pn ((le_rootMultiplicity_iff qn).mp (by omega))).2
    change (p+q).rootMultiplicity x%4=3
    rw [e,mp]
    omega
  · left
    have e := (sum_order_of_dvd_above q p x qn ((le_rootMultiplicity_iff pn).mp (by omega))).2
    change (p+q).rootMultiplicity x%4=0
    rw [add_comm,e,mq]
    omega

theorem matched_contact_numerator_order (a b c δ U : F[X]) (x : F)
    (cn : c≠0) (dn : δ≠0)
    (matched : U=0 ∨ δ.rootMultiplicity x<U.rootMultiplicity x)
    (simple : c.rootMultiplicity x=1) :
    let h := δ^4*c+b*δ^2*U^2+a*U^4
    h≠0 ∧ h.rootMultiplicity x=4*δ.rootMultiplicity x+1 := by
  let p := δ^4*c
  let h := δ^4*c+b*δ^2*U^2+a*U^4
  have pn : p≠0 := mul_ne_zero (pow_ne_zero _ dn) cn
  have pm : p.rootMultiplicity x=4*δ.rootMultiplicity x+1 := by
    unfold p
    rw [rootMultiplicity_mul pn,root_pow δ dn,simple]
  have hd : h≠0 ∧ h.rootMultiplicity x=p.rootMultiplicity x := by
    rcases matched with z|lt
    · simpa [h,p,z] using (show p≠0 ∧ p.rootMultiplicity x=p.rootMultiplicity x from ⟨pn,rfl⟩)
    let n := p.rootMultiplicity x+1
    have hU : (X-C x)^(δ.rootMultiplicity x+1)∣U :=
      (pow_dvd_pow _ (Nat.succ_le_of_lt lt)).trans (pow_rootMultiplicity_dvd _ _)
    have hd : (X-C x)^δ.rootMultiplicity x∣δ := pow_rootMultiplicity_dvd _ _
    have d1 : (X-C x)^n∣b*δ^2*U^2 := by
      have e := mul_dvd_mul (pow_dvd_pow_of_dvd hd 2) (pow_dvd_pow_of_dvd hU 2)
      rw [←pow_mul,←pow_mul,←pow_add] at e
      have en : n≤δ.rootMultiplicity x*2+(δ.rootMultiplicity x+1)*2 := by unfold n; omega
      have q := (pow_dvd_pow _ en).trans e
      simpa only [mul_assoc] using (dvd_mul_of_dvd_right q b)
    have d2 : (X-C x)^n∣a*U^4 := by
      have e := pow_dvd_pow_of_dvd hU 4
      rw [←pow_mul] at e
      exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by unfold n; omega)).trans e) _
    have h₁ := sum_order_of_dvd_above p (b*δ^2*U^2+a*U^4) x pn (dvd_add d1 d2)
    simpa only [p,h,add_assoc] using h₁
  exact ⟨hd.1,hd.2.trans pm⟩

/-- The normal form, written with a common denominator cleared, cannot
give a simple horizontal zero when the plane displacement vanishes. -/
theorem normal_form_excludes_simple_contact
    (a b c δ U M A B Q : F[X]) (x : F) (ax : a.eval x≠0)
    (cn : c≠0) (dn : δ≠0) (Qn : Q≠0) (Mn : M≠0) (M1 : M.rootMultiplicity x=1)
    (matched : U=0 ∨ δ.rootMultiplicity x<U.rootMultiplicity x)
    (simple : c.rootMultiplicity x=1)
    (form : Q^4*(δ^4*c+b*δ^2*U^2+a*U^4)=a*δ^4*(M^3*A^4+M^4*B^4)) : False := by
  let h := δ^4*c+b*δ^2*U^2+a*U^4
  have hd := matched_contact_numerator_order a b c δ U x cn dn matched simple
  have an : a≠0 := fun z => ax (by simp [z])
  have nonzero : M^3*A^4+M^4*B^4≠0 := by
    intro z
    rw [z,mul_zero] at form
    exact (mul_ne_zero (pow_ne_zero _ Qn) hd.1) form
  have e := congrArg (Polynomial.rootMultiplicity x) form
  change (Q^4*h).rootMultiplicity x=_
    at e
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Qn) hd.1),root_pow Q Qn,hd.2,
    rootMultiplicity_mul (mul_ne_zero (mul_ne_zero an (pow_ne_zero _ dn)) nonzero),
    rootMultiplicity_mul (mul_ne_zero an (pow_ne_zero _ dn)),rootMultiplicity_eq_zero ax,
    zero_add,root_pow δ dn] at e
  rcases normal_form_order_mod_four M A B x M1 Mn nonzero with e₀|e₃ <;> omega

end NormalForm

open B6401Params

private theorem native_locator_simple (i : I) :
    Ndom≠0 ∧ Ndom.rootMultiplicity (BinaryIRSProfile.domain i)=1 := by
  let x := BinaryIRSProfile.domain i
  obtain ⟨line,mu,_⟩ := locator_structure
  have dn : Ndom.derivative≠0 := by rw [line]; exact C_ne_zero.mpr mu
  have nn : Ndom≠0 := fun z => dn (by rw [z,derivative_zero])
  have dm : Ndom.derivative.rootMultiplicity x=0 := by rw [line,rootMultiplicity_C]
  have lo : 0<Ndom.rootMultiplicity x := (rootMultiplicity_pos nn).mpr (locator_root i)
  have hi := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Ndom x dn
  rw [dm] at hi
  refine ⟨nn,?_⟩
  change Ndom.rootMultiplicity x=1
  omega

/-- Native order-one contact bootstrap from a cleared fourth-power normal
form. The plane can be rational and its denominator can vanish at the node. -/
theorem order_one_double_of_cleared_normal_form {D : KerD45Data} (S : KerD45Syzygy D)
    (i : I) (one : D.k i=1) (reg : (D.gj 2).eval (BinaryIRSProfile.domain i)≠0)
    (A B Q : K[X]) (Qn : Q≠0)
    (form :
      let a := D.gj 2
      let b := D.gj 1
      let c := D.f1.eval (C (D.y i))
      let δ := S.p.comp (X^2)
      let U := S.R+δ*C (D.y i)
      Q^4*(δ^4*c+b*δ^2*U^2+a*U^4)=a*δ^4*(Ndom^3*A^4+Ndom^4*B^4)) :
    (X-C (BinaryIRSProfile.domain i))^2∣D.f1.eval (C (D.y i)) := by
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  let c := D.f1.eval (C y)
  let δ := S.p.comp (X^2)
  let U := S.R+δ*C y
  by_cases cn : c=0
  · change _∣c
    rw [cn]
    exact dvd_zero _
  by_contra h
  have root : c.eval x=0 := by
    have e := (D.local_biMult_f0_f1 i).2 0 0 (by rw [one]; decide)
    rw [←shifted_constant,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero] at e
    exact e
  have lo : 0<c.rootMultiplicity x := (rootMultiplicity_pos cn).mpr root
  have hi : ¬2≤c.rootMultiplicity x := fun e => h ((le_rootMultiplicity_iff cn).mp e)
  have simple : c.rootMultiplicity x=1 := by omega
  obtain ⟨Mn,M1⟩ := native_locator_simple i
  have dn : δ≠0 := fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z)
  exact normal_form_excludes_simple_contact (D.gj 2) (D.gj 1) c δ U Ndom A B Q x
    reg cn dn Qn Mn M1 (native_matched_order_of_simple_contact S i one reg cn simple) simple form

open B6407TerminalResultant
local notation "E" => FractionRing K[X]

private theorem rational_clearing {F : Type*} [Field F] [CharP F 2] (d r a b c y M A B Q : F)
    (dn : d≠0) (an : a≠0) (qn : Q≠0)
    (normal : (a*(r/d)^4+b*(r/d)^2+c)/a=M^3*(A/Q)^4+M^4*(B/Q)^4) :
    Q^4*(d^4*(a*y^4+b*y^2+c)+b*d^2*(r+d*y)^2+a*(r+d*y)^4)=
      a*d^4*(M^3*A^4+M^4*B^4) := by
  have eq (u v : F) : (u+v)^4=u^4+v^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,←pow_mul,←pow_mul]
  rw [eq,add_pow_char _ _ 2]
  have rest : d^4*(a*y^4+b*y^2+c)+b*d^2*(r^2+(d*y)^2)+a*(r^4+(d*y)^4)=
      a*r^4+b*d^2*r^2+d^4*c := by
    linear_combination CharTwo.add_self_eq_zero (d^4*a*y^4+d^4*b*y^2)
  rw [rest]
  calc
    _ = Q^4*d^4*a*((a*(r/d)^4+b*(r/d)^2+c)/a) := by field_simp <;> ring
    _ = _ := by rw [normal]; field_simp <;> ring

/-- The same order-one statement formulated in the true fraction-field plane. -/
theorem order_one_double_of_fourth_normal_form {D : KerD45Data} (S : KerD45Syzygy D)
    (i : I) (one : D.k i=1) (reg : (D.gj 2).eval (BinaryIRSProfile.domain i)≠0)
    (R T : E)
    (normal : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4) :
    (X-C (BinaryIRSProfile.domain i))^2∣D.f1.eval (C (D.y i)) := by
  let y := D.y i
  let a := D.gj 2
  let b := D.gj 1
  let c := D.gj 0
  let δ := S.p.comp (X^2)
  let U := S.R+δ*C y
  obtain ⟨A,Q₁,Q₁n,r⟩ := IsFractionRing.div_surjective K[X] R
  obtain ⟨B,Q₂,Q₂n,t⟩ := IsFractionRing.div_surjective K[X] T
  let Q := Q₁*Q₂
  have Qn : Q≠0 := mul_ne_zero (nonZeroDivisors.ne_zero Q₁n) (nonZeroDivisors.ne_zero Q₂n)
  have inj := IsFractionRing.injective K[X] E
  have nz (q : K[X]) (qn : q≠0) : planeMap q≠0 :=
    fun z => qn (inj (z.trans (map_zero planeMap).symm))
  have q1 := nz Q₁ (nonZeroDivisors.ne_zero Q₁n)
  have q2 := nz Q₂ (nonZeroDivisors.ne_zero Q₂n)
  have R' : planeMap (A*Q₂)/planeMap Q=R := by
    rw [←r]
    simp only [Q,map_mul]
    field_simp
  have T' : planeMap (B*Q₁)/planeMap Q=T := by
    rw [←t]
    simp only [Q,map_mul]
    field_simp
  have form1 := (mapped_native_contact_forms S).1
  have eq : D.f1.eval (C y)=a*(C y)^4+b*(C y)^2+c := by
    rw [D.f1_eq_sum,Fin.sum_univ_three]
    simp [eval_add,eval_mul,eval_C,eval_pow,eval_X,a,b,c]
    ring
  have dn : planeMap δ≠0 := nz δ (fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z))
  have an : planeMap a≠0 := nz a D.g2_ne_zero
  rw [form1,←R',←T'] at normal
  simp only [quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C] at normal
  apply order_one_double_of_cleared_normal_form S i one reg (A*Q₂) (B*Q₁) Q Qn
  dsimp only
  apply inj
  change planeMap (Q^4*(δ^4*D.f1.eval (C y)+b*δ^2*U^2+a*U^4))=
    planeMap (a*δ^4*(Ndom^3*(A*Q₂)^4+Ndom^4*(B*Q₁)^4))
  rw [eq]
  simp only [U,map_add,map_mul,map_pow]
  simpa only [map_mul] using rational_clearing (planeMap δ) (planeMap S.R) (planeMap a) (planeMap b) (planeMap c)
    (planeMap (C y)) (planeMap Ndom) (planeMap (A*Q₂)) (planeMap (B*Q₁)) (planeMap Q)
    dn an (nz Q Qn) normal



open B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)




private theorem shifted_H1 {D : KerD45Data} (S : KerD45Syzygy D) (y : K) :
    let δ := S.p.comp (X^2)
    let U := S.R+δ*C y
    δ^4*(D.f1.eval (C y))+(D.gj 1)*δ^2*U^2+(D.gj 2)*U^4=S.H1 := by
  dsimp only
  let a := D.gj 2
  let b := D.gj 1
  let c := D.gj 0
  let δ := S.p.comp (X^2)
  let cy := D.f1.eval (C y)
  let U := S.R+δ*C y
  change δ^4*cy+b*δ^2*U^2+a*U^4=_
  have cyform : cy=a*(C y)^4+b*(C y)^2+c := by
    unfold cy
    rw [D.f1_eq_sum,Fin.sum_univ_three]
    simp [eval_add,eval_mul,eval_C,eval_pow,eval_X,a,b,c]
    ring
  have pow4 (u v : K[X]) : (u+v)^4=u^4+v^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,←pow_mul,←pow_mul]
  unfold U
  rw [cyform,pow4,add_pow_char _ _ 2]
  unfold KerD45Syzygy.H1
  change _=δ^4*c+δ^2*S.R^2*b+S.R^4*a
  linear_combination CharTwo.add_self_eq_zero (δ^4*a*(C y)^4+δ^4*b*(C y)^2)



/-- The exact shifted zero-P₀ derivative identity, before cancelling the
possibly vanishing plane denominator. -/
theorem zero_P0_shifted_derivative {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0=0) (y : K) :
    let δ := S.p.comp (X^2)
    let U := S.R+δ*C y
    δ^4*(D.gj 1*(D.f1.eval (C y))).derivative=(D.gj 2*D.gj 1).derivative*U^4 := by
  dsimp only
  let a := D.gj 2
  let b := D.gj 1
  let cy := D.f1.eval (C y)
  let δ := S.p.comp (X^2)
  let U := S.R+δ*C y
  have shift : δ^4*cy+b*δ^2*U^2+a*U^4=S.H1 := shifted_H1 S y
  have e := B6407P0Derivative.derivative_identity S
  change (b*S.H1).derivative=δ*S.P0.comp (X^2) at e
  rw [p0,zero_comp,mul_zero,←shift] at e
  have form : b*(δ^4*cy+b*δ^2*U^2+a*U^4)=δ^4*(b*cy)+(b*δ*U)^2+U^4*(a*b) := by ring
  rw [form] at e
  simp only [derivative_add,derivative_square,derivative_mul,derivative_fourth,zero_mul,zero_add,add_zero] at e
  change δ^4*(b*cy).derivative=(a*b).derivative*U^4
  -- Recombine the ordinary derivatives to keep the conclusion in native notation.
  rw [derivative_mul,derivative_mul]
  linear_combination e-CharTwo.add_self_eq_zero ((a.derivative*b+a*b.derivative)*U^4)

theorem order_one_double_of_zero_P0 {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0=0) (i : I) (one : D.k i=1)
    (bu : (D.gj 1).eval (BinaryIRSProfile.domain i)≠0) :
    (X-C (BinaryIRSProfile.domain i))^2∣D.f1.eval (C (D.y i)) := by
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  let c := D.f1.eval (C y)
  let b := D.gj 1
  let δ := S.p.comp (X^2)
  let U := S.R+δ*C y
  by_cases cn : c=0
  · change _∣c
    rw [cn]
    exact dvd_zero _
  by_contra bad
  have root : c.eval x=0 := by
    have e := (D.local_biMult_f0_f1 i).2 0 0 (by rw [one]; decide)
    rw [←shifted_constant,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero] at e
    exact e
  have lo : 0<c.rootMultiplicity x := (rootMultiplicity_pos cn).mpr root
  have hi : ¬2≤c.rootMultiplicity x := fun e => bad ((le_rootMultiplicity_iff cn).mp e)
  have simple : c.rootMultiplicity x=1 := by omega
  have matched := native_matched_order_of_simple_contact_at_unit S i one 1 bu cn simple
  obtain ⟨derN,derM⟩ := derivative_odd_order c x cn (by rw [simple])
  have derUnit : c.derivative.eval x≠0 := by
    intro z
    have m := (rootMultiplicity_pos derN).mpr z
    omega
  have u : (b*c).derivative.eval x≠0 := by
    rw [derivative_mul,eval_add,eval_mul,eval_mul,root,mul_zero,zero_add]
    exact mul_ne_zero bu derUnit
  have un : (b*c).derivative≠0 := fun z => u (by simp [z])
  have dn : δ≠0 := fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z)
  have ldn : δ^4*(b*c).derivative≠0 := mul_ne_zero (pow_ne_zero _ dn) un
  have e : δ^4*(b*c).derivative=(D.gj 2*b).derivative*U^4 := zero_P0_shifted_derivative S p0 y
  rcases matched with z|lt
  · change U=0 at z
    exact ldn (by rw [e,z,zero_pow (by decide : 4≠0),mul_zero])
  change δ.rootMultiplicity x<U.rootMultiplicity x at lt
  have rn : (D.gj 2*b).derivative*U^4≠0 := e ▸ ldn
  have Un : U≠0 := fun z => rn (by simp [z])
  have eq := congrArg (Polynomial.rootMultiplicity x) e
  rw [rootMultiplicity_mul ldn,rootMultiplicity_mul rn,root_pow δ dn,root_pow U Un,
    rootMultiplicity_eq_zero u,add_zero] at eq
  omega


private theorem leading_unit_of_nonzero_slope_fibre {D : KerD45Data}
    (i : I) (one : D.k i=1)
    (fibre : D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (bz : (D.gj 1).eval (BinaryIRSProfile.domain i)=0) :
    (D.gj 2).eval (BinaryIRSProfile.domain i)≠0 := by
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  intro az
  change (D.gj 2).eval x=0 at az
  change (D.gj 1).eval x=0 at bz
  have e := (D.local_biMult_f0_f1 i).2 0 0 (by rw [one]; decide)
  rw [←shifted_constant,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero] at e
  change (D.f1.eval (C y)).eval x=0 at e
  have form : D.f1.eval (C y)=(D.gj 2)*(C y)^4+(D.gj 1)*(C y)^2+D.gj 0 := by
    rw [D.f1_eq_sum,Fin.sum_univ_three]
    simp [eval_add,eval_mul,eval_C,eval_pow,eval_X]
    ring
  rw [form,eval_add,eval_add,eval_mul,eval_mul,az,bz,zero_mul,zero_mul,zero_add,zero_add] at e
  apply fibre
  change D.f1.map (evalRingHom x)=0
  rw [D.f1_eq_sum,Fin.sum_univ_three]
  simp [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_C,Polynomial.coe_evalRingHom,az,bz,e]

theorem order_one_double_of_zero_P0_nonzero_fibre {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0=0) (i : I) (one : D.k i=1)
    (fibre : D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (pure : (D.gj 1).eval (BinaryIRSProfile.domain i)=0 → ∃ R T : E,
      (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
        (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    : (X-C (BinaryIRSProfile.domain i))^2∣D.f1.eval (C (D.y i)) := by
  by_cases b : (D.gj 1).eval (BinaryIRSProfile.domain i)=0
  · obtain ⟨R,T,normal⟩ := pure b
    exact order_one_double_of_fourth_normal_form S i one
      (leading_unit_of_nonzero_slope_fibre i one fibre b) R T normal
  · exact order_one_double_of_zero_P0 S p0 i one b












end ProximityPrize.SubmissionBinaryLower.B6407OrderOneProfile
