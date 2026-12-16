import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceSquareBranch6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNativeBudgets6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceRationalContact6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHighThreeProfile6407

-- Source unit NativePlacePureSquareData6407.lean
section UnitOfNativePlacePureSquareData6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data
open B6407Table4Common.KerD45Syzygy B6407Table4K B6407ZeroP0TowerDegrees
open B6407TerminalResultant B6407ExteriorNative B6407ExteriorHasse B6407ProfileTowerMinors B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1900000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X

structure NativePureSquareData {D : KerD45Data} (S : KerD45Syzygy D) (p q r : K[X]) where
  R : E
  rootK : E
  R_ne : R≠0
  rootK_ne : rootK≠0
  q_form : (planeMap q)^2=planeMap (C (Ndom.coeff 1))*nativeBetaCoefficient D
  centre : planeMap r=planeMap q*(planeValue S)^2
  det : (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2
  root_form : ∃ gamma : K, gamma^4=Ndom.coeff 1 ∧ rootK=planeMap (D.gj 2)*(planeMap (C gamma)*R)^2
  quartic : planeMap (D.gj 0)=planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2+
    planeMap (D.gj 2)*(planeMap Ndom)^3*R^4
  resultant_eq : planeMap D.ResY*planeMap (D.gj 2)*planeMap (C (Ndom.coeff 1))=
    (planeMap Ndom)^11*rootK^10

theorem native_pure_square_data {D : KerD45Data} (S : KerD45Syzygy D) (p0 : S.P0=0)
    (gate : FourthForm47 D)
    (p q r : K[X]) (qn : q≠0) (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (flat : rationalDerivative (nativeBetaCoefficient D)=0) : Nonempty (NativePureSquareData S p q r) := by
  obtain ⟨R,rootK,Rn,Kn,qForm,normal,centre,det,kform⟩ :=
    native_zero_P0_square_normal_form S p0 gate p q r qn p2 q2 r2 flat
  have an : planeMap (D.gj 2)≠0 := fun z => D.g2_ne_zero
    ((IsFractionRing.injective K[X] E) (by simpa using z))
  have h := (div_eq_iff an).mp normal
  have res := mapped_native_resultant S (planeMap p) (planeMap q) (planeMap r) (planeMap Ndom) (rootK^2)
    (by rw [←p2,map_pow]) (by rw [←q2,map_pow]) (by rw [←r2,map_pow]) det
  have Remainder : planeMap D.ResY*planeMap (D.gj 2)*planeMap (C (Ndom.coeff 1))=
      (planeMap Ndom)^11*rootK^10 := by
    obtain ⟨gamma,gamma4,shape⟩ := kform
    have scalar : (planeMap (C gamma))^4=planeMap (C (Ndom.coeff 1)) := by rw [←map_pow,←map_pow,gamma4]
    rw [res,h,shape,←scalar]
    ring
  refine ⟨⟨R,rootK,Rn,Kn,qForm,centre,det,kform,?_,Remainder⟩⟩
  rw [(mapped_native_contact_forms S).1] at h
  simp only [quartic,eval_add,eval_mul,eval_X,eval_C,eval_pow] at h
  linear_combination h - CharTwo.two_eq_zero (R:=E)*
    (planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2)


theorem NativePureSquareData.q_degree {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}
    (data : NativePureSquareData S p q r) (bn : D.gj 1≠0) (qn : q≠0) :
    2*(q.natDegree : ℤ)=((D.gj 2).natDegree : ℤ)+(D.gj 1).natDegree-2097152 := by
  have nz (f : K[X]) (hn : f≠0) : planeMap f≠0 := fun z => hn
    ((IsFractionRing.injective K[X] E) (by simpa using z))
  have mn : Ndom≠0 := fun z => by have h := locator_degree; rw [z,natDegree_zero] at h; omega
  have p := congrArg spatialDegree data.q_form
  unfold nativeBetaCoefficient at p
  rw [spatialDegree_pow (nz _ qn),spatialDegree_mul (nz _ (C_ne_zero.mpr locator_structure.2.1))
    (div_ne_zero (nz _ (mul_ne_zero D.g2_ne_zero bn)) (nz _ mn)),
    spatialDegree_div (nz _ (mul_ne_zero D.g2_ne_zero bn)) (nz _ mn),spatialDegree_algebraMap,
    spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,
    natDegree_mul D.g2_ne_zero bn,locator_degree] at p
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,zero_add,Nat.cast_add] at p
  exact p

theorem NativePureSquareData.table4B_degree_links {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}
    (data : NativePureSquareData S p q r) (p0 : S.P0=0) (m21 : S.M21≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    let tbl := mkKerD45KData S p0 m21
    q.natDegree+2*S.D2.natDegree=
      5*((S.p.comp (X^2)).natDegree/2)+tbl.K1.natDegree+tbl.Lam1.natDegree ∧
    spatialDegree data.rootK+2097152=
      ((S.p.comp (X^2)).natDegree/2:ℕ)+tbl.Lam1.natDegree+tbl.M0s.natDegree := by
  let tbl := mkKerD45KData S p0 m21
  refine ⟨natDegree_q tbl q qn q2,?_⟩
  have d := native_rootK_degree_Q2 S data.rootK data.rootK_ne data.det p2 q2 r2
  have f := congrArg natDegree tbl.hQ2_fac
  rw [natDegree_pow,natDegree_mul tbl.hLam1_ne tbl.hM0s_ne] at f
  have δ := natDegree_comp_X_sq S.p
  change spatialDegree data.rootK+2097152=
    ((S.p.comp (X^2)).natDegree/2:ℕ)+tbl.Lam1.natDegree+tbl.M0s.natDegree
  omega

theorem native_plane_coefficient_derivative {D : KerD45Data} (S : KerD45Syzygy D) (j : Fin 3) :
    rationalDerivative (planeMap (D.gj j)*planeValue S)=planeMap ((D.Pj j).comp (X^2)) := by
  let δ := S.p.comp (X^2)
  have dn : δ≠0 := fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z)
  have non : planeMap δ≠0 := fun z => dn ((IsFractionRing.injective K[X] E) (by simpa using z))
  change rationalDerivative (planeMap (D.gj j)*(planeMap S.R/planeMap δ))=_
  rw [←mul_div_assoc,←map_mul,rationalDerivative_div _ _ non,rationalDerivative_algebraMap,
    rationalDerivative_algebraMap,show δ.derivative=0 from derivative_comp_square S.p,
    map_zero,mul_zero,add_zero,syzygy_derivative S j,map_mul]
  field_simp <;> ring

theorem native_plane_wronskian_product {D : KerD45Data} (S : KerD45Syzygy D) (i j : Fin 3) :
    planeMap (D.gj i*D.gj j).derivative*planeValue S =
      planeMap (D.gj i*(D.Pj j).comp (X^2)+D.gj j*(D.Pj i).comp (X^2)) := by
  have h (k : Fin 3) : planeMap (D.gj k).derivative*planeValue S+
      planeMap (D.gj k)*rationalDerivative (planeValue S)=planeMap ((D.Pj k).comp (X^2)) := by
    have e := native_plane_coefficient_derivative S k
    rw [rationalDerivative_mul,rationalDerivative_algebraMap] at e
    exact e
  rw [derivative_mul,map_add,map_add,map_mul,map_mul,map_mul,map_mul]
  linear_combination (planeMap (D.gj j))*h i+(planeMap (D.gj i))*h j-
    CharTwo.two_eq_zero (R:=E)*planeMap (D.gj i)*planeMap (D.gj j)*rationalDerivative (planeValue S)

theorem NativePureSquareData.resultant_orders {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}
    (data : NativePureSquareData S p q r) (x : L) :
    let j := algebraMap K L
    (((D.ResY.map j).rootMultiplicity x) : ℤ)+((D.gj 2).map j).rootMultiplicity x=
      11*((Ndom.map j).rootMultiplicity x : ℤ)+10*ord x (extend j data.rootK) := by
  dsimp only
  let j := algebraMap K L
  let castP := algebraMap L[X] (FractionRing L[X])
  have nz (P : K[X]) (Pn : P≠0) : castP (P.map j)≠0 := by
    intro z
    apply Pn
    apply Polynomial.map_injective j j.injective
    rw [Polynomial.map_zero]
    apply IsFractionRing.injective L[X] (FractionRing L[X])
    rw [map_zero]
    exact z
  have mn : Ndom≠0 := fun z => by have h := locator_degree; rw [z,natDegree_zero] at h; omega
  have a := nz _ D.g2_ne_zero
  have r := nz _ D.ResY_ne_zero
  have lam := nz _ (C_ne_zero.mpr locator_structure.2.1)
  have Kn := (_root_.map_ne_zero (extend j)).mpr data.rootK_ne
  have e := congrArg (extend j) data.resultant_eq
  simp only [map_mul,map_pow,extend_algebraMap] at e
  have u := congrArg (ord x) e
  rw [ord_mul _ (mul_ne_zero r a) lam,ord_mul _ r a,
    ord_mul _ (pow_ne_zero 11 (nz _ mn)) (pow_ne_zero 10 Kn),ord_pow _ (nz _ mn),ord_pow _ Kn] at u
  simp only [castP,ord_algebraMap,Polynomial.map_C,rootMultiplicity_C,Nat.cast_ofNat,Nat.cast_zero,add_zero] at u
  exact u


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlacePureSquareData6407

-- Source unit NativePlaceNonzeroSquareContacts6407.lean
section UnitOfNativePlaceNonzeroSquareContacts6407
set_option Elab.async false

-- merged module NativePlaceNonzeroSquareData6407
section Merged_NativePlaceNonzeroSquareData6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open B6407ProfileTowerMinors B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6300

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X

private theorem planeMap_ne_zero (a : K[X]) (an : a≠0) : planeMap a≠0 :=
  fun e => an ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))

private theorem map_locator_ne_zero : planeMap Ndom≠0 := by
  apply planeMap_ne_zero
  intro e
  have d := locator_degree
  rw [e,natDegree_zero] at d
  omega

/-- The square coefficient branch has the actual Wronskian relation
`lamab=Mq²`, including when the derivative of the Wronskian itself vanishes. -/
theorem native_square_middle_wronskian {D : KerD45Data} (q : K[X])
    (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (flat : rationalDerivative (nativeBetaCoefficient D)=0) :
    C (Ndom.coeff 1)*(D.gj 2*D.gj 1)=Ndom*q^2 := by
  let M := planeMap Ndom
  let f := nativeBetaCoefficient D
  have p : planeMap (D.gj 2*D.gj 1)=M*f := by
    unfold f nativeBetaCoefficient M
    calc
      _ = (planeMap (D.gj 2*D.gj 1)/planeMap Ndom)*planeMap Ndom :=
        (div_mul_cancel₀ _ map_locator_ne_zero).symm
      _ = _ := mul_comm _ _
  have e := congrArg rationalDerivative p
  rw [rationalDerivative_algebraMap,←q2,rationalDerivative_mul,flat,mul_zero,add_zero] at e
  change planeMap (q^2)=rationalDerivative (planeMap Ndom)*f at e
  rw [rationalDerivative_algebraMap,locator_structure.1] at e
  apply IsFractionRing.injective K[X] E
  change planeMap (C (Ndom.coeff 1)*(D.gj 2*D.gj 1))=planeMap (Ndom*q^2)
  rw [map_mul planeMap (C (Ndom.coeff 1)) _,map_mul planeMap Ndom _, p, e]
  change planeMap (C (Ndom.coeff 1))*(planeMap Ndom*f)=
    planeMap Ndom*(planeMap (C (Ndom.coeff 1))*f)
  ring

structure NativeNonzeroSquareData {D : KerD45Data} (S : KerD45Syzygy D) (p q r : K[X]) where
  R : E
  T : E
  polar : E
  determinant : E
  gamma : K
  gamma4 : gamma^4=Ndom.coeff 1
  T_ne : T≠0
  q_square : C (Ndom.coeff 1)*(D.gj 2*D.gj 1)=Ndom*q^2
  normal : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
    (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4
  polar_eq : polar=planeMap (D.gj 2)*(planeMap (C gamma)*R)^2
  line : planeMap q*planeValue S+planeMap p=planeMap Ndom*polar
  determinant_eq : determinant=planeMap q*T+polar
  determinant_sq : (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*determinant^2
  centre : planeMap q*(planeValue S)^2+planeMap r=planeMap q*(planeMap Ndom)^2*T^2

private theorem square_quartic_companion {F : Type*} [Field F] [CharP F 2]
    (a b c M lam p q r v R T : F) (an : a≠0)
    (middle : lam*(a*b)=M*q^2) (wr : a*r^2+b*p^2+c*q^2=0)
    (normal : (a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4)
    (line : (q*v+p)^2=lam*M^2*a^2*R^4) :
    (q*v^2+r)^2=(q*M^2*T^2)^2 := by
  have form : a*v^4+b*v^2+c=a*(M^3*R^4+M^4*T^4) := (div_eq_iff an).mp normal |>.trans (mul_comm _ _)
  have e : a*(q*v^2+r)^2=q^2*(a*v^4+b*v^2+c)+b*(q*v+p)^2 := by
    rw [add_pow_char _ _ 2,add_pow_char _ _ 2]
    linear_combination wr-(b*p^2+c*q^2+b*q^2*v^2)*CharTwo.two_eq_zero (R:=F)
  rw [form,line] at e
  have z : b*(lam*M^2*a^2*R^4)=a*q^2*M^3*R^4 := by
    calc
      _ = lam*(a*b)*(M^2*a*R^4) := by ring
      _ = _ := by rw [middle]; ring
  rw [z] at e
  apply mul_left_cancel₀ an
  linear_combination e+(a*q^2*M^3*R^4)*CharTwo.two_eq_zero (R:=F)

/-- Obtain the genuine fourth-power plane and polar functions on the
nonzero-P₀ square coefficient branch. -/
theorem native_nonzero_square_data {D : KerD45Data} (S : KerD45Syzygy D) (p0 : S.P0≠0)
    (gate : FourthForm47 D)
    (p q r : K[X]) (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (flat : rationalDerivative (nativeBetaCoefficient D)=0) :
    Nonempty (NativeNonzeroSquareData S p q r) := by
  let a := planeMap (D.gj 2)
  let b := planeMap (D.gj 1)
  let c := planeMap (D.gj 0)
  let M := planeMap Ndom
  let v := planeValue S
  let lam := planeMap (C (Ndom.coeff 1))
  have an : a≠0 := planeMap_ne_zero _ D.g2_ne_zero
  have sq : FourthSquare47 D := by
    unfold FourthSquare47
    rw [←q2]
    exact native_square_middle_wronskian q q2 flat
  obtain ⟨R,T,norm⟩ := native_fourth_normal_form_of_47 S gate (Or.inr sq)
  obtain ⟨γ,hγ,raw⟩ := native_normalized_plane_fourth S p q p2 q2 R T norm
  let J := a*(planeMap (C γ)*R)^2
  have line : planeMap q*v+planeMap p=M*J := by
    dsimp only [v,M,J,a]
    rw [←mul_assoc]
    exact raw
  have g : (planeMap (C γ))^4=lam := by rw [←map_pow,←C_pow,hγ]
  have l2 : (planeMap q*v+planeMap p)^2=lam*M^2*a^2*R^4 := by
    rw [line]
    unfold J
    rw [mul_pow,mul_pow,←pow_mul,mul_pow,g]
    ring
  have middleP := native_square_middle_wronskian q q2 flat
  have middle : lam*(a*b)=M*(planeMap q)^2 := by
    simpa only [lam,a,b,M,map_mul,map_pow] using congrArg planeMap middleP
  have wr : a*(planeMap r)^2+b*(planeMap p)^2+c*(planeMap q)^2=0 := by
    simpa only [a,b,c,map_add,map_mul,map_pow,map_zero] using congrArg planeMap
      (polynomial_wronskian_relation (D.gj 2) (D.gj 1) (D.gj 0) p q r p2 q2 r2)
  have form : (a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4 := by
    rw [(mapped_native_contact_forms S).1] at norm
    simpa only [quartic,eval_add,eval_mul,eval_X,eval_C,eval_pow] using norm
  have ctr : planeMap q*v^2+planeMap r=planeMap q*M^2*T^2 := by
    have eq := square_quartic_companion a b c M lam (planeMap p) (planeMap q) (planeMap r) v R T
      an middle wr form l2
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim id (fun h => h.trans (CharTwo.neg_eq _))
  have Tn : T≠0 := by
    intro h
    let e : E := (planeMap r+planeMap q*v^2)/M^2
    have en : e=0 := by
      unfold e
      rw [add_comm,ctr,h,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_div]
    have z := mapped_native_shifted_minor S (planeMap q) (planeMap r) M e
      map_locator_ne_zero (by rw [←map_pow,q2]) (by rw [←map_pow,r2]) rfl
    simp only [en,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at z
    exact planeMap_ne_zero _ (mt (comp_X_sq_eq_zero_iff _).mp p0) z.symm
  let κ := planeMap q*T+J
  have det : (planeMap p)^2+planeMap q*planeMap r=M^2*κ^2 := by
    have e := congrArg (fun x : E => x^2) line
    rw [add_pow_char _ _ 2,mul_pow,mul_pow] at e
    have cl := congrArg (planeMap q * ·) ctr
    unfold κ
    rw [add_pow_char _ _ 2,mul_pow]
    linear_combination cl+e-((planeMap q)^2*v^2)*CharTwo.two_eq_zero (R:=E)
  exact ⟨⟨R,T,J,κ,γ,hγ,Tn,middleP,norm,rfl,line,rfl,det,ctr⟩⟩


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativePlaceNonzeroSquareData6407

-- merged module NativePlaceNonzeroSquareLocal6407
section Merged_NativePlaceNonzeroSquareLocal6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6200

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]

local notation "E" => FractionRing F[X]

private theorem derivative_zero_rat : rationalDerivative (0:E)=0 := by
  rw [←map_zero (algebraMap F[X] E),rationalDerivative_algebraMap,derivative_zero,map_zero]



private theorem add_right_twice (a b : E) : a+b+b=a := by
  rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]


/-- For a flat middle Wronskian, the leading derivative controls any pole
whose translate term has strictly larger order. -/
theorem square_polar_leading_order (x : F) {a q py M J V : E}
    (an : a≠0) (qn : q≠0) (jn : J≠0)
    (line : q*V+py=M*J) (flat : rationalDerivative (a*J/q)=0)
    (mdn : rationalDerivative M≠0) (mdUnit : ord x (rationalDerivative M)=0)
    (contact : rationalDerivative (a*V)=0 ∨ 0≤ ord x (rationalDerivative (a*V)))
    (higher : py=0 ∨ ord x J< ord x py-1) :
    0≤ ord x a+ord x J-ord x q := by
  let w := a*J/q
  have wn : w≠0 := div_ne_zero (mul_ne_zero an jn) qn
  have eq : a*V=a*py/q+M*w := by
    have rel : q*V=M*J+py := by rw [←line,add_right_twice]
    unfold w
    rw [←mul_div_assoc M (a*J) q,←add_div,eq_div_iff qn]
    linear_combination a*rel
  have ed : rationalDerivative (a*V)=rationalDerivative (a*py/q)+rationalDerivative M*w := by
    rw [eq,rationalDerivative_add,rationalDerivative_mul,show rationalDerivative w=0 from flat,
      mul_zero,add_zero]
  have zon := mul_ne_zero mdn wn
  have zo : ord x (rationalDerivative M*w)=ord x a+ord x J-ord x q := by
    rw [ord_mul x mdn wn,mdUnit,zero_add]
    unfold w
    rw [ord_div x (mul_ne_zero an jn) qn,ord_mul x an jn]
  by_cases h : rationalDerivative (a*py/q)=0
  · rw [ed,h,zero_add] at contact
    simpa only [zo] using contact.resolve_left zon
  have pn : py≠0 := fun z => h (by rw [z,mul_zero,zero_div,derivative_zero_rat])
  have d := rational_derivative_lower_order x (div_ne_zero (mul_ne_zero an pn) qn) h
  rw [ord_div x (mul_ne_zero an pn) qn,ord_mul x an pn] at d
  have p := higher.resolve_left pn
  have order : ord x (rationalDerivative M*w)< ord x (rationalDerivative (a*py/q)) := by
    rw [zo]
    omega
  have min := ord_add_of_lt x zon h order
  rw [ed,add_comm] at contact
  simpa only [min.2,zo] using contact.resolve_left min.1

theorem polar_line_order (x : F) {q py M J V : E}
    (qn : q≠0) (mn : M≠0) (jn : J≠0) (line : q*V+py=M*J)
    (higher : py=0 ∨ ord x M+ord x J< ord x py) :
    V≠0 ∧ ord x V=ord x M+ord x J-ord x q := by
  have rel : q*V=M*J+py := by rw [←line,add_right_twice]
  have mjn := mul_ne_zero mn jn
  have main : q*V≠0 ∧ ord x (q*V)=ord x M+ord x J := by
    by_cases pn : py=0
    · rw [rel,pn,add_zero,ord_mul x mn jn]
      exact ⟨mjn,rfl⟩
    have hi := higher.resolve_left pn
    have m := ord_add_of_lt x mjn pn (by rw [ord_mul x mn jn]; exact hi)
    rw [rel]
    exact ⟨m.1,m.2.trans (ord_mul x mn jn)⟩
  have vn := right_ne_zero_of_mul main.1
  have e := main.2
  rw [ord_mul x qn vn] at e
  exact ⟨vn,by omega⟩



end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativePlaceNonzeroSquareLocal6407

-- merged module NativePlaceNonzeroSquareContacts6407
section Merged_NativePlaceNonzeroSquareContacts6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open B6407Table4NonK B6407HighThreeProfile B6407ExteriorHasse B6401Params
open B6401ContactKerD B6401KerDOrders
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 6300

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

theorem square_polar_ord_zero {F : Type*} [Field F] (x : F) :
    ord x (0 : FractionRing F[X])=0 := by
  rw [←map_zero (algebraMap F[X] (FractionRing F[X])),ord_algebraMap,rootMultiplicity_zero,Nat.cast_zero]

theorem rationalDerivative_extend {F L : Type*} [Field F] [Field L] [CharP F 2] [CharP L 2]
    [PerfectRing F 2] [PerfectRing L 2] (j : F→+*L) (v : FractionRing F[X]) :
    rationalDerivative (extend j v)=extend j (rationalDerivative v) := by
  obtain ⟨p,d,dn,e⟩ := IsFractionRing.div_surjective F[X] v
  have den := nonZeroDivisors.ne_zero dn
  have mon : algebraMap F[X] (FractionRing F[X]) d≠0 :=
    fun z => den ((IsFractionRing.injective F[X] (FractionRing F[X])) (by simpa using z))
  have md : algebraMap L[X] (FractionRing L[X]) (d.map j)≠0 := by
    rw [←extend_algebraMap]
    exact (_root_.map_ne_zero (extend j)).mpr mon
  rw [←e,map_div₀,extend_algebraMap,extend_algebraMap,
    rationalDerivative_fraction _ _ md,rationalDerivative_fraction _ _ mon,
    map_div₀,map_pow,extend_algebraMap,extend_algebraMap,←Polynomial.map_mul,←derivative_map]


theorem native_square_plane_q_product {D : KerD45Data} (S : KerD45Syzygy D)
    (q : K[X]) (q2 : q^2=(D.gj 2*D.gj 1).derivative) (y : K) :
    let v := planeValue S+planeMap (C y)
    (planeMap q)^2*v=
      planeMap (D.gj 2)*rationalDerivative (planeMap (D.gj 1)*v)+
      planeMap (D.gj 1)*rationalDerivative (planeMap (D.gj 2)*v) := by
  dsimp only
  rw [←map_pow,q2,derivative_mul,map_add,map_mul,map_mul,
    rationalDerivative_mul,rationalDerivative_mul,rationalDerivative_algebraMap,
    rationalDerivative_algebraMap]
  linear_combination
    -(planeMap (D.gj 2)*planeMap (D.gj 1)*rationalDerivative (planeValue S+planeMap (C y)))*
      CharTwo.two_eq_zero (R:=E)

theorem native_high_shifted_contacts {D : KerD45Data} (S : KerD45Syzygy D)
    (i : I) (small : D.k i≤3) :
    let x := BinaryIRSProfile.domain i
    let y := D.y i
    let V := planeValue S+planeMap (C y)
    (rationalDerivative (planeMap (D.gj 2)*V)=0 ∨
      (2*D.k i-4:ℕ)≤ ord x (rationalDerivative (planeMap (D.gj 2)*V))) ∧
    (rationalDerivative (planeMap (D.gj 1)*V)=0 ∨
      (2*D.k i-2:ℕ)≤ ord x (rationalDerivative (planeMap (D.gj 1)*V))) := by
  let x := BinaryIRSProfile.domain i
  let y := C (D.y i)
  let δ := S.p.comp (X^2)
  let U := S.R+δ*y
  let V := planeValue S+planeMap y
  have dn : δ≠0 := fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z)
  have v : V=planeMap U/planeMap δ := by
    unfold V U
    change planeMap S.R/planeMap δ+planeMap y=_
    rw [map_add,map_mul,add_div]
    field_simp [nz _ dn] <;> ring
  have j : (X-C x)^8∣y-C (D.y i) := by
    unfold y
    rw [sub_self]
    exact dvd_zero _
  obtain ⟨_,db,da⟩ := native_derivative_contacts_of_flat_lift S i (by omega) y derivative_C j
  constructor
  · change rationalDerivative (planeMap (D.gj 2)*V)=0 ∨
      (2*D.k i-4:ℕ)≤ ord x (rationalDerivative (planeMap (D.gj 2)*V))
    rw [v,←mul_div_assoc,←map_mul]
    exact rational_derivative_contact_of_dvd x (D.gj 2*U) δ dn (derivative_comp_square _) _ da
  · change rationalDerivative (planeMap (D.gj 1)*V)=0 ∨
      (2*D.k i-2:ℕ)≤ ord x (rationalDerivative (planeMap (D.gj 1)*V))
    rw [v,←mul_div_assoc,←map_mul]
    exact rational_derivative_contact_of_dvd x (D.gj 1*U) δ dn (derivative_comp_square _) _ db

theorem native_shifted_slope_contact {D : KerD45Data} (i : I) :
    (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣D.f1.eval (C (D.y i)) := by
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  have shift : (D.f1.eval (C y)).comp (C x+X)=(shiftBi x y D.f1).coeff 0 := by
    rw [coeff_zero_eq_eval_zero]
    unfold shiftBi
    rw [eval_comp,eval_add,eval_C,eval_X,add_zero]
    have e := (Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=D.f1) (C y)).symm
    simpa only [coe_compRingHom,C_comp] using e
  apply pow_dvd_of_shift_coeff_zero
  intro n hn
  rw [shift]
  exact (D.local_biMult_f0_f1 i).2 n 0 (by omega)

theorem native_high_shifted_wronskian_orders {D : KerD45Data} (i : I) (hi : 2≤ D.k i)
    (p q r : K[X]) (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    let x := BinaryIRSProfile.domain i
    let y := C (D.y i)
    let P := p+q*y
    let R := r+q*y^2
    (P=0 ∨ 1≤ P.rootMultiplicity x) ∧ (R=0 ∨ 1≤ R.rootMultiplicity x) := by
  let x := BinaryIRSProfile.domain i
  let y := C (D.y i)
  let P := p+q*y
  let R := r+q*y^2
  let c := D.f1.eval y
  obtain ⟨pe,re⟩ := native_shifted_wronskians p q r y p2 q2 r2
  have cost (a u : K[X]) (u2 : u^2=(a*c).derivative) :
      u=0 ∨ 1≤ u.rootMultiplicity x := by
    by_cases un : u=0
    · exact Or.inl un
    have dn : (a*c).derivative≠0 := fun z => pow_ne_zero 2 un (u2.trans z)
    have acn : a*c≠0 := fun z => dn (by rw [z,derivative_zero])
    have d : (X-C x)^3∣a*c := dvd_mul_of_dvd_right
      ((pow_dvd_pow _ (by omega : 3≤2*D.k i-1)).trans (native_shifted_slope_contact i)) _
    have t := (le_rootMultiplicity_iff acn).mpr d
    have lower := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (a*c) x dn
    rw [←u2,pow_two,rootMultiplicity_mul (mul_ne_zero un un)] at lower
    exact Or.inr (by omega)
  exact ⟨cost (D.gj 2) P pe,cost (D.gj 1) R re⟩



end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativePlaceNonzeroSquareContacts6407
end UnitOfNativePlaceNonzeroSquareContacts6407
