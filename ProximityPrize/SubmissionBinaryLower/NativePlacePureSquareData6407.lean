import ProximityPrize.SubmissionBinaryLower.NativePlaceSquareBranch6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaNativeBudgets6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceRationalContact6407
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
    (gate : 7*D.W_F+2097152+8<8*(D.n2+D.n3)+23*wY + min (8*D.n3) (D.W_F-5242874))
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
