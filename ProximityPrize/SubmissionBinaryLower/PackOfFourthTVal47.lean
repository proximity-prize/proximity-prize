import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveRes47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTwinEndLoc47
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonzeroSquareMass6407

-- Source unit FourthTVander47.lean
section UnitOfFourthTVander47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace T47
open Matrix

theorem solve {n:ℕ} (a b p:Fin n→ K[X]) (t:K[X])
    (cop:∀i j,i≠j → IsCoprime t (a j*b i-a i*b j))
    (h:∀i,t∣(projVandermonde a b i ⬝ᵥ p)) (j:Fin n) : t∣p j := by
  let M:=projVandermonde a b
  have d:IsCoprime t M.det := by
    rw [show M=projVandermonde a b from rfl,det_projVandermonde]
    exact IsCoprime.prod_right (fun i _=>IsCoprime.prod_right
      (fun j hj=>cop i j (ne_of_lt (Finset.mem_Ioi.mp hj))))
  choose c e using h
  have v:M *ᵥ p=t • c:=funext e
  have w:=congrArg (fun r=>M.adjugate *ᵥ r) v
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,
    Matrix.one_mulVec,Matrix.mulVec_smul] at w
  exact d.dvd_of_dvd_mul_left ⟨_,congrFun w j⟩

def row (t A B c M₁ M₂:K[X]) : Fin 7→ K[X] :=
  ![0,t^4*(t.derivative*c),t^4*M₁,t^4*(t.derivative*B),t^2*M₂,t^4*(t.derivative*A),0]

theorem divis (D:KerD45Data) (t A B:K[X]) (a b:Fin 7→ K[X]) (i:Fin 7)
    (pa:D.gj 2=t^4*A) (pb:D.gj 1=t^2*B) (graph:liftC D (a i) (b i*t)=0) :
    t^5 ∣ (projVandermonde a b i ⬝ᵥ row t A B (D.gj 0) (Mi D 1) (Mi D 2)) := by
  have e : (projVandermonde a b i ⬝ᵥ row t A B (D.gj 0) (Mi D 1) (Mi D 2)) =
     t^4*(t.derivative*D.gj 0)*(a i)*(b i)^5+t^4*Mi D 1*(a i)^2*(b i)^4+
     t^4*(t.derivative*B)*(a i)^3*(b i)^3+t^2*Mi D 2*(a i)^4*(b i)^2+
     t^4*(t.derivative*A)*(a i)^5*(b i) := by
    norm_num [row,dotProduct,Fin.sum_univ_succ,projVandermonde_apply,Fin.rev]
    <;> ring
  rw [e]
  refine ⟨-(Mi D 0*(b i)^6*t+(D.gj 0).derivative*a i*(b i)^5+
    B.derivative*(a i)^3*(b i)^3+A.derivative*(a i)^5*b i+
    ((a i).derivative*b i+a i*(b i).derivative)*(A*(a i)^4+B*(a i)^2*(b i)^2+D.gj 0*(b i)^4)),?_⟩
  simp only [liftC,liftF,liftH,pa,pb,derivative_mul,derivative_fourth,derivative_square] at graph
  linear_combination graph

end T47

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthTVander47

-- Source unit FourthTPrice47.lean
section UnitOfFourthTPrice47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
theorem ncomp (hq:q=1∨q=2) (rt:IsCoprime (p.r u.z) v.t) {a b:K} (ne:a≠b) :
    IsCoprime v.t (u.numer a*p.r b-u.numer b*p.r a) := by
  have ee : u.numer a*p.r b-u.numer b*p.r a=p.r u.z*u.det47 a b := by
    apply mul_right_cancel₀ v.tn
    rw [sub_eq_add_neg,CharTwo.neg_eq,add_mul,mul_assoc,mul_assoc]
    exact (u.detspec a b).trans (by unfold denom;ring)
  rw [ee]
  apply rt.symm.mul_right
  have h : IsUnit (C (a^q)+C (b^q)) := by
    have e:=(zc47_unit hq ne)
    unfold zc47 at e
    rw [sub_eq_add_neg,CharTwo.neg_eq,←add_pow_char _ _ 2,pow_two] at e
    exact isUnit_of_mul_isUnit_left e
  have c:IsCoprime v.t (C (a^q)+C (b^q)) := by
    obtain ⟨x,hx⟩:=isUnit_iff_exists_inv.mp h
    exact ⟨0,x,by rw [zero_mul,zero_add,mul_comm,hx]⟩
  have e:u.det47 a b=(C (a^q)+C (b^q))*v.V+v.t*(w.P a*p.r b+w.P b*p.r a) := by
    unfold det47 denom
    change _+((C (a^q)+C (b^q))*v.V)=_
    ring
  rw [e]
  exact (c.mul_right v.cop).add_mul_left_right _
theorem tcharges47 (x:Pin f w g P Az) (hq:q=1∨q=2) (rt:IsCoprime (p.r u.z) v.t) :
    v.t^3∣w.M2 u.z ∧ v.t∣w.M1 u.z ∧ ∃A B:K[X],f.a u.z=v.t^4*A ∧ f.H*f.b u.z=v.t^2*B ∧
      v.t∣v.t.derivative*A ∧ v.t∣v.t.derivative*B ∧ v.t∣v.t.derivative*f.c u.z := by
  let d:=x.d u.z u.hz.mem
  obtain ⟨A,pa⟩ : v.t^4∣f.a u.z := by rw [j.ea _ u.hz.mem];exact dvd_mul_of_dvd_right v.at4 _
  obtain ⟨B,pb⟩ : v.t^2∣f.H*f.b u.z := by
    rw [p.br _ u.hz.mem]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (g_dvd v) _) _) _
  have l : 7≤ u.V.card:=le_trans (by decide) u.size
  let e : Fin 7 ↪ ↥u.V := (Fin.castLEEmb l).trans (Fintype.equivFinOfCardEq (Fintype.card_coe u.V)).symm.toEmbedding
  let z:=fun l:Fin 7=>(e l).val
  let m:=fun l:Fin 7=>u.numer (z l)
  let n:=fun l:Fin 7=>p.r (z l)
  have cop (i l:Fin 7) (h:i≠l) : IsCoprime (v.t^5) (m l*n i-m i*n l) := by
    exact (u.ncomp hq rt (fun w=>h (e.injective (Subtype.ext w.symm)))).pow_left
  have ok (i:Fin 7) := T47.divis d.D v.t A B m n i
    ((x.a u.z u.hz.mem).symm.trans pa) ((x.b u.z u.hz.mem).symm.trans pb)
    ((x.cform p u.z u.hz.mem _ _).symm.trans (u.imagecon x (e i).property))
  have sols:=T47.solve m n _ _ cop ok
  have one (R:K[X]) (h:v.t^5∣v.t^4*R) : v.t∣R :=
    (mul_dvd_mul_iff_left (pow_ne_zero 4 v.tn)).mp (by rwa [←pow_succ])
  refine ⟨?_,?_,A,B,pa,pb,one _ (sols 5),one _ (sols 3),?_⟩
  · rw [x.m2 u.z u.hz.mem]
    exact (mul_dvd_mul_iff_left (pow_ne_zero 2 v.tn)).mp (by rw [←pow_add];exact sols 4)
  · rw [x.m1 u.z u.hz.mem]
    exact one _ (sols 2)
  · rw [x.c u.z u.hz.mem]
    exact one _ (sols 1)
end LinearJet.Pencil.Reduced.Equiv

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthTPrice47

-- Source unit FourthTClear47.lean
section UnitOfFourthTClear47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace Fibre47

theorem thole (D:KerD45Data) (i:I) (hk:2≤ D.k i) (t:K[X])
    (m1:t∣Mi D 1) (m2:t^3∣Mi D 2)
    (pa:t^4∣D.gj 2) (pb:t^2∣D.gj 1)
    (pr:∃W:K[X],(liftC D W 1).eval (BinaryIRSProfile.domain i)≠0)
    (zero:t.eval (BinaryIRSProfile.domain i)=0) : False := by
  let a:=BinaryIRSProfile.domain i
  let π:=X-C a
  have dt:π∣t := dvd_iff_isRoot.mpr zero
  have da:π^2∣D.gj 2:=(pow_dvd_pow_of_dvd dt 2).trans ((pow_dvd_pow _ (by decide : 2≤4)).trans pa)
  have db:π^2∣D.gj 1:=(pow_dvd_pow_of_dvd dt 2).trans pb
  have j:=jet_at47 D i hk (C (D.y i)) eval_C
  have dc:π^2∣D.gj 0 := by
    have r:=(pow_dvd_pow π (by decide : 2≤3)).trans j.1
    exact (dvd_add_left (dvd_mul_of_dvd_left da _)).mp
      ((dvd_add_left (dvd_mul_of_dvd_left db _)).mp r)
  have van (B:K[X]) (h:π^2∣B) : B.eval a=0∧B.derivative.eval a=0 := by
    obtain ⟨R,eq⟩:=h
    rw [eq,derivative_mul,derivative_square]
    simp [π]
  have i1:(Mi D 1).eval a=0 := dvd_iff_isRoot.mp (dt.trans m1)
  have i2:(Mi D 2).eval a=0 := dvd_iff_isRoot.mp (dt.trans ((dvd_pow_self _ (by decide : 3≠0)).trans m2))
  have s (W:K[X]) : (liftC D W 1).eval a=(Mi D 0).eval a := by
    simp only [liftC,liftH,liftF,eval_add,eval_mul,eval_pow,eval_one,
      (van _ da).1,(van _ db).1,(van _ dc).1,(van _ da).2,(van _ db).2,(van _ dc).2,i1,i2]
    ring
  obtain ⟨B,h⟩:=pr
  apply h
  rw [s,←s (C (D.y i))]
  exact (characterize D i _).mp (receiver D i (by omega)) _ eval_C

end Fibre47
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
theorem tclear47 (x:Pin f w g P Az) (hq:q=1∨q=2) (i:I) (hk:2≤ g.k i)
    (rt:IsCoprime (p.r u.z) v.t) : v.t.eval (BinaryIRSProfile.domain i)≠0 := by
  obtain ⟨m2,m1,A,B,pa,pb,_⟩:=u.tcharges47 x hq rt
  rw [x.m1 u.z u.hz.mem] at m1
  rw [x.m2 u.z u.hz.mem] at m2
  let d:=x.d u.z u.hz.mem
  exact Fibre47.thole d.D i (by rw [d.orders];exact hk) _ m1 m2
    ⟨A,(x.a u.z u.hz.mem).symm.trans pa⟩ ⟨B,(x.b u.z u.hz.mem).symm.trans pb⟩
    (Fibre47.witness d i u.V (le_trans (by decide) u.size))
end LinearJet.Pencil.Reduced.Equiv

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthTClear47

-- Source unit FourthTVal47.lean
section UnitOfFourthTVal47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Polynomial B6407Table4Common B6407TerminalResultant B6407NativePlace B6407NativePlace.Fourth47
open B6407NativePlace.Fourth47.Family47 B6407ExteriorNative B6407ExteriorHasse
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "ext" => extend (algebraMap K L)
local notation "ii" => algebraMap K L

private theorem meven (x:L) {p:K[X]} (f:p.derivative=0) : v4 ii x p%2=0 := by
  by_cases z:p=0
  · simp [v4,mult,z]
  obtain ⟨a,e⟩:=(derivative_eq_zero_iff_sq _).mp f
  have n:a≠0:=by intro u;simp [e,u] at z
  rw [e,vpow ii x n]
  norm_num

theorem miEven47 (D:KerD45Data) (x:L) (i:Fin 3) : ord x (ext (planeMap (Mi D i)))%2=0 := by
  rw [extended_polynomial_order]
  exact meven x (p:=Mi D i) (derivative_comp_square _)

private theorem paid (x:L) {t a:K[X]} (tn:t≠0) (an:a≠0) (h:t∣t.derivative*a) :
    v4 ii x t %2≤ v4 ii x a := by
  by_cases ev:v4 ii x t%2=0
  · rw [ev];exact vnn ii x a
  have nd:t.derivative≠0:=fun v=>ev (meven x v)
  have lo : 0< v4 ii x t := by have:=vnn ii x t;omega
  have nz: ((t.map ii).rootMultiplicity x:L)≠0 := by
    rw [Ne,CharP.cast_eq_zero_iff L 2]
    unfold v4 mult at ev
    omega
  have hi:=derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors
    (p:=t.map ii) (t:=x) ((vroot ii x tn).mp lo) (mem_nonZeroDivisors_of_ne_zero nz)
  have pay:=vdvd ii x (mul_ne_zero nd an) h
  rw [vmul ii x nd an] at pay
  unfold v4 mult at pay ev lo ⊢
  rw [←derivative_map] at pay
  omega

theorem tval47 (x:L) {t a b c m2 m1:K[X]} (tn:t≠0) (an:a≠0) (bn:b≠0)
    (m2ev:ord x (ext (planeMap m2))%2=0) (m1ev:ord x (ext (planeMap m1))%2=0)
    (charges : t^3∣m2 ∧ t∣m1 ∧ ∃A B:K[X], a=t^4*A ∧ b=t^2*B ∧ t∣t.derivative*A ∧
      t∣t.derivative*B ∧ t∣t.derivative*c) :
    let d:=ord x (ext (planeMap t))
    4*d+d%2 ≤ ord x (ext (planeMap a)) ∧ 2*d+d%2 ≤ ord x (ext (planeMap b)) ∧
      (c=0 ∨ d%2 ≤ ord x (ext (planeMap c))) ∧ (m2=0 ∨ 3*d+d%2 ≤ ord x (ext (planeMap m2))) ∧
      (m1=0 ∨ d+d%2 ≤ ord x (ext (planeMap m1))) := by
  have o (a:K[X]) : ord x (ext (planeMap a))=v4 ii x a := extended_polynomial_order x a
  simp only [o] at m2ev m1ev ⊢
  obtain ⟨d2,d1,A,B,rfl,rfl,ha,hb,hc⟩:=charges
  have nA:=right_ne_zero_of_mul an
  have nB:=right_ne_zero_of_mul bn
  rw [vmul ii x (pow_ne_zero 4 tn) nA,vmul ii x (pow_ne_zero 2 tn) nB,vpow ii x tn,vpow ii x tn]
  norm_num
  refine ⟨by have:=paid x tn nA ha;omega,by have:=paid x tn nB hb;omega,?_,?_,?_⟩
  · exact or_iff_not_imp_left.mpr fun n=>paid x tn n hc
  · apply or_iff_not_imp_left.mpr
    intro n
    have e:=vdvd ii x n d2
    rw [vpow ii x tn] at e
    norm_num at e
    omega
  · apply or_iff_not_imp_left.mpr
    intro n
    have e:=vdvd ii x n d1
    omega
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfFourthTVal47
