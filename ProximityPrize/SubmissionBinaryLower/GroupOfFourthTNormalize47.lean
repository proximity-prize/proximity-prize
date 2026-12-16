import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveRes47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTwinEndLoc47
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonzeroSquareMass6407
import ProximityPrize.SubmissionBinaryLower.FourthConPin47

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

-- Source unit FourthRoof47.lean
section UnitOfFourthRoof47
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
namespace LinearJet.Pencil.Reduced
namespace Roof47
variable (v:p.Reduced)

def gap (z y:K) := LinearJet.x q z+LinearJet.x q y
def mix (z y:K) := j.A*(gap (q:=q) z y)^2*v.V^4+
    f.H*p.g*v.t^2*v.V^2*p.r z^2*p.r y^2

theorem gapn (hq:q=1∨q=2) {y z:K} (ne:y≠z) : gap (q:=q) y z≠0 := by
  intro e
  have t:=congrArg (fun p:K[X]=>p^2) e
  unfold gap at t
  change (LinearJet.x q y+LinearJet.x q z)^2=0^2 at t
  rw [add_pow_char _ _ 2,zero_pow (by decide : 2≠0)] at t
  apply (zc47_unit hq ne).ne_zero
  rw [sub_eq_add_neg,CharTwo.neg_eq]
  exact t

theorem gapd (z y:K) : (gap (q:=q) z y).natDegree=0 :=
  Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by simp [LinearJet.x]))

theorem mixlow (hq:q=1∨q=2) {z y:K} (ne:z≠y)
    {d m:ℕ} (a:(p.r z).natDegree=d) (b:(p.r y).natDegree=d)
    (l:(j.Pz z).natDegree≤ m) (r:(j.Pz y).natDegree≤ m) :
    (mix v z y).natDegree≤4*d+4*v.t.natDegree+m := by
  have eq : gap (q:=q) z y^2*mix v z y=
      p.r y^4*v.t^4*j.Pz z+p.r z^4*v.t^4*j.Pz y := by
    have e:=v.pol z y
    rw [add_assoc] at e
    have u:=(eq_neg_of_add_eq_zero_right e).trans (CharTwo.neg_eq _)
    rw [←u]
    unfold mix LinearJet.Pencil.Reduced.u gap
    ring
  by_cases n:mix v z y=0
  · rw [n,natDegree_zero];omega
  apply (natDegree_le_of_dvd (dvd_mul_left _ (gap (q:=q) z y^2)) (mul_ne_zero
    (pow_ne_zero 2 (gapn hq ne)) n)).trans
  rw [eq]
  have c (w k:K) (s:(p.r w).natDegree=d) (h:(j.Pz k).natDegree≤ m) :
      (p.r w^4*v.t^4*j.Pz k).natDegree≤4*d+4*v.t.natDegree+m :=
    natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (by simp [s,natDegree_pow])) h)
  exact (natDegree_add_le _ _).trans (max_le (c y z b l) (c z y a r))

theorem cancel (z y w:K) :
    mix v z y*p.r w^2 + mix v z w*p.r y^2 = j.A*v.V^4*gap (q:=q) y w^2*p.r z^2 := by
  have eq:gap (q:=q) z y*p.r w+gap (q:=q) z w*p.r y=gap (q:=q) y w*p.r z := by
    unfold gap LinearJet.Pencil.r
    linear_combination (LinearJet.x q z*p.r₀+LinearJet.x q y*LinearJet.x q w*p.r₁)*
      CharTwo.two_eq_zero (R:=K[X])
  have e:=congrArg (fun q:K[X]=>q^2) eq
  change (_+_)^2=(_*_)^2 at e
  rw [add_pow_char _ _ 2] at e
  unfold mix
  linear_combination j.A*v.V^4*e+
    f.H*p.g*v.t^2*v.V^2*p.r z^2*p.r y^2*p.r w^2*CharTwo.two_eq_zero (R:=K[X])
end Roof47
end LinearJet.Pencil.Reduced

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthRoof47

-- Source unit FourthRoofTriple47.lean
section UnitOfFourthRoofTriple47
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
namespace LinearJet.Pencil.Reduced
namespace Roof47
variable (v:p.Reduced)

theorem triple (hq:q=1∨q=2) {z y x:K}
    (zn:p.Good z) (yn:p.Good y)
    (zy:z≠y) (zx:z≠x) (yx:y≠x) {d m:ℕ}
    (a:(p.r z).natDegree=d) (b:(p.r y).natDegree=d) (c:(p.r x).natDegree=d)
    (l:(j.Pz z).natDegree≤ m) (r:(j.Pz y).natDegree≤ m) (s:(j.Pz x).natDegree≤ m)
    (vn:v.V≠0) :
    j.A.natDegree+4*v.V.natDegree≤4*d+4*v.t.natDegree+m ∧
    f.H.natDegree+p.g.natDegree+2*v.V.natDegree≤2*v.t.natDegree+m := by
  have E:=mixlow v hq zy a b l r
  have F:=mixlow v hq zx a c l s
  have v4n:=pow_ne_zero 4 vn
  have un:=mul_ne_zero j.an v4n
  have R:=(natDegree_add_le _ _).trans (max_le_max
    (natDegree_mul_le.trans (Nat.add_le_add E (le_refl (p.r x^2).natDegree)))
    (natDegree_mul_le.trans (Nat.add_le_add F (le_refl (p.r y^2).natDegree))))
  rw [cancel,natDegree_mul (mul_ne_zero un (pow_ne_zero 2 (gapn hq yx))) (pow_ne_zero 2 zn.rn),
    natDegree_mul un (pow_ne_zero 2 (gapn hq yx)),natDegree_mul j.an v4n] at R
  simp only [natDegree_pow,gapd,a,b,c] at R
  have base:j.A.natDegree+4*v.V.natDegree≤4*d+4*v.t.natDegree+m:=by omega
  have K₁:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le
    (p:=j.A) (q:=gap (q:=q) z y^2)) (le_refl (v.V^4).natDegree))
  have L:=(natDegree_sub_le _ _).trans (max_le_max E K₁)
  unfold mix at L
  rw [add_sub_cancel_left] at L
  have n₀:=mul_ne_zero f.hn p.gn
  have n₁:=mul_ne_zero n₀ (pow_ne_zero 2 v.tn)
  have n₂:=mul_ne_zero n₁ (pow_ne_zero 2 vn)
  have n₃:=mul_ne_zero n₂ (pow_ne_zero 2 zn.rn)
  rw [natDegree_mul n₃ (pow_ne_zero 2 yn.rn),natDegree_mul n₂ (pow_ne_zero 2 zn.rn),
    natDegree_mul n₁ (pow_ne_zero 2 vn),natDegree_mul n₀ (pow_ne_zero 2 v.tn),
    natDegree_mul f.hn p.gn] at L
  simp only [natDegree_pow,gapd,a,b] at L
  exact ⟨base,by omega⟩

def excess (v:p.Reduced) (z:K) := v.V.natDegree-((p.r z).natDegree+v.t.natDegree+wY)
def safe (v:p.Reduced) (g:Model u₀ u₁ q) (z:K) : Prop :=
  (f.a z).natDegree+4*excess v z≤ g.WF-5242874 ∧
  (f.H*f.b z).natDegree+2*excess v z≤ g.WF-5242874+2*wY
end Roof47
end LinearJet.Pencil.Reduced

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthRoofTriple47

-- Source unit FourthRoofSafe47.lean
section UnitOfFourthRoofSafe47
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
namespace LinearJet.Pencil.Reduced
namespace Roof47
variable (v:p.Reduced)

theorem safe_from (X₀:Pin f w g P Az) (hq:q=1∨q=2) (u:p.FlatFamily) {z y x:K}
    (zn:z∈u.U) (yn:y∈u.U) (xn:x∈u.U)
    (zy:z≠y) (zx:z≠x) (yx:y≠x)
    (hy:(j.h z).natDegree≤(j.h y).natDegree)
    (hx:(j.h z).natDegree≤(j.h x).natDegree) : safe v g z := by
  let k:=g.WF-5242874
  let m:=k+4*wY-(j.h z).natDegree
  have axis (w:K) (h:w∈u.U) : (f.a w).natDegree≤ k ∧
      (f.H*f.b w).natDegree≤ k+2*wY ∧ (f.c w).natDegree≤ k+4*wY := by
    have mem:=(u.good w h).mem
    have d:=degABC (X₀.d w mem).D
    rw [←X₀.a,←X₀.b,←X₀.c,cost,(X₀.d w mem).weight] at d
    have c:g.WF + 1 - 5*wY=k:=by
      change g.WF.succ-(5242874:ℕ).succ=g.WF-5242874
      exact Nat.succ_sub_succ _ _
    rwa [c] at d
  have low (w:K) (h:w∈u.U) (hh:(j.h z).natDegree≤(j.h w).natDegree) : (j.Pz w).natDegree≤ m := by
    have t:=(axis w h).2.2
    have mem:=(u.good w h).mem
    by_cases zero:j.Pz w=0
    · simp [zero]
    rw [show f.c w=j.h w*j.Pz w from j.ec w mem,natDegree_mul (j.hn w mem) zero] at t
    unfold m
    omega
  have a:=axis z zn
  unfold safe
  by_cases e:excess v z=0
  · rw [e];exact ⟨by simpa [k] using a.1,by simpa [k] using a.2.1⟩
  have vn:v.V≠0:=by intro t;simp [excess,t] at e
  have zg:=u.good z zn
  obtain ⟨E,F⟩:=triple v hq zg (u.good y yn) zy zx yx rfl (u.same y yn z zn)
    (u.same x xn z zn) (low z zn le_rfl) (low y yn hy) (low x xn hx) vn
  have h:=j.hn _ zg.mem
  have ad:(f.a z).natDegree=(j.h z).natDegree+j.A.natDegree:=by rw [j.ea _ zg.mem,natDegree_mul h j.an]
  have bd:(f.H*f.b z).natDegree=f.H.natDegree+((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree):=by
    rw [p.br _ zg.mem,natDegree_mul f.hn
      (mul_ne_zero (mul_ne_zero h p.gn) (pow_ne_zero _ zg.rn)),
      natDegree_mul (mul_ne_zero h p.gn) (pow_ne_zero _ zg.rn),
      natDegree_mul h p.gn,natDegree_pow]
  unfold m at E F
  unfold k at E F a
  unfold excess at e ⊢
  omega

theorem roof (X₀:Pin f w g P Az) (hq:q=1∨q=2) (u:p.FlatFamily) :
    ∃U⊆u.U,u.U.card≤ U.card+2 ∧ ∀z∈U,safe v g z := by
  let L:=u.U.filter (fun z=>¬safe v g z)
  have k:L.card≤2 := by
    by_contra! h
    obtain ⟨z,hz,m⟩:=Finset.exists_min_image L (fun x=>(j.h x).natDegree)
      (Finset.card_pos.mp (by omega))
    have l:=Finset.card_erase_add_one hz
    obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0<(L.erase z).card)
    have r:=Finset.card_erase_add_one hy
    obtain ⟨x,hx⟩:=Finset.card_pos.mp (by omega:0<((L.erase z).erase y).card)
    obtain ⟨yx,hx⟩:=Finset.mem_erase.mp hx
    obtain ⟨zx,cx⟩:=Finset.mem_erase.mp hx
    obtain ⟨zy,cy⟩:=Finset.mem_erase.mp hy
    obtain ⟨cz,n⟩:=Finset.mem_filter.mp hz
    exact n (safe_from v X₀ hq u cz (Finset.mem_filter.mp cy).1 (Finset.mem_filter.mp cx).1
      zy.symm zx.symm yx.symm (m y cy) (m x cx))
  refine ⟨u.U.filter (safe v g),Finset.filter_subset _ _,?_,fun _ h=>(Finset.mem_filter.mp h).2⟩
  have:=Finset.card_filter_add_card_filter_not (s:=u.U) (safe v g)
  unfold L at k
  omega
end Roof47
end LinearJet.Pencil.Reduced

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthRoofSafe47

-- Source unit FourthAnchor47.lean
section UnitOfFourthAnchor47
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
namespace Anchor47

theorem swap (L:Finset K) (l:L.Nonempty) (M:ℕ)
    (ok:K→ K→ Prop) [∀z y,Decidable (ok z y)]
    (v:∀y∈L,∃V⊆L,L.card≤ V.card+M ∧ ∀z∈V,ok z y) :
    ∃z∈L,∃V⊆L,L.card≤ V.card+M ∧ ∀y∈V,ok z y := by
  let c:=fun z=> (L.filter (fun y=>ok z y)).card
  let d:=fun y=> (L.filter (fun z=>ok z y)).card
  have eq:(∑z∈L,c z)=∑y∈L,d y := by
    unfold c d
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
    rw [Finset.sum_comm]
  obtain ⟨z,hz,b⟩:=Finset.exists_max_image L c l
  have e:L.card*L.card≤ L.card*(c z+M) := by
    calc
      _ = ∑ _y∈L,L.card := by simp
      _ ≤ ∑ y∈L,(d y+M) := Finset.sum_le_sum fun y hy=>by
        obtain ⟨V,sub,sz,t⟩:=v y hy
        exact sz.trans (Nat.add_le_add_right
          (Finset.card_le_card (fun x hx=>Finset.mem_filter.mpr ⟨sub hx,t _ hx⟩ : V⊆_)) _)
      _ = ∑ a∈L,(c a+M) := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,eq]
      _ ≤ ∑ _a∈L,(c z+M) := Finset.sum_le_sum fun a ha=>Nat.add_le_add_right (b _ ha) _
      _ = _ := by simp
  exact ⟨z,hz,L.filter (fun y=>ok z y),Finset.filter_subset _ _,
    Nat.le_of_mul_le_mul_left e (Finset.card_pos.mpr l),fun _ h=>(Finset.mem_filter.mp h).2⟩

def graph (w:f.Rich) (z:K) := f.a z*(w.P z)^4+f.H*f.b z*(w.P z)^2+f.c z

theorem deg (w:f.Rich) (y:K) (hy:y∈S) : (graph w y).natDegree≤4501000 := by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (f.cd y hy)
  · apply natDegree_mul_le.trans
    have := f.ad y hy
    rw [natDegree_pow]
    have := w.pd y hy
    omega
  · apply natDegree_mul_le.trans
    have := (natDegree_mul_le (p:=f.H) (q:=f.b y)).trans (Nat.add_le_add f.hu (f.bd y hy))
    rw [natDegree_pow]
    have := w.pd y hy
    omega

end Anchor47
namespace LinearJet.Pencil.Reduced
variable (v:p.Reduced)
open Anchor47

structure Chosen {v:p.Reduced} {w:f.Rich} (u:v.Equiv w) (g:Model u₀ u₁ q) (B:K→ K[X]) : Prop where
  rn : IsCoprime (p.r u.z) Ndom
  rt : IsCoprime (p.r u.z) v.t
  ra : IsCoprime (p.r u.z) j.A
  safe : Roof47.safe v g u.z
  cover : ∃U⊆u.V,u.V.card≤ U.card+55000000 ∧
    ∀y∈U,IsCoprime (p.r u.z) (p.xh y*graph w y*B y) ∧ Roof47.safe v g y

theorem choose_anchor47 (w:f.Rich) (wide:f.Wider) (hq:q=1∨q=2) (u:p.FlatFamily)
    (pin:Pin f w g P Az) (B:K→ K[X]) (ok:∀y:K,p.Good y→ B y≠0∧(B y).natDegree≤40000000) :
    ∃e:v.Equiv w, Chosen e g B := by
  have sz := u.size
  have cost := u.loss
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0< u.U.card)
  have nx : p.xh x≠0 := mul_ne_zero (j.hn x (u.good x hx).mem) (u.good x hx).rn
  obtain ⟨F₀,fsub,fsz,roof⟩:=Roof47.roof v pin hq u
  obtain ⟨W,subF,szW,cop⟩ := p.clean hq F₀ _ nx
  have sub:=subF.trans fsub
  have := p.xhd (u.good x hx)
  have nn : Ndom≠0 := by
    intro e
    simpa [e] using locator_degree
  obtain ⟨L,sl,szl,cl⟩:=p.clean hq W _ (mul_ne_zero nn (mul_ne_zero v.tn j.an))
  have td:=v.td wide (u.good x hx)
  have ad:=j.ad
  rw [natDegree_mul nn (mul_ne_zero v.tn j.an),natDegree_mul v.tn j.an,locator_degree] at szl
  have lu:L⊆u.U:=sl.trans sub
  have lo (y:K) (hy:y∈L) :
      ∃W⊆L,L.card≤ W.card+44700000 ∧ ∀z∈W,IsCoprime (p.r z) (p.xh y*graph w y*B y) := by
    have gh:=u.good y (lu hy)
    have xn:p.xh y≠0:=mul_ne_zero (j.hn y gh.mem) gh.rn
    have fn:graph w y≠0:=w.fn y gh.mem
    obtain ⟨bn,bd⟩:=ok y gh
    obtain ⟨V,st,k,l⟩:=p.clean hq L _ (mul_ne_zero (mul_ne_zero xn fn) bn)
    rw [natDegree_mul (mul_ne_zero xn fn) bn,natDegree_mul xn fn] at k
    have := p.xhd gh
    have := Anchor47.deg w y gh.mem
    exact ⟨V,st,by omega,l⟩
  obtain ⟨z,hzL,V,sv,szv,gv⟩:=Anchor47.swap L (Finset.card_pos.mp (by omega)) 44700000
    (fun z y=> IsCoprime (p.r z) (p.xh y*graph w y*B y)) lo
  have hz' := sl hzL
  have hz := sub hz'
  have zg := u.good z hz
  have reg := p.regular_of z x (u.flat z hz x hx) (cop z hz')
  have solve (T:Finset K) (sub:T⊆u.U) (sz:48000000≤ T.card) (loss:S.card≤ T.card+22000000)
      (ce:∀y∈T,v.cE w z y=0) : ∃e:v.Equiv w, Chosen e g B :=
    ⟨⟨z,T,sz,loss,zg,reg,fun y hy => u.good y (sub hy),fun y hy => u.same z hz y (sub hy),
      fun y hy => u.flat z hz y (sub hy),ce,fun y hy => v.azero w wide zg
       (u.good y (sub hy)) (u.same z hz y (sub hy)) (u.flat z hz y (sub hy)) (ce y hy)⟩,
       (cl z hzL).of_mul_right_left,(cl z hzL).of_mul_right_right.of_mul_right_left,
       (cl z hzL).of_mul_right_right.of_mul_right_right,roof _ (subF hz'),T∩V,Finset.inter_subset_left,by
         have le:=Finset.card_le_card (Finset.union_subset sub (sv.trans lu))
         have eq:=Finset.card_union_add_card_inter T V
         change T.card≤(T∩V).card+55000000
         omega,fun y hy=>⟨gv y (Finset.mem_inter.mp hy).2,roof y (subF (sl (sv (Finset.mem_inter.mp hy).2)))⟩⟩
  by_cases all : ∀y∈u.U,v.cE w z y=0
  · exact solve u.U Finset.Subset.rfl (by omega) (by omega) all
  push Not at all
  obtain ⟨t,ht,et⟩ := all
  obtain ⟨a⟩ := v.ratio w zg (u.good t ht) (u.same z hz t ht) (u.flat z hz t ht)
  obtain ⟨T,st,szT,ct⟩ := p.clean hq u.U _ (a.dn et)
  have := a.dsmall wide
  apply solve T st (by omega) (by omega)
  intro y hy
  obtain ⟨b⟩ := v.ratio w zg (u.good y (st hy)) (u.same z hz y (st hy)) (u.flat z hz y (st hy))
  by_contra n
  exact b.not_two a wide reg (ct y hy) n

end LinearJet.Pencil.Reduced

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAnchor47

-- Source unit FourthMoveProfile47.lean
section UnitOfFourthMoveProfile47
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
namespace Anchor47

theorem separate (R H:K[X]) (n:H≠0) (k:ℕ) (d:H.natDegree≤ k) :
    ∃U V:K[X],H=U*V∧U∣R^k∧IsCoprime R V := by
  induction k generalizing H with
  | zero =>
    have u: IsUnit H:=(unit47 n).mpr (by omega)
    obtain ⟨b,hb⟩:=isUnit_iff_exists_inv.mp u
    exact ⟨1,H,by simp,one_dvd _,0,b,by rw [zero_mul,zero_add,mul_comm,hb]⟩
  | succ k ih =>
    obtain ⟨g,r,t,gn,c,er,et⟩:=Span47.split_pair (A:=R) (B:=H) (Or.inr n)
    by_cases h:g.natDegree=0
    · obtain ⟨b,hb⟩:=isUnit_iff_exists_inv.mp ((unit47 gn).mpr h)
      have cp:IsCoprime g t:=⟨b,0,by rw [zero_mul,add_zero,mul_comm,hb]⟩
      refine ⟨g,t,et,(show g∣R from ⟨r,er⟩).trans (dvd_pow_self _ (by omega)),?_⟩
      rw [er]
      exact cp.mul_left c
    · have nt:=right_ne_zero_of_mul (et ▸ n : g*t≠0)
      rw [et,natDegree_mul gn nt] at d
      obtain ⟨U,V,e,a,b⟩:=ih t nt (by omega)
      exact ⟨g*U,V,by rw [et,e,mul_assoc],by rw [pow_succ'];exact mul_dvd_mul ⟨r,er⟩ a,b⟩
end Anchor47

namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open Anchor47
theorem movdivbig (x:Pin f w g P Az) {y:K} (hy:y∈u.V)
    (cop:IsCoprime (p.r u.z) (p.xh y)) {U:K[X]} (hu:U∣j.h u.z) (ur:U∣p.r u.z^84573) :
    p.r u.z^20*U^9∣(x.d u.z u.hz.mem).D.ResY := by
  have d:IsCoprime U (p.xh y):=(show IsCoprime (p.r u.z^84573) (p.xh y) from cop.pow_left).of_isCoprime_of_dvd_left ur
  have ct : IsCoprime (p.r u.z^20*U^9) ((j.h y)^9*(p.r y)^20) :=
    ((cop.of_mul_right_left.pow).mul_right cop.of_mul_right_right.pow).mul_left
    ((d.of_mul_right_left.pow).mul_right d.of_mul_right_right.pow)
  apply ct.dvd_of_dvd_mul_left
  rw [←u.resmove x hy,mul_comm (j.h u.z^9)]
  exact dvd_mul_of_dvd_left (mul_dvd_mul dvd_rfl (pow_dvd_pow_of_dvd hu _)) _

theorem formGraph (p:j.Pencil) (w:f.Rich) {y:K} (hy:y∈S) :
    graph w y=j.h y*p.form y (w.P y) 1 := by
  rw [graph,j.ea _ hy,p.br _ hy,show f.c y=j.h y*j.Pz y from j.ec y hy,
    LinearJet.Pencil.form]
  ring

theorem hu_four (x:Pin f w g P Az) {y:K} (hy:y∈u.V) :
    liftH (x.d u.z u.hz.mem).D (u.numer y) (u.denom y)=
      j.h u.z*((p.r u.z)^4*v.t^4*p.form y (w.P y) 1) := by
  rw [←x.hform p,←v.form_pull y u.z,mul_one,mul_one]
  have e:v.u y u.z=v.u u.z y:=by unfold LinearJet.Pencil.Reduced.u;rw [add_comm]
  rw [e]
  rfl

theorem hprofile (x:Pin f w g P Az) {B:K→ K[X]} (ch:Chosen u g B) {y:K} (hy:y∈u.V)
    (cop:IsCoprime (p.r u.z) (graph w y)) {U l:K[X]} (hu:j.h u.z=U*l) (hc:IsCoprime (p.r u.z) l) :
    let b:=liftH (x.d u.z u.hz.mem).D (u.numer y) (u.denom y)
    b≠0 ∧ ∃M:K[X],b=p.r u.z^4*U*M∧IsCoprime M (p.r u.z) := by
  have n:=w.fn y (u.good y hy).mem
  change graph w y≠0 at n
  rw [formGraph p w (u.good y hy).mem] at n cop
  dsimp only
  rw [u.hu_four x hy]
  refine ⟨mul_ne_zero (j.hn u.z u.hz.mem) (mul_ne_zero
    (mul_ne_zero (pow_ne_zero 4 u.hz.rn) (pow_ne_zero 4 v.tn)) (right_ne_zero_of_mul n)),
    l*v.t^4*p.form y (w.P y) 1,by rw [hu];ring,?_⟩
  exact ((hc.mul_right ch.rt.pow_right).mul_right cop.of_mul_right_right).symm
end LinearJet.Pencil.Reduced.Equiv

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMoveProfile47
