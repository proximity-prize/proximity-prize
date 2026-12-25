import ProximityPrize.SubmissionBinaryLower.BlendLink60
set_option linter.all false

set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}
open Jet49
open Darboux51.Sections51.Grove Darboux51.Sections51.Move51
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open B6407NativePlace Darboux51 FifthJet Darboux51.Sections51
open Twin.Cool.Link.Root
namespace Crop51
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Darboux51.Sections51.Mirror51
open Darboux51.Push
open Darboux51.Push.Blend
def unitFee60 (D:KerD45Data) (i:I):ℕ:=if D.k i=0 then 0 else if D.k i=1 then 2 else 4
def unitCap60 (D:KerD45Data) (i:I):ℕ:=if D.k i=0 then 0 else if D.k i=1 then 12 else
  if D.k i=3 then 96 else if markFour51 D i then 80 else 56
def feeAt60 (D:KerD45Data):L→ℕ:=Function.extend x (unitFee60 D) (fun _=>0)
def capAt60 (D:KerD45Data):L→ℕ:=Function.extend x (unitCap60 D) (fun _=>0)
def centre60 (D:KerD45Data):L→L:=Function.extend x (y D) (fun _=>0)
def tr60 (v:L):K[X]→+*L[X]:=(shifted v).comp (mapRingHom ι)
theorem tr_dvd60 (j:I) (m:ℕ) (u:K[X]):
  X^m∣tr60 (x j) u↔(X-C (BinaryIRSProfile.domain j))^m∣u:=by
 change X^m∣taylor (ι (BinaryIRSProfile.domain j)) (u.map ι)↔_
 rw[taylor_power_dvd,←Polynomial.map_dvd_map' ι (x:=(X-C (BinaryIRSProfile.domain j))^m)]
 simp only[Polynomial.map_pow,Polynomial.map_sub,map_X,map_C]
theorem tr_src60 (D:KerD45Data) (v:L):
  (h D).map (shifted v)=C (tr60 v (D.gj 2))*X^4+C (tr60 v (D.gj 1))*X^2+C (tr60 v (D.gj 0)):=by
  rw[N47.h,Projective47.h0]
  simp only[Polynomial.map_add,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,tr60,
   RingHom.comp_apply]
theorem mark60 (j:I) (ord:OrdinaryOrder (sh D j) 4):markFour51 D j:=by
 let v:=x j
 let z:=y D j
 let c:=D.gj 2*C (D.y j)^4+D.gj 1*C (D.y j)^2+D.gj 0
 have e:tr60 v (C (D.y j))=C z:=by
  change taylor _ ((C (D.y j)).map ι)=_
  rw[map_C,taylor_C]
 have q:sh D j=C (tr60 v (D.gj 2))*X^4+C (tr60 v (D.gj 1))*X^2+C (tr60 v c):=by
  rw[sh,shift51,tr_src60]
  simp only[add_comp,mul_comp,pow_comp,X_comp,C_comp]
  change C (tr60 v (D.gj 2))*(C (C z)+X)^4+C (tr60 v (D.gj 1))*(C (C z)+X)^2+C (tr60 v (D.gj 0))=_
  unfold c
  rw[show (C (C z)+X:BiPoly L)^4=C (C z)^4+X^4 from add_pow_char_pow _ _ 2 2,CharTwo.add_sq]
  simp only[_root_.map_add,_root_.map_mul,_root_.map_pow,e]
  ring
 have q2:(sh D j).coeff 2=tr60 v (D.gj 1):=by rw[q];simp[coeff_C_mul_X_pow,coeff_C]
 have q0:(sh D j).coeff 0=tr60 v c:=by rw[q];simp[coeff_C_mul_X_pow]
 constructor
 ·rw[←tr_dvd60,←q2,X_pow_dvd_iff];intro i hi;exact ord i 2 (by omega)
 ·change (X-C (BinaryIRSProfile.domain j))^4∣c
  rw[←tr_dvd60,←q0,X_pow_dvd_iff];intro i hi;exact ord i 0 (by omega)
theorem stamp60 (ct:ChartNative47 D) (S:KerD45Syzygy D) (k:∀i,D.k i≤3) (v:L)
  (g:Curve L) (an:g.a≠0) (hp:g.Prim) (rn:resultant g.f g.h 5 4≠0)
  (gf:Near47 g.f (shiftBi v (centre60 D v) (f D))) (gh:Near47 g.h (shiftBi v (centre60 D v) (h D))):
  ∃(grid:Bool) (n:ℕ) (o:Bool),Scene.inputs g grid n o ∧
     feeAt60 D v=fee0 grid n∧allowance grid n≤capAt60 D v ∧
     (feeAt60 D v=0∨feeAt60 D v=2∨feeAt60 D v=4∧X∣tr60 v (D.gj 1)) ∧
     (0<feeAt60 D v→grid=true∧feeAt60 D v≤n+1):=by
 by_cases e:∃i:I,x i=v
 ·obtain ⟨i,rfl⟩:=e
  have u:centre60 D (x i)=y D i:=x_inj.extend_apply _ _ _
  rw[u] at gf gh
  rw[show feeAt60 D (x i)=unitFee60 D i from x_inj.extend_apply _ _ _,
      show capAt60 D (x i)=unitCap60 D i from x_inj.extend_apply _ _ _]
  obtain ⟨n,a,b,c,l,w⟩:=on_stamp ct S i (k i) g gf gh
  refine ⟨true,n,decide (i∈off S),⟨an,hp,rn,fun _=>⟨a,b,c⟩⟩,?_⟩
  have top:=a.top
  by_cases lo:D.k i≤1
  ·obtain ⟨m,s,p,q,d⟩:=ct.low i lo
   have nm:n=m:=by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    ·exact a.ex.elim (fun e=>e ((gf.ord (by omega:n+1≤8)).mpr fun i j ij=>p i j (by omega)))
       (fun e=>e ((gh.ord (by omega:n+1≤8)).mpr fun i j ij=>q i j (by omega)))
    exact d.elim (fun e=>e ((gf.ord (by omega:m+1≤8)).mp fun i j ij=>a.pf i j (by omega)))
     (fun e=>e ((gh.ord (by omega:m+1≤8)).mp fun i j ij=>a.ph i j (by omega)))
   simp only[unitFee60,unitCap60,fee0,allowance];split_ifs<;>simp_all<;>omega
  have nz:=w (by omega)
  have dv:X∣tr60 (x i) (D.gj 1):=by
   rw[←pow_one (X:L[X]),tr_dvd60]
   exact (pow_dvd_pow _ (by omega:1≤2*D.k i-3)).trans (B6407HighThreeProfile.native_middle_contact (D:=D) i)
  have eq:unitFee60 D i=4:=by unfold unitFee60;split_ifs <;>omega
  rw[eq]
  refine ⟨by simp[fee0,show n≠0 by omega,show ¬n≤2 by omega],?_,.inr (.inr ⟨rfl,dv⟩),fun _=>⟨rfl,by omega⟩⟩
  have mark:n≥4→markFour51 D i:=by
   intro a4
   exact mark60 i ((gh.ord (by decide:4≤8)).mp fun i j ij=>a.ph i j (by omega))
  have nt:n=5→D.k i=3:=by
   intro h5
   by_contra h
   obtain ⟨_,_,_,_,ex⟩:=ct.two i (by have:=k i;omega)
   subst n
   exact ex.elim (fun h=>h ((gf.ord (by decide:5≤8)).mp a.pf)) (fun h=>h ((gh.ord (by decide:5≤8)).mp a.ph))
  simp only[unitCap60,allowance]
  split_ifs<;>first |omega| exact False.elim ((by assumption:¬markFour51 D i) (mark (by omega)))
 refine ⟨false,0,false,⟨an,hp,rn,by intro h;contradiction⟩,?_⟩
 simp[feeAt60,capAt60,Function.extend_apply' _ _ _ e,fee0,allowance]
