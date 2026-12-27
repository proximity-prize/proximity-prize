import ProximityPrize.SubmissionBinaryLower.FlexSignal60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}

def idle70 (D:KerD45Data):L→ℕ:=Function.extend point (fun i=>if D.k i=0 then 1 else 0) (fun _=>0)
theorem idle70_eq (D:KerD45Data) (i:I):
 idle70 D (point i)=if D.k i=0 then 1 else 0:=point_inj.extend_apply _ _ _
theorem idle70_off (D:KerD45Data) {x:L} (off:¬∃i,point i=x):
 idle70 D x=0:=Function.extend_apply' _ _ _ off
def zero70 (D:KerD45Data):Option L→ℕ
 | none=>0
 | some x=>idle70 D x
theorem zeroPrice70 (V:Finset L) (inc:spots⊆V):
 (∑x∈places V,(zero70 D x:ℝ))=D.n0:=by
 rw[on_grid inc _ (by simp[zero70]) (fun x off=>by simp[zero70,idle70_off D off])]
 simp only[zero70,idle70_eq,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
 rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 unfold n0;congr 2

theorem noHit70 (ct:ChartNative47 D) (j:I) (kj:D.k j=0)
 (P:K[X]) (graph:D.f0.eval P=D.f1.eval P*P.derivative)
 (hit:(μ P).eval (point j)=ι (D.y j)):
 (D.f1.eval P).eval (BinaryIRSProfile.domain j)≠0:=by
 obtain ⟨m,hm,_,_,u⟩:=ct.low j (by omega)
 obtain rfl:m=0:=by omega
 have hz (q:BiPoly K) (eq:(q.eval P).eval (BinaryIRSProfile.domain j)=0):
   OrdinaryOrder (shiftBi (point j) (ι (D.y j)) (q.map μ)) (0+1):=by
  intro i k h
  obtain rfl:i=0:=by omega
  obtain rfl:k=0:=by omega
  rw[shiftBi,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero]
  have e:=Polynomial.eval_map_apply (f:=evalRingHom (0:L)) (x:=compRingHom (C (point j)+X) (μ P)) (p:=(q.map μ).map (compRingHom (C (point j)+X)))
  simp only[coe_evalRingHom] at e
  have e':eval 0 ((C (ι (D.y j))):L[X])=eval 0 ((compRingHom (C (point j)+X)) (μ P)):=by
    rw[eval_C,coe_compRingHom,eval_comp,eval_add,eval_C,eval_X,add_zero,hit]
  rw[←coe_evalRingHom,←Polynomial.eval_map_apply,coe_evalRingHom,e',e,
    Polynomial.eval_map_apply,Polynomial.eval_map_apply,
    coe_compRingHom,eval_comp,eval_add,eval_C,eval_X,add_zero]
  change eval (ι (BinaryIRSProfile.domain j)) ((q.eval P).map ι)=0
  rw[eval_map_apply,eq,map_zero]
 intro z
 exact u.elim (fun n=>n (hz D.f0 (by rw[graph,eval_mul,z,zero_mul]))) (fun n=>n (hz D.f1 z))

theorem fitZero70 (ct:ChartNative47 D) (P:K[X])
 (graph:D.f0.eval P=D.f1.eval P*P.derivative) (j:I) (kj:D.k j=0)
 (hit:(μ P).eval (point j)=ι (D.y j)):
 valueG 1048575 (4*1048575+cost D) 4 (D.f1.map μ) (fun _:Unit=>μ P) (fun _=>1) (some (point j)) ()=0:=by
 unfold valueG up dn
 apply rootMultiplicity_eq_zero
 change eval 0 _≠0
 rw[show uni (1:L[X]).natDegree 1 (some (point j))=1 by simp[uni],form_one _ _ _
    (show (Push.chart 1048575 (4*1048575+cost D) (D.f1.map μ) (some (point j))).natDegree≤4 from
      natDegree_map_le.trans ct.hc.le)]
 change eval 0 (((D.f1.map μ).map (shifted (point j))).eval (shifted (point j) (μ P)))≠0
 rw[Polynomial.eval_map_apply,Polynomial.eval_map_apply]
 change eval 0 (taylor (point j) ((D.f1.eval P).map ι))≠0
 rw[taylor_eval,zero_add,point,eval_map_apply]
 exact (_root_.map_ne_zero_iff ι (ι).injective).mpr (noHit70 ct j kj P graph hit)

theorem money70 (P:K[X]) (ℓ:ℕ)
 (many:1479061≤(fitsProjective47 D P 1 1).card+(ℓ+1921)):
 (1477140:ℝ)-ℓ≤∑j:I,((wage (fun _:Unit=>μ P) (fun _=>1) (target D) (marksLow D 1) (some (point j)) ():ℝ)+
 (wage (fun _:Unit=>μ P) (fun _=>1) (target D) (idle70 D) (some (point j)) ():ℝ)):=by
 let J:=fitsProjective47 D P 1 1
 change 1479061≤J.card+(ℓ+1921) at many
 have h:(1477140:ℝ)≤(J.card:ℝ)+ℓ:=by exact_mod_cast (by omega:1477140≤J.card+ℓ)
 apply le_trans (sub_le_iff_le_add.mpr h)
 rw[show (J.card:ℝ)=∑i:I,if i∈J then (1:ℝ) else 0 by
    rw[←Finset.sum_filter,show Finset.univ.filter (fun i=>i∈J)=J by ext i; exact
      ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,
      Finset.sum_const,nsmul_eq_mul,mul_one]]
 refine Finset.sum_le_sum fun i _=>?_
 by_cases hi:i∈J
 ·obtain ⟨_,_,e⟩:=Finset.mem_filter.mp hi
  rw[eval_one,mul_one] at e
  have eq:(μ P).eval (point i)=ι (D.y i):=by
   change (P.map ι).eval _=_
   rw[point,eval_map_apply,e]
  simp only[hi,if_true,wage,target_eq,eval_one,mul_one,eq,marksLow_eq,idle70_eq,badgeLow]
  clear * - D i
  by_cases h:D.k i=0
  ·simp [h]
  have v:2≤D.k i∨D.k i=1:=by omega
  simp [h,v]
 rw[if_neg hi];positivity
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
