import ProximityPrize.SubmissionBinaryLower.FourthPoleJoint48
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Tangent
section
open B6402MissedFibres Tangent47
def equations (F:ContactPoly (Polynomial K)) (x:K) (y:K[X])
  (d cap:ℕ):Tri K →ₗ[K] (Box d cap→K) where
 toFun Q r:=(powerShear (fibre F x y 0) (fibre F x y 1)
  (lineShiftHom x y Q) (2*r.1.2.val) (r.1.1.val-r.1.2.val)).coeff r.2.val
 map_add' u v:=by
  funext r
  simp only[map_add,powerShear,coeff_add,mul_add,add_mul,Finset.sum_add_distrib,Pi.add_apply]
 map_smul' c Q:=by
  have e:lineShiftHom x y (c • Q)=c • lineShiftHom x y Q:=by
   rw[Algebra.smul_def,Algebra.smul_def]
   change lineShiftHom x y (C (C (C c))*Q)=C (C (C c))*lineShiftHom x y Q
   rw[map_mul,lineShiftHom_CC]
  funext r
  simp only[e,powerShear,Polynomial.coeff_smul,mul_smul_comm,smul_mul_assoc,
   ←Finset.smul_sum,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
def Sheared (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (Q:Tri K) (d:ℕ):Prop:=
 ∀a b:ℕ,a+b< d→ powerShear (fibre F x y 0) (fibre F x y 1) (lineShiftHom x y Q) (2*a) b=0
theorem sufficient (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (Q:Tri K) (d top q H:ℕ)
  (hy:y.natDegree≤ q) (hf:mixed q F≤ H)
  (zz:∀j i,(((lineShiftHom x y Q).coeff j).coeff i).natDegree≤ top)
  (test:equations F x y d (top+2*d*H) Q=0):
  Sheared F x y Q d:=by
 intro a b hab
 ext l
 rw[coeff_zero]
 by_cases hl:l< top+2*d*H+1
 ·have h:=congrFun test ⟨⟨⟨a+b,hab⟩,⟨a,by simp⟩⟩,⟨l,hl⟩⟩
  change (powerShear _ _ (lineShiftHom x y Q) (2*a) (a+b-a)).coeff l=0 at h
  simpa only [Nat.add_sub_cancel_left] using h
 apply coeff_eq_zero_of_natDegree_lt
 refine lt_of_le_of_lt ?_ (Nat.lt_of_succ_le (Nat.le_of_not_gt hl))
 unfold powerShear
 apply natDegree_sum_le_of_forall_le
 intro j hj
 replace hj:=Finset.mem_range.mp hj
 refine le_trans (b:=0+top+j*H+(2*a-j)*H) ?_ ?_
 ·refine natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans
   (add_le_add (natDegree_mul_le.trans (add_le_add ?_ (zz _ _)))
     (by rw[natDegree_pow];exact Nat.mul_le_mul_left j (fibre_cap x y hy hf 0))))
     (by rw[natDegree_pow];exact Nat.mul_le_mul_left (2*a-j) (fibre_cap x y hy hf 1)))
  simp
 rw[zero_add,add_assoc,←Nat.add_mul]
 exact Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ (by omega))
end
section
open B6407OffPlaneTangent B6402MissedFibres Tangent47 B6407Prefix B6401KerDOrders B6401ListAndMCA
theorem shifted (Q:Tri K) (x:K) (y:K[X]) (z:K):
  sd47 x y z Q=shiftBi x (y.eval z) (specialize Q z):=by
 rw[sd47,lineShiftHom_apply]
 exact seed_line_shift Q x y z
theorem solved (F:ContactPoly (Polynomial K)) (Q:Tri K) (x:K) (y:K[X]) (d:ℕ)
  (lf:F.natDegree≤1) (df:contactDeriv F=0) (test:Sheared F x y Q d)
  (z:K) (hn:(fibre F x y 1).eval z≠0)
  (fl:flow ((evalZContact F z).coeff 0) ((evalZContact F z).coeff 1) (specialize Q z)=0):
  OrdinaryOrder (sd47 x y z Q) d∧∀P:K[X],P.eval x=y.eval z →
   evalContact (evalZContact F z) P=0 →
   (X-C x)^(2*d)∣(specialize Q z).eval P:=by
 let A:=evalZContact F z
 have fd:A.natDegree≤1:=natDegree_map_le.trans lf
 have fl':(A.coeff 1)*dXBi (specialize Q z)=(A.coeff 0)*(specialize Q z).derivative:=
  (eq_neg_of_add_eq_zero_left fl).trans (CharTwo.neg_eq _)
 have e:sd47 x y z (F.coeff 1)*dXBi (sd47 x y z Q)=
   sd47 x y z (F.coeff 0)*(sd47 x y z Q).derivative:=by
  rw[sd_F,sd_F,shifted,(shiftD _ _ _).1,(shiftD _ _ _).2,←shiftBi_mul,←shiftBi_mul,fl']
 have dz:=sd_d F z df
 have H:=shifts47 A A x (y.eval z) 2 fd (fd.trans (by decide)) (by decide) dz dz
 dsimp only[A] at H
 rw[←sd_F,←sd_F] at H
 have t:=local47 _ _ _ d (by rw[sd_coeff];exact hn) H.1 H.2.1 H.2.2.1 e
  (by intro a b hab;rw[sd_coeff,sd_coeff];exact powerShear_eval _ _ _ _ _ z hn (test a b hab))
 refine ⟨t.1,?_⟩
 intro P fit onF
 let V:=P.comp (C x+X)-C (y.eval z)
 have v:V.eval 0=0:=by simp[V,eval_comp,fit]
 have aa:(A.coeff 0).eval P=(A.coeff 1).eval P*P.derivative:=by
  have r:=resultant_on_witness A (X:ContactPoly K) P 1 fd (by simp) onF
  simp[resultant_deg1_char2,Finset.sum_range_succ,evalContact] at r
  exact r
 have eq:(sd47 x y z (F.coeff 0)).eval V=(sd47 x y z (F.coeff 1)).eval V*V.derivative:=by
  rw[sd_F,sd_F,sd_e,sd_e,aa,mul_comp]
  simp[V,derivative_comp,A]
 have tv:=t.2 V v eq
 rw[shifted,sd_e] at tv
 have ts:=map_dvd (compRingHom (X-C x)) tv
 simp only[map_pow,coe_compRingHom,X_comp,comp_assoc,add_comp,C_comp,X_comp,
   add_sub_cancel,comp_X] at ts
 exact ts
end
section
open B6402MissedFibres Tangent47 B6407Prefix B6401KerDOrders B6401ListAndMCA
theorem lift [Fintype K] (F:ContactPoly (Polynomial K)) (Q:Tri K) (x:K) (y:K[X])
  (q H top d:ℕ)
  (lf:F.natDegree≤1) (df:contactDeriv F=0) (test:Sheared F x y Q d)
  (hy:y.natDegree≤ q) (hf:mixed q F≤ H)
  (zz:∀j i,(((lineShiftHom x y Q).coeff j).coeff i).natDegree≤ top)
  (fl:∀z:K,flow ((evalZContact F z).coeff 0) ((evalZContact F z).coeff 1) (specialize Q z)=0)
  (room:top+H< Fintype.card K)
  (hn:fibre F x y 1≠0):OrdGE Q x y d:=by
 intro i j ij
 let a:=((lineShiftHom x y Q).coeff j).coeff i
 suffices h:a*fibre F x y 1=0 from (mul_eq_zero.mp h).resolve_right hn
 apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
 ·intro z
  rw[id_eq,eval_mul]
  by_cases hz:(fibre F x y 1).eval z=0
  ·rw[hz,mul_zero]
  have o:=(solved F Q x y d lf df test z hz (fl z)).1 i j ij
  simp only[sd47,coeff_map,coe_mapRingHom,coe_evalRingHom] at o
  exact mul_eq_zero_of_left o _
 exact natDegree_mul_le.trans_lt ((Nat.add_le_add (zz j i) (fibre_cap x y hy hf 1)).trans_lt room)
theorem slope_unit (F:ContactPoly (Polynomial K)) (x:K) (y:K[X])
  (z:K) (P:K[X]) (fit:P.eval x=y.eval z) (hn:(fibre F x y 1).eval z≠0):
  IsCoprime (X-C x) (((evalZContact F z).coeff 1).eval P):=by
 let A:=evalZContact F z
 let V:=P.comp (C x+X)-C (y.eval z)
 have v:V.eval 0=0:=by simp[V,eval_comp,fit]
 refine (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp ?_)
 change ((A.coeff 1).eval P).eval x≠0
 have r:=congrArg (fun p:K[X]=>p.eval 0) (sd_e x (y.eval z) P (A.coeff 1))
 change ((shiftBi x _ (A.coeff 1)).eval V).eval 0=_ at r
 have b (R:BiPoly K):(R.eval V).eval 0=(R.map (evalRingHom 0)).eval (V.eval 0):=
  (Polynomial.eval_map_apply (f:=evalRingHom 0) (p:=R) V).symm
 rw[b,v,←coeff_zero_eq_eval_zero,
  coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero] at r
 unfold A at r ⊢
 rw[←r,←sd_F,sd_coeff]
 exact hn
theorem fitted (F G:ContactPoly (Polynomial K)) (Q:Tri K) (x:K) (y:K[X]) (z:K)
  (s d:ℕ) (P W t:K[X]) (lf:F.natDegree≤1) (lg:G.natDegree≤ s)
  (df:contactDeriv F=0) (test:Sheared F x y Q d)
  (fl:flow ((evalZContact F z).coeff 0) ((evalZContact F z).coeff 1) (specialize Q z)=0)
  (eq:F.resultant G 1 s=C ((t^(4*s)).map C)*Q)
  (tn:t≠0) (we:evalContact (evalZContact G z) P=t^(4*s)*W)
  (hit:P.eval x=y.eval z) (hn:(fibre F x y 1).eval z≠0) (onF:evalContact (evalZContact F z) P=0):
  (X-C x)^(2*d)∣W:=by
 have ord:=(solved F Q x y d lf df test z hn fl).2 P hit onF
 have e:=resultant_on_witness (evalZContact F z) (evalZContact G z) P s
  (natDegree_map_le.trans lf) (natDegree_map_le.trans lg) onF
 rw[←spec_res,spec_multiple _ _ _ _ eq,eval_mul,eval_C,we,mul_left_comm _ (t^(4*s))] at e
 have q:=mul_left_cancel₀ (pow_ne_zero _ tn) e
 rw[q] at ord
 exact (slope_unit F x y z P hit hn).pow.dvd_of_dvd_mul_left ord
end
end Tangent
end
end ProximityPrize.SubmissionBinaryLower.Pole48
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Fixed
def DuoRows50 (tight:Bool) (s J d l:ℕ):Type:=if tight then Price50 s J d l else Col50 s J d
instance (tight:Bool) (s J d l:ℕ):Fintype (DuoRows50 tight s J d l):=by
 cases tight<;>unfold DuoRows50<;>simp only[Bool.false_eq_true,if_false,if_true]<;>infer_instance
abbrev DuoIn50 (t E:K[X]) (F:ContactPoly K):=
 ∃H,Duo50 t E (F.coeff 0) (F.coeff 1) H
theorem pointDuo [Fintype K] (t E:K[X]) (et:E∣t) (F:ContactPoly K) (s J:ℕ)
  (mon:Monic t) (room:t.natDegree< Fintype.card K) (shape:Shape t F) (p:DuoIn50 t E F):
  ∃T:BiPoly K →ₗ[K] (Price50 s J t.natDegree E.natDegree→ K), ∀G:ContactPoly K,
   s≤ J→s%2=0→F.natDegree≤1→G.natDegree≤ s→ contactDeriv F=0→ contactDeriv G=0 →
   (∀j,(G.coeff j).natDegree≤ J-j) →
   ∀Q:BiPoly K,Q=F.resultant G 1 s→Q.natDegree≤ J+4*s→T Q=0 →
   C (t^(4*s))∣Q:=by
 obtain ⟨e,de,cop⟩:=choose_shift _ _ mon.ne_zero room shape.pr
 refine ⟨equationsDuo e t E s J,?_⟩
 intro G sj even fd gd df dg td Q eq cap zero
 have fx:dXBi (F.coeff 0)=0:=by
  simpa [coeff_contactDeriv] using congrArg (fun p:ContactPoly K=>p.coeff 0) df
 obtain ⟨H,hs⟩:=p
 exact testDuo e t E et s J mon de _ _ H Q (by rw[eq];exact even_flow F G s fd gd df dg even)
  fx (proj_coprime _ _ _ shape.high cop) cap
  (by rw[eq];exact Taper.res _ _ _ _ sj shape.th shape.tf td) even sj hs
   (fun n hn=>by rw[eq];exact hs.res hn sj td) zero
open Tangent47
theorem gateDuo [Fintype K] (t E:K[X]) (et:E∣t) (tight:Bool) (F:ContactPoly (Polynomial K)) (s J top:ℕ)
  (mon:Monic t) (room:t.natDegree< Fintype.card K)
  (z:Fin (top+1)↪K) (shape:∀i,Shape t (evalZContact F (z i)))
  (p:tight=true→∀i,DuoIn50 t E (evalZContact F (z i))):
  ∃T:BiPoly (Polynomial K) →ₗ[K] (Fin (top+1)×DuoRows50 tight s J t.natDegree E.natDegree→ K),
   ∀G:ContactPoly (Polynomial K),
   s≤ J→s%2=0→F.natDegree≤1→G.natDegree≤ s→ contactDeriv F=0→ contactDeriv G=0 →
   totalDegree G≤ J →
   ∀Q:BiPoly (Polynomial K),Q=F.resultant G 1 s →
   Q.natDegree≤ J+4*s→(∀k i,((Q.coeff k).coeff i).natDegree≤ top) →
   T Q=0→ C ((t^(4*s)).map C)∣Q:=by
 cases tight with
 | false=> exact gate t F s J top mon room z shape
 | true=>
  have plan:=fun i:Fin (top+1)=>pointDuo t E et (evalZContact F (z i)) s J mon room (shape i) (p rfl i)
  refine ⟨LinearMap.pi (fun i:Fin (top+1)×DuoRows50 true s J t.natDegree E.natDegree=>
   (LinearMap.proj i.2).comp ((plan i.1).choose.comp (specL (z i.1)))),?_⟩
  intro G sj even fd gd df dg td Q eq cap zm zero
  refine interpolate z Q _ (fun k i=>by rw[Fintype.card_fin];exact Nat.lt_succ_of_le (zm k i)) ?_
  intro i
  refine (plan i).choose_spec (evalZContact G (z i)) sj even
   (natDegree_map_le.trans fd) (natDegree_map_le.trans gd) (sd_d _ _ df) (sd_d _ _ dg)
   ?_ (specialize Q (z i)) (by rw[eq,spec_res]) (natDegree_map_le.trans cap) ?_
  ·intro j
   rw[evalZContact,coeff_map,Polynomial.coe_mapRingHom]
   refine natDegree_map_le.trans ?_
   by_cases h:G.coeff j=0
   ·simp[h]
   have:=totalCap_coeff (totalDegree_le.mp td) j h
   omega
  ·ext v
   exact congrFun zero (i,v)
end Fixed
section
open B6402FibreSlice B6402LocatorDivision BCHKSSubstitutionVanish
variable {ι:Type} [Fintype ι] [DecidableEq ι]
def stack {A B V:Type} [AddCommMonoid V] [Module K V]
  (f:V →ₗ[K] (A→ K)) (g:V →ₗ[K] (B→ K)):V →ₗ[K] (A⊕B→ K) where
 toFun x:=Sum.elim (f x) (g x)
 map_add' x y:=by funext a;cases a<;>simp
 map_smul' c x:=by funext a;cases a<;>simp
omit [CharP K 2] in
theorem stack_zero {A B V:Type} [AddCommMonoid V] [Module K V]
  (f:V →ₗ[K] (A→ K)) (g:V →ₗ[K] (B→ K)) (x:V)
  (test:stack f g x=0):f x=0∧g x=0:=
 ⟨funext (fun a=>congrFun test (.inl a)),funext (fun b=>congrFun test (.inr b))⟩
structure FixedData (F:ContactPoly (Polynomial K)) (x:ι↪K) (y:ι→ K[X])
  (k:ι→ℕ) (U:Finset ι) (S:Finset K) (P:K→ K[X]) (t:K[X]) (H:ℕ) where
 D:K[X]
 E:K[X]
 A:K[X][X]
 B:K[X][X]
 dm:D.Monic
 em:E.Monic
 tm:t.Monic
 it:E∣t
 cop:IsCoprime D E
 ac:Mandatory.Cap A H
 bc:Mandatory.Cap B H
 shape: ∀z∈S,Fixed.Shape t (evalZContact F z)
 dc: ∀z∈S,Mandatory.Center D A B F z (P z)
 ec: ∀z∈S,Mandatory.Center E A B F z (P z)
 fac: ∀z∈S,∃L:K[X],((evalZContact F z).coeff 1).eval (P z)=D*E*L∧IsCoprime t L
 hn: ∀z∈S,((evalZContact F z).coeff 1).eval (P z)≠0
 te: ∀i∈U,X-C (x i)∣E
 force: ∀i∈U,∀z∈S,(P z).eval (x i)=(y i).eval z
 tight:Bool
 strong:tight=true→∀z∈S,Fixed.DuoIn50 t E (evalZContact F z)
 free: ∀i,k i≠0→i∉U→IsCoprime (X-C (x i)) t
def FixedPrize (F G:ContactPoly (Polynomial K)) (x:ι↪K) (y:ι→ K[X])
  (k:ι→ℕ) (U:Finset ι) (S:Finset K) (P:K→ K[X]) (t:K[X]) (s d b:ℕ):Prop:=
 (∀i,k i=0→Tangent47.fibre F (x i) (y i) 1≠0 →
  OrdGE (F.resultant G 1 s) (x i) (y i) d) ∧
 (∀i∈U,OrdGE (F.resultant G 1 s) (x i) (y i) (s+2*b)) ∧
 ∀z∈S,evalContact (evalZContact F z) (P z)=0 →
  ∃W:K[X],evalContact (evalZContact G z) (P z)=t^(4*s)*W ∧
   (∀i,k i=0→(P z).eval (x i)=(y i).eval z→(Tangent47.fibre F (x i) (y i) 1).eval z≠0 →
     (X-C (x i))^(2*d)∣W) ∧
   (∀i∈U,(X-C (x i))^(2*b)∣W)
variable {F:ContactPoly (Polynomial K)} {x:ι↪K} {y:ι→ K[X]} {k:ι→ℕ} {U:Finset ι}
  {S:Finset K} {P:K→ K[X]} {t:K[X]} {H:ℕ}
namespace FixedData
variable (p:FixedData F x y k U S P t H)
abbrev Charge (s J top d b:ℕ):=
 (Fin (top+1) × Fixed.DuoRows50 p.tight s J t.natDegree p.E.natDegree) ⊕
 (Fin (top+(J+4*s)*H+1) × Mandatory.Box (s/2) p.D.natDegree) ⊕
 (Fin (top+(J+4*s)*H+1) × Mandatory.Box (s/2+b) p.E.natDegree) ⊕
 ({i // k i=0} × Tangent47.Box d (top+2*d*H))
end FixedData
end
section
open B6402MissedFibres B6402LocatorDivision BCHKSSubstitutionVanish Tangent47
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {F:ContactPoly (Polynomial K)} {x:ι↪K} {y:ι→ K[X]} {k:ι→ℕ} {U:Finset ι}
section
variable {S:Finset K} {P:K→ K[X]} {t:K[X]} {H:ℕ}
namespace FixedData
variable (p:FixedData F x y k U S P t H)
include p
theorem prize [Fintype K] (s J top d b q:ℕ) (G:ContactPoly (Polynomial K)) (Q:Tri K)
  (lf:F.natDegree≤1) (df:contactDeriv F=0) (lg:G.natDegree≤ s)
  (hy:∀i,(y i).natDegree≤ q) (hf:mixed q F≤ H)
  (eq:F.resultant G 1 s=C ((t^(4*s)).map C)*Q)
  (zd:∀i j,((Q.coeff i).coeff j).natDegree≤ top)
  (zz:∀i j l,(((lineShiftHom (x i) (y i) Q).coeff j).coeff l).natDegree≤ top)
  (qd:Q.natDegree≤ J) (room:top+H< Fintype.card K)
  (fl:∀z:K,flow ((evalZContact F z).coeff 0) ((evalZContact F z).coeff 1) (specialize Q z)=0)
  (z:Fin (top+J*H+1)↪K) (zs:∀i,z i∈S) (qh:q≤ H)
  (dD:∀z∈S,Mandatory.Order p.D (taylor (P z) (specialize Q z)) s)
  (dE:∀z∈S,Mandatory.Order p.E (taylor (P z) (specialize Q z)) (s+2*b))
  (sh:∀i,k i=0→Tangent.Sheared F (x i) (y i) Q d):
  FixedPrize F G x y k U S P t s d b:=by
 refine ⟨?_,?_,?_⟩
 ·intro i hi hn
  exact Mandatory.multiple_order _ _ _ _ _ _ eq
   (Tangent.lift F Q (x i) (y i) q H top d lf df (sh i hi) (hy i) hf (zz i) fl room hn)
 ·intro i hi
  apply Mandatory.multiple_order _ _ _ _ _ _ eq
  refine Mandatory.hit_mixed z Q p.E (fun j=>P (z j)) (x i) (y i) (s+2*b) top J q
   (p.te i hi) (fun j=>p.force i hi _ (zs j)) (fun j=>dE _ (zs j)) ?_ qd (hy i) zd
  rw[Fintype.card_fin,mul_comm q J]
  exact Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.mul_le_mul_left J qh) top)
 intro w hw onF
 obtain ⟨L,fac,free⟩:=p.fac w hw
 obtain ⟨V,hV⟩:=Mandatory.raw_pay w (P w) p.D p.E t L F G s b Q lf lg onF p.it p.cop (p.hn w hw)
  eq fac free (dD w hw) (dE w hw)
 rw[mul_assoc] at hV
 refine ⟨p.E^(2*b)*V,hV,?_,?_⟩
 ·intro i hi fit unit
  exact Tangent.fitted F G Q (x i) (y i) w s d (P w) _ t lf lg df (sh i hi) (fl w)
   eq p.tm.ne_zero hV fit unit onF
 ·intro i hi
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (p.te i hi) _) _
end FixedData
end
section
variable {S:Finset K} {P:K→ K[X]} {t:K[X]} {H:ℕ}
namespace FixedData
variable (p:FixedData F x y k U S P t H)
theorem samples {A:Finset K} {n:ℕ} (size:n≤ A.card):
  ∃z:Fin n ↪ K,∀i,z i∈A:=by
 let f:Fin n ↪ A:=(Fin.castLEEmb (show n≤ Fintype.card A by simpa using size)).trans
  (Fintype.equivFin A).symm.toEmbedding
 exact ⟨⟨fun i=>(f i).val,fun _ _ h=>f.injective (Subtype.ext h)⟩,fun i=>(f i).property⟩
set_option maxHeartbeats 1300000 in
theorem gate [Fintype K] (s J top d b q:ℕ)
  (lf:F.natDegree≤1) (df:contactDeriv F=0)
  (hy:∀i,(y i).natDegree≤ q) (hf:mixed q F≤ H)
  (room:top+H< Fintype.card K) (tr:t.natDegree< Fintype.card K)
  (size:top+(J+4*s)*H< S.card) (qh:q≤ H) (sj:s≤ J) (even:s%2=0):
  ∃T:Tri K →ₗ[K] (p.Charge s J top d b→ K),
   ∀G:ContactPoly (Polynomial K),G.natDegree≤ s→ contactDeriv G=0→totalDegree G≤ J →
   ∀Q:Tri K,Q=F.resultant G 1 s→Q≠0→Q.natDegree≤ J+4*s →
   (∀k i,((Q.coeff k).coeff i).natDegree≤ top)→WtLE 0 q 1 top Q →
   T Q=0→FixedPrize F G x y k U S P t s d b:=by
 obtain ⟨z,zs⟩:=samples size
 obtain ⟨w,ws⟩:=samples (show top+1≤ S.card by omega)
 obtain ⟨Tf,lfixed⟩:=Fixed.gateDuo t p.E p.it p.tight F s J top p.tm tr w (fun i=>p.shape _ (ws i)) (fun e i=>p.strong e _ (ws i))
 obtain ⟨Td,ld⟩:=Mandatory.gate p.D F p.A p.B (s/2) (J+4*s) top H p.dm p.ac p.bc z
  (fun i=>⟨_,p.dc _ (zs i)⟩)
 obtain ⟨Te,le⟩:=Mandatory.gate p.E F p.A p.B (s/2+b) (J+4*s) top H p.em p.ac p.bc z
  (fun i=>⟨_,p.ec _ (zs i)⟩)
 let Tk:Tri K →ₗ[K] (({i // k i=0} × Tangent47.Box d (top+2*d*H))→K):=
  LinearMap.pi (fun r=>(LinearMap.proj r.2).comp (Tangent.equations F (x r.1.val) (y r.1.val) d _))
 obtain ⟨cut,clear⟩:=divider (t^(4*s)) (pow_ne_zero _ p.tm.ne_zero)
 refine ⟨stack Tf ((stack Td (stack Te Tk)).comp cut),?_⟩
 intro G gs dg td Q eq qn qd zd wt test
 obtain ⟨tf,tests⟩:=stack_zero _ _ _ test
 obtain ⟨td0,tests⟩:=stack_zero Td (stack Te Tk) (cut Q) tests
 obtain ⟨te,tk⟩:=stack_zero Te Tk (cut Q) tests
 have E:=clear Q (lfixed G sj even lf gs df dg td Q eq qd zd tf)
 have fl:=reduced_flow F G s lf gs df dg even t p.tm.ne_zero (cut Q) (eq.symm.trans E)
 have zz:=quotient_seed Q _ (cut Q) qn E _ zd
 have ss:=(fun i=>shift_cap Q (cut Q) _ (x i) (y i) (hy i) wt qn E)
 have qq:(cut Q).natDegree≤ J+4*s:=(natDegree_le_of_dvd ⟨_,E.trans (mul_comm _ _)⟩ qn).trans qd
 apply p.prize s (J+4*s) top d b q G (cut Q) lf df gs hy hf (eq.symm.trans E) zz ss qq
  room fl z zs qh
 ·intro l hl
  have:=ld _ lf df fl qq zz td0 l _ (p.dc l hl)
  rwa [show 2*(s/2)=s by omega] at this
 ·intro l hl
  have:=le _ lf df fl qq zz te l _ (p.ec l hl)
  rwa [show 2*(s/2+b)=s+2*b by omega] at this
 intro i hi
 apply Tangent.sufficient F _ _ _ d top q H (hy i) hf (ss i)
 exact funext fun r=>congrFun tk (⟨i,hi⟩,r)
end FixedData
end
end
section
open B6402MissedFibres BCHKSSubstitutionVanish
variable {ι:Type} {q d:ℕ}
def Moved (x:ι↪K) (S:Finset K) (P:K→ K[X]) (t:K[X]) (bonus:K→ℕ)
  (F G:ContactPoly (Polynomial K)):Prop:=
 ∀z∈S,evalContact (evalZContact F z) (P z)=0 →
  ∃R:K[X],R≠0∧bonus z≤ R.natDegree∧IsCoprime R t ∧
   (∀i,IsCoprime (X-C (x i)) R)∧R∣evalContact (evalZContact G z) (P z)
def Travel (E:Type) (F:ContactPoly (Polynomial K)) (x:ι↪K) (y:ι→ K[X]) (U:Finset ι)
  (S:Finset K) (P:K→ K[X]) (t:K[X]) (s J w W top h:ℕ) (bonus:K→ℕ):Prop:=
 ∃T:Tri K →ₗ[K] (E→ K),
  ∀G:ContactPoly (Polynomial K),G.natDegree≤ s→ contactDeriv G=0 →
  ∀Q:Tri K,Q=F.resultant G 1 s→Q.natDegree≤ J→(∀k i,((Q.coeff k).coeff i).natDegree≤ top) →
  (∀k,(Q.coeff k).natDegree≤ W-w*k)→(∀i∈U,OrdGE Q (x i) (y i) h) →
  T Q=0→Moved x S P t bonus F G
omit [CharP K 2] in
theorem travel_zero (F:ContactPoly (Polynomial K)) (x:ι↪K) (y:ι→ K[X]) (U:Finset ι)
  (S:Finset K) (P:K→ K[X]) (t:K[X]) (s J w W top h:ℕ):
  Travel Empty F x y U S P t s J w W top h 0:=
 ⟨0,fun _ _ _ _ _ _ _ _ _ _ _ _ _=>⟨1,one_ne_zero,Nat.zero_le _,isCoprime_one_left,
  fun _=>isCoprime_one_right,one_dvd _⟩⟩
namespace Graph
variable (g:Graph K q d)
def Passage (A:K[X]) (F:ContactPoly (Polynomial K)) (x:ι↪K)
  (P:K→ K[X]) (t:K[X]) (a:ℕ) (bonus:K→ℕ):Prop:=
 ∀z∈g.S,∃μ b e h:K[X],Nonempty (Frame (g.r z) A μ (evalZContact F z)) ∧
  IsCoprime (g.r z) t∧(∀i,IsCoprime (X-C (x i)) (g.r z)) ∧
  g.r z=b*e∧b∣P z-μ∧IsCoprime (g.r z) h∧((evalZContact F z).coeff 1).eval (P z)=b^4*h ∧
  bonus z≤ a*d+4*a*e.natDegree
theorem travel [Fintype K] (D s a J w W top h:ℕ) (bonus:K→ℕ) (A:K[X]) (n:ℕ→ℕ)
  (x:ι↪K) (y:ι→ K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree≤ q)
  (dt:top+q*J≤ q*D) (nz:A≠0)
  (room:∀k≤ J,A.natDegree+(h-k)*U.card+n k≤ Fintype.card K)
  (size:d+2*(A.natDegree+(W+D*d))< g.S.card*d) (hd:5*a≤ D)
  (capacity:∀k≤ J,(W-w*k)+D*d<(h-k)*U.card+2*n k)
  (F:ContactPoly (Polynomial K)) (P:K→ K[X]) (t:K[X])
  (fd:F.natDegree≤1) (df:contactDeriv F=0) (even:s%2=0) (al:a≤ s)
  (pa:g.Passage A F x P t a bonus):
  Travel (rows s a J q n) F x y U g.S P t s J w W top h bonus:=by
 obtain ⟨T,law⟩:=g.gate D s a J w W top h A n x y U yd dt nz room size hd capacity
 refine ⟨T,?_⟩
 intro G gd dg Q eq deg zc wc ord test z hz onF
 have all:=law F G fd gd df dg even (fun i hi=>by
  obtain ⟨μ,_,_,_,p,_⟩:=pa i hi
  exact ⟨μ,p⟩) Q eq deg zc wc ord test z hz
 obtain ⟨μ,b,e,h',⟨p⟩,ct,cx,br,bp,ch,eh,bon⟩:=pa z hz
 have en:e≠0:=right_ne_zero_of_mul (br ▸ p.rn)
 have re:e∣g.r z:=⟨b,by rw[br,mul_comm]⟩
 refine ⟨g.r z^a*e^(4*a),mul_ne_zero (pow_ne_zero _ p.rn) (pow_ne_zero _ en),?_,
  ct.pow_left.mul_left (ct.of_isCoprime_of_dvd_left re).pow_left,
  fun i=>(cx i).pow_right.mul_right ((cx i).of_isCoprime_of_dvd_right re).pow_right,?_⟩
 ·rw[natDegree_mul (pow_ne_zero _ p.rn) (pow_ne_zero _ en),natDegree_pow,natDegree_pow]
  have rd:(g.r z).natDegree=d:=g.rd z hz
  rwa [rd]
 ·have ew:=resultant_on_witness (evalZContact F z) (evalZContact G z) (P z) s (natDegree_map_le.trans fd)
   (natDegree_map_le.trans gd) onF
  rw[eh] at ew
  rw[eq] at all
  simp only[spec_res] at all
  exact (p.cone (evalZContact G z) s).boost a al all (P z) b e h' _ br bp ch ew
end Graph
end
section
open B6402MissedFibres B6402LocatorDivision BCHKSSubstitutionVanish Tangent47
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {F:ContactPoly (Polynomial K)} {x:ι↪K} {y:ι→ K[X]} {k:ι→ℕ} {U:Finset ι}
  {S:Finset K} {P:K→ K[X]} {t:K[X]} {H:ℕ}
open B6402QuotientSpace
def raw (F:ContactPoly (Polynomial K)) (w W s q T:ℕ):Global K w W s q T →ₗ[K] Tri K where
 toFun u:=F.resultant (source q T u) 1 s
 map_add' u v:=by
  simp only[source_add,resultant_deg1_char2,coeff_add,add_mul,Finset.sum_add_distrib]
 map_smul' c u:=by
  simp only[source_smul,resultant_deg1_char2,cC,coeff_C_mul,mul_assoc,← Finset.mul_sum]
  rw[RingHom.id_apply,Algebra.smul_def];rfl
namespace FixedData
variable (p:FixedData F x y k U S P t H)
