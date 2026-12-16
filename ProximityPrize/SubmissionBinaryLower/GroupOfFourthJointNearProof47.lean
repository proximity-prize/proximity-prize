import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTangentCapture47
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFiniteChart6407
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
set_option Elab.async false

section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Tangent47
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K : Type} [Field K] [CharP K 2]
section
noncomputable section
private theorem seedW {P:BiPoly (Polynomial K)} {q h:ℕ} (x:K) (y:K[X])
    (hy:y.natDegree≤ q) (hp:WtLE 0 q 1 h P) (i j:ℕ) :
    (((lineShiftHom x y P).coeff j).coeff i).natDegree≤ h := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro l hl
  by_contra hn
  have hh:=P64C6Weights.lineShift_weight P x y q h hp hy i j l hn
  simp only [zero_mul,zero_add,one_mul] at hh
  omega


open B6407Prefix

theorem lift_order [Fintype K] (F G:ContactPoly (Polynomial K)) (x:K) (y:K[X])
    {s d q H T:ℕ} (hy:y.natDegree≤ q) (hf:mixed q F≤ H) (hg:mixed q G≤ T)
    (room:T+s*H+H < Fintype.card K)
    (ordinary:∀z:K, (fibre F x y 1).eval z ≠ 0 →
      OrdinaryOrder ((lineShiftHom x y (resultant F G 1 s)).map (mapRingHom (evalRingHom z))) d)
    (hn:fibre F x y 1≠0) : OrdGE (resultant F G 1 s) x y d := by
  intro i j ij
  let Q:=lineShiftHom x y (resultant F G 1 s)
  let a:=(Q.coeff j).coeff i
  suffices h : a*fibre F x y 1=0 from (mul_eq_zero.mp h).resolve_right hn
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
  · intro z
    rw [id_eq,eval_mul]
    by_cases hz:(fibre F x y 1).eval z=0
    · rw [hz,mul_zero]
    have o:=ordinary z hz i j ij
    simp only [coeff_map,coe_mapRingHom,coe_evalRingHom] at o
    exact mul_eq_zero_of_left o _
  · exact natDegree_mul_le.trans_lt ((Nat.add_le_add (seedW x y hy
      (resultant_weight F G q H T s hf hg) i j) (fibre_cap x y hy hf 1)).trans_lt room)

end
end
section
noncomputable section

theorem power_law [Fintype K] (F G:ContactPoly (Polynomial K)) (x:K) (y:K[X])
    {s d q H T:ℕ} (hy:y.natDegree≤ q) (hf:mixed q F≤ H) (hg:mixed q G≤ T)
    (room:T+s*H+H < Fintype.card K)
    (lin:F.natDegree=1) (gdeg:G.natDegree≤ s) (ev:s%2=0)
    (inv:contactDeriv F=0) (ginv:contactDeriv G=0)
    (tests:TangentTests F G x y s d) : PowerLaw F G x y s d := by
  constructor
  · apply lift_order F G x y hy hf hg room
    intro z hn
    exact ordinary47 F G x y s d lin gdeg ev inv ginv z hn
      (fun a b ab => powerShear_eval _ _ _ _ _ z hn (tests a b ab))
  · intro z P onF fit hn
    exact fitted47 F G x y s d lin gdeg ev inv ginv z P onF fit hn
      (fun a b ab => powerShear_eval _ _ _ _ _ z hn (tests a b ab))

end
end
section
noncomputable section

open B6401KerDOrders B6407Prefix
theorem zero_site (x:K) (P:K[X]) (f:BiPoly K) :
    ((shiftBi x (P.eval x) f).coeff 0).coeff 0 = (f.eval P).eval x := by
  let Q:=P.comp (C x+X) - C (P.eval x)
  have q:Q.eval 0=0:=by simp [Q,eval_comp]
  have r:=congrArg (fun p:K[X]=>p.eval 0) (sd_e x (P.eval x) P f)
  change ((shiftBi x _ f).eval Q).eval 0=_ at r
  have b (R:BiPoly K) : (R.eval Q).eval 0 = (R.map (evalRingHom 0)).eval (Q.eval 0) :=
    (Polynomial.eval_map_apply (f:=evalRingHom 0) (p:=R) Q).symm
  rw [b,q,←coeff_zero_eq_eval_zero,
    coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero] at r
  exact r

open B6402HardFactor B6407NativeLabelAssembly B6407Table4Common
open B6407HybridP64 (linePow eval_linePow)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "F" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
variable {u₀ u₁:I→ F} {q:ℕ} {g:Model u₀ u₁ q}
variable {z:F} {P:F[X]} {A:Finset I} (d:NativeAt g z P A)
private theorem slope47 : d.D.F.natDegree≤1 := by
  rw [d.contact]
  exact natDegree_map_le.trans g.slope.le

private theorem shape47 : d.D.F=C d.D.f0+C d.D.f1*X := by
  apply Polynomial.ext
  intro j
  rcases j with _|⟨j⟩
  · simp [KerD45Data.f0,KerD45Data.f1]
  rcases j with _|⟨j⟩
  · simp [KerD45Data.f0,KerD45Data.f1,coeff_mul_X]
  rw [coeff_eq_zero_of_natDegree_lt ((slope47 d).trans_lt (by omega))]
  simp [coeff_mul_X]


set_option maxHeartbeats 270000 in
include d in
theorem fit_unit (i:I) (hk:g.k i=0) (hit:i∈A) :
    (fibre g.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z ≠ 0 := by
  let x:=BinaryIRSProfile.domain i
  have fit:d.D.P.eval x=d.D.y i:=(d.fullFits i).mp (d.fitSet.symm ▸ hit)
  have fity:(linePow u₀ u₁ q i).eval z=d.D.y i:= by rw [eval_linePow,d.received]
  unfold fibre
  rw [←sd_coeff,sd_F,←d.contact,fity]
  rw [←KerD45Data.f1]
  intro hn
  rw [←fit,zero_site] at hn
  have hv:=d.D.hFvan
  rw [←KerD45Data.F] at hv
  rw [shape47 d] at hv
  simp only [evalContact,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
      eval_add,eval_mul,eval_C,eval_X,Polynomial.coe_evalRingHom] at hv
  have fz:=congrArg (fun p:F[X]=>p.eval x) hv
  rw [eval_add,eval_mul,hn,zero_mul,add_zero,eval_zero] at fz
  apply d.exactOrder i
  rw [d.orders,hk]
  apply native_order_converse (k:=0) x (d.D.y i) d.D.f_coord d.D.f0 d.D.f1 (by simpa only [KerD45Data.F] using shape47 d)
  · intro j k jk
    rw [show j=0 by omega,show k=0 by omega,←fit,zero_site]
    exact fz
  · intro j k jk
    rw [show j=0 by omega,show k=0 by omega,←fit,zero_site]
    exact hn

end
end
end ProximityPrize.SubmissionBinaryLower.Tangent47
end
