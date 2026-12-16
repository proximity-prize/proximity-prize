import ProximityPrize.SubmissionBinaryLower.FourthPoleEven48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Fixed
def specL (z:K) : BiPoly (Polynomial K) →ₗ[K] BiPoly K where
  toFun Q := specialize Q z
  map_add' _ _:=Polynomial.map_add _
  map_smul' c Q := by
    apply Polynomial.ext
    intro k
    simp only [spec_coeff,RingHom.id_apply,Polynomial.coeff_smul]
    apply Polynomial.ext
    intro j
    simp only [coeff_map,Polynomial.coeff_smul,coe_evalRingHom,eval_smul,smul_eq_mul]

theorem reconstruction {ι:Type*} [Fintype ι] (z:ι↪K) (P:K[X][X])
    (size:∀i,(P.coeff i).natDegree< Fintype.card ι) :
    P=∑j:ι, ((P.map (evalRingHom (z j))).map C)*C (Lagrange.basis Finset.univ z j) := by
  apply Polynomial.ext
  intro i
  have H := Lagrange.eq_interpolate (s:=Finset.univ) (v:=z) z.injective.injOn
    (f:=P.coeff i) (degree_le_natDegree.trans_lt (by rw [Finset.card_univ,Nat.cast_lt];exact size i))
  rw [Lagrange.interpolate_apply] at H
  simp only [finset_sum_coeff,coeff_mul_C,coeff_map,coe_evalRingHom]
  exact H

theorem interpolate {ι:Type*} [Fintype ι] (z:ι↪K) (Q:BiPoly (Polynomial K)) (t:K[X])
    (size:∀k i,((Q.coeff k).coeff i).natDegree< Fintype.card ι)
    (div:∀i:ι,C t∣specialize Q (z i)) :
    C (t.map C) ∣ Q := by
  refine (C_dvd_iff_dvd_coeff _ _).mpr ?_
  intro k
  rw [reconstruction z _ (size k)]
  refine Finset.dvd_sum fun i _=>dvd_mul_of_dvd_left ?_ _
  have h:=(C_dvd_iff_dvd_coeff _ _).mp (div i) k
  rw [spec_coeff] at h
  obtain ⟨U,hu⟩:=h
  rw [hu,Polynomial.map_mul]
  exact dvd_mul_right _ _

def Col (s J d:ℕ) :=
  Σ k:Fin (J+4*s+1),Fin ((2*s-(k.val-J)/2)*d)
instance (s J d:ℕ):Fintype (Col s J d):=by unfold Col;infer_instance

def equations (e t:K[X]) (s J:ℕ) :
    BiPoly K →ₗ[K] (Col s J t.natDegree→ K) where
  toFun Q k := ((span e (Q.coeff k.1))%ₘ(t^(4*s))).coeff
    (2*((k.1.val-J)/2*t.natDegree+k.2))
  map_add' Q R := by
    funext k
    simp only [coeff_add,span,derivative_add,mul_add,add_add_add_comm,
      add_modByMonic,Pi.add_apply]
  map_smul' c Q := by
    funext k
    simp only [Polynomial.coeff_smul,span,derivative_smul,mul_smul_comm,←smul_add,
      smul_modByMonic,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
end Fixed


end
end ProximityPrize.SubmissionBinaryLower.Pole48
