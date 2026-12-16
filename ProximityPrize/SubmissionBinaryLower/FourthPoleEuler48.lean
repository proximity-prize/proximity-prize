import ProximityPrize.SubmissionBinaryLower.FourthPoleLow48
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
namespace Mandatory
abbrev Box (n d:ℕ) := (Σ p:Fin n,Fin (2*p.val+1)) × Fin d
theorem count (n d:ℕ) : Fintype.card (Box n d)=n^2*d := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>2*i+1)]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>rw [Finset.sum_range_succ,ih];ring

def record (R:K[X]) (n:ℕ) : BiPoly K →ₗ[K] (Box n R.natDegree→ K) where
  toFun Q a := (Q.coeff (2*a.1.1.val-a.1.2.val)%ₘ(R^(a.1.2.val+1))).coeff
    (a.1.2.val*R.natDegree+a.2.val)
  map_add' P Q:=by funext i;simp only [coeff_add,add_modByMonic,Pi.add_apply]
  map_smul' c Q:=by
    funext i
    simp only [Polynomial.coeff_smul,smul_modByMonic,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]

theorem even_step (R:K[X]) (n j k:ℕ) (Q:BiPoly K) (m:Monic R)
    (test:record R n Q=0) (jk:j+k<2*n) (e:j%2=k%2)
    (div:R^j∣Q.coeff k) : R^(j+1)∣Q.coeff k := by
  let V:=Q.coeff k%ₘ(R^(j+1))
  have prior:R^j∣V:=by
    unfold V
    rw [modByMonic_eq_sub_mul_div,pow_succ]
    exact dvd_sub div (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have vs:∀i,j*R.natDegree ≤ i → i < (j+1)*R.natDegree → V.coeff i=0 := by
    intro i hi lo
    let a:Fin n:=⟨(j+k)/2,by omega⟩
    let b:Fin (2*a.val+1):=⟨j,by dsimp [a];omega⟩
    let c:Fin R.natDegree:=⟨i-j*R.natDegree,by rw [Nat.succ_mul] at lo;omega⟩
    have H:=congrFun test (⟨a,b⟩,c)
    change (Q.coeff (2*((j+k)/2)-j)%ₘ(R^(j+1))).coeff (j*R.natDegree+(i-j*R.natDegree))=0 at H
    rw [Nat.add_sub_of_le hi,show 2*((j+k)/2)-j=k by omega] at H
    exact H
  apply (modByMonic_eq_zero_iff_dvd (m.pow (j+1))).mp
  change V=0
  by_contra vn
  have hd:degree V< degree (R^(j+1)):= degree_modByMonic_lt _ (m.pow _)
  rw [degree_eq_natDegree vn,degree_eq_natDegree (m.pow _).ne_zero,Nat.cast_lt,natDegree_pow] at hd
  have ld:=natDegree_le_of_dvd prior vn
  rw [natDegree_pow] at ld
  exact leadingCoeff_ne_zero.mpr vn (vs _ ld hd)

theorem euler (H F V:BiPoly K) (R:K[X]) (n:ℕ)
    (fl:H*dXBi V=F*V.derivative) (fz:F.coeff 0=0)
    (F1:F.coeff 1=(H.coeff 0).derivative)
    (hf:R∣H.coeff 0) (cop:IsCoprime R (H.coeff 0).derivative)
    (m:Monic R) (test:record R n V=0) : Order R V (2*n) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have foc:=flow_order H F V R (2*n) k fl fz F1 ih
    obtain ⟨B,hb⟩:=hf
    rw [hb] at cop foc
    have go (j:ℕ) (hj:j≤2*n-k) : R^j∣V.coeff k := by
      induction j with
      | zero => rw [pow_zero];exact one_dvd _
      | succ j ih =>
        have prev:=ih (by omega)
        by_cases e:j%2=k%2
        · exact even_step R n j k V m test (by omega) e prev
        exact odd_step R B _ j k m.ne_zero cop ((pow_dvd_pow _ hj).trans foc) prev e
    exact go _ le_rfl
end Mandatory


end
end ProximityPrize.SubmissionBinaryLower.Pole48
