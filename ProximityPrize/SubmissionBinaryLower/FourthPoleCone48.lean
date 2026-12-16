import ProximityPrize.SubmissionBinaryLower.FourthPoleTop48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
def Span2 {A:Type} [CommRing A] (a b p:A) := ∃u:A,a∣p-b*u

namespace Span2
variable {A:Type} [CommRing A] {a b p:A}
theorem sum {ι:Type} (s:Finset ι) (f:ι→ A)
    (h:∀i∈s,Span2 a b (f i)) : Span2 a b (∑i∈s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u,hu⟩:=h i (by simp)
    obtain ⟨v,hv⟩:=ih (fun j hj => h j (by simp [hj]))
    refine ⟨u+v,?_⟩
    rw [Finset.sum_insert hi,mul_add,add_sub_add_comm]
    exact dvd_add hu hv

theorem either (h:a∣p ∨ b∣p) : Span2 a b p := by
  rcases h with d|⟨u,h⟩
  · exact ⟨0,by simpa using d⟩
  exact ⟨u,by rw [h,sub_self];exact dvd_zero _⟩

theorem power (r H J L W:A) (i s j:ℕ) (hi:i≤ s) :
    Span2 (r^(4*s+j)) (H^(s+1-j)) (W*(r^4*(r*J+H*L))^i*(r^4*H)^(s-i)) := by
  rw [mul_pow,mul_pow,add_pow,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
  apply sum
  intro k hk
  replace hk:=Finset.mem_range.mp hk
  rw [mul_pow r J,mul_pow H L,←pow_mul,←pow_mul]
  apply either
  by_cases e : j≤ k
  · left
    have d : r^(4*s+j)∣r^(4*i)*r^k*r^(4*(s-i)) := by
      rw [←pow_add,←pow_add]
      exact pow_dvd_pow _ (by omega)
    apply d.trans
    exact ⟨W*J^k*H^(i-k)*L^(i-k)*(i.choose k:A)*H^(s-i),by ring⟩
  right
  have d : H^(s+1-j)∣H^(i-k)*H^(s-i) := by
    rw [←pow_add]
    exact pow_dvd_pow _ (by omega)
  apply d.trans
  exact ⟨W*r^(4*i)*r^k*J^k*L^(i-k)*(i.choose k:A)*r^(4*(s-i)),by ring⟩
end Span2

def pull (μ r:K[X]) (P:K[X][X]) := (taylor μ P).comp (C r*X)

structure Cone (s:ℕ) (μ r:K[X]) (H Q:K[X][X]) : Prop where
  rn : r≠0
  cop : IsCoprime H.leadingCoeff r
  deg : H.natDegree=4
  base : C (r^(4*s))∣pull μ r Q
  all : ∀j:ℕ, Span2 (C (r^(4*s+j))) (H^(s+1-j)) (pull μ r Q)

theorem from_shape (s:ℕ) (μ r:K[X]) (H J L:K[X][X]) (F G:K[X][X][X])
    (rn:r≠0) (cop:IsCoprime H.leadingCoeff r) (deg:H.natDegree=4)
    (h:pull μ r (F.coeff 1)=C r^4*H)
    (f:pull μ r (F.coeff 0)=C r^4*(C r*J+H*L)) :
    Cone s μ r H (F.resultant G 1 s) := by
  have hom : pull μ r=fun P:K[X][X]=>compRingHom (C r*X) (compRingHom (X+C μ) P) := by
    funext P
    simp [pull,taylor_apply]
  refine ⟨rn,cop,deg,?_,fun j=> ?_⟩
  · rw [resultant_deg1_char2,hom,map_pow]
    simp only [map_sum,map_mul,map_pow]
    apply Finset.dvd_sum
    intro i hi
    replace hi:=Finset.mem_range.mp hi
    change C r^(4*s)∣pull μ r (G.coeff i)*(pull μ r (F.coeff 0))^i*(pull μ r (F.coeff 1))^(s-i)
    rw [h,f,mul_pow,mul_pow,←pow_mul,←pow_mul]
    have eq : C r^(4*s)=C r^(4*i)*C r^(4*(s-i)) := by rw [←pow_add];congr 1;omega
    rw [eq]
    exact mul_dvd_mul (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)
  rw [resultant_deg1_char2,hom,map_pow]
  simp only [map_sum,map_mul,map_pow]
  apply Span2.sum
  intro i hi
  change Span2 _ _ (pull μ r (G.coeff i)*(pull μ r (F.coeff 0))^i*(pull μ r (F.coeff 1))^(s-i))
  rw [h,f]
  exact Span2.power _ _ _ _ _ _ _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))


end
end ProximityPrize.SubmissionBinaryLower.Pole48
