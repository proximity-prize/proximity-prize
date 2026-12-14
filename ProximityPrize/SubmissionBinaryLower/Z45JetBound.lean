import ProximityPrize.SubmissionBinaryLower.GroupOfZ45Jet
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]
variable {S : Source F} {η : BF64 →+* F} {p : F[X]}
variable {a b c Zp W : F[X]}
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)

theorem finish_jet [IsAlgClosed F] (η : BF64 →+* F) (M B J D : F[X]) (μ : F)
    (eq : M=linear η low5+(linear η high5)^(2^7))
    (deg : M.natDegree=2097152) (jn : J≠0) (mn : M≠0) (nn : μ≠0)
    (h : ℕ) (s R : Finset F)
    (bd : B.natDegree≤s.card+h)
    (small : s.card+h ≤200000)
    (id : J=M*D+C μ*B) (zero : ∀ i, i < 7 → hasseD (2^i) J D=0)
    (hit : ∀ x∈R, M.eval x=0 ∧ B.eval x=0 ∧ D.eval x≠0)
    (first : ∀ x∈s, x∉R → B.eval x=0 ∧ D.eval x=0) :
    2*R.card≤23000+h := by
  by_cases empty : R.card=0
  · omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
  have dn : D≠0 := by intro n;apply (hit _ hx).2.2;rw [n,eval_zero]
  obtain ⟨S,p,g,f,gn,hj,hd,dy⟩ := make_jet η M B J D μ eq deg dn jn mn nn (bd.trans small) id zero
  have joint : Joint S R := by
    intro y hy
    obtain ⟨m,b,d⟩ := hit y hy
    have j : J.eval y=0 := by rw [id,eval_add,eval_mul,eval_mul,m,b,zero_mul,mul_zero,add_zero]
    rw [hd,eval_mul,eval_pow] at d
    have ge := (mul_ne_zero_iff.mp d).1
    have en : S.e.eval y≠0 := by intro n;apply d;rw [n,zero_pow (by decide : (2:ℕ)^7≠0),mul_zero]
    rw [hj,eval_mul,eval_pow] at j
    have j0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp j).resolve_left ge)
    have hs : S.U=M*S.e^(2^7)+S.J^(2^7) := by
      rw [eq,f.ej,f.eu,f.len,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_pow]
      linear_combination -((linear η high5)^(2^7)*S.e^(2^7))*CharTwo.two_eq_zero (R:=F[X])
    exact ⟨j0,by rw [hs,eval_add,eval_mul,eval_pow,eval_pow,m,j0,zero_mul,
      zero_pow (by decide : (2:ℕ)^7≠0),add_zero],en⟩
  have lost (y : F) (hy : y∈s \ R) : 1≤g.rootMultiplicity y := by
    obtain ⟨ins,out⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨b,d⟩ := first y ins out
    have j : J.eval y=0 := by rw [id,eval_add,eval_mul,eval_mul,d,b,mul_zero,mul_zero,add_zero]
    apply (rootMultiplicity_pos gn).mpr
    by_contra ng
    change g.eval y≠0 at ng
    rw [hj,eval_mul,eval_pow] at j
    rw [hd,eval_mul,eval_pow] at d
    have j0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp j).resolve_left ng)
    have e0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp d).resolve_left ng)
    obtain ⟨u,v,w⟩ := f.red
    have t := congrArg (eval y) w
    simp only [eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at t
    exact zero_ne_one t
  have low := (Finset.sum_le_sum lost).trans (sum_multiplicities_le_degree g _)
  rw [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_sdiff] at low
  have inter := Finset.card_le_card (show R ∩ s ⊆ R from Finset.inter_subset_left)
  have high := finish_joint f joint
  omega

end
end ProximityPrize.SubmissionBinaryLower.B6445Zero

