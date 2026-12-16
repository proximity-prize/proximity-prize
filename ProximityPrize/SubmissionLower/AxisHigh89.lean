import ProximityPrize.SubmissionLower.AxisStep89
import ProximityPrize.SubmissionLower.AxisBoost89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {q : Surface} {H F : Equation} {P Q : Jet}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

variable {G:Pade.Row SeedField} {b x d e k t:ℕ}

theorem count_tail (N:Native G) (gp:G.primitive) (dd:axis N.poly 1=d)
    (h:NativeWitnessBank.witnessed N {q} H) (hy:e≤axisDegree H 1)
    (lo:160≤d) {t:ℕ} (ok:t≤k)
    {V:Submodule FX Jet} [Module.Finite FX V] (w:Shelf q V b x d k t) :
    finrank FX V ≤ wide N b x * tailBill d e k t := by
  by_cases live:t≤90000/d
  · have cut:tailBill d e k t = bill d e k t + tailBill d e k (t+1) :=
      (Finset.sum_eq_sum_Ico_succ_bot (f:=bill d e k) (by omega: t<90000/d+1))
    rw [cut,mul_add]
    rcases Nat.eq_or_lt_of_le ok with last|next
    · have r:=col_bound V w.shape
      have l:t≤900:=live.trans ((maxLevel lo).trans (by decide))
      have c:d*t≤90000:=by rw [mul_comm];exact (Nat.le_div_iff_mul_le (by omega)).mp live
      have eq:(90000-d*t+1)*(900-t+1) = bill d e k t:=by
        rw [bill,if_neg (by omega),if_pos last]
        congr 1 <;>omega
      rw [eq] at r
      apply le_add_right
      unfold wide
      exact r.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega)))
    · obtain ⟨V',f',w',cost⟩:=step N gp dd h hy lo live next w
      exact cost.trans (Nat.add_le_add_left (count_tail (t:=t+1) (V:=V') N gp dd h hy lo next w') _)
  · have z:∀ P∈V,P=0:=by
      intro P pv
      by_contra pn
      have cap:=w.capped _ pv pn
      rw [mul_comm] at cap
      exact live ((Nat.le_div_iff_mul_le (by omega)).mpr cap)
    rw [done_zero z];omega
termination_by k-t

theorem high_cut (N:Native G) (gp:G.primitive) (dd:axis N.poly 1=d)
    (h:NativeWitnessBank.witnessed N {q} H) (hy:e≤axisDegree H 1)
    (lo:160≤d)
    (V:Submodule FX Jet) (shape:∀ P∈V,Rows P 4104 900 401000 90000)
    (ord:∀ P∈V,OrderAt q P k) :
    finrank FX V ≤ 4105*401001*high d e k := by
  apply finite_rank_or_zero
  intro instanceV
  refine scale_out _ _ (900*G.graphDegree) (900*axis N.poly 0) _ _ ?_
  intro t
  obtain ⟨V',f',dim,sh,good⟩:=boost V shape ord t
  let w:Shelf q V' (4104+t*(4104+1)) (401000+t*(401000+1)) d k 0 :=
    ⟨by simpa using sh,good,by simp⟩
  have est:=count_tail N gp dd h hy lo (Nat.zero_le _) w
  rw [←dim]
  simpa only [wide,tailBill,Nat.Ico_zero_eq_range,high,
    show 4104+t*(4104+1)+900*G.graphDegree+1=(t+1)*4105+900*G.graphDegree by ring,
    show 401000+t*(401000+1)+900*axis N.poly 0+1=(t+1)*401001+900*axis N.poly 0 by ring] using est

end Research6966.AxisWitness89
end

