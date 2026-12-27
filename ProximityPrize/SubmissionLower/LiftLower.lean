import ProximityPrize.SubmissionLower.LiftJet
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical

variable {i : Fin 2} {U : Polynomial L} {a : SeedPoly}

lemma src_ambient (i : Fin 2) (U : Polynomial L) : src i (MvPolynomial.C (ambient U)) = 0 := by
  rw [src,varyD_C]
  have h : polyCoeffDeriv (seedD i) (ambient U) = 0 := by
    ext n
    rw [polyCoeffDeriv_coeff,ambient,Polynomial.coeff_map,MvPolynomial.algebraMap_eq,
      seedD_const,Polynomial.coeff_zero]
  rw [h,map_zero]

lemma src_comm (i : Fin 2) (U : Polynomial L) : Function.Commute (src i) (tangent U) := by
  intro Q
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [tangent,jetD_C,RingDeriv.map_zero,src,varyD_C,jetD_C]
  | add A B ha hb =>
    simp only [RingDeriv.map_add,ha,hb]
  | mul_X A j ha =>
    have hc : src i (tangent U (MvPolynomial.X j)) = 0 := by
      rw [tangent,jetD_X]
      fin_cases j <;> exact src_ambient i _
    have hx : src i (MvPolynomial.X j) = 0 := varyD_X _ _
    simp only [RingDeriv.leibniz,RingDeriv.map_add,hc,hx,mul_zero,zero_mul,zero_add,
      add_zero,ha]
    ring

lemma iter_add (D : RingDeriv Source2) (n : ℕ) (A B : Source2) :
    D^[n] (A+B) = D^[n] A + D^[n] B := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,RingDeriv.map_add]

lemma adjust_seed (i : Fin 2) (a b : SeedPoly) (U : Polynomial L) (Q : Source2) :
    adjust i a U (seed b*Q) =
      seed b*tangent U Q + seed (a*seedD i b)*Q + seed (a*b)*src i Q := by
  have ht : tangent U (seed b) = 0 := jetD_C _ _ _ _
  have hs : src i (seed b) = seed (seedD i b) := by
    rw [seed,src,varyD_C,coeffDeriv_C]
    rfl
  have hm (u v : SeedPoly) : seed (u*v) = seed u*seed v := by simp [seed]
  rw [adjust,plusD_eq,linD_eq,RingDeriv.leibniz,RingDeriv.leibniz,ht,hs,hm,hm]
  ring

def Lower (z : K) (F U : Polynomial L) (i : Fin 2) (j : ℕ) (Q : Source2) :=
  ∀ u v : ℕ, u < j → u+v ≤ j → atL ((tangent U)^[u] ((src i)^[v] Q)) z F = 0

lemma adjusted_eval {z : K} {F : Polynomial L} {j : ℕ} {Q : Source2}
    (hl : Lower z F U i j Q) (a b : SeedPoly) :
    atL ((adjust i a U)^[j] (seed b * Q)) z F = atL (seed b) z F * atL ((tangent U)^[j] Q) z F := by
  induction j generalizing Q b with
  | zero => exact map_mul (MvPolynomial.eval₂Hom _ _) _ _
  | succ j ih =>
    have hq : Lower z F U i j Q := fun u v hu hv => hl u v (by omega) (by omega)
    have ht : Lower z F U i j (tangent U Q) := by
      intro u v hu hv
      rw [(src_comm i U).iterate_left v,← Function.iterate_succ_apply]
      exact hl _ _ (by omega) (by omega)
    have hs : Lower z F U i j (src i Q) := by
      intro u v hu hv
      rw [← Function.iterate_succ_apply]
      exact hl _ _ (by omega) (by omega)
    have hz : atL ((tangent U)^[j] Q) z F = 0 := hl j 0 (by omega) (by omega)
    have hs' : atL ((tangent U)^[j] (src i Q)) z F = 0 := hl j 1 (by omega) (by omega)
    have ha (A B : Source2) : atL (A+B) z F = atL A z F + atL B z F := by
      rw [atL,map_add]
    rw [Function.iterate_succ_apply,adjust_seed,iter_add,iter_add,ha,ha,
      ih ht,ih hq,ih hs,hz,hs',mul_zero,mul_zero,add_zero,add_zero,Function.iterate_succ_apply]

lemma Lower.eq {z : K} {F : Polynomial L} {j : ℕ} {Q : Source2}
    (hl : Lower z F U i j Q) (a : SeedPoly) :
    atL ((adjust i a U)^[j] Q) z F = atL ((tangent U)^[j] Q) z F := by
  simpa only [seed,map_one,one_mul,atL] using adjusted_eval hl a 1

end
end Atlas71.Lift
