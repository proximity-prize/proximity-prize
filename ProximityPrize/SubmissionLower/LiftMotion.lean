import ProximityPrize.SubmissionLower.LiftStep
import ProximityPrize.SubmissionLower.LiftRoot
import ProximityPrize.SubmissionLower.LiftLower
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

variable {h n C b : ℕ} {D : PoleData h} {Crt : CRTLift D} {i : Fin 2}
variable {z : K} {f : Polynomial K} {P : Source2} {T U : Polynomial L} {j : ℕ}

lemma protectedAt.atMovingFactor
    (hp : protectedAt (D.block i) (singleLift i Crt) n T P)
    (hr : MarkResidues D z f) (hl : Lower z (liftPoly f) U i j P)
    {M N : Polynomial L} (he : D.block i = M*N) (hc : IsCoprime M N)
    {a : SeedPoly} (ha : block M ∣ block U - scalar a*dS i (singleLift i Crt)) :
    M^n ∣ T*atL ((tangent U)^[j] P) z (liftPoly f) := by
  have hv := (hp.move he ha j).atValue hr
  rw [hl.eq,he,mul_pow,mul_right_comm T] at hv
  exact (hc.pow_right.pow).dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans hv)

abbrev pt (x : L) := Polynomial.X - Polynomial.C x

lemma protectedAt.atMoving
    (hp : protectedAt (D.block i) (singleLift i Crt) n T P)
    (hr : MarkResidues D z f) (hl : Lower z (liftPoly f) U i j P)
    {M : Polynomial L} {S : Finset L} (he : D.block i = M*∏ x ∈ S, pt x)
    (hc : ∀ x ∈ S, M.eval x ≠ 0) (hu : M ∣ U) :
    (D.block i)^n ∣ T*atL ((tangent U)^[j] P) z (liftPoly f) := by
  have hcop (x : L) (hx : x ∈ S) : IsCoprime (pt x) M :=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
      rw [Polynomial.dvd_iff_isRoot];exact hc x hx)
  have hcop' (x y : L) (hne : x ≠ y) : IsCoprime (pt x) (pt y) :=
    Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α:=L)) hne
  rw [he,mul_pow]
  apply (IsCoprime.prod_left hcop).symm.pow.mul_dvd
  · apply hp.atMovingFactor hr hl he (IsCoprime.prod_left hcop).symm (a:=0)
    simpa [scalar,block] using map_dvd (Polynomial.mapRingHom (algebraMap L SeedField)) hu
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime (fun x _ y _ hxy => (hcop' x y hxy).pow)
  intro x hx
  have hx' : D.block i = pt x * (M * ∏ y ∈ S.erase x, pt y) := by
    rw [he,← Finset.mul_prod_erase _ _ hx,mul_left_comm]
  have hxx : (D.block i).eval x = 0 := by rw [hx',Polynomial.eval_mul];simp [pt]
  obtain ⟨a,ha⟩ := simple_match i Crt hr x hxx U
  apply hp.atMovingFactor hr hl hx' _ ha
  exact (hcop x hx).mul_right (IsCoprime.prod_right
    (fun y hy => hcop' x y (Finset.mem_erase.mp hy).1.symm))

structure Motion (H : Polynomial L) (C b : ℕ) where
  R : Polynomial L
  M : Polynomial L
  S : Finset L
  clear : Clears H R
  rne : R ≠ 0
  cost : H.natDegree + 2*R.natDegree ≤ C
  size : M.natDegree ≤ b
  split : H = M * ∏ x ∈ S, pt x
  regular : ∀ x ∈ S, M.eval x ≠ 0

lemma SplitAt.motion {H : Polynomial L} (hs : SplitAt H C b) : Nonempty (Motion H C b) := by
  obtain ⟨R,M,S,hc,hr,hd,hm,he,hx⟩ := hs
  exact ⟨⟨R,M,S,hc,hr,hd,hm,he,hx⟩⟩

variable {H : Polynomial L}

lemma Motion.ne (m : Motion H C b) : m.M ≠ 0 :=
  fun e => m.clear.regular (by rw [m.split,e,zero_mul])

def Motion.weight (m : Motion H C b) (a : ℕ) := (H*m.R^2)^a

lemma Motion.weight_ne (m : Motion H C b) (a : ℕ) : m.weight a ≠ 0 :=
  pow_ne_zero _ (mul_ne_zero m.clear.regular (pow_ne_zero _ m.rne))

lemma Motion.weight_cost (m : Motion H C b) (a : ℕ) : (m.weight a).natDegree ≤ C*a := by
  rw [weight,Polynomial.natDegree_pow,Polynomial.natDegree_mul m.clear.regular (pow_ne_zero _ m.rne),
    Polynomial.natDegree_pow,mul_comm C]
  exact Nat.mul_le_mul_left _ m.cost

lemma Motion.controls (m : Motion (D.block i) C b)
    (hv : validAt (D.block i) (singleLift i Crt) n P)
    (a : ℕ) (hr : MarkResidues D z f) (hu : m.M ∣ U)
    (hl : Lower z (liftPoly f) U i j ((src i)^[a] P)) :
    (D.block i)^n ∣ m.weight a*atL ((tangent U)^[j] ((src i)^[a] P)) z (liftPoly f) := by
  have hp := (protectedAt.start hv).seed_step m.clear i a
  rw [one_mul] at hp
  exact hp.atMoving hr hl m.split m.regular hu

end
end Atlas71.Lift
