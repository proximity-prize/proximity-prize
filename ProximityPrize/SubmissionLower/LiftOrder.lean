import ProximityPrize.SubmissionLower.LiftStep
set_option linter.all false
set_option Elab.async false

section AgMerge_LiftLine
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

open K1_13 (jet)
open P0_9_4 (line eval_line)

abbrev traceAt (z : K) (F U : Polynomial L) :
    Source2 →+* Polynomial (Polynomial L) :=
  (MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 3 =>
    Polynomial.C (jet F i)+Polynomial.C (jet U i)*Polynomial.X)).comp
      (MvPolynomial.map (Polynomial.mapRingHom (evalSeedAt z)))

lemma traceAt_C (z : K) (F U : Polynomial L) (A : Polynomial SeedPoly) :
    traceAt z F U (MvPolynomial.C A) = Polynomial.C (A.map (evalSeedAt z)) := by
  rw [traceAt,RingHom.comp_apply,MvPolynomial.map_C,MvPolynomial.eval₂Hom_C]
  rfl

lemma traceAt_ambient (z : K) (F U V : Polynomial L) :
    traceAt z F U (MvPolynomial.C (ambient V)) = Polynomial.C V := by
  rw [traceAt_C,ambient,Polynomial.map_map]
  have he : (evalSeedAt z).comp (algebraMap L SeedPoly) = RingHom.id L := by
    ext x
    simp [evalSeedAt,MvPolynomial.algebraMap_eq]
  rw [he,Polynomial.map_id]

lemma traceAt_X (z : K) (F U : Polynomial L) (j : Fin 3) :
    traceAt z F U (MvPolynomial.X j) =
      Polynomial.C (jet F j)+Polynomial.C (jet U j)*Polynomial.X := by
  rw [traceAt,RingHom.comp_apply,MvPolynomial.map_X,MvPolynomial.eval₂Hom_X']

def derivD : RingDeriv (Polynomial (Polynomial L)) where
  toFun := Polynomial.derivative
  map_add' := fun _ _ => map_add _ _ _
  map_mul' A B := by rw [Polynomial.derivative_mul]; ring

lemma tangent_line (z : K) (F U : Polynomial L) (P : Source2) :
    line (specialize (tangent U P) z) F U = (line (specialize P z) F U).derivative := by
  have hc (A : Polynomial SeedPoly) :
      1 * traceAt z F U (tangent U (MvPolynomial.C A)) =
        derivD (traceAt z F U (MvPolynomial.C A)) := by
    rw [tangent,jetD_C,map_zero,mul_zero,traceAt_C]
    exact (Polynomial.derivative_C).symm
  have hx (j : Fin 3) :
      1 * traceAt z F U (tangent U (MvPolynomial.X j)) =
        derivD (traceAt z F U (MvPolynomial.X j)) := by
    rw [tangent,jetD_X,one_mul,traceAt_X]
    have he (A : Polynomial (Polynomial L)) : derivD A = A.derivative := rfl
    rw [he,map_add,Polynomial.derivative_C,Polynomial.derivative_mul,Polynomial.derivative_C,
      zero_mul,zero_add,zero_add,Polynomial.derivative_X,mul_one]
    have hs : ![ambient U,ambient U.derivative,ambient (hasse2 U)] j =
        ambient (jet U j) := by fin_cases j <;> simp [jet,hasse2,Polynomial.hasseDeriv_one]
    rw [hs,traceAt_ambient]
  have h := transfer (traceAt z F U) (tangent U) derivD 1 hc hx P
  rw [one_mul] at h
  exact h

lemma tangent_value (z : K) (F U : Polynomial L) (P : Source2) (j : ℕ) :
    atL ((tangent U)^[j] P) z F =
      Polynomial.C (j.factorial:L) * (line (specialize P z) F U).coeff j := by
  have ht (n : ℕ) : line (specialize ((tangent U)^[n] P) z) F U =
      Polynomial.derivative^[n] (line (specialize P z) F U) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',tangent_line,ih,Function.iterate_succ_apply']
  have h0 := eval_line (specialize ((tangent U)^[j] P) z) F U 0
  rw [zero_smul,add_zero,atJet_eq,ht,map_zero,← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_iterate_derivative,Nat.zero_add,Nat.descFactorial_self,nsmul_eq_mul] at h0
  rw [← h0,map_natCast]

lemma factorial_regular {j : ℕ} (hj : j < p) : IsUnit (Polynomial.C (j.factorial:L)) := by
  let : CharP L p := charP_of_injective_ringHom (algebraMap K L).injective p
  have hp := CharP.char_is_prime_of_two_le K p (by decide)
  have hn : (j.factorial:L) ≠ 0 := fun hz => (not_le_of_gt hj)
    (hp.dvd_factorial.mp ((CharP.cast_eq_zero_iff L p _).mp hz))
  exact (isUnit_iff_ne_zero.mpr hn).map Polynomial.C

end
end Atlas71.Lift
end AgMerge_LiftLine

section AgMerge_LiftLower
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
end AgMerge_LiftLower

section AgMerge_LiftRoot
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

open K1_14_1 (seedInField)
variable {h : ℕ} {D : PoleData h} {z : K} {f : Polynomial K}

lemma seed_ne_zero (i : Fin 2) (Crt : CRTLift D) (hr : MarkResidues D z f) :
    seedInField i (Crt.denominator i) ≠ 0 := by
  let e : Polynomial L →+* SeedPoly := Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i)
  have he : (algebraMap SeedPoly SeedField).comp e = (seedInField i).toRingHom := by
    apply Polynomial.ringHom_ext <;> simp [e,seedInField,Polynomial.aeval_def,
      RingHom.comp_apply,MvPolynomial.algebraMap_eq,IsScalarTower.algebraMap_apply L SeedPoly SeedField]
  have hev : (MvPolynomial.eval (seedPair z)).comp e = Polynomial.evalRingHom (seedPair z i) := by
    apply Polynomial.ringHom_ext <;> simp [e,RingHom.comp_apply]
  intro hn
  have hz : e (Crt.denominator i) = 0 := by
    apply IsFractionRing.injective SeedPoly SeedField
    rw [map_zero,← RingHom.comp_apply,he]
    exact hn
  apply Crt.regular i (seedPair z i) (hr i).1
  change Polynomial.evalRingHom (seedPair z i) (Crt.denominator i) = 0
  rw [← hev,RingHom.comp_apply,hz,map_zero]

abbrev vSeed (i : Fin 2) := scalar (MvPolynomial.X i)
lemma seed_relation (i : Fin 2) (Crt : CRTLift D) (hr : MarkResidues D z f) :
    block (D.block i) ∣
      (block (D.constant i)+vSeed i*block (D.slope i))*singleLift i Crt+
        vSeed i*block (D.offset i) := by
  let N := (Crt.numerator i).map (seedInField i).toRingHom
  let d := seedInField i (Crt.denominator i)
  let B := block (D.constant i)+vSeed i*block (D.slope i)
  have he : (seedInField i).toRingHom.comp Polynomial.C = algebraMap L SeedField :=
    RingHom.ext fun x => (seedInField i).commutes x
  have heX : (seedInField i).toRingHom Polynomial.X = algebraMap SeedPoly SeedField (MvPolynomial.X i) := by
    change seedInField i Polynomial.X = _
    simp [seedInField]
  have hc : block (D.block i) ∣ B*N+Polynomial.C d*vSeed i*block (D.offset i) := by
    obtain ⟨q,hq⟩ := Crt.congruence i
    refine ⟨q.map (seedInField i).toRingHom,?_⟩
    have hm := congrArg (Polynomial.map (seedInField i).toRingHom) hq
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map,Polynomial.map_C,he,
      map_mul,heX] at hm
    exact hm
  have hd : d ≠ 0 := seed_ne_zero i Crt hr
  rw [singleLift,Polynomial.smul_eq_C_mul]
  have hm : B*(Polynomial.C d⁻¹*N)+vSeed i*block (D.offset i) =
      Polynomial.C d⁻¹*(B*N+Polynomial.C d*vSeed i*block (D.offset i)) := by
    rw [mul_add,← mul_assoc,← mul_assoc (Polynomial.C d⁻¹) _ (block (D.offset i)),
      ← mul_assoc (Polynomial.C d⁻¹) _ (vSeed i),← map_mul,inv_mul_cancel₀ hd,map_one]
    ring
  change block (D.block i) ∣ B*(Polynomial.C d⁻¹*N)+vSeed i*block (D.offset i)
  rw [hm]
  exact hc.mul_left _

lemma seed_diff (i : Fin 2) (Crt : CRTLift D) (hr : MarkResidues D z f) :
    block (D.block i) ∣
      (block (D.constant i)+vSeed i*block (D.slope i))^2*dS i (singleLift i Crt)+
        block (D.offset i)*block (D.constant i) := by
  have hc := seed_relation i Crt hr
  have hd : block (D.block i) ∣ dS i
      ((block (D.constant i)+vSeed i*block (D.slope i))*singleLift i Crt+
        vSeed i*block (D.offset i)) := by
    obtain ⟨q,hq⟩ := hc
    rw [hq,RingDeriv.leibniz,dS_block,mul_zero,add_zero]
    exact dvd_mul_right _ _
  have hv : dS i (vSeed i) = 1 := by
    rw [vSeed,scalar,dS,coeffDeriv_C,liftDerivFrac_alg]
    simp [seedD,partialD_val,MvPolynomial.pderiv_X]
  simp only [RingDeriv.map_add,RingDeriv.leibniz,dS_block,hv,mul_zero,mul_one,zero_add,add_zero] at hd
  let B := block (D.constant i)+vSeed i*block (D.slope i)
  convert dvd_sub (hd.mul_left B) (hc.mul_left (block (D.slope i))) using 1
  unfold B
  ring

lemma simple_match (i : Fin 2) (Crt : CRTLift D) (hr : MarkResidues D z f)
    (x : L) (hx : (D.block i).eval x = 0) (U : Polynomial L) :
    ∃ a : SeedPoly, block (Polynomial.X - Polynomial.C x) ∣
        block U - scalar a*dS i (singleLift i Crt) := by
  let J := algebraMap L SeedField
  let C := (D.constant i).eval x
  let O := (D.offset i).eval x
  let d := (D.slope i).eval x
  let B : SeedPoly := MvPolynomial.C C + MvPolynomial.X i*MvPolynomial.C d
  have hn : O*C ≠ 0 := by
    intro hn
    obtain ⟨q,r,hq⟩ := D.determinant i
    have he := congrArg (Polynomial.eval x) hq
    simp only [Polynomial.eval_add,Polynomial.eval_mul,hx,Polynomial.eval_one] at he
    change q.eval x*(O*C)+r.eval x*0=1 at he
    simp [hn] at he
  have hd := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (seed_diff i Crt hr)
    (show (block (D.block i)).eval (J x) = 0 by
      rw [block,Polynomial.eval_map_apply,hx,map_zero])
  let g := (dS i (singleLift i Crt)).eval (J x)
  have hb : (algebraMap SeedPoly SeedField B)^2*g = -(J (O*C)) := by
    apply eq_neg_of_add_eq_zero_left
    have hj (y : L) : algebraMap SeedPoly SeedField (MvPolynomial.C y) = J y := by
      rw [show J y = algebraMap L SeedField y by rfl,
        IsScalarTower.algebraMap_apply L SeedPoly SeedField,MvPolynomial.algebraMap_eq]
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,vSeed,scalar,
      Polynomial.eval_C,block,J,Polynomial.eval_map_apply] at hd
    simp only [B,map_add,map_mul,hj]
    exact hd
  refine ⟨MvPolynomial.C (-(U.eval x)/(O*C))*B^2,?_⟩
  rw [block,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Polynomial.dvd_iff_isRoot,
    Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_mul,scalar,Polynomial.eval_C,
    block,Polynomial.eval_map_apply,map_mul,map_pow]
  have hj (y : L) : algebraMap SeedPoly SeedField (MvPolynomial.C y) = J y := by
    rw [show J y = algebraMap L SeedField y by rfl,
      IsScalarTower.algebraMap_apply L SeedPoly SeedField,MvPolynomial.algebraMap_eq]
  rw [hj,mul_assoc,hb,← map_neg,← map_mul,div_mul_eq_mul_div,neg_mul_neg,
    mul_div_cancel_right₀ _ hn,sub_self]

end
end Atlas71.Lift
end AgMerge_LiftRoot

section AgMerge_LiftMotion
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
end AgMerge_LiftMotion

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 620000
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

open Koala6971.Order2 (physical2)
open K1 (node)
open K1_13 (OrderAt)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
open FrobeniusLocator (locator locator_natDegree locator_monic locator_eval_zero)
variable {D w t u A₀ A₁ k W m τ C q : ℕ} {P : Source2}
variable {word : I → L} {S T : ℕ} {z : K} {f : Polynomial K}
variable {h a b n v j : ℕ} {Dpole : PoleData h} {Crt : CRTLift Dpole}
variable {U : Polynomial L}

lemma lower_price {r l : ℕ} (hc : C ≤ τ) (he : r+l ≤ j)
    (hcost : τ*j+C*(a+b) ≤ v) :
    τ*r+C*(l+a+b) ≤ v ∧ τ*r+C*(a+(l+b)) ≤ v := by
  have hu := Nat.mul_le_mul_left τ he
  have ht := Nat.mul_le_mul_right l hc
  simp only [Nat.mul_add] at *
  omega

lemma pole_order (m₀ : Motion (Dpole.block 0) C q) (m₁ : Motion (Dpole.block 1) C q)
    (hres : MarkResidues Dpole z f)
    (h0 : P ∈ singleBlockPoleSliceSpace Crt 0 n 0)
    (h1 : P ∈ singleBlockPoleSliceSpace Crt 1 n 0)
    (hu : m₀.M*m₁.M ∣ U) (hc : C ≤ τ) (hcost : τ*j+C*(a+b) ≤ v)
    (ih : ∀ r < j, ∀ l d, τ*r+C*(l+d) ≤ v →
      atL ((tangent U)^[r] (mixed l d P)) z (liftPoly f) = 0) :
    ((Dpole.block 0)^n * (Dpole.block 1)^n) ∣
      (m₀.weight a*m₁.weight b)*atL ((tangent U)^[j] (mixed a b P)) z (liftPoly f) := by
  apply Dpole.coprime.pow.mul_dvd
  · have hkeep := keep_slice h0 b
    rw [show K1_14_1.otherBlock 0 = 1 by decide] at hkeep
    have he := validAt.of_high hkeep (a:=0) le_rfl
    rw [Function.iterate_zero_apply] at he
    rw [mixed,(seed_comm 1 0).iterate_iterate b a,mul_comm (m₀.weight a),mul_assoc]
    apply dvd_mul_of_dvd_right _ _
    apply m₀.controls he a hres ((dvd_mul_right _ _).trans hu)
    intro r l hr hl
    rw [← Function.iterate_add_apply,(seed_comm 0 1).iterate_iterate (l+a) b]
    exact ih r hr (l+a) b (lower_price hc hl hcost).1
  · have hkeep := keep_slice h1 a
    rw [show K1_14_1.otherBlock 1 = 0 by decide] at hkeep
    have he := validAt.of_high hkeep (a:=0) le_rfl
    rw [Function.iterate_zero_apply] at he
    rw [mul_assoc]
    apply dvd_mul_of_dvd_right _ _
    apply m₁.controls he b hres ((dvd_mul_left _ _).trans hu)
    intro r l hr hl
    rw [← Function.iterate_add_apply]
    exact ih r hr a (l+b) (lower_price hc hl hcost).2

lemma zero_order (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) (hk : 2 ≤ k)
    (hW : 0 < W) (hp : P ∈ physical2 word S) (hdeg : (liftPoly f).natDegree ≤ k)
    (A : Finset I) (hA : A.card = T)
    (hhits : ∀ j ∈ A, (liftPoly f).eval (nodeL j) = word j)
    {B R : Polynomial L} (hB : B ≠ 0) (hR : R ≠ 0) (hnode : ∀ j, B.eval (nodeL j) ≠ 0)
    (hu : locator nodeL A ∣ U) (hsize : U.natDegree ≤ k+τ)
    (hpole : B ∣ R*atL ((tangent U)^[j] P) z (liftPoly f))
    (hcost : W+τ*j+R.natDegree ≤ S*T + B.natDegree) :
    atL ((tangent U)^[j] P) z (liftPoly f) = 0 := by
  let F := line (specialize P z) (liftPoly f) U
  let Q := atL ((tangent U)^[j] P) z (liftPoly f)
  have he : Q = Polynomial.C (j.factorial:L)*F.coeff j := tangent_value _ _ _ _ _
  have hc (i : I) (hi : i ∈ A) :
      (Polynomial.X - Polynomial.C (nodeL i))^S ∣ R*Q := by
    rw [he]
    apply dvd_mul_of_dvd_right _ _
    apply dvd_mul_of_dvd_right _ _
    apply coeff_contact F _ _
    intro c
    rw [show F = _ from rfl,eval_line,atJet_eq]
    apply contact_lift hp
    have hz : U.eval (nodeL i) = 0 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hu
      (locator_eval_zero nodeL A i hi)
    simp only [Polynomial.eval_add,Polynomial.eval_smul,hz,smul_zero,add_zero]
    exact hhits i hi
  change Q = 0
  by_contra hne
  have hlt : (R*Q).natDegree < S*T + B.natDegree := by
    have hf : (F.coeff j).natDegree < W+τ*j := loss_degree hP hk hW z hdeg hsize j
    have hq : Q.natDegree ≤ (F.coeff j).natDegree := by
      rw [he]
      apply Polynomial.natDegree_mul_le.trans
      rw [Polynomial.natDegree_C,zero_add]
    apply Polynomial.natDegree_mul_le.trans_lt
    omega
  obtain ⟨Q₁,hY⟩ := hpole
  change R*Q = B*Q₁ at hY
  have hn : Q₁ ≠ 0 := fun e => mul_ne_zero hR hne (by rw [hY,e,mul_zero])
  rw [hY,Polynomial.natDegree_mul hB hn] at hlt
  have hinj : Function.Injective nodeL := (algebraMap K L).injective.comp node.injective
  apply hn
  apply K1_11.eq_zero_of_many_contacts A nodeL hinj S
  · intro i hi
    have cop : IsCoprime (Polynomial.X - Polynomial.C (nodeL i)) B :=
      (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
        rw [Polynomial.dvd_iff_isRoot]; exact hnode i)
    exact cop.pow_left.dvd_of_dvd_mul_left (hY ▸ hc i hi)
  · rw [hA];omega

theorem order_motion (m₀ : Motion (Dpole.block 0) C q) (m₁ : Motion (Dpole.block 1) C q)
    (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) (hk : 2 ≤ k)
    (hW : 0 < W) (hp : P ∈ physical2 word S) (hdeg : (liftPoly f).natDegree ≤ k)
    (hits : Finset I) (hcard : T ≤ hits.card)
    (hhits : ∀ j ∈ hits, (liftPoly f).eval (nodeL j) = word j)
    (hres : MarkResidues Dpole z f) (hnode : ∀ i j, (Dpole.block i).eval (nodeL j) ≠ 0)
    (h0 : P ∈ singleBlockPoleSliceSpace Crt 0 n 0)
    (h1 : P ∈ singleBlockPoleSliceSpace Crt 1 n 0)
    (hsize : T+2*q+2 ≤ k+τ) (hl : 6 ≤ C) (hc : C ≤ τ) (hv : v < 6*p)
    (hbase : W+v ≤ S*T + 2*h*n)
    (hcost : τ*m + C*(a+b) ≤ v) :
    OrderAt (specialize (mixed a b P) z) (liftPoly f) (m+1) := by
  let H := m₀.M*m₁.M
  let B := Dpole.block 0^n*Dpole.block 1^n
  have hn₀ := (Dpole.monic 0).ne_zero
  have hn₁ := (Dpole.monic 1).ne_zero
  have hH : H ≠ 0 := mul_ne_zero m₀.ne m₁.ne
  have hB : B ≠ 0 := mul_ne_zero (pow_ne_zero _ hn₀) (pow_ne_zero _ hn₁)
  have hd : B.natDegree = 2*h*n := by
    rw [show B = _ from rfl,Polynomial.natDegree_mul (pow_ne_zero _ hn₀) (pow_ne_zero _ hn₁),
      Polynomial.natDegree_pow,Polynomial.natDegree_pow,Dpole.degree,Dpole.degree]
    ring
  have hn (i : I) : B.eval (nodeL i) ≠ 0 := by
    rw [show B = _ from rfl,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_pow]
    exact mul_ne_zero (pow_ne_zero _ (hnode 0 i)) (pow_ne_zero _ (hnode 1 i))
  obtain ⟨A,hsub,hcardA⟩ := Finset.exists_subset_card_eq hcard
  let R := locator nodeL A
  have hR : R ≠ 0 := (locator_monic nodeL A).ne_zero
  apply order_of_locator_lines _ _ (R*H) (mul_ne_zero hR hH)
  intro V hV j hj
  let U := R * H * V
  have hU : U.natDegree ≤ k+τ := by
    have hlen : R.natDegree = T := (locator_natDegree _ _).trans hcardA
    have hlen' : H.natDegree ≤ 2*q :=
      Polynomial.natDegree_mul_le.trans (by have := m₀.size; have := m₁.size;omega)
    exact Polynomial.natDegree_mul_le.trans (by
      rw [Polynomial.natDegree_mul hR hH,hlen]
      omega)
  have hr : R ∣ U := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hh : H ∣ U := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hz (s : ℕ) : ∀ l d, τ*s+C*(l+d) ≤ v →
      atL ((tangent U)^[s] (mixed l d P)) z (liftPoly f) = 0 := by
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro l d hs
      apply zero_order (mixed_amb hP l d) hk hW (mixed_phys hp l d) hdeg A hcardA
        (fun i hi => hhits i (hsub hi)) hB (mul_ne_zero (m₀.weight_ne l) (m₁.weight_ne d))
        hn hr hU (pole_order m₀ m₁ hres h0 h1 hh hc hs ih)
      rw [hd,Polynomial.natDegree_mul (m₀.weight_ne l) (m₁.weight_ne d)]
      have := m₀.weight_cost l
      have := m₁.weight_cost d
      rw [Nat.mul_add] at hs
      omega
  have hjm : j ≤ m := Nat.le_of_lt_succ hj
  have hjt := Nat.mul_le_mul_left τ hjm
  have hjp : j < p := by
    have := Nat.mul_le_mul_right j (hl.trans hc)
    omega
  have he := hz j a b (by omega)
  rw [tangent_value] at he
  exact (mul_eq_zero.mp he).resolve_left (factorial_regular hjp).ne_zero

end
end Atlas71.Lift
