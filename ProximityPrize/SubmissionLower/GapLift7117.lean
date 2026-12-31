import ProximityPrize.SubmissionLower.GapRank7117
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Lift.Strip
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 physical2)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical
open K1_13 (OrderAt)
open FrobeniusLocator (locator locator_natDegree locator_monic locator_eval_zero)
variable {h n C b s : ℕ} {D : PoleData h} {Crt : CRTLift D} {i : Fin 2}
variable {z : K} {f : Polynomial K} {P : Source2} {T U : Polynomial L} {j : ℕ}

namespace Pack

variable (data : Pack D s)

private lemma flat (A : Polynomial L) (hA : A.natDegree = 0) (x : L) :
    block A = scalar (MvPolynomial.C (A.eval x)) := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hA,Polynomial.eval_C,block,Polynomial.map_C,scalar,
    IsScalarTower.algebraMap_apply L SeedPoly SeedField,MvPolynomial.algebraMap_eq]

/-- With constant denominator and slope, a multiple of the offset in the
local ring at a pole is a scalar multiple of the seed derivative there. -/
theorem full_match (hr : MarkResidues D z f) (crt : CRTLift D) (hu : data.Mirrors U)
    (i : Fin 2) (x : L) (hx : x ∈ data.roots i) :
    ∃ a : SeedPoly, block (pt x ^ data.e i x) ∣
        block U - scalar a*dS i (singleLift i crt) := by
  let c := (D.constant i).eval x
  let d := (D.slope i).eval x
  let B : SeedPoly := MvPolynomial.C c + MvPolynomial.X i * MvPolynomial.C d
  obtain ⟨u,hu⟩ := hu i x hx
  have hn : c ≠ 0 := (data.unit i x hx).2
  have hdiv : pt x ^ data.e i x ∣ D.block i := by
    rw [data.split]
    exact Finset.dvd_prod_of_mem _ hx
  have h₁ := map_dvd (Polynomial.mapRingHom (algebraMap L SeedField)) hu
  have h₂ := (map_dvd (Polynomial.mapRingHom (algebraMap L SeedField)) hdiv).trans (seed_diff i crt hr)
  have he : block (D.constant i)+vSeed i*block (D.slope i) = scalar B := by
    rw [flat _ (data.const i) x,flat _ (data.slope i) x]
    simp only [vSeed,B,c,d,scalar,map_add,map_mul]
  have ha : block (Polynomial.C u) = scalar (MvPolynomial.C (u/c))*block (D.constant i) := by
    rw [flat _ (Polynomial.natDegree_C u) x,Polynomial.eval_C,flat _ (data.const i) x]
    unfold c at hn ⊢
    simp only [scalar,← map_mul,div_mul_cancel₀ _ hn]
  change block (pt x ^ data.e i x) ∣ block (U - Polynomial.C u * D.offset i) at h₁
  rw [show block (U - Polynomial.C u * D.offset i) = block U - block (Polynomial.C u) * block (D.offset i)
      from by unfold block; rw [Polynomial.map_sub,Polynomial.map_mul],ha] at h₁
  rw [he] at h₂
  refine ⟨-(MvPolynomial.C (u/c))*B^2,?_⟩
  convert dvd_add h₁ (h₂.mul_left (scalar (MvPolynomial.C (u/c)))) using 1
  simp only [scalar,map_mul,map_pow,map_neg]
  ring

theorem controls (m : Motion (D.block i) C b)
    (hv : validAt (D.block i) (singleLift i Crt) n P)
    (a : ℕ) (hr : MarkResidues D z f) (hu : data.Mirrors U)
    (hl : Lower z (liftPoly f) U i j ((src i)^[a] P)) :
    (D.block i)^n ∣ m.weight a*atL ((tangent U)^[j] ((src i)^[a] P)) z (liftPoly f) := by
  have hp := (protectedAt.start hv).seed_step m.clear i a
  rw [one_mul] at hp
  have hcop (x y : L) (hne : x ≠ y) : IsCoprime (pt x ^ data.e i x) (pt y ^ data.e i y) :=
    (Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α:=L)) hne).pow
  conv_lhs => rw [data.split,← Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime (fun x _ y _ hxy => (hcop x y hxy).pow)
  intro x hx
  have he : D.block i = pt x ^ data.e i x * ∏ y ∈ (data.roots i).erase x, pt y ^ data.e i y := by
    rw [data.split,Finset.mul_prod_erase _ (fun y => pt y ^ data.e i y) hx]
  obtain ⟨a,ha⟩ := data.full_match hr Crt hu i x hx
  apply hp.atMovingFactor hr hl he _ ha
  exact IsCoprime.prod_right (fun y hy => hcop x y (Finset.mem_erase.mp hy).1.symm)

end Pack
end Atlas71.Lift.Strip
end
