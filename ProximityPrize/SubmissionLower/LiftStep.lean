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

variable {H K₀ M U T R D : Polynomial L} {G : Polynomial SeedField} {n : ℕ}
variable {P : Source2} {i : Fin 2} {a : SeedPoly}

/-- Preserve the factor M of H when the seed and the jet agree there. -/
lemma protectedAt.move (h : protectedAt H G n T P)
    (hH : H=M*K₀) (ha : block M ∣ block U - scalar a*dS i G) (j : ℕ) :
    protectedAt H G n (T*(K₀^3)^j) ((adjust i a U)^[j] P) := by
  obtain ⟨N,hN⟩ := ha
  have hN₁ : block U.derivative - scalar a*(dS i G).derivative =
      block M*N.derivative + (block M).derivative*N := by
    have he := congrArg Polynomial.derivative hN
    rw [map_sub,Polynomial.derivative_mul,scalar,Polynomial.derivative_C,
      zero_mul,zero_add,Polynomial.derivative_mul,block,Polynomial.derivative_map] at he
    exact he.trans (add_comm _ _)
  have hN₂ : block (hasse2 U) - scalar a*hasse2 (dS i G) =
      block M*hasse2 N+(block M).derivative*N.derivative + hasse2 (block M)*N := by
    have he := congrArg hasse2 hN
    rw [show ∀ x y : Polynomial SeedField, hasse2 (x-y) = hasse2 x - hasse2 y
      from fun x y => map_sub (Polynomial.hasseDeriv 2) x y,hasse2_mul,scalar,
      Polynomial.derivative_C,hasse2_C,zero_mul,add_zero,zero_mul,add_zero,hasse2_mul,
      block,hasse2_map] at he
    exact he
  let k := block K₀
  let x := k^2*N
  let y := k^2*N.derivative-k*k.derivative*N
  let z := k^2*hasse2 N-k*k.derivative*N.derivative+(k.derivative^2-k*hasse2 k)*N
  have hd : block H = block M*k := by rw [hH]; exact Polynomial.map_mul _
  have ht : block (K₀^3) = k^3 := Polynomial.map_pow _ _
  have hh : block H*x = block (K₀^3)*(block U - scalar a*dS i G) := by
    rw [hd,ht,hN]
    unfold x
    ring
  have hh₁ : block H*y+(block H).derivative*x =
      block (K₀^3)*(block U.derivative - scalar a*(dS i G).derivative) := by
    rw [hd,ht,hN₁,Polynomial.derivative_mul]
    unfold x y
    ring
  have hh₂ : block H*z+(block H).derivative*y+hasse2 (block H)*x =
      block (K₀^3)*(block (hasse2 U) - scalar a*hasse2 (dS i G)) := by
    rw [hd,ht,hN₂,Polynomial.derivative_mul,hasse2_mul]
    unfold x y z
    ring
  obtain ⟨_,he,hf⟩ := adjust_transfer i a H U (K₀^3) G x y z hh hh₁ hh₂
  exact h.iter he hf j

/-- R clears the logarithmic derivatives. Its degree controls the seed cost. -/
structure Clears (H R : Polynomial L) : Prop where
  regular : H ≠ 0
  first : H ∣ R*H.derivative
  second : H ∣ R^2*hasse2 H

lemma protectedAt.seed_step (h : protectedAt H G n T P)
    (hc : Clears H R) (i : Fin 2) (j : ℕ) :
    protectedAt H G n (T*(H*R^2)^j) ((src i)^[j] P) := by
  obtain ⟨B,hB⟩ := hc.first
  obtain ⟨C,hC⟩ := hc.second
  let r := block R
  let b := block B
  let c := block C
  have h₁ : r*(block H).derivative = block H*b := by
    rw [block,Polynomial.derivative_map]
    simpa only [r,b,block,Polynomial.map_mul] using congrArg block hB
  have h₂ : r^2*hasse2 (block H) = block H*c := by
    rw [block,hasse2_map]
    simpa only [r,c,block,Polynomial.map_mul,Polynomial.map_pow] using congrArg block hC
  have ht : block (H*R^2) = block H*r^2 := by simp [block,r,Polynomial.map_mul,Polynomial.map_pow]
  let F := dS i G
  let x := -(r^2*F)
  let y := -(r^2*F.derivative-r*b*F)
  let z := -(r^2*hasse2 F-r*b*F.derivative+(b^2-c)*F)
  have hs : scalar 1 = 1 := by simp [scalar]
  have hz : block 0 = 0 := by simp [block]
  have hz' : hasse2 (0 : Polynomial L) = 0 := map_zero (Polynomial.hasseDeriv 2)
  have ha : block H*x = block (H*R^2)*(block 0 - scalar 1*dS i G) := by
    rw [ht,hz,hs]
    unfold x F
    ring
  have hb : block H*y+(block H).derivative*x =
      block (H*R^2)*(block (0:Polynomial L).derivative - scalar 1*(dS i G).derivative) := by
    rw [ht,map_zero,hz,hs]
    unfold x y F
    linear_combination -(r * dS i G) * h₁
  have hd : block H*z+(block H).derivative*y+hasse2 (block H)*x =
      block (H*R^2)*(block (hasse2 0) - scalar 1*hasse2 (dS i G)) := by
    rw [ht,hz',hz,hs]
    unfold x y z F
    linear_combination (b*dS i G-r*(dS i G).derivative)*h₁ - dS i G*h₂
  obtain ⟨E,he,hf⟩ := adjust_transfer i 1 H 0 (H*R^2) G x y z ha hb hd
  have hsame (Q : Source2) : adjust i 1 0 Q = src i Q := by
    simp [adjust,seed,tangent,ambient,JetD,plusD_eq,linD_eq,hz']
  simp_rw [hsame] at hf
  exact h.iter he hf j

lemma atL.mul_ambient (P : Source2) (z : K) (S U : Polynomial L) :
    atL (MvPolynomial.C (ambient U)*P) z S = U*atL P z S := by
  rw [atL,map_mul,MvPolynomial.eval₂Hom_C,Polynomial.coe_mapRingHom,ambient,
    Polynomial.map_map]
  have he : (evalSeedAt z).comp (algebraMap L SeedPoly) = RingHom.id L := by
    ext x
    simp [evalSeedAt,MvPolynomial.algebraMap_eq]
  rw [he,Polynomial.map_id]

lemma protectedAt.atValue {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {z : K}
    {f : Polynomial K} (hp : protectedAt (D.block i) (singleLift i Crt) n T P)
    (hr : MarkResidues D z f) :
    (D.block i)^n ∣ T*atL P z (liftPoly f) := by
  have hv : validAt (D.block i) (singleLift i Crt) n (MvPolynomial.C (ambient T)*P) := by
    rw [validAt,map_mul,shift_ambient]
    exact hp
  rw [← atL.mul_ambient]
  exact shifted_pole Crt i hv hr _ (by simp)

def SplitAt (H : Polynomial L) (C b : ℕ) : Prop :=
  ∃ R K : Polynomial L, ∃ S : Finset L, Clears H R ∧ R ≠ 0 ∧
    H.natDegree + 2*R.natDegree ≤ C ∧ K.natDegree ≤ b ∧
    H = K * ∏ x ∈ S, (Polynomial.X - Polynomial.C x) ∧ ∀ x ∈ S, K.eval x ≠ 0

end
end Atlas71.Lift
