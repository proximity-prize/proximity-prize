import ProximityPrize.SubmissionBinaryLower.FourthPoleSites48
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
variable {I:Type*}
namespace Graph
variable {q d:ℕ} (g : Graph K q d)
theorem gate [Fintype K] (D s a J w W top h:ℕ) (A:K[X]) (n:ℕ→ℕ)
    (x:I↪K) (y:I→ K[X]) (U:Finset I) (yd:∀i,(y i).natDegree≤ q)
    (dt:top+q*J≤ q*D) (nz:A≠0)
    (room:∀k≤ J,A.natDegree+(h-k)*U.card+n k≤ Fintype.card K)
    (size:d+2*(A.natDegree+(W+D*d))< g.S.card*d) (hd:5*a≤ D)
    (capacity:∀k≤ J,(W-w*k)+D*d<(h-k)*U.card+2*n k) :
    ∃T:BiPoly (Polynomial K) →ₗ[K] (rows s a J q n→ K), ∀F G:ContactPoly (Polynomial K),
      F.natDegree≤1 → G.natDegree≤ s → contactDeriv F=0 → contactDeriv G=0 → s%2=0 →
      (∀z∈g.S,∃μ:K[X],Nonempty (Frame (g.r z) A μ (evalZContact F z))) →
      ∀Q:BiPoly (Polynomial K), Q=F.resultant G 1 s →
      Q.natDegree≤ J → (∀k i,((Q.coeff k).coeff i).natDegree≤ top) →
      (∀k,(Q.coeff k).natDegree≤ W-w*k) →
      (∀i∈U,OrdGE Q (x i) (y i) h) →
      T Q=0 → ∀z∈g.S,∀k,g.r z^(5*a)∣(specialize Q z).coeff k := by
  let L:=siteLoc x U h
  have adeg (k:ℕ) : (A^(k%2)).natDegree≤ A.natDegree := by
    rcases (show k%2=0 ∨ k%2=1 by omega) with e|e <;> simp [e]
  have pos (k:ℕ) (_:k≤ J) : A^(k%2)*L k≠0 := mul_ne_zero (pow_ne_zero _ nz) (siteLoc_nz _ _ _ _)
  have size' (k:ℕ) (_:k≤ J) : d+2*((A^(k%2)).natDegree+(W-w*k+D*d))< g.S.card*d := by
    have := adeg k
    omega
  have room' (k:ℕ) (hk:k≤ J) : (A^(k%2)*L k).natDegree+n k≤ Fintype.card K := by
    refine le_trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (adeg k) (le_refl _))) (le_refl _)) ?_
    unfold L
    rw [siteLoc_deg]
    exact room k hk
  obtain ⟨T,tests⟩:=g.mixed D s a J A L (fun k=>W-w*k) n pos room' size' hd
    (fun k hk=>by unfold L;rw [siteLoc_deg];exact capacity k hk)
  refine ⟨T,?_⟩
  intro F G fdeg gdeg df dg even frame Q eq qd zm xm ord zero
  refine tests F G fdeg gdeg df dg even frame Q eq qd
    (fun k _ i=>(zm k i).trans (by omega)) (fun k _=>xm k) ?_ zero
  intro k hk hi j hj u hu
  refine g.site_clip Q D J W top h k j u x y U ord yd qd
    (fun i=>(xm i).trans (Nat.sub_le _ _)) zm dt (by omega) (by omega) hu ?_
  exact fun i hh z hz=>(pow_dvd_pow _ (by omega : j+1≤5*a)).trans (hi i hh z hz)
end Graph


end
end ProximityPrize.SubmissionBinaryLower.Pole48
