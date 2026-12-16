import ProximityPrize.SubmissionBinaryLower.FourthPoleClip48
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
namespace Graph
variable {q d : ℕ} (g : Graph K q d)
theorem jet_via_shift (D j m:ℕ) (P Q:K[X][X]) (L:K[X])
    (hP:∀i,(P.coeff i).natDegree≤ q*D) (hQ:∀i,(Q.coeff i).natDegree≤ q*D)
    (pm:P.natDegree≤ m) (qm:Q.natDegree≤ m)
    (size:d+2*(m+D*d)< g.S.card*d) (hd:j≤ D)
    (div:∀z∈g.S,g.r z^(j+1)∣P.map (evalRingHom z)-Q.map (evalRingHom z))
    (clip:L.map C∣Q) :
    ∀u< q,L∣g.jet D j u P := by
  intro u hu
  have E := g.jet_zero D j m (P-Q) (fun i => by
    rw [coeff_sub]
    exact (natDegree_sub_le _ _).trans (max_le (hP i) (hQ i)))
    ((natDegree_sub_le _ _).trans (max_le pm qm)) size hd
    (fun z hz => by rw [Polynomial.map_sub];exact div z hz) u hu
  rw [map_sub,sub_eq_zero] at E
  rw [E]
  exact g.jet_dvd D j u Q L clip

theorem horizontal [Fintype K] (D j m n:ℕ) (a L:K[X])
    (nz:a*L≠0) (room:(a*L).natDegree+n≤ Fintype.card K)
    (size:d+2*(a.natDegree+(m+D*d))< g.S.card*d) (hd:j≤ D)
    (capacity:m+(D-j)*d< L.natDegree+2*n) :
    ∃T:K[X][X] →ₗ[K] (Fin q×Fin n→ K), ∀P:K[X][X],
      (∀i,(P.coeff i).natDegree≤ q*D) → P.natDegree≤ m →
      (∀z∈g.S,g.r z^j∣P.map (evalRingHom z)) →
      (∀z∈g.S,g.r z^(j+1)∣(a*P.map (evalRingHom z)).derivative) →
      (∀u< q,L∣g.jet D j u P) →
      T P=0 → ∀z∈g.S,g.r z^(j+1)∣P.map (evalRingHom z) := by
  obtain ⟨W,test⟩:=clip_tests a L nz n room
  refine ⟨LinearMap.pi (fun i:Fin q×Fin n =>
    (LinearMap.proj i.2).comp (W.comp (g.jet D j i.1))),?_⟩
  intro P hP pm div ddiv clip zero
  have flat := g.jet_flat D j m P hP pm a size hd div ddiv
  refine g.jet_lift D j m P hP pm (by omega) hd div ?_
  intro u hu
  refine test _ (flat u hu) (clip u hu)
    ((g.jet_degree D j u m P pm).trans_lt capacity) ?_
  ext i
  exact congrFun zero (⟨u,hu⟩,i)
end Graph


end
end ProximityPrize.SubmissionBinaryLower.Pole48
