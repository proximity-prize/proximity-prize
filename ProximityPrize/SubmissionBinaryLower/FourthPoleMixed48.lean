import ProximityPrize.SubmissionBinaryLower.FourthPoleFrame48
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
open B6402MissedFibres
theorem spec_flow (F G:ContactPoly (Polynomial K)) (s:ℕ) (hF:F.natDegree≤1)
    (hG:G.natDegree≤ s) (dF:contactDeriv F=0) (dG:contactDeriv G=0) (even:s%2=0) (z:K) :
    flow ((evalZContact F z).coeff 0) ((evalZContact F z).coeff 1)
      (specialize (F.resultant G 1 s) z)=0 := by
  let Q:=F.resultant G 1 s
  have E: flow (F.coeff 0) (F.coeff 1) Q=0 := by
    rw [resultant_flow _ _ s hF hG dF dG,CharTwo.natCast_eq_mod,even,Nat.cast_zero,zero_mul,zero_mul]
  let φ:=Polynomial.mapRingHom (evalRingHom z)
  have D : Polynomial.map φ (dXBi Q)=dXBi (specialize Q z) := by
    apply Polynomial.ext;intro k
    rw [coeff_map,coeff_dXBi,coeff_dXBi,spec_coeff]
    exact (derivative_map _ (evalRingHom z)).symm
  have e:=congrArg (fun U:BiPoly (Polynomial K) => Polynomial.map φ U) E
  simp only [flow,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_zero,D,←derivative_map] at e
  unfold flow evalZContact
  rw [coeff_map,coeff_map]
  exact e

def rows (s a J q:ℕ) (n:ℕ→ℕ) :=
  Σ k:Fin (J+1), Fin (5*a-free s a k) × Fin q × Fin (n k)
instance (s a J q:ℕ) (n:ℕ→ℕ) : Fintype (rows s a J q n) := by unfold rows;infer_instance

def coeffAt (k:ℕ) : BiPoly (Polynomial K) →ₗ[K] K[X][X] where
  toFun P:=P.coeff k
  map_add' _ _:=coeff_add _ _ _
  map_smul' _ _:=AddMonoidAlgebra.coeff_smul_apply _ _ _

namespace Graph
variable {q d : ℕ} (g : Graph K q d)
theorem mixed [Fintype K] (D s a J:ℕ) (A:K[X]) (L:ℕ→ K[X]) (m n:ℕ→ℕ)
    (nz:∀k≤ J,A^(k%2)*L k≠0)
    (room:∀k≤ J,(A^(k%2)*L k).natDegree+n k≤ Fintype.card K)
    (size:∀k≤ J,d+2*((A^(k%2)).natDegree+(m k+D*d))< g.S.card*d) (hd:5*a≤ D)
    (capacity:∀k≤ J,m k+D*d<(L k).natDegree+2*n k) :
    ∃T:BiPoly (Polynomial K) →ₗ[K] (rows s a J q n→ K), ∀F G:ContactPoly (Polynomial K),
      F.natDegree≤1 → G.natDegree≤ s → contactDeriv F=0 → contactDeriv G=0 → s%2=0 →
      (∀z∈g.S,∃μ:K[X],Nonempty (Frame (g.r z) A μ (evalZContact F z))) →
      ∀Q:BiPoly (Polynomial K), Q=F.resultant G 1 s →
      Q.natDegree≤ J → (∀k≤ J,∀i,((Q.coeff k).coeff i).natDegree≤ q*D) →
      (∀k≤ J,(Q.coeff k).natDegree≤ m k) →
      (∀k≤ J,(∀i,k < i → ∀z∈g.S,g.r z^(5*a)∣(specialize Q z).coeff i) →
        ∀j<5*a,∀u< q,L k∣g.jet D j u (Q.coeff k)) →
      T Q=0 → ∀z∈g.S,∀k,g.r z^(5*a)∣(specialize Q z).coeff k := by
  have plan := fun k:Fin (J+1) => g.column D s a k (m k) (n k) (A^(k.val%2)) (L k)
    (nz k (Nat.le_of_lt_succ k.isLt)) (room k (Nat.le_of_lt_succ k.isLt))
    (size k (Nat.le_of_lt_succ k.isLt)) hd (capacity k (Nat.le_of_lt_succ k.isLt))
  refine ⟨LinearMap.pi (fun i:rows s a J q n =>
    (LinearMap.proj i.2).comp ((plan i.1).choose.comp (coeffAt i.1))),?_⟩
  intro F G fdeg gdeg df dg even frame Q eq qd zm xm clip zero
  apply pole_down Q J qd
  intro k hk hi
  let i : Fin (J+1):=⟨k,Nat.lt_succ_of_le hk⟩
  have e:= (plan i).choose_spec (Q.coeff k) (zm k hk) (xm k hk)
  simp only [spec_coeff]
  refine e ?_ ?_ (clip k hk hi) ?_
  · intro z hz
    obtain ⟨μ,⟨x⟩⟩:=frame z hz
    rw [←spec_coeff,eq,spec_res]
    apply (x.cone (evalZContact G z) s).initial
    intro m hm
    rw [←spec_res,←eq]
    exact hi m hm z hz
  · intro z hz
    obtain ⟨μ,⟨x⟩⟩:=frame z hz
    rw [←spec_coeff]
    exact x.pay _ _ _ (by rw [eq]; exact spec_flow F G s fdeg gdeg df dg even z)
      (fun l hl=>hi l hl z hz)
  · ext v
    exact congrFun zero ⟨i,v⟩
end Graph


end
end ProximityPrize.SubmissionBinaryLower.Pole48
