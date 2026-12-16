import ProximityPrize.SubmissionBinaryLower.FourthPoleFixedGate48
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
open B6402MissedFibres BCHKSSubstitutionVanish
variable {ι:Type} {q d:ℕ}
def Moved (x:ι↪K) (S:Finset K) (P:K→ K[X]) (t:K[X]) (bonus:K→ℕ)
    (F G:ContactPoly (Polynomial K)) : Prop :=
  ∀z∈S,evalContact (evalZContact F z) (P z)=0 →
    ∃R:K[X],R≠0 ∧ bonus z≤ R.natDegree ∧ IsCoprime R t ∧
      (∀i,IsCoprime (X-C (x i)) R) ∧ R∣evalContact (evalZContact G z) (P z)

def Travel (E:Type) (F:ContactPoly (Polynomial K)) (x:ι↪K) (y:ι→ K[X]) (U:Finset ι)
    (S:Finset K) (P:K→ K[X]) (t:K[X]) (s J w W top h:ℕ) (bonus:K→ℕ) : Prop :=
  ∃T:Tri K →ₗ[K] (E→ K),
    ∀G:ContactPoly (Polynomial K),G.natDegree≤ s → contactDeriv G=0 →
    ∀Q:Tri K,Q=F.resultant G 1 s → Q.natDegree≤ J → (∀k i,((Q.coeff k).coeff i).natDegree≤ top) →
    (∀k,(Q.coeff k).natDegree≤ W-w*k) → (∀i∈U,OrdGE Q (x i) (y i) h) →
    T Q=0 → Moved x S P t bonus F G

omit [CharP K 2] in
theorem travel_zero (F:ContactPoly (Polynomial K)) (x:ι↪K) (y:ι→ K[X]) (U:Finset ι)
    (S:Finset K) (P:K→ K[X]) (t:K[X]) (s J w W top h:ℕ) :
    Travel Empty F x y U S P t s J w W top h 0 :=
  ⟨0,fun _ _ _ _ _ _ _ _ _ _ _ _ _=>⟨1,one_ne_zero,Nat.zero_le _,isCoprime_one_left,
    fun _=>isCoprime_one_right,one_dvd _⟩⟩

namespace Graph
variable (g:Graph K q d)
def Passage (A:K[X]) (F:ContactPoly (Polynomial K)) (x:ι↪K)
    (P:K→ K[X]) (t:K[X]) (a:ℕ) (bonus:K→ℕ) : Prop :=
  ∀z∈g.S,∃μ b e h:K[X],Nonempty (Frame (g.r z) A μ (evalZContact F z)) ∧
    IsCoprime (g.r z) t ∧ (∀i,IsCoprime (X-C (x i)) (g.r z)) ∧
    g.r z=b*e ∧ b∣P z-μ ∧ IsCoprime (g.r z) h ∧ ((evalZContact F z).coeff 1).eval (P z)=b^4*h ∧
    bonus z≤ a*d+4*a*e.natDegree

theorem travel [Fintype K] (D s a J w W top h:ℕ) (bonus:K→ℕ) (A:K[X]) (n:ℕ→ℕ)
    (x:ι↪K) (y:ι→ K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree≤ q)
    (dt:top+q*J≤ q*D) (nz:A≠0)
    (room:∀k≤ J,A.natDegree+(h-k)*U.card+n k≤ Fintype.card K)
    (size:d+2*(A.natDegree+(W+D*d))< g.S.card*d) (hd:5*a≤ D)
    (capacity:∀k≤ J,(W-w*k)+D*d<(h-k)*U.card+2*n k)
    (F:ContactPoly (Polynomial K)) (P:K→ K[X]) (t:K[X])
    (fd:F.natDegree≤1) (df:contactDeriv F=0) (even:s%2=0) (al:a≤ s)
    (pa:g.Passage A F x P t a bonus) :
    Travel (rows s a J q n) F x y U g.S P t s J w W top h bonus := by
  obtain ⟨T,law⟩:=g.gate D s a J w W top h A n x y U yd dt nz room size hd capacity
  refine ⟨T,?_⟩
  intro G gd dg Q eq deg zc wc ord test z hz onF
  have all:=law F G fd gd df dg even (fun i hi=>by
    obtain ⟨μ,_,_,_,p,_⟩:=pa i hi
    exact ⟨μ,p⟩) Q eq deg zc wc ord test z hz
  obtain ⟨μ,b,e,h',⟨p⟩,ct,cx,br,bp,ch,eh,bon⟩:=pa z hz
  have en:e≠0:=right_ne_zero_of_mul (br ▸ p.rn)
  have re:e∣g.r z:=⟨b,by rw [br,mul_comm]⟩
  refine ⟨g.r z^a*e^(4*a),mul_ne_zero (pow_ne_zero _ p.rn) (pow_ne_zero _ en),?_,
    ct.pow_left.mul_left (ct.of_isCoprime_of_dvd_left re).pow_left,
    fun i=>(cx i).pow_right.mul_right ((cx i).of_isCoprime_of_dvd_right re).pow_right,?_⟩
  · rw [natDegree_mul (pow_ne_zero _ p.rn) (pow_ne_zero _ en),natDegree_pow,natDegree_pow]
    have rd : (g.r z).natDegree=d:=g.rd z hz
    rwa [rd]
  · have ew:=resultant_on_witness (evalZContact F z) (evalZContact G z) (P z) s (natDegree_map_le.trans fd)
      (natDegree_map_le.trans gd) onF
    rw [eh] at ew
    rw [eq] at all
    simp only [spec_res] at all
    exact (p.cone (evalZContact G z) s).boost a al all (P z) b e h' _ br bp ch ew
end Graph


end
end ProximityPrize.SubmissionBinaryLower.Pole48
