import ProximityPrize.SubmissionBinaryLower.FourthPoleDuoGate50
import ProximityPrize.SubmissionBinaryLower.FourthPoleLaw48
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
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
open B6402FibreSlice B6402LocatorDivision BCHKSSubstitutionVanish
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def stack {A B V:Type} [AddCommMonoid V] [Module K V]
    (f:V →ₗ[K] (A→ K)) (g:V →ₗ[K] (B→ K)):V →ₗ[K] (A⊕B→ K) where
  toFun x:=Sum.elim (f x) (g x)
  map_add' x y:=by funext a;cases a <;> simp
  map_smul' c x:=by funext a;cases a <;> simp

omit [CharP K 2] in
theorem stack_zero {A B V:Type} [AddCommMonoid V] [Module K V]
    (f:V →ₗ[K] (A→ K)) (g:V →ₗ[K] (B→ K)) (x:V)
    (test:stack f g x=0):f x=0∧g x=0:=
  ⟨funext (fun a=>congrFun test (.inl a)),funext (fun b=>congrFun test (.inr b))⟩

structure FixedData (F:ContactPoly (Polynomial K)) (x:ι↪K) (y:ι→ K[X])
    (k:ι→ℕ) (U:Finset ι) (S:Finset K) (P:K→ K[X]) (t:K[X]) (H:ℕ) where
  D:K[X]
  E:K[X]
  A:K[X][X]
  B:K[X][X]
  dm:D.Monic
  em:E.Monic
  tm:t.Monic
  it:E∣t
  cop:IsCoprime D E
  ac:Mandatory.Cap A H
  bc:Mandatory.Cap B H
  shape: ∀z∈S,Fixed.Shape t (evalZContact F z)
  dc: ∀z∈S,Mandatory.Center D A B F z (P z)
  ec: ∀z∈S,Mandatory.Center E A B F z (P z)
  fac: ∀z∈S,∃L:K[X],((evalZContact F z).coeff 1).eval (P z)=D*E*L∧IsCoprime t L
  hn: ∀z∈S,((evalZContact F z).coeff 1).eval (P z)≠0
  te: ∀i∈U,X-C (x i)∣E
  force: ∀i∈U,∀z∈S,(P z).eval (x i)=(y i).eval z
  tight:Bool
  strong:tight=true→∀z∈S,Fixed.DuoIn50 t E (evalZContact F z)
  free: ∀i,k i≠0→i∉U→IsCoprime (X-C (x i)) t

def FixedPrize (F G:ContactPoly (Polynomial K)) (x:ι↪K) (y:ι→ K[X])
    (k:ι→ℕ) (U:Finset ι) (S:Finset K) (P:K→ K[X]) (t:K[X]) (s d b:ℕ):Prop:=
  (∀i,k i=0→Tangent47.fibre F (x i) (y i) 1≠0 →
    OrdGE (F.resultant G 1 s) (x i) (y i) d) ∧
  (∀i∈U,OrdGE (F.resultant G 1 s) (x i) (y i) (s+2*b)) ∧
  ∀z∈S,evalContact (evalZContact F z) (P z)=0 →
    ∃W:K[X],evalContact (evalZContact G z) (P z)=t^(4*s)*W ∧
      (∀i,k i=0→(P z).eval (x i)=(y i).eval z→(Tangent47.fibre F (x i) (y i) 1).eval z≠0 →
         (X-C (x i))^(2*d)∣W) ∧
      (∀i∈U,(X-C (x i))^(2*b)∣W)

variable {F:ContactPoly (Polynomial K)} {x:ι↪K} {y:ι→ K[X]} {k:ι→ℕ} {U:Finset ι}
    {S:Finset K} {P:K→ K[X]} {t:K[X]} {H:ℕ}
namespace FixedData
variable (p:FixedData F x y k U S P t H)
abbrev Charge (s J top d b:ℕ):=
  (Fin (top+1) × Fixed.DuoRows50 p.tight s J t.natDegree p.E.natDegree) ⊕
  (Fin (top+(J+4*s)*H+1) × Mandatory.Box (s/2) p.D.natDegree) ⊕
  (Fin (top+(J+4*s)*H+1) × Mandatory.Box (s/2+b) p.E.natDegree) ⊕
  ({i // k i=0} × Tangent47.Box d (top+2*d*H))

end FixedData

end
end ProximityPrize.SubmissionBinaryLower.Pole48
