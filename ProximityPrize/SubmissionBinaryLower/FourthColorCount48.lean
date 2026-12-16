import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTangentCoeff47
import ProximityPrize.SubmissionBinaryLower.FourthColorMass48
import ProximityPrize.SubmissionBinaryLower.FourthColorCancel48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}

theorem color_count48 (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (ar:Area D)
    (p:Projective47 D U P S r t u ix loss)
    (tp:TInput47 D t) (pair:∀i∈U,∀j∈U,i≠j→ IsCoprime t (P i*S j+P j*S i))
    (small:t.natDegree+ix≤9000)
    (span:3*(r.natDegree+t.natDegree+ix)+2*loss≤ min 20000 (12000+2*(D.n0+D.n1)))
    (ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F)
    (hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F)
    (s:ℤ) (B:ℕ) (sl:s≤516) (ts:Graph47.Ledger.tier D s B)
    (ok:∀i∈U,∃l:ℕ,Graph47.Ledger.color D t r.natDegree t.natDegree u.natDegree ix l
      (EuclideanDomain.gcd (S i) (P i)).natDegree s ∧
      1479141≤(fitsProjective47 D (P i) (S i*t) t).card+l) :
    U.card≤ B+45000 := by
  obtain ⟨V,sub,sz,A,C,h,a,clean⟩:=normalizeGraph48 ct tp p pair
  obtain ⟨e⟩:=a.ledger ct cap (Graph47.infReady47 ct (by omega) ha hb)
  obtain ⟨M,w⟩:=Graph47.ground (U:=V) (D:=D) (P:=A) (S:=C)
    (r:=r) (t:=t) (u:=u) (g:=h)
  have main:=e.mass48 a w ct ar span s B sl ts (fun i hi=>by
    obtain ⟨l,price,fit⟩:=ok i (sub hi)
    exact ⟨l,_,price,(clean i hi).1,fit.trans (Nat.add_le_add_right (clean i hi).2 _)⟩)
  omega

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
