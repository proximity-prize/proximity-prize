import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTangentCoeff47
import ProximityPrize.SubmissionBinaryLower.FourthColorBill48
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

namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)
variable {M:Finset L}

namespace Ledger
variable {C:Finset I} {boost:Bool} (b:Ledger U D P S r t u g ix C boost) (w:Ground M U D P S r t u g)

include a b w
theorem mass48 (ct:ChartNative47 D) (ar:Area D)
    (span:3*(r.natDegree+t.natDegree+ix)+2*loss≤ min 20000 (12000+2*(D.n0+D.n1)))
    (cn:C.card=D.n0) (s:ℤ) (B:ℕ) (sl:s≤516) (ts:tier D s B)
    (fm:∀j∈U,1479141≤ good D P S t j C+loss)
    (ok:∀j∈U,∃l c:ℕ,
    shade51 D r t u ix l c s boost (hitOne51 D P S t j C) ∧
    c+(S j).natDegree≤ r.natDegree∧1479141≤ good D P S t j C+l):
    U.card≤ B+7251:=by
  let V:=U.filter fun j=>good D P S t j C≤1480000
  let W:=U.filter fun j=>¬good D P S t j C≤1480000
  have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
  have up:=b.top48 a w ct ok fm cn ar span sl
  have edge:=b.side48 a w ct ok fm cn
  have hi:W.card≤7251:=by
    apply Quintic47.high W (b.sites M) b.row
    · exact fun i hi=>(up i (Finset.mem_filter.mp hi).1).1
    intro i hi j hj ne
    obtain ⟨im,ip⟩:=Finset.mem_filter.mp hi
    obtain ⟨jm,jp⟩:=Finset.mem_filter.mp hj
    exact (edge i im j jm ne).2 sl (not_le.mp ip) (not_le.mp jp)
  have lo:V.card≤ B:=by
    have regular:=(reg_card ar).2
    have bound:(targets D).card≤2097152:=Finset.card_image_le.trans regular
    have small:(bad D:ℤ)≤57222:=by exact_mod_cast (show bad D≤57222 from le_trans (bad_cap ar) (by decide))
    have lower (j:K) (hj:j∈V):=b.diag j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
    have upper (j:K) (hj:j∈V):=up j (Finset.mem_filter.mp hj).1
    have pair (i:K) (hi:i∈V) (j:K) (hj:j∈V) (ne:i≠j):=
      (edge i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne).1
    rcases ts with ⟨eq,bb⟩|t|⟨low,t⟩
    · subst s
      exact le_trans (Cubic49.cardinal V _ b.row _ (b.sub w) bound (bad D) (by lia) (by lia) lower
        (fun i hi=>(upper i hi).1.trans (by decide)) pair) bb
    · exact Quintic47.cardinal V _ b.row _ (b.sub w) bound s B t (bad D) (by lia) small lower
        (fun i hi=>(upper i hi).1) pair
    · exact Light47.cardinal V _ b.row _ (b.sub w) bound s B t (bad D) (by lia) small lower
        (fun i hi=>(upper i hi).2 low) pair
  lia

end Ledger

end
end Graph47

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
