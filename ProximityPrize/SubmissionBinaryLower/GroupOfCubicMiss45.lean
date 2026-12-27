import ProximityPrize.SubmissionBinaryLower.GroupOfB6401KerDOrders
set_option linter.all false
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.B6410KerD3Orders
open Polynomial B6401ContactKerD B6401QuotInterp B6401KerDOrders
open scoped BigOperators
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
variable {F:Type*} [Field F] [CharP F 2]
private def binomialWeight (x y:F) (A B a b:ℕ):F :=
 (Nat.choose A a:F)*(x ^ 2) ^ (A-a) *
  ((Nat.choose B b:F)*(y ^ 2) ^ (B-b))
noncomputable def A3 {w W:ℕ} (x y:F) (c:KerDIdx w W 3 → F) (a b:ℕ):F :=
 ∑ e:KerDIdx w W 3,c e*binomialWeight x y e.1.2.2.2 e.1.2.2.1 a b *
  (if e.1.1=3∧e.1.2.1=0 then 1
   else if e.1.1=2∧e.1.2.1=1 then x else 0)
noncomputable def C2 {w W:ℕ} (x y:F) (c:KerDIdx w W 3 → F) (a b:ℕ):F :=
 ∑ e:KerDIdx w W 3,c e*binomialWeight x y e.1.2.2.2 e.1.2.2.1 a b *
  (if e.1.1=2∧e.1.2.1=1 then 1 else 0)
end
section
set_option maxHeartbeats 1000000
variable {F:Type*} [Field F] [CharP F 2]
