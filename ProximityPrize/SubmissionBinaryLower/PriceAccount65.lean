import ProximityPrize.SubmissionBinaryLower.FiniteLedger65
import ProximityPrize.SubmissionBinaryLower.Line60
import ProximityPrize.SubmissionBinaryLower.Price65
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
section
set_option maxHeartbeats 2200000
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
open AlphaTerminalLog6430 Graph47.Ledger
def Account65 (D:KerD45Data) (r t u:K[X]) (i:ℕ):Prop :=
 Price65 (bonus65 D) ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
   (rebate49 D r (t^2*u))
variable {i:ℕ}
theorem Account65.bounds (ac:Account65 D r t u i):
  3*(r.natDegree+t.natDegree+i)+2*(D.n0+t.natDegree)≤29100∧D.n0≤10700:=by
 exact ⟨by exact_mod_cast ac.span,by exact_mod_cast ac.few⟩
theorem Account65.paid (ac:Account65 D 1 1 1 0):Paid60 D:=by
 have p:=ac.unit (by simp) (by simp) (by simp) rfl
 unfold Paid60
 split <;> apply (Int.cast_le (R:=ℚ)).mp
 all_goals
  simp only[back49,natDegree_one,mul_zero,add_zero,Nat.sub_zero]
  push_cast
  linarith only[p]
theorem Account65.work (ac:Account65 D r t u i) (tn:t≠0)
 (l g:ℕ) (lm:l≤D.n0) (gm:g≤r.natDegree)
 (alt:alt65 D r t u i l g)
 (no:¬Graph47.Ledger.shade49 D r t u i (1361+l+Tloss47 D t) g 510):
 Terms60 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
   (rebate49 D r (t^2*u)) (Tloss47 D t) l g:=by
 have p:=Price65.work ac (Tloss47 D t) l g (by positivity)
   (by exact_mod_cast Tloss47_t D tn) (by exact_mod_cast Tloss47_n D t)
   (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
 unfold Graph47.Ledger.shade49 back49 at no
 have x: -336332128000+1100000*((D.W_F:ℤ)-5242874)+20000*(rebate49 D r (t^2*u):ℤ)+
    3863250*D.n0+1413000*D.n1-1336750*D.n3-8000000*r.natDegree-9680000*t.natDegree-
    1120000*u.natDegree-8400000*i-5519750*Tloss47 D t-8100000*l+12000000*g≤0:=by
  clear * - no
  omega
 have h:=Int.cast_le (R:=ℚ) |>.mpr x
 push_cast at h
 unfold alt65 at alt
 have hh:=Int.cast_le (R:=ℚ) |>.mpr alt
 push_cast at hh
 obtain ⟨p1,p2,p3⟩:=p h hh
 unfold Terms60
 refine ⟨?_,?_,?_⟩
 ·apply (Int.cast_lt (R:=ℚ)).mp
  push_cast
  exact p1
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  exact p2
 apply (Int.cast_le (R:=ℚ)).mp
 push_cast
 exact p3
namespace Graph47.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
include w in
theorem rebate65 (a:Graph47 D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:Account65 D r t u ix) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l≤D.n0) (kg:k≤r.natDegree) (deg:r.natDegree≤k+(S i).natDegree)
 (ok:1477700≤good D P S t i Z₀+l+Tloss47 D t)
 (alt:alt65 D r t u ix l k)
 (no:¬shade49 D r t u ix (1361+l+Tloss47 D t) k 510):
 b.Room60 M∧5*(b.box60 M).W<b.reward M i+5*(10600*l+20000*Tloss47 D t+6800*k):=by
 have ps:=pay.work a.tn _ _ lk kg alt no
 have money:=b.left49 w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874≤D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine directBound60 (a:=(S i).natDegree) ps wf (sumsR D) pay.bounds.1 pay.bounds.2
  (Tloss47_t D a.tn) (Tloss47_n D t) b.lc (natDegree_le_of_dvd a.gt a.tn) money ?_ deg
 rw[heightH,cover] at er
 unfold N47.H at er
 clear * - er ok
 omega
end Graph47.Ledger
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
