import ProximityPrize.SubmissionBinaryLower.DarbouxMotionNode51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionPrice44
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionPrice44
import ProximityPrize.SubmissionBinaryLower.InfLedger51
import ProximityPrize.SubmissionBinaryLower.FourthABPrice49
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

attribute [local irreducible] Ndom
open Family47 B6430Wall1R
namespace AbForce48
noncomputable section
set_option maxHeartbeats 950000
variable {s:KerD45Syzygy D} {t:K[X]}

open B6407Prefix.Sphere47 Family47.LinearJet.Pencil.Reduced.Roof47
open Twin.Cool.Link.Root Darboux51.Sections51.Move51

open AlphaTerminalLog6430
open B6407H16Total (nativeExceptional)
open B6430StrongFourthGates.Motion48 (Pressure51)

theorem aledger49 (unpaid:AbInput47 s) (tp:TInput47 D t)
    (r U:K[X]) (i:ℕ) (du:U.natDegree≤ r.natDegree) (jG:Tloss47 D t≤(EuclideanDomain.gcd t (D.gj 0)).natDegree)
    (extra:∀f:Twin s,f.C0.derivative=0→36≤ r.natDegree →
       Funds44 (cost D) r.natDegree t.natDegree i →
       cost D+2*D.n0+D.n1≤362403 →
       408*(22*(D.n0+Tloss47 D t)+8*(U.natDegree+t.natDegree)+t.natDegree+5)+
          2400*D.n3+1400*(off s).card+2400*i+100000 ≤
          reserve44 (cost D) r.natDegree t.natDegree i +3000*t.natDegree +600*U.natDegree →
       22*(D.n0+Tloss47 D t)+8*(U.natDegree+t.natDegree)+t.natDegree+5≤19800 →
       22*(D.n0+Tloss47 D t)+8*(U.natDegree+t.natDegree)+t.natDegree+5+cost D+
          4*D.n0+2*D.n1+2*Tloss47 D t+4*r.natDegree+U.natDegree+t.natDegree ≤120000+242403 →
       2400*cost D+62400*D.n0+13320*D.n1+51042*r.natDegree+51042*t.natDegree+
          30281*i+36200*Tloss47 D t<808397425 →
       98000*cost D+217438*D.n0+155720*D.n1+2000*(tags47 D).card+16000*(off s).card <
         29673347000+148000*D.n3+94500*r.natDegree+148500*t.natDegree+120250*i+19000*U.natDegree+18282*Tloss47 D t →
       101385*cost D+246478*D.n0+165208*D.n1+2000*(tags47 D).card+16000*(off s).card+1270*Tloss47 D t <
         30713686000+148000*D.n3+66000*r.natDegree+120000*t.natDegree+113795*i+19000*U.natDegree →
       10315670+6*(denominator (D.gj 2)).natDegree<37*cost D+51*f.E.natDegree+57*(D.n0+D.n1)+12*(tags47 D).card)
    (wide:12*(r.natDegree:ℤ)+3*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+10*D.n3+(off s).card+
      5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
    (cap:12*(r.natDegree:ℤ)+3*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+11*D.n3+
      5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1)):
    D.n0+D.n1+D.n3≤13000∧Ledger51 D t r.natDegree U.natDegree i r U:=by
  have tag:=unpaid.tag_cap
  obtain ⟨f,fc,_,high,short,_,tail⟩:=unpaid
  have hr:=f.cap.raw
  have hs:=f.cap.syz
  have hh:=f.cap.high
  have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw [loc_deg,low_card]
  have den:=Twin.deggcd47 _ D.g2_ne_zero
  have deg:=(degABC D).1
  specialize extra f fc
  have en:=err_le D
  rw [err_eq] at en
  have lo:=D.hWF_lo
  have jn:=Tloss47_n D t
  have jt:=Tloss47_t D tp.tn
  have sl:HeightSlack47 D i≤ i:=min_le_left _ _
  unfold cost at high short cap wide deg hr hs
  rw [show wY=1048575 from rfl] at high short lo cap wide deg hr hs
  have hi:2097163+11*(D.n3:ℤ)≤7*((D.W_F:ℤ)-5242874)+8*((D.n0:ℤ)+D.n1):=by clear * - high lo;lia
  have sh:1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+D.n1)≤301747000+1195*(D.n3:ℤ):=by clear * - short lo;lia
  have cg:12*(r.natDegree:ℤ)+3*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+11*D.n3+
      5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*((D.W_F:ℤ)-5242874)-2097166+8*((D.n0:ℤ)+D.n1):=by clear * - cap lo;lia
  have cp:12*(r.natDegree:ℤ)+3*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+11*D.n3+
      5*(Tloss47 D t:ℤ)≤7*((D.W_F:ℤ)-5242874)-2097166+8*((D.n0:ℤ)+D.n1):=by clear * - cap lo jG;lia
  have gT:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) tp.tn
  obtain ⟨ct,rm,eff,blend⟩:=limits49 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) r.natDegree U.natDegree t.natDegree i (HeightSlack47 D i) (Tloss47 D t)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
    hi sh cp
  refine ⟨by clear * - ct;lia,by clear * - rm;lia,by clear * - rm;lia,by clear * - rm tag;lia,?_,?_⟩
  · intro l gap lm bad
    unfold Graph47.Ledger.shade49 at bad
    obtain ⟨tl,ps⟩:=toll50 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) r.natDegree U.natDegree t.natDegree i (HeightSlack47 D i) (Tloss47 D t)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
      hi sh cp (by clear * - bad lm;lia)
    refine ⟨by intro B k;clear * - en tag;lia,by clear * - tl lo;lia,?_,by clear * - lo eff en ct tag;lia,
      by clear * - lo blend en ct tag;lia⟩
    intro _
    clear * - lo ps tl
    lia
  intro l c lm win
  have g:(100000000*((D.W_F:ℤ)-5242874)+92870000*D.n0+130230000*D.n1+
      241260000*Tloss47 D t+150200000*t.natDegree+165600000*i+84298*(7624*l)≤
      30172200000000+120220000*(D.n3:ℤ)∧r.natDegree≤36) ∨
      (100000000*((D.W_F:ℤ)-5242874)+92870000*D.n0+130230000*D.n1+
      212460000*Tloss47 D t+139000000*t.natDegree+149000000*i+84298*(7624*l)≤
      30172200000000+120220000*(D.n3:ℤ)∧c=r.natDegree) ∨
      (36≤ r.natDegree∧100000000*((D.W_F:ℤ)-5242874)+92870000*D.n0+130230000*D.n1+
      241260000*Tloss47 D t+150200000*t.natDegree+165600000*i+84298*(7624*l+6640*r.natDegree-5312*c)≤
      30172200000000+120220000*(D.n3:ℤ)+5050000000+415600000*r.natDegree):=by
    unfold Pulse51 Pressure51 at win
    clear * - win lo
    norm_num at win
    lia
  have x:=tightPrice44 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) r.natDegree U.natDegree t.natDegree i (HeightSlack47 D i) (Tloss47 D t) (l:ℤ) (c:ℤ) (EuclideanDomain.gcd t (D.gj 0)).natDegree
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by exact_mod_cast sl) (Int.natCast_nonneg _) (by exact_mod_cast jn)
    (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm) (Int.natCast_nonneg _)
    hi sh cg (off s).card (Int.natCast_nonneg _) (by clear * - wide lo;lia) (by exact_mod_cast du) (by exact_mod_cast jG) (by exact_mod_cast gT)
    (denominator (D.gj 2)).natDegree f.E.natDegree (tags47 D).card tail
    (by clear * - den deg lo;lia) (by clear * - lo hr hs card;lia) hh
    (Int.natCast_nonneg _) (by
      intro h ta tb bb zz ii um funding room debt td bound500 quota520 quota521
      have n:cost D=D.W_F-5242874:=by clear * - lo;unfold cost;rw [show wY=1048575 from rfl];omega
      have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by clear * - n lo;omega
      have funds:Funds44 (cost D) r.natDegree t.natDegree i:=by
        clear * - ta tb bb zz ii funding n lo
        constructor <;> lia
      have:=extra (by exact_mod_cast h) funds (by rw [←nc] at um;exact_mod_cast um)
        (by clear * - room funding n lo;unfold reserve44;lia)
        (by exact_mod_cast debt) (by rw [←nc] at td;exact_mod_cast td) (by rw [←nc] at bound500;exact_mod_cast bound500)
        (by rw [←nc] at quota520;exact_mod_cast quota520) (by rw [←nc] at quota521;exact_mod_cast quota521)
      rw [←nc]
      exact_mod_cast this) (by clear * - g;lia)
  unfold Graph47.Ledger.shade49 Graph47.Ledger.tCut50
  clear * - x
  lia

end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47

