import ProximityPrize.SubmissionBinaryLower.DarbouxMotionNode51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionPrice44
import ProximityPrize.SubmissionBinaryLower.InfLedger51
import ProximityPrize.SubmissionBinaryLower.FourthABPrice49
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushFinish51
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
open Darboux51.Push (Prices52)

theorem aledger49 (unpaid:AbInput47 s) (tp:TInput47 D t)
    (r U:K[X]) (i:ℕ) (du:U.natDegree≤ r.natDegree) (jG:Tloss47 D t≤(EuclideanDomain.gcd t (D.gj 0)).natDegree)
    (limit:ℕ) (lim:limit≤r.natDegree) (H:JetRoof48 D i)
    (extra:∀f:Twin s,f.C0.derivative=0 →
       Funds44 (cost D) r.natDegree t.natDegree i →
       613947644+4800*D.n3+2800*(off s).card+26258*i+19860*r.natDegree+4514*U.natDegree+
         46806*t.natDegree+5234*(EuclideanDomain.gcd t (D.gj 0)).natDegree+13964*D.n0+18244*Tloss47 D t <
         2208*cost D+868*D.n1+8160*limit →
       22*(D.n0+Tloss47 D t)+8*(U.natDegree+t.natDegree)+t.natDegree+5≤36800 →
       22*(D.n0+Tloss47 D t)+8*(U.natDegree+t.natDegree)+t.natDegree+5+cost D+
          4*D.n0+2*D.n1+2*Tloss47 D t+4*r.natDegree+U.natDegree+35*t.natDegree ≤120000+241923 →
       Prices52 (cost D) D.n0 D.n1 (r.natDegree+t.natDegree-limit) i (Tloss47 D t) →
       98000*cost D+155720*D.n0+128003*D.n1+2000*(tags47 D).card+43435*Tloss47 D t <
         29663472600+148000*D.n3+78500*r.natDegree+129500*t.natDegree+120250*i →
       101390*cost D+165208*D.n0+130938*D.n1+2000*(tags47 D).card+82540*Tloss47 D t <
         30702298400+148000*D.n3+50000*r.natDegree+101000*t.natDegree+113795*i →
       False)
    (wide:12*(r.natDegree:ℤ)+3*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+10*D.n3+(off s).card+
      5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
    (cap:12*(r.natDegree:ℤ)+3*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+11*D.n3+
      5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1)):
    D.n0+D.n1+D.n3≤20790∧Ledger52 D t r.natDegree U.natDegree i r U limit:=by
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
  have sh:1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+D.n1)≤303070000+1195*(D.n3:ℤ):=by clear * - short lo;lia
  have cg:12*(r.natDegree:ℤ)+3*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+11*D.n3+
      5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*((D.W_F:ℤ)-5242874)-2097166+8*((D.n0:ℤ)+D.n1):=by clear * - cap lo;lia
  have cp:12*(r.natDegree:ℤ)+3*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+11*D.n3+
      5*(Tloss47 D t:ℤ)≤7*((D.W_F:ℤ)-5242874)-2097166+8*((D.n0:ℤ)+D.n1):=by clear * - cap lo jG;lia
  have gT:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) tp.tn
  obtain ⟨ct,rm,sm,few⟩:=limits49 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) r.natDegree U.natDegree t.natDegree i (HeightSlack47 D i) (Tloss47 D t)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
    hi sh cp
  refine ⟨by clear * - ct;lia,by clear * - rm;lia,by clear * - sm;lia,by clear * - few;lia,?_,?_⟩
  · intro l gap lm bad
    unfold Graph47.Ledger.shade49 at bad
    obtain ⟨ma,tl,ps,eff,mid,blend⟩:=toll50 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) r.natDegree U.natDegree t.natDegree i (HeightSlack47 D i) (Tloss47 D t)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
      hi sh cp (denominator (D.gj 2)).natDegree (tags47 D).card
      (by clear * - den deg lo;lia) (by exact_mod_cast en) tail (by clear * - bad lm;lia)
    refine ⟨?_,.inl (by clear * - tl;lia),by clear * - lo ps;lia,by clear * - lo eff;lia,
      by clear * - lo mid;lia,by clear * - lo blend;lia⟩
    intro B o d β pass
    have h:=pass.upper52 tp.tn
    specialize ma B (Int.natCast_nonneg _) (by clear * - lo h;lia)
    exact_mod_cast ma
  intro l c lm lc win
  obtain ⟨_,_,a0,_,e0,_⟩:=tp.charges
  have ht:=Family47.LinearJet.Pencil.move_core47 (D:=D) (T₀:=t) ⟨a0,e0⟩
  have rt:=H.1
  have g:(100000000*((D.W_F:ℤ)-5242874)+136891850*D.n0+130236400*D.n1+
      242815300*Tloss47 D t+150279610*t.natDegree+165600000*i+84298*(6224*l)≤
      30293500000000+120076010*(D.n3:ℤ)∧r.natDegree≤36) ∨
      (100000000*((D.W_F:ℤ)-5242874)+136891850*D.n0+130236400*D.n1+
      214015300*Tloss47 D t+139079610*t.natDegree+149000000*i+84298*(6224*l)≤
      30293500000000+120076010*(D.n3:ℤ)∧c=r.natDegree) ∨
      (36≤ r.natDegree∧100000000*((D.W_F:ℤ)-5242874)+136891850*D.n0+130236400*D.n1+
      242815300*Tloss47 D t+150279610*t.natDegree+165600000*i+84298*(6224*l+6640*r.natDegree-5312*c)≤
      30293500000000+120076010*(D.n3:ℤ)+2783000000+415500000*r.natDegree):=by
    unfold Pulse51 Pressure51 at win
    clear * - win lo
    norm_num at win
    lia
  have x:=tightPrice44 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) r.natDegree U.natDegree t.natDegree i (HeightSlack47 D i) (Tloss47 D t) (l:ℤ) (c:ℤ) (EuclideanDomain.gcd t (D.gj 0)).natDegree
    limit (by exact_mod_cast lc) (by exact_mod_cast lim)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by exact_mod_cast sl) (Int.natCast_nonneg _) (by exact_mod_cast jn)
    (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm) (Int.natCast_nonneg _)
    hi sh cg (off s).card (Int.natCast_nonneg _) (by clear * - wide lo;lia) (by exact_mod_cast du) (by exact_mod_cast jG) (by exact_mod_cast gT)
    (denominator (D.gj 2)).natDegree f.E.natDegree (tags47 D).card tail
    (by clear * - ht rt;unfold HeightSlack47;lia) (by clear * - lo hr hs card;lia) hh
    (Int.natCast_nonneg _) (by
      intro ta tb bb zz ii mix room debt td small bound500 bound500b bound501 bound501b quota520 quota521
      have n:cost D=D.W_F-5242874:=by clear * - lo;unfold cost;rw [show wY=1048575 from rfl];omega
      have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by clear * - n lo;omega
      have funds:Funds44 (cost D) r.natDegree t.natDegree i:=by
        clear * - ta tb bb zz ii mix n lo
        constructor <;> lia
      exact extra funds
        (by rw [←nc] at room;exact_mod_cast room)
        (by exact_mod_cast debt) (by rw [←nc] at td;exact_mod_cast td)
        ⟨by exact_mod_cast small,by clear * - bound500 nc lim;lia,by clear * - bound500b nc lim;lia,
          by clear * - bound501 nc lim;lia,by clear * - bound501b nc lim;lia⟩
        (by rw [←nc] at quota520;exact_mod_cast quota520) (by rw [←nc] at quota521;exact_mod_cast quota521)) (by clear * - g;lia)
  unfold Graph47.Ledger.shade49 Graph47.Ledger.tCut50
  clear * - x
  lia

end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47

