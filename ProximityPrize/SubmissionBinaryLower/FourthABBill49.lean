import ProximityPrize.SubmissionBinaryLower.GapBill51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertEnable51
import ProximityPrize.SubmissionBinaryLower.DarbouxMotionNode51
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

set_option maxHeartbeats 5500000
/-- Price bounds on the graph complement, including the support at the middle sites. -/
private theorem active6451 (t n m v b u z i J l gap g E e:ℤ)
    (hn:0 ≤ n) (hm:0 ≤ m) (hv:0 ≤ v) (hb:0 ≤ b)
    (hu:0 ≤ u) (hz:0 ≤ z) (hi:0 ≤ i) (hj:0 ≤ J)
    (hl:0 ≤ l) (hc:0 ≤ gap) (hg:0 ≤ g) (hE:0 ≤ E) (he:0 ≤ e)
    (jg:J ≤ g) (gz:g ≤ z) (lm:l ≤ n)
    (cap:12*b+3*u+18*z+18*i+11*v+5*J+5*g+E ≤ 7*t-2097166+8*(n+m))
    (short:1000*t+1310*(2*n+m) ≤ 302400759+1195*v)
    (tail:925527*t+2417031*n+1208394*m-1109437*v+23848*(e-v) ≤ 280050000000)
    (bad:1352000000*(z-g)+5160000000000+12460000000*gap+2783000000*J+200000000*(m-J-E) ≤
        325223020740072-1085524375*t-3997480318*n-1214000000*m+1302626789*v+
        7000000*(n+m+v)+8223387500*b+9665000000*z+8578710000*i+1086000000*u+8451200000*(320+l+J)):
    n+m+v+e ≤ 92000 ∧
    2072*(t+4*n+2*m)+8288*z ≤ 2072*(242163+2*v)+150000000 ∧
    30234100000000+120220000*v+5050000000+415600000*b+1 ≤
      100000000*t+92870000*n+130230000*m+139000000*z+
      84298*(2072*(242163+2*v)+150000000-(2072*(t+4*n+2*m)+8288*z)) ∧
    9176*1478821+312*(2097152-n-m-v-e)+2556*v+10346*J-1+8288*z+7624*n+6640*b+
      2072*(4194300+t) ≤ 23573000000 ∧
    9176*1478821+312*(2097152-n-m-v-e)+2556*v+10346*J-1+8288*z+7624*n+6640*b+
      2072*(4194300+t)+15392*(n+m+v) ≤ 23571000000+15392*11400:=by
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [hm,hv,hb,hu,hz,hi,hc,hE,jg,gz,lm,cap,tail,bad]
  · linarith only [hv,hb,hu,hz,hi,hc,hg,hE,jg,lm,cap,short,bad]
  · linarith only [hv,hb,hu,hz,hi,hc,hg,hE,jg,lm,cap,short,bad]
  · linarith only [hm,hu,hz,hi,hl,hc,hE,he,jg,gz,lm,cap,short,bad]
  · linarith only [hv,hb,hu,hz,hi,hc,hg,hE,he,jg,lm,cap,short,bad]


open Family47.LinearJet.Pencil.Reduced.Equiv (research44 smallShade6451)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
theorem gap_pay51 (unpaid:AbInput47 s) (tp:TInput47 D t)
    (r U:K[X]) (i:ℕ) (du:U.natDegree≤r.natDegree)
    (jG:Tloss47 D t≤(EuclideanDomain.gcd t (D.gj 0)).natDegree)
    (pole:(denominator (D.gj 2)).natDegree+4*t.natDegree+4*i+5242874≤D.W_F)
    (lim:12*(r.natDegree:ℤ)+3*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+
       max (11*(D.n3:ℤ)) (10*(D.n3:ℤ)+(off s).card)+(middle6451 D).card+
       5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤
       7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
    (l gap h hits:ℕ) (lm:l≤D.n0) (gb:gap≤r.natDegree)
    (split:h+Tloss47 D t+hits=D.n1)
    (bad:¬Graph47.Ledger.shade49 D r t U i (320+l+Tloss47 D t) gap 516)
    (gate:¬Pulse51 D t (5224*l+(6640*r.natDegree-5312*gap)) 1 r.natDegree i 0)
    (alt:¬Motion48.boostShade51 D r t U i (320+l+Tloss47 D t) gap hits)
    (extra:Family47.LinearJet.Pencil.Reduced.Equiv.researchGap51 s t r U i l (gap-20) (h-50)):False:=by
  obtain ⟨f,fc,_,_,short,_,tail⟩:=unpaid
  have c:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by
    change ((D.W_F+1-5242875:ℕ):ℤ)=(D.W_F:ℤ)-5242874
    clear * - pole
    omega
  have gz:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) tp.tn
  have thin:=Graph47.thin_split6451 D t
  unfold middle6451 at lim
  unfold abTail48 at tail
  have q:=gapBill51 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i
     (Tloss47 D t) l gap (EuclideanDomain.gcd t (D.gj 0)).natDegree (off s).card
     (denominator (D.gj 2)).natDegree
     (Finset.univ.filter (fun j=>D.k j=1 ∧ (D.gj 1).eval (BinaryIRSProfile.domain j)≠0)).card
     (tags47 D).card h
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (by exact_mod_cast du) (by exact_mod_cast jG) (by exact_mod_cast gz) (by exact_mod_cast lm)
     (by clear * - lim;omega) (by clear * - lim;omega) (by rw [c];exact tail.le)
     (by clear * - c pole;omega)
     (by
       clear * - gz thin bad c
       unfold Graph47.Ledger.shade49 Graph47.Ledger.tCut50 at bad
       omega)
     (by exact_mod_cast gb) (by exact_mod_cast short)
     (by
       clear * - c gate pole gb
       unfold Pulse51 Pressure51 at gate
       norm_num at gate
       omega)
     (Int.natCast_nonneg _) (by clear * - split;omega)
     (by
       clear * - gz thin alt c split
       have fail:=mt (Graph47.Ledger.shade51_of D r t U i (320+l+Tloss47 D t) gap hits) alt
       unfold Graph47.Ledger.tCut50 at fail
       clear alt
       omega)
  obtain ⟨lo,hi,joint,ix,reserve,limit,time,price,q520,q521,_⟩:=q
  have funds:PoleFunds44 (cost D) r.natDegree t.natDegree i:=by
    clear * - lo hi joint ix
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩ <;> omega
  refine extra f fc ⟨lm,du,funds,?_,?_,?_⟩ ?_ ?_ ?_
  · clear * - reserve
    unfold poleDebit44 poleGain44
    omega
  · exact_mod_cast limit
  · clear * - time;omega
  · clear * - price gb;omega
  · clear * - q520;omega
  · clear * - q521;omega

theorem aledger49 (unpaid:AbInput47 s) (tp:TInput47 D t)
    (r U:K[X]) (i:ℕ) (du:U.natDegree≤r.natDegree)
    (jG:Tloss47 D t≤(EuclideanDomain.gcd t (D.gj 0)).natDegree)
    (extra:research44 s t r U i)
    (pole:(denominator (D.gj 2)).natDegree+4*t.natDegree+4*i+5242874≤D.W_F)
    (lim:12*(r.natDegree:ℤ)+3*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+
       max (11*(D.n3:ℤ)) (10*(D.n3:ℤ)+(off s).card)+(middle6451 D).card+
       5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤
       7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1)):
    Ledger51 D t r.natDegree U.natDegree i r U:=by
  obtain ⟨f,fc,_,_,short,_,tail⟩:=unpaid
  have c:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by
    change ((D.W_F+1-5242875:ℕ):ℤ)=(D.W_F:ℤ)-5242874
    clear * - pole
    omega
  have sh:1000*(cost D:ℤ)+1310*(2*(D.n0:ℤ)+D.n1)≤302400759+1195*(D.n3:ℤ):=by
    clear * - short
    omega
  obtain ⟨_,rm,few⟩:=limits6451 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i
    (HeightSlack47 D i) (Tloss47 D t)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    sh (by clear * - lim;omega)
  unfold abTail48 at tail
  refine ⟨by clear * - rm;omega,by clear * - rm;omega,by clear * - few;omega,?_,?_⟩
  · intro l gap lm bad _ _ _ _ _ _
    have en:=err_le D
    rw [err_eq] at en
    have gz:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) tp.tn
    have split1:=Graph47.thin_split6451 D t
    obtain ⟨mk,tl,ps,eff,blend⟩:=active6451 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree
      t.natDegree i (Tloss47 D t) l gap (EuclideanDomain.gcd t (D.gj 0)).natDegree
      (middle6451 D).card (nativeExceptional D)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by exact_mod_cast jG) (by exact_mod_cast gz) (by exact_mod_cast lm)
      (by clear * - lim;omega) sh (by clear * - tail pole c en;omega)
      (by
        clear * - gz split1 bad c
        unfold Graph47.Ledger.shade49 Graph47.Ledger.tCut50 at bad
        unfold middle6451
        omega)
    exact ⟨by intro B _ _ _ _ _;clear * - mk;omega,by clear * - tl c;omega,
      by intro _;clear * - tl ps c;omega,by clear * - mk eff c;omega,
      by clear * - mk blend c;omega⟩
  intro l gap lm win
  exact smallShade6451 extra f fc tp.tn du jG pole (by clear * - tail;omega) lim lm win
end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
