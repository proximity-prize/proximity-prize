import ProximityPrize.SubmissionBinaryLower.MuSupport72
import ProximityPrize.SubmissionBinaryLower.MuPrice72
import ProximityPrize.SubmissionBinaryLower.PackOfFourthTVal47

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open B6407H16Total (exceptionalCount)
open B6407GateOrdinary (count same_counts)
open B6407MixedTotal (three)

private theorem affineMu72 (q:ℕ) (hq:q=1∨q=2) (t n m v E z:ℤ)
 (hn:0≤n) (hm:0≤m) (hv:0≤v) (he:0≤E) (hz:0≤z)
 (sh:1000*t+1280*(n+m)≤314511000+1210*v)
 (fee:1000000*t+2378381*n+1189100*m-1098466*v-78933*z<290550848011)
 (bonus:1000000*t+2434298*n+1217079*m-1122903*v-74742*z+31034*E<292299319637)
 (fail:¬ MuRoom72 t (n+m) v z):
 MuPrice72.AffinePassH41 q t n m v E z:=by
 unfold MuRoom72 at fail
 push Not at fail
 obtain ⟨e,c,h,cn,cz,large,joint,overshoot⟩:=fail
 apply MuPrice72.cross_pass q hq t n m v E z hn hm hv he hz
 ·unfold MuPrice72.affineWeight
  linarith only[hn,hm,fee,bonus,cn,cz,large,joint,overshoot]
 ·unfold MuPrice72.affineWeight
  linarith only[hn,hm,fee,bonus,cn,cz,large,joint,overshoot]
 ·linarith only[hn,hm,he,hv,sh,cz,large,joint,overshoot]

theorem muNative72 (hq:q=1∨q=2) (win:ResidualWindow g) (hs:10000000000000000≤S.card)
 (native:∀z∈S,Nonempty (NativeAt g z (P z) (Az z)))
 (gap:∀z∈S,B6401FactorBound.G_val g.WF g.k (Az z)<79201)
 (stable:∃nn:ℕ,∀z∈S,∀d:NativeAt g z (P z) (Az z),(denominator (d.D.gj 2)).natDegree=nn)
 (no:¬ FamilyPayment u₀ u₁ q S P Az (5929000000000000000*q))
 {z:K} (hz:z∈S) (d:NativeAt g z (P z) (Az z))
 (a:∀i,d.D.k i≤3) (σ:KerD45Syzygy d.D) (ab:AbInput47 σ):MuSafe72 d.D:=by
 obtain ⟨den,Xs,red,size,stays⟩:=stable_denominator_small g win.weightCap
  (win.height.trans_lt (by omega:42*q<106*q))
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (by
  have:=Finset.le_card_sdiff Xs S
  omega:0<(S \ Xs).card)
 obtain ⟨ys,yn⟩:=Finset.mem_sdiff.mp hy
 obtain ⟨d'⟩:=native y ys
 obtain ⟨nn,fixed⟩:=stable
 have zd: (denominator (d.D.gj 2)).natDegree=den.natDegree:=
  (fixed z hz d).trans ((fixed y ys d').symm.trans (stays y yn _ _ d'))
 have vc:=ab.bound.2.2.1
 have hc:∀i,g.k i≤3:=by rw[←d.orders];exact a
 obtain ⟨h0,h1,_,h3⟩:=same_counts d hc
 have low:=d.D.hWF_lo
 have c:(cost d.D:ℤ)=(d.D.W_F:ℤ)-5242874:=by unfold cost wY;norm_num[wY] at low;omega
 obtain ⟨w,_,bad,_⟩:=ab
 have sh:=w.cap.short
 rw[loc_deg,low_card,c] at sh
 have fee:1000000*((d.D.W_F:ℤ)-5242874)+2378381*(d.D.n0:ℤ)+1189100*(d.D.n1:ℤ)-
     1098466*(d.D.n3:ℤ)-78933*((denominator (d.D.gj 2)).natDegree:ℤ)<290550848011:=by
  apply lt_of_not_ge
  intro o
  apply bad
  unfold CrossObjective6430
  iterate 10 right
  right;left;exact o
 have bonus:1000000*((d.D.W_F:ℤ)-5242874)+2434298*(d.D.n0:ℤ)+1217079*(d.D.n1:ℤ)-
   1122903*(d.D.n3:ℤ)-74742*((denominator (d.D.gj 2)).natDegree:ℤ)+
   31034*(B6407H16Total.nativeExceptional d.D:ℤ)<292299319637:=by
  apply lt_of_not_ge
  intro o
  apply bad
  unfold CrossObjective6430
  iterate 9 right
  left;right;left;exact o
 unfold MuSafe72
 by_contra fail
 rw[c] at fail
 rw[← B6407H16Total.exceptional_eq_native d] at bonus
 simp only[d.weight,h0,h1,h3,zd,Nat.cast_add] at sh fee bonus fail vc
 have paid:=affineMu72 q hq _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) sh fee bonus fail
 have ct:(three g).card=count g.k 3:=rfl
 obtain ⟨E',n,parts,budget,sub,cov,tickets,tot⟩:=
   MuPrice72.payment_of_affine_H41 hq g win hc win.weightCap (by omega) den red S P Az native gap paid
 exact no ⟨E',n,parts,budget,sub,cov,tickets,tot.trans (by omega)⟩

end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
