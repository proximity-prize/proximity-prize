import ProximityPrize.SubmissionBinaryLower.FlexHit60
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
include N in
theorem Bench.five60 [Infinite L] {I:Type} [Fintype I] [Nonempty I]
  {h f B:L[X][X]} {e g:ℕ} {P Q:I→ L[X]}
  {a p:I→ℕ} {x:L} (v:Bench h B e P Q a p x g)
  (he:e≤15)
  (pr:h.map (evalRingHom 0)≠0) (no:∀U V:L[X],V.eval 0≠0→U.eval 0=x*V.eval 0→
   X^5∣form h 4 U V→X^5∣form f 5 U V→False)
  {A₄ A₂ A₀ r:L[X]}
  (src:h=C A₄*X^4+C A₂*X^2+C A₀)
  (b0:X^2∣A₂) (h0:X^4∣h.eval (C x))
  (fd:f.natDegree≤5) (rk:X^(2*g)∣r)
  (y:I→ FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i))):
  scope60 h B e P Q a p g≤6:=by
 have tr:=makeTrial (w:=4) v.hd v.hit (slope4 src pr x)
 by_cases gh:1<g
 ·have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
   rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
  refine thick60 (v.repair (u:=0) (c:=0+1) (fun _=>pr) tr (fun _=>rfl) ?_)
    (by omega) v.room he (by norm_num) (.inr (.inl gh))
  intro _
  simp only[PatchFee,pow_zero,map_one,one_mul]
  exact thickFix N x P Q a v.hd.le fd v.bd v.room v.qn v.pq
   y ye slo recov (by omega) rk kh
 have bd:∀i,p i=1→a i≤4:=by
  intro i hit
  have h0:(P i).eval 0=x*(Q i).eval 0:=by
   by_contra bad
   simp only[v.hit i,if_neg bad] at hit
   contradiction
  have qe:(Q i).eval 0≠0:=by
   intro z
   rw[z,mul_zero] at h0
   exact (v.pq i).elim (fun u=>u h0) (fun u=>u z)
  by_contra! hi
  have hh:X^5∣form h 4 (P i) (Q i):=by
   rw[v.eq i] at hi
   apply dvd_trans (pow_dvd_pow _ (Nat.succ_le_of_lt hi))
   simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
  apply no _ _ qe h0 hh
  apply formPay (v.qn i) (ye i) fd
  rw[slo i]
  have yf:=(finiteHit (v.pq i) h0 (ye i)).1
  have paid:=valForm (h:=h) (k:=5) qe (v.qn i) (ye i) v.hd.le hh
  have pp:=paid.mul (regular12 N yf).1
  exact pp
 exact discount60 (v.repair (fun _=>pr) tr (fun _=>rfl) (by omega)) bd v.room he (by omega)
  (slopeFan54 N src b0 h0 pr fd v.hd.le v.pq ye slo v.hit)
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open Twin (unit60 extra60)
set_option maxHeartbeats 1800000
include NL in
theorem singleNet60 (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  {s:KerD45Syzygy D} (f:Twin s) (j:I) (hj:2≤ D.k j):
  t.excess60 (some (point j))≤
   tag60 t.tier.e*(if j∈tags47 D then (1:ℝ) else 0)+
   unit60 t.tier.e*(((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):ℝ)-
    11*(if 3≤ D.k j then 1 else 0))+
    37*(if 3≤ D.k j then 1 else 0):=by
  by_cases small:markFour51 D j∧(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)=1
  case neg =>
   have u:=t.single60 NL clear f j hj
   rw[extra60,if_neg small,add_zero] at u
   exact u
  obtain ⟨m,one⟩:=small
  have nonpeak:¬3≤ D.k j:=by
   intro bad
   have hh:=f.paid51 j 11
    ((pow_dvd_pow_of_dvd (loc_factor j (AbForce48.peaks D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ j,bad⟩)) _).trans (AbForce48.peaks_both f))
   omega
  letI:Nonempty (↥t.labels):=Finset.card_pos.mp (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
  let x:=some (point j)
  have b:=t.bench44 NL clear j hj
  obtain ⟨d,u,fac,pr⟩:=primitiveFactor b.hn
  have dz:d=0:=by
   by_contra nz
   have hh:=f.m4Triple j hj m ((dvd_pow_self _ nz).trans (tr_deg51 j fac 2))
   omega
  subst d
  rw[pow_zero,map_one,one_mul] at fac
  rw[←fac] at pr
  obtain ⟨rk,y,ye,sl,recov⟩:=t.frame.graph51 (point j) (f:=D.f0.map μ) NL t.eq
  obtain ⟨b0,h0⟩:=(tr_type51 (D:=D) (ix:=ix) j).mpr m
  have q:=b.five60 NL t.tier.high pr (noFive60 (ix:=ix) f j hj m one) (tr_src51 j)
    b0 h0 (natDegree_map_le.trans t.ct.fc) rk y ye sl recov
  rw[t.scope_eq60 j hj,one,if_neg nonpeak]
  refine q.trans ?_
  have nn:=tag60nn t.tier.high
  have cn:0≤tag60 t.tier.e*(if j∈tags47 D then (1:ℝ) else 0):=mul_nonneg nn (by split<;>norm_num)
  rw[Nat.cast_one,mul_zero,sub_zero,mul_one,mul_zero,add_zero]
  apply le_trans _ (le_add_of_nonneg_left cn)
  unfold unit60
  split<;>norm_num
