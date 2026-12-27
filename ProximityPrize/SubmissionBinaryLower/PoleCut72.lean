import ProximityPrize.SubmissionBinaryLower.FourthNatSites48

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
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
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000

local notation "ext" => extend (algebraMap K L₀)
theorem t_support72 (t:K[X]):
 terminalSupport (ext (planeMap t))=(t.map ι₀).roots.toFinset:=by
 unfold terminalSupport
 rw[show planeMap t=algebraMap K[X] RatK t from rfl,extend_algebraMap,AlgEquiv.commutes,
  RatFunc.num_algebraMap,RatFunc.denom_algebraMap]
 simp

theorem t_repeat72 (t:K[X]):
 0≤(t.natDegree:ℚ)-(terminalSupport (ext (planeMap t))).card:=by
 rw[t_support72,sub_nonneg]
 have h:=((t.map ι₀).roots.toFinset_card_le.trans (card_roots' _))
 rw[natDegree_map] at h
 exact_mod_cast h

theorem repeat_bound72 {t:K[X]} (ct:ChartNative47 D) (tp:TInput47 D t):
 (EuclideanDomain.gcd t (D.gj 0)).natDegree ≤ (terminalSupport (ext (planeMap t))).card:=by
 rw[t_support72]
 let g:=EuclideanDomain.gcd t (D.gj 0)
 have gt:g∣t:=EuclideanDomain.gcd_dvd_left _ _
 have gc:g∣D.gj 0:=EuclideanDomain.gcd_dvd_right _ _
 have sep:g.Separable:=by
  apply (zcop _ _).mpr
  intro x
  by_cases gx:zmap x g=0
  ·right
   obtain ⟨m2,m1,A,B,a,b,_⟩:=tp.charges
   have tx:=van_dvd gx gt
   have av:t^4∣D.gj 2:=⟨A,a⟩
   have bv:t^2∣D.gj 1:=⟨B,b⟩
   have zap {r:K[X]} {k:ℕ} (h:0<k) (v:t^k∣r):zmap x r=0:=van_dvd tx ((dvd_pow_self _ h.ne').trans v)
   have nz:=primitive_at ct x (zap (by decide) av) (zap (by decide) bv) (van_dvd gx gc)
    (zap (by decide) (derivative_flat_dvd _ _ 2 av)) (zap (by decide) (derivative_flat_dvd _ _ 1 bv))
    (van_dvd tx m1) (zap (by decide) m2)
   obtain ⟨c,hc⟩:=gc
   intro hd
   apply nz
   rw[hc,derivative_mul,map_add,map_mul,map_mul,hd,gx,zero_mul,zero_mul,add_zero]
  ·exact .inl gx
 have sz:(g.map ι₀).roots.toFinset.card=g.natDegree:=by
  rw[Multiset.toFinset_card_of_nodup (nodup_roots sep.map),←(IsAlgClosed.splits _).natDegree_eq_card_roots,
   natDegree_map]
 refine sz.symm.le.trans (Finset.card_le_card ?_)
 intro x hx
 have hx':zmap x g=0:=(mem_roots (Polynomial.map_ne_zero (ne_zero_of_dvd_ne_zero tp.tn gt))).mp
   (Multiset.mem_toFinset.mp hx)
 exact Multiset.mem_toFinset.mpr ((mem_roots (Polynomial.map_ne_zero tp.tn)).mpr (van_dvd hx' gt))
end
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
