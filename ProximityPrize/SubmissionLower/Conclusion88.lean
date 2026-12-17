import ProximityPrize.SubmissionLower.Right99
import ProximityPrize.SubmissionLower.Spend88
import ProximityPrize.SubmissionLower.Quota88_120_51
import ProximityPrize.SubmissionLower.Fro97Grid
import ProximityPrize.SubmissionLower.Chord88

/-! The two-direction projection produces a single unconditional chart.
Only one escape order is needed to price all its irreducible factors. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
namespace Koala6979.Proof07
noncomputable section
open Finset
open K1 (K)
open K1_13 (Shape InBox Geom embed)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Subcase2b (GenJets)
open Koala6978.Jet4.Subcase2bCore
open Part41
open Part19 (Messages6979)
open scoped Classical BigOperators
local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

open Pass86
namespace Retained
variable {w:Word} {Γ:Finset K} {s:Scalar} {hm:Messages6979 w Γ s}
variable {D:Retained hm} {J:Columns} {W H:GenJets} {n:ℕ} {a:ℕ → GenJets}

open Part41.Slices88
open Solve12 (Budget88 rent88)

open Solve12.Tight Pivot87

def root95 : Tag := ⟨rootQ120_51,vQ120_51,by decide,by decide,packQ120_51⟩

structure Grid95 : Prop where
  fit : Fro95.Fits 7949408 root95.root
  curve : testCurve 399 3 (Fro97.sharp 7949408 Fro97.values) 269 8 34 = true
  escape : Certified 349 254 354
  pack : spend 254 254 root95 0 ⟨0,0,0⟩ ⟨0,0,0⟩=true

theorem Pressure.finish {cap:ℕ} (P:D.Pressure J cap) (ready:Grid95)
    (smooth:Fro95.Smooth D.data) : D.paid.card≤cap:=by
  have loss : Losses (ranks D.data J) 765:=
    losses_of_prime_cases D.data P.src.down P.src.box D.height P.src.cases (by decide)
  have chart:Chart85 D.data root95.root:=by
    by_contra hno
    refine test_badCurve (ranks_anti D.data J) ((ranks_zero D.data J).trans P.src.count)
      loss P.src.supply ?_ ready.curve
    intro k _
    rw [← Fro97.price k]
    exact Fro97.sharp_nochart smooth (right99 smooth) P.src.box P.src.count (by decide) ready.fit hno k
  have start:D.AllOpen88 J 254:=by
    constructor
    · intro f hf hp hw
      exact escape_large_factor D.data (box_volume GenericField) P.src.down P.src.box P.src.count
        ready.escape (fun i hi=>loss i (by omega)) P.src.supply hf hp hw
    · intro W hn hb q hq hd hw
      have small:=P.small W hn hb
      exact ⟨(small.1 q hq hd hw).trans (min_le_left _ _),small.2 q hq hd hw⟩
  exact P.success start chart (stop:=254) (g:=root95) ready.pack

end Retained
end
end Koala6979.Proof07
