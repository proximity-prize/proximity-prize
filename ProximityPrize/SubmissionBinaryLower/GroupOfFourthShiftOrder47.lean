import ProximityPrize.SubmissionBinaryLower.GroupOfFourthWr47
import ProximityPrize.SubmissionBinaryLower.FourthForm47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthVWidth47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthVDeg47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMatrixJets47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTwinEndLoc47

-- Source unit FourthGuard47.lean
section UnitOfFourthGuard47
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

variable {D : KerD45Data}



attribute [local irreducible] Ndom
namespace Twin
variable {S : KerD45Syzygy D} (f : Twin S)

noncomputable def core47 {F : Type*} [Field F] (a : F[X]) := EuclideanDomain.gcd a a.derivative

theorem deggcd47 {F : Type*} [Field F] [CharP F 2] (a : F[X]) (an : a≠0) :
    (denominator a).natDegree+(core47 a).natDegree=a.natDegree := by
  have gd : core47 a∣a := EuclideanDomain.gcd_dvd_left a a.derivative
  have g : core47 a≠0 := by intro h; rw [h] at gd;exact an (zero_dvd_iff.mp gd)
  have dn := (denominator_nonzero_and_relation _ an).1
  have eq : core47 a*denominator a=a := EuclideanDomain.mul_div_cancel' g gd
  rw [←natDegree_mul dn g,mul_comm,eq]

include f in
theorem guard47 (unpaid : ¬ FourthRow47 D) :
    279586 ≤ (denominator (D.gj 2)).natDegree ∧
    (core47 (D.gj 2)).natDegree≤20009 ∧ f.E.natDegree≤12113 ∧
    (loc (low D)).natDegree≤9094 ∧ D.n3≤4038 ∧ cost D≤305940 ∧ 289202≤ cost D ∧
    (core47 (D.gj 2)).natDegree+2*f.E.natDegree≤25933 ∧
    2*(core47 (D.gj 2)).natDegree+f.E.natDegree+4*(loc (low D)).natDegree≤40473 := by
  have g := deggcd47 _ D.g2_ne_zero
  have a := (degABC D).1
  have sh := f.cap.short
  have ec := f.cap.high
  have sx := f.cap.syz
  have sl := f.slack
  have card : (loc (low D)).natDegree=D.n0+D.n1 := by rw [loc_deg,low_card]
  have c : (cost D:ℤ)=(D.W_F:ℤ)-5242874 := by
    have low := D.hWF_lo
    change 5242875≤ D.W_F+1 at low
    change ((D.W_F+1-5242875:ℕ):ℤ)=(D.W_F:ℤ)-5242874
    omega
  unfold FourthRow47 at unpaid
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
end Twin

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthGuard47

-- Source unit FourthBands47.lean
section UnitOfFourthBands47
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

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

namespace Family47
variable {S : Finset K} {q : ℕ}

structure Bands (f:Family47 S q) (cap den mid:ℕ) where
  r : f.Rich
  ad : ∀z∈S,(f.a z).natDegree+r.l.natDegree≤ cap
  bd : ∀z∈S,(f.b z).natDegree≤ cap
  cd : ∀z∈S,(f.c z).natDegree+r.l.natDegree≤4194300+cap
  wd : ∀z∈S,den≤(denominator (f.a z)).natDegree
  md : ∀z∈S,mid≤(f.b z).natDegree
  ld : cap=305940 → r.l.natDegree≤9094

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthBands47

-- Source unit FourthVCP47.lean
section UnitOfFourthVCP47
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

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 850000
namespace Family47
open V47
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
namespace Duo47
variable (a : Duo47 f)

theorem ht_point (p : Vec) {J : Finset K} (hq : q=1∨q=2) (hs : 4≤ J.card)
    (b:Bool) : ∃z∈J,ht p ≤ (atx p (if b then (zc47 q z)^2 else zc47 q z)).natDegree := by
  by_contra! e
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0< J.card)
  have := e z hz
  have maxd : ht p ≤ ht p-1 := by
    cases b
    · exact linearDeg p hq hs fun z hz => by have y:=e z hz;simp at y;omega
    have d (z:K) (hz:z∈J) :
      (cubic47 (zc47 q z) (p false) 0 (p true) 0).natDegree ≤ ht p-1 := by
      have l : (atx p (zc47 q z ^ 2)).natDegree < ht p := e z hz
      simpa [cubic47,atx] using (show (atx p (zc47 q z ^ 2)).natDegree ≤ ht p-1 by omega)
    obtain ⟨u,_,v,_⟩ := cubic47_deg hq hs d
    exact max_le u v
  omega

variable {k den mid:ℕ} (p : f.Bands k den mid)
theorem c_price (hq : q=1∨q=2) (hs : 100000000≤ S.card) :
    ∀ i j,(a.M i j).natDegree ≤ 4194300+k-p.r.l.natDegree := by
  have := a.t.card
  have c (z:K) (hz:z∈a.t.I₀) :
      (cubic47 (zc47 q z) a.t.c₀ a.t.c₁ a.t.c₂ a.t.c₃).natDegree≤4194300+k-p.r.l.natDegree := by
    obtain ⟨u,ha,_,hc⟩ := a.factored z hz
    have cd := p.cd z (a.t.sub hz)
    have an := f.an z (a.t.sub hz)
    rw [ha] at an
    rw [hc] at cd
    by_cases zero : cubic47 (zc47 q z) a.t.c₀ a.t.c₁ a.t.c₂ a.t.c₃=0
    · rw [zero,natDegree_zero];omega
    rw [natDegree_mul (left_ne_zero_of_mul (left_ne_zero_of_mul an)) zero] at cd
    omega
  obtain ⟨d,v,y,z⟩ := cubic47_deg hq (by omega : 4≤ a.t.I₀.card) c
  rintro (_|_) (_|_)
  · exact d
  · exact v
  · exact y
  · exact z
end Duo47
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthVCP47

-- Source unit FourthVAB47.lean
section UnitOfFourthVAB47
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

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 850000
namespace Family47
open V47
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
namespace Duo47
variable (a : Duo47 f)

variable {k den mid:ℕ} (p : f.Bands k den mid)
theorem den_le : (denominator a.e).natDegree ≤ a.e.natDegree := by
  simpa using (denom_add a.en (one_ne_zero : (1:K[X])≠0)
    (one_ne_zero : (1:K[X])≠0) derivative_one).1

theorem atx_deg (r : Vec) {x:K[X]} (deg : x.natDegree=0) :
    (atx r x).natDegree≤ ht r := by
  apply (natDegree_add_le _ _).trans
  apply max_le (at_le _ _)
  apply natDegree_mul_le.trans
  rw [deg,zero_add];exact at_le _ _

theorem pp_cost (flat : ∀i,(a.p i).derivative=0)
    (hq:q=1∨q=2) (hs:100000000≤ S.card) :
    a.e.natDegree+ht a.p+p.r.l.natDegree≤ k ∧ den+ht a.p+p.r.l.natDegree≤ k ∧
    den+a.e.natDegree+ht a.p+p.r.l.natDegree≤ k+(denominator a.e).natDegree ∧
    mid+a.e.natDegree+ht a.p+p.r.l.natDegree≤ k+a.g.natDegree+ht a.d := by
  have := a.t.card
  obtain ⟨z,hz,hp⟩ := ht_point a.p hq (by omega : 4≤ a.t.I₀.card) false
  change ht a.p ≤ (atx a.p (zc47 q z)).natDegree at hp
  obtain ⟨h,ha,hb,_⟩ := a.factored z hz
  have an := f.an z (a.t.sub hz)
  have ad := p.ad z (a.t.sub hz)
  have wd := p.wd z (a.t.sub hz)
  have md := p.md z (a.t.sub hz)
  rw [ha] at an ad wd
  have dp : (atx a.p (zc47 q z)).derivative=0 := by
    rw [atx,derivative_add,derivative_mul,derivative_of_natDegree_zero (zc47_deg q z),flat,flat]
    ring
  have hn := left_ne_zero_of_mul (left_ne_zero_of_mul an)
  have pn := right_ne_zero_of_mul an
  obtain ⟨m,r⟩ := denom_add a.en hn pn dp
  rw [natDegree_mul (mul_ne_zero hn a.en) pn, natDegree_mul hn a.en] at ad m
  rw [hb] at md
  have dd := atx_deg a.d (show ((zc47 q z)^2).natDegree=0 by rw [natDegree_pow,zc47_deg])
  have ub := md.trans natDegree_mul_le
  rw [natDegree_mul hn a.gn] at ub
  omega

include p in
theorem dd_cost (flat : ∀i,(a.p i).derivative=0)
    (hq:q=1∨q=2) (hs:100000000≤ S.card) (pos:0< mid) :
    a.g.natDegree+ht a.d≤ k ∧ den+a.g.natDegree+ht a.d≤ k+(denominator a.e).natDegree := by
  have := a.t.card
  obtain ⟨z,hz,hp⟩ := ht_point a.d hq (by omega : 4≤ a.t.I₀.card) true
  change ht a.d ≤ (atx a.d ((zc47 q z)^2)).natDegree at hp
  obtain ⟨h,ha,hb,_⟩ := a.factored z hz
  have an := f.an z (a.t.sub hz)
  have bd := p.bd z (a.t.sub hz)
  have wd := p.wd z (a.t.sub hz)
  have md := p.md z (a.t.sub hz)
  have bn : f.b z≠0 := by intro n;rw [n,natDegree_zero] at md;omega
  rw [ha] at an wd
  rw [hb] at bn bd
  have dp : (atx a.p (zc47 q z)).derivative=0 := by
    rw [atx,derivative_add,derivative_mul,derivative_of_natDegree_zero (zc47_deg q z),flat,flat]
    ring
  have hn := left_ne_zero_of_mul (left_ne_zero_of_mul an)
  have pn := right_ne_zero_of_mul an
  have := (denom_add a.en hn pn dp).2
  rw [natDegree_mul (mul_ne_zero hn a.gn) (right_ne_zero_of_mul bn),natDegree_mul hn a.gn] at bd
  omega
end Duo47
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthVAB47

-- Source unit FourthBandValues47.lean
section UnitOfFourthBandValues47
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

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

theorem band_values47 (k den mid e g p d c l h r x w a t : ℕ)
    (pick : (k≤305940 ∧ 279586≤ den ∧ 19*k≤5*den+4294390 ∧ (mid=190000 ∨ 26*k+2*l≤4*mid+3*den+6284100) ∧ l≤9150) ∨ (k=308000 ∧ den=273000 ∧ mid=273000 ∧ l≤9150))
    (hl : h+l=2097152) (ad : e+p+l≤ k) (bd : g+d≤ k) (cd : c+l≤4194300+k)
    (ps : den+p+l≤ k) (wide : den+e+p+l≤ k+t) (wide2 : den+g+d≤ k+t)
    (ub : t ≤ e) (md : mid+e+p+l≤ k+g+d) (rd : r+h+d≤ c+p ∨ r=0)
    (xd : x≤2*p+d) (aa : a+h≤ max (2*g+2*p+c) (e+p+2*r) ∨ a=0)
    (ww : w+3*h+3*p≤ max (max (6*g+2*x+c) (e+p+2*a)) (h+4*g+d+x+a)) :
    2*e+x+l+3*w<4*g ∧ e+x+l+w<2*t := by
  rcases pick with ⟨hk,hd,hd2,hm,ll⟩|⟨rfl,rfl,rfl,ll⟩ <;> lia

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthBandValues47

-- Source unit FourthVFinish47.lean
section UnitOfFourthVFinish47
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

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 850000
namespace Family47
open V47
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
namespace Duo47
variable (a : Duo47 f)

namespace Project
variable {a} {l : a.Link} (b : a.Project l)
variable {k den mid:ℕ} (p : f.Bands k den mid)
theorem price_end (hq : q=1∨q=2) (hs : 100000000≤ S.card)
    (pick : (k≤305940 ∧ 279586≤ den ∧ 19*k≤5*den+4294390 ∧ (mid=190000 ∨ 26*k+2*p.r.l.natDegree≤4*mid+3*den+6284100)) ∨ (k=308000 ∧ den=273000 ∧ mid=273000))
    (flat : ∀ i,(a.p i).derivative=0)
    {w:K[X]} (e : ∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w) (wn : w≠0) :
    2*a.e.natDegree+a.χ.natDegree+p.r.l.natDegree+3*w.natDegree<4*a.g.natDegree ∧
    a.e.natDegree+a.χ.natDegree+p.r.l.natDegree+w.natDegree<2*(denominator a.e).natDegree := by
  have hc := a.c_price p hq hs
  obtain ⟨ad,ps,wide,md⟩ := a.pp_cost p flat hq hs
  obtain ⟨bd,wide2⟩ := a.dd_cost p flat hq hs (by omega)
  have hl := congrArg natDegree p.r.hl
  have l0 : p.r.l≠0 := right_ne_zero_of_mul
    (show f.H*p.r.l≠0 by rw [p.r.hl];exact ndomN)
  rw [natDegree_mul f.hn l0,locator_degree] at hl
  have ht := p.r.ld
  have low := p.ld
  exact band_values47 k den mid _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hl
    ad bd (by omega) ps wide wide2 a.den_le md (costL (l:=l) hc) a.χd
    (b.costA hc) (b.costW hc e wn)
end Project
variable {k den mid:ℕ} (p : f.Bands k den mid)
include a p in
theorem impossible (hq : q=1∨q=2) (hs : 100000000≤ S.card) (wide : f.Wider)
    (pick : (k≤305940 ∧ 279586≤ den ∧ 19*k≤5*den+4294390 ∧ (mid=190000 ∨ 26*k+2*p.r.l.natDegree≤4*mid+3*den+6284100)) ∨ (k=308000 ∧ den=273000 ∧ mid=273000)) : False := by
  obtain ⟨l⟩ := a.link
  by_cases flat : (a.p false*a.p true).derivative=0
  · have fl := a.flat_of flat
    obtain ⟨b⟩ := l.project
    obtain ⟨w,e⟩ := b.weave
    have s := b.sqA (a.psmall fl wide hq hs)
    have wn := b.nonzero hs e s
    obtain ⟨cap,wd⟩ := b.price_end p hq hs pick fl e wn
    obtain ⟨κ,kd,mh⟩ := locator_operator_coefficient
    obtain ⟨y,dv⟩ := b.fourth_div fl e s p.r.l p.r.hl
    exact rank3_value47 f.H p.r.l a.g a.e w a.χ y κ p.r.hl a.gn a.en wn a.χn
       kd mh cap wd dv (b.sharedC e wn) (b.shared e wn) (b.odd e s wn)
  · obtain ⟨b⟩ := l.tangent flat
    exact b.impossible hs
end Duo47
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthVFinish47

-- Source unit FourthVRestrict47.lean
section UnitOfFourthVRestrict47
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

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 960000
namespace Family47
open V47
variable {S : Finset K} {q : ℕ} (f : Family47 S q)
private theorem nontrivial {R T U V:K[X]} (hq:q=1∨q=2) (hs : 4≤ S.card)
    (nz : U≠0∨V≠0∨R≠0∨T≠0)
    (rel:∀z∈S,f.a z*bx47 (zc47 q z) U 0 V=f.b z*ax47 (zc47 q z) R T) :
    R≠0∨T≠0 := by
  by_contra! h
  have j (z:K) (hz:z∈S) :
      0 ∣ cubic47 (zc47 q z) U 0 V 0 := by
    have e := rel z hz
    rw [ax47,h.1,h.2,mul_zero,add_zero,mul_zero] at e
    simpa [cubic47,bx47] using (mul_eq_zero.mp e).resolve_left (f.an z hz)
  obtain ⟨a,_,b,_⟩ := cubic47_dvd hq hs j
  simp at a b
  simp [a,b,h.1,h.2] at nz

private theorem lin_slope {R T U V:K[X]} (hq:q=1∨q=2) (hs : 4≤ S.card)
    (nz : U≠0∨V≠0∨R≠0∨T≠0) (e : rs47 R T U 0 V=0)
    (rel:∀z∈S,f.a z*bx47 (zc47 q z) U 0 V=f.b z*ax47 (zc47 q z) R T) :
    ∃A B D:K[X],D≠0 ∧ ∀z∈S,ax47 (zc47 q z) R T≠0 →
       f.a z*(A+zc47 q z*B)=f.b z*D := by
  have hn := f.nontrivial hq hs nz rel
  unfold rs47 at e
  rw [mul_zero,sub_zero] at e
  by_cases n : T=0
  · have nr := hn.resolve_right (not_not.mpr n)
    have v : V=0 := by
      rw [n,zero_pow (by decide : (2:ℕ)≠0),zero_mul,zero_add] at e
      exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ nr)
    exact ⟨U,0,R,nr,fun z hz _ => by simpa [v,n,bx47,ax47] using rel z hz⟩
  refine ⟨R*V,T*V,T^2,pow_ne_zero _ n,?_⟩
  intro z hz h
  have t := rel z hz
  apply mul_left_cancel₀ h
  have d : R^2*V=T^2*U := by
    linear_combination e - T^2*U*CharTwo.two_eq_zero (R:=K[X])
  unfold ax47 bx47 at *
  linear_combination T^2*t + f.a z*d + f.a z*R*zc47 q z*T*V*CharTwo.two_eq_zero (R:=K[X])

private theorem ax_lost {R T:K[X]} (hq:q=1∨q=2) (n:R≠0∨T≠0) :
    (S.filter fun z => ax47 (zc47 q z) R T=0).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra ne
  have d : (zc47 q x-zc47 q y)*T=0 := by
    have e := (Finset.mem_filter.mp hx).2
    have h := (Finset.mem_filter.mp hy).2
    unfold ax47 at e h
    linear_combination e-h
  have tz := (mul_eq_zero.mp d).resolve_left (zc47_unit hq ne).ne_zero
  have r := (Finset.mem_filter.mp hx).2
  rw [ax47,tz,mul_zero,add_zero] at r
  simp [tz,r] at n

theorem to_linear (hq:q=1∨q=2) (hs : 100000001≤ S.card) (dep:f.Dependent) :
    Nonempty (f.Duo47) ∨ ∃ U:Finset K,∃sub:U⊆S,100000000≤ U.card ∧ (f.restrict sub).Linear := by
  obtain ⟨U,V,R,T,nz,rel⟩ := dep
  have r (z:K) (hz:z∈S) :
      f.a z*bx47 (zc47 q z) U 0 V=f.b z*ax47 (zc47 q z) R T := by
    unfold bx47 ax47 zc47
    rw [mul_zero,add_zero,← pow_mul]
    exact rel z hz
  have n := f.nontrivial hq (by omega) nz r
  by_cases e : rs47 R T U 0 V=0
  · right
    obtain ⟨u,v,d,dn,s⟩ := f.lin_slope hq (by omega) nz e r
    let J := S.filter fun z => ¬ax47 (zc47 q z) R T=0
    have sub : J⊆S := Finset.filter_subset _ _
    have c := Finset.card_filter_add_card_filter_not (s:=S) (fun z => ax47 (zc47 q z) R T=0)
    have small := ax_lost (S:=S) hq n
    refine ⟨J,sub,?_,u,v,d,dn,?_⟩
    · unfold J;omega
    intro z hz
    exact s z (sub hz) (Finset.mem_filter.mp hz).2
  left
  have ac (z:K) (hz:z∈S) : ax47 (zc47 q z) R T ≠ 0 := by
    intro eq
    have h := r z hz
    rw [eq,mul_zero] at h
    have t := (mul_eq_zero.mp h).resolve_left (f.an z hz)
    exact e (by rw [rs47_ideal (zc47 q z),t,eq,mul_zero,zero_mul,add_zero])
  have pair : Pair47 f False R T U 0 V := ⟨ac,r,False.elim,fun _=>⟨rfl,e⟩⟩
  obtain ⟨t⟩ := pair.pack hq (by omega)
  exact t.duo hq (by omega)
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthVRestrict47

-- Source unit FourthShiftWr47.lean
section UnitOfFourthShiftWr47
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

variable {D : KerD45Data}



attribute [local irreducible] Ndom
namespace Twin
variable {S : KerD45Syzygy D} (f : Twin S)

noncomputable def rp := (f.r+f.q*D.P^2)*loc (low D)
noncomputable def pp := f.p+f.q*D.P
noncomputable def rem (S : KerD45Syzygy D) := loc (low D)*loc (off S)*loc (misses47 S)

theorem mre : Ndom=loc (fits47 S)*rem S := by
  rw [loc_split S,loc_partition47];unfold rem;ring

theorem rp_two :
    f.rp^2=(Ndom*f.m*(D.f1.eval D.P)).derivative := by
  rw [rp,←f.mm,show D.gj 1*loc (low D)^2*D.f1.eval D.P=
      D.gj 1*D.f1.eval D.P*loc (low D)^2 by ring,derivative_mul,derivative_square,
      mul_zero,add_zero,mul_pow,add_pow_char _ _ 2,mul_pow,f.r2,f.q2,fp_eq]
  have z : D.gj 1*(D.gj 2*D.P^4 +D.gj 1*D.P^2+D.gj 0) =
      D.gj 1*D.gj 0+D.gj 2*D.gj 1*D.P^4+(D.gj 1*D.P)^2 := by ring
  rw [z,map_add,derivative_square,add_zero,map_add,
      derivative_mul (f:=D.gj 2*D.gj 1) (g:=D.P^4),derivative_fourth];ring

theorem pp_two : f.pp^2=(D.gj 2*(D.f1.eval D.P)).derivative := by
  rw [pp,add_pow_char _ _ 2,mul_pow,f.p2,f.q2,fp_eq]
  have z : D.gj 2*(D.gj 2*D.P^4+D.gj 1*D.P^2+D.gj 0) =
      D.gj 2*D.gj 0+D.gj 2*D.gj 1*D.P^2+(D.gj 2*D.P^2)^2 := by ring
  rw [z,map_add,derivative_square,add_zero,map_add,
      derivative_mul (f:=D.gj 2*D.gj 1) (g:=D.P^2),derivative_square];ring

theorem tensor (u : Shift S) :
    ∃ r0 p0 : K[X], f.rp=loc (fits47 S)^2*r0 ∧ f.pp=loc (fits47 S)*p0 ∧
    r0^2=(rem S*f.m*u.T0).derivative ∧ p0^2=(D.gj 2*loc (fits47 S)*u.T0).derivative := by
  let A0 := loc (fits47 S)
  have an : A0≠0 := loc_nonzero _
  have ea : f.rp^2=(A0^2)^2*(rem S*f.m*u.T0).derivative := by
    rw [f.rp_two,mre (S:=S),u.tf,show A0*rem S*f.m*(A0^3*u.T0)=(A0^2)^2*(rem S*f.m*u.T0) by ring,
      derivative_mul,derivative_square,zero_mul,zero_add]
  have eb : f.pp^2=A0^2*(D.gj 2*A0*u.T0).derivative := by
    rw [f.pp_two,u.tf,show D.gj 2*(A0^3*u.T0)=A0^2*(D.gj 2*A0*u.T0) by ring,
      derivative_mul,derivative_square,zero_mul,zero_add]
  have dr : A0^2∣f.rp := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp ⟨_,ea⟩
  have dp : A0∣f.pp := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp ⟨_,eb⟩
  obtain ⟨r0,hr⟩ := dr
  obtain ⟨p0,hp⟩ := dp
  rw [hr,mul_pow] at ea
  rw [hp,mul_pow] at eb
  exact ⟨r0,p0,hr,hp,mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero 2 an)) ea,
    mul_left_cancel₀ (pow_ne_zero _ an) eb⟩

theorem shiftedQ (r0 p0 : K[X]) (hr : f.rp=loc (fits47 S)^2*r0)
    (hp : f.pp=loc (fits47 S)*p0) :
    (loc (low D)*p0)^2+f.Q*r0=(delta S)*(loc (low D)*loc (misses47 S)*loc (off S)^2)^2*f.C0 := by
  have eq : (loc (low D)*f.pp)^2+f.Q*f.rp =
      loc (low D)^2*(delta S*loc (highPlaneSites S)^2*loc (off S)^4*f.C0) := by
    rw [pp,Q,rp,←f.ck,mul_pow,add_pow_char _ _ 2]
    linear_combination loc (low D)^2*f.q^2*D.P^2*CharTwo.two_eq_zero (R:=K[X])
  rw [hr,hp,loc_partition47] at eq
  apply mul_left_cancel₀ (pow_ne_zero 2 (loc_nonzero (fits47 S)))
  linear_combination eq

theorem shiftedA (u : Shift S) (r0 : K[X]) (hr : f.rp=loc (fits47 S)^2*r0) :
    r0*(delta S)^2+f.Q*u.L0^2=f.Δ*loc (low D)*loc (misses47 S)^2*loc (off S)*f.Z0 := by
  have eq : f.rp*(delta S)^2+f.Q*S.UP^2 =
      loc (low D)*(f.Δ*loc (highPlaneSites S)^2*loc (off S)*f.Z0) := by
    rw [rp,Q,←f.za,show S.UP=delta S*D.P+S.R from rfl,add_pow_char _ _ 2]
    linear_combination loc (low D)*f.q*D.P^2*(delta S)^2*CharTwo.two_eq_zero (R:=K[X])
  rw [hr,u.lu,loc_partition47] at eq
  apply mul_left_cancel₀ (pow_ne_zero 2 (loc_nonzero (fits47 S)))
  linear_combination eq
end Twin

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftWr47

-- Source unit FourthShiftFlat47.lean
section UnitOfFourthShiftFlat47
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

variable {D : KerD45Data}



attribute [local irreducible] Ndom
namespace Twin
variable {S : KerD45Syzygy D} (f : Twin S)

theorem sq_inj47 {a b : K[X]} (h : a^2=b^2) : a=b := by
  have z : (a+b)^2=0 := by rw [add_pow_char _ _ 2,h,CharTwo.add_self_eq_zero]
  exact (eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp z)).trans (CharTwo.neg_eq _)

structure Cool (f : Twin S) where
  α : K[X]
  β : K[X]
  c : K[X]
  n : K[X]
  an : α≠0
  bn : β≠0
  cn : c≠0
  nn : n≠0
  hh : f.H=α^2
  jj : f.J=β^2
  cc : f.C0=c^2
  m2 : n^2=f.m*f.E
  qh : f.Q*f.E=n*α^2
  gj : f.g*f.E=n*β^2

theorem cool (flat : f.C0.derivative=0) : Nonempty (Cool f) := by
  obtain ⟨α,ha⟩ := (derivative_eq_zero_iff_sq _).mp f.Hflat
  obtain ⟨β,hb⟩ := (derivative_eq_zero_iff_sq _).mp f.jd
  obtain ⟨c,hc⟩ := (derivative_eq_zero_iff_sq _).mp flat
  obtain ⟨n,hn⟩ := (derivative_eq_zero_iff_sq _).mp (f.mflat flat)
  have a : α≠0 := by intro z;apply f.Hn;rw [ha,z,zero_pow (by decide : 2≠0)]
  have b : β≠0 := by intro z;apply f.Jn;rw [hb,z,zero_pow (by decide : 2≠0)]
  have d : c≠0 := by intro z;apply f.cn;rw [hc,z,zero_pow (by decide : 2≠0)]
  have n0 : n≠0 := by intro z;apply mul_ne_zero f.m0 f.en;rw [hn,z,zero_pow (by decide : 2≠0)]
  refine ⟨⟨α,β,c,n,a,b,d,n0,ha,hb,hc,hn.symm,?_,?_⟩⟩
  · rw [←ha]
    apply sq_inj47
    rw [mul_pow,mul_pow,←hn]
    linear_combination -f.E*f.mH flat
  · rw [←hb]
    apply sq_inj47
    rw [mul_pow,mul_pow,←hn]
    linear_combination -f.E*f.mJ flat

namespace Cool
variable {f : Twin S} (p : Cool f)
include p

theorem product (r0 p0 : K[X]) (hr : f.rp=loc (fits47 S)^2*r0)
    (hp : f.pp=loc (fits47 S)*p0) :
    ∃ Y0 : K[X], f.Q*r0=Y0^2 := by
  let V := loc (low D)*loc (misses47 S)*loc (off S)^2
  let B0 := f.Δ*V*p.c
  have e := f.shiftedQ r0 p0 hr hp
  have s : delta S*V^2*f.C0=B0^2 := by unfold B0;rw [p.cc,←f.dd];ring
  rw [s] at e
  refine ⟨B0+loc (low D)*p0,?_⟩
  rw [add_pow_char _ _ 2,←e,add_comm ((loc (low D)*p0)^2),add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem root4 (u : Shift S) (r0 p0 : K[X]) (hr : f.rp=loc (fits47 S)^2*r0)
    (hp : f.pp=loc (fits47 S)*p0) (rs : r0^2=(rem S*f.m*u.T0).derivative) :
    ∃ r : K[X], r0*f.E=p.n*r^2 ∧ r^4=(f.E*rem S*u.T0).derivative := by
  have e : (r0*f.E)^2=p.n^2*(f.E*rem S*u.T0).derivative := by
    have d := congrArg derivative p.m2
    rw [derivative_square,derivative_mul] at d
    rw [mul_pow,p.m2,rs,derivative_mul,derivative_mul,derivative_mul,derivative_mul]
    linear_combination -rem S*u.T0*f.E*d - rem S*u.T0*f.m*f.E*f.E.derivative*CharTwo.two_eq_zero (R:=K[X])
  have nd : p.n∣r0*f.E := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp ⟨_,e⟩
  obtain ⟨w,hw⟩ := nd
  obtain ⟨Y0,hy⟩ := p.product r0 p0 hr hp
  have ne : p.n*p.α≠0 := mul_ne_zero p.nn p.an
  have q : (p.n*p.α)^2*w=(f.E*Y0)^2 := by
    rw [mul_pow,mul_pow,←hy]
    linear_combination -(f.Q*f.E)*hw-(p.n*w)*p.qh
  have dv : p.n*p.α∣f.E*Y0 :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp ⟨_,q.symm⟩
  obtain ⟨r,h⟩ := dv
  rw [h,mul_pow (p.n*p.α) r] at q
  rw [mul_left_cancel₀ (pow_ne_zero _ ne) q] at hw
  refine ⟨r,hw,?_⟩
  rw [hw,mul_pow p.n] at e
  exact (show r^4=(r^2)^2 by ring).trans (mul_left_cancel₀ (pow_ne_zero _ p.nn) e)
end Cool
end Twin

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftFlat47

-- Source unit FourthShiftLow47.lean
section UnitOfFourthShiftLow47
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

variable {D : KerD45Data}



attribute [local irreducible] Ndom
namespace Twin.Cool
variable {S : KerD45Syzygy D} {f : Twin S} (p : Cool f)

theorem lowW : ∃ w : K[X], w≠0 ∧ w^2=p.n*f.E*f.Y ∧
    p.α*w=f.E*f.Δ*loc (low D)*loc (off S)*(f.B+delta S*loc (off S)*p.c) := by
  let z := f.E*f.Δ*loc (low D)*loc (off S)*(f.B+delta S*loc (off S)*p.c)
  have e : z^2=p.α^2*(p.n*f.E*f.Y) := by
    calc
      _ = f.Q*f.E^2*f.Y := by
        unfold z Q «Y»
        rw [f.qd,mul_pow _ (_+_),add_pow_char _ _ 2]
        have bs := f.bz
        rw [p.cc] at bs
        linear_combination f.E^2*f.Δ^2*loc (low D)^2*loc (off S)*bs+
          f.E^2*f.Δ^2*loc (low D)^2*loc (off S)^4*(delta S)^2*p.c^2*CharTwo.two_eq_zero (R:=K[X])
      _ = _ := by linear_combination f.E*f.Y*p.qh
  have dv : p.α∣z := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp ⟨_,e⟩
  obtain ⟨w,hw⟩ := dv
  rw [hw,mul_pow] at e
  have t := mul_left_cancel₀ (pow_ne_zero _ p.an) e
  have yn : f.Y≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero f.dn (loc_nonzero _)) (loc_nonzero _)) f.zn
  refine ⟨w,?_,t,hw.symm⟩
  intro z0
  rw [z0,zero_pow (by decide : 2≠0)] at t
  exact mul_ne_zero (mul_ne_zero p.nn f.en) yn t.symm

theorem shiftL (u : Shift S) (r0 r w : K[X]) (hr : f.rp=loc (fits47 S)^2*r0)
    (rs : r0*f.E=p.n*r^2) (ws : w^2=p.n*f.E*f.Y) :
    p.n*(r*delta S+p.α*u.L0)=loc (misses47 S)*w := by
  have a := f.shiftedA u r0 hr
  apply sq_inj47
  rw [mul_pow,mul_pow,add_pow_char _ _ 2,mul_pow,mul_pow,ws]
  unfold «Y»
  linear_combination p.n*f.E*a - p.n*(delta S)^2*rs-p.n*u.L0^2*p.qh
end Twin.Cool

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftLow47

-- Source unit FourthShiftLink47.lean
section UnitOfFourthShiftLink47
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

variable {D : KerD45Data}



attribute [local irreducible] Ndom
namespace Twin.Cool
variable {S : KerD45Syzygy D} {f : Twin S} (p : Cool f)

theorem shiftR (w : K[X]) (ws : w^2=p.n*f.E*f.Y) :
    ∃ r : K[X], f.r*loc (low D)*f.E=p.n*r^2 ∧
     Ndom*w=p.n*loc (low D)*loc (off S)*(p.α*S.R+delta S*r) := by
  obtain ⟨u⟩ := shift47 S
  obtain ⟨r0,p0,hr,hp,rs,_⟩ := f.tensor u
  obtain ⟨r,rr,_⟩ := p.root4 u r0 p0 hr hp rs
  have v := p.shiftL u r0 r w hr rr ws
  let B0 := loc (fits47 S)
  refine ⟨B0*r+p.α*D.P,?_,?_⟩
  · rw [add_pow_char _ _ 2,mul_pow,mul_pow]
    unfold rp at hr
    unfold B0
    have hq := p.qh
    unfold Q at hq
    linear_combination f.E*hr+(loc (fits47 S))^2*rr-D.P^2*hq-
      p.n*D.P^2*p.α^2*CharTwo.two_eq_zero (R:=K[X])
  · rw [loc_split S,loc_partition47]
    have lu : delta S*D.P+S.R=B0*u.L0 := u.lu
    unfold B0 at *
    linear_combination -loc (low D)*loc (off S)*loc (fits47 S)*v-
      p.n*loc (low D)*loc (off S)*p.α*lu

structure Link (p : Cool f) where
  w : K[X]
  r : K[X]
  wn : w≠0
  ws : w^2=p.n*f.E*f.Y
  wa : p.α*w=f.E*f.Δ*loc (low D)*loc (off S)*(f.B+delta S*loc (off S)*p.c)
  rs : f.r*loc (low D)*f.E=p.n*r^2
  mw : Ndom*w=p.n*loc (low D)*loc (off S)*(p.α*S.R+delta S*r)

theorem link : Nonempty (Link p) := by
  obtain ⟨w,wn,ws,wa⟩ := p.lowW
  obtain ⟨r,rs,mw⟩ := p.shiftR w ws
  exact ⟨⟨w,r,wn,ws,wa,rs,mw⟩⟩

namespace Link
variable {p : Cool f} (v : Link p)
noncomputable def G := p.n*loc (low D)*f.E*p.α+loc (off S)*(D.gj 2*(p.n*loc (low D))).derivative*v.w

theorem fundamental :
    f.E^2*p.α^2=(D.gj 2*f.E*loc (off S)*(p.α*v.w)).derivative+
     delta S*f.E^2*loc (off S)^2*(D.gj 2*loc (low D)*loc (off S)*f.Δ*p.c).derivative := by
  rw [←p.hh,v.wa]
  let T0 := D.gj 2*f.Δ*loc (low D)*f.B
  let T1 := D.gj 2*loc (low D)*loc (off S)*f.Δ*p.c
  rw [show D.gj 2*f.E*loc (off S)*(f.E*f.Δ*loc (low D)*loc (off S)*
        (f.B+delta S*loc (off S)*p.c))=
      (f.E*loc (off S))^2*T0+delta S*(f.E*loc (off S))^2*T1 by unfold T0 T1;ring,
    derivative_add,derivative_mul,derivative_square,zero_mul,zero_add,
    derivative_mul (f:=delta S*(f.E*loc (off S))^2),
    derivative_mul (f:=delta S),derivative_square,←f.dd,derivative_square,
    zero_mul,mul_zero,zero_add,zero_mul,zero_add]
  change f.E^2*(loc (off S)^2*T0.derivative)=_+_*T1.derivative
  ring_nf
  simp [CharTwo.two_eq_zero]

theorem gsig :
    v.G^2=(D.gj 2*(p.n*loc (low D))*loc (off S)*v.w*v.G).derivative+
     delta S*(p.n*loc (low D))^2*f.E^2*loc (off S)^2*(D.gj 2*loc (low D)*loc (off S)*f.Δ*p.c).derivative := by
  let Xn := p.n*loc (low D)
  let O := loc (off S)
  let B := D.gj 2*Xn
  have b : v.G=Xn*f.E*p.α+O*B.derivative*v.w := rfl
  rw [b,add_pow_char _ _ 2]
  change _=(B*O*v.w*(Xn*f.E*p.α+O*B.derivative*v.w)).derivative+_
  rw [show B*O*v.w*(Xn*f.E*p.α+O*B.derivative*v.w)=
      Xn^2*(D.gj 2*f.E*O*(p.α*v.w))+(O*v.w)^2*(B*B.derivative) by unfold B;ring,
    derivative_add,derivative_mul (f:=Xn^2),derivative_square,zero_mul,zero_add,
    derivative_mul (f:=(O*v.w)^2),derivative_square,zero_mul,zero_add,
    derivative_mul (f:=B) (g:=B.derivative),derivative_twice_zero,mul_zero,add_zero]
  unfold Xn O
  linear_combination (p.n*loc (low D))^2*v.fundamental
end Link
end Twin.Cool

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftLink47

-- Source unit FourthShiftJet47.lean
section UnitOfFourthShiftJet47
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

variable {D : KerD45Data}



attribute [local irreducible] Ndom
namespace Twin.Cool.Link
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} (v : Link p)

theorem aG :
   f.E*p.α*v.G=D.gj 2*(p.n*loc (low D)*f.E*loc (off S)*p.α*v.w).derivative+
    delta S*p.n*loc (low D)*f.E^2*loc (off S)^2*(D.gj 2*loc (low D)*loc (off S)*f.Δ*p.c).derivative := by
  let Xn := p.n*loc (low D)
  let O := loc (off S)
  let B := D.gj 2*Xn
  have b : v.G=Xn*f.E*p.α+O*B.derivative*v.w := rfl
  have h := v.fundamental
  rw [b]
  unfold B Xn O
  simp only [derivative_mul] at h ⊢
  linear_combination (p.n*loc (low D))*h+
    p.n*loc (low D)*f.E*loc (off S)*p.α*v.w*(D.gj 2).derivative*CharTwo.two_eq_zero (R:=K[X])

theorem nder :
   p.n^2*(Ndom*f.E*S.R).derivative=
     delta S*f.E^2*loc (low D)^2*(D.Pj 1).comp (X^2) := by
  have h : p.n^2*(Ndom*f.E*S.R)=(f.E*loc (low D))^2*(D.gj 1*S.R) := by
    rw [p.m2];linear_combination -S.R*f.E^2*f.mm
  have h' := congrArg derivative h
  rw [derivative_mul,derivative_square,zero_mul,zero_add,derivative_mul (f:=(f.E*loc (low D))^2),
    derivative_square,zero_mul,zero_add,syzygy_derivative] at h'
  rw [h'];unfold delta;ring

theorem mt :
   Ndom^2*(p.n*loc (low D)*f.E*loc (off S)*p.α*v.w).derivative =
   delta S*(p.α^2*loc (low D)^4*loc (off S)^2*f.E^2*(D.Pj 1).comp (X^2)+
    p.n^2*loc (low D)^2*loc (off S)^2*(Ndom*f.E*p.α*v.r).derivative) := by
  have e : Ndom^2*(p.n*loc (low D)*f.E*loc (off S)*p.α*v.w) =
    (p.α*p.n*loc (low D)*loc (off S))^2*(Ndom*f.E*S.R)+
    (f.Δ*p.n*loc (low D)*loc (off S))^2*(Ndom*f.E*p.α*v.r) := by
    have d := v.mw
    rw [←f.dd] at d
    linear_combination Ndom*p.n*loc (low D)*f.E*loc (off S)*p.α*d
  have d := congrArg derivative e
  rw [derivative_mul,derivative_square,zero_mul,zero_add,derivative_add,
    derivative_mul (f:=(p.α*p.n*loc (low D)*loc (off S))^2),derivative_square,zero_mul,zero_add,
    derivative_mul (f:=(f.Δ*p.n*loc (low D)*loc (off S))^2),derivative_square,zero_mul,zero_add] at d
  rw [d]
  have h := nder (p:=p)
  rw [←f.dd] at h ⊢
  linear_combination (p.α*loc (low D)*loc (off S))^2*h

theorem mainG :
   Ndom^2*f.E*p.α*v.G=delta S*loc (off S)^2*
     (D.gj 2*p.α^2*loc (low D)^4*f.E^2*(D.Pj 1).comp (X^2)+
     D.gj 2*p.n^2*loc (low D)^2*(Ndom*f.E*p.α*v.r).derivative+
     p.n*loc (low D)*Ndom^2*f.E^2*(D.gj 2*loc (low D)*loc (off S)*f.Δ*p.c).derivative) := by
  linear_combination Ndom^2*v.aG+D.gj 2*v.mt
end Twin.Cool.Link

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftJet47

-- Source unit FourthShiftLoc47.lean
section UnitOfFourthShiftLoc47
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

variable {D : KerD45Data}



attribute [local irreducible] Ndom
namespace Twin.Cool.Link
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} (v : Link p)
variable {F : Type*} [Field F] (i : K →+* F) (x : F)

theorem vnr (d : 0< v4 i x f.Δ) : At4 i x v.r (1-v4 i x p.n) := by
  intro rn
  have n : p.n*v.r^2≠0 := mul_ne_zero p.nn (pow_ne_zero _ rn)
  have dv : f.Δ∣f.r := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
    rw [f.dd,f.r2,(native_Wronskians S).2.2]
    exact dvd_mul_right _ _
  have ge := vdvd i x n (show f.Δ∣p.n*v.r^2 from
    v.rs ▸ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv _) _))
  rw [vmul i x p.nn (pow_ne_zero _ rn),vpow i x rn] at ge
  have := vnn i x p.n
  omega

theorem vw (d : 0< v4 i x f.Δ) (sm : v4 i x v.w< v4 i x (delta S)) :
    v4 i x p.α ≤ v4 i x v.w := by
  have h := vsplit i x S
  have u := vnode i x
  have m := vnn i x (loc (low D))
  have o := vnn i x (loc (off S))
  have n := vnn i x p.n
  have a := (a4 i x p.α).mul (f.vR i x d)
  have b := (a4 i x (delta S)).mul (v.vnr i x d)
  have c := (a.weaken (min_le_left _ _)).add (b.weaken (min_le_right _ _))
  have g : At4 i x (Ndom*v.w)
     (v4 i x p.n+v4 i x (loc (low D))+v4 i x (loc (off S))+
      min (v4 i x p.α+v4 i x (loc (highPlaneSites S))) (v4 i x (delta S)+(1-v4 i x p.n))) := by
    rw [v.mw]
    exact (((a4 i x p.n).mul (a4 i x _)).mul (a4 i x _)).mul c
  have j := g (mul_ne_zero ndomN v.wn)
  rw [vmul i x ndomN v.wn] at j
  omega

theorem valpha (d : 0< v4 i x f.Δ) :
    v4 i x (loc (highPlaneSites S)) ≤ v4 i x p.α := by
  have g := vsplit i x S
  have u := vnode i x
  have m := vnn i x (loc (low D))
  have o := vnn i x (loc (off S))
  have a := vnn i x p.α
  have hd : 0< v4 i x (delta S) := by rw [f.vΔ];omega
  obtain ⟨rn,r1⟩ := dR_mul i x S hd
  have r := f.vR i x d rn
  have h := vparity i x S hd
  have na := vnn i x (D.gj 2)
  by_cases z : 0< v4 i x (loc (highPlaneSites S))
  case neg => omega
  have eq : p.α^4=C f.μ*D.gj 2*f.E+Ndom*p.β^4 := by
    have e := f.Hsq
    rw [p.hh,p.jj] at e
    linear_combination -e-Ndom*p.β^4*CharTwo.two_eq_zero (R:=K[X])
  have t : At4 i x (p.α^4) 1 := by
    rw [eq]
    exact ((((a40 i x _).mul (a4 i x (D.gj 2))).mul (a40 i x _)).weaken (by omega)).add
        (((a4 i x Ndom).mul (a40 i x _)).weaken (by omega))
  have b := t (pow_ne_zero _ p.an)
  rw [vpow i x p.an] at b
  omega

end Twin.Cool.Link

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftLoc47

-- Source unit FourthShiftOrder47.lean
section UnitOfFourthShiftOrder47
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

variable {D : KerD45Data}



attribute [local irreducible] Ndom
namespace Twin.Cool.Link
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} (v : Link p)
variable {F : Type*} [Field F] (i : K →+* F) (x : F)

theorem vgw : At4 i x (v.G*v.w) (v4 i x (delta S)) := by
  intro nz
  have gn := left_ne_zero_of_mul nz
  rw [vmul i x gn v.wn]
  have ng := vnn i x v.G
  by_cases sm : v4 i x v.w< v4 i x (delta S)
  case neg => omega
  have d : 0< v4 i x f.Δ := by have := vnn i x v.w;have := f.vΔ i x;omega
  have le := v.vw i x d sm
  have hl := valpha (p:=p) i x d
  have h := vsplit i x S
  have u := vnode i x
  have m := vnn i x (loc (low D))
  have o := vnn i x (loc (off S))
  have e := vnn i x f.E
  have n := vnn i x p.n
  have a := vnn i x p.α
  have g := vnn i x (loc (highPlaneSites S))
  let z := 2*v4 i x Ndom+v4 i x f.E+v4 i x p.α-v4 i x v.w-2*v4 i x (loc (off S))
  have h₁ : At4 i x (D.gj 2*p.α^2*loc (low D)^4*f.E^2*(D.Pj 1).comp (X^2)) z := by
    exact (((((a40 i x _).mul ((a4 i x p.α).pow 2)).mul ((a4 i x _).pow 4)).mul
      ((a4 i x _).pow 2)).mul (a40 i x _)).weaken (by unfold z;omega)
  have h₂ : At4 i x (D.gj 2*p.n^2*loc (low D)^2*(Ndom*f.E*p.α*v.r).derivative) z := by
    have r := ((((a4 i x Ndom).mul (a4 i x f.E)).mul (a4 i x p.α)).mul (v.vnr i x d)).deriv
    exact ((((a40 i x _).mul ((a4 i x _).pow 2)).mul ((a4 i x _).pow 2)).mul r).weaken
      (by unfold z;omega)
  have h₃ : At4 i x (p.n*loc (low D)*Ndom^2*f.E^2*
      (D.gj 2*loc (low D)*loc (off S)*f.Δ*p.c).derivative) z := by
    exact (((((a4 i x _).mul (a4 i x _)).mul ((a4 i x _).pow 2)).mul ((a4 i x _).pow 2)).mul
      (((((a40 i x _).mul (a4 i x _)).mul (a4 i x _)).mul (a4 i x f.Δ)).mul (a40 i x _)).deriv).weaken
      (by unfold z;omega)
  have g₁ := pow_ne_zero 2 ndomN
  have g₂ := mul_ne_zero g₁ f.en
  have g₃ := mul_ne_zero g₂ p.an
  have eq : At4 i x (Ndom^2*f.E*p.α*v.G)
      (v4 i x (delta S)+(2:ℕ)*v4 i x (loc (off S))+z) := by
    rw [v.mainG]
    exact ((a4 i x _).mul ((a4 i x _).pow 2)).mul ((h₁.add h₂).add h₃)
  have res := eq (mul_ne_zero g₃ gn)
  rw [vmul i x g₃ gn,vmul i x g₂ p.an,vmul i x g₁ f.en,vpow i x ndomN] at res
  unfold z at res;omega

theorem gwDiv [IsAlgClosed F] (i : K →+* F) : delta S∣v.G*v.w := by
  by_cases z : v.G*v.w=0
  · rw [z]; exact dvd_zero _
  apply (Polynomial.map_dvd_map' i).mp
  apply ((IsAlgClosed.splits _).dvd_iff_roots_le_roots (mapN i (delta_nonzero S)) (mapN i z)).mpr
  rw [Multiset.le_iff_count]
  intro y
  rw [count_roots,count_roots]
  have h := v.vgw i y z
  unfold v4 mult at h
  omega
end Twin.Cool.Link

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftOrder47
