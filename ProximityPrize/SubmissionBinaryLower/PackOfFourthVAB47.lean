import ProximityPrize.SubmissionBinaryLower.GroupOfFourthWr47
import ProximityPrize.SubmissionBinaryLower.FourthForm47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthVWidth47
set_option autoImplicit false
section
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
    256379 ≤ (denominator (D.gj 2)).natDegree ∧
    (core47 (D.gj 2)).natDegree≤43216 ∧ f.E.natDegree≤27694 ∧
    (loc (low D)).natDegree≤20790 ∧ D.n3≤9232 ∧ cost D≤314102 ∧ 275835≤ cost D ∧
    (core47 (D.gj 2)).natDegree+2*f.E.natDegree≤56760 ∧
    2*(core47 (D.gj 2)).natDegree+f.E.natDegree+4*(loc (low D)).natDegree≤87474 := by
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
include f in
theorem guard50 (unpaid : ¬ FourthRow47 D) (u:ℕ)
    (u3:3*u≤(core47 (D.gj 2)).natDegree+f.E.natDegree)
    (u4:4*u≤(core47 (D.gj 2)).natDegree+2*f.E.natDegree) :
    u ≤ 12309 ∧ 28*u+2*f.E.natDegree ≤369265 := by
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
  constructor <;> lia

include f in
theorem weight50 :
    cost D+2*(loc (low D)).natDegree+f.E.natDegree≤341795 ∧
    2*cost D+3*(loc (low D)).natDegree≤628204 ∧
    cost D+(loc (low D)).natDegree≤314102 := by
  have sh:=f.cap.short
  have ec:=f.cap.high
  have sx:=f.cap.syz
  have h:=f.cap.raw
  constructor
  · omega
  constructor <;> omega
end Twin

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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
  ld : cap=314102 → r.l.natDegree≤20790

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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

section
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
end
section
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
    (hq:q=1∨q=2) (hs:100000000≤ S.card) (nz:∀z∈S,f.b z≠0) :
    a.g.natDegree+ht a.d≤ k ∧ den+a.g.natDegree+ht a.d≤ k+(denominator a.e).natDegree := by
  have := a.t.card
  obtain ⟨z,hz,hp⟩ := ht_point a.d hq (by omega : 4≤ a.t.I₀.card) true
  change ht a.d ≤ (atx a.d ((zc47 q z)^2)).natDegree at hp
  obtain ⟨h,ha,hb,_⟩ := a.factored z hz
  have an := f.an z (a.t.sub hz)
  have bd := p.bd z (a.t.sub hz)
  have wd := p.wd z (a.t.sub hz)
  have md := p.md z (a.t.sub hz)
  have bn : f.b z≠0 := nz z (a.t.sub hz)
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
end
end Duo47
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
