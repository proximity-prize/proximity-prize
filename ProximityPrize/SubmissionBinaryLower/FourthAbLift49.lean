import ProximityPrize.SubmissionBinaryLower.FourthAbScale49
import ProximityPrize.SubmissionBinaryLower.PackOfFourthAbSix47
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
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
noncomputable section
namespace Span47
variable {s : f.Span47}
namespace Square
variable (g : s.Square) {r : f.Rich} (p : Parts (s:=s) r)

open B6407NativeLabelAssembly

namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i : K →+* F}
variable {g : s.Square} {p : Parts (s:=s) r} (b : Batch g p i)

namespace Pen
variable {b : Batch g p i} (l : Pen b)

theorem pierce (hq:q=1∨q=2) {z y v:K} (hz:z∈l.V) (hy:y∈l.V) (hv:v∈l.V)
    (vy:y≠v) (vz:v≠z) (Q:K[X]) (ok:Q=p.FF z∨Q=p.dd g z)
    (m n:K[X]) (o:Orth g p m n) :
    g.t∣b.cross z y*l.L v*Q*n ∧ g.t∣b.cross z y*l.L v*Q*m := by
  have c (w:K) (h:w∈l.V) : g.t∣(n+C (w^q)*m)*b.cross z w*Q := by
    have e:=o.carry (l.sub hz) (l.sub h)
    rcases ok with rfl|rfl
    · exact e.1
    · exact e.2
  apply Mob47.two_points _ _ _ _ _ (Mob47.unit_diff hq vy)
  · convert dvd_mul_of_dvd_right (c _ hy) (l.L v) using 1
    ring
  · apply (Mob47.unit_diff hq vz).dvd_mul_left.mp
    convert dvd_mul_of_dvd_right (c _ hv) ((C (y^q)-C (z^q))*l.L y) using 1
    rw [l.cross_formula hz hy,l.cross_formula hz hv]
    ring

theorem six (hq:q=1∨q=2) {z y v:K} (hz:z∈l.V) (hy:y∈l.V) (hv:v∈l.V)
    (vy:y≠v) (vz:v≠z) (Q:K[X]) (ok:Q=p.FF z∨Q=p.dd g z)
    (w:Fin 6→ K) (hw:∀j,w j∈l.V) (inj:Function.Injective w)
    (R:K[X]) (rv : ∀j,l.L (w j)^2∣l.L (w 0)^2*R) :
    g.t∣b.cross z y*l.L v*b.m (w 0)*(Six47.mass (fun j=>l.L (w j))*R)*Q := by
  let G:=b.cross z y*l.L v*Q
  have e (k:Fin 4→ Fin 6) := l.pierce hq hz hy hv vy vz Q ok _ _
    (l.orth_std (fun j=>w (k j)) (fun j=>hw _))
  have s:=ab_six47 hq w inj (fun j=>b.m (w j)) (fun j=>l.L (w j)) g.t G R rv (fun j=>l.ln (hw j))
    (fun k=>(e k).2) (fun k=>(e k).1)
  convert s using 1
  unfold G;ring

def e49 (y:K) := if hy:y∈l.V then (b.row y (l.sub hy)).E else 0
def flux49 (x:F) (w:K) : ℤ := 28*v4 i x (l.L w)+2*v4 i x (l.e49 w)
theorem flux_nn (x:F) (w:K) : 0≤ l.flux49 x w := by
  have:=vnn i x (l.L w)
  have:=vnn i x (l.e49 w)
  unfold flux49
  omega

theorem cheap49 (hq:q=1∨q=2) {z y:K} (hz:z∈l.V) (hy:y∈l.V)
    (dn:b.cross z y≠0) (U:Finset K) (card:U.card=100) (sub:U⊆(l.V.erase z).erase y)
    (x:F) (ht:0< v4 i x b.T) :
    ∃A:K[X], A≠0 ∧ g.t∣A*p.FF z ∧ g.t∣A*p.dd g z ∧
       95*(4*v4 i x A) ≤ 95*(4*v4 i x (b.cross z y)+2*v4 i x b.B+2*v4 i x r.l)
         +∑w∈U,l.flux49 x w := by
  obtain ⟨w,inj,su,lim,pay⟩:=choose_six49 U card (l.flux49 x) (fun y=>v4 i x (l.L y)) (l.flux_nn x)
  have hw (j:Fin 6) : w j∈l.V := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (sub (su j)))
  have wy : y≠w 0 := (Finset.mem_erase.mp (sub (su 0))).1.symm
  have wz : w 0≠z := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (sub (su 0)))).1
  let L:=fun j=>l.L (w j)
  have n (j:Fin 6) : L j≠0 := l.ln (hw j)
  obtain ⟨R,rn,rv,rd⟩:=scale49 i x L n lim
  have m0:=b.mn (l.sub (hw 0))
  have a0:=mul_ne_zero (mul_ne_zero dn (n 0)) m0
  have e : Six47.mass L=L 0^2*(L 1^2*L 2^2) := by
    simp [Six47.mass,Fin.prod_univ_succ,Six47.pick]
  have mn : Six47.mass L≠0 := by
    rw [e];exact mul_ne_zero (pow_ne_zero _ (n 0))
      (mul_ne_zero (pow_ne_zero _ (n 1)) (pow_ne_zero _ (n 2)))
  have ph:=l.six hq hz hy (hw 0) wy wz
  refine ⟨_,mul_ne_zero a0 (mul_ne_zero mn rn),ph _ (Or.inl rfl) w hw inj R rd,
      ph _ (Or.inr rfl) w hw inj R rd,?_⟩
  rw [vmul i x a0 (mul_ne_zero mn rn),vmul i x (mul_ne_zero dn (n 0)) m0,vmul i x dn (n 0),
    vmul i x mn rn,rv,e,vmul i x (pow_ne_zero _ (n 0))
      (mul_ne_zero (pow_ne_zero 2 (n 1)) (pow_ne_zero 2 (n 2))),
    vmul i x (pow_ne_zero _ (n 1)) (pow_ne_zero _ (n 2)),vpow i x (n 0),vpow i x (n 1),
    vpow i x (n 2)]
  have l1 : v4 i x (L 1)≤ v4 i x (L 0) := lim 1
  have l2 : v4 i x (L 2)≤ v4 i x (L 0) := lim 2
  have c1:=b.bv (w 0) (l.sub (hw 0)) x ht
  have m:=(b.row _ (l.sub (hw 0))).vmb i x
  rw [←b.me (l.sub (hw 0))] at m
  rw [flux49,e49,dif_pos (hw 0)] at pay
  unfold L at *
  norm_num
  omega
end Pen
end Batch
end Square
end Span47
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
