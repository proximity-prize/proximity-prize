import ProximityPrize.SubmissionBinaryLower.BetaKOne42
import ProximityPrize.SubmissionBinaryLower.BetaTape60
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
namespace Jet60
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
variable {x:F} {f g h:FractionRing F[X]} {i j k:ℤ}
variable {A T V W J R U:FractionRing F[X]} {z t b:ℤ}
set_option linter.unusedSectionVars false
theorem Test.parity (C:Test x A T V W J z t b):
 (z<0→z%2=0)∧(t+z<0→(t+z)%2=0):=by
 have t0:=C.tp
 have b0:=C.bp
 constructor
 ·intro s;exact (C.zat s).even (C.zf.weak s.le)
 ·intro s
  obtain ⟨h,_⟩:=square_order (C.tf.prod (C.zat (by omega))) C.base (by omega)
  omega
theorem Test.outside0 (C:Test x A T V W J (-4) 4 6) (D:Tape A T) (hi:D.j≤2):
 2≤D.fee x:=by
 interval_cases h:D.j
 ·rw[D.f0 h]
  exact le_trans (by decide) (C.logA (D.a h))
 ·rw[D.f1 h]
  exact le_trans (by decide) (C.logT (D.s h) (by decide))
 ·rw[D.f2 h]
  exact C.outside (D.az (by omega)) (D.sz (by omega)) (D.rr (by omega)) (D.r h)
theorem Test.near0 (C:Test x A T V W J (-4) 4 3) (D:Tape A T) (hi:3≤D.j):
 Ge x (∂ V) 1:=
 C.extra (D.az (by omega)) (D.rr (by omega)) (i:=0) (by decide)
  (by decide) (by decide) (D.rz hi)
theorem Test.logarithm (C:Test x A T V W J z t b) (d:∂ A≠0)
 (hz:z<0) (hm:1≤ b∨t+z<0):
 -z≤ord x (∂ A/A)∨t+z≤2*(ord x (∂ A/A)+z+1):=by
 have h:=C.logA d
 have p:=C.bp
 omega
theorem Test.pulse (C:Test x A T V W J z t b) (d:∂ A≠0) (hz:z≤ -2) (ht:2≤ t):
 (-z)/2≤ord x (∂ A/A):=by
 have h:=C.logA d
 have lo:=C.bp
 omega
theorem Test.last (C:Test x A T V W J z t b) (d:∂ A≠0) (hz:z≤ -2) (ht:2≤ t):
 (if 0≤ t+z then -z else (t-z)/2-1)≤ord x (∂ A/A):=by
 have tp:=C.tp
 have h:=C.logA d
 have lo:=C.bp
 split_ifs
 ·have u:Ge x (∂ W) 0:=C.wlo.diff (by omega)
  rw[C.wf,rationalDerivative_add,rationalDerivative_add] at u
  have v:=((u.transp C.zf).cancel (C.jf.diff (by omega))).low d
  rw[ord_div _ d C.af.1,C.af.2]
  omega
 omega
def root1 (z t:ℤ):ℤ:=(z+t)/2
def root2 (z t:ℤ):ℤ:=(root1 z t+t)/2
structure Hard (j:ℕ) (a z t φ:ℤ) (mark:Prop):Prop where
 A:j=0→z<0→1≤a∨t+z<0→ -z≤φ∨t+z≤2*(φ+z+1)
 par:1≤ j→t+z<0→(t+z)%4=0
 stand:1≤ j→2≤a→3≤ t→3≤ t+z→mark
 fast:j=1→z<0→3*a≥2*t+3→ -z≤φ
 slow:j=1→1≤a→t+z<0→ -z-t≤φ
 tip:2≤ j→5≤a→3*a≥2*t+3→z≤ -5→mark
 second:j=2→ root1 z t≤ -2→2≤ t→(- root1 z t)/2≤φ
 odd:3≤ j→t+ root1 z t<0→(t+ root1 z t)%4=0
 plus:3≤ j→2≤a→3≤ t→3≤ t+ root1 z t→mark
 third:j=3→ root2 z t≤ -2→2≤ t→(if 0≤ t+ root2 z t then-root2 z t else (t- root2 z t)/2-1)≤φ
 more:4≤ j→t+ root2 z t<0→(t+ root2 z t)%4=0
 higher:4≤ j→2≤a→3≤ t→3≤ t+ root2 z t→mark
theorem Test.hard (C:Test x A T V W J z t b) (D:Tape A T) (a:ℤ)
 (b1:1≤a→1≤ b) (b2:2≤a→3≤ b) (b3:z<0→3*a≥2*t+3→t+2≤ b):
 Hard D.j a z t (D.fee x) (Ge x (∂ V) 1):=by
 have tp:=C.tp
 have fl:=D.fl C.af C.tf
 have stage2 (h:2≤D.j):
   Test x D.R T (V+A) (W+D.R) J (root1 z t) t b:=
  C.shift (D.az (by omega)) (D.rr h) (by
   have p:=fl.az (by omega)
   have q:=fl.sz h
   unfold root1;omega)
 have stage3 (h:3≤D.j):
   Test x D.U T (V+A+D.R) (W+D.R+D.U) J (root2 z t) t b:=
  (stage2 (by omega)).shift (D.rz h) (D.uu h) (by
   have p:=fl.rz h
   have q:=fl.sz (by omega)
   unfold root2 root1;omega)
 refine ⟨?_,fun h=>C.par (D.az h),?_,?_,?_,?_,?_,fun h=>(stage2 (by omega)).par (D.rz h),
  ?_,?_,fun h=>(stage3 (by omega)).par (D.uz h),?_⟩
 ·intro h hz he
  rw[D.f0 h]
  exact C.logarithm (D.a h) hz (he.imp_left b1)
 ·intro h ha ht hz
  exact C.mark (D.az h) (by omega) (b2 ha)
 ·intro h hz ha
  rw[D.f1 h]
  have l:=C.logT (D.s h) hz
  have m:=b3 hz ha
  omega
 ·intro h ha hz
  rw[D.f1 h]
  have l:=C.logT (D.s h) (by omega)
  have m:=b1 ha
  omega
 ·intro h _ ha z1
  exact C.markT (D.sz h) (b3 (by omega) ha)
 ·intro h hz ht
  rw[D.f2 h]
  exact (stage2 h.ge).pulse (D.r h) hz ht
 ·intro h ha ht hz
  have v:=(stage2 (by omega)).mark (D.rz h) (by omega) (b2 ha)
  rwa [rationalDerivative_add,D.az (by omega),add_zero] at v
 ·intro h hz ht
  rw[D.f3 h]
  exact (stage3 h.ge).last (D.u h) hz ht
 ·intro h ha ht hz
  have u:=(stage3 (by omega)).mark (D.uz h) (by omega) (b2 ha)
  rwa [rationalDerivative_add,rationalDerivative_add,D.az (by omega),D.rz (by omega),add_zero,add_zero] at u
def levelBudget64 (a ρ τ y t:ℤ):ℤ:=
 min ((3*a+1)/2) (min ((4*a+3*y+4*ρ+1)/2) (t+4*τ-y-max 0 (-(a+y+ρ-2*τ))))
def fee64 (z t b:ℤ):ℤ:=min 0 ((min b (t+min z 0)+1)/2-1)-z
structure Law64 (l:ℕ) (a H ρ τ y t φ:ℤ):Prop where
 zero:l=0→fee64 (a+y+ρ-2*τ) t (levelBudget64 a ρ τ y t)≤φ
 one:l=1→a+y+ρ-2*τ<0→min (levelBudget64 a ρ τ y t-1) t-(a+y+ρ-2*τ)-t≤φ
 two:l=2→fee64 (root1 (a+y+ρ-2*τ) t) t (levelBudget64 a ρ τ y t)≤φ
 three:l=3→fee64 (root2 (a+y+ρ-2*τ) t) t (levelBudget64 a ρ τ y t)≤φ
 cap:2≤l→a<4*(2*τ-ρ-y)→a-H-y<2*(2*τ-ρ-y)→8*a+20*ρ-8*τ+12*y<4*a→
  4*(levelBudget64 a ρ τ y t-1-t)≤8*a+20*ρ-8*τ+12*y
 stop3:3≤l→a<4*(2*τ-ρ-y)→a-H-y<2*(2*τ-ρ-y)→8*a+20*ρ-8*τ+12*y<4*a→
  8*a+20*ρ-8*τ+12*y<8→3≤levelBudget64 a ρ τ y t→3≤t→3≤t+root1 (a+y+ρ-2*τ) t→False
 stop:4≤l→a<4*(2*τ-ρ-y)→a-H-y<2*(2*τ-ρ-y)→8*a+20*ρ-8*τ+12*y<4*a→
  8*a+20*ρ-8*τ+12*y<8→3≤levelBudget64 a ρ τ y t→3≤t→3≤t+root2 (a+y+ρ-2*τ) t→False
end Jet60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
section
structure Site (k l:ℕ) (a H ρ τ y t φ i m:ℤ):Prop where
 kind:k≤4
 ha:0≤a
 ht:0≤τ
 intt:2*t=a+H+y
 nn:0≤ i
 mn:0≤ m
 one:k=1→2≤a→1≤H→4≤τ→1≤ i
 two:k=2→1≤a→1≤H→8≤τ→1≤ i
 node:k≤3→y=if 0<τ then 1 else 0
 low:k≤1→ -1≤H
 mid:2≤k→0≤H
 z:k=0→
  (-12≤8*a+20*ρ-8*τ)∧
  ((τ=0∧a≤8*a+20*ρ-8*τ+13)∨(0<τ∧(a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16)))
 o:k=1→
  (-8≤8*a+20*ρ-8*τ)∧
  ((τ=0∧a≤8*a+20*ρ-8*τ+11)∨(0<τ∧(a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+12)))∧
  (8*a+20*ρ-8*τ= -8→0<τ∧a+1≤H)∧
  (8*a+20*ρ-8*τ= -4→(τ=0→a=7→5≤H)∧(τ=4→a=1→1≤H))∧
  (τ=2→a=2→8*a+20*ρ-8*τ=0→H≠ -1)
 d:k=2→
  (0≤8*a+20*ρ-8*τ)∧
  ((τ=0∧a≤8*a+20*ρ-8*τ)∨(0<τ∧(a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H-4)))∧
  (8*a+20*ρ-8*τ=0→(0<τ→a+1≤H)∧(τ=0→a=0))∧
  (τ=4→8*a+20*ρ-8*τ=4→a%2=1→1≤H)∧
  (τ=2∨τ=4→ρ=0→8*a+20*ρ-8*τ=8→H≠0)∧
  (8*a+20*ρ-8*τ=0→τ=4→a≠4)
 tri:k=3→
  (16≤8*a+20*ρ-8*τ)∧a=1∧
  (τ=4→8*a+20*ρ-8*τ=16→H≠0)
 out:k=4→
  (0≤y∧y≤1)∧(0<τ→y=0)∧(0≤8*a+20*ρ-8*τ)∧
  (τ=0→a%2=1→1≤8*a+20*ρ-8*τ)∧
  (a≤8*a+20*ρ-8*τ+3*y∨4*a≤8*a+20*ρ-8*τ+4*H)∧
  (0<τ→8*a+20*ρ-8*τ=0→a≤H∧(a%2=1→ρ≤ -2∧8*τ≤3*a))∧
  (τ=2→8*a+20*ρ-8*τ=4→1≤H)∧
  (τ=4→a=2→ρ=1→H≠0)∧
  (τ=4→a=4→ρ=0→H≠6)
 extra:k=4→
  (τ=1→8*a+20*ρ-8*τ=4→H≠0)∧
  (τ=2→8*a+20*ρ-8*τ=8→a=8→H≠0)∧
  (8*a+20*ρ-8*τ=0→τ=0→a=0)∧
  (8*a+20*ρ-8*τ=0→a=H→2≤l→l≤4→8≤τ→3≤a→False)∧
  (8*a+20*ρ-8*τ=0→a=H→3≤l→l≤4→τ=32→a=2→False)∧
  (l=0→8*a+20*ρ-8*τ=0→8≤τ→0<a→a+y+ρ-2*τ<0→
    -(a+y+ρ-2*τ)≤φ∨t+(a+y+ρ-2*τ)≤2*(φ+(a+y+ρ-2*τ)+1))
 fl:l≤4→Floor60 l (a+y+ρ-2*τ) t φ
 hit:k=1→τ=4→a=3→ρ=0→H=4→3≤ l→l≤4→1≤ m
 boost:k=4→τ=4→a=4→ρ=0→H=4→l≤2→2≤φ
 deep:k=4→τ=16→a=6→ρ=4→l=0→3≤φ
 hard:l≤4→8≤τ→((k=1∧8*a+20*ρ-8*τ= -8)∨(k=2∧8*a+20*ρ-8*τ=0))→
  Hard l a (a+y+ρ-2*τ) t φ (a≤1∨(k=1∧1≤ m))
 ext62:k=4→
   (∃ θ γ u:ℤ,B6407NativePlace.BetaExteriorOrders a H ρ τ y θ γ u)∧
   (τ=0→ρ<0→B6407NativePlace.BetaExteriorPoleClass a H ρ y)
 fresh:k=2→τ=4→a=2→ρ=1→H=1→l≤2→l=0∧2≤φ
 fresh1:k=1→τ=8→a=1→ρ=3→H=0→False
 boost63:k=4→l=1→τ=8→a=8→ρ=0→H=8→8≤φ
 node63:k≤3→∃ θ γ u:ℤ,B6407NativePlace.BetaNodeOrders k a H ρ τ y θ γ u
 outsideFour64:k=4→l=0→τ=4→a=5→ρ=0→H=1→0≤φ
 law64:l≤4→8≤τ→Law64 l a H ρ τ y t φ
end
section
structure Mix where
 d:ℤ
 b:ℤ
 a:ℤ
 y:ℤ
 t:ℤ
 e:ℤ
 f:ℤ
structure Rate where
 z:ℤ
 o:ℤ
 v:ℤ
 den:ℤ
 i:ℤ
 e:ℤ
 m:ℤ
def Mix.eval (p:Mix) (D H a y τ ex φ:ℤ):ℤ:=
 p.d*D+p.b*H+p.a*a+p.y*y+p.t*τ+p.e*ex+p.f*φ
def Rate.node (r:Rate) (k:ℕ):ℤ:=
 (if k=0 then r.z else 0)+(if k=1 then r.o else 0)-(if k=3 then r.v else 0)
def Rate.pen (r:Rate) (k:ℕ) (a:ℤ):ℤ:=if k=2∧1≤a then r.e else 0
def Check (p:Mix) (r:Rate) (h:ℤ) (l:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m → h∣τ →
 r.den*(a%2)+r.pen k a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-h)) φ+r.node k+(r.i*i+r.m*m)
def Rate.total (r:Rate) (X₀ n0 n1 v den E i m:ℤ):Prop:=
 r.den*den+r.e*E≤X₀+(r.z*n0+r.o*n1-r.v*v)+(r.i*i+r.m*m)
def Rate.paid (r:Rate) (price W n0 n1 v den E i m:ℤ):Prop:=
 price*262144+10000000+r.den*den≤4000000*W+r.z*n0+r.o*n1-r.v*v+r.i*i+r.m*m-r.e*E
structure Bounds (W A R H Y₀ S U C B:ℤ):Prop where
 hm:H≤W-2
 hu:8*A+20*R+S-8*U≤8*W-24
 hy:Y₀≤S
 he:8*U≤S
 hc:8*C≤8*U+S
 hn:0≤U
 hb:B≤0
 alt:A+4*R≤W-4∨3*A+8*R+S-8*U≤3*W-8
def low (small:Bool):Rate:=
 ⟨6872758,3373011,3992945,872902,if small then 69876 else 139752,124143,if small then 293490 else 586980⟩
def tall:Rate:=⟨7141486,3533265,3873808,819148,149236,72584,911578⟩
def eight62:Rate:=⟨6907481,3392191,3594175,871237,146630,120513,734600⟩
def cross:Rate:=⟨9137948,4568440,4503680,432288,0,0,0⟩
def Total (h:ℤ) (l:ℕ) (W n0 n1 v den E i m:ℤ):Prop:=
 ∃ A R H Y₀ S U C B:ℤ,Bounds W A R H Y₀ S U C B ∧
  ∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m
end
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
