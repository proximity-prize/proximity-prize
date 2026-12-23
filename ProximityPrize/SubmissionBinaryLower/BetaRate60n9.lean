import ProximityPrize.SubmissionBinaryLower.BetaTape60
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
  ?_,?_,fun h=>(stage3 (by omega)).par (D.uz h)⟩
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
 fl:l≤4→Floor60 l (a+y+ρ-2*τ) t φ
 hit:k=1→τ=4→a=3→ρ=0→H=4→3≤ l→l≤4→1≤ m
 boost:k=4→τ=4→a=4→ρ=0→H=4→l≤2→2≤φ
 deep:k=4→τ=16→a=6→ρ=4→l=0→3≤φ
 hard:l≤4→8≤τ→((k=1∧8*a+20*ρ-8*τ= -8)∨(k=2∧8*a+20*ρ-8*τ=0))→
  Hard l a (a+y+ρ-2*τ) t φ (a≤1∨(k=1∧1≤ m))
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
 ⟨7035680,3471276,3636904,838492,if small then 75730 else 151460,90388,if small then 383102 else 766204⟩
def tall:Rate:=⟨6898628,3393016,3556836,854896,152900,109916,750072⟩
def cross:Rate:=⟨8602448,4300472,4273580,524716,0,0,0⟩
def Total (h:ℤ) (l:ℕ) (W n0 n1 v den E i m:ℤ):Prop:=
 ∃ A R H Y₀ S U C B:ℤ,Bounds W A R H Y₀ S U C B ∧
  ∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m
end
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6400
set_option maxHeartbeats 1500000
section
section
theorem c7_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=0):
 854896*(a%2)≤496625*(8*a+20*ρ-8*τ)+27000*H+472082*y-26997*τ+50619*max 0 (τ-16)+89989*φ+6898628+152900*i+750072*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have pl:=f.a jl
 by_cases eq:8*a+20*ρ-8*τ= -12
 · grind -ring
 grind -ring
theorem c7_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=0):
 854896*(a%2)≤496625*(8*a+20*ρ-8*τ)+27000*H+472082*y-26997*τ+50619*max 0 (τ-16)+89989*φ+3393016+152900*i+750072*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (by omega);have pl:=f.a jl
 by_cases hrd:8*a+20*ρ-8*τ= -8
 ·have hard:=hrd
  have gt:0<τ:=(pos hard).1
  rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).2
  have b:=s.hard (by omega) hi (Or.inl ⟨rfl,hard⟩)
  have log:=b.A jl;have lo:16≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:2≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  rw[max_eq_right (by omega:0≤τ-16)]
  rw[hard]
  clear * - lo hard tt dv shortH hn mn ha pp pl log weak
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - hard;omega
  subst ρ;have ea:a=τ-5*v-1:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-5*v-1)-1:=by clear * - tt;omega
  subst H;clear hard tt;grind -ring
 have weak:-1≤φ:=by clear * - pl;omega
 have py:0≤y:=by clear * - hy;omega
 have low:-4≤8*a+20*ρ-8*τ:=by clear * - hrd d;omega
 have pol1:a≤H+(8*a+20*ρ-8*τ)+12:=by clear * - low mh pol;omega
 clear * - ht ha hn mn mh py low pol1 weak;omega
theorem c7_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=0):
 854896*(a%2)+(if 1≤a then 109916 else 0)≤496625*(8*a+20*ρ-8*τ)+27000*H+472082*y-26997*τ+50619*max 0 (τ-16)+89989*φ+152900*i+750072*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (by omega);have pl:=f.a jl
 by_cases hrd:8*a+20*ρ-8*τ= 0∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).1 gt
  have b:=s.hard (by omega) hi (Or.inr ⟨rfl,hard⟩)
  have log:=b.A jl;have lo:16≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:1≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  rw[max_eq_right (by omega:0≤τ-16)]
  rw[hard]
  clear * - lo hard tt dv shortH hn mn ha pp log weak
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - hard;omega
  subst ρ;have ea:a=τ-5*v:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-5*v)-1:=by clear * - tt;omega
  subst H;clear hard tt;grind -ring
 grind -ring
theorem c7_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=0):
 854896*(a%2)≤496625*(8*a+20*ρ-8*τ)+27000*H+472082*y-26997*τ+50619*max 0 (τ-16)+89989*φ-3556836+152900*i+750072*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have pl:=f.a jl;grind -ring
theorem c7_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=0):
 854896*(a%2)≤496625*(8*a+20*ρ-8*τ)+27000*H+472082*y-26997*τ+50619*max 0 (τ-16)+89989*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have gain:=s.deep rfl
 have f:=s.fl (by omega);have pl:=f.a jl;grind -ring
end
section
theorem cert7 {h:ℤ} {l:ℕ} (level:h=16) (jl:l=0):
 Check ⟨496625,27000,0,472082,-26997,50619,89989⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 subst h;have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 interval_cases k
 ·have c:=c7_0 row dv jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c7_1 row dv jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c7_2 row dv jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c7_3 row dv jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c7_4 row dv jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
theorem pay7 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=16) (jl:l=0):
 Rate.paid tall 3989085 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert7 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end
section
theorem c8_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=0):
 854896*(a%2)≤498719*(8*a+20*ρ-8*τ)+34665*H-24417*a+490580*y+36646*φ+6898628+152900*i+750072*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have pl:=f.a jl
 by_cases eq:8*a+20*ρ-8*τ= -12
 · grind -ring
 grind -ring
theorem c8_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=0):
 854896*(a%2)≤498719*(8*a+20*ρ-8*τ)+34665*H-24417*a+490580*y+36646*φ+3393016+152900*i+750072*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (by omega);have pl:=f.a jl
 by_cases hrd:8*a+20*ρ-8*τ= -8
 ·have hard:=hrd
  have gt:0<τ:=(pos hard).1
  rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).2
  have b:=s.hard (by omega) hi (Or.inl ⟨rfl,hard⟩)
  have log:=b.A jl;have lo:32≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:2≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  rw[hard]
  clear * - lo hard tt dv shortH hn mn ha pp pl log weak
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - hard;omega
  subst ρ;have ea:a=τ-5*v-1:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-5*v-1)-1:=by clear * - tt;omega
  subst H;clear hard tt;grind -ring
 have weak:-1≤φ:=by clear * - pl;omega
 have py:0≤y:=by clear * - hy;omega
 have low:-4≤8*a+20*ρ-8*τ:=by clear * - hrd d;omega
 have pol1:a≤H+(8*a+20*ρ-8*τ)+12:=by clear * - low mh pol;omega
 clear * - ht ha hn mn mh py low pol1 weak;omega
theorem c8_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=0):
 854896*(a%2)+(if 1≤a then 109916 else 0)≤498719*(8*a+20*ρ-8*τ)+34665*H-24417*a+490580*y+36646*φ+152900*i+750072*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (by omega);have pl:=f.a jl
 by_cases hrd:8*a+20*ρ-8*τ= 0∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).1 gt
  have b:=s.hard (by omega) hi (Or.inr ⟨rfl,hard⟩)
  have log:=b.A jl;have lo:32≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:1≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  rw[hard]
  clear * - lo hard tt dv shortH hn mn ha pp log weak
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - hard;omega
  subst ρ;have ea:a=τ-5*v:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-5*v)-1:=by clear * - tt;omega
  subst H;clear hard tt;grind -ring
 grind -ring
theorem c8_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=0):
 854896*(a%2)≤498719*(8*a+20*ρ-8*τ)+34665*H-24417*a+490580*y+36646*φ-3556836+152900*i+750072*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have pl:=f.a jl;grind -ring
theorem c8_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=0):
 854896*(a%2)≤498719*(8*a+20*ρ-8*τ)+34665*H-24417*a+490580*y+36646*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega);have pl:=f.a jl;grind -ring
end
section
theorem cert8 {h:ℤ} {l:ℕ} (level:32∣h) (jl:l=0):
 Check ⟨498719,34665,-24417,490580,0,0,36646⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 have dw:=level.trans dv;have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 interval_cases k
 ·have c:=c8_0 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c8_1 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c8_2 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c8_3 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c8_4 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
theorem pay8 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:32∣h) (jl:l=0):
 Rate.paid tall 3989085 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert8 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end
section
theorem c9_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l≤2):
 524716*(a%2)≤463013*(8*a+20*ρ-8*τ)+581641*H-285745*a+285057*y-456507*τ+661660*max 0 (τ-4)+321227*φ+8602448:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;omega
   subst a;grind -ring
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a;grind -ring
 have big:-4≤8*a+20*ρ-8*τ:=by clear * - d de0 de1;omega
 clear * - big ha ht mh hy pol pl;omega
theorem c9_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l≤2):
 524716*(a%2)≤463013*(8*a+20*ρ-8*τ)+581641*H-285745*a+285057*y-456507*τ+661660*max 0 (τ-4)+321227*φ+4300472:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1]
   obtain ⟨hpos,hh⟩:=pos de1
   by_cases small:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
     subst ρ;have ea:a=4-5*z-1:=by clear * - de1;omega
     subst a;clear * - ha tt hpos hh dv pl par hy;omega
   have hi:8≤τ:=by clear * - ht dv hpos small;omega
   have b:=s.hard (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a
   interval_cases l
   · have fa:=f.a rfl;have bA:=b.A rfl
     by_cases hneg:τ-5*z-1+1+2*z-2*τ<0
     · by_cases htz:1≤τ-5*z-1 ∨ t+(τ-5*z-1+1+2*z-2*τ)<0
       · have bA':=bA hneg htz
         clear * - ha hi tt hh dv fa bA';omega
       · clear * - ha hi tt hh dv fa hneg htz;omega
     clear * - ha hi tt hh dv fa hneg
     by_cases hae:(τ-5*z-1)%2=0 <;> by_cases hze:(τ-5*z-1+1+2*z-2*τ)%2=0 <;> omega
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - ha hi tt hh dv faz fs bpar bsl;omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - ha hi tt hh dv faz fsz fr bpar b2;omega
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de2;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear * - de2;omega
   subst a;have f1:=first de2
   clear * - ha ht tt mh dv pl hy pol f1 de2
   by_cases small:τ=4
   · subst τ;omega
   omega
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ;have ea:a=τ-5*z:=by clear * - de3;omega
   subst a;grind -ring
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d de1 de2 de3;omega
 clear * - big ha ht mh hy pol pl;omega
theorem c9_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l≤2):
 524716*(a%2)≤463013*(8*a+20*ρ-8*τ)+581641*H-285745*a+285057*y-456507*τ+661660*max 0 (τ-4)+321227*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases hτ0:τ=0
   · subst τ;have ea:a=0:=(pos de3).2 rfl;subst a;simp at hy;subst y;omega
   by_cases hτ4:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
     subst ρ;have ea:a=4-5*z:=by clear * - de3;omega
     subst a;have :=pos de3;have :=no4 de3 rfl;grind -ring
   have hi:8≤τ:=by clear * - ht dv hτ0 hτ4;omega
   have b:=s.hard (by omega) hi (Or.inr ⟨rfl,de3⟩)
   have hgt:0<τ:=by omega
   rw[ite_eq_left hgt] at hy;subst y
   have hpos:a+1≤H:=(pos de3).1 hgt
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ;have ea:a=τ-5*z:=by clear * - de3;omega
   subst a
   interval_cases l
   · have fa:=f.a rfl;have bA:=b.A rfl
     clear * - ha hi tt hpos dv fa bA;omega
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - ha hi tt hpos dv faz fs bpar bsl;omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - ha hi tt hpos dv faz fsz fr bpar b2;omega
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - de4;omega
   subst a
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;omega
   by_cases hτ4:τ=4
   · subst τ;have :=mi rfl de4;grind -ring
   have hi:8≤τ:=by clear * - ht dv hτ0 hτ4;omega
   have hgt:0<τ:=by omega
   rw[ite_eq_left hgt] at hy;subst y
   rw[max_eq_right (by omega:0≤τ-4)]
   rcases pol with ⟨h0,_⟩|⟨_,hle|hle⟩
   · omega
   · interval_cases l
     · have fa:=f.a rfl
       clear * - ha hi tt mh hle fa dv
       rcases (show τ-5*z-2=0∨τ-5*z-2=1∨τ-5*z-2=2∨τ-5*z-2=3∨τ-5*z-2=4 by omega) with hk|hk|hk|hk|hk <;>
         (rw[hk]; omega)
     · have faz:=f.az (by decide);have fs:=f.s rfl;clear * - ha hi tt mh hle faz fs dv;omega
     · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl;clear * - ha hi tt mh hle faz fsz fr dv;omega
   · interval_cases l
     · have fa:=f.a rfl
       have hφ : -1 ≤ φ := by omega
       clear * - ha hi tt mh hle hφ dv; omega
     · have faz:=f.az (by decide);have fs:=f.s rfl;clear * - ha hi tt mh hle faz fs dv;omega
     · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl;clear * - ha hi tt mh hle faz fsz fr dv;omega
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;omega
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;omega
   subst a;grind -ring
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;omega
   subst a;grind -ring
 have big:16≤8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;omega
 clear * - big ha ht mh hy pol pl;omega
theorem c9_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l≤2):
 524716*(a%2)≤463013*(8*a+20*ρ-8*τ)+581641*H-285745*a+285057*y-456507*τ+661660*max 0 (τ-4)+321227*φ-4273580:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 grind -ring
theorem c9_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l≤2):
 524716*(a%2)≤463013*(8*a+20*ρ-8*τ)+581641*H-285745*a+285057*y-456507*τ+661660*max 0 (τ-4)+321227*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have gain:=s.boost rfl;have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ
   have ea:a=τ-5*z:=by clear * - de3;omega
   subst a
   grind -ring
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4]
   obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;omega
   have rr:ρ=2*z+1:=by omega
   clear hz
   subst ρ
   have ea:a=τ-5*z-2:=by clear * - de4;omega
   subst a
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;omega
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;omega
   subst a;grind -ring
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;omega
   subst a;grind -ring
 have big:16≤8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;omega
 clear * - big ha ht mh yl yh yu pol pl;omega
end
section
theorem cert9 {h:ℤ} {l:ℕ} (level:h=4) (jl:l≤2):
 Check ⟨463013,581641,-285745,285057,-456507,661660,321227⟩ cross h l:=by
 intro k a H ρ τ y t φ i m row dv
 subst h;have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 interval_cases k
 ·have c:=c9_0 row dv jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c9_1 row dv jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c9_2 row dv jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c9_3 row dv jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c9_4 row dv jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
theorem pay9 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:l≤2) (infty:A+4*R≤W-4):
 Rate.paid cross 4158000 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert9 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end
section
theorem c11_16_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=2):
 854896*(a%2)≤498279*(8*a+20*ρ-8*τ)+39061*H-25293*a+488772*y-5161*τ+8604*max 0 (τ-16)+156217*φ+6898628+152900*i+750072*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have pl:=f.r jl
 by_cases eq:8*a+20*ρ-8*τ= -12
 · grind -ring
 grind -ring
theorem c11_16_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=2):
 854896*(a%2)≤498279*(8*a+20*ρ-8*τ)+39061*H-25293*a+488772*y-5161*τ+8604*max 0 (τ-16)+156217*φ+3393016+152900*i+750072*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have pl:=f.r jl
 by_cases hrd:8*a+20*ρ-8*τ= -8
 ·have hard:=hrd
  have gt:0<τ:=(pos hard).1
  rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).2
  have b:=s.hard (by omega) hi (Or.inl ⟨rfl,hard⟩)
  have par:=b.par (by omega);have st:=b.stand (by omega);have tip:=b.tip (by omega)
  have pay2:=b.second jl;unfold root1 at pay2
  have lo:16≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:2≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[max_eq_right (by omega:0≤τ-16)]
  rw[hard,ao]
  clear * - lo hard tt dv shortH hn mn minA pp par st tip pay2 weak ao pl sz
  obtain ⟨v,hv⟩:4∣ρ:=by clear * - dv hard ao;omega
  subst ρ;have ea:a=τ-10*v-1:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-10*v-1)-1:=by clear * - tt;omega
  subst H;clear hard tt ao
  by_cases ha1:τ-10*v-1≤1
  · by_cases hneg:t+(τ-10*v-1+1+4*v-2*τ)<0
    · have hp4:=par hneg;have hp2:=pay2 (by omega) (by omega)
      clear * - lo dv shortH hn mn minA ha1 hp4 hp2 pl sz;omega
    clear * - lo dv shortH hn mn minA ha1 hneg pl sz;omega
  have hi1 : 1 ≤ i := pp (by omega)
  by_cases h3 : 3 ≤ t+(τ-10*v-1+1+4*v-2*τ)
  · have hm1 : 1 ≤ m := by have := st (by omega) (by omega) h3; omega
    clear * - lo dv shortH hn mn minA hi1 hm1 weak h3
    by_cases hv1:1≤v
    · omega
    by_cases hv0:v=0
    · subst v;omega
    have hvm:v≤ -1:=by omega
    omega
  by_cases htip : 5≤τ-10*v-1 ∧ 3*(τ-10*v-1)≥2*t+3 ∧ τ-10*v-1+1+4*v-2*τ≤ -5
  · have hm1 : 1 ≤ m := by have := tip htip.1 htip.2.1 htip.2.2; omega
    by_cases hneg:t+(τ-10*v-1+1+4*v-2*τ)<0
    · have hp4:=par hneg
      by_cases hrt:(τ-10*v-1+1+4*v-2*τ+t)/2≤ -2
      · have hp2:=pay2 hrt (by omega)
        clear * - lo dv shortH hn mn minA hi1 hm1 hp4 hp2 pl sz;omega
      clear * - lo dv shortH hn mn minA hi1 hm1 hp4 hrt pl sz;omega
    clear * - lo dv shortH hn mn minA hi1 hm1 hneg pl sz;omega
  have hnot : τ-10*v-1≤4 ∨ 3*(τ-10*v-1)≤2*t+2 ∨ -4≤τ-10*v-1+1+4*v-2*τ := by
    by_contra h; push Not at h; exact htip ⟨by omega, by omega, by omega⟩
  by_cases hneg:t+(τ-10*v-1+1+4*v-2*τ)<0
  · have hp4:=par hneg
    by_cases hrt:(τ-10*v-1+1+4*v-2*τ+t)/2≤ -2
    · have hp2:=pay2 hrt (by omega)
      clear * - lo dv shortH hn mn minA hi1 hp4 hp2 pl sz hnot h3
      rcases hnot with h1|h1|h1 <;> (by_cases hv:v≤0 <;> [omega; (by_cases hv1:v=1 <;> [by_cases h16:τ=16 <;> omega; omega])])
    clear * - lo dv shortH hn mn minA hi1 hp4 hrt pl sz hnot h3
    rcases hnot with h1|h1|h1 <;> (by_cases hv:v≤0 <;> omega)
  clear * - lo dv shortH hn mn minA hi1 hneg pl sz hnot h3
  rcases hnot with h1|h1|h1 <;> (by_cases hv:v≤0 <;> omega)
 have weak:-1≤φ:=by clear * - pl;omega
 have py:0≤y:=by clear * - hy;omega
 have low:-4≤8*a+20*ρ-8*τ:=by clear * - hrd d;omega
 have pol1:a≤H+(8*a+20*ρ-8*τ)+12:=by clear * - low mh pol;omega
 clear * - ht ha hn mn mh py low pol1 weak;omega
theorem c11_16_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=2):
 854896*(a%2)+(if 1≤a then 109916 else 0)≤498279*(8*a+20*ρ-8*τ)+39061*H-25293*a+488772*y-5161*τ+8604*max 0 (τ-16)+156217*φ+152900*i+750072*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have pl:=f.r jl
 by_cases hrd:8*a+20*ρ-8*τ= 0∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).1 gt
  have b:=s.hard (by omega) hi (Or.inr ⟨rfl,hard⟩)
  have par:=b.par (by omega);have st:=b.stand (by omega);have deep:2≤ρ→a+5≤H:=by omega
  have tip:=b.tip (by omega);have pay2:=b.second jl;unfold root1 at pay2
  have lo:16≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:1≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[max_eq_right (by omega:0≤τ-16)]
  rw[hard,ao];rw[ite_eq_left minA]
  clear * - lo hard tt dv shortH hn mn minA pp par st tip pay2 weak ao
  obtain ⟨v,hv⟩:4∣ρ-2:=by clear * - dv hard ao;omega
  have ec:ρ=4*v+2:=by omega
  clear hv;subst ρ;have ea:a=τ-10*v-5:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-10*v-5)-1:=by clear * - tt;omega
  subst H;clear hard tt ao
  grind -ring (liaSteps:=1800)
 grind -ring
theorem c11_16_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=2):
 854896*(a%2)≤498279*(8*a+20*ρ-8*τ)+39061*H-25293*a+488772*y-5161*τ+8604*max 0 (τ-16)+156217*φ-3556836+152900*i+750072*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have pl:=f.r jl
 grind -ring
theorem c11_16_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=2):
 854896*(a%2)≤498279*(8*a+20*ρ-8*τ)+39061*H-25293*a+488772*y-5161*τ+8604*max 0 (τ-16)+156217*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have pl:=f.r jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:8*a+20*ρ-8*τ=0
 · have alt:a%2=0:=by clear * - az zero ht yu do0;omega
   have y0:y=0:=by clear * - az zero alt yl yh;omega
   have small:a≤H:=by clear * - zero mh pol y0;omega
   subst y0
   rw[zero,alt]
   by_cases hτ0:τ=0
   · subst τ;clear * - ha small zero pl tt az sz;omega
   have h16:16≤τ:=by clear * - ht dv hτ0;omega
   rw[max_eq_right (by omega:0≤τ-16)]
   obtain ⟨v,hv⟩:4∣ρ:=by clear * - dv zero alt;omega
   subst ρ;have ea:a=τ-10*v:=by clear * - zero;omega
   subst a;have hH:H=2*t-(τ-10*v):=by clear * - tt;omega
   subst H
   clear * - ha h16 small pl sz dv
   by_cases hpar:((τ-10*v+0+4*v-2*τ+t)/2)%2=0
   · by_cases hτ:τ≤32
     · rcases (show τ=16∨τ=32 by omega) with rfl|rfl <;> omega
     omega
   · by_cases hτ:τ≤32
     · rcases (show τ=16∨τ=32 by omega) with rfl|rfl <;> omega
     omega
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d zero;omega
 clear * - ha ht mh yl yh pol big weak;omega
end
section
theorem cert11_16 {h:ℤ} {l:ℕ} (level:h=16) (jl:l=2):
 Check ⟨498279,39061,-25293,488772,-5161,8604,156217⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 subst h;have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 interval_cases k
 ·have c:=c11_16_0 row dv jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c11_16_1 row dv jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c11_16_2 row dv jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c11_16_3 row dv jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c11_16_4 row dv jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
theorem pay11_16 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=16) (jl:l=2):
 Rate.paid tall 3989085 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert11_16 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end
