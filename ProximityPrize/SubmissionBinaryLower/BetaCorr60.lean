import ProximityPrize.SubmissionBinaryLower.CpIdentity60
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
set_option linter.unusedSectionVars false
structure Test (x:F) (A T V W J:Q) (z t b:ℤ):Prop where
 af:At x A z
 tf:At x T t
 zf:Ge x (∂ V) 0
 jf:Ge x J 2
 wf:W=V+(A+J)
 bound:∀ n:ℤ,Ge x V n→Ge x (W^2+T*V) (min b (max 0 (-z)+b+n))
 tp:0≤ t
 bp:0≤ b
variable {A T V W J R U:FractionRing F[X]} {z t b:ℤ}
theorem Ge.sum (v:Ge x f i) (w:Ge x g j):Ge x (f+g) (min i j):=
 (v.weak (min_le_left ..)).add (w.weak (min_le_right ..))
theorem Ge.transp (v:Ge x (f+g) i) (w:Ge x f i):Ge x g i:=by
 rw[add_comm] at v
 exact v.cancel w
theorem Ge.unSq (v:Ge x (f^2) i) (r:i≥2*j-1):Ge x f j:=
 v.raise 2 (by intro l hl;omega)
theorem At.scale (v:At x f i) (h:i=j):At x f j:=h ▸ v
theorem At.sqRoot (v:At x (f^2) i) (h:i=2*j):At x f j:=by
 obtain ⟨k,n⟩:=v.root 2 (by decide)
 exact ⟨n,by omega⟩
theorem Test.zlo (C:Test x A T V W J z t b):Ge x V (min z 0):=by
 by_cases n:V=0
 ·exact Or.inl n
 have tp:=C.tp
 have bp:=C.bp
 have p:At x V (ord x V):=⟨n,rfl⟩
 right
 by_contra! bad
 have h:=p.plus (C.af.ge.sum C.jf) (by omega)
 rw[←C.wf] at h
 have a:=h.power 2
 have c:=a.plus (C.tf.prod p).ge (by omega)
 have u:=c.up (C.bound _ p.ge)
 omega
theorem Test.base (C:Test x A T V W J z t b):Ge x (W^2+T*V) b:=
 (C.bound _ C.zlo).weak (by omega)
theorem Test.wlo (C:Test x A T V W J z t b):
 Ge x W ((min b (t+min z 0)+1)/2):=by
 have h:=C.base.weak (min_le_left b (t+min z 0))
 exact (h.cancel ((C.tf.ge.prod C.zlo).weak (min_le_right ..))).unSq (by omega)
theorem Test.zat (C:Test x A T V W J z t b) (s:z<0):At x V z:=by
 have tp:=C.tp
 have bp:=C.bp
 have p:=(C.af.plus C.jf (by omega)).plus C.wlo (by omega)
 rw[C.wf,add_comm V,←add_assoc,CharTwo.add_self_eq_zero,zero_add] at p
 exact p
theorem square_order (v:At x g i) (p:Ge x (f^2+g) j) (lt:i<j):
 2*ord x f=i∧f≠0:=by
 have a:=v.plus p lt
 rw[add_comm (f^2),←add_assoc,CharTwo.add_self_eq_zero,zero_add] at a
 simpa using a.root 2 (by decide)
theorem Test.wder (C:Test x A T V W J z t b) (da:∂ A=0):
 Ge x (∂ W) 0:=by
 rw[C.wf,rationalDerivative_add,rationalDerivative_add,da,zero_add]
 exact C.zf.add (C.jf.diff (by omega))
theorem Test.par (C:Test x A T V W J z t b) (da:∂ A=0) (s:t+z<0):
 (t+z)%4=0:=by
 have tp:=C.tp
 have bp:=C.bp
 obtain ⟨eq,n⟩:=square_order (C.tf.prod (C.zat (by omega))) C.base (by omega)
 have u:At x W (ord x W):=⟨n,rfl⟩
 have w:=u.even ((C.wder da).weak (by omega))
 omega
theorem Test.mark (C:Test x A T V W J z t b) (da:∂ A=0) (u:3≤ t+min z 0) (v:3≤ b):
 Ge x (∂ V) 1:=by
 have e:Ge x (∂ W) 1:=C.wlo.diff (by omega)
 rw[C.wf,rationalDerivative_add,rationalDerivative_add,da,zero_add] at e
 exact e.cancel (C.jf.diff (by omega))
theorem Test.logA (C:Test x A T V W J z t b) (da:∂ A≠0):
 min 0 ((min b (t+min z 0)+1)/2-1)-z≤ ord x (∂ A/A):=by
 have e:=C.wlo.diff (j:=min 0 ((min b (t+min z 0)+1)/2-1)) (by omega)
 rw[C.wf,rationalDerivative_add,rationalDerivative_add] at e
 have h:=(e.transp (C.zf.weak (by omega))).cancel (C.jf.diff (by omega))
 rw[ord_div _ da C.af.1,C.af.2]
 have:=h.low da
 omega
theorem Test.der2 (C:Test x A T V W J z t b):
 Ge x (∂ T*V+T*∂ V) (b-1):=by
 have h:Ge x (∂ (W^2+T*V)) (b-1):=C.base.diff (by omega)
 rwa [rationalDerivative_add,rationalDerivative_square,zero_add,rationalDerivative_mul] at h
theorem Test.logT (C:Test x A T V W J z t b) (dt:∂ T≠0) (s:z<0):
 min (b-1) t-z-t≤ord x (∂ T/T):=by
 have a:=C.der2.weak (min_le_left (b-1) t)
 have h:=(a.cancel ((C.tf.ge.prod C.zf).weak (by omega))).left (C.zat s)
 rw[ord_div _ dt C.tf.1,C.tf.2]
 have:=h.low dt
 omega
theorem Test.markT (C:Test x A T V W J z t b) (dt:∂ T=0) (hi:t+2≤ b):
 Ge x (∂ V) 1:=by
 have e:=C.der2
 rw[dt,zero_mul,zero_add,mul_comm] at e
 exact (e.left C.tf).weak (by omega)
