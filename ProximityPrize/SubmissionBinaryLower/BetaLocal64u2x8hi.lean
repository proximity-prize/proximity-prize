import ProximityPrize.SubmissionBinaryLower.CpNative60
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OE" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
set_option Elab.async false
set_option linter.all false
section UnitBetaCorr60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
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
local notation "∂" => Ou
attribute [local irreducible] LY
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
 bound:∀ n:ℤ,Ge x V n->Ge x (W^2+T*V) (min b (max 0 (-z)+b+n))
 tp:0<=t
 bp:0<=b
variable {A T V W J R U:FractionRing F[X]} {z t b:ℤ}
theorem Ge.sum (v:Ge x f i) (w:Ge x g j):Ge x (f+g) (min i j):=
 (v.AHd (min_le_left ..)).add (w.AHd (min_le_right ..))
theorem Ge.transp (v:Ge x (f+g) i) (w:Ge x f i):Ge x g i:=by
 rw[add_comm] at v
 exact v.cancel w
theorem Ge.unSq (v:Ge x (f^2) i) (r:i>=2*j-1):Ge x f j:=
 v.raise 2 (by intro l hl;omega)
theorem At.scale (v:At x f i) (h:i=j):At x f j:=h ▸ v
theorem At.sqRoot (v:At x (f^2) i) (h:i=2*j):At x f j:=by
 obtain ⟨k,n⟩:=v.root 2 (by decide)
 exact ⟨n,by omega⟩
theorem Test.zlo (C:Test x A T V W J z t b):Ge x V (min z 0):=by
 by_cases n:V=0
 .exact Or.inl n
 have tp:=C.tp
 have bp:=C.bp
 have p:At x V (ord x V):=⟨n,rfl⟩
 right
 by_contra! KG
 have h:=p.plus (C.af.ge.sum C.jf) (by omega)
 rw[<-C.wf] at h
 have a:=h.AEK 2
 have c:=a.plus (C.tf.prod p).ge (by omega)
 have u:=c.up (C.bound _ p.ge)
 omega
theorem Test.base (C:Test x A T V W J z t b):Ge x (W^2+T*V) b:=
 (C.bound _ C.zlo).AHd (by omega)
theorem Test.wlo (C:Test x A T V W J z t b):
 Ge x W ((min b (t+min z 0)+1)/2):=by
 have h:=C.base.AHd (min_le_left b (t+min z 0))
 exact (h.cancel ((C.tf.ge.prod C.zlo).AHd (min_le_right ..))).unSq (by omega)
theorem Test.zat (C:Test x A T V W J z t b) (s:z<0):At x V z:=by
 have tp:=C.tp
 have bp:=C.bp
 have p:=(C.af.plus C.jf (by omega)).plus C.wlo (by omega)
 rw[C.wf,add_comm V,<-add_assoc,CharTwo.add_self_eq_zero,zero_add] at p
 exact p
theorem ID1 (v:At x g i) (p:Ge x (f^2+g) j) (lt:i<j):
 2*ord x f=i/\f≠0:=by
 have a:=v.plus p lt
 rw[add_comm (f^2),<-add_assoc,CharTwo.add_self_eq_zero,zero_add] at a
 simpa using a.root 2 (by decide)
theorem Test.HDf (C:Test x A T V W J z t b) (da:∂ A=0):
 Ge x (∂ W) 0:=by
 rw[C.wf,ufR,ufR,da,zero_add]
 exact C.zf.add (C.jf.diff (by omega))
theorem Test.par (C:Test x A T V W J z t b) (da:∂ A=0) (s:t+z<0):
 (t+z)%4=0:=by
 have tp:=C.tp
 have bp:=C.bp
 obtain ⟨eq,n⟩:=ID1 (C.tf.prod (C.zat (by omega))) C.base (by omega)
 have u:At x W (ord x W):=⟨n,rfl⟩
 have w:=u.even ((C.HDf da).AHd (by omega))
 omega
theorem Test.Ya (C:Test x A T V W J z t b) (da:∂ A=0) (u:3<=t+min z 0) (v:3<=b):
 Ge x (∂ V) 1:=by
 have e:Ge x (∂ W) 1:=C.wlo.diff (by omega)
 rw[C.wf,ufR,ufR,da,zero_add] at e
 exact e.cancel (C.jf.diff (by omega))
theorem Test.logA (C:Test x A T V W J z t b) (da:∂ A≠0):
 min 0 ((min b (t+min z 0)+1)/2-1)-z<=ord x (∂ A/A):=by
 have e:=C.wlo.diff (j:=min 0 ((min b (t+min z 0)+1)/2-1)) (by omega)
 rw[C.wf,ufR,ufR] at e
 have h:=(e.transp (C.zf.AHd (by omega))).cancel (C.jf.diff (by omega))
 rw[AOi _ da C.af.1,C.af.2]
 have:=h.low da
 omega
theorem Test.der2 (C:Test x A T V W J z t b):
 Ge x (∂ T*V+T*∂ V) (b-1):=by
 have h:Ge x (∂ (W^2+T*V)) (b-1):=C.base.diff (by omega)
 rwa [ufR,uhJ,zero_add,ugO] at h
theorem Test.logT (C:Test x A T V W J z t b) (dt:∂ T≠0) (s:z<0):
 min (b-1) t-z-t<=ord x (∂ T/T):=by
 have a:=C.der2.AHd (min_le_left (b-1) t)
 have h:=(a.cancel ((C.tf.ge.prod C.zf).AHd (by omega))).left (C.zat s)
 rw[AOi _ dt C.tf.1,C.tf.2]
 have:=h.low dt
 omega
theorem Test.markT (C:Test x A T V W J z t b) (dt:∂ T=0) (hi:t+2<=b):
 Ge x (∂ V) 1:=by
 have e:=C.der2
 rw[dt,zero_mul,zero_add,mul_comm] at e
 exact (e.left C.tf).AHd (by omega)
end Jet60
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitBetaCorr60
section UnitBetaStep60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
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
local notation "∂" => Ou
attribute [local irreducible] LY
namespace Jet60
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
variable {x:F} {f g h:FractionRing F[X]} {i j k:ℤ}
variable {A T V W J R U:FractionRing F[X]} {z t b:ℤ}
set_option linter.unusedSectionVars false
theorem Ge.deven (v:Ge x f i) (m:i%2=0):Ge x (∂ f) i:=by
 by_cases a:∂ f=0
 .exact Or.inl a
 have n:f≠0:=by intro z;rw[z] at a;exact a (by simpa using (uhJ (0:Q)))
 have d:=ugV x n a
 have h:=v.low n
 right
 omega
theorem Test.shift (C:Test x A T V W J z t b) (da:∂ A=0)
 (sq:R^2=T*A) (r:2*i=t+z):
 Test x R T (V+A) (W+R) J i t b:=by
 have e:At x R i:=At.sqRoot (by rw[sq];exact C.tf.prod C.af) r.symm
 refine ⟨e,C.tf,?_,C.jf,?_,?_,C.tp,C.bp⟩
 .rw[ufR,da,add_zero];exact C.zf
 .rw[C.wf];ring
 .intro n _
  have eq:(W+R)^2+T*(V+A)=W^2+T*V:=by
   rw[add_sq,(CharTwo.two_eq_zero:(2:Q)=0),zero_mul,zero_mul,add_zero,sq,mul_add,add_add_add_comm,
    CharTwo.add_self_eq_zero,add_zero]
  rw[eq]
  exact C.base.AHd (min_le_left ..)
theorem Test.extra (C:Test x A T V W J z t b) (da:∂ A=0)
 (sq:R^2=T*A) (r:2*i=t+z)
 (u:3<=t+min i 0) (v:3<=b) (dr:∂ R=0):
 Ge x (∂ V) 1:=by
 have a:=(C.shift da sq r).Ya dr u v
 rwa [ufR,da,add_zero] at a
theorem Test.AOM (C:Test x A T V W J (-4) 4 6) (da:∂ A=0) (dt:∂ T=0)
 (sq:R^2=T*A) (dr:∂ R≠0):2<=ord x (∂ R/R):=by
 have D:=C.shift da sq (i:=0) (by decide)
 have e:=C.base.deven (by decide)
 rw[ufR,uhJ,zero_add,ugO,
   dt,zero_mul,zero_add,mul_comm] at e
 have dv:Ge x (∂ (V+A)) 2:=by rw[ufR,da,add_zero];exact e.left C.tf
 have w:=D.wlo.deven (by decide)
 rw[D.wf,ufR,ufR R J] at w
 have b:Ge x (∂ R) 2:=(w.transp dv).cancel (C.jf.deven (by decide))
 rw[AOi _ dr D.af.1,D.af.2,sub_zero]
 exact b.low dr
end Jet60
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitBetaStep60
section UnitBetaTape60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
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
local notation "∂" => Ou
attribute [local irreducible] LY
namespace Jet60
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
variable {x:F} {f g h:FractionRing F[X]} {i j k:ℤ}
variable {A T V W J R U:FractionRing F[X]} {z t b:ℤ}
set_option linter.unusedSectionVars false
structure B1u (A T:Q) where
 R:Q
 U:Q
 j:ℕ
 Kw:j<=4
 a:j=0→∂ A≠0
 az:1<=j→∂ A=0
 s:j=1→∂ T≠0
 sz:2<=j→∂ T=0
 rr:2<=j->R^2=T*A
 r:j=2→∂ R≠0
 rz:3<=j→∂ R=0
 uu:3<=j->U^2=T*R
 u:j=3→∂ U≠0
 uz:4<=j→∂ U=0
theorem BEy (A T:Q):Nonempty (B1u A T):=by
 by_cases a:∂ A=0
 .by_cases s:∂ T=0
  .obtain ⟨R,rs⟩:=(uh9 (T*A)).mp (by
    rw[ugO,s,a,zero_mul,mul_zero,add_zero])
   by_cases r:∂ R=0
   .obtain ⟨U,us⟩:=(uh9 (T*R)).mp (by
     rw[ugO,s,r,zero_mul,mul_zero,add_zero])
    by_cases u:∂ U=0
    .exact ⟨⟨R,U,4,by decide,by simp,fun _=>a,by simp,fun _=>s,fun _=>rs.symm,by simp,
      fun _=>r,fun _=>us.symm,by simp,fun _=>u⟩⟩
    .exact ⟨⟨R,U,3,by decide,by simp,fun _=>a,by simp,fun _=>s,fun _=>rs.symm,by simp,
      fun _=>r,fun _=>us.symm,fun _=>u,by simp⟩⟩
   .exact ⟨⟨R,0,2,by decide,by simp,fun _=>a,by simp,fun _=>s,fun _=>rs.symm,
     fun _=>r,by simp,by simp,by simp,by simp⟩⟩
  .exact ⟨⟨0,0,1,by decide,by simp,fun _=>a,fun _=>s,by simp,by simp,by simp,
    by simp,by simp,by simp,by simp⟩⟩
 exact ⟨⟨0,0,0,by decide,fun _=>a,by simp,by simp,by simp,by simp,by simp,by simp,by simp,
   by simp,by simp⟩⟩
noncomputable def B1u.MO (D:B1u A T) (x:F):ℤ:=
 if D.j=0 then ord x (∂ A/A) else if D.j=1 then ord x (∂ T/T) else
 if D.j=2 then ord x (∂ D.R/D.R) else if D.j=3 then ord x (∂ D.U/D.U) else 0
theorem B1u.f0 (D:B1u A T) (h:D.j=0):D.MO x=ord x (∂ A/A):=by simp[MO,h]
theorem B1u.f1 (D:B1u A T) (h:D.j=1):D.MO x=ord x (∂ T/T):=by simp[MO,h]
theorem B1u.f2 (D:B1u A T) (h:D.j=2):D.MO x=ord x (∂ D.R/D.R):=by simp[MO,h]
theorem B1u.f3 (D:B1u A T) (h:D.j=3):D.MO x=ord x (∂ D.U/D.U):=by simp[MO,h]
theorem B1u.f4 (D:B1u A T) (h:D.j=4):D.MO x=0:=by simp[MO,h]
structure DEW (j:ℕ) (z t φ:ℤ):Prop where
 Kw:j<=4
 a:j=0-> -(z%2)<=φ
 az:1<=j->z%2=0
 s:j=1-> -(t%2)<=φ
 sz:2<=j→t%2=0
 r:j=2-> -(((z+t)/2)%2)<=φ
 rz:3<=j->((z+t)/2)%2=0
 u:j=3-> -((((z+t)/2+t)/2)%2)<=φ
 uz:4<=j->(((z+t)/2+t)/2)%2=0
 GpU:j=4->φ=0
theorem DEW.pair68 {j:ℕ} {z t φ:ℤ} (f:DEW j z t φ) (hj:j<=2):
    -1<=φ/\ (z % 2=0 ->(z+t) % 4=0 ->0<=φ):=by
  have a:=f.a
  have s:=f.s
  have r:=f.r
  constructor
  . omega
  . intro hz ht
    lia
theorem uuP {j:ℕ} (hj:1<=j/\ j<=2):j=1 \/j=2:=by omega
theorem B1u.fl (D:B1u A T) (h:At x A z) (p:At x T t):
 DEW D.j z t (D.MO x):=by
 have hR (m:2<=D.j):At x D.R ((z+t)/2):=by
  have f:At x (D.R^2) (t+z):=by rw[D.rr m];exact p.prod h
  obtain ⟨c,n⟩:=f.root 2 (by decide)
  exact ⟨n,by omega⟩
 have hU (m:3<=D.j):At x D.U (((z+t)/2+t)/2):=by
  have f:At x (D.U^2) (t+(z+t)/2):=by rw[D.uu m];exact p.prod (hR (by omega))
  obtain ⟨c,n⟩:=f.root 2 (by decide)
  exact ⟨n,by omega⟩
 refine ⟨D.Kw,?_,?_,?_,?_,?_,?_,?_,?_,D.f4⟩
 .intro c;rw[D.f0 c,<-h.2];exact HCj _ h.1 (D.a c)
 .intro c;exact h.even (Or.inl (D.az c))
 .intro c;rw[D.f1 c,<-p.2];exact HCj _ p.1 (D.s c)
 .intro c;exact p.even (Or.inl (D.sz c))
 .intro c
  have d:=hR c.ge
  rw[D.f2 c,<-d.2]
  exact HCj _ d.1 (D.r c)
 .intro c;exact (hR (by omega)).even (Or.inl (D.rz c))
 .intro c
  have d:=hU c.ge
  rw[D.f3 c,<-d.2]
  exact HCj _ d.1 (D.u c)
 .intro c;exact (hU (by omega)).even (Or.inl (D.uz c))
theorem DEW.shift {j:ℕ} {φ n:ℤ}
 (h:DEW j (z-24*n) (t-16*n) φ):DEW j z t φ:=by
 have a:(z-24*n)%2=z%2:=by omega
 have e:(t-16*n)%2=t%2:=by omega
 have r:((z-24*n+(t-16*n))/2)%2=((z+t)/2)%2:=by omega
 have u:(((z-24*n+(t-16*n))/2+(t-16*n))/2)%2=(((z+t)/2+t)/2)%2:=by omega
 obtain ⟨c,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩:=h
 rw[a] at x1 x2
 rw[e] at x3 x4
 rw[r] at x5 x6
 rw[u] at x7 x8
 exact ⟨c,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩
theorem DEW.AUr {j:ℕ} {φ:ℤ} (h:DEW j 0 0 φ):0<=φ:=by
 rcases h with ⟨c,v,_,w,_,p,_,q,_,k⟩
 norm_num at v w p q
 omega
theorem IBV (f:G) (df:∂ f≠0) (K4:Finset L)
 (support:∀ x∉K4,0<=ord x (∂ f/f)):(∑ x∈K4,ord x (∂ f/f))<=0:=by
 have nf:f≠0:=by intro z;rw[z] at df;exact df (by simpa using uhJ (0:G))
 let g:=∂ f/f
 let V:=K4 ∪ ((ratModel g).num.roots.toFinset ∪ (ratModel g).denom.roots.toFinset)
 have h:(∑ x∈V,ord x g)<= -1:=by
  rw[ujp _ _ (Finset.subset_union_left.trans Finset.subset_union_right)
   (Finset.subset_union_right.trans Finset.subset_union_right)]
  exact utG nf df
 exact (Finset.sum_le_sum_of_subset_of_nonneg (s:=K4) (t:=V) Finset.subset_union_left
  (fun x _=>support x)).trans (h.trans (by decide))
theorem B1u.sum {A T:G} (D:B1u A T) (K4:Finset L)
 (support:∀ x∉K4,0<=D.MO x):(∑ x∈K4,D.MO x)<=0:=by
 have u:=D.Kw
 interval_cases h:D.j
 .simp only[D.f0 h] at support ⊢;exact IBV _ (D.a h) _ support
 .simp only[D.f1 h] at support ⊢;exact IBV _ (D.s h) _ support
 .simp only[D.f2 h] at support ⊢;exact IBV _ (D.r h) _ support
 .simp only[D.f3 h] at support ⊢;exact IBV _ (D.u h) _ support
 .simp[D.f4 h]
end Jet60
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitBetaTape60
section UnitBetaPolar63
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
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
local notation "∂" => Ou
attribute [local irreducible] LY
namespace Jet60
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
variable {x:F} {f g h:FractionRing F[X]} {i j k:ℤ}
variable {A T V W J R U:FractionRing F[X]} {z t b:ℤ}
set_option linter.unusedSectionVars false
theorem Test.AE6 (C:Test x A T V W J z t b):
 (z<0->z%2=0)/\(t+z<0->(t+z)%2=0):=by
 have t0:=C.tp
 have b0:=C.bp
 constructor
 .intro s;exact (C.zat s).even (C.zf.AHd s.le)
 .intro s
  obtain ⟨h,_⟩:=ID1 (C.tf.prod (C.zat (by omega))) C.base (by omega)
  omega
theorem Test.near0 (C:Test x A T V W J (-4) 4 3) (D:B1u A T) (hi:3<=D.j):
 Ge x (∂ V) 1:=
 C.extra (D.az (by omega)) (D.rr (by omega)) (i:=0) (by decide)
  (by decide) (by decide) (D.rz hi)
theorem Test.logarithm (C:Test x A T V W J z t b) (d:∂ A≠0)
 (hz:z<0) (hm:1<=b\/t+z<0):
 -z<=ord x (∂ A/A)\/t+z<=2*(ord x (∂ A/A)+z+1):=by
 have h:=C.logA d
 have p:=C.bp
 omega
theorem Test.pulse (C:Test x A T V W J z t b) (d:∂ A≠0) (hz:z<= -2) (ht:2<=t):
 (-z)/2<=ord x (∂ A/A):=by
 have h:=C.logA d
 have lo:=C.bp
 omega
theorem Test.last (C:Test x A T V W J z t b) (d:∂ A≠0) (hz:z<= -2) (ht:2<=t):
 (if 0<=t+z then -z else (t-z)/2-1)<=ord x (∂ A/A):=by
 have tp:=C.tp
 have h:=C.logA d
 have lo:=C.bp
 split_ifs
 .have u:Ge x (∂ W) 0:=C.wlo.diff (by omega)
  rw[C.wf,ufR,ufR] at u
  have v:=((u.transp C.zf).cancel (C.jf.diff (by omega))).low d
  rw[AOi _ d C.af.1,C.af.2]
  omega
 omega
def AIO (z t:ℤ):ℤ:=(z+t)/2
def BbH (z t:ℤ):ℤ:=(AIO z t+t)/2
structure BNf (j:ℕ) (a z t φ:ℤ) (Ya:Prop):Prop where
 A:j=0->z<0->1<=a\/t+z<0-> -z<=φ\/t+z<=2*(φ+z+1)
 par:1<=j→t+z<0->(t+z)%4=0
 PeX:1<=j->2<=a->3<=t->3<=t+z->Ya
 C1H:j=1->z<0->3*a>=2*t+3-> -z<=φ
 C2e:j=1->1<=a→t+z<0-> -z-t<=φ
 tip:2<=j->5<=a->3*a>=2*t+3->z<= -5->Ya
 second:j=2->AIO z t<= -2->2<=t->(-AIO z t)/2<=φ
 odd:3<=j→t+AIO z t<0->(t+AIO z t)%4=0
 plus:3<=j->2<=a->3<=t->3<=t+AIO z t->Ya
 AYb:j=3->BbH z t<= -2->2<=t->(if 0<=t+BbH z t then-BbH z t else (t-BbH z t)/2-1)<=φ
 ABc:4<=j→t+BbH z t<0->(t+BbH z t)%4=0
 higher:4<=j->2<=a->3<=t->3<=t+BbH z t->Ya
theorem Test.AJO (C:Test x A T V W J z t b) (D:B1u A T) (a:ℤ)
 (b1:1<=a->1<=b) (b2:2<=a->3<=b) (b3:z<0->3*a>=2*t+3→t+2<=b):
 BNf D.j a z t (D.MO x) (Ge x (∂ V) 1):=by
 have tp:=C.tp
 have fl:=D.fl C.af C.tf
 have stage2 (h:2<=D.j):
   Test x D.R T (V+A) (W+D.R) J (AIO z t) t b:=
  C.shift (D.az (by omega)) (D.rr h) (by
   have p:=fl.az (by omega)
   have q:=fl.sz h
   unfold AIO;omega)
 have stage3 (h:3<=D.j):
   Test x D.U T (V+A+D.R) (W+D.R+D.U) J (BbH z t) t b:=
  (stage2 (by omega)).shift (D.rz h) (D.uu h) (by
   have p:=fl.rz h
   have q:=fl.sz (by omega)
   unfold BbH AIO;omega)
 refine ⟨?_,fun h=>C.par (D.az h),?_,?_,?_,?_,?_,fun h=>(stage2 (by omega)).par (D.rz h),
  ?_,?_,fun h=>(stage3 (by omega)).par (D.uz h),?_⟩
 .intro h hz he
  rw[D.f0 h]
  exact C.logarithm (D.a h) hz (he.imp_left b1)
 .intro h ha ht hz
  exact C.Ya (D.az h) (by omega) (b2 ha)
 .intro h hz ha
  rw[D.f1 h]
  have l:=C.logT (D.s h) hz
  have m:=b3 hz ha
  omega
 .intro h ha hz
  rw[D.f1 h]
  have l:=C.logT (D.s h) (by omega)
  have m:=b1 ha
  omega
 .intro h _ ha z1
  exact C.markT (D.sz h) (b3 (by omega) ha)
 .intro h hz ht
  rw[D.f2 h]
  exact (stage2 h.ge).pulse (D.r h) hz ht
 .intro h ha ht hz
  have v:=(stage2 (by omega)).Ya (D.rz h) (by omega) (b2 ha)
  rwa [ufR,D.az (by omega),add_zero] at v
 .intro h hz ht
  rw[D.f3 h]
  exact (stage3 h.ge).last (D.u h) hz ht
 .intro h ha ht hz
  have u:=(stage3 (by omega)).Ya (D.uz h) (by omega) (b2 ha)
  rwa [ufR,ufR,D.az (by omega),D.rz (by omega),add_zero,add_zero] at u
def ufA (a ρ τ y t:ℤ):ℤ:=
 min ((3*a+1)/2) (min ((4*a+3*y+4*ρ+1)/2) (t+4*τ-y-max 0 (-(a+y+ρ-2*τ))))
def AT2 (z t b:ℤ):ℤ:=min 0 ((min b (t+min z 0)+1)/2-1)-z
structure Iqv (l:ℕ) (a H ρ τ y t φ:ℤ):Prop where
 zero:l=0->AT2 (a+y+ρ-2*τ) t (ufA a ρ τ y t)<=φ
 one:l=1→a+y+ρ-2*τ<0->min (ufA a ρ τ y t-1) t-(a+y+ρ-2*τ)-t<=φ
 two:l=2->AT2 (AIO (a+y+ρ-2*τ) t) t (ufA a ρ τ y t)<=φ
 three:l=3->AT2 (BbH (a+y+ρ-2*τ) t) t (ufA a ρ τ y t)<=φ
 Kw:2<=l→a<4*(2*τ-ρ-y)→a-H-y<2*(2*τ-ρ-y)->8*a+20*ρ-8*τ+12*y<4*a->
  4*(ufA a ρ τ y t-1-t)<=8*a+20*ρ-8*τ+12*y
 Cym:3<=l→a<4*(2*τ-ρ-y)→a-H-y<2*(2*τ-ρ-y)->8*a+20*ρ-8*τ+12*y<4*a->
  8*a+20*ρ-8*τ+12*y<8->3<=ufA a ρ τ y t->3<=t->3<=t+AIO (a+y+ρ-2*τ) t->False
 stop:4<=l→a<4*(2*τ-ρ-y)→a-H-y<2*(2*τ-ρ-y)->8*a+20*ρ-8*τ+12*y<4*a->
  8*a+20*ρ-8*τ+12*y<8->3<=ufA a ρ τ y t->3<=t->3<=t+BbH (a+y+ρ-2*τ) t->False
end Jet60
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
section
structure YC (k l:ℕ) (a H ρ τ y t φ i m:ℤ):Prop where
 kind:k<=4
 ha:0<=a
 ht:0<=τ
 ADk:2*t=a+H+y
 nn:0<=i
 mn:0<=m
 one:k=1->2<=a->1<=H->4<=τ->1<=i
 two:k=2->1<=a->1<=H->8<=τ->1<=i
 node:k<=3->y=if 0<τ then 1 else 0
 low:k<=1-> -1<=H
 mid:2<=k->0<=H
 z:k=0->
  (-12<=8*a+20*ρ-8*τ)/\
  ((τ=0/\a<=8*a+20*ρ-8*τ+13)\/(0<τ/\(a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16)))
 o:k=1->
  (-8<=8*a+20*ρ-8*τ)/\
  ((τ=0/\a<=8*a+20*ρ-8*τ+11)\/(0<τ/\(a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+12)))/\
  (8*a+20*ρ-8*τ= -8->0<τ/\a+1<=H)/\
  (8*a+20*ρ-8*τ= -4->(τ=0→a=7->5<=H)/\(τ=4→a=1->1<=H))/\
  (τ=2→a=2->8*a+20*ρ-8*τ=0->H≠ -1)
 d:k=2->
  (0<=8*a+20*ρ-8*τ)/\
  ((τ=0/\a<=8*a+20*ρ-8*τ)\/(0<τ/\(a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H-4)))/\
  (8*a+20*ρ-8*τ=0->(0<τ→a+1<=H)/\(τ=0→a=0))/\
  (τ=4->8*a+20*ρ-8*τ=4→a%2=1->1<=H)/\
  (τ=2\/τ=4->ρ=0->8*a+20*ρ-8*τ=8->H≠0)/\
  (8*a+20*ρ-8*τ=0->τ=4→a≠4)
 tri:k=3->
  (16<=8*a+20*ρ-8*τ)/\a=1/\
  (τ=4->8*a+20*ρ-8*τ=16->H≠0)
 out:k=4->
  (0<=y/\y<=1)/\(0<τ->y=0)/\(0<=8*a+20*ρ-8*τ)/\
  (τ=0→a%2=1->1<=8*a+20*ρ-8*τ)/\
  (a<=8*a+20*ρ-8*τ+3*y\/4*a<=8*a+20*ρ-8*τ+4*H)/\
  (0<τ->8*a+20*ρ-8*τ=0→a<=H/\(a%2=1->ρ<= -2/\8*τ<=3*a))/\
  (τ=2->8*a+20*ρ-8*τ=4->1<=H)/\
  (τ=4→a=2->ρ=1->H≠0)/\
  (τ=4→a=4->ρ=0->H≠6)
 extra:k=4->
  (τ=1->8*a+20*ρ-8*τ=4->H≠0)/\
  (τ=2->8*a+20*ρ-8*τ=8→a=8->H≠0)/\
  (8*a+20*ρ-8*τ=0->τ=0→a=0)/\
  (8*a+20*ρ-8*τ=0→a=H->2<=l→l<=4->8<=τ->3<=a->False)/\
  (8*a+20*ρ-8*τ=0→a=H->3<=l→l<=4->τ=32→a=2->False)/\
  (l=0->8*a+20*ρ-8*τ=0->8<=τ->0<a→a+y+ρ-2*τ<0->
    -(a+y+ρ-2*τ)<=φ\/t+(a+y+ρ-2*τ)<=2*(φ+(a+y+ρ-2*τ)+1))
 fl:l<=4->DEW l (a+y+ρ-2*τ) t φ
 UZ:k=1->τ=4→a=3->ρ=0->H=4->3<=l→l<=4->1<=m
 Ov:k=4->τ=4→a=4->ρ=0->H=4→l<=2->3<=φ/\l≠2
 deep:k=4->τ=16→a=6->ρ=4→l=0->3<=φ
 AJO:l<=4->8<=τ->((k=1/\8*a+20*ρ-8*τ= -8)\/(k=2/\8*a+20*ρ-8*τ=0))->
  BNf l a (a+y+ρ-2*τ) t φ (a<=1\/(k=1/\1<=m))
 FJ1:k=4->
   (∃ θ γ u:ℤ,ubQ.DOz a H ρ τ y θ γ u)/\
   (τ=0->ρ<0->ubQ.DY2 a H ρ y)
 AP9:k=2->τ=4→a=2->ρ=1->H=1→l<=2→l=0/\2<=φ
 C6l:k=1->τ=8→a=1->ρ=3->H=0->False
 LPx:k=4→l=1->τ=8→a=8->ρ=0->H=8->8<=φ
 GYx:k<=3->∃ θ γ u:ℤ,ubQ.CGy k a H ρ τ y θ γ u
 HR7:k=4→l=0->τ=4→a=5->ρ=0->H=1->0<=φ
 A9G:l<=4->8<=τ->Iqv l a H ρ τ y t φ
end
section
structure lK where
 d:ℤ
 b:ℤ
 a:ℤ
 y:ℤ
 t:ℤ
 e:ℤ
 f:ℤ
structure SK where
 z:ℤ
 o:ℤ
 v:ℤ
 den:ℤ
 i:ℤ
 e:ℤ
 m:ℤ
def lK.eval (p:lK) (D H a y τ ex φ:ℤ):ℤ:=
 p.d*D+p.b*H+p.a*a+p.y*y+p.t*τ+p.e*ex+p.f*φ
def SK.node (r:SK) (k:ℕ):ℤ:=
 (if k=0 then r.z else 0)+(if k=1 then r.o else 0)-(if k=3 then r.v else 0)
def SK.pen (r:SK) (k:ℕ) (a:ℤ):ℤ:=if k=2/\1<=a then r.e else 0
def Check (p:lK) (r:SK) (h:ℤ) (l:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},YC k l a H ρ τ y t φ i m ->h∣τ ->
 r.den*(a%2)+r.pen k a<=
 p.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-h)) φ+r.node k+(r.i*i+r.m*m)
def SK.total (r:SK) (Age n0 n1 v den E i m:ℤ):Prop:=
 r.den*den+r.e*E<=Age+(r.z*n0+r.o*n1-r.v*v)+(r.i*i+r.m*m)
def SK.RA (r:SK) (X7 W n0 n1 v den E i m:ℤ):Prop:=
 X7*262144+10000000+r.den*den<=4000000*W+r.z*n0+r.o*n1-r.v*v+r.i*i+r.m*m-r.e*E
structure Bounds (W A R H Ws S U C B:ℤ):Prop where
 hm:H<=W-2
 hu:8*A+20*R+S-8*U<=8*W-24
 hy:Ws=S
 he:8*U<=S
 hc:8*C<=8*U+S
 hn:0<=U
 hb:B<=0
 alt:A+4*R<=W-4\/3*A+8*R+S-8*U<=3*W-8
def low (small:Bool):SK:=
 ⟨6872758,3373011,3992945,872902,if small then 69876 else 139752,124143,if small then 293490 else 586980⟩
def Avx:SK:=⟨7150967,3537957,3881737,820237,148104,72677,912789⟩
def GBt:SK:=⟨6907481,3392191,3594175,871237,146630,120513,734600⟩
def AFX:SK:=⟨9137948,4568440,4503680,432288,0,0,0⟩
def Total (h:ℤ) (l:ℕ) (W n0 n1 v den E i m:ℤ):Prop:=
 ∃ A R H Ws S U C B:ℤ,Bounds W A R H Ws S U C B/\
  ∀ (p:lK) (r:SK),Check p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m
end
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ
theorem YC.uv5 {k l:ℕ} {a H ρ τ y t φ i m:ℤ}
    (s:YC k l a H ρ τ y t φ i m) (hk:k<=3) (pos:0<τ):
    4*a<=8*a+20*ρ-8*τ+4*H+16-4*uhx k \/
    a+16*τ+3*H<=8*a+20*ρ-8*τ+13-2*uhx k \/
    3*a+32*τ<=8*a+20*ρ-8*τ+20-5*ufX k:=by
  obtain ⟨θ,γ,u,B⟩:=s.GYx hk
  have one:y=1:=(s.node hk).trans (if_pos pos)
  have wr:=B.CWK
  have eq:=B.Bow
  by_cases h:a-4*u<=a+3+y+4*ρ-8*τ
  .left;lia
  by_cases r:1+H-2*u<=a+3+y+4*ρ-8*τ
  .right;left;lia
  have ct:=(B.EpP (a+3+y+4*ρ-8*τ)
    (Or.inr (Or.inr ⟨rfl,lt_of_not_ge h,lt_of_not_ge r⟩))).1
  right;right;omega
theorem YC.umi {l:ℕ} {a H ρ τ y t φ i m:ℤ}
    (s:YC 2 l a H ρ τ y t φ i m) (pos:0<τ):
    4*a<=8*a+20*ρ-8*τ+4*H-4 \/
    a+16*τ+3*H<=8*a+20*ρ-8*τ+3 \/
    3*a+32*τ<=8*a+20*ρ-8*τ+5:=by
  have h:=s.uv5 (by decide) pos
  norm_num [uhx,ufX] at h
  omega
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end UnitBetaPolar63
section UnitBetaLocal64u0x8hi
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 8500000
theorem RsM {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=0):
 820237*(a%2)<=479922*(8*a+20*ρ-8*τ)+260671*H-100047*a+446573*y-280000*τ+379395*φ+7150967+148104*i+912789*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,OJ⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (OB jl)
 have pl:=f.a jl
 have AHd:-1<=φ:=OB pl
 by_cases zero:τ=0
 . subst τ;grind -ring (liaSteps:=30000)
 have Qm:8<=τ:=OD dv ht zero
 rw [ite_eq_left (by clear * - Qm;omega:0<τ)] at hy
 have ZI:=s.A9G (OB jl) Qm
 have RA:=ZI.zero jl
 simp only [AT2,ufA,BbH,AIO] at RA
 by_cases low:8*a+20*ρ-8*τ= -12
 . grind -ring (liaSteps:=30000)
 grind -ring (liaSteps:=30000)
theorem RsN {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=0):
 820237*(a%2)<=479922*(8*a+20*ρ-8*τ)+260671*H-100047*a+446573*y-280000*τ+379395*φ+3537957+148104*i+912789*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl
 have KX:=s.one rfl
 have hy:=s.node (by decide)
 have f:=s.fl (OB jl)
 have pl:=f.a jl
 have AHd:-1<=φ:=OB pl
 by_cases zero:τ=0
 . subst τ;grind -ring (liaSteps:=30000)
 have Qm:8<=τ:=OD dv ht zero
 rw [ite_eq_left (by clear * - Qm;omega:0<τ)] at hy
 have ZI:=s.A9G (OB jl) Qm
 have RA:=ZI.zero jl
 simp only [AT2,ufA,BbH,AIO] at RA
 grind -ring (liaSteps:=30000)
theorem RsO {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=0):
 820237*(a%2)+(if 1<=a then 72677 else 0)<=479922*(8*a+20*ρ-8*τ)+260671*H-100047*a+446573*y-280000*τ+379395*φ+148104*i+912789*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,OJ,pos,tr1,tr2,tr3⟩:=s.d rfl
 have KX:=s.two rfl
 have hy:=s.node (by decide)
 have f:=s.fl (OB jl)
 have pl:=f.a jl
 have AHd:-1<=φ:=OB pl
 by_cases zero:τ=0
 . subst τ;grind -ring (liaSteps:=30000)
 have Qm:8<=τ:=OD dv ht zero
 rw [ite_eq_left (by clear * - Qm;omega:0<τ)] at hy
 have ZI:=s.A9G (OB jl) Qm
 have RA:=ZI.zero jl
 simp only [AT2,ufA,BbH,AIO] at RA
 grind -ring (liaSteps:=30000)
theorem RsP {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=0):
 820237*(a%2)<=479922*(8*a+20*ρ-8*τ)+260671*H-100047*a+446573*y-280000*τ+379395*φ-3881737:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (OB jl)
 have pl:=f.a jl
 have AHd:-1<=φ:=OB pl
 by_cases zero:τ=0
 . subst τ;grind -ring (liaSteps:=30000)
 have Qm:8<=τ:=OD dv ht zero
 rw [ite_eq_left (by clear * - Qm;omega:0<τ)] at hy
 have ZI:=s.A9G (OB jl) Qm
 have RA:=ZI.zero jl
 simp only [AT2,ufA,BbH,AIO] at RA
 grind -ring (liaSteps:=30000)
theorem RsQ {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=0):
 820237*(a%2)<=479922*(8*a+20*ρ-8*τ)+260671*H-100047*a+446573*y-280000*τ+379395*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (OB jl)
 have pl:=f.a jl
 have AHd:-1<=φ:=OB pl
 have extra:=s.extra rfl
 have deep:=s.deep rfl
 by_cases zero:τ=0
 . subst τ;grind -ring (liaSteps:=70000) (splits:=15)
 have Qm:8<=τ:=OD dv ht zero
 have sy:=yu (OB Qm)
 have ZI:=s.A9G (OB jl) Qm
 have RA:=ZI.zero jl
 simp only [AT2,ufA,BbH,AIO] at RA
 by_cases low:8*a+20*ρ-8*τ=0
 . grind -ring (liaSteps:=70000) (splits:=15)
 grind -ring (liaSteps:=70000) (splits:=15)
theorem Rnd {h:ℤ} {l:ℕ} (level:8∣h) (jl:l=0):
 Check ⟨479922,260671,-100047,446573,-280000,0,379395⟩ Avx h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn;have hm:=row.mn;have Kw:=row.kind
 have dw:=dvd_trans level dv
 interval_cases k
 .have c:=RsM row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];lia
 .have c:=RsN row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
 .have c:=RsO row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
 .have c:=RsP row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
 .have c:=RsQ row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
theorem SYq {W A R H Ws S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Ws S U C B)
 (AcM:∀ (p:lK) (r:SK),Check p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m)
 (level:8∣h) (jl:l=0):
 SK.RA Avx 4096637 W n0 n1 v den E i m:=by
 have data:=AcM _ _ (Rnd level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold SK.RA;simp only[SK.total,lK.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end UnitBetaLocal64u0x8hi
section UnitBetaLocal64u1x8hi
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 8500000
theorem RsR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=1):
 820237*(a%2)<=483754*(8*a+20*ρ-8*τ)+191205*H-61237*a+463341*y-280000*τ+248256*φ+7150967+148104*i+912789*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,OJ⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (OB jl)
 have pl:=f.s jl
 have AHd:-1<=φ:=OB pl
 by_cases zero:τ=0
 . subst τ;grind -ring (liaSteps:=30000)
 have Qm:8<=τ:=OD dv ht zero
 rw [ite_eq_left (by clear * - Qm;omega:0<τ)] at hy
 have ZI:=s.A9G (OB jl) Qm
 have RA:=ZI.one jl
 simp only [AT2,ufA,BbH,AIO] at RA
 by_cases low:8*a+20*ρ-8*τ= -12
 . grind -ring (liaSteps:=30000)
 grind -ring (liaSteps:=30000)
theorem RsS {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=1):
 820237*(a%2)<=483754*(8*a+20*ρ-8*τ)+191205*H-61237*a+463341*y-280000*τ+248256*φ+3537957+148104*i+912789*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl
 have KX:=s.one rfl
 have hy:=s.node (by decide)
 have f:=s.fl (OB jl)
 have pl:=f.s jl
 have AHd:-1<=φ:=OB pl
 by_cases zero:τ=0
 . subst τ;grind -ring (liaSteps:=30000)
 have Qm:8<=τ:=OD dv ht zero
 rw [ite_eq_left (by clear * - Qm;omega:0<τ)] at hy
 have ZI:=s.A9G (OB jl) Qm
 have RA:=ZI.one jl
 simp only [AT2,ufA,BbH,AIO] at RA
 grind -ring (liaSteps:=30000)
theorem RsT {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=1):
 820237*(a%2)+(if 1<=a then 72677 else 0)<=483754*(8*a+20*ρ-8*τ)+191205*H-61237*a+463341*y-280000*τ+248256*φ+148104*i+912789*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,OJ,pos,tr1,tr2,tr3⟩:=s.d rfl
 have KX:=s.two rfl
 have hy:=s.node (by decide)
 have f:=s.fl (OB jl)
 have pl:=f.s jl
 have AHd:-1<=φ:=OB pl
 by_cases zero:τ=0
 . subst τ;grind -ring (liaSteps:=30000)
 have Qm:8<=τ:=OD dv ht zero
 rw [ite_eq_left (by clear * - Qm;omega:0<τ)] at hy
 have ZI:=s.A9G (OB jl) Qm
 have RA:=ZI.one jl
 simp only [AT2,ufA,BbH,AIO] at RA
 grind -ring (liaSteps:=30000)
theorem RsU {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=1):
 820237*(a%2)<=483754*(8*a+20*ρ-8*τ)+191205*H-61237*a+463341*y-280000*τ+248256*φ-3881737:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (OB jl)
 have pl:=f.s jl
 have AHd:-1<=φ:=OB pl
 by_cases zero:τ=0
 . subst τ;grind -ring (liaSteps:=30000)
 have Qm:8<=τ:=OD dv ht zero
 rw [ite_eq_left (by clear * - Qm;omega:0<τ)] at hy
 have ZI:=s.A9G (OB jl) Qm
 have RA:=ZI.one jl
 simp only [AT2,ufA,BbH,AIO] at RA
 grind -ring (liaSteps:=30000)
theorem RsV {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=1):
 820237*(a%2)<=483754*(8*a+20*ρ-8*τ)+191205*H-61237*a+463341*y-280000*τ+248256*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (OB jl)
 have pl:=f.s jl
 have AHd:-1<=φ:=OB pl
 have az:=f.az (OB jl)
 by_cases zero:τ=0
 . subst τ;grind -ring (liaSteps:=30000)
 have Qm:8<=τ:=OD dv ht zero
 have sy:=yu (OB Qm)
 have ZI:=s.A9G (OB jl) Qm
 have RA:=ZI.one jl
 simp only [AT2,ufA,BbH,AIO] at RA
 by_cases low:8*a+20*ρ-8*τ=0
 . grind -ring (liaSteps:=30000)
 grind -ring (liaSteps:=30000)
theorem Rnf {h:ℤ} {l:ℕ} (level:8∣h) (jl:l=1):
 Check ⟨483754,191205,-61237,463341,-280000,0,248256⟩ Avx h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn;have hm:=row.mn;have Kw:=row.kind
 have dw:=dvd_trans level dv
 interval_cases k
 .have c:=RsR row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];lia
 .have c:=RsS row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
 .have c:=RsT row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
 .have c:=RsU row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
 .have c:=RsV row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
theorem SYr {W A R H Ws S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Ws S U C B)
 (AcM:∀ (p:lK) (r:SK),Check p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m)
 (level:8∣h) (jl:l=1):
 SK.RA Avx 4096637 W n0 n1 v den E i m:=by
 have data:=AcM _ _ (Rnf level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold SK.RA;simp only[SK.total,lK.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end UnitBetaLocal64u1x8hi
section UnitBetaLocal64u2x8hi
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 3200000
private theorem K3 {a ρ τ y t φ r:ℤ} (Qm:8<=τ)
 (ha:0<=a) (ht:0<=t) (y0:0<=y) (y1:y<=1) (d:-12<=8*a+20*ρ-8*τ)
 (ff:AT2 r t (ufA a ρ τ y t)<=φ):
  -r-1<=φ\/2*φ>=t-r-2:=by
 have z:=show 0<=ufA a ρ τ y t by unfold ufA;lia
 unfold AT2 at ff
 omega
private theorem K2 {l:ℕ} {a H ρ τ y t φ:ℤ} (Qm:8<=τ)
 (ha:0<=a) (he:2*t=a+H+y) (hm:-1<=H) (y0:0<=y) (y1:y<=1) (d:-12<=8*a+20*ρ-8*τ)
 (ZI:Iqv l a H ρ τ y t φ) (jl:2<=l):
  a>=4*(2*τ-ρ-y) \/a-H-y>=2*(2*τ-ρ-y) \/4*a<=8*a+20*ρ-8*τ+12*y \/
  2*(3*a-2*t-2)<=8*a+20*ρ-8*τ+12*y \/
  2*(4*a+3*y+4*ρ-2*t-2)<=8*a+20*ρ-8*τ+12*y \/
  4*(4*τ-y-max 0 (-(a+y+ρ-2*τ))-1)<=8*a+20*ρ-8*τ+12*y:=by
 by_contra! n
 obtain ⟨na,nh,nl,nu,nv,nw⟩:=n
 have q:=ZI.Kw jl na nh nl
 unfold ufA at q
 omega
theorem RsW {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=2):
 820237*(a%2)<=470702*(8*a+20*ρ-8*τ)+458345*H-223961*a+389106*y-331465*τ+55538*max 0 (τ-8)+770004*φ+7150967+148104*i+912789*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,OJ⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (OB jl)
 have pl:=f.r jl
 have AHd:-1<=φ:=OB pl
 by_cases zero:τ=0
 . subst τ;grind -ring (liaSteps:=30000)
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have Qm:8<=τ:=OD dv ht zero
 rw[ite_eq_left (by clear * - Qm;omega:0<τ)] at hy
 rcases OJ with ⟨z,_⟩|⟨_,OJ⟩
 . exact (zero z).elim
 have ZI:=s.A9G (OB jl) (OB Qm)
 have ht0:0<=t:=OE tt ha mh hy
 have dd:-12<=8*a+20*ρ-8*τ:=OB d
 have py:0<=y:=OB hy
 have yy:y<=1:=OB hy
 have RA:=K3 (OB Qm) ha ht0 py yy dd (ZI.two jl)
 simp only [AIO] at RA
 have hh:=K2 (OB Qm) ha tt (OB mh) py yy dd ZI (OB jl)
 by_contra! no
 have ab:4*a<=8*a+20*ρ-8*τ+12*y \/2*a<=2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy AHd no hh Qm d OJ
  lia
 clear * - ha tt mh hn mn hy AHd no Qm d OJ ab RA az sz dv
 by_cases odd74:a%2=0<;>first | lia | grind -ring (liaSteps:=30000)
theorem RsX {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=2):
 820237*(a%2)<=470702*(8*a+20*ρ-8*τ)+458345*H-223961*a+389106*y-331465*τ+55538*max 0 (τ-8)+770004*φ+3537957+148104*i+912789*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl
 have KX:=s.one rfl
 have hy:=s.node (by decide)
 have f:=s.fl (OB jl)
 have pl:=f.r jl
 have AHd:-1<=φ:=OB pl
 by_cases zero:τ=0
 . subst τ;grind -ring (liaSteps:=30000)
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have Qm:8<=τ:=OD dv ht zero
 rw[ite_eq_left (by clear * - Qm;omega:0<τ)] at hy
 rcases OJ with ⟨z,_⟩|⟨_,OJ⟩
 . exact (zero z).elim
 have ZI:=s.A9G (OB jl) (OB Qm)
 have ht0:0<=t:=OE tt ha mh hy
 have dd:-12<=8*a+20*ρ-8*τ:=OB d
 have py:0<=y:=OB hy
 have yy:y<=1:=OB hy
 have RA:=K3 (OB Qm) ha ht0 py yy dd (ZI.two jl)
 simp only [AIO] at RA
 have hh:=K2 (OB Qm) ha tt (OB mh) py yy dd ZI (OB jl)
 by_contra! no
 have ab:4*a<=8*a+20*ρ-8*τ+12*y \/2*a<=2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy AHd no hh Qm d OJ
  lia
 by_cases de:8*a+20*ρ-8*τ= -8
 . have hH:=(pos de).2
   have AJO:=s.AJO (OB jl) (OB Qm) (by lia)
   have top:τ<=47:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de Qm; rcases ab with ab|ab <;> rcases RA with RA|RA <;> (first|lia|omega)
   have A4W:τ=8\/τ=16\/τ=24\/τ=32\/τ=40:=OD top Qm dv
   have he:=AJO.second jl
   unfold AIO at he
   rcases A4W with rfl|rfl|rfl|rfl|rfl
   . have am:a<=9:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=7:=OD de az hy
     have span:a=7:=OD am ha res
     clear * - span ha tt mh hn mn hy AHd no ab RA hH de sz pl he KX
     rcases span with rfl;lia
   . have am:a<=2:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=5:=OD de az hy
     exact OD ha am res
   . have am:a<=1:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=3:=OD de az hy
     exact OD ha am res
   . have am:a<=0:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=1:=OD de az hy
     exact OD ha am res
   . have am:a<=0:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=9:=OD de az hy
     exact OD ha am res
 have ge8: -4<=8*a+20*ρ-8*τ:=OC d de
 by_cases de:8*a+20*ρ-8*τ= -4
 . have hH:=OJ
   have top:τ<=15:=by
    clear * - ha tt mh hn mn hy AHd no ab RA hH de Qm dv az sz
    rw [max_eq_right (by omega:0<=τ-8)] at no
    rcases ab with ab|ab<;>rcases RA with RA|RA<;>grind -ring (liaSteps:=30000)
   have A4W:τ=8:=OD top Qm dv
   rcases A4W with rfl
   . have am:a<=7:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=0:=OD de az hy
     have span:a=0:=OD am ha res
     clear * - span ha tt mh hn mn hy AHd no ab RA hH de sz pl KX
     rcases span with rfl;lia
 have D69:0<=8*a+20*ρ-8*τ:=OC ge8 de
 clear * - ha tt mh hn mn hy AHd no Qm D69 OJ ab RA
 lia
theorem RsY {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=2):
 820237*(a%2)+(if 1<=a then 72677 else 0)<=470702*(8*a+20*ρ-8*τ)+458345*H-223961*a+389106*y-331465*τ+55538*max 0 (τ-8)+770004*φ+148104*i+912789*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,OJ,pos,tr1,tr2,tr3⟩:=s.d rfl
 have KX:=s.two rfl
 have hy:=s.node (by decide)
 have f:=s.fl (OB jl)
 have pl:=f.r jl
 have AHd:-1<=φ:=OB pl
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 by_cases zero:τ=0
 . subst τ
   simp only [if_neg (by decide:¬ (0:ℤ)<0)] at hy
   subst y
   have EXa:a<=8*a+20*ρ:=OB OJ
   by_cases many73:8<=8*a+20*ρ
   . clear * - many73 EXa ha mh AHd hn mn
     lia
   have K7:8*a+20*ρ=0 \/ 8*a+20*ρ=4:=by clear * - d many73;lia
   obtain h|h:=K7
   . have aa:a=0:=OD ha h EXa
     subst a
     have rr:ρ=0:=OB h
     subst ρ
     clear * - tt mh pl sz hn mn
     by_cases high73:2<=H<;>lia
   . have aa:a=3:=by clear * - ha h EXa;lia
     clear * - h aa tt mh AHd hn mn
     lia
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have Qm:8<=τ:=OD dv ht zero
 rw[ite_eq_left (by clear * - Qm;omega:0<τ)] at hy
 rcases OJ with ⟨z,_⟩|⟨_,OJ⟩
 . exact (zero z).elim
 have ZI:=s.A9G (OB jl) (OB Qm)
 have ht0:0<=t:=OE tt ha mh hy
 have dd:-12<=8*a+20*ρ-8*τ:=OB d
 have py:0<=y:=OB hy
 have yy:y<=1:=OB hy
 have RA:=K3 (OB Qm) ha ht0 py yy dd (ZI.two jl)
 simp only [AIO] at RA
 have hh:=K2 (OB Qm) ha tt (OB mh) py yy dd ZI (OB jl)
 by_contra! no
 have ab:4*a<=8*a+20*ρ-8*τ+12*y \/2*a<=2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy AHd no hh Qm d OJ
  lia
 by_cases de:8*a+20*ρ-8*τ=0
 . have hH:=(pos de).1 (OB Qm)
   have AJO:=s.AJO (OB jl) (OB Qm) (by lia)
   have top:τ<=39:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de Qm; rcases ab with ab|ab <;> rcases RA with RA|RA <;> (first|lia|omega)
   have A4W:τ=8\/τ=16\/τ=24\/τ=32:=OD top Qm dv
   have he:=AJO.second jl
   unfold AIO at he
   rcases A4W with rfl|rfl|rfl|rfl
   . have am:a<=11:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=3:=OD de az hy
     have span:a=3:=OD am ha res
     have K5:=ZI.two jl
     unfold AIO AT2 ufA at K5
     have Euf:4<=H/\(H=4->3<=φ)/\(H=8->2<=φ):=by
      clear * - hH span tt de hy K5
      lia
     clear * - span tt hn mn hy AHd no de sz KX Euf
     rcases span with rfl;lia
   . have am:a<=14:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=1:=OD de az hy
     have span:a=1\/a=11:=OD am ha res
     clear * - span ha tt mh hn mn hy AHd no ab RA hH de sz pl he KX
     rcases span with rfl|rfl<;>lia
   . have am:a<=0:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=9:=OD de az hy
     exact OD ha am res
   . have am:a<=0:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=7:=OD de az hy
     exact OD ha am res
 have C1I:4<=8*a+20*ρ-8*τ:=OC d de
 by_cases de:8*a+20*ρ-8*τ=4
 . have hH:=OJ
   have top:τ<=15:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de Qm az sz dv;first | lia | grind -ring (liaSteps:=30000)
   have A4W:τ=8:=OD top Qm dv
   rcases A4W with rfl
   . have am:a<=4:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=6:=OD de az hy
     exact OD ha am res
 have DIV:8<=8*a+20*ρ-8*τ:=OC C1I de
 clear * - ha tt mh hn mn hy AHd no Qm DIV OJ ab RA dv az sz
 by_cases h8:τ=8<;>(by_cases odd74:a%2=0<;>first | omega | grind -ring (liaSteps:=30000))
theorem RsZ {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=2):
 820237*(a%2)<=470702*(8*a+20*ρ-8*τ)+458345*H-223961*a+389106*y-331465*τ+55538*max 0 (τ-8)+770004*φ-3881737:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (OB jl)
 have pl:=f.r jl
 have AHd:-1<=φ:=OB pl
 by_cases zero:τ=0
 . subst τ;grind -ring (liaSteps:=30000)
 have Qm:8<=τ:=OD dv ht zero
 rw[ite_eq_left (by clear * - Qm;omega:0<τ)] at hy
 have OJ:=sim
 have ZI:=s.A9G (OB jl) (OB Qm)
 have ht0:0<=t:=OE tt ha mh hy
 have dd:-12<=8*a+20*ρ-8*τ:=OB d
 have py:0<=y:=OB hy
 have yy:y<=1:=OB hy
 have RA:=K3 (OB Qm) ha ht0 py yy dd (ZI.two jl)
 simp only [AIO] at RA
 have hh:=K2 (OB Qm) ha tt (OB mh) py yy dd ZI (OB jl)
 by_contra! no
 have ab:4*a<=8*a+20*ρ-8*τ+12*y \/2*a<=2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy AHd no hh Qm d OJ
  lia
 clear * - ha tt mh hn mn hy AHd no Qm d OJ ab RA
 lia
theorem Rsa {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=2):
 820237*(a%2)<=470702*(8*a+20*ρ-8*τ)+458345*H-223961*a+389106*y-331465*τ+55538*max 0 (τ-8)+770004*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (OB jl)
 have pl:=f.r jl
 have AHd:-1<=φ:=OB pl
 by_cases zero:τ=0
 . subst τ
   have az:=f.az (OB jl)
   have sz:=f.sz (OB jl)
   have eq0:8*a+20*ρ=0→a=0:=by intro de;apply (s.extra rfl).2.2.1 _ rfl;lia
   by_cases small:8*a+20*ρ=0
   . have:=eq0 small
     clear * - pl tt small this mh yl yh az sz
     lia
   have ZU:4<=8*a+20*ρ:=OC d small
   by_cases eq:8*a+20*ρ=4
   . have res:a%5=3:=by clear * - eq;lia
     clear * - ha mh yl yh AHd eq OJ az sz tt res
     by_cases sm:a=3<;>lia
   have ABc:8<=8*a+20*ρ:=OC ZU eq
   clear * - ha mh yl yh AHd ABc OJ tt
   lia
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have extra:=s.extra rfl
 have Qm:8<=τ:=OD dv ht zero
 have hy:=yu (OB Qm)
 have ZI:=s.A9G (OB jl) (OB Qm)
 have ht0:0<=t:=OE tt ha mh hy
 have dd:-12<=8*a+20*ρ-8*τ:=OB d
 have py:0<=y:=OB hy
 have yy:y<=1:=OB hy
 have RA:=K3 (OB Qm) ha ht0 py yy dd (ZI.two jl)
 simp only [AIO] at RA
 have hh:=K2 (OB Qm) ha tt (OB mh) py yy dd ZI (OB jl)
 by_contra! no
 have ab:4*a<=8*a+20*ρ-8*τ+12*y \/2*a<=2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy AHd no hh Qm d OJ
  lia
 by_cases de:8*a+20*ρ-8*τ=0
 . have hH:=(pos (OB Qm) de).1
   have K6:a%2=0:=by clear * - de hy az;lia
   have top:τ<=71:=by
    clear * - ha tt mh hn mn hy AHd no ab RA hH de Qm K6
    rcases RA with u|u<;>omega
   have A4W:τ=8\/τ=16\/τ=24\/τ=32\/τ=40\/τ=48\/τ=56\/τ=64:=by clear * - top Qm dv;lia
   rcases A4W with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   . have am:a<=7:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=8:=OD de az hy
     exact OD ha am res
   . have am:a<=2:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=6:=OD de az hy
     exact OD ha am res
   . have am:a<=2:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=4:=OD de az hy
     exact OD ha am res
   . have am:a<=2:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=2:=OD de az hy
     have span:a=2:=OD am ha res
     clear * - span ha tt mh hn mn hy AHd no ab RA hH de sz pl
     rcases span with rfl;lia
   . have am:a<=2:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=0:=OD de az hy
     have span:a=0:=OD am ha res
     clear * - span ha tt mh hn mn hy AHd no ab RA hH de sz pl
     rcases span with rfl;lia
   . have am:a<=1:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=8:=OD de az hy
     exact OD ha am res
   . have am:a<=5:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=6:=OD de az hy
     exact OD ha am res
   . have am:a<=0:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=4:=OD de az hy
     exact OD ha am res
 have C1I:4<=8*a+20*ρ-8*τ:=OC d de
 clear * - ha tt mh hn mn hy AHd no Qm C1I OJ ab RA az sz dv
 by_cases odd74:a%2=0<;>first | lia | grind -ring (liaSteps:=30000)
theorem Ouy {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 l a H ρ τ y t φ i m) (AGd:16∣τ) (jl:l=2):
 820237*(a%2)<=474441*(8*a+20*ρ-8*τ)+420955*H-216483*a+402280*y-301171*τ+807301*φ+7150967+148104*i+912789*m:=by
 have dv:8∣τ:=dvd_trans (by decide:(8:ℤ)∣16) AGd
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,OJ⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (OB jl)
 have pl:=f.r jl
 have AHd:-1<=φ:=OB pl
 by_cases zero:τ=0
 . subst τ;grind -ring (liaSteps:=30000)
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have Qm:8<=τ:=OE dv AGd ht zero
 rw[ite_eq_left (by clear * - Qm;omega:0<τ)] at hy
 rcases OJ with ⟨z,_⟩|⟨_,OJ⟩
 . exact (zero z).elim
 have ZI:=s.A9G (OB jl) (OB Qm)
 have ht0:0<=t:=OE tt ha mh hy
 have dd:-12<=8*a+20*ρ-8*τ:=OB d
 have py:0<=y:=OB hy
 have yy:y<=1:=OB hy
 have RA:=K3 (OB Qm) ha ht0 py yy dd (ZI.two jl)
 simp only [AIO] at RA
 have hh:=K2 (OB Qm) ha tt (OB mh) py yy dd ZI (OB jl)
 by_contra! no
 have ab:4*a<=8*a+20*ρ-8*τ+12*y \/2*a<=2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy AHd no hh Qm d OJ
  lia
 clear * - ha tt mh hn mn hy AHd no Qm d OJ ab RA az sz dv AGd
 by_cases odd74:a%2=0<;>first | lia | grind -ring (liaSteps:=30000)
theorem Ouz {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 l a H ρ τ y t φ i m) (AGd:16∣τ) (jl:l=2):
 820237*(a%2)<=474441*(8*a+20*ρ-8*τ)+420955*H-216483*a+402280*y-301171*τ+807301*φ+3537957+148104*i+912789*m:=by
 have dv:8∣τ:=dvd_trans (by decide:(8:ℤ)∣16) AGd
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl
 have KX:=s.one rfl
 have hy:=s.node (by decide)
 have f:=s.fl (OB jl)
 have pl:=f.r jl
 have AHd:-1<=φ:=OB pl
 by_cases zero:τ=0
 . subst τ;grind -ring (liaSteps:=30000)
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have Qm:8<=τ:=OE dv AGd ht zero
 rw[ite_eq_left (by clear * - Qm;omega:0<τ)] at hy
 rcases OJ with ⟨z,_⟩|⟨_,OJ⟩
 . exact (zero z).elim
 have ZI:=s.A9G (OB jl) (OB Qm)
 have ht0:0<=t:=OE tt ha mh hy
 have dd:-12<=8*a+20*ρ-8*τ:=OB d
 have py:0<=y:=OB hy
 have yy:y<=1:=OB hy
 have RA:=K3 (OB Qm) ha ht0 py yy dd (ZI.two jl)
 simp only [AIO] at RA
 have hh:=K2 (OB Qm) ha tt (OB mh) py yy dd ZI (OB jl)
 by_contra! no
 have ab:4*a<=8*a+20*ρ-8*τ+12*y \/2*a<=2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy AHd no hh Qm d OJ
  lia
 by_cases de:8*a+20*ρ-8*τ= -8
 . have hH:=(pos de).2
   have AJO:=s.AJO (OB jl) (OB Qm) (by lia)
   have top:τ<=47:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de Qm; rcases ab with ab|ab <;> rcases RA with RA|RA <;> lia
   have A4W:τ=8\/τ=16\/τ=24\/τ=32\/τ=40:=OE top Qm dv AGd
   have he:=AJO.second jl
   unfold AIO at he
   rcases A4W with rfl|rfl|rfl|rfl|rfl
   . exact OB AGd
   . have res:a%10=5:=OD de az hy
     have am:a<=14:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have span:a=5:=OD am ha res
     clear * - span ha tt mh hn mn hy AHd no ab RA hH de sz pl he KX
     rcases span with rfl;lia
   . have am:a<=1:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=3:=OD de az hy
     exact OD ha am res
   . have am:a<=10:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de;lia
     have res:a%10=1:=OD de az hy
     have span:a=1:=by clear * - am ha res;lia
     clear * - span ha tt mh hn mn hy AHd no ab RA hH de sz pl he KX
     rcases span with rfl;lia
   . have am:a<=0:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de;lia
     have res:a%10=9:=OD de az hy
     exact OD ha am res
 have ge8: -4<=8*a+20*ρ-8*τ:=OC d de
 by_cases de:8*a+20*ρ-8*τ= -4
 . have hH:=OJ
   have top:τ<=15:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de Qm; rcases ab with ab|ab <;> rcases RA with RA|RA <;> omega
   have A4W:τ=8:=OE top Qm dv AGd
   rcases A4W with rfl
   . have am:a<=7:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=0:=OD de az hy
     have span:a=0:=OD am ha res
     clear * - span ha tt mh hn mn hy AHd no ab RA hH de sz pl KX
     rcases span with rfl;lia
 have D69:0<=8*a+20*ρ-8*τ:=OC ge8 de
 clear * - ha tt mh hn mn hy AHd no Qm D69 OJ ab RA
 lia
theorem Ou0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 l a H ρ τ y t φ i m) (AGd:16∣τ) (jl:l=2):
 820237*(a%2)+(if 1<=a then 72677 else 0)<=474441*(8*a+20*ρ-8*τ)+420955*H-216483*a+402280*y-301171*τ+807301*φ+148104*i+912789*m:=by
 have dv:8∣τ:=dvd_trans (by decide:(8:ℤ)∣16) AGd
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,OJ,pos,tr1,tr2,tr3⟩:=s.d rfl
 have KX:=s.two rfl
 have hy:=s.node (by decide)
 have f:=s.fl (OB jl)
 have pl:=f.r jl
 have AHd:-1<=φ:=OB pl
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 by_cases zero:τ=0
 . subst τ
   simp only [if_neg (by decide:¬ (0:ℤ)<0)] at hy
   subst y
   have EXa:a<=8*a+20*ρ:=OB OJ
   by_cases many73:8<=8*a+20*ρ
   . clear * - many73 EXa ha mh AHd hn mn
     lia
   have K7:8*a+20*ρ=0 \/8*a+20*ρ=4:=OC d many73
   obtain h|h:=K7
   . have aa:a=0:=OD ha h EXa
     subst a
     have rr:ρ=0:=OB h
     subst ρ
     clear * - tt mh pl sz hn mn
     by_cases high73:2<=H<;>lia
   . have aa:a=3:=OD ha h EXa
     clear * - h aa tt mh AHd hn mn pl sz
     by_cases high:H=1<;>lia
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have Qm:8<=τ:=OE dv AGd ht zero
 rw[ite_eq_left (by clear * - Qm;omega:0<τ)] at hy
 rcases OJ with ⟨z,_⟩|⟨_,OJ⟩
 . exact (zero z).elim
 have ZI:=s.A9G (OB jl) (OB Qm)
 have ht0:0<=t:=OE tt ha mh hy
 have dd:-12<=8*a+20*ρ-8*τ:=OB d
 have py:0<=y:=OB hy
 have yy:y<=1:=OB hy
 have RA:=K3 (OB Qm) ha ht0 py yy dd (ZI.two jl)
 simp only [AIO] at RA
 have hh:=K2 (OB Qm) ha tt (OB mh) py yy dd ZI (OB jl)
 by_contra! no
 have ab:4*a<=8*a+20*ρ-8*τ+12*y \/2*a<=2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy AHd no hh Qm d OJ
  lia
 by_cases de:8*a+20*ρ-8*τ=0
 . have hH:=(pos de).1 (OB Qm)
   have AJO:=s.AJO (OB jl) (OB Qm) (by lia)
   have top:τ<=39:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de Qm; rcases ab with ab|ab <;> rcases RA with RA|RA <;> (first|lia|omega)
   have A4W:τ=8\/τ=16\/τ=24\/τ=32:=OE top Qm dv AGd
   have he:=AJO.second jl
   unfold AIO at he
   rcases A4W with rfl|rfl|rfl|rfl
   . have am:a<=11:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=3:=OD de az hy
     have span:a=3:=OD am ha res
     have K5:=ZI.two jl
     unfold AIO AT2 ufA at K5
     have Euf:4<=H/\(H=4->3<=φ)/\(H=8->2<=φ):=by
      clear * - hH span tt de hy K5
      lia
     clear * - span tt hn mn hy AHd no de sz KX Euf
     rcases span with rfl;lia
   . have am:a<=14:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=1:=OD de az hy
     have span:a=1\/a=11:=OD am ha res
     clear * - span ha tt mh hn mn hy AHd no ab RA hH de sz pl he KX
     rcases span with rfl|rfl<;>lia
   . have am:a<=0:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=9:=OD de az hy
     exact OD ha am res
   . have am:a<=0:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=7:=OD de az hy
     exact OD ha am res
 have C1I:4<=8*a+20*ρ-8*τ:=OC d de
 by_cases de:8*a+20*ρ-8*τ=4
 . have hH:=OJ
   have top:τ<=15:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de Qm az sz dv AGd;lia
   have A4W:τ=8:=OE top Qm dv AGd
   rcases A4W with rfl
   . have am:a<=4:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=6:=OD de az hy
     exact OD ha am res
 have DIV:8<=8*a+20*ρ-8*τ:=OC C1I de
 clear * - ha tt mh hn mn hy AHd no Qm DIV OJ ab RA
 lia
theorem Ou1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 l a H ρ τ y t φ i m) (AGd:16∣τ) (jl:l=2):
 820237*(a%2)<=474441*(8*a+20*ρ-8*τ)+420955*H-216483*a+402280*y-301171*τ+807301*φ-3881737:=by
 have dv:8∣τ:=dvd_trans (by decide:(8:ℤ)∣16) AGd
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (OB jl)
 have pl:=f.r jl
 have AHd:-1<=φ:=OB pl
 by_cases zero:τ=0
 . subst τ;grind -ring (liaSteps:=30000)
 have Qm:8<=τ:=OE dv AGd ht zero
 rw[ite_eq_left (by clear * - Qm;omega:0<τ)] at hy
 have OJ:=sim
 have ZI:=s.A9G (OB jl) (OB Qm)
 have ht0:0<=t:=OE tt ha mh hy
 have dd:-12<=8*a+20*ρ-8*τ:=OB d
 have py:0<=y:=OB hy
 have yy:y<=1:=OB hy
 have RA:=K3 (OB Qm) ha ht0 py yy dd (ZI.two jl)
 simp only [AIO] at RA
 have hh:=K2 (OB Qm) ha tt (OB mh) py yy dd ZI (OB jl)
 by_contra! no
 have ab:4*a<=8*a+20*ρ-8*τ+12*y \/2*a<=2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy AHd no hh Qm d OJ
  lia
 clear * - ha tt mh hn mn hy AHd no Qm d OJ ab RA
 lia
theorem Ou2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 l a H ρ τ y t φ i m) (AGd:16∣τ) (jl:l=2):
 820237*(a%2)<=474441*(8*a+20*ρ-8*τ)+420955*H-216483*a+402280*y-301171*τ+807301*φ:=by
 have dv:8∣τ:=dvd_trans (by decide:(8:ℤ)∣16) AGd
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (OB jl)
 have pl:=f.r jl
 have AHd:-1<=φ:=OB pl
 by_cases zero:τ=0
 . subst τ
   have az:=f.az (OB jl)
   have sz:=f.sz (OB jl)
   have eq0:8*a+20*ρ=0→a=0:=by intro de;apply (s.extra rfl).2.2.1 _ rfl;omega
   by_cases small:8*a+20*ρ=0
   . have:=eq0 small
     clear * - pl tt small this mh yl yh az sz
     lia
   have ZU:4<=8*a+20*ρ:=OC d small
   by_cases eq:8*a+20*ρ=4
   . have res:a%5=3:=OB eq
     clear * - ha mh yl yh AHd eq OJ az sz tt res
     by_cases sm:a=3<;>lia
   have ABc:8<=8*a+20*ρ:=OC ZU eq
   clear * - ha mh yl yh AHd ABc OJ tt
   lia
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have extra:=s.extra rfl
 have Qm:8<=τ:=OE dv AGd ht zero
 have hy:=yu (OB Qm)
 have ZI:=s.A9G (OB jl) (OB Qm)
 have ht0:0<=t:=OE tt ha mh hy
 have dd:-12<=8*a+20*ρ-8*τ:=OB d
 have py:0<=y:=OB hy
 have yy:y<=1:=OB hy
 have RA:=K3 (OB Qm) ha ht0 py yy dd (ZI.two jl)
 simp only [AIO] at RA
 have hh:=K2 (OB Qm) ha tt (OB mh) py yy dd ZI (OB jl)
 by_contra! no
 have ab:4*a<=8*a+20*ρ-8*τ+12*y \/2*a<=2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy AHd no hh Qm d OJ
  lia
 by_cases de:8*a+20*ρ-8*τ=0
 . have hH:=(pos (OB Qm) de).1
   have K6:a%2=0:=by clear * - de hy az;lia
   have top:τ<=71:=by
    clear * - ha tt mh hn mn hy AHd no ab RA hH de Qm K6
    rcases RA with u|u<;>omega
   have A4W:τ=8\/τ=16\/τ=24\/τ=32\/τ=40\/τ=48\/τ=56\/τ=64:=OE top Qm dv AGd
   rcases A4W with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   . have am:a<=7:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=8:=OD de az hy
     exact OD ha am res
   . have am:a<=2:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=6:=OD de az hy
     exact OD ha am res
   . have am:a<=2:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=4:=OD de az hy
     exact OD ha am res
   . have am:a<=2:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=2:=OD de az hy
     have span:a=2:=OD am ha res
     clear * - span ha tt mh hn mn hy AHd no ab RA hH de sz pl
     rcases span with rfl;lia
   . have am:a<=2:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=0:=OD de az hy
     have span:a=0:=OD am ha res
     clear * - span ha tt mh hn mn hy AHd no ab RA hH de sz pl
     rcases span with rfl;lia
   . have am:a<=1:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=8:=OD de az hy
     exact OD ha am res
   . have am:a<=5:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=6:=OD de az hy
     exact OD ha am res
   . have am:a<=0:=by clear * - ha tt mh hn mn hy AHd no ab RA hH de; lia
     have res:a%10=4:=OD de az hy
     exact OD ha am res
 have C1I:4<=8*a+20*ρ-8*τ:=OC d de
 clear * - ha tt mh hn mn hy AHd no Qm C1I OJ ab RA az sz dv AGd
 by_cases odd74:a%2=0<;>first | omega | grind -ring (liaSteps:=30000)
theorem Rng {h:ℤ} {l:ℕ} (level:h=8) (jl:l=2):
 Check ⟨470702,458345,-223961,389106,-331465,55538,770004⟩ Avx h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn;have hm:=row.mn;have Kw:=row.kind
 subst h;have dw:=dv
 interval_cases k
 .have c:=RsW row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];lia
 .have c:=RsX row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
 .have c:=RsY row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
 .have c:=RsZ row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
 .have c:=Rsa row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
theorem O5N {h:ℤ} {l:ℕ} (level:16∣h) (jl:l=2):
 Check ⟨474441,420955,-216483,402280,-301171,0,807301⟩ Avx h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn;have hm:=row.mn;have Kw:=row.kind
 have dw:=dvd_trans level dv
 interval_cases k
 .have c:=Ouy row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
 .have c:=Ouz row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
 .have c:=Ou0 row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
 .have c:=Ou1 row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
 .have c:=Ou2 row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
theorem SYs {W A R H Ws S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Ws S U C B)
 (AcM:∀ (p:lK) (r:SK),Check p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m)
 (level:h=8\/16∣h) (jl:l=2):
 SK.RA Avx 4096637 W n0 n1 v den E i m:=by
 rcases level with h8|YF
 .have data:=AcM _ _ (Rng h8 jl)
  obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
  unfold SK.RA;simp only[SK.total,lK.eval] at data
  rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
 .have data:=AcM _ _ (O5N YF jl)
  obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
  unfold SK.RA;simp only[SK.total,lK.eval] at data
  rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end UnitBetaLocal64u2x8hi
section UnitBetaLocal64high8L34
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
theorem Rov {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:3<=l/\l<=4):
 820237*(a%2)<=490891*(8*a+20*ρ-8*τ)+133002*H-60130*a+426902*y-209941*τ+351558*max 0 (τ-8)+7150967+148104*i+912789*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl jl.2
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have rz:=f.rz jl.1
 have hrz:(a+y+ρ-2*τ+t)%4=0:=OD az sz rz
 obtain ⟨d,OJ⟩:=s.z rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 . subst τ
   simp at hy OJ ⊢;subst y
   clear * - ha tt hn mn mh d OJ hrz az sz
   lia
 have Qm:8<=τ:=OD dv ht zero
 rw[max_eq_right (by clear * - Qm;omega:0<=τ-8)]
 rw[ite_eq_left (by clear * - Qm;omega:0<τ)] at hy
 rcases OJ with ⟨z,_⟩|⟨_,OJ⟩
 . exact (zero z).elim
 by_cases de:8*a+20*ρ-8*τ= -12
 . have steps:=s.A9G jl.2 (OB Qm)
   have stop:2<=a->3<=t→t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.Cym jl.1 (by clear * - de aa Qm hy;lia) (by clear * - de aa Qm hy mh OJ;lia)
      (OD de aa hy) (OC de hy) _ th n
    unfold ufA
    clear * - de aa th Qm hy
    lia
   clear * - ha hn mn tt mh de hrz az sz dv Qm hy OJ stop
   by_contra! no
   have top:τ<=15:=by clear * - ha hn mn mh de Qm hy OJ no; lia
   have BIa:τ=8:=OD Qm dv top
   rcases BIa with rfl;omega
 have ge8:-8<=8*a+20*ρ-8*τ:=OC de d
 clear * - ha hn mn mh ge8 Qm hy OJ
 lia
theorem Rox {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:3<=l/\l<=4):
 820237*(a%2)<=490891*(8*a+20*ρ-8*τ)+133002*H-60130*a+426902*y-209941*τ+351558*max 0 (τ-8)+3537957+148104*i+912789*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl jl.2
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have rz:=f.rz jl.1
 have hrz:(a+y+ρ-2*τ+t)%4=0:=OD az sz rz
 obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 . subst τ
   simp at hy OJ ⊢;subst y
   have ex:8*a+20*ρ-8*0≠ -8:=by intro hh;have:=(pos hh).1;lia
   have FHk:8*a+20*ρ-8*0= -4→a=7->5<=H:=fun eq=>(first eq).1 rfl
   clear * - ha tt hn mn mh d OJ hrz az sz ex FHk
   lia
 have Qm:8<=τ:=OD dv ht zero
 rw[max_eq_right (by clear * - Qm;omega:0<=τ-8)]
 rw[ite_eq_left (by clear * - Qm;omega:0<τ)] at hy
 rcases OJ with ⟨z,_⟩|⟨_,OJ⟩
 . exact (zero z).elim
 by_cases de:8*a+20*ρ-8*τ= -8
 . have hH:=(pos de).2
   have KX:2<=a->1<=i:=fun aa=>s.one rfl aa (OC hH aa) (OB Qm)
   have steps:=s.A9G jl.2 (OB Qm)
   have stop:2<=a->3<=t→t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.Cym jl.1 (by clear * - de aa Qm hy;lia) (by clear * - de aa Qm hy mh OJ;lia)
      (OD de aa hy) (OC de hy) _ th n
    unfold ufA
    clear * - de aa th Qm hy
    lia
   have cp:2<=a->4*(ufA a ρ τ y t-1-t)<=4:=by
    intro aa
    have b:=steps.Kw (OB jl) (OE de aa Qm hy) (by clear * - de aa Qm hy mh OJ;omega) (OD de aa hy)
    rw[de,hy] at b
    rw[hy];clear * - b;omega
   have tip:2<=a->3*a<=2*t+4:=by
    intro aa
    have b:=cp aa
    unfold ufA at b
    have st:=stop aa (OE aa hH tt hy)
    clear * - de aa b Qm hy st tt hH
    lia
   have AJO:=s.AJO jl.2 (OB Qm) (Or.inl ⟨rfl,de⟩)
   have odd:=AJO.odd jl.1
   simp only [AIO] at odd
   clear * - ha hn mn tt mh de hrz az sz dv Qm hy hH stop tip odd KX
   by_contra! no
   have top:τ<=31:=by clear * - ha hn mn mh de Qm hy hH no; lia
   have BIa:τ=8\/τ=16\/τ=24:=OD Qm dv top
   rcases BIa with rfl|rfl|rfl<;>omega
 have D69:-4<=8*a+20*ρ-8*τ:=OC de d
 by_cases de:8*a+20*ρ-8*τ= -4
 . have KG:=s.C6l rfl
   clear * - ha hn mn tt mh de hrz az sz dv Qm hy OJ KG
   by_contra! no
   have top:τ<=15:=by clear * - ha hn mn mh de Qm hy OJ no; lia
   have BIa:τ=8:=OD Qm dv top
   rcases BIa with rfl;omega
 have C1I:0<=8*a+20*ρ-8*τ:=OC de D69
 clear * - ha hn mn mh C1I Qm hy OJ
 lia
theorem Roy {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:3<=l/\l<=4):
 820237*(a%2)+(if 1<=a then 72677 else 0)<=490891*(8*a+20*ρ-8*τ)+133002*H-60130*a+426902*y-209941*τ+351558*max 0 (τ-8)+148104*i+912789*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl jl.2
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have rz:=f.rz jl.1
 have hrz:(a+y+ρ-2*τ+t)%4=0:=OD az sz rz
 obtain ⟨d,OJ,pos,mi,tr,n4⟩:=s.d rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 . subst τ
   simp at hy OJ ⊢;subst y
   have z0:8*a+20*ρ-8*0=0→a=0:=fun e=>(pos e).2 rfl
   clear * - ha tt hn mn mh d OJ hrz az sz z0
   lia
 have Qm:8<=τ:=OD dv ht zero
 rw[max_eq_right (by clear * - Qm;omega:0<=τ-8)]
 rw[ite_eq_left (by clear * - Qm;omega:0<τ)] at hy
 rcases OJ with ⟨z,_⟩|⟨_,OJ⟩
 . exact (zero z).elim
 by_cases de:8*a+20*ρ-8*τ=0
 . have hH:=(pos de).1 (OB Qm)
   have KX:1<=a->1<=i:=fun aa=>s.two rfl aa (OC hH aa) (OB Qm)
   have AJO:=s.AJO jl.2 (OB Qm) (Or.inr ⟨rfl,de⟩)
   have plus:=AJO.plus (OB jl)
   have odd:=AJO.odd jl.1
   simp only [AIO] at plus odd
   clear * - ha hn mn tt mh de hrz az sz dv Qm hy hH odd plus KX
   by_contra! no
   have top:τ<=23:=by clear * - ha hn mn mh de Qm hy hH no; lia
   have BIa:τ=8\/τ=16:=OD Qm dv top
   rcases BIa with rfl|rfl<;>(first|lia|omega)
 have DIV:4<=8*a+20*ρ-8*τ:=OC de d
 by_cases de:8*a+20*ρ-8*τ=4
 . clear * - ha hn mn tt mh de hrz az sz dv Qm hy OJ
   by_contra! no
   have top:τ<=15:=by clear * - ha hn mn mh de Qm hy OJ no; lia
   have BIa:τ=8:=OD Qm dv top
   rcases BIa with rfl;omega
 have D7A:8<=8*a+20*ρ-8*τ:=OC de DIV
 clear * - ha hn mn mh D7A Qm hy OJ
 lia
theorem Roz {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:3<=l/\l<=4):
 820237*(a%2)<=490891*(8*a+20*ρ-8*τ)+133002*H-60130*a+426902*y-209941*τ+351558*max 0 (τ-8)-3881737:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl jl.2
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have rz:=f.rz jl.1
 have hrz:(a+y+ρ-2*τ+t)%4=0:=OD az sz rz
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 clear * - ha ht tt mh d sim hy
 lia
theorem Ro0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:3<=l/\l<=4):
 820237*(a%2)<=490891*(8*a+20*ρ-8*τ)+133002*H-60130*a+426902*y-209941*τ+351558*max 0 (τ-8):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl jl.2
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have rz:=f.rz jl.1
 have hrz:(a+y+ρ-2*τ+t)%4=0:=OD az sz rz
 obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,AwT,ext1,ext2,_⟩:=s.extra rfl
 by_cases zero:τ=0
 . subst τ
   have z0:8*a+20*ρ-8*0=0→a=0:=fun e=>AwT e rfl
   clear * - ha tt mh yl yh d OJ z0 do0 az sz hrz
   lia
 have Qm:8<=τ:=OD dv ht zero
 rw[max_eq_right (by clear * - Qm;omega:0<=τ-8)]
 have hy:=yu (OB Qm)
 by_cases de:8*a+20*ρ-8*τ=0
 . obtain ⟨hH,ho⟩:=pos (OB Qm) de
   have ex:3<=a→a≠H:=fun aa eq=>ext1 de eq (OB jl) (OB jl) (OB Qm) aa
   have ex2:τ=32→a=2→a≠H:=fun et aa eq=>ext2 de eq (OB jl) (OB jl) et aa
   have steps:=s.A9G jl.2 (OB Qm)
   have stop:2<=a->3<=t→t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.Cym jl.1 (by clear * - de aa Qm hy;lia) (by clear * - de aa Qm hy mh OJ;lia)
      (OD de aa hy) (OC de hy) _ th n
    unfold ufA
    clear * - de aa th Qm hy
    lia
   clear * - ha hn mn tt mh de hrz az sz dv Qm hy hH stop ex ex2
   by_contra! no
   have top:τ<=31:=by clear * - ha hn mn mh de Qm hy hH no; lia
   have BIa:τ=8\/τ=16\/τ=24:=OD Qm dv top
   rcases BIa with rfl|rfl|rfl<;>omega
 have DIV:4<=8*a+20*ρ-8*τ:=OC de d
 by_cases de:8*a+20*ρ-8*τ=4
 . have steps:=s.A9G jl.2 (OB Qm)
   have stop:2<=a->3<=t→t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.Cym jl.1 (by clear * - de aa Qm hy;lia) (by clear * - de aa Qm hy mh OJ;lia)
      (OD de aa hy) (OC de hy) _ th n
    unfold ufA
    clear * - de aa th Qm hy
    lia
   clear * - ha hn mn tt mh de hrz az sz dv Qm hy OJ stop
   by_contra! no
   have top:τ<=15:=by clear * - ha hn mn mh de Qm hy OJ no; lia
   have BIa:τ=8:=OD Qm dv top
   rcases BIa with rfl;omega
 have D7A:8<=8*a+20*ρ-8*τ:=OC de DIV
 clear * - ha hn mn mh D7A Qm hy OJ
 lia
theorem RmN {h:ℤ} {l:ℕ} (level:h=8) (jl:3<=l/\l<=4):
 Check ⟨490891,133002,-60130,426902,-209941,351558,0⟩ Avx h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn;have hm:=row.mn;have Kw:=row.kind
 subst h;have dw:=dv
 interval_cases k
 .have c:=Rov row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
 .have c:=Rox row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
 .have c:=Roy row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
 .have c:=Roz row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
 .have c:=Ro0 row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
theorem SYd {W A R H Ws S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Ws S U C B)
 (AcM:∀ (p:lK) (r:SK),Check p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m)
 (level:h=8) (jl:3<=l/\l<=4):
 SK.RA Avx 4096637 W n0 n1 v den E i m:=by
 have data:=AcM _ _ (RmN level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold SK.RA;simp only[SK.total,lK.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end UnitBetaLocal64high8L34
section UnitBetaLocal64high16L34
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
theorem Rok {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3<=l/\l<=4):
 820237*(a%2)<=495148*(8*a+20*ρ-8*τ)+189476*H-150660*a+417912*y-135944*τ+216126*max 0 (τ-16)+7150967+148104*i+912789*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl jl.2
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have rz:=f.rz jl.1
 have hrz:(a+y+ρ-2*τ+t)%4=0:=OD az sz rz
 obtain ⟨d,OJ⟩:=s.z rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 . subst τ
   simp at hy OJ ⊢;subst y
   clear * - ha tt hn mn mh d OJ hrz az sz
   lia
 have Qm:16<=τ:=OD dv ht zero
 rw[max_eq_right (by clear * - Qm;omega:0<=τ-16)]
 rw[ite_eq_left (by clear * - Qm;omega:0<τ)] at hy
 rcases OJ with ⟨z,_⟩|⟨_,OJ⟩
 . exact (zero z).elim
 by_cases de:8*a+20*ρ-8*τ= -12
 . have steps:=s.A9G jl.2 (OB Qm)
   have stop:2<=a->3<=t→t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.Cym jl.1 (by clear * - de aa Qm hy;lia) (by clear * - de aa Qm hy mh OJ;lia)
      (OD de aa hy) (OC de hy) _ th n
    unfold ufA
    clear * - de aa th Qm hy
    lia
   clear * - ha hn mn tt mh de hrz az sz dv Qm hy OJ stop
   by_contra! no
   have top:τ<=47:=by clear * - ha hn mn mh de Qm hy OJ no; lia
   have BIa:τ=16\/τ=32:=OD Qm dv top
   rcases BIa with rfl|rfl<;>omega
 have ge8:-8<=8*a+20*ρ-8*τ:=OC de d
 clear * - ha hn mn mh ge8 Qm hy OJ
 lia
theorem Rol {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3<=l/\l<=4):
 820237*(a%2)<=495148*(8*a+20*ρ-8*τ)+189476*H-150660*a+417912*y-135944*τ+216126*max 0 (τ-16)+3537957+148104*i+912789*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl jl.2
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have rz:=f.rz jl.1
 have hrz:(a+y+ρ-2*τ+t)%4=0:=OD az sz rz
 obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 . subst τ
   simp at hy OJ ⊢;subst y
   have ex:8*a+20*ρ-8*0≠ -8:=by intro hh;have:=(pos hh).1;omega
   have FHk:8*a+20*ρ-8*0= -4→a=7->5<=H:=fun eq=>(first eq).1 rfl
   clear * - ha tt hn mn mh d OJ hrz az sz ex FHk
   lia
 have Qm:16<=τ:=OD dv ht zero
 rw[max_eq_right (by clear * - Qm;omega:0<=τ-16)]
 rw[ite_eq_left (by clear * - Qm;omega:0<τ)] at hy
 rcases OJ with ⟨z,_⟩|⟨_,OJ⟩
 . exact (zero z).elim
 by_cases de:8*a+20*ρ-8*τ= -8
 . have hH:=(pos de).2
   have KX:2<=a->1<=i:=fun aa=>s.one rfl aa (OC hH aa) (OB Qm)
   have steps:=s.A9G jl.2 (OB Qm)
   have stop:2<=a->3<=t→t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.Cym jl.1 (by clear * - de aa Qm hy;lia) (by clear * - de aa Qm hy mh OJ;lia)
      (OD de aa hy) (OC de hy) _ th n
    unfold ufA
    clear * - de aa th Qm hy
    lia
   have cp:2<=a->4*(ufA a ρ τ y t-1-t)<=4:=by
    intro aa
    have b:=steps.Kw (OB jl) (OE de aa Qm hy) (by clear * - de aa Qm hy mh OJ;omega) (OD de aa hy)
    rw[de,hy] at b
    rw[hy];clear * - b;omega
   have tip:2<=a->3*a<=2*t+4:=by
    intro aa
    have b:=cp aa
    unfold ufA at b
    have st:=stop aa (OE aa hH tt hy)
    clear * - de aa b Qm hy st tt hH
    omega
   have AJO:=s.AJO jl.2 (OB Qm) (Or.inl ⟨rfl,de⟩)
   have odd:=AJO.odd jl.1
   simp only [AIO] at odd
   have small:2*a<=τ:=by clear * - de ha hH Qm tt hy stop; lia
   have residue:(τ-a-1)%10=0:=OE de az hy dv
   clear * - ha hn mn tt mh de hrz az sz dv Qm hy hH stop tip odd KX small residue
   by_contra! no
   have top:τ<=63:=by clear * - ha hn mn mh de Qm hy hH no; lia
   have BIa:τ=16\/τ=32\/τ=48:=OD Qm dv top
   rcases BIa with rfl|rfl|rfl
   . lia
   . have av:a=1\/a=11:=OD ha small residue
     rcases av with rfl|rfl<;>lia
   . lia
 have D69:-4<=8*a+20*ρ-8*τ:=OC de d
 by_cases de:8*a+20*ρ-8*τ= -4
 . have KG:=s.C6l rfl
   have KX:=s.one rfl
   clear * - ha hn mn tt mh de hrz az sz dv Qm hy OJ KG KX
   by_contra! no
   have top:τ<=47:=by clear * - ha hn mn mh de Qm hy OJ no; lia
   have BIa:τ=16\/τ=32:=OD Qm dv top
   rcases BIa with rfl|rfl<;>omega
 have C1I:0<=8*a+20*ρ-8*τ:=OC de D69
 clear * - ha hn mn mh C1I Qm hy OJ
 lia
theorem Rom {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3<=l/\l<=4):
 820237*(a%2)+(if 1<=a then 72677 else 0)<=495148*(8*a+20*ρ-8*τ)+189476*H-150660*a+417912*y-135944*τ+216126*max 0 (τ-16)+148104*i+912789*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl jl.2
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have rz:=f.rz jl.1
 have hrz:(a+y+ρ-2*τ+t)%4=0:=OD az sz rz
 obtain ⟨d,OJ,pos,mi,tr,n4⟩:=s.d rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 . subst τ
   simp at hy OJ ⊢;subst y
   have z0:8*a+20*ρ-8*0=0→a=0:=fun e=>(pos e).2 rfl
   clear * - ha tt hn mn mh d OJ hrz az sz z0
   lia
 have Qm:16<=τ:=OD dv ht zero
 rw[max_eq_right (by clear * - Qm;omega:0<=τ-16)]
 rw[ite_eq_left (by clear * - Qm;omega:0<τ)] at hy
 rcases OJ with ⟨z,_⟩|⟨_,OJ⟩
 . exact (zero z).elim
 by_cases de:8*a+20*ρ-8*τ=0
 . have hH:=(pos de).1 (OB Qm)
   have KX:1<=a->1<=i:=fun aa=>s.two rfl aa (OC hH aa) (OB Qm)
   have AJO:=s.AJO jl.2 (OB Qm) (Or.inr ⟨rfl,de⟩)
   have plus:=AJO.plus (OB jl)
   have odd:=AJO.odd jl.1
   simp only [AIO] at plus odd
   have small:2*a<=τ:=by clear * - de ha hH Qm tt hy plus; lia
   have residue:(τ-a-5)%10=0:=by clear * - de az hy dv;lia
   clear * - ha hn mn tt mh de hrz az sz dv Qm hy hH odd plus KX small residue
   by_contra! no
   have top:τ<=63:=by clear * - ha hn mn mh de Qm hy hH no; lia
   have BIa:τ=16\/τ=32\/τ=48:=OD Qm dv top
   rcases BIa with rfl|rfl|rfl<;>lia
 have DIV:4<=8*a+20*ρ-8*τ:=OC de d
 by_cases de:8*a+20*ρ-8*τ=4
 . clear * - ha hn mn tt mh de hrz az sz dv Qm hy OJ
   by_contra! no
   have top:τ<=31:=by clear * - ha hn mn mh de Qm hy OJ no; lia
   have BIa:τ=16:=OD Qm dv top
   rcases BIa with rfl;omega
 have D7A:8<=8*a+20*ρ-8*τ:=OC de DIV
 clear * - ha hn mn mh D7A Qm hy OJ
 lia
theorem Ron {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3<=l/\l<=4):
 820237*(a%2)<=495148*(8*a+20*ρ-8*τ)+189476*H-150660*a+417912*y-135944*τ+216126*max 0 (τ-16)-3881737:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl jl.2
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have rz:=f.rz jl.1
 have hrz:(a+y+ρ-2*τ+t)%4=0:=OD az sz rz
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 clear * - ha ht tt mh d sim hy
 lia
theorem Rop {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3<=l/\l<=4):
 820237*(a%2)<=495148*(8*a+20*ρ-8*τ)+189476*H-150660*a+417912*y-135944*τ+216126*max 0 (τ-16):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl jl.2
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have rz:=f.rz jl.1
 have hrz:(a+y+ρ-2*τ+t)%4=0:=OD az sz rz
 obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,AwT,ext1,ext2,_⟩:=s.extra rfl
 by_cases zero:τ=0
 . subst τ
   have z0:8*a+20*ρ-8*0=0→a=0:=fun e=>AwT e rfl
   clear * - ha tt mh yl yh d OJ z0 do0 az sz hrz
   lia
 have Qm:16<=τ:=OD dv ht zero
 rw[max_eq_right (by clear * - Qm;omega:0<=τ-16)]
 have hy:=yu (OB Qm)
 by_cases de:8*a+20*ρ-8*τ=0
 . obtain ⟨hH,ho⟩:=pos (OB Qm) de
   have ex:3<=a→a≠H:=fun aa eq=>ext1 de eq (OB jl) (OB jl) (OB Qm) aa
   have ex2:τ=32→a=2→a≠H:=fun et aa eq=>ext2 de eq (OB jl) (OB jl) et aa
   have steps:=s.A9G jl.2 (OB Qm)
   have stop:2<=a->3<=t→t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.Cym jl.1 (by clear * - de aa Qm hy;lia) (by clear * - de aa Qm hy mh OJ;lia)
      (OD de aa hy) (OC de hy) _ th n
    unfold ufA
    clear * - de aa th Qm hy
    lia
   clear * - ha hn mn tt mh de hrz az sz dv Qm hy hH stop ex ex2
   by_contra! no
   have top:τ<=63:=by clear * - ha hn mn mh de Qm hy hH no; lia
   have BIa:τ=16\/τ=32\/τ=48:=OD Qm dv top
   rcases BIa with rfl|rfl|rfl<;>omega
 have DIV:4<=8*a+20*ρ-8*τ:=OC de d
 by_cases de:8*a+20*ρ-8*τ=4
 . have steps:=s.A9G jl.2 (OB Qm)
   have stop:2<=a->3<=t→t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.Cym jl.1 (by clear * - de aa Qm hy;lia) (by clear * - de aa Qm hy mh OJ;lia)
      (OD de aa hy) (OC de hy) _ th n
    unfold ufA
    clear * - de aa th Qm hy
    lia
   clear * - ha hn mn tt mh de hrz az sz dv Qm hy OJ stop
   by_contra! no
   have top:τ<=47:=by clear * - ha hn mn mh de Qm hy OJ no; lia
   have BIa:τ=16\/τ=32:=OD Qm dv top
   rcases BIa with rfl|rfl<;>omega
 have D7A:8<=8*a+20*ρ-8*τ:=OC de DIV
 by_cases de:8*a+20*ρ-8*τ=8
 . clear * - ha hn mn tt mh de hrz az sz dv Qm hy OJ
   by_contra! no
   have top:τ<=31:=by clear * - ha hn mn mh de Qm hy OJ no; lia
   have BIa:τ=16:=OD Qm dv top
   rcases BIa with rfl;omega
 have K8:12<=8*a+20*ρ-8*τ:=OC de D7A
 clear * - ha hn mn mh K8 Qm hy OJ
 lia
theorem RmB {h:ℤ} {l:ℕ} (level:h=16) (jl:3<=l/\l<=4):
 Check ⟨495148,189476,-150660,417912,-135944,216126,0⟩ Avx h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn;have hm:=row.mn;have Kw:=row.kind
 subst h;have dw:=dv
 interval_cases k
 .have c:=Rok row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
 .have c:=Rol row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
 .have c:=Rom row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
 .have c:=Ron row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
 .have c:=Rop row dw jl;clear * - c hi hm;simp [Avx,SK.pen,SK.node,lK.eval];omega
theorem SYb {W A R H Ws S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Ws S U C B)
 (AcM:∀ (p:lK) (r:SK),Check p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m)
 (level:h=16) (jl:3<=l/\l<=4):
 SK.RA Avx 4096637 W n0 n1 v den E i m:=by
 have data:=AcM _ _ (RmB level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold SK.RA;simp only[SK.total,lK.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end UnitBetaLocal64high16L34
