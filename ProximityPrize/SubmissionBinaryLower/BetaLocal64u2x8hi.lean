import ProximityPrize.SubmissionBinaryLower.CpNative60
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
local notation "∂" => xmE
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
 bound:∀ n:ℤ,Ge x V n->Ge x (W^2+T*V) (min b (max 0 (-z)+b+n))
 tp:0<=t
 bp:0<=b
variable {A T V W J R U:FractionRing F[X]} {z t b:ℤ}
theorem Ge.sum (v:Ge x f i) (w:Ge x g j):Ge x (f+g) (min i j):=
 (v.weak (min_le_left ..)).add (w.weak (min_le_right ..))
theorem Ge.transp (v:Ge x (f+g) i) (w:Ge x f i):Ge x g i:=by
 rw[add_comm] at v
 exact v.cancel w
theorem Ge.unSq (v:Ge x (f^2) i) (r:i>=2*j-1):Ge x f j:=
 v.raise 2 (by intro l hl;first|grind -ring(liaSteps:=4000)|omega)
theorem At.scale (v:At x f i) (h:i=j):At x f j:=h ▸ v
theorem At.sqRoot (v:At x (f^2) i) (h:i=2*j):At x f j:=by
 obtain ⟨k,n⟩:=v.root 2 (by decide)
 exact ⟨n,by first|grind -ring(liaSteps:=4000)|omega⟩
theorem Test.zlo (C:Test x A T V W J z t b):Ge x V (min z 0):=by
 by_cases n:V=0
 ·exact Or.inl n
 have tp:=C.tp
 have bp:=C.bp
 have p:At x V (ord x V):=⟨n,rfl⟩
 right
 by_contra! bad
 have h:=p.plus (C.af.ge.sum C.jf) (by first|grind -ring(liaSteps:=4000)|omega)
 rw[←C.wf] at h
 have a:=h.power 2
 have c:=a.plus (C.tf.prod p).ge (by first|grind -ring(liaSteps:=4000)|omega)
 have u:=c.up (C.bound _ p.ge)
 first|grind -ring(liaSteps:=4000)|omega
theorem Test.base (C:Test x A T V W J z t b):Ge x (W^2+T*V) b:=
 (C.bound _ C.zlo).weak (by first|grind -ring(liaSteps:=4000)|omega)
theorem Test.wlo (C:Test x A T V W J z t b):
 Ge x W ((min b (t+min z 0)+1)/2):=by
 have h:=C.base.weak (min_le_left b (t+min z 0))
 exact (h.cancel ((C.tf.ge.prod C.zlo).weak (min_le_right ..))).unSq (by first|grind -ring(liaSteps:=4000)|omega)
theorem Test.zat (C:Test x A T V W J z t b) (s:z<0):At x V z:=by
 have tp:=C.tp
 have bp:=C.bp
 have p:=(C.af.plus C.jf (by first|grind -ring(liaSteps:=4000)|omega)).plus C.wlo (by first|grind -ring(liaSteps:=4000)|omega)
 rw[C.wf,add_comm V,←add_assoc,CharTwo.add_self_eq_zero,zero_add] at p
 exact p
theorem klF (v:At x g i) (p:Ge x (f^2+g) j) (lt:i<j):
 2*ord x f=i/\f≠0:=by
 have a:=v.plus p lt
 rw[add_comm (f^2),←add_assoc,CharTwo.add_self_eq_zero,zero_add] at a
 simpa using a.root 2 (by decide)
theorem Test.wder (C:Test x A T V W J z t b) (da:∂ A=0):
 Ge x (∂ W) 0:=by
 rw[C.wf,ufR,ufR,da,zero_add]
 exact C.zf.add (C.jf.diff (by first|grind -ring(liaSteps:=4000)|omega))
theorem Test.par (C:Test x A T V W J z t b) (da:∂ A=0) (s:t+z<0):
 (t+z)%4=0:=by
 have tp:=C.tp
 have bp:=C.bp
 obtain ⟨eq,n⟩:=klF (C.tf.prod (C.zat (by first|grind -ring(liaSteps:=4000)|omega))) C.base (by first|grind -ring(liaSteps:=4000)|omega)
 have u:At x W (ord x W):=⟨n,rfl⟩
 have w:=u.even ((C.wder da).weak (by first|grind -ring(liaSteps:=4000)|omega))
 first|grind -ring(liaSteps:=4000)|omega
theorem Test.mark (C:Test x A T V W J z t b) (da:∂ A=0) (u:3<=t+min z 0) (v:3<=b):
 Ge x (∂ V) 1:=by
 have e:Ge x (∂ W) 1:=C.wlo.diff (by first|grind -ring(liaSteps:=4000)|omega)
 rw[C.wf,ufR,ufR,da,zero_add] at e
 exact e.cancel (C.jf.diff (by first|grind -ring(liaSteps:=4000)|omega))
theorem Test.logA (C:Test x A T V W J z t b) (da:∂ A≠0):
 min 0 ((min b (t+min z 0)+1)/2-1)-z<=ord x (∂ A/A):=by
 have e:=C.wlo.diff (j:=min 0 ((min b (t+min z 0)+1)/2-1)) (by first|grind -ring(liaSteps:=4000)|omega)
 rw[C.wf,ufR,ufR] at e
 have h:=(e.transp (C.zf.weak (by first|grind -ring(liaSteps:=4000)|omega))).cancel (C.jf.diff (by first|grind -ring(liaSteps:=4000)|omega))
 rw[ord_div _ da C.af.1,C.af.2]
 have:=h.low da
 first|grind -ring(liaSteps:=4000)|omega
theorem Test.der2 (C:Test x A T V W J z t b):
 Ge x (∂ T*V+T*∂ V) (b-1):=by
 have h:Ge x (∂ (W^2+T*V)) (b-1):=C.base.diff (by first|grind -ring(liaSteps:=4000)|omega)
 rwa [ufR,uhJ,zero_add,ugO] at h
theorem Test.logT (C:Test x A T V W J z t b) (dt:∂ T≠0) (s:z<0):
 min (b-1) t-z-t<=ord x (∂ T/T):=by
 have a:=C.der2.weak (min_le_left (b-1) t)
 have h:=(a.cancel ((C.tf.ge.prod C.zf).weak (by first|grind -ring(liaSteps:=4000)|omega))).left (C.zat s)
 rw[ord_div _ dt C.tf.1,C.tf.2]
 have:=h.low dt
 first|grind -ring(liaSteps:=4000)|omega
theorem Test.markT (C:Test x A T V W J z t b) (dt:∂ T=0) (hi:t+2<=b):
 Ge x (∂ V) 1:=by
 have e:=C.der2
 rw[dt,zero_mul,zero_add,mul_comm] at e
 exact (e.left C.tf).weak (by first|grind -ring(liaSteps:=4000)|omega)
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
local notation "∂" => xmE
attribute [local irreducible] Ndom
namespace Jet60
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
variable {x:F} {f g h:FractionRing F[X]} {i j k:ℤ}
variable {A T V W J R U:FractionRing F[X]} {z t b:ℤ}
set_option linter.unusedSectionVars false
theorem Ge.deven (v:Ge x f i) (m:i%2=0):Ge x (∂ f) i:=by
 by_cases a:∂ f=0
 ·exact Or.inl a
 have n:f≠0:=by intro z;rw[z] at a;exact a (by simpa using (uhJ (0:Q)))
 have d:=ugV x n a
 have h:=v.low n
 right
 first|grind -ring(liaSteps:=4000)|omega
theorem Test.shift (C:Test x A T V W J z t b) (da:∂ A=0)
 (sq:R^2=T*A) (r:2*i=t+z):
 Test x R T (V+A) (W+R) J i t b:=by
 have e:At x R i:=At.sqRoot (by rw[sq];exact C.tf.prod C.af) r.symm
 refine ⟨e,C.tf,?_,C.jf,?_,?_,C.tp,C.bp⟩
 ·rw[ufR,da,add_zero];exact C.zf
 ·rw[C.wf];ring
 ·intro n _
  have eq:(W+R)^2+T*(V+A)=W^2+T*V:=by
   rw[add_sq,(CharTwo.two_eq_zero:(2:Q)=0),zero_mul,zero_mul,add_zero,sq,mul_add,add_add_add_comm,
    CharTwo.add_self_eq_zero,add_zero]
  rw[eq]
  exact C.base.weak (min_le_left ..)
theorem Test.extra (C:Test x A T V W J z t b) (da:∂ A=0)
 (sq:R^2=T*A) (r:2*i=t+z)
 (u:3<=t+min i 0) (v:3<=b) (dr:∂ R=0):
 Ge x (∂ V) 1:=by
 have a:=(C.shift da sq r).mark dr u v
 rwa [ufR,da,add_zero] at a
theorem Test.outside (C:Test x A T V W J (-4) 4 6) (da:∂ A=0) (dt:∂ T=0)
 (sq:R^2=T*A) (dr:∂ R≠0):2<=ord x (∂ R/R):=by
 have D:=C.shift da sq (i:=0) (by decide)
 have e:=C.base.deven (by decide)
 rw[ufR,uhJ,zero_add,ugO,
  dt,zero_mul,zero_add,mul_comm] at e
 have dv:Ge x (∂ (V+A)) 2:=by rw[ufR,da,add_zero];exact e.left C.tf
 have w:=D.wlo.deven (by decide)
 rw[D.wf,ufR,ufR R J] at w
 have b:Ge x (∂ R) 2:=(w.transp dv).cancel (C.jf.deven (by decide))
 rw[ord_div _ dr D.af.1,D.af.2,sub_zero]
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
local notation "∂" => xmE
attribute [local irreducible] Ndom
namespace Jet60
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
variable {x:F} {f g h:FractionRing F[X]} {i j k:ℤ}
variable {A T V W J R U:FractionRing F[X]} {z t b:ℤ}
set_option linter.unusedSectionVars false
structure Tape (A T:Q) where
 R:Q
 U:Q
 j:ℕ
 cap:j<=4
 a:j=0->∂ A≠0
 az:1<=j->∂ A=0
 s:j=1->∂ T≠0
 sz:2<=j->∂ T=0
 rr:2<=j->R^2=T*A
 r:j=2->∂ R≠0
 rz:3<=j->∂ R=0
 uu:3<=j->U^2=T*R
 u:j=3->∂ U≠0
 uz:4<=j->∂ U=0
theorem tower (A T:Q):Nonempty (Tape A T):=by
 by_cases a:∂ A=0
 ·by_cases s:∂ T=0
  ·obtain ⟨R,rs⟩:=(uh9 (T*A)).mp (by
    rw[ugO,s,a,zero_mul,mul_zero,add_zero])
   by_cases r:∂ R=0
   ·obtain ⟨U,us⟩:=(uh9 (T*R)).mp (by
     rw[ugO,s,r,zero_mul,mul_zero,add_zero])
    by_cases u:∂ U=0
    ·exact ⟨⟨R,U,4,by decide,by simp,fun _=>a,by simp,fun _=>s,fun _=>rs.symm,by simp,
      fun _=>r,fun _=>us.symm,by simp,fun _=>u⟩⟩
    ·exact ⟨⟨R,U,3,by decide,by simp,fun _=>a,by simp,fun _=>s,fun _=>rs.symm,by simp,
      fun _=>r,fun _=>us.symm,fun _=>u,by simp⟩⟩
   ·exact ⟨⟨R,0,2,by decide,by simp,fun _=>a,by simp,fun _=>s,fun _=>rs.symm,
     fun _=>r,by simp,by simp,by simp,by simp⟩⟩
  ·exact ⟨⟨0,0,1,by decide,by simp,fun _=>a,fun _=>s,by simp,by simp,by simp,
    by simp,by simp,by simp,by simp⟩⟩
 exact ⟨⟨0,0,0,by decide,fun _=>a,by simp,by simp,by simp,by simp,by simp,by simp,by simp,
   by simp,by simp⟩⟩
noncomputable def Tape.fee (D:Tape A T) (x:F):ℤ:=
 if D.j=0 then ord x (∂ A/A) else if D.j=1 then ord x (∂ T/T) else
 if D.j=2 then ord x (∂ D.R/D.R) else if D.j=3 then ord x (∂ D.U/D.U) else 0
theorem Tape.f0 (D:Tape A T) (h:D.j=0):D.fee x=ord x (∂ A/A):=by simp[fee,h]
theorem Tape.f1 (D:Tape A T) (h:D.j=1):D.fee x=ord x (∂ T/T):=by simp[fee,h]
theorem Tape.f2 (D:Tape A T) (h:D.j=2):D.fee x=ord x (∂ D.R/D.R):=by simp[fee,h]
theorem Tape.f3 (D:Tape A T) (h:D.j=3):D.fee x=ord x (∂ D.U/D.U):=by simp[fee,h]
theorem Tape.f4 (D:Tape A T) (h:D.j=4):D.fee x=0:=by simp[fee,h]
structure Floor60 (j:ℕ) (z t φ:ℤ):Prop where
 cap:j<=4
 a:j=0-> -(z%2)<=φ
 az:1<=j->z%2=0
 s:j=1-> -(t%2)<=φ
 sz:2<=j->t%2=0
 r:j=2-> -(((z+t)/2)%2)<=φ
 rz:3<=j->((z+t)/2)%2=0
 u:j=3-> -((((z+t)/2+t)/2)%2)<=φ
 uz:4<=j->(((z+t)/2+t)/2)%2=0
 end0:j=4->φ=0
theorem Floor60.pair68 {j:ℕ} {z t φ : ℤ} (f:Floor60 j z t φ) (hj:j<=2) :
  -1<= φ /\(z % 2=0->(z+t) % 4=0->0<= φ):=by
 have a:=f.a
 have s:=f.s
 have r:=f.r
 constructor
 ·first|grind -ring(liaSteps:=4000)|omega
 ·intro hz ht
  first|grind -ring(liaSteps:=4000)|omega
theorem uuP {j:ℕ} (hj:1<=j/\j<=2):j=1\/j=2:=by first|grind -ring(liaSteps:=4000)|omega
theorem Tape.fl (D:Tape A T) (h:At x A z) (p:At x T t):
 Floor60 D.j z t (D.fee x):=by
 have hR (m:2<=D.j):At x D.R ((z+t)/2):=by
  have f:At x (D.R^2) (t+z):=by rw[D.rr m];exact p.prod h
  obtain ⟨c,n⟩:=f.root 2 (by decide)
  exact ⟨n,by first|grind -ring(liaSteps:=4000)|omega⟩
 have hU (m:3<=D.j):At x D.U (((z+t)/2+t)/2):=by
  have f:At x (D.U^2) (t+(z+t)/2):=by rw[D.uu m];exact p.prod (hR (by first|grind -ring(liaSteps:=4000)|omega))
  obtain ⟨c,n⟩:=f.root 2 (by decide)
  exact ⟨n,by first|grind -ring(liaSteps:=4000)|omega⟩
 refine ⟨D.cap,?_,?_,?_,?_,?_,?_,?_,?_,D.f4⟩
 ·intro c;rw[D.f0 c,←h.2];exact YKT _ h.1 (D.a c)
 ·intro c;exact h.even (Or.inl (D.az c))
 ·intro c;rw[D.f1 c,←p.2];exact YKT _ p.1 (D.s c)
 ·intro c;exact p.even (Or.inl (D.sz c))
 ·intro c
  have d:=hR c.ge
  rw[D.f2 c,←d.2]
  exact YKT _ d.1 (D.r c)
 ·intro c;exact (hR (by first|grind -ring(liaSteps:=4000)|omega)).even (Or.inl (D.rz c))
 ·intro c
  have d:=hU c.ge
  rw[D.f3 c,←d.2]
  exact YKT _ d.1 (D.u c)
 ·intro c;exact (hU (by first|grind -ring(liaSteps:=4000)|omega)).even (Or.inl (D.uz c))
theorem Floor60.shift {j:ℕ} {φ n:ℤ}
 (h:Floor60 j (z-24*n) (t-16*n) φ):Floor60 j z t φ:=by
 have a:(z-24*n)%2=z%2:=by first|grind -ring(liaSteps:=4000)|omega
 have e:(t-16*n)%2=t%2:=by first|grind -ring(liaSteps:=4000)|omega
 have r:((z-24*n+(t-16*n))/2)%2=((z+t)/2)%2:=by first|grind -ring(liaSteps:=4000)|omega
 have u:(((z-24*n+(t-16*n))/2+(t-16*n))/2)%2=(((z+t)/2+t)/2)%2:=by first|grind -ring(liaSteps:=4000)|omega
 obtain ⟨c,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩:=h
 rw[a] at x1 x2
 rw[e] at x3 x4
 rw[r] at x5 x6
 rw[u] at x7 x8
 exact ⟨c,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩
theorem Floor60.miss {j:ℕ} {φ:ℤ} (h:Floor60 j 0 0 φ):0<=φ:=by
 rcases h with ⟨c,v,_,w,_,p,_,q,_,k⟩
 norm_num at v w p q
 first|grind -ring(liaSteps:=4000)|omega
theorem i9 (f:G) (df:∂ f≠0) (baseq:Finset L)
 (support:∀ x∉baseq,0<=ord x (∂ f/f)):(∑ x∈baseq,ord x (∂ f/f))<=0:=by
 have nf:f≠0:=by intro z;rw[z] at df;exact df (by simpa using uhJ (0:G))
 let g:=∂ f/f
 let V:=baseq ∪ ((ratModel g).num.roots.toFinset ∪ (ratModel g).denom.roots.toFinset)
 have h:(∑ x∈V,ord x g)<= -1:=by
  rw[ujp _ _ (Finset.subset_union_left.trans Finset.subset_union_right)
   (Finset.subset_union_right.trans Finset.subset_union_right)]
  exact utG nf df
 exact (Finset.sum_le_sum_of_subset_of_nonneg (s:=baseq) (t:=V) Finset.subset_union_left
  (fun x _=>support x)).trans (h.trans (by decide))
theorem Tape.sum {A T:G} (D:Tape A T) (baseq:Finset L)
 (support:∀ x∉baseq,0<=D.fee x):(∑ x∈baseq,D.fee x)<=0:=by
 have u:=D.cap
 interval_cases h:D.j
 ·simp only[D.f0 h] at support ⊢;exact i9 _ (D.a h) _ support
 ·simp only[D.f1 h] at support ⊢;exact i9 _ (D.s h) _ support
 ·simp only[D.f2 h] at support ⊢;exact i9 _ (D.r h) _ support
 ·simp only[D.f3 h] at support ⊢;exact i9 _ (D.u h) _ support
 ·simp[D.f4 h]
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
local notation "∂" => xmE
attribute [local irreducible] Ndom
namespace Jet60
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
variable {x:F} {f g h:FractionRing F[X]} {i j k:ℤ}
variable {A T V W J R U:FractionRing F[X]} {z t b:ℤ}
set_option linter.unusedSectionVars false
theorem Test.parity (C:Test x A T V W J z t b):
 (z<0->z%2=0)/\(t+z<0->(t+z)%2=0):=by
 have t0:=C.tp
 have b0:=C.bp
 constructor
 ·intro s;exact (C.zat s).even (C.zf.weak s.le)
 ·intro s
  obtain ⟨h,_⟩:=klF (C.tf.prod (C.zat (by first|grind -ring(liaSteps:=4000)|omega))) C.base (by first|grind -ring(liaSteps:=4000)|omega)
  first|grind -ring(liaSteps:=4000)|omega
theorem Test.uD2g (C:Test x A T V W J (-4) 4 6) (D:Tape A T) (hi:D.j<=2):
 2<=D.fee x:=by
 interval_cases h:D.j
 ·rw[D.f0 h]
  exact le_trans (by decide) (C.logA (D.a h))
 ·rw[D.f1 h]
  exact le_trans (by decide) (C.logT (D.s h) (by decide))
 ·rw[D.f2 h]
  exact C.outside (D.az (by first|grind -ring(liaSteps:=4000)|omega)) (D.sz (by first|grind -ring(liaSteps:=4000)|omega)) (D.rr (by first|grind -ring(liaSteps:=4000)|omega)) (D.r h)
theorem Test.near0 (C:Test x A T V W J (-4) 4 3) (D:Tape A T) (hi:3<=D.j):
 Ge x (∂ V) 1:=
 C.extra (D.az (by first|grind -ring(liaSteps:=4000)|omega)) (D.rr (by first|grind -ring(liaSteps:=4000)|omega)) (i:=0) (by decide)
  (by decide) (by decide) (D.rz hi)
theorem Test.logarithm (C:Test x A T V W J z t b) (d:∂ A≠0)
 (hz:z<0) (hm:1<=b\/t+z<0):
 -z<=ord x (∂ A/A)\/t+z<=2*(ord x (∂ A/A)+z+1):=by
 have h:=C.logA d
 have p:=C.bp
 first|grind -ring(liaSteps:=4000)|omega
theorem Test.pulse (C:Test x A T V W J z t b) (d:∂ A≠0) (hz:z<= -2) (ht:2<=t):
 (-z)/2<=ord x (∂ A/A):=by
 have h:=C.logA d
 have lo:=C.bp
 first|grind -ring(liaSteps:=4000)|omega
theorem Test.last (C:Test x A T V W J z t b) (d:∂ A≠0) (hz:z<= -2) (ht:2<=t):
 (if 0<=t+z then -z else (t-z)/2-1)<=ord x (∂ A/A):=by
 have tp:=C.tp
 have h:=C.logA d
 have lo:=C.bp
 split_ifs
 ·have u:Ge x (∂ W) 0:=C.wlo.diff (by first|grind -ring(liaSteps:=4000)|omega)
  rw[C.wf,ufR,ufR] at u
  have v:=((u.transp C.zf).cancel (C.jf.diff (by first|grind -ring(liaSteps:=4000)|omega))).low d
  rw[ord_div _ d C.af.1,C.af.2]
  first|grind -ring(liaSteps:=4000)|omega
 first|grind -ring(liaSteps:=4000)|omega
def kls (z t:ℤ):ℤ:=(z+t)/2
def klA (z t:ℤ):ℤ:=(kls z t+t)/2
structure Hard (j:ℕ) (a z t φ:ℤ) (mark:Prop):Prop where
 A:j=0->z<0->1<=a\/t+z<0-> -z<=φ\/t+z<=2*(φ+z+1)
 par:1<=j->t+z<0->(t+z)%4=0
 stand:1<=j->2<=a->3<=t->3<=t+z->mark
 fast:j=1->z<0->3*a>=2*t+3-> -z<=φ
 slow:j=1->1<=a->t+z<0-> -z-t<=φ
 tip:2<=j->5<=a->3*a>=2*t+3->z<= -5->mark
 second:j=2->kls z t<= -2->2<=t->(- kls z t)/2<=φ
 odd:3<=j->t+ kls z t<0->(t+ kls z t)%4=0
 plus:3<=j->2<=a->3<=t->3<=t+ kls z t->mark
 third:j=3->klA z t<= -2->2<=t->(if 0<=t+ klA z t then-klA z t else (t- klA z t)/2-1)<=φ
 more:4<=j->t+ klA z t<0->(t+ klA z t)%4=0
 higher:4<=j->2<=a->3<=t->3<=t+ klA z t->mark
theorem Test.hard (C:Test x A T V W J z t b) (D:Tape A T) (a:ℤ)
 (b1:1<=a->1<=b) (b2:2<=a->3<=b) (b3:z<0->3*a>=2*t+3->t+2<=b):
 Hard D.j a z t (D.fee x) (Ge x (∂ V) 1):=by
 have tp:=C.tp
 have fl:=D.fl C.af C.tf
 have stage2 (h:2<=D.j):
   Test x D.R T (V+A) (W+D.R) J (kls z t) t b:=
  C.shift (D.az (by first|grind -ring(liaSteps:=4000)|omega)) (D.rr h) (by
   have p:=fl.az (by first|grind -ring(liaSteps:=4000)|omega)
   have q:=fl.sz h
   unfold kls;first|grind -ring(liaSteps:=4000)|omega)
 have stage3 (h:3<=D.j):
   Test x D.U T (V+A+D.R) (W+D.R+D.U) J (klA z t) t b:=
  (stage2 (by first|grind -ring(liaSteps:=4000)|omega)).shift (D.rz h) (D.uu h) (by
   have p:=fl.rz h
   have q:=fl.sz (by first|grind -ring(liaSteps:=4000)|omega)
   unfold klA kls;first|grind -ring(liaSteps:=4000)|omega)
 refine ⟨?_,fun h=>C.par (D.az h),?_,?_,?_,?_,?_,fun h=>(stage2 (by first|grind -ring(liaSteps:=4000)|omega)).par (D.rz h),
  ?_,?_,fun h=>(stage3 (by first|grind -ring(liaSteps:=4000)|omega)).par (D.uz h),?_⟩
 ·intro h hz he
  rw[D.f0 h]
  exact C.logarithm (D.a h) hz (he.imp_left b1)
 ·intro h ha ht hz
  exact C.mark (D.az h) (by first|grind -ring(liaSteps:=4000)|omega) (b2 ha)
 ·intro h hz ha
  rw[D.f1 h]
  have l:=C.logT (D.s h) hz
  have m:=b3 hz ha
  first|grind -ring(liaSteps:=4000)|omega
 ·intro h ha hz
  rw[D.f1 h]
  have l:=C.logT (D.s h) (by first|grind -ring(liaSteps:=4000)|omega)
  have m:=b1 ha
  first|grind -ring(liaSteps:=4000)|omega
 ·intro h _ ha z1
  exact C.markT (D.sz h) (b3 (by first|grind -ring(liaSteps:=4000)|omega) ha)
 ·intro h hz ht
  rw[D.f2 h]
  exact (stage2 h.ge).pulse (D.r h) hz ht
 ·intro h ha ht hz
  have v:=(stage2 (by first|grind -ring(liaSteps:=4000)|omega)).mark (D.rz h) (by first|grind -ring(liaSteps:=4000)|omega) (b2 ha)
  rwa [ufR,D.az (by first|grind -ring(liaSteps:=4000)|omega),add_zero] at v
 ·intro h hz ht
  rw[D.f3 h]
  exact (stage3 h.ge).last (D.u h) hz ht
 ·intro h ha ht hz
  have u:=(stage3 (by first|grind -ring(liaSteps:=4000)|omega)).mark (D.uz h) (by first|grind -ring(liaSteps:=4000)|omega) (b2 ha)
  rwa [ufR,ufR,D.az (by first|grind -ring(liaSteps:=4000)|omega),D.rz (by first|grind -ring(liaSteps:=4000)|omega),add_zero,add_zero] at u
def ufA (a ρ τ y t:ℤ):ℤ:=
 min ((3*a+1)/2) (min ((4*a+3*y+4*ρ+1)/2) (t+4*τ-y-max 0 (-(a+y+ρ-2*τ))))
def fee64 (z t b:ℤ):ℤ:=min 0 ((min b (t+min z 0)+1)/2-1)-z
structure Law64 (l:ℕ) (a H ρ τ y t φ:ℤ):Prop where
 zero:l=0->fee64 (a+y+ρ-2*τ) t (ufA a ρ τ y t)<=φ
 one:l=1->a+y+ρ-2*τ<0->min (ufA a ρ τ y t-1) t-(a+y+ρ-2*τ)-t<=φ
 two:l=2->fee64 (kls (a+y+ρ-2*τ) t) t (ufA a ρ τ y t)<=φ
 three:l=3->fee64 (klA (a+y+ρ-2*τ) t) t (ufA a ρ τ y t)<=φ
 cap:2<=l->a<4*(2*τ-ρ-y)->a-H-y<2*(2*τ-ρ-y)->8*a+20*ρ-8*τ+12*y<4*a→
  4*(ufA a ρ τ y t-1-t)<=8*a+20*ρ-8*τ+12*y
 stop3:3<=l->a<4*(2*τ-ρ-y)->a-H-y<2*(2*τ-ρ-y)->8*a+20*ρ-8*τ+12*y<4*a→
  8*a+20*ρ-8*τ+12*y<8->3<=ufA a ρ τ y t->3<=t->3<=t+kls (a+y+ρ-2*τ) t->False
 stop:4<=l->a<4*(2*τ-ρ-y)->a-H-y<2*(2*τ-ρ-y)->8*a+20*ρ-8*τ+12*y<4*a→
  8*a+20*ρ-8*τ+12*y<8->3<=ufA a ρ τ y t->3<=t->3<=t+klA (a+y+ρ-2*τ) t->False
end Jet60
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
section
structure Site (k l:ℕ) (a H ρ τ y t φ i m:ℤ):Prop where
 kind:k<=4
 ha:0<=a
 ht:0<=τ
 intt:2*t=a+H+y
 nn:0<=i
 mn:0<=m
 one:k=1->2<=a->1<=H->4<=τ->1<=i
 two:k=2->1<=a->1<=H->8<=τ->1<=i
 node:k<=3->y=if 0<τ then 1 else 0
 low:k<=1-> -1<=H
 mid:2<=k->0<=H
 z:k=0→
  (-12<=8*a+20*ρ-8*τ)/\
  ((τ=0/\a<=8*a+20*ρ-8*τ+13)\/(0<τ/\(a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16)))
 o:k=1→
  (-8<=8*a+20*ρ-8*τ)/\
  ((τ=0/\a<=8*a+20*ρ-8*τ+11)\/(0<τ/\(a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+12)))/\
  (8*a+20*ρ-8*τ= -8->0<τ/\a+1<=H)/\
  (8*a+20*ρ-8*τ= -4->(τ=0->a=7->5<=H)/\(τ=4->a=1->1<=H))/\
  (τ=2->a=2->8*a+20*ρ-8*τ=0->H≠ -1)
 d:k=2→
  (0<=8*a+20*ρ-8*τ)/\
  ((τ=0/\a<=8*a+20*ρ-8*τ)\/(0<τ/\(a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H-4)))/\
  (8*a+20*ρ-8*τ=0->(0<τ->a+1<=H)/\(τ=0->a=0))/\
  (τ=4->8*a+20*ρ-8*τ=4->a%2=1->1<=H)/\
  (τ=2\/τ=4->ρ=0->8*a+20*ρ-8*τ=8->H≠0)/\
  (8*a+20*ρ-8*τ=0->τ=4->a≠4)
 tri:k=3→
  (16<=8*a+20*ρ-8*τ)/\a=1/\
  (τ=4->8*a+20*ρ-8*τ=16->H≠0)
 out:k=4→
  (0<=y/\y<=1)/\(0<τ->y=0)/\(0<=8*a+20*ρ-8*τ)/\
  (τ=0->a%2=1->1<=8*a+20*ρ-8*τ)/\
  (a<=8*a+20*ρ-8*τ+3*y\/4*a<=8*a+20*ρ-8*τ+4*H)/\
  (0<τ->8*a+20*ρ-8*τ=0->a<=H/\(a%2=1->ρ<= -2/\8*τ<=3*a))/\
  (τ=2->8*a+20*ρ-8*τ=4->1<=H)/\
  (τ=4->a=2->ρ=1->H≠0)/\
  (τ=4->a=4->ρ=0->H≠6)
 extra:k=4→
  (τ=1->8*a+20*ρ-8*τ=4->H≠0)/\
  (τ=2->8*a+20*ρ-8*τ=8->a=8->H≠0)/\
  (8*a+20*ρ-8*τ=0->τ=0->a=0)/\
  (8*a+20*ρ-8*τ=0->a=H->2<=l->l<=4->8<=τ->3<=a->False)/\
  (8*a+20*ρ-8*τ=0->a=H->3<=l->l<=4->τ=32->a=2->False)/\
  (l=0->8*a+20*ρ-8*τ=0->8<=τ->0<a->a+y+ρ-2*τ<0→
    -(a+y+ρ-2*τ)<=φ\/t+(a+y+ρ-2*τ)<=2*(φ+(a+y+ρ-2*τ)+1))
 fl:l<=4->Floor60 l (a+y+ρ-2*τ) t φ
 hit:k=1->τ=4->a=3->ρ=0->H=4->3<=l->l<=4->1<=m
 boost:k=4->τ=4->a=4->ρ=0->H=4->l<=2->3<=φ/\l≠2
 deep:k=4->τ=16->a=6->ρ=4->l=0->3<=φ
 hard:l<=4->8<=τ->((k=1/\8*a+20*ρ-8*τ= -8)\/(k=2/\8*a+20*ρ-8*τ=0))→
  Hard l a (a+y+ρ-2*τ) t φ (a<=1\/(k=1/\1<=m))
 ext62:k=4→
   (∃ θ γ u:ℤ,ubQ.BetaExteriorOrders a H ρ τ y θ γ u)/\
   (τ=0->ρ<0->ubQ.YKP a H ρ y)
 fresh:k=2->τ=4->a=2->ρ=1->H=1->l<=2->l=0/\2<=φ
 fresh1:k=1->τ=8->a=1->ρ=3->H=0->False
 boost63:k=4->l=1->τ=8->a=8->ρ=0->H=8->8<=φ
 node63:k<=3->∃ θ γ u:ℤ,ubQ.BetaNodeOrders k a H ρ τ y θ γ u
 outsideFour64:k=4->l=0->τ=4->a=5->ρ=0->H=1->0<=φ
 law64:l<=4->8<=τ->Law64 l a H ρ τ y t φ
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
def Rate.pen (r:Rate) (k:ℕ) (a:ℤ):ℤ:=if k=2/\1<=a then r.e else 0
def i8 (p:Mix) (r:Rate) (h:ℤ) (l:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m->h∣τ →
 r.den*(a%2)+r.pen k a<=
 p.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-h)) φ+r.node k+(r.i*i+r.m*m)
def Rate.total (r:Rate) (X₀ n0 n1 v den E i m:ℤ):Prop:=
 r.den*den+r.e*E<=X₀+(r.z*n0+r.o*n1-r.v*v)+(r.i*i+r.m*m)
def Rate.paid (r:Rate) (price W n0 n1 v den E i m:ℤ):Prop:=
 price*262144+10000000+r.den*den<=4000000*W+r.z*n0+r.o*n1-r.v*v+r.i*i+r.m*m-r.e*E
structure Bounds (W A R H Y₀ S U C B:ℤ):Prop where
 hm:H<=W-2
 hu:8*A+20*R+S-8*U<=8*W-24
 hy:Y₀=S
 he:8*U<=S
 hc:8*C<=8*U+S
 hn:0<=U
 hb:B<=0
 alt:A+4*R<=W-4\/3*A+8*R+S-8*U<=3*W-8
def low (small:Bool):Rate:=
 ⟨6872758,3373011,3992945,872902,if small then 69876 else 139752,124143,if small then 293490 else 586980⟩
def tall:Rate:=⟨7203538,3563967,3925743,826267,142488,73212,909501⟩
def jo:Rate:=⟨6907481,3392191,3594175,871237,146630,120513,734600⟩
def cross:Rate:=⟨9137948,4568440,4503680,432288,0,0,0⟩
def klJ (h:ℤ) (l:ℕ) (W n0 n1 v den E i m:ℤ):Prop:=
 ∃ A R H Y₀ S U C B:ℤ,Bounds W A R H Y₀ S U C B/\
  ∀ (p:Mix) (r:Rate),i8 p r h l→
   r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m
end
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ
theorem Site.uv5 {k l:ℕ} {a H ρ τ y t φ i m:ℤ}
    (s:Site k l a H ρ τ y t φ i m) (hk:k<=3) (pos:0<τ) :
    4*a<=8*a+20*ρ-8*τ+4*H+16-4*uhx k\/
    a+16*τ+3*H<=8*a+20*ρ-8*τ+13-2*uhx k\/
    3*a+32*τ<=8*a+20*ρ-8*τ+20-5*ufX k:=by
  obtain ⟨θ,γ,u,B⟩:=s.node63 hk
  have one:y=1:=(s.node hk).trans (if_pos pos)
  have wr:=B.middle_wronskian_contact
  have eq:=B.wronskian_order
  by_cases h:a-4*u<=a+3+y+4*ρ-8*τ
  ·left;first|grind -ring(liaSteps:=4000)|omega
  by_cases r:1+H-2*u<=a+3+y+4*ρ-8*τ
  ·right;left;first|grind -ring(liaSteps:=4000)|omega
  have ct:=(B.unique_minimum_contact (a+3+y+4*ρ-8*τ)
    (Or.inr (Or.inr ⟨rfl,lt_of_not_ge h,lt_of_not_ge r⟩))).1
  right;right;first|grind -ring(liaSteps:=4000)|omega
theorem Site.umi {l:ℕ} {a H ρ τ y t φ i m:ℤ}
  (s:Site 2 l a H ρ τ y t φ i m) (pos:0<τ) :
  4*a<=8*a+20*ρ-8*τ+4*H-4\/
  a+16*τ+3*H<=8*a+20*ρ-8*τ+3\/
  3*a+32*τ<=8*a+20*ρ-8*τ+5:=by
 have h:=s.uv5 (by decide) pos
 norm_num [uhx,ufX] at h
 first|grind -ring(liaSteps:=4000)|omega
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaPolar63
section UnitBetaLocal64u0x8hi
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 8500000
theorem il {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=0):
 826267*(a%2)<=479922*(8*a+20*ρ-8*τ)+260671*H-100047*a+446573*y-280000*τ+379395*φ+7203538+142488*i+909501*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have pl:=f.a jl
 have weak:-1<=φ:=by clear*-pl;first|grind -ring(liaSteps:=4000)|omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have big:8<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 rw [ite_eq_left (by first|grind -ring(liaSteps:=4000)|omega:0<τ)] at hy
 have law:=s.law64 (by first|grind -ring(liaSteps:=4000)|omega) big
 have paid:=law.zero jl
 simp only [fee64,ufA,klA,kls] at paid
 by_cases low:8*a+20*ρ-8*τ= -12
 · grind -ring (liaSteps:=30000)
 grind -ring (liaSteps:=30000)
theorem im {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=0):
 826267*(a%2)<=479922*(8*a+20*ρ-8*τ)+260671*H-100047*a+446573*y-280000*τ+379395*φ+3563967+142488*i+909501*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have pay:=s.one rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have pl:=f.a jl
 have weak:-1<=φ:=by clear*-pl;first|grind -ring(liaSteps:=4000)|omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have big:8<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 rw [ite_eq_left (by first|grind -ring(liaSteps:=4000)|omega:0<τ)] at hy
 have law:=s.law64 (by first|grind -ring(liaSteps:=4000)|omega) big
 have paid:=law.zero jl
 simp only [fee64,ufA,klA,kls] at paid
 grind -ring (liaSteps:=30000)
theorem io {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=0):
 826267*(a%2)+(if 1<=a then 73212 else 0)<=479922*(8*a+20*ρ-8*τ)+260671*H-100047*a+446573*y-280000*τ+379395*φ+142488*i+909501*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,pol,pos,tr1,tr2,tr3⟩:=s.d rfl
 have pay:=s.two rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have pl:=f.a jl
 have weak:-1<=φ:=by clear*-pl;first|grind -ring(liaSteps:=4000)|omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have big:8<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 rw [ite_eq_left (by first|grind -ring(liaSteps:=4000)|omega:0<τ)] at hy
 have law:=s.law64 (by first|grind -ring(liaSteps:=4000)|omega) big
 have paid:=law.zero jl
 simp only [fee64,ufA,klA,kls] at paid
 grind -ring (liaSteps:=30000)
theorem iu {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=0):
 826267*(a%2)<=479922*(8*a+20*ρ-8*τ)+260671*H-100047*a+446573*y-280000*τ+379395*φ-3925743:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have pl:=f.a jl
 have weak:-1<=φ:=by clear*-pl;first|grind -ring(liaSteps:=4000)|omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have big:8<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 rw [ite_eq_left (by first|grind -ring(liaSteps:=4000)|omega:0<τ)] at hy
 have law:=s.law64 (by first|grind -ring(liaSteps:=4000)|omega) big
 have paid:=law.zero jl
 simp only [fee64,ufA,klA,kls] at paid
 grind -ring (liaSteps:=30000)
theorem iy {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=0):
 826267*(a%2)<=479922*(8*a+20*ρ-8*τ)+260671*H-100047*a+446573*y-280000*τ+379395*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have pl:=f.a jl
 have weak:-1<=φ:=by clear*-pl;first|grind -ring(liaSteps:=4000)|omega
 have extra:=s.extra rfl
 have deep:=s.deep rfl
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=70000) (splits:=15)
 have big:8<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 have sy:=yu (by first|grind -ring(liaSteps:=4000)|omega)
 have law:=s.law64 (by first|grind -ring(liaSteps:=4000)|omega) big
 have paid:=law.zero jl
 simp only [fee64,ufA,klA,kls] at paid
 by_cases low:8*a+20*ρ-8*τ= 0
 · grind -ring (liaSteps:=70000) (splits:=15)
 grind -ring (liaSteps:=70000) (splits:=15)
theorem iz {h:ℤ} {l:ℕ} (level:8∣h) (jl:l=0):
 i8 ⟨479922,260671,-100047,446573,-280000,0,379395⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 have dw:=dvd_trans level dv
 interval_cases k
 ·have c:=il row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
 ·have c:=im row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
 ·have c:=io row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
 ·have c:=iu row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
 ·have c:=iy row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
theorem klP {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),i8 p r h l→
  r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:8∣h) (jl:l=0):
 Rate.paid tall 4087036 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (iz level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaLocal64u0x8hi
section UnitBetaLocal64u1x8hi
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 8500000
theorem iQ {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=1):
 826267*(a%2)<=483754*(8*a+20*ρ-8*τ)+191205*H-61237*a+463341*y-280000*τ+248256*φ+7203538+142488*i+909501*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have pl:=f.s jl
 have weak:-1<=φ:=by clear*-pl;first|grind -ring(liaSteps:=4000)|omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have big:8<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 rw [ite_eq_left (by first|grind -ring(liaSteps:=4000)|omega:0<τ)] at hy
 have law:=s.law64 (by first|grind -ring(liaSteps:=4000)|omega) big
 have paid:=law.one jl
 simp only [fee64,ufA,klA,kls] at paid
 by_cases low:8*a+20*ρ-8*τ= -12
 · grind -ring (liaSteps:=30000)
 grind -ring (liaSteps:=30000)
theorem iR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=1):
 826267*(a%2)<=483754*(8*a+20*ρ-8*τ)+191205*H-61237*a+463341*y-280000*τ+248256*φ+3563967+142488*i+909501*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have pay:=s.one rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have pl:=f.s jl
 have weak:-1<=φ:=by clear*-pl;first|grind -ring(liaSteps:=4000)|omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have big:8<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 rw [ite_eq_left (by first|grind -ring(liaSteps:=4000)|omega:0<τ)] at hy
 have law:=s.law64 (by first|grind -ring(liaSteps:=4000)|omega) big
 have paid:=law.one jl
 simp only [fee64,ufA,klA,kls] at paid
 grind -ring (liaSteps:=30000)
theorem iS {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=1):
 826267*(a%2)+(if 1<=a then 73212 else 0)<=483754*(8*a+20*ρ-8*τ)+191205*H-61237*a+463341*y-280000*τ+248256*φ+142488*i+909501*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,pol,pos,tr1,tr2,tr3⟩:=s.d rfl
 have pay:=s.two rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have pl:=f.s jl
 have weak:-1<=φ:=by clear*-pl;first|grind -ring(liaSteps:=4000)|omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have big:8<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 rw [ite_eq_left (by first|grind -ring(liaSteps:=4000)|omega:0<τ)] at hy
 have law:=s.law64 (by first|grind -ring(liaSteps:=4000)|omega) big
 have paid:=law.one jl
 simp only [fee64,ufA,klA,kls] at paid
 grind -ring (liaSteps:=30000)
theorem iT {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=1):
 826267*(a%2)<=483754*(8*a+20*ρ-8*τ)+191205*H-61237*a+463341*y-280000*τ+248256*φ-3925743:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have pl:=f.s jl
 have weak:-1<=φ:=by clear*-pl;first|grind -ring(liaSteps:=4000)|omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have big:8<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 rw [ite_eq_left (by first|grind -ring(liaSteps:=4000)|omega:0<τ)] at hy
 have law:=s.law64 (by first|grind -ring(liaSteps:=4000)|omega) big
 have paid:=law.one jl
 simp only [fee64,ufA,klA,kls] at paid
 grind -ring (liaSteps:=30000)
theorem iU {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=1):
 826267*(a%2)<=483754*(8*a+20*ρ-8*τ)+191205*H-61237*a+463341*y-280000*τ+248256*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have pl:=f.s jl
 have weak:-1<=φ:=by clear*-pl;first|grind -ring(liaSteps:=4000)|omega
 have az:=f.az (by first|grind -ring(liaSteps:=4000)|omega)
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have big:8<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 have sy:=yu (by first|grind -ring(liaSteps:=4000)|omega)
 have law:=s.law64 (by first|grind -ring(liaSteps:=4000)|omega) big
 have paid:=law.one jl
 simp only [fee64,ufA,klA,kls] at paid
 by_cases low:8*a+20*ρ-8*τ= 0
 · grind -ring (liaSteps:=30000)
 grind -ring (liaSteps:=30000)
theorem iV {h:ℤ} {l:ℕ} (level:8∣h) (jl:l=1):
 i8 ⟨483754,191205,-61237,463341,-280000,0,248256⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 have dw:=dvd_trans level dv
 interval_cases k
 ·have c:=iQ row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
 ·have c:=iR row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
 ·have c:=iS row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
 ·have c:=iT row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
 ·have c:=iU row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
theorem klU {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),i8 p r h l→
  r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:8∣h) (jl:l=1):
 Rate.paid tall 4087036 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (iV level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaLocal64u1x8hi
section UnitBetaLocal64u2x8hi
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 3200000
private theorem a7 {a ρ τ y t φ r:ℤ} (big:8<=τ)
 (ha:0<=a) (ht:0<=t) (y0:0<=y) (y1:y<=1) (d:-12<=8*a+20*ρ-8*τ)
 (ff:fee64 r t (ufA a ρ τ y t)<=φ):
  -r-1<=φ\/2*φ>=t-r-2:=by
 have z:=show 0<=ufA a ρ τ y t by unfold ufA;first|grind -ring(liaSteps:=4000)|omega
 unfold fee64 at ff
 first|grind -ring(liaSteps:=4000)|omega
private theorem a8 {l:ℕ} {a H ρ τ y t φ:ℤ} (big:8<=τ)
 (ha:0<=a) (he:2*t=a+H+y) (hm:-1<=H) (y0:0<=y) (y1:y<=1) (d:-12<=8*a+20*ρ-8*τ)
 (law:Law64 l a H ρ τ y t φ) (jl:2<=l):
  a>=4*(2*τ-ρ-y)\/a-H-y>=2*(2*τ-ρ-y)\/4*a<=8*a+20*ρ-8*τ+12*y\/
  2*(3*a-2*t-2)<=8*a+20*ρ-8*τ+12*y\/
  2*(4*a+3*y+4*ρ-2*t-2)<=8*a+20*ρ-8*τ+12*y\/
  4*(4*τ-y-max 0 (-(a+y+ρ-2*τ))-1)<=8*a+20*ρ-8*τ+12*y:=by
 by_contra! n
 obtain ⟨na,nh,nl,nu,nv,nw⟩:=n
 have q:=law.cap jl na nh nl
 unfold ufA at q
 first|grind -ring(liaSteps:=4000)|omega
theorem iW {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=2):
 826267*(a%2)<=473926*(8*a+20*ρ-8*τ)+442326*H-233734*a+395378*y-295808*τ+789439*φ+7203538+142488*i+909501*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have pl:=f.r jl
 have weak:-1<=φ:=by clear*-pl;first|grind -ring(liaSteps:=4000)|omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have az:=f.az (by first|grind -ring(liaSteps:=4000)|omega)
 have sz:=f.sz (by first|grind -ring(liaSteps:=4000)|omega)
 have big:8<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 rw[ite_eq_left (by first|grind -ring(liaSteps:=4000)|omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · first|grind -ring(liaSteps:=4000)|omega
 have law:=s.law64 (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega)
 have a9:0<=t:=by clear*-tt ha mh hy;first|grind -ring(liaSteps:=4000)|omega
 have dd:-12<=8*a+20*ρ-8*τ:=by first|grind -ring(liaSteps:=4000)|omega
 have py:0<=y:=by first|grind -ring(liaSteps:=4000)|omega
 have yy:y<=1:=by first|grind -ring(liaSteps:=4000)|omega
 have paid:=a7 (by first|grind -ring(liaSteps:=4000)|omega) ha a9 py yy dd (law.two jl)
 simp only [kls] at paid
 have hh:=a8 (by first|grind -ring(liaSteps:=4000)|omega) ha tt (by first|grind -ring(liaSteps:=4000)|omega) py yy dd law (by first|grind -ring(liaSteps:=4000)|omega)
 by_contra! no
 have ab:4*a<=8*a+20*ρ-8*τ+12*y\/2*a<=2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear*-ha tt mh hn mn hy weak no hh big d pol;first|grind -ring(liaSteps:=4000)|omega
 clear*- ha tt mh hn mn hy weak no big d pol ab paid az sz dv
 by_cases odd74:a%2=0 <;> first|grind -ring (liaSteps:=30000)|omega
theorem iX {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=2):
 826267*(a%2)<=473926*(8*a+20*ρ-8*τ)+442326*H-233734*a+395378*y-295808*τ+789439*φ+3563967+142488*i+909501*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have pay:=s.one rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have pl:=f.r jl
 have weak:-1<=φ:=by clear*-pl;first|grind -ring(liaSteps:=4000)|omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have az:=f.az (by first|grind -ring(liaSteps:=4000)|omega)
 have sz:=f.sz (by first|grind -ring(liaSteps:=4000)|omega)
 have big:8<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 rw[ite_eq_left (by first|grind -ring(liaSteps:=4000)|omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · first|grind -ring(liaSteps:=4000)|omega
 have law:=s.law64 (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega)
 have ai:0<=t:=by clear*-tt ha mh hy;first|grind -ring(liaSteps:=4000)|omega
 have dd:-12<=8*a+20*ρ-8*τ:=by first|grind -ring(liaSteps:=4000)|omega
 have py:0<=y:=by first|grind -ring(liaSteps:=4000)|omega
 have yy:y<=1:=by first|grind -ring(liaSteps:=4000)|omega
 have paid:=a7 (by first|grind -ring(liaSteps:=4000)|omega) ha ai py yy dd (law.two jl)
 simp only [kls] at paid
 have hh:=a8 (by first|grind -ring(liaSteps:=4000)|omega) ha tt (by first|grind -ring(liaSteps:=4000)|omega) py yy dd law (by first|grind -ring(liaSteps:=4000)|omega)
 by_contra! no
 have ab:4*a<=8*a+20*ρ-8*τ+12*y\/2*a<=2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear*-ha tt mh hn mn hy weak no hh big d pol;first|grind -ring(liaSteps:=4000)|omega
 by_cases de:8*a+20*ρ-8*τ= -8
 · have hH:=(pos de).2
   have hard:=s.hard (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega)
   have top:τ<=47:=by clear*-ha tt mh hn mn hy weak no ab paid hH de big;first|grind -ring(liaSteps:=4000)|omega
   have vals:τ=8\/τ=16\/τ=24\/τ=32\/τ=40:=by clear*-top big dv;first|grind -ring(liaSteps:=4000)|omega
   have he:=hard.second jl
   unfold kls at he
   rcases vals with rfl|rfl|rfl|rfl|rfl
   · have am:a<=9:=by clear*-ha tt mh hn mn hy weak no ab paid hH de;first|grind -ring(liaSteps:=4000)|omega
     have res:a%10=7:=by clear*-de az hy;first|grind -ring(liaSteps:=4000)|omega
     have span:a=7:=by clear*-am ha res;first|grind -ring(liaSteps:=4000)|omega
     clear*- span ha tt mh hn mn hy weak no ab paid hH de sz pl he pay
     rcases span with rfl;first|grind -ring(liaSteps:=4000)|omega
   · have am:a<=4:=by clear*- ha tt mh hn mn hy weak no ab paid hH de;by_cases odd75:a%2=0 <;> first|grind -ring (liaSteps:=30000)|omega
     have res:a%10=5:=by clear*-de az hy;first|grind -ring(liaSteps:=4000)|omega
     clear*-ha am res;first|grind -ring(liaSteps:=4000)|omega
   · have am:a<=1:=by clear*-ha tt mh hn mn hy weak no ab paid hH de;first|grind -ring(liaSteps:=4000)|omega
     have res:a%10=3:=by clear*-de az hy;first|grind -ring(liaSteps:=4000)|omega
     clear*-ha am res;first|grind -ring(liaSteps:=4000)|omega
   · have am:a<=0:=by clear*-ha tt mh hn mn hy weak no ab paid hH de;first|grind -ring(liaSteps:=4000)|omega
     have res:a%10=1:=by clear*-de az hy;first|grind -ring(liaSteps:=4000)|omega
     clear*-ha am res;first|grind -ring(liaSteps:=4000)|omega
   · have am:a<=0:=by clear*-ha tt mh hn mn hy weak no ab paid hH de;first|grind -ring(liaSteps:=4000)|omega
     have res:a%10=9:=by clear*-de az hy;first|grind -ring(liaSteps:=4000)|omega
     clear*-ha am res;first|grind -ring(liaSteps:=4000)|omega
 have aj: -4<=8*a+20*ρ-8*τ:=by clear*-d de;first|grind -ring(liaSteps:=4000)|omega
 by_cases de:8*a+20*ρ-8*τ= -4
 · have hH:=pol
   have top:τ<=15:=by clear*-ha tt mh hn mn hy weak no ab paid hH de big;first|grind -ring(liaSteps:=4000)|omega
   have vals:τ=8:=by clear*-top big dv;first|grind -ring(liaSteps:=4000)|omega
   rcases vals with rfl
   · have am:a<=7:=by clear*-ha tt mh hn mn hy weak no ab paid hH de;first|grind -ring(liaSteps:=4000)|omega
     have res:a%10=0:=by clear*-de az hy;first|grind -ring(liaSteps:=4000)|omega
     have span:a=0:=by clear*-am ha res;first|grind -ring(liaSteps:=4000)|omega
     clear*- span ha tt mh hn mn hy weak no ab paid hH de sz pl pay
     rcases span with rfl;first|grind -ring(liaSteps:=4000)|omega
 have a9: 0<=8*a+20*ρ-8*τ:=by clear*-aj de;first|grind -ring(liaSteps:=4000)|omega
 clear*-ha tt mh hn mn hy weak no big a9 pol ab paid;first|grind -ring(liaSteps:=4000)|omega
theorem iY {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=2):
 826267*(a%2)+(if 1<=a then 73212 else 0)<=473926*(8*a+20*ρ-8*τ)+442326*H-233734*a+395378*y-295808*τ+789439*φ+142488*i+909501*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,pol,pos,tr1,tr2,tr3⟩:=s.d rfl
 have pay:=s.two rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have pl:=f.r jl
 have weak:-1<=φ:=by clear*-pl;first|grind -ring(liaSteps:=4000)|omega
 have az:=f.az (by first|grind -ring(liaSteps:=4000)|omega)
 have sz:=f.sz (by first|grind -ring(liaSteps:=4000)|omega)
 by_cases zero:τ=0
 · subst τ
   simp only [if_neg (by decide:¬ (0:ℤ)<0)] at hy
   subst y
   have a9:a<=8*a+20*ρ:=by clear*-pol;first|grind -ring(liaSteps:=4000)|omega
   by_cases many73:8<=8*a+20*ρ
   · clear*-many73 a9 ha mh weak hn mn;first|grind -ring(liaSteps:=4000)|omega
   have ak:8*a+20*ρ=0\/8*a+20*ρ=4:=by clear*-d many73;first|grind -ring(liaSteps:=4000)|omega
   obtain h|h:=ak
   · have aa:a=0:=by clear*-ha h a9;first|grind -ring(liaSteps:=4000)|omega
     subst a
     have rr:ρ=0:=by clear*-h;first|grind -ring(liaSteps:=4000)|omega
     subst ρ
     clear*- tt mh pl sz hn mn
     by_cases high73:2<=H <;> first|grind -ring(liaSteps:=4000)|omega
   · have aa:a=3:=by clear*-ha h a9;first|grind -ring(liaSteps:=4000)|omega
     clear*-h aa tt mh pl sz hn mn;first|grind -ring(liaSteps:=4000)|omega
 have az:=f.az (by first|grind -ring(liaSteps:=4000)|omega)
 have sz:=f.sz (by first|grind -ring(liaSteps:=4000)|omega)
 have big:8<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 rw[ite_eq_left (by first|grind -ring(liaSteps:=4000)|omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · first|grind -ring(liaSteps:=4000)|omega
 have law:=s.law64 (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega)
 have ap:0<=t:=by clear*-tt ha mh hy;first|grind -ring(liaSteps:=4000)|omega
 have dd:-12<=8*a+20*ρ-8*τ:=by first|grind -ring(liaSteps:=4000)|omega
 have py:0<=y:=by first|grind -ring(liaSteps:=4000)|omega
 have yy:y<=1:=by first|grind -ring(liaSteps:=4000)|omega
 have paid:=a7 (by first|grind -ring(liaSteps:=4000)|omega) ha ap py yy dd (law.two jl)
 simp only [kls] at paid
 have hh:=a8 (by first|grind -ring(liaSteps:=4000)|omega) ha tt (by first|grind -ring(liaSteps:=4000)|omega) py yy dd law (by first|grind -ring(liaSteps:=4000)|omega)
 by_contra! no
 have ab:4*a<=8*a+20*ρ-8*τ+12*y\/2*a<=2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear*-ha tt mh hn mn hy weak no hh big d pol;first|grind -ring(liaSteps:=4000)|omega
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos de).1 (by first|grind -ring(liaSteps:=4000)|omega)
   have hard:=s.hard (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega)
   have top:τ<=39:=by clear*-ha tt mh hn mn hy weak no ab paid hH de big;first|grind -ring(liaSteps:=4000)|omega
   have vals:τ=8\/τ=16\/τ=24\/τ=32:=by clear*-top big dv;first|grind -ring(liaSteps:=4000)|omega
   have he:=hard.second jl
   unfold kls at he
   rcases vals with rfl|rfl|rfl|rfl
   · have am:a<=11:=by clear*-ha tt mh hn mn hy weak no ab paid hH de;first|grind -ring(liaSteps:=4000)|omega
     have res:a%10=3:=by clear*-de az hy;first|grind -ring(liaSteps:=4000)|omega
     have span:a=3:=by clear*-am ha res;first|grind -ring(liaSteps:=4000)|omega
     have ai:=law.two jl
     unfold kls fee64 ufA at ai
     have aj:4<=H/\(H=4->3<=φ)/\(H=8->2<=φ):=by
      clear*-hH span tt de hy ai;first|grind -ring(liaSteps:=4000)|omega
     clear*- span tt hn mn hy weak no de sz pay aj
     rcases span with rfl;first|grind -ring(liaSteps:=4000)|omega
   · have am:a<=14:=by clear*-ha tt mh hn mn hy weak no ab paid hH de;first|grind -ring(liaSteps:=4000)|omega
     have res:a%10=1:=by clear*-de az hy;first|grind -ring(liaSteps:=4000)|omega
     have span:a=1\/a=11:=by clear*-am ha res;first|grind -ring(liaSteps:=4000)|omega
     clear*- span ha tt mh hn mn hy weak no ab paid hH de sz pl he pay
     rcases span with rfl|rfl <;> first|grind -ring(liaSteps:=4000)|omega
   · have am:a<=0:=by clear*-ha tt mh hn mn hy weak no ab paid hH de;first|grind -ring(liaSteps:=4000)|omega
     have res:a%10=9:=by clear*-de az hy;first|grind -ring(liaSteps:=4000)|omega
     clear*-ha am res;first|grind -ring(liaSteps:=4000)|omega
   · have am:a<=0:=by clear*-ha tt mh hn mn hy weak no ab paid hH de;first|grind -ring(liaSteps:=4000)|omega
     have res:a%10=7:=by clear*-de az hy;first|grind -ring(liaSteps:=4000)|omega
     clear*-ha am res;first|grind -ring(liaSteps:=4000)|omega
 have ao: 4<=8*a+20*ρ-8*τ:=by clear*-d de;first|grind -ring(liaSteps:=4000)|omega
 by_cases de:8*a+20*ρ-8*τ= 4
 · have hH:=pol
   have top:τ<=15:=by clear*- ha tt mh hn mn hy weak no ab paid hH de big az sz dv;first|grind -ring (liaSteps:=30000)|omega
   have vals:τ=8:=by clear*-top big dv;first|grind -ring(liaSteps:=4000)|omega
   rcases vals with rfl
   · have am:a<=4:=by clear*-ha tt mh hn mn hy weak no ab paid hH de;first|grind -ring(liaSteps:=4000)|omega
     have res:a%10=6:=by clear*-de az hy;first|grind -ring(liaSteps:=4000)|omega
     clear*-ha am res;first|grind -ring(liaSteps:=4000)|omega
 have al: 8<=8*a+20*ρ-8*τ:=by clear*-ao de;first|grind -ring(liaSteps:=4000)|omega
 clear*- ha tt mh hn mn hy weak no big al pol ab paid
 by_cases odd75:a%2=0 <;> first|grind -ring (liaSteps:=30000)|omega
theorem iZ {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=2):
 826267*(a%2)<=473926*(8*a+20*ρ-8*τ)+442326*H-233734*a+395378*y-295808*τ+789439*φ-3925743:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have pl:=f.r jl
 have weak:-1<=φ:=by clear*-pl;first|grind -ring(liaSteps:=4000)|omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have big:8<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 rw[ite_eq_left (by first|grind -ring(liaSteps:=4000)|omega:0<τ)] at hy
 have pol:=sim
 have law:=s.law64 (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega)
 have a9:0<=t:=by clear*-tt ha mh hy;first|grind -ring(liaSteps:=4000)|omega
 have dd:-12<=8*a+20*ρ-8*τ:=by first|grind -ring(liaSteps:=4000)|omega
 have py:0<=y:=by first|grind -ring(liaSteps:=4000)|omega
 have yy:y<=1:=by first|grind -ring(liaSteps:=4000)|omega
 have paid:=a7 (by first|grind -ring(liaSteps:=4000)|omega) ha a9 py yy dd (law.two jl)
 simp only [kls] at paid
 have hh:=a8 (by first|grind -ring(liaSteps:=4000)|omega) ha tt (by first|grind -ring(liaSteps:=4000)|omega) py yy dd law (by first|grind -ring(liaSteps:=4000)|omega)
 by_contra! no
 have ab:4*a<=8*a+20*ρ-8*τ+12*y\/2*a<=2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear*-ha tt mh hn mn hy weak no hh big d pol;first|grind -ring(liaSteps:=4000)|omega
 clear*-ha tt mh hn mn hy weak no big d pol ab paid;first|grind -ring(liaSteps:=4000)|omega
theorem i_ {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=2):
 826267*(a%2)<=473926*(8*a+20*ρ-8*τ)+442326*H-233734*a+395378*y-295808*τ+789439*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have pl:=f.r jl
 have weak:-1<=φ:=by clear*-pl;first|grind -ring(liaSteps:=4000)|omega
 by_cases zero:τ=0
 · subst τ
   have az:=f.az (by first|grind -ring(liaSteps:=4000)|omega)
   have sz:=f.sz (by first|grind -ring(liaSteps:=4000)|omega)
   have ak:8*a+20*ρ=0->a=0:=by intro de;apply (s.extra rfl).2.2.1 _ rfl;first|grind -ring(liaSteps:=4000)|omega
   by_cases small:8*a+20*ρ=0
   · have:=ak small
     clear*-pl tt small this mh yl yh az sz;first|grind -ring(liaSteps:=4000)|omega
   have large:4<=8*a+20*ρ:=by clear*-d small;first|grind -ring(liaSteps:=4000)|omega
   by_cases eq:8*a+20*ρ=4
   · have res:a%5=3:=by clear*-eq;first|grind -ring(liaSteps:=4000)|omega
     clear*- ha mh yl yh weak eq pol az sz tt res
     by_cases sm:a=3<;>(first|grind -ring(liaSteps:=4000)|omega)
   have more:8<=8*a+20*ρ:=by clear*-large eq;first|grind -ring(liaSteps:=4000)|omega
   clear*-ha mh yl yh weak more pol tt;first|grind -ring(liaSteps:=4000)|omega
 have az:=f.az (by first|grind -ring(liaSteps:=4000)|omega)
 have sz:=f.sz (by first|grind -ring(liaSteps:=4000)|omega)
 have extra:=s.extra rfl
 have big:8<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 have hy:=yu (by first|grind -ring(liaSteps:=4000)|omega)
 have law:=s.law64 (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega)
 have aj:0<=t:=by clear*-tt ha mh hy;first|grind -ring(liaSteps:=4000)|omega
 have dd:-12<=8*a+20*ρ-8*τ:=by first|grind -ring(liaSteps:=4000)|omega
 have py:0<=y:=by first|grind -ring(liaSteps:=4000)|omega
 have yy:y<=1:=by first|grind -ring(liaSteps:=4000)|omega
 have paid:=a7 (by first|grind -ring(liaSteps:=4000)|omega) ha aj py yy dd (law.two jl)
 simp only [kls] at paid
 have hh:=a8 (by first|grind -ring(liaSteps:=4000)|omega) ha tt (by first|grind -ring(liaSteps:=4000)|omega) py yy dd law (by first|grind -ring(liaSteps:=4000)|omega)
 by_contra! no
 have ab:4*a<=8*a+20*ρ-8*τ+12*y\/2*a<=2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear*-ha tt mh hn mn hy weak no hh big d pol;first|grind -ring(liaSteps:=4000)|omega
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos (by first|grind -ring(liaSteps:=4000)|omega) de).1
   have a9:a%2=0:=by clear*-de hy az;first|grind -ring(liaSteps:=4000)|omega
   have top:τ<=71:=by
    clear*- ha tt mh hn mn hy weak no ab paid hH de big a9
    rcases paid with u|u <;> first|grind -ring(liaSteps:=4000)|omega
   have vals:τ=8\/τ=16\/τ=24\/τ=32\/τ=40\/τ=48\/τ=56\/τ=64:=by clear*-top big dv;first|grind -ring(liaSteps:=4000)|omega
   rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · have am:a<=7:=by clear*-ha tt mh hn mn hy weak no ab paid hH de;first|grind -ring(liaSteps:=4000)|omega
     have res:a%10=8:=by clear*-de az hy;first|grind -ring(liaSteps:=4000)|omega
     clear*-ha am res;first|grind -ring(liaSteps:=4000)|omega
   · have am:a<=2:=by clear*-ha tt mh hn mn hy weak no ab paid hH de;first|grind -ring(liaSteps:=4000)|omega
     have res:a%10=6:=by clear*-de az hy;first|grind -ring(liaSteps:=4000)|omega
     clear*-ha am res;first|grind -ring(liaSteps:=4000)|omega
   · have am:a<=2:=by clear*-ha tt mh hn mn hy weak no ab paid hH de;first|grind -ring(liaSteps:=4000)|omega
     have res:a%10=4:=by clear*-de az hy;first|grind -ring(liaSteps:=4000)|omega
     clear*-ha am res;first|grind -ring(liaSteps:=4000)|omega
   · have am:a<=2:=by clear*-ha tt mh hn mn hy weak no ab paid hH de;first|grind -ring(liaSteps:=4000)|omega
     have res:a%10=2:=by clear*-de az hy;first|grind -ring(liaSteps:=4000)|omega
     have span:a=2:=by clear*-am ha res;first|grind -ring(liaSteps:=4000)|omega
     clear*- span ha tt mh hn mn hy weak no ab paid hH de sz pl
     rcases span with rfl;first|grind -ring(liaSteps:=4000)|omega
   · have am:a<=2:=by clear*-ha tt mh hn mn hy weak no ab paid hH de;first|grind -ring(liaSteps:=4000)|omega
     have res:a%10=0:=by clear*-de az hy;first|grind -ring(liaSteps:=4000)|omega
     have span:a=0:=by clear*-am ha res;first|grind -ring(liaSteps:=4000)|omega
     clear*- span ha tt mh hn mn hy weak no ab paid hH de sz pl
     rcases span with rfl;first|grind -ring(liaSteps:=4000)|omega
   · have am:a<=1:=by clear*-ha tt mh hn mn hy weak no ab paid hH de;first|grind -ring(liaSteps:=4000)|omega
     have res:a%10=8:=by clear*-de az hy;first|grind -ring(liaSteps:=4000)|omega
     clear*-ha am res;first|grind -ring(liaSteps:=4000)|omega
   · have am:a<=5:=by clear*-ha tt mh hn mn hy weak no ab paid hH de;first|grind -ring(liaSteps:=4000)|omega
     have res:a%10=6:=by clear*-de az hy;first|grind -ring(liaSteps:=4000)|omega
     clear*-ha am res;first|grind -ring(liaSteps:=4000)|omega
   · have am:a<=0:=by clear*-ha tt mh hn mn hy weak no ab paid hH de;first|grind -ring(liaSteps:=4000)|omega
     have res:a%10=4:=by clear*-de az hy;first|grind -ring(liaSteps:=4000)|omega
     clear*-ha am res;first|grind -ring(liaSteps:=4000)|omega
 have ai: 4<=8*a+20*ρ-8*τ:=by clear*-d de;first|grind -ring(liaSteps:=4000)|omega
 clear*- ha tt mh hn mn hy weak no big ai pol ab paid az sz dv
 by_cases odd74:a%2=0 <;> first|grind -ring (liaSteps:=30000)|omega
theorem j3 {h:ℤ} {l:ℕ} (level:8∣h) (jl:l=2):
 i8 ⟨473926,442326,-233734,395378,-295808,0,789439⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 have dw:=dvd_trans level dv
 interval_cases k
 ·have c:=iW row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
 ·have c:=iX row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
 ·have c:=iY row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
 ·have c:=iZ row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
 ·have c:=i_ row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
theorem klV {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),i8 p r h l→
  r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:8∣h) (jl:l=2):
 Rate.paid tall 4087036 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (j3 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaLocal64u2x8hi
section UnitBetaLocal64high8L34
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
theorem j5 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:3<=l/\l<=4):
 826267*(a%2)<=490891*(8*a+20*ρ-8*τ)+133002*H-60130*a+426902*y-209941*τ+351558*max 0 (τ-8)+7203538+142488*i+909501*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have az:=f.az (by first|grind -ring(liaSteps:=4000)|omega)
 have sz:=f.sz (by first|grind -ring(liaSteps:=4000)|omega)
 have rz:=f.rz (by first|grind -ring(liaSteps:=4000)|omega)
 have a9:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;first|grind -ring(liaSteps:=4000)|omega
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   clear*-ha tt hn mn mh d pol a9 az sz;first|grind -ring(liaSteps:=4000)|omega
 have big:8<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 rw[max_eq_right (by first|grind -ring(liaSteps:=4000)|omega:0<=τ-8)]
 rw[ite_eq_left (by first|grind -ring(liaSteps:=4000)|omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · first|grind -ring(liaSteps:=4000)|omega
 by_cases de:8*a+20*ρ-8*τ= -12
 · have steps:=s.law64 (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega)
   have stop:2<=a->3<=t->t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy mh pol;first|grind -ring(liaSteps:=4000)|omega)
      (by clear*-de aa hy;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de hy;first|grind -ring(liaSteps:=4000)|omega) _ th n
    unfold ufA
    clear*-de aa th big hy;first|grind -ring(liaSteps:=4000)|omega
   clear*- ha hn mn tt mh de a9 az sz dv big hy pol stop
   by_contra! no
   have top:τ<=15:=by clear*-ha hn mn mh de big hy pol no;first|grind -ring(liaSteps:=4000)|omega
   have branches:τ=8:=by clear*-big dv top;first|grind -ring(liaSteps:=4000)|omega
   rcases branches with rfl;first|grind -ring(liaSteps:=4000)|omega
 have ai:-8<=8*a+20*ρ-8*τ:=by clear*-de d;first|grind -ring(liaSteps:=4000)|omega
 clear*-ha hn mn mh ai big hy pol;first|grind -ring(liaSteps:=4000)|omega
theorem j6 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:3<=l/\l<=4):
 826267*(a%2)<=490891*(8*a+20*ρ-8*τ)+133002*H-60130*a+426902*y-209941*τ+351558*max 0 (τ-8)+3563967+142488*i+909501*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have az:=f.az (by first|grind -ring(liaSteps:=4000)|omega)
 have sz:=f.sz (by first|grind -ring(liaSteps:=4000)|omega)
 have rz:=f.rz (by first|grind -ring(liaSteps:=4000)|omega)
 have ai:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;first|grind -ring(liaSteps:=4000)|omega
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have ex:8*a+20*ρ-8*0≠ -8:=by intro hh;have:=(pos hh).1;first|grind -ring(liaSteps:=4000)|omega
   have a9:8*a+20*ρ-8*0= -4->a=7->5<=H:=fun eq=> (first eq).1 rfl
   clear*-ha tt hn mn mh d pol ai az sz ex a9;first|grind -ring(liaSteps:=4000)|omega
 have big:8<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 rw[max_eq_right (by first|grind -ring(liaSteps:=4000)|omega:0<=τ-8)]
 rw[ite_eq_left (by first|grind -ring(liaSteps:=4000)|omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · first|grind -ring(liaSteps:=4000)|omega
 by_cases de:8*a+20*ρ-8*τ= -8
 · have hH:=(pos de).2
   have pay:2<=a->1<=i:=fun aa=>s.one rfl aa (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega)
   have steps:=s.law64 (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega)
   have stop:2<=a->3<=t->t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy mh pol;first|grind -ring(liaSteps:=4000)|omega)
      (by clear*-de aa hy;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de hy;first|grind -ring(liaSteps:=4000)|omega) _ th n
    unfold ufA
    clear*-de aa th big hy;first|grind -ring(liaSteps:=4000)|omega
   have cp:2<=a->4*(ufA a ρ τ y t-1-t)<=4:=by
    intro aa
    have b:=steps.cap (by first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy mh pol;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa hy;first|grind -ring(liaSteps:=4000)|omega)
    rw[de,hy] at b
    rw[hy];clear*-b;first|grind -ring(liaSteps:=4000)|omega
   have tip:2<=a->3*a<=2*t+4:=by
    intro aa
    have b:=cp aa
    unfold ufA at b
    have st:=stop aa (by clear*-aa hH tt hy;first|grind -ring(liaSteps:=4000)|omega)
    clear*-de aa b big hy st tt hH;first|grind -ring(liaSteps:=4000)|omega
   have hard:=s.hard (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega) (Or.inl ⟨rfl,de⟩)
   have odd:=hard.odd (by first|grind -ring(liaSteps:=4000)|omega)
   simp only [kls] at odd
   clear*- ha hn mn tt mh de ai az sz dv big hy hH stop tip odd pay
   by_contra! no
   have top:τ<=31:=by clear*-ha hn mn mh de big hy hH no;first|grind -ring(liaSteps:=4000)|omega
   have branches:τ=8\/τ=16\/τ=24:=by clear*-big dv top;first|grind -ring(liaSteps:=4000)|omega
   rcases branches with rfl|rfl|rfl <;> first|grind -ring(liaSteps:=4000)|omega
 have ak:-4<=8*a+20*ρ-8*τ:=by clear*-de d;first|grind -ring(liaSteps:=4000)|omega
 by_cases de:8*a+20*ρ-8*τ= -4
 · have bad:=s.fresh1 rfl
   clear*- ha hn mn tt mh de ai az sz dv big hy pol bad
   by_contra! no
   have top:τ<=15:=by clear*-ha hn mn mh de big hy pol no;first|grind -ring(liaSteps:=4000)|omega
   have branches:τ=8:=by clear*-big dv top;first|grind -ring(liaSteps:=4000)|omega
   rcases branches with rfl;first|grind -ring(liaSteps:=4000)|omega
 have aj:0<=8*a+20*ρ-8*τ:=by clear*-de ak;first|grind -ring(liaSteps:=4000)|omega
 clear*-ha hn mn mh aj big hy pol;first|grind -ring(liaSteps:=4000)|omega
theorem j7 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:3<=l/\l<=4):
 826267*(a%2)+(if 1<=a then 73212 else 0)<=490891*(8*a+20*ρ-8*τ)+133002*H-60130*a+426902*y-209941*τ+351558*max 0 (τ-8)+142488*i+909501*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have az:=f.az (by first|grind -ring(liaSteps:=4000)|omega)
 have sz:=f.sz (by first|grind -ring(liaSteps:=4000)|omega)
 have rz:=f.rz (by first|grind -ring(liaSteps:=4000)|omega)
 have a9:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;first|grind -ring(liaSteps:=4000)|omega
 obtain ⟨d,pol,pos,mi,tr,n4⟩:=s.d rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have z0:8*a+20*ρ-8*0=0->a=0:=fun e=>(pos e).2 rfl
   clear*-ha tt hn mn mh d pol a9 az sz z0;first|grind -ring(liaSteps:=4000)|omega
 have big:8<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 rw[max_eq_right (by first|grind -ring(liaSteps:=4000)|omega:0<=τ-8)]
 rw[ite_eq_left (by first|grind -ring(liaSteps:=4000)|omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · first|grind -ring(liaSteps:=4000)|omega
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos de).1 (by first|grind -ring(liaSteps:=4000)|omega)
   have pay:1<=a->1<=i:=fun aa=>s.two rfl aa (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega)
   have hard:=s.hard (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega) (Or.inr ⟨rfl,de⟩)
   have plus:=hard.plus (by first|grind -ring(liaSteps:=4000)|omega)
   have odd:=hard.odd (by first|grind -ring(liaSteps:=4000)|omega)
   simp only [kls] at plus odd
   clear*- ha hn mn tt mh de a9 az sz dv big hy hH odd plus pay
   by_contra! no
   have top:τ<=23:=by clear*-ha hn mn mh de big hy hH no;first|grind -ring(liaSteps:=4000)|omega
   have branches:τ=8\/τ=16:=by clear*-big dv top;first|grind -ring(liaSteps:=4000)|omega
   rcases branches with rfl|rfl <;> first|grind -ring(liaSteps:=4000)|omega
 have aj:4<=8*a+20*ρ-8*τ:=by clear*-de d;first|grind -ring(liaSteps:=4000)|omega
 by_cases de:8*a+20*ρ-8*τ= 4
 · clear*- ha hn mn tt mh de a9 az sz dv big hy pol
   by_contra! no
   have top:τ<=15:=by clear*-ha hn mn mh de big hy pol no;first|grind -ring(liaSteps:=4000)|omega
   have branches:τ=8:=by clear*-big dv top;first|grind -ring(liaSteps:=4000)|omega
   rcases branches with rfl;first|grind -ring(liaSteps:=4000)|omega
 have ai:8<=8*a+20*ρ-8*τ:=by clear*-de aj;first|grind -ring(liaSteps:=4000)|omega
 clear*-ha hn mn mh ai big hy pol;first|grind -ring(liaSteps:=4000)|omega
theorem j8 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:3<=l/\l<=4):
 826267*(a%2)<=490891*(8*a+20*ρ-8*τ)+133002*H-60130*a+426902*y-209941*τ+351558*max 0 (τ-8)-3925743:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have az:=f.az (by first|grind -ring(liaSteps:=4000)|omega)
 have sz:=f.sz (by first|grind -ring(liaSteps:=4000)|omega)
 have rz:=f.rz (by first|grind -ring(liaSteps:=4000)|omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;first|grind -ring(liaSteps:=4000)|omega
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 clear*-ha ht tt mh d sim hy;first|grind -ring(liaSteps:=4000)|omega
theorem j9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:3<=l/\l<=4):
 826267*(a%2)<=490891*(8*a+20*ρ-8*τ)+133002*H-60130*a+426902*y-209941*τ+351558*max 0 (τ-8):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have az:=f.az (by first|grind -ring(liaSteps:=4000)|omega)
 have sz:=f.sz (by first|grind -ring(liaSteps:=4000)|omega)
 have rz:=f.rz (by first|grind -ring(liaSteps:=4000)|omega)
 have a9:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;first|grind -ring(liaSteps:=4000)|omega
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,ai,aj,ak,_⟩:=s.extra rfl
 by_cases zero:τ=0
 · subst τ
   have z0:8*a+20*ρ-8*0=0->a=0:=fun e=>ai e rfl
   clear*-ha tt mh yl yh d pol z0 do0 az sz a9;first|grind -ring(liaSteps:=4000)|omega
 have big:8<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 rw[max_eq_right (by first|grind -ring(liaSteps:=4000)|omega:0<=τ-8)]
 have hy:=yu (by first|grind -ring(liaSteps:=4000)|omega)
 by_cases de:8*a+20*ρ-8*τ= 0
 · obtain ⟨hH,ho⟩:=pos (by first|grind -ring(liaSteps:=4000)|omega) de
   have ex:3<=a->a≠H:=fun aa eq=>aj de eq (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega) aa
   have ex2:τ=32->a=2->a≠H:=fun et aa eq=>ak de eq (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega) et aa
   have steps:=s.law64 (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega)
   have stop:2<=a->3<=t->t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy mh pol;first|grind -ring(liaSteps:=4000)|omega)
      (by clear*-de aa hy;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de hy;first|grind -ring(liaSteps:=4000)|omega) _ th n
    unfold ufA
    clear*-de aa th big hy;first|grind -ring(liaSteps:=4000)|omega
   clear*- ha hn mn tt mh de a9 az sz dv big hy hH stop ex ex2
   by_contra! no
   have top:τ<=31:=by clear*-ha hn mn mh de big hy hH no;first|grind -ring(liaSteps:=4000)|omega
   have branches:τ=8\/τ=16\/τ=24:=by clear*-big dv top;first|grind -ring(liaSteps:=4000)|omega
   rcases branches with rfl|rfl|rfl <;> first|grind -ring(liaSteps:=4000)|omega
 have ao:4<=8*a+20*ρ-8*τ:=by clear*-de d;first|grind -ring(liaSteps:=4000)|omega
 by_cases de:8*a+20*ρ-8*τ= 4
 · have steps:=s.law64 (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega)
   have stop:2<=a->3<=t->t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy mh pol;first|grind -ring(liaSteps:=4000)|omega)
      (by clear*-de aa hy;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de hy;first|grind -ring(liaSteps:=4000)|omega) _ th n
    unfold ufA
    clear*-de aa th big hy;first|grind -ring(liaSteps:=4000)|omega
   clear*- ha hn mn tt mh de a9 az sz dv big hy pol stop
   by_contra! no
   have top:τ<=15:=by clear*-ha hn mn mh de big hy pol no;first|grind -ring(liaSteps:=4000)|omega
   have branches:τ=8:=by clear*-big dv top;first|grind -ring(liaSteps:=4000)|omega
   rcases branches with rfl;first|grind -ring(liaSteps:=4000)|omega
 have al:8<=8*a+20*ρ-8*τ:=by clear*-de ao;first|grind -ring(liaSteps:=4000)|omega
 clear*-ha hn mn mh al big hy pol;first|grind -ring(liaSteps:=4000)|omega
theorem ja {h:ℤ} {l:ℕ} (level:h=8) (jl:3<=l/\l<=4):
 i8 ⟨490891,133002,-60130,426902,-209941,351558,0⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 subst h;have dw:=dv
 interval_cases k
 ·have c:=j5 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
 ·have c:=j6 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
 ·have c:=j7 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
 ·have c:=j8 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
 ·have c:=j9 row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
theorem km3 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),i8 p r h l→
  r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=8) (jl:3<=l/\l<=4):
 Rate.paid tall 4087036 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (ja level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaLocal64high8L34
section UnitBetaLocal64high16L34
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
theorem jc {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3<=l/\l<=4):
 826267*(a%2)<=493122*(8*a+20*ρ-8*τ)+204424*H-149400*a+416139*y-142056*τ+217464*max 0 (τ-16)+7203538+142488*i+909501*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have az:=f.az (by first|grind -ring(liaSteps:=4000)|omega)
 have sz:=f.sz (by first|grind -ring(liaSteps:=4000)|omega)
 have rz:=f.rz (by first|grind -ring(liaSteps:=4000)|omega)
 have a9:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;first|grind -ring(liaSteps:=4000)|omega
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   clear*-ha tt hn mn mh d pol a9 az sz;first|grind -ring(liaSteps:=4000)|omega
 have big:16<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 rw[max_eq_right (by first|grind -ring(liaSteps:=4000)|omega:0<=τ-16)]
 rw[ite_eq_left (by first|grind -ring(liaSteps:=4000)|omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · first|grind -ring(liaSteps:=4000)|omega
 by_cases de:8*a+20*ρ-8*τ= -12
 · have steps:=s.law64 (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega)
   have stop:2<=a->3<=t->t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy mh pol;first|grind -ring(liaSteps:=4000)|omega)
      (by clear*-de aa hy;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de hy;first|grind -ring(liaSteps:=4000)|omega) _ th n
    unfold ufA
    clear*-de aa th big hy;first|grind -ring(liaSteps:=4000)|omega
   clear*- ha hn mn tt mh de a9 az sz dv big hy pol stop
   by_contra! no
   have top:τ<=47:=by clear*-ha hn mn mh de big hy pol no;first|grind -ring(liaSteps:=4000)|omega
   have branches:τ=16\/τ=32:=by clear*-big dv top;first|grind -ring(liaSteps:=4000)|omega
   rcases branches with rfl|rfl <;> first|grind -ring(liaSteps:=4000)|omega
 have ai:-8<=8*a+20*ρ-8*τ:=by clear*-de d;first|grind -ring(liaSteps:=4000)|omega
 clear*-ha hn mn mh ai big hy pol;first|grind -ring(liaSteps:=4000)|omega
theorem je {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3<=l/\l<=4):
 826267*(a%2)<=493122*(8*a+20*ρ-8*τ)+204424*H-149400*a+416139*y-142056*τ+217464*max 0 (τ-16)+3563967+142488*i+909501*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have az:=f.az (by first|grind -ring(liaSteps:=4000)|omega)
 have sz:=f.sz (by first|grind -ring(liaSteps:=4000)|omega)
 have rz:=f.rz (by first|grind -ring(liaSteps:=4000)|omega)
 have ai:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;first|grind -ring(liaSteps:=4000)|omega
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have ex:8*a+20*ρ-8*0≠ -8:=by intro hh;have:=(pos hh).1;first|grind -ring(liaSteps:=4000)|omega
   have a9:8*a+20*ρ-8*0= -4->a=7->5<=H:=fun eq=> (first eq).1 rfl
   clear*-ha tt hn mn mh d pol ai az sz ex a9;first|grind -ring(liaSteps:=4000)|omega
 have big:16<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 rw[max_eq_right (by first|grind -ring(liaSteps:=4000)|omega:0<=τ-16)]
 rw[ite_eq_left (by first|grind -ring(liaSteps:=4000)|omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · first|grind -ring(liaSteps:=4000)|omega
 by_cases de:8*a+20*ρ-8*τ= -8
 · have hH:=(pos de).2
   have pay:2<=a->1<=i:=fun aa=>s.one rfl aa (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega)
   have steps:=s.law64 (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega)
   have stop:2<=a->3<=t->t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy mh pol;first|grind -ring(liaSteps:=4000)|omega)
      (by clear*-de aa hy;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de hy;first|grind -ring(liaSteps:=4000)|omega) _ th n
    unfold ufA
    clear*-de aa th big hy;first|grind -ring(liaSteps:=4000)|omega
   have cp:2<=a->4*(ufA a ρ τ y t-1-t)<=4:=by
    intro aa
    have b:=steps.cap (by first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy mh pol;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa hy;first|grind -ring(liaSteps:=4000)|omega)
    rw[de,hy] at b
    rw[hy];clear*-b;first|grind -ring(liaSteps:=4000)|omega
   have tip:2<=a->3*a<=2*t+4:=by
    intro aa
    have b:=cp aa
    unfold ufA at b
    have st:=stop aa (by clear*-aa hH tt hy;first|grind -ring(liaSteps:=4000)|omega)
    clear*-de aa b big hy st tt hH;first|grind -ring(liaSteps:=4000)|omega
   have hard:=s.hard (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega) (Or.inl ⟨rfl,de⟩)
   have odd:=hard.odd (by first|grind -ring(liaSteps:=4000)|omega)
   simp only [kls] at odd
   have small:2*a<=τ:=by clear*-de ha hH big tt hy stop;first|grind -ring(liaSteps:=4000)|omega
   have residue:(τ-a-1)%10=0:=by clear*-de az hy dv;first|grind -ring(liaSteps:=4000)|omega
   clear*- ha hn mn tt mh de ai az sz dv big hy hH stop tip odd pay small residue
   by_contra! no
   have top:τ<=63:=by clear*-ha hn mn mh de big hy hH no;first|grind -ring(liaSteps:=4000)|omega
   have branches:τ=16\/τ=32\/τ=48:=by clear*-big dv top;first|grind -ring(liaSteps:=4000)|omega
   rcases branches with rfl|rfl|rfl
   · first|grind -ring(liaSteps:=4000)|omega
   · have av:a=1\/a=11:=by clear*-ha small residue;first|grind -ring(liaSteps:=4000)|omega
     rcases av with rfl|rfl <;> first|grind -ring(liaSteps:=4000)|omega
   · first|grind -ring(liaSteps:=4000)|omega
 have ak:-4<=8*a+20*ρ-8*τ:=by clear*-de d;first|grind -ring(liaSteps:=4000)|omega
 by_cases de:8*a+20*ρ-8*τ= -4
 · have bad:=s.fresh1 rfl
   have pay:=s.one rfl
   clear*- ha hn mn tt mh de ai az sz dv big hy pol bad pay
   by_contra! no
   have top:τ<=47:=by clear*-ha hn mn mh de big hy pol no;first|grind -ring(liaSteps:=4000)|omega
   have branches:τ=16\/τ=32:=by clear*-big dv top;first|grind -ring(liaSteps:=4000)|omega
   rcases branches with rfl|rfl <;> first|grind -ring(liaSteps:=4000)|omega
 have aj:0<=8*a+20*ρ-8*τ:=by clear*-de ak;first|grind -ring(liaSteps:=4000)|omega
 clear*-ha hn mn mh aj big hy pol;first|grind -ring(liaSteps:=4000)|omega
theorem jg {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3<=l/\l<=4):
 826267*(a%2)+(if 1<=a then 73212 else 0)<=493122*(8*a+20*ρ-8*τ)+204424*H-149400*a+416139*y-142056*τ+217464*max 0 (τ-16)+142488*i+909501*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have az:=f.az (by first|grind -ring(liaSteps:=4000)|omega)
 have sz:=f.sz (by first|grind -ring(liaSteps:=4000)|omega)
 have rz:=f.rz (by first|grind -ring(liaSteps:=4000)|omega)
 have a9:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;first|grind -ring(liaSteps:=4000)|omega
 obtain ⟨d,pol,pos,mi,tr,n4⟩:=s.d rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have z0:8*a+20*ρ-8*0=0->a=0:=fun e=>(pos e).2 rfl
   clear*-ha tt hn mn mh d pol a9 az sz z0;first|grind -ring(liaSteps:=4000)|omega
 have big:16<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 rw[max_eq_right (by first|grind -ring(liaSteps:=4000)|omega:0<=τ-16)]
 rw[ite_eq_left (by first|grind -ring(liaSteps:=4000)|omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · first|grind -ring(liaSteps:=4000)|omega
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos de).1 (by first|grind -ring(liaSteps:=4000)|omega)
   have pay:1<=a->1<=i:=fun aa=>s.two rfl aa (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega)
   have hard:=s.hard (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega) (Or.inr ⟨rfl,de⟩)
   have plus:=hard.plus (by first|grind -ring(liaSteps:=4000)|omega)
   have odd:=hard.odd (by first|grind -ring(liaSteps:=4000)|omega)
   simp only [kls] at plus odd
   have small:2*a<=τ:=by clear*-de ha hH big tt hy plus;first|grind -ring(liaSteps:=4000)|omega
   have residue:(τ-a-5)%10=0:=by clear*-de az hy dv;first|grind -ring(liaSteps:=4000)|omega
   clear*- ha hn mn tt mh de a9 az sz dv big hy hH odd plus pay small residue
   by_contra! no
   have top:τ<=63:=by clear*-ha hn mn mh de big hy hH no;first|grind -ring(liaSteps:=4000)|omega
   have branches:τ=16\/τ=32\/τ=48:=by clear*-big dv top;first|grind -ring(liaSteps:=4000)|omega
   rcases branches with rfl|rfl|rfl <;> first|grind -ring(liaSteps:=4000)|omega
 have aj:4<=8*a+20*ρ-8*τ:=by clear*-de d;first|grind -ring(liaSteps:=4000)|omega
 by_cases de:8*a+20*ρ-8*τ= 4
 · clear*- ha hn mn tt mh de a9 az sz dv big hy pol
   by_contra! no
   have top:τ<=31:=by clear*-ha hn mn mh de big hy pol no;first|grind -ring(liaSteps:=4000)|omega
   have branches:τ=16:=by clear*-big dv top;first|grind -ring(liaSteps:=4000)|omega
   rcases branches with rfl;first|grind -ring(liaSteps:=4000)|omega
 have ai:8<=8*a+20*ρ-8*τ:=by clear*-de aj;first|grind -ring(liaSteps:=4000)|omega
 clear*-ha hn mn mh ai big hy pol;first|grind -ring(liaSteps:=4000)|omega
theorem ji {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3<=l/\l<=4):
 826267*(a%2)<=493122*(8*a+20*ρ-8*τ)+204424*H-149400*a+416139*y-142056*τ+217464*max 0 (τ-16)-3925743:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have az:=f.az (by first|grind -ring(liaSteps:=4000)|omega)
 have sz:=f.sz (by first|grind -ring(liaSteps:=4000)|omega)
 have rz:=f.rz (by first|grind -ring(liaSteps:=4000)|omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;first|grind -ring(liaSteps:=4000)|omega
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 clear*-ha ht tt mh d sim hy;first|grind -ring(liaSteps:=4000)|omega
theorem jk {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3<=l/\l<=4):
 826267*(a%2)<=493122*(8*a+20*ρ-8*τ)+204424*H-149400*a+416139*y-142056*τ+217464*max 0 (τ-16):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by first|grind -ring(liaSteps:=4000)|omega)
 have az:=f.az (by first|grind -ring(liaSteps:=4000)|omega)
 have sz:=f.sz (by first|grind -ring(liaSteps:=4000)|omega)
 have rz:=f.rz (by first|grind -ring(liaSteps:=4000)|omega)
 have a9:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;first|grind -ring(liaSteps:=4000)|omega
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,aj,ak,al,_⟩:=s.extra rfl
 by_cases zero:τ=0
 · subst τ
   have z0:8*a+20*ρ-8*0=0->a=0:=fun e=>aj e rfl
   clear*-ha tt mh yl yh d pol z0 do0 az sz a9;first|grind -ring(liaSteps:=4000)|omega
 have big:16<=τ:=by clear*-dv ht zero;first|grind -ring(liaSteps:=4000)|omega
 rw[max_eq_right (by first|grind -ring(liaSteps:=4000)|omega:0<=τ-16)]
 have hy:=yu (by first|grind -ring(liaSteps:=4000)|omega)
 by_cases de:8*a+20*ρ-8*τ= 0
 · obtain ⟨hH,ho⟩:=pos (by first|grind -ring(liaSteps:=4000)|omega) de
   have ex:3<=a->a≠H:=fun aa eq=>ak de eq (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega) aa
   have ex2:τ=32->a=2->a≠H:=fun et aa eq=>al de eq (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega) et aa
   have steps:=s.law64 (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega)
   have stop:2<=a->3<=t->t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy mh pol;first|grind -ring(liaSteps:=4000)|omega)
      (by clear*-de aa hy;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de hy;first|grind -ring(liaSteps:=4000)|omega) _ th n
    unfold ufA
    clear*-de aa th big hy;first|grind -ring(liaSteps:=4000)|omega
   clear*- ha hn mn tt mh de a9 az sz dv big hy hH stop ex ex2
   by_contra! no
   have top:τ<=63:=by clear*-ha hn mn mh de big hy hH no;first|grind -ring(liaSteps:=4000)|omega
   have branches:τ=16\/τ=32\/τ=48:=by clear*-big dv top;first|grind -ring(liaSteps:=4000)|omega
   rcases branches with rfl|rfl|rfl <;> first|grind -ring(liaSteps:=4000)|omega
 have ap:4<=8*a+20*ρ-8*τ:=by clear*-de d;first|grind -ring(liaSteps:=4000)|omega
 by_cases de:8*a+20*ρ-8*τ= 4
 · have steps:=s.law64 (by first|grind -ring(liaSteps:=4000)|omega) (by first|grind -ring(liaSteps:=4000)|omega)
   have stop:2<=a->3<=t->t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de aa big hy mh pol;first|grind -ring(liaSteps:=4000)|omega)
      (by clear*-de aa hy;first|grind -ring(liaSteps:=4000)|omega) (by clear*-de hy;first|grind -ring(liaSteps:=4000)|omega) _ th n
    unfold ufA
    clear*-de aa th big hy;first|grind -ring(liaSteps:=4000)|omega
   clear*- ha hn mn tt mh de a9 az sz dv big hy pol stop
   by_contra! no
   have top:τ<=47:=by clear*-ha hn mn mh de big hy pol no;first|grind -ring(liaSteps:=4000)|omega
   have branches:τ=16\/τ=32:=by clear*-big dv top;first|grind -ring(liaSteps:=4000)|omega
   rcases branches with rfl|rfl <;> first|grind -ring(liaSteps:=4000)|omega
 have ao:8<=8*a+20*ρ-8*τ:=by clear*-de ap;first|grind -ring(liaSteps:=4000)|omega
 by_cases de:8*a+20*ρ-8*τ= 8
 · clear*- ha hn mn tt mh de a9 az sz dv big hy pol
   by_contra! no
   have top:τ<=31:=by clear*-ha hn mn mh de big hy pol no;first|grind -ring(liaSteps:=4000)|omega
   have branches:τ=16:=by clear*-big dv top;first|grind -ring(liaSteps:=4000)|omega
   rcases branches with rfl;first|grind -ring(liaSteps:=4000)|omega
 have ai:12<=8*a+20*ρ-8*τ:=by clear*-de ao;first|grind -ring(liaSteps:=4000)|omega
 clear*-ha hn mn mh ai big hy pol;first|grind -ring(liaSteps:=4000)|omega
theorem jm {h:ℤ} {l:ℕ} (level:h=16) (jl:3<=l/\l<=4):
 i8 ⟨493122,204424,-149400,416139,-142056,217464,0⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 subst h;have dw:=dv
 interval_cases k
 ·have c:=jc row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
 ·have c:=je row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
 ·have c:=jg row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
 ·have c:=ji row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
 ·have c:=jk row dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];first|grind -ring(liaSteps:=4000)|omega
theorem km4 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),i8 p r h l→
  r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=16) (jl:3<=l/\l<=4):
 Rate.paid tall 4087036 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (jm level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaLocal64high16L34
