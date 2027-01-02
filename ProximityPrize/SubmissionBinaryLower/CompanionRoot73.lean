import ProximityPrize.SubmissionBinaryLower.CompanionRoot67
import ProximityPrize.SubmissionBinaryLower.CompanionNrRoot67
set_option Elab.async false
set_option linter.all false
section ProofsCompanionRoot73
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open O5
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => jO
attribute [local irreducible] jF

/-- At even orders a derivative cannot drop the order. Summing over the
algebraic closure forces the derivative to vanish. -/
private lemma ejH (u:G) (c:u≠0) (e:∀x:L,ord x u%2=0):
    ∃ h:G,u=h^2:=by
 apply(uh9 u).mp
 by_contra b
 let m:=∂ u/u
 have f:m≠0:=div_ne_zero b c
 have d:deg m<0:=by
  unfold m
  rw[ufz b c]
  have l:=ujh _ b
  omega
 let s:Finset L:=(ratModel m).num.roots.toFinset∪(ratModel m).denom.roots.toFinset
 have a:0≤∑ x∈s,ord x m:=by
  apply Finset.sum_nonneg
  intro x _
  unfold m
  rw[Xq x b c]
  have l:=ugV x c b
  rw[e x] at l
  omega
 rw[ujp _ _ Finset.subset_union_left Finset.subset_union_right] at a
 exact(not_lt.mpr a) d

private lemma fvw {R T ν h:G} {b:ℤ}
  (m:T≠0) (p:R/T=h^4)
  (s:4*deg T≤b-2097152)
  (q:R+ν*T=0\/4*deg (R+ν*T)≤b-2097152)
  (j:∃ a:G,deg (ν+a^8)<8) (f:∂ h≠0):
  4*deg ((∂ h)^4)≤b-2097152-4*deg T:=by
 obtain⟨a,r⟩:=j
 let v:=h+a^2
 have g:∂ v=∂ h:=by unfold v;rw[ufR,uhJ,add_zero]
 have o:v≠0:=by
  intro z;apply f;rw[←g,z]
  exact(uh9 _).mpr ⟨0,by simp⟩
 have e:deg (v^4)≤max 7 ((b-2097152-4*deg T)/4):=by
  have d:v^4=(R/T+ν)+(ν+a^8):=by
   unfold v
   rw[show (h+a^2)^4=h^4+(a^2)^4 from add_pow_char_pow _ _ 2 2,
    ←pow_mul,p,add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have k:=pow_ne_zero 4 o
  rw[d] at k ⊢
  refine aIF ?_ (fun _=>le_max_of_le_left (by omega)) k
  rw[show R/T+ν=(R+ν*T)/T by rw[add_div,mul_div_cancel_right₀ _ m]]
  intro n
  have l:R+ν*T≠0:=by intro y;apply n;rw[y,zero_div]
  rw[ufz l m]
  have z:=q.resolve_left l
  omega
 have c:=ujh v (g ▸ f)
 rw[g] at c
 rw[El o] at e
 rw[El f]
 omega

private lemma fvv {R T ν h:G} {b:ℤ}
  (m:T≠0) (p:R/T=h^2)
  (s:4*deg T≤b-2097152)
  (q:R+ν*T=0\/4*deg (R+ν*T)≤b-2097152)
  (j:∃ a:G,deg (ν+a^4)<4) (f:∂ h≠0):
  4*deg ((∂ h)^2)≤b-2097152-4*deg T:=by
 obtain⟨a,r⟩:=j
 let v:=h+a^2
 have g:∂ v=∂ h:=by unfold v;rw[ufR,uhJ,add_zero]
 have o:v≠0:=by
  intro z;apply f;rw[←g,z]
  exact(uh9 _).mpr ⟨0,by simp⟩
 have e:deg (v^2)≤max 3 ((b-2097152-4*deg T)/4):=by
  have d:v^2=(R/T+ν)+(ν+a^4):=by
   unfold v
   rw[show (h+a^2)^2=h^2+(a^2)^2 from add_pow_char_pow _ _ 2 1,
    ←pow_mul,p,add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have k:=pow_ne_zero 2 o
  rw[d] at k ⊢
  refine aIF ?_ (fun _=>le_max_of_le_left (by omega)) k
  rw[show R/T+ν=(R+ν*T)/T by rw[add_div,mul_div_cancel_right₀ _ m]]
  intro n
  have l:R+ν*T≠0:=by intro y;apply n;rw[y,zero_div]
  rw[ufz l m]
  have z:=q.resolve_left l
  omega
 have c:=ujh v (g ▸ f)
 rw[g] at c
 rw[El o] at e
 rw[El f]
 omega

private lemma uw7 (u v:K[X]):(u*v).natDegree≤u.natDegree+v.natDegree:=natDegree_mul_le
private lemma u6E (u v:K[X]):(u+v).natDegree≤max u.natDegree v.natDegree:=natDegree_add_le _ _
private lemma ecr {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} (A:CQ s p q R T)
  : ∃ h:G,deg (ext (ji A.nu)+h^16)<16:=by
 obtain⟨l,m,_,a,_,split⟩:=usP 6 (by decide)
 change l.natDegree<64 at a
 change jF=l+m^64 at split
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have g:P.natDegree≤2:=by
  have r:=uw7 (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=u6E (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
  have e:=uw7 ((C A.eta)^2) ((Polynomial.X:K[X])^2)
  simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e
  exact r.trans (h.trans (max_le (by decide) e))
 have b:(A.nu+m^16)^4=l+P:=by
  have h:jF=A.nu^4+P:=A.loc
  rw[show (A.nu+m^16)^4=A.nu^4+(m^16)^4 from add_pow_char_pow _ _ 2 2,←pow_mul]
  rw[split] at h
  linear_combination -h+((m^64)-P)*CharTwo.two_eq_zero (R:=K[X])
 have f:(A.nu+m^16).natDegree<16:=by
  have c:=natDegree_add_le l P
  rw[← b,natDegree_pow] at c
  omega
 refine⟨ext (ji m),?_⟩
 rw[←map_pow,←map_add,←map_pow,←map_add]
 by_cases z:A.nu+m^16=0
 ·rw[z,map_zero,map_zero]
  simp[jO]
 rw[uec jK _ (show ji (A.nu+m^16)≠0 from fun d=>z ((IsFractionRing.injective K[X] E) (by simpa [ji] using d))),spatialDegree_algebraMap]
 exact_mod_cast f
private lemma ect {R T ν h:G} {b:ℤ}
  (m:T≠0) (p:R/T=h^8)
  (s:4*deg T≤b-2097152)
  (q:R+ν*T=0\/4*deg (R+ν*T)≤b-2097152)
  (j:∃ a:G,deg (ν+a^16)<16) (f:∂ h≠0):
  4*deg ((∂ h)^8)≤b-2097152-4*deg T:=by
 obtain⟨a,r⟩:=j
 let v:=h+a^2
 have g:∂ v=∂ h:=by unfold v;rw[ufR,uhJ,add_zero]
 have o:v≠0:=by
  intro z;apply f;rw[←g,z]
  exact(uh9 _).mpr ⟨0,by simp⟩
 have e:deg (v^8)≤max 15 ((b-2097152-4*deg T)/4):=by
  have d:v^8=(R/T+ν)+(ν+a^16):=by
   unfold v
   rw[show (h+a^2)^8=h^8+(a^2)^8 from add_pow_char_pow _ _ 2 3,
    ←pow_mul,p,add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have k:=pow_ne_zero 8 o
  rw[d] at k ⊢
  refine aIF ?_ (fun _=>le_max_of_le_left (by omega)) k
  rw[show R/T+ν=(R+ν*T)/T by rw[add_div,mul_div_cancel_right₀ _ m]]
  intro n
  have l:R+ν*T≠0:=by intro y;apply n;rw[y,zero_div]
  rw[ufz l m]
  have z:=q.resolve_left l
  omega
 have c:=ujh v (g ▸ f)
 rw[g] at c
 rw[El o] at e
 rw[El f]
 omega


private lemma l6r {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} (A:CQ s p q R T)
  : ∃ h:G,deg (ext (ji A.nu)+h^32)<32:=by
 obtain⟨l,m,_,a,_,split⟩:=usP 7 (by decide)
 change l.natDegree<128 at a
 change jF=l+m^128 at split
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have g:P.natDegree≤2:=by
  have r:=uw7 (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=u6E (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
  have e:=uw7 ((C A.eta)^2) ((Polynomial.X:K[X])^2)
  simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e
  exact r.trans (h.trans (max_le (by decide) e))
 have b:(A.nu+m^32)^4=l+P:=by
  have h:jF=A.nu^4+P:=A.loc
  rw[show (A.nu+m^32)^4=A.nu^4+(m^32)^4 from add_pow_char_pow _ _ 2 2,←pow_mul]
  rw[split] at h
  linear_combination -h+((m^128)-P)*CharTwo.two_eq_zero (R:=K[X])
 have f:(A.nu+m^32).natDegree<32:=by
  have c:=natDegree_add_le l P
  rw[← b,natDegree_pow] at c
  omega
 refine⟨ext (ji m),?_⟩
 rw[←map_pow,←map_add,←map_pow,←map_add]
 by_cases z:A.nu+m^32=0
 ·rw[z,map_zero,map_zero]
  simp[jO]
 rw[uec jK _ (show ji (A.nu+m^32)≠0 from fun d=>z ((IsFractionRing.injective K[X] E) (by simpa [ji] using d))),spatialDegree_algebraMap]
 exact_mod_cast f
private lemma mk5 {R T ν h:G} {b:ℤ}
  (m:T≠0) (p:R/T=h^16)
  (s:4*deg T≤b-2097152)
  (q:R+ν*T=0\/4*deg (R+ν*T)≤b-2097152)
  (j:∃ a:G,deg (ν+a^32)<32) (f:∂ h≠0):
  4*deg ((∂ h)^16)≤b-2097152-4*deg T:=by
 obtain⟨a,r⟩:=j
 let v:=h+a^2
 have g:∂ v=∂ h:=by unfold v;rw[ufR,uhJ,add_zero]
 have o:v≠0:=by
  intro z;apply f;rw[←g,z]
  exact(uh9 _).mpr ⟨0,by simp⟩
 have e:deg (v^16)≤max 31 ((b-2097152-4*deg T)/4):=by
  have d:v^16=(R/T+ν)+(ν+a^32):=by
   unfold v
   rw[show (h+a^2)^16=h^16+(a^2)^16 from add_pow_char_pow _ _ 2 4,
    ←pow_mul,p,add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have k:=pow_ne_zero 16 o
  rw[d] at k ⊢
  refine aIF ?_ (fun _=>le_max_of_le_left (by omega)) k
  rw[show R/T+ν=(R+ν*T)/T by rw[add_div,mul_div_cancel_right₀ _ m]]
  intro n
  have l:R+ν*T≠0:=by intro y;apply n;rw[y,zero_div]
  rw[ufz l m]
  have z:=q.resolve_left l
  omega
 have c:=ujh v (g ▸ f)
 rw[g] at c
 rw[El o] at e
 rw[El f]
 omega


private lemma l6s {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} (A:CQ s p q R T)
  : ∃ h:G,deg (ext (ji A.nu)+h^64)<64:=by
 obtain⟨l,m,_,a,_,split⟩:=usP 8 (by decide)
 change l.natDegree<256 at a
 change jF=l+m^256 at split
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have g:P.natDegree≤2:=by
  have r:=uw7 (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=u6E (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
  have e:=uw7 ((C A.eta)^2) ((Polynomial.X:K[X])^2)
  simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e
  exact r.trans (h.trans (max_le (by decide) e))
 have b:(A.nu+m^64)^4=l+P:=by
  have h:jF=A.nu^4+P:=A.loc
  rw[show (A.nu+m^64)^4=A.nu^4+(m^64)^4 from add_pow_char_pow _ _ 2 2,←pow_mul]
  rw[split] at h
  linear_combination -h+((m^256)-P)*CharTwo.two_eq_zero (R:=K[X])
 have f:(A.nu+m^64).natDegree<64:=by
  have c:=natDegree_add_le l P
  rw[← b,natDegree_pow] at c
  omega
 refine⟨ext (ji m),?_⟩
 rw[←map_pow,←map_add,←map_pow,←map_add]
 by_cases z:A.nu+m^64=0
 ·rw[z,map_zero,map_zero]
  simp[jO]
 rw[uec jK _ (show ji (A.nu+m^64)≠0 from fun d=>z ((IsFractionRing.injective K[X] E) (by simpa [ji] using d))),spatialDegree_algebraMap]
 exact_mod_cast f
private lemma mk6 {R T ν h:G} {b:ℤ}
  (m:T≠0) (p:R/T=h^32)
  (s:4*deg T≤b-2097152)
  (q:R+ν*T=0\/4*deg (R+ν*T)≤b-2097152)
  (j:∃ a:G,deg (ν+a^64)<64) (f:∂ h≠0):
  4*deg ((∂ h)^32)≤b-2097152-4*deg T:=by
 obtain⟨a,r⟩:=j
 let v:=h+a^2
 have g:∂ v=∂ h:=by unfold v;rw[ufR,uhJ,add_zero]
 have o:v≠0:=by
  intro z;apply f;rw[←g,z]
  exact(uh9 _).mpr ⟨0,by simp⟩
 have e:deg (v^32)≤max 63 ((b-2097152-4*deg T)/4):=by
  have d:v^32=(R/T+ν)+(ν+a^64):=by
   unfold v
   rw[show (h+a^2)^32=h^32+(a^2)^32 from add_pow_char_pow _ _ 2 5,
    ←pow_mul,p,add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have k:=pow_ne_zero 32 o
  rw[d] at k ⊢
  refine aIF ?_ (fun _=>le_max_of_le_left (by omega)) k
  rw[show R/T+ν=(R+ν*T)/T by rw[add_div,mul_div_cancel_right₀ _ m]]
  intro n
  have l:R+ν*T≠0:=by intro y;apply n;rw[y,zero_div]
  rw[ufz l m]
  have z:=q.resolve_left l
  omega
 have c:=ujh v (g ▸ f)
 rw[g] at c
 rw[El o] at e
 rw[El f]
 omega


lemma mk8 {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} (A:CQ s p q R T)
  {r:K[X]} {c:Tag} {v w:G} (j:Pass A r c v w)
  (Rn:R≠0) (J:T≠0)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4):
  ∃ (n pure aao deeper top:Bool) (b:G),b≠0 ∧
    4*deg b≤CQ.aea D s-2097152-4*deg T ∧
    (∀ x:L,u2s c n (ord x (ext R)) (ord x (ext T)) (ord x b) ∧
      ((c=.nq\/c=.nr)->uwk n pure aao (ord x (ext R)) (ord x (ext T)) (ord x b))) ∧
    (aao=true → ∀ x:L,if deeper then (ord x (ext R)-ord x (ext T))%32=0 ∧
      (if top then (ord x (ext R)-ord x (ext T))%64=0
       else ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%64≤ord x b)
      else ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%32≤ord x b):=by
 by_cases c0:c=.nq\/c=.nr
 case neg=>
  obtain⟨n,b,nz,bd,wd⟩:=mk7 A j Rn J norm
  exact⟨n,false,false,false,false,b,nz,bd,(fun x=>⟨wd x,fun e=>False.elim (c0 e)⟩),by simp⟩
 have O:ext R≠0:=(_root_.map_ne_zero ext).mpr Rn
 have t:ext T≠0:=(_root_.map_ne_zero ext).mpr J
 obtain⟨td,rd⟩:=A.u2l J norm
 have zero:4*deg (1:G)≤CQ.aea D s-2097152-4*deg T:=by
  have z:deg (1:G)=0:=by simp[jO]
  rw[z];omega
 have wa (x:L):ord x (ext R/ext T)%2=0:=by
  rw[Xq x O t]
  obtain⟨_,_,_,_,_,_,_,_,_,_,wb⟩:=(j.Sp x).atPlace
  have a:=wb.new
  rcases c0 with rfl|rfl <;> exact a.1
 obtain⟨h,eq⟩:=ejH _ (div_ne_zero O t) wa
 have hn:h≠0:=by
  intro z;apply div_ne_zero O t
  rw[eq,z,zero_pow (by decide)]
 have V (x:L):ord x (ext R)-ord x (ext T)=2*ord x h:=by
  rw[←Xq x O t,eq,tI x hn];rfl
 have tl:4*deg (ext T)≤CQ.aea D s-2097152:=by
  rwa [uec jK _ J]
 have rl:ext R+ext (ji A.nu)*ext T=0 ∨
   4*deg (ext R+ext (ji A.nu)*ext T)≤CQ.aea D s-2097152:=by
  rw[←map_mul,←map_add]
  by_cases z:R+ji A.nu*T=0
  ·left;rw[z,map_zero]
  right
  rw[uec jK _ z]
  exact rd.resolve_left z

 by_cases F:∂ h=0
 case neg=>
  have g:=fvv t eq tl rl (dgO A) F
  rw[uec jK _ J] at g
  refine⟨false,false,false,false,false,_,pow_ne_zero 2 F,g,?_,by simp⟩
  intro x
  have N:ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%4≤ord x ((∂ h)^2):=by
   rw[V,tI x F]
   have l:=ugV x hn F
   omega
  exact⟨fun _=>N,fun _=>⟨N,fun z=>False.elim (Bool.false_ne_true z)⟩⟩
 obtain⟨u,sq⟩:=(uh9 h).mp F
 have un:u≠0:=by intro z;apply hn;rw[sq,z,zero_pow (by decide)]
 have S:ext R/ext T=u^4:=by rw[eq,sq,←pow_mul]
 have C (x:L):ord x (ext R)-ord x (ext T)=4*ord x u:=by
  rw[←Xq x O t,S,tI x un];rfl
 by_cases du:∂ u=0
 case neg=>
  have g:=fvw t S tl rl (flE A) du
  rw[uec jK _ J] at g
  refine⟨true,false,false,false,false,_,pow_ne_zero 4 du,g,?_,by simp⟩
  intro x
  have l:=ugV x un du
  have N:(ord x (ext R)-ord x (ext T))%4=0:=by rw[C];omega
  refine⟨fun _=>N,fun _=>⟨?_,fun _ z=>False.elim (Bool.false_ne_true z)⟩⟩
  simp only[u0s,ite_true,Bool.false_eq_true,ite_false,C,tI x du]
  omega
 obtain⟨y,wc⟩:=(uh9 u).mp du
 have yn:y≠0:=by intro z;apply un;rw[wc,z,zero_pow (by decide)]
 have U:ext R/ext T=y^8:=by rw[S,wc,←pow_mul]
 have H (x:L):ord x (ext R)-ord x (ext T)=8*ord x y:=by
  rw[←Xq x O t,U,tI x yn];rfl
 by_cases dy:∂ y=0
 ·obtain⟨z,P⟩:=(uh9 y).mp dy
  have zn:z≠0:=by intro W;apply yn;rw[P,W,zero_pow (by decide)]
  have B:ext R/ext T=z^16:=by rw[U,P,←pow_mul]
  have d (x:L):ord x (ext R)-ord x (ext T)=16*ord x z:=by
   rw[←Xq x O t,B,tI x zn];rfl
  have f (b:G) (x:L):u2s c true (ord x (ext R)) (ord x (ext T)) (ord x b) ∧
      ((c=.nq\/c=.nr)->uwk true true true (ord x (ext R)) (ord x (ext T)) (ord x b)):=by
   have N:(ord x (ext R)-ord x (ext T))%4=0:=by rw[d];omega
   refine⟨fun _=>N,fun _=>?_⟩
   simp only[uwk,u0s,ite_true,d,true_implies]
   omega
  by_cases dz:∂ z=0
  ·obtain⟨o,Q⟩:=(uh9 z).mp dz
   have k:o≠0:=by intro W;apply zn;rw[Q,W,zero_pow (by decide)]
   have M:ext R/ext T=o^32:=by rw[B,Q,←pow_mul]
   have m (x:L):ord x (ext R)-ord x (ext T)=32*ord x o:=by
    rw[←Xq x O t,M,tI x k];rfl
   by_cases dr:∂ o=0
   ·refine⟨true,true,true,true,true,1,one_ne_zero,zero,f 1,?_⟩
    intro _ x
    have W:=aCB k dr x
    simp only[ite_true,m]
    omega
   have i:=mk6 t M tl rl (l6s A) dr
   rw[uec jK _ J] at i
   refine⟨true,true,true,true,false,_,pow_ne_zero 32 dr,i,f _,?_⟩
   intro _ x
   have W:=ugV x k dr
   simp only[Bool.false_eq_true,ite_false,ite_true,m,tI x dr]
   omega
  have dc:=mk5 t B tl rl (l6r A) dz
  rw[uec jK _ J] at dc
  refine⟨true,true,true,false,false,_,pow_ne_zero 16 dz,dc,f _,?_⟩
  intro _ x
  have W:=ugV x zn dz
  simp only[Bool.false_eq_true,ite_false,d,tI x dz]
  omega
 have g:=ect t U tl rl (ecr A) dy
 rw[uec jK _ J] at g
 refine⟨true,true,false,false,false,_,pow_ne_zero 8 dy,g,?_,by simp⟩
 intro x
 have l:=ugV x yn dy
 have N:(ord x (ext R)-ord x (ext T))%4=0:=by rw[H];omega
 refine⟨fun _=>N,fun _=>?_⟩
 simp only[uwk,u0s,ite_true,Bool.false_eq_true,ite_false,H,tI x dy,true_implies]
 omega

lemma jdR {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} (A:CQ s p q R T)
  {r:K[X]} {c:Tag} {v w:G} (j:Pass A r c v w)
  (Rn:R≠0) (H:T≠0)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4):
  ∃ (flat pure aao deeper top:Bool) (cost:G),cost≠0 ∧
    4*deg cost≤CQ.aea D s-2097152-4*deg T ∧
    (∀ x:L,u2s c flat (ord x (ext R)) (ord x (ext T)) (ord x cost) ∧
      ((c=.nq\/c=.nr)->uwk flat pure aao (ord x (ext R)) (ord x (ext T)) (ord x cost))) ∧
    (aao=true → ∀ x:L,if deeper then (ord x (ext R)-ord x (ext T))%32=0 ∧
      (if top then (ord x (ext R)-ord x (ext T))%64=0
       else ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%64≤ord x cost)
      else ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%32≤ord x cost) ∧
    (c=.aaD → ∀ x:L,if flat then (ord x (ext R)-ord x (ext T))%16=0
      else ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%16≤ord x cost):=by
 by_cases c8:c=.aaD
 case neg=>
  obtain⟨f,p',i,d,t,a,na,ca,S,n⟩:=mk8 A j Rn H norm
  exact⟨f,p',i,d,t,a,na,ca,S,n,fun h=>False.elim (c8 h)⟩
 subst c
 have C:ext R≠0:=(_root_.map_ne_zero ext).mpr Rn
 have B:ext T≠0:=(_root_.map_ne_zero ext).mpr H
 obtain⟨td,rd⟩:=A.u2l H norm
 have zero:4*deg (1:G)≤CQ.aea D s-2097152-4*deg T:=by
  have z:deg (1:G)=0:=by simp[jO]
  rw[z];omega
 have b (x:L):(ord x (ext R)-ord x (ext T))%8=0:=by
  obtain⟨_,_,_,_,_,_,_,_,_,_,Q⟩:=(j.Sp x).atPlace
  have QZ:=Q.QZ rfl
  simp only[Tag.FL,VG.DJ] at QZ
  exact QZ.2.2.2.1
 have P (x:L):ord x (ext R/ext T)%2=0:=by
  rw[Xq x C B]
  have h:=b x
  omega
 obtain⟨h,V⟩:=ejH _ (div_ne_zero C B) P
 have W:h≠0:=by
  intro z;apply div_ne_zero C B
  rw[V,z,zero_pow (by decide)]
 have o (x:L):ord x (ext R)-ord x (ext T)=2*ord x h:=by
  rw[←Xq x C B,V,tI x W];rfl
 have tl:4*deg (ext T)≤CQ.aea D s-2097152:=by
  rwa [uec jK _ H]
 have rl:ext R+ext (ji A.nu)*ext T=0 ∨
   4*deg (ext R+ext (ji A.nu)*ext T)≤CQ.aea D s-2097152:=by
  rw[←map_mul,←map_add]
  by_cases z:R+ji A.nu*T=0
  ·left;rw[z,map_zero]
  right
  rw[uec jK _ z]
  exact rd.resolve_left z

 have g (x:L):ord x h%2=0:=by
  have a:=b x
  rw[o x] at a
  omega
 obtain⟨u,sq⟩:=ejH _ W g
 have F:u≠0:=by intro z;apply W;rw[sq,z,zero_pow (by decide)]
 have N:ext R/ext T=u^4:=by rw[V,sq,←pow_mul]
 have m (x:L):ord x u%2=0:=by
  have a:=b x
  rw[←Xq x C B,N,tI x F] at a
  omega
 obtain⟨y,U⟩:=ejH _ F m
 have yn:y≠0:=by intro z;apply F;rw[U,z,zero_pow (by decide)]
 have O:ext R/ext T=y^8:=by rw[N,U,←pow_mul]
 have e (x:L):ord x (ext R)-ord x (ext T)=8*ord x y:=by
  rw[←Xq x C B,O,tI x yn];rfl
 by_cases M:∂ y=0
 ·refine⟨true,false,false,false,false,1,one_ne_zero,zero,by simp[u2s,dsE],by simp,?_⟩
  intro _ x
  have k:=aCB yn M x
  simp only[ite_true,e]
  omega
 have J:=ect B O tl rl (ecr A) M
 rw[uec jK _ H] at J
 refine⟨false,false,false,false,false,_,pow_ne_zero 8 M,J,by simp[u2s,dsE],by simp,?_⟩
 intro _ x
 have l:=ugV x yn M
 simp only[Bool.false_eq_true,ite_false,e,tI x M]
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.KV
end ProofsCompanionRoot73

section ProofsCompanionPb71
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open O5
set_option maxRecDepth 19000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO:ℤ}
