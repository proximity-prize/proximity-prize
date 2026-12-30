import ProximityPrize.SubmissionBinaryLower.FourthPrRate48
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
section
set_option maxHeartbeats 800000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
open unc uez ube
variable (u:v.Equiv w)
variable {B:K-> K[X]} {U V:K[X]} {W:Finset K}
open uc3 uc3.udI uc3.udI.Ledger N47 ug2
open ugW (zcop zmap zapply)
local notation "L" => AlgebraicClosure K
variable {A R:K-> K[X]} {a b c i l:K} {n:ℕ} {o:L}
lemma uAtK (h:u.umI A R a i)(j:u.umI A R b l)(q:i≠l→n+udI.ord o (p.r u.z)<=udI.ord o (dif A R i l)):
 u.det47 a b≠0→n<=udI.ord o (u.det47 a b):=by
 intro g;obtain ⟨_,d,pa,sa⟩:=h;obtain ⟨_,e,pb,sb⟩:=j;have c:=u.uAtL pa sa pb sb;have f:(d*e)*dif A R i l≠0:=c ▸ mul_ne_zero u.hz.rn g
 have m:i≠l:=by
  rintro rfl;exact right_ne_zero_of_mul f (by rw[dif,CharTwo.add_self_eq_zero])
 have k:=congrArg (udI.ord o) c;rw[udI.ord_add o (mul_ne_zero u.hz.rn g),udI.ord_add o f] at k;have:=q m;omega
lemma uAtM (e:q=1\/q=2)(c:u.umI A R a i)(d:u.umI A R b l)(f:0<n)(g:i≠l→n<=width R v.t (excess v u.z) i l-(dif A R i l).natDegree):
 u.det47 a b≠0->(u.det47 a b).natDegree+n<=1048575+(p.r u.z).natDegree+v.t.natDegree:=by
 by_cases h:a=b
 .subst b
  rw[u.uAS9,sub_self,sub_self,map_zero,zero_mul,add_zero];exact fun z=>False.elim (z rfl)
 exact u.uBlU e c d h f g
lemma uDy1 (d:a∈u.V)(h:u.det47 a b≠0->(u.det47 a b).natDegree+n<=1048575+(p.r u.z).natDegree+v.t.natDegree)(f:u.det47 a c≠0->(u.det47 a c).natDegree+n<=1048575+(p.r u.z).natDegree+v.t.natDegree):
 (X:L[X])^n∣umM ((uhC (fun y=>y^q) w.P a b c).map N47.ι) none:=by
 apply Ledger.top60;intro g;have e:=mul_ne_zero (u.dn d) g
 have ub:(u.denom a*uhC (fun y=>y^q) w.P a b c).natDegree+n<=1048575+(p.r u.z).natDegree+v.t.natDegree:=by
  rw[u.uBPY] at e ⊢
  by_cases z:u.det47 a b=0
  .rw[z,mul_zero,sub_zero] at e ⊢
   exact (Nat.add_le_add_right (natDegree_C_mul_le _ _) _).trans (f (right_ne_zero_of_mul e))
  have u1:=(Nat.add_le_add_right (natDegree_C_mul_le (c^q-a^q) _) _).trans (h z)
  by_cases t:u.det47 a c=0
  .rw[t,mul_zero,zero_sub,natDegree_neg]
   exact u1
  have u2:=(Nat.add_le_add_right (natDegree_C_mul_le (b^q-a^q) _) _).trans (f t);exact (Nat.add_le_add_right (natDegree_sub_le _ _) _).trans (by omega)
 rw[natDegree_mul (u.dn d) g,denom,natDegree_mul (u.good _ d).rn v.tn] at ub;rw[u.same a d] at ub;omega
lemma uDyz (s:q=1\/q=2)(m:Chosen u g B)(i:a∈u.V)(z:a≠b)(nn:0<n)(rn:zmap o (p.r a)≠0)(f:u.det47 a b≠0→n<=udI.ord o (u.det47 a b))(l:u.det47 a c≠0→n<=udI.ord o (u.det47 a c)):
 (X:L[X])^n∣umM ((uhC (fun y=>y^q) w.P a b c).map N47.ι) (some o):=by
 have tn:zmap o v.t≠0:=by
  have e:=((zcop _ _).mp (u.pr_cop s m z)) o;rw[u.det_id,map_mul] at e;refine e.resolve_right ?_;intro h;have:=f (fun t=>right_ne_zero_of_mul h (by rw[t,map_zero]))
  rw[udI.ord_zero (right_ne_zero_of_mul h)] at this;omega
 have k:zmap o (u.denom a)≠0:=by rw[denom,map_mul];exact mul_ne_zero rn tn
 have d (x:K) (h:u.det47 a x≠0→n<=udI.ord o (u.det47 a x)):
  (X-C o)^n∣(u.det47 a x).map N47.ι:=by
  by_cases e:u.det47 a x=0
  .simp[e]
  exact (le_rootMultiplicity_iff (udI.mapped e)).mp (h e)
 apply Ledger.uCDN;intro j
 have ht:n<=udI.ord o (u.denom a*uhC (fun y=>y^q) w.P a b c):=by
  apply (le_rootMultiplicity_iff (udI.mapped (mul_ne_zero (u.dn i) j))).mpr;rw[u.uBPY,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul];exact dvd_sub (dvd_mul_of_dvd_right (d c l) _) (dvd_mul_of_dvd_right (d b f) _)
 rwa [udI.ord_add o (mul_ne_zero (u.dn i) j),udI.ord_zero k,zero_add] at ht
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
open unc uez ube
variable (u:v.Equiv w)
variable {B:K-> K[X]} {U V:K[X]} {W:Finset K}
open uc3 uc3.udI uc3.udI.Ledger N47 ug2
open ugW (zcop zmap zapply)
local notation "L" => AlgebraicClosure K
variable {A R:K-> K[X]} {a b c i l:K} {n:ℕ} {o:L}
section
lemma uCB2 (e:u.umI A R a i)
 {k:I}(h:k∈uff D (A i) (R i*v.t) v.t):
 k∈uff D (u.numer a) (u.denom a) v.t:=by
 obtain ⟨_,d,ha,hb⟩:=e;obtain ⟨m,t,y⟩:=Finset.mem_filter.mp h;refine Finset.mem_filter.mpr ⟨m,t,?_⟩;rw[ha,denom,hb,mul_assoc,eval_mul,y];simp only[eval_mul];ring
lemma uDG8 (x:Pin f w g P Az)(n:q=1\/q=2)(m:Chosen u g B)(b:∀y∈W,u.Admit B g y)(p:6<=W.card)(e:u.umI A R a i) {k:I}(j:1<=(x.d u.z u.hz.mem).D.k k)(l:k∈uff (x.d u.z u.hz.mem).D (A i) (R i*v.t) v.t):
 (w.P a).eval (BinaryIRSProfile.domain k)=u₀ k+a^q*u₁ k:=by
 let d:=x.d u.z u.hz.mem;obtain ⟨_,t,r⟩:=Finset.mem_filter.mp (u.uCB2 e l)
 have yn (y:K) (h:y∈W):(u.denom y).eval (BinaryIRSProfile.domain k)≠0:=by
  rw[denom,eval_mul];exact mul_ne_zero (usH (b _ h).sn k) t
 have c:(u.denom u.z).eval (BinaryIRSProfile.domain k)≠0:=by
  rw[denom,eval_mul];exact mul_ne_zero (usH m.rn k) t
 have low:1<=g.k k:=by rw[<-d.orders];exact j
 have h:=u.rigid x n (fun y h=>(b y h).mem) p k low yn c a
 have o:(u.denom u.z).eval (BinaryIRSProfile.domain k)*(w.P a).eval (BinaryIRSProfile.domain k)+
  (v.u u.z a).eval (BinaryIRSProfile.domain k)=
  (u₀ k+u.z^q*u₁ k)*(u.denom a).eval (BinaryIRSProfile.domain k):=by
  rw[numer,eval_add,eval_mul,d.received] at r;exact r
 apply mul_left_cancel₀ c;rw[mul_comm _ (u₀ k+a^q*u₁ k),<-h,mul_comm _ (u₀ k+u.z^q*u₁ k),<-o,add_assoc,CharTwo.add_self_eq_zero,add_zero]
lemma uCWt {a:Finset K} {Z₀:Finset I} {r t m h:K[X]} {s:ℕ}(b:Ledger a D A R r t m h s Z₀) {k:I}(f:k∈uc3.regular D)(g:i∈a)(c:(b.d (some (N47.x k))).scored i [N47.y D k]):
 k∈uff D (A i) (R i*t) t:=by
 obtain ⟨_,hw,p⟩:=b.mark k f;have e:=p i g
 by_contra hn
 have j:k∉uff D (A i) (R i*t) t\Z₀:=fun h=>hn (Finset.mem_sdiff.mp h).1
 norm_num[uc7.value,c,hw,kept50,flag,j] at e
end
section
local notation "μ" => N47.ι
variable {M:Finset L} {Z₀:Finset I} {E H:Finset K} {G:K[X]} {ρ:K-> K}
section
lemma u14 {a:K} {k:I}(b:(w.P a).eval (BinaryIRSProfile.domain k)=u₀ k+a^q*u₁ k):
 ((w.P a).map μ).eval (N47.x k)=μ (u₀ k)+μ (a^q)*μ (u₁ k):=by
 rw[N47.x,eval_map_apply,b,map_add,map_mul]
lemma uCRY (f:q=1\/q=2)(ch:Chosen u g B)(b:Ledger H D A R (p.r u.z) v.t U G (excess v u.z) Z₀)(aa:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))(ab:∀a∈E,∀o∈b.uks M,zmap o (p.r a)≠0)(s:Option L)(k:List L)(hs:s∈places M)(hk:k∈(b.d s).d.keys):
 ∃d e:L[X],∀a∈E,(b.d s).scored (ρ a) k->
   (X:L[X])^(((b.d s).past k).card+1)∣umM ((w.P a).map μ) s-(d+C (μ (a^q))*e):=by
 have ac:Function.Injective (fun a:K=>μ (a^q)):=by
  intro a b h
  by_contra ne
  exact uAkW f ne (N47.ι.injective h)
 let q0 a:=a∈E/\(b.d s).scored (ρ a) k;let n:=((b.d s).past k).card+1
 obtain ⟨d,e,match0⟩:=uDyx _ (fun a=>umM ((w.P a).map μ) s) q0 n ac (by
  rintro a i j ⟨ha,sa⟩ ⟨hi,si⟩ ⟨hj,sj⟩ ne;rw[<-uDyy (fun y=>y^q) w.P]
  have c (l:K) (sl:(b.d s).scored (ρ l) k):n<=(b.d s).cnt (ρ a) (ρ l):=
   (b.d s).past_cnt hk sa sl
  have ra:=aa a ha;have ri:=aa i hi;have m:=aa j hj;have nn:0<n:=Nat.succ_pos _
  cases s with
  | none=>
   apply u.uDy1 ra.2.1
   .exact u.uAtM f ra.2 ri.2 nn (fun h=>(c i si).trans (b.inp _ ra.1 _ ri.1 h))
   exact u.uAtM f ra.2 m.2 nn (fun h=>(c j sj).trans (b.inp _ ra.1 _ m.1 h))
  | some o=>
   have hm:o∈M:=by simpa [places] using hs
   have rn:=ab a ha o (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,k,hk⟩))
   have on (j:K) (hj:j∈H) (h:ρ a≠j):
    (b.d (some o)).cnt (ρ a) j+udI.ord o (p.r u.z)<=udI.ord o (dif A R (ρ a) j):=by
    by_cases grid:o∈Finset.univ.image N47.x
    .obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp grid
     exact b.atp k _ ra.1 _ hj h
    exact (b.out _ grid).2.2 _ ra.1 _ hj h
   apply u.uDyz f ch ra.2.1 ne nn rn
   .exact u.uAtK ra.2 ri.2 (fun h=>(Nat.add_le_add_right (c i si) _).trans (on _ ri.1 h))
   exact u.uAtK ra.2 m.2 (fun h=>(Nat.add_le_add_right (c j sj) _).trans (on _ m.1 h)))
 exact ⟨d,e,fun a ha sa=>match0 _ ⟨ha,sa⟩⟩
end
section
def uAVM (D:ubN)(t:K[X])(k:I):Prop:=
 D.k k=2\/(t.eval (BinaryIRSProfile.domain k)≠0/\(D.k k=1\/D.k k=3))
lemma u5D (x:Pin f w g P Az)(hq:q=1\/q=2)(n:Chosen u g B)(ac:∀y∈W,u.Admit B g y)(sz:6<=W.card)(b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) Z₀)(c:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))(aa:∀a∈E,∀o∈b.uks M,zmap o (p.r a)≠0):
 ∃d e:Option L->List L-> L[X],
  (∀k:I,uAVM (x.d u.z u.hz.mem).D v.t k ->
    d (some (N47.x k)) [N47.y (x.d u.z u.hz.mem).D k]=C (μ (u₀ k)) /\
    e (some (N47.x k)) [N47.y (x.d u.z u.hz.mem).D k]=C (μ (u₁ k))) /\
  ∀a∈E,b.uAni d e M (ρ a) (μ (a^q)) ((w.P a).map μ):=by
 let D:=(x.d u.z u.hz.mem).D
 have ae (s:Option L) (k:List L):
  ∃d e:L[X],(∀j:I,uAVM D v.t j→s=some (N47.x j)->k=[N47.y D j]->
    d=C (μ (u₀ j))/\e=C (μ (u₁ j))) /\
    (s∈places M->k∈(b.d s).d.keys->∀a∈E,(b.d s).scored (ρ a) k->
     (X:L[X])^(((b.d s).past k).card+1)∣umM ((w.P a).map μ) s-(d+C (μ (a^q))*e)):=by
  by_cases m:∃j:I,uAVM D v.t j/\s=some (N47.x j)/\k=[N47.y D j]
  .obtain ⟨j,hj,rfl,rfl⟩:=m
   refine ⟨C (μ (u₀ j)),C (μ (u₁ j)),?_,?_⟩
   .intro l _ eq _
    have:=x_inj (Option.some.inj eq);subst l;exact ⟨rfl,rfl⟩
   intro _ _ a ha score
   have ad:j∈uff D (A (ρ a)) (R (ρ a)*v.t) v.t:=by
    rcases hj with h2|⟨ht,h1|h3⟩
    .exact uCWt b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩) (c a ha).1 score
    .exact ((b.mark13 j ht).2 h1).2.2 _ (c a ha).1 score
    .exact ((b.mark13 j ht).1 h3).2.2 _ (c a ha).1 score
   have ab:1<=D.k j:=by rcases hj with h2|⟨_,h1|h3⟩<;>omega
   have ht:=u.uDG8 x hq n ac sz (c a ha).2 ab ad
   rw[uc7.uoA,Finset.card_empty,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,
     eval_sub,umM,taylor_eval,zero_add,u14 ht]
   simp
  have i (d e:L[X]):
   ∀j:I,uAVM D v.t j→s=some (N47.x j)->k=[N47.y D j]->
    d=C (μ (u₀ j))/\e=C (μ (u₁ j)):=
   fun j hj hs hk=>False.elim (m ⟨j,hj,hs,hk⟩)
  by_cases h:s∈places M/\k∈(b.d s).d.keys
  .obtain ⟨d,e,p⟩:=u.uCRY hq n b c aa s k h.1 h.2
   exact ⟨d,e,i _ _,fun _ _=>p⟩
  exact ⟨0,0,i _ _,fun hs hk=>False.elim (h ⟨hs,hk⟩)⟩
 choose d e mark cert using ae
 exact ⟨d,e,fun k hk=>mark _ _ k hk rfl rfl,fun a ha s hs k hk=>cert _ _ hs hk _ ha⟩
end
end
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end
section
set_option maxHeartbeats 450000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
open unc uez ube
variable (u:v.Equiv w)
variable {B:K-> K[X]} {U V:K[X]} {W:Finset K}
open uc3 uc3.udI uc3.udI.Ledger N47 ug2
open ugW (zcop zmap zapply)
local notation "L" => AlgebraicClosure K
variable {A R:K-> K[X]} {a b c i l:K} {n:ℕ} {o:L}
local notation "μ" => N47.ι
variable {M:Finset L} {Z₀:Finset I} {E H:Finset K} {G:K[X]} {ρ:K-> K}
lemma uD2O {z:K} {A:K[X]} {T:Finset I}(d:NativeAt g z A T)(i:I)(m:d.D.k i=0):¬upD.val d.D i (d.D.y i):=by
 intro e;have no:=uAiJ d i;rw[m,mul_zero,zero_add,sfMap,shMap,uul,uul] at no;let a:=BinaryIRSProfile.domain i;let b:=d.D.y i
 have c (F:BiPoly K) (h:(F.map (evalRingHom a)).eval b=0):
  OrdinaryOrder (shiftBi a b F) 1:=by
  intro j k l;obtain rfl:j=0:=by omega
  obtain rfl:k=0:=by omega
  have v:(F.eval (C b)).comp (C a+X)=(shiftBi a b F).coeff 0:=by
   rw[coeff_zero_eq_eval_zero];unfold shiftBi;rw[eval_comp,eval_add,eval_C,eval_X,add_zero];have g:=(Polynomial.eval_map_apply (f:=compRingHom (C a+X)) (p:=F) (C b)).symm;simpa only [coe_compRingHom,C_comp] using g
  rw[<-v,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero,upD.evalbi,eval_C,h]
 exact no.elim (fun n=>n (c _ e.1)) (fun n=>n (c _ e.2))
lemma uCC1 (D:ubN)(i:I)(P Q:K[X])(c:K)(n:Q.eval (BinaryIRSProfile.domain i)≠0)(b:P.eval (BinaryIRSProfile.domain i)=c*Q.eval (BinaryIRSProfile.domain i))(d:liftC D P Q=0)(e:0<udI.ord (N47.x i) (liftH D P Q)):
 upD.val D i c:=by
 let a:=BinaryIRSProfile.domain i
 have v:(liftH D P Q).eval a=0:=by
  by_contra ne
  have g:zmap (N47.x i) (liftH D P Q)≠0:=by
   rw[zapply,N47.x,eval_map_apply];exact fun h=>ne (N47.ι.injective (h.trans (map_zero μ).symm))
  exact (Nat.ne_of_gt e) (udI.ord_zero g)
 have y:(liftF D P Q).eval a=0:=by
  have h:=congrArg (Polynomial.eval a) d;rw[liftC,eval_add,eval_mul,eval_mul,v,mul_zero,add_zero,eval_zero] at h;exact (mul_eq_zero.mp h).resolve_left n
 change P.eval a=c*Q.eval a at b
 have h:(liftH D P Q).eval a=(Q.eval a)^4*(liftH D (C c) 1).eval a:=by
  simp only[liftH,eval_mul,eval_add,eval_pow,eval_C,eval_one,b];ring
 have f:(liftF D P Q).eval a=(Q.eval a)^5*(liftF D (C c) 1).eval a:=by
  simp only[liftF,eval_mul,eval_add,eval_pow,eval_C,eval_one,b];ring
 rw[f,fOne,upD.evalbi,eval_C] at y;rw[h,hOne,upD.evalbi,eval_C] at v;exact ⟨(mul_eq_zero.mp y).resolve_left (pow_ne_zero _ n),(mul_eq_zero.mp v).resolve_left (pow_ne_zero _ n)⟩
def u3o (x:Pin f w g P Az)(i:I)(z c:K):Prop:=
 (u.denom z).eval (BinaryIRSProfile.domain i)*c+(v.u u.z z).eval (BinaryIRSProfile.domain i)=
 (u₀ i+z^q*u₁ i)*(u.denom u.z).eval (BinaryIRSProfile.domain i)
lemma uAl3 (x:Pin f w g P Az)(r:q=1\/q=2)(i:I)(zn:(u.denom u.z).eval (BinaryIRSProfile.domain i)≠0)(l:u.u3o x i a c)(o:u.u3o x i b c)(s:a≠b):
 c=(x.d u.z u.hz.mem).D.y i:=by
 let k:=BinaryIRSProfile.domain i
 let A:=p.r₀.eval k*v.t.eval k*c+u.z^q*v.V.eval k-u₀ i*(u.denom u.z).eval k
 let B:=p.r₁.eval k*v.t.eval k*c+v.V.eval k-u₁ i*(u.denom u.z).eval k
 have h (t:K):u.u3o x i t c↔A+t^q*B=0:=by
  unfold u3o
  rw[<-sub_eq_zero]
  apply iff_of_eq
  apply congrArg (·=(0:K))
  unfold A B
  change ((p.r₀+C (t^q)*p.r₁)*v.t).eval k*c+((C (u.z^q)+C (t^q))*v.V).eval k-_=_
  simp only[eval_add,eval_mul,eval_C]
  ring
 have m:=(h a).mp l
 have n:=(h b).mp o
 have j:B=0:=(mul_eq_zero.mp (show (a^q-b^q)*B=0 by linear_combination m-n)).resolve_left
   (sub_ne_zero.mpr (uAkW r s))
 have e:=(h u.z).mpr (by linear_combination m+(u.z^q-a^q)*j)
 have vz:v.u u.z u.z=0:=by
  unfold Reduced.u
  rw[CharTwo.add_self_eq_zero,zero_mul]
 unfold u3o at e
 rw[vz,eval_zero,add_zero,mul_comm (u₀ i+u.z^q*u₁ i)] at e
 rw[(x.d u.z u.hz.mem).received]
 exact mul_left_cancel₀ zn e
