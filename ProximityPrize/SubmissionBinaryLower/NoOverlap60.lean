import ProximityPrize.SubmissionBinaryLower.FourthPrRate48
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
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
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
namespace vP.AAA.Reduced.Equiv
open unc uez ube
variable (u:v.Equiv w)
variable {B:K->K[X]} {U V:K[X]} {W:Finset K}
open uc3 uc3.udI uc3.udI.AOj N47 ug2
open ugW (A19 ALf BPA)
local notation "L" => AlgebraicClosure K
variable {A R:K->K[X]} {a b c i l:K} {n:ℕ} {o:L}
theorem Mwr (ea:u.umI A R a i) (eb:u.umI A R b l)
 (ok:i≠l→n+udI.ord o (p.r u.z)<=udI.ord o (dif A R i l)):
 u.BTr a b≠0→n<=udI.ord o (u.BTr a b):=by
 intro nz
 obtain ⟨_,d,pa,sa⟩:=ea
 obtain ⟨_,e,pb,sb⟩:=eb
 have mul:=u.Mws pa sa pb sb
 have nd:(d*e)*dif A R i l≠0:=mul ▸ mul_ne_zero u.hz.rn nz
 have il:i≠l:=by
  rintro rfl
  exact right_ne_zero_of_mul nd (by rw[dif,CharTwo.add_self_eq_zero])
 have hh:=congrArg (udI.ord o) mul
 rw[udI.C6W o (mul_ne_zero u.hz.rn nz),udI.C6W o nd] at hh
 have:=ok il
 omega
theorem Mwt (hq:q=1\/q=2) (ea:u.umI A R a i) (eb:u.umI A R b l)
 (nn:0<n) (ok:i≠l→n<=width R v.t (AKg v u.z) i l-(dif A R i l).natDegree):
 u.BTr a b≠0->(u.BTr a b).natDegree+n<=1048575+(p.r u.z).natDegree+v.t.natDegree:=by
 by_cases h:a=b
 .subst b
  rw[u.IAb,sub_self,sub_self,map_zero,zero_mul,add_zero]
  exact fun z=>False.elim (z rfl)
 exact u.Rtg hq ea eb h nn ok
theorem S7T (ha:a∈u.V)
 (ab:u.BTr a b≠0->(u.BTr a b).natDegree+n<=1048575+(p.r u.z).natDegree+v.t.natDegree)
 (ac:u.BTr a c≠0->(u.BTr a c).natDegree+n<=1048575+(p.r u.z).natDegree+v.t.natDegree):
 (X:L[X])^n∣umM ((uhC (fun y=>y^q) w.P a b c).map N47.ι) none:=by
 apply AOj.Pew
 intro nz
 have nd:=mul_ne_zero (u.dn ha) nz
 have ub:(u.denom a*uhC (fun y=>y^q) w.P a b c).natDegree+n<=1048575+(p.r u.z).natDegree+v.t.natDegree:=by
  rw[u.M6c] at nd ⊢
  by_cases z:u.BTr a b=0
  .rw[z,mul_zero,sub_zero] at nd ⊢
   exact (Nat.add_le_add_right (natDegree_C_mul_le _ _) _).trans (ac (right_ne_zero_of_mul nd))
  have u1:=(Nat.add_le_add_right (natDegree_C_mul_le (c^q-a^q) _) _).trans (ab z)
  by_cases t:u.BTr a c=0
  .rw[t,mul_zero,zero_sub,natDegree_neg]
   exact u1
  have u2:=(Nat.add_le_add_right (natDegree_C_mul_le (b^q-a^q) _) _).trans (ac t)
  exact (Nat.add_le_add_right (natDegree_sub_le _ _) _).trans (by omega)
 rw[natDegree_mul (u.dn ha) nz,denom,natDegree_mul (u.good _ ha).rn v.tn] at ub
 rw[u.oY a ha] at ub
 omega
theorem S7q (hq:q=1\/q=2) (ch:A0K u g B)
 (ha:a∈u.V) (ne:a≠b) (nn:0<n) (rn:ALf o (p.r a)≠0)
 (ab:u.BTr a b≠0→n<=udI.ord o (u.BTr a b))
 (ac:u.BTr a c≠0→n<=udI.ord o (u.BTr a c)):
 (X:L[X])^n∣umM ((uhC (fun y=>y^q) w.P a b c).map N47.ι) (some o):=by
 have tn:ALf o v.t≠0:=by
  have e:=((A19 _ _).mp (u.Haf hq ch ne)) o
  rw[u.det_id,map_mul] at e
  refine e.resolve_right ?_
  intro h
  have:=ab (fun t=>right_ne_zero_of_mul h (by rw[t,map_zero]))
  rw[udI.ord_zero (right_ne_zero_of_mul h)] at this
  omega
 have den:ALf o (u.denom a)≠0:=by rw[denom,map_mul];exact mul_ne_zero rn tn
 have aux (x:K) (h:u.BTr a x≠0→n<=udI.ord o (u.BTr a x)):
  (X-C o)^n∣(u.BTr a x).map N47.ι:=by
  by_cases e:u.BTr a x=0
  .simp[e]
  exact (le_rootMultiplicity_iff (udI.mapped e)).mp (h e)
 apply AOj.SDc
 intro nz
 have ht:n<=udI.ord o (u.denom a*uhC (fun y=>y^q) w.P a b c):=by
  apply (le_rootMultiplicity_iff (udI.mapped (mul_ne_zero (u.dn ha) nz))).mpr
  rw[u.M6c,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul]
  exact dvd_sub (dvd_mul_of_dvd_right (aux c ac) _) (dvd_mul_of_dvd_right (aux b ab) _)
 rwa [udI.C6W o (mul_ne_zero (u.dn ha) nz),udI.ord_zero den,zero_add] at ht
end vP.AAA.Reduced.Equiv
end
end Wz
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
namespace vP.AAA.Reduced.Equiv
open unc uez ube
variable (u:v.Equiv w)
variable {B:K->K[X]} {U V:K[X]} {W:Finset K}
open uc3 uc3.udI uc3.udI.AOj N47 ug2
open ugW (A19 ALf BPA)
local notation "L" => AlgebraicClosure K
variable {A R:K->K[X]} {a b c i l:K} {n:ℕ} {o:L}
section
theorem SBu (e:u.umI A R a i)
 {k:I} (h:k∈uff D (A i) (R i*v.t) v.t):
 k∈uff D (u.ASr a) (u.denom a) v.t:=by
 obtain ⟨_,d,ha,hb⟩:=e
 obtain ⟨m,t,y⟩:=Finset.mem_filter.mp h
 refine Finset.mem_filter.mpr ⟨m,t,?_⟩
 rw[ha,denom,hb,mul_assoc,eval_mul,y]
 simp only[eval_mul]
 ring
theorem Sio (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6<=W.card)
 (e:u.umI A R a i) {k:I}
 (K2:1<=(x.d u.z u.hz.mem).D.k k)
 (UZ:k∈uff (x.d u.z u.hz.mem).D (A i) (R i*v.t) v.t):
 (w.P a).eval (BinaryIRSProfile.domain k)=Kc k+a^q*Kl k:=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨_,t,r⟩:=Finset.mem_filter.mp (u.SBu e UZ)
 have yn (y:K) (h:y∈W):(u.denom y).eval (BinaryIRSProfile.domain k)≠0:=by
  rw[denom,eval_mul];exact mul_ne_zero (usH (all _ h).sn k) t
 have zn:(u.denom u.z).eval (BinaryIRSProfile.domain k)≠0:=by
  rw[denom,eval_mul];exact mul_ne_zero (usH ch.rn k) t
 have low:1<=g.k k:=by rw[<-d.orders];exact K2
 have h:=u.Hgx x hq (fun y h=>(all y h).mem) sz k low yn zn a
 have r':(u.denom u.z).eval (BinaryIRSProfile.domain k)*(w.P a).eval (BinaryIRSProfile.domain k)+
  (v.u u.z a).eval (BinaryIRSProfile.domain k)=
  (Kc k+u.z^q*Kl k)*(u.denom a).eval (BinaryIRSProfile.domain k):=by
  rw[ASr,eval_add,eval_mul,d.Atw] at r
  exact r
 apply mul_left_cancel₀ zn
 rw[mul_comm _ (Kc k+a^q*Kl k),<-h,mul_comm _ (Kc k+u.z^q*Kl k),<-r',add_assoc,CharTwo.add_self_eq_zero,add_zero]
theorem SPt {Ws:Finset K} {ABn:Finset I} {r t m h:K[X]} {s:ℕ}
 (b:AOj Ws D A R r t m h s ABn) {k:I} (reg:k∈uc3.regular D)
 (hi:i∈Ws) (score:(b.d (some (N47.x k))).Agw i [N47.y D k]):
 k∈uff D (A i) (R i*t) t:=by
 obtain ⟨_,hw,p⟩:=b.Ya k reg
 have e:=p i hi
 by_contra hn
 have ne:k∉uff D (A i) (R i*t) t\ABn:=fun h=>hn (Finset.mem_sdiff.mp h).1
 norm_num[uc7.value,score,hw,Bfe,flag,ne] at e
end
section
local notation "μ" => N47.ι
variable {M:Finset L} {ABn:Finset I} {E H:Finset K} {G:K[X]} {ρ:K->K}
section
theorem u14 {a:K} {k:I} (UZ:(w.P a).eval (BinaryIRSProfile.domain k)=Kc k+a^q*Kl k):
 ((w.P a).map μ).eval (N47.x k)=μ (Kc k)+μ (a^q)*μ (Kl k):=by
 rw[N47.x,eval_map_apply,UZ,map_add,map_mul]
theorem SNY (hq:q=1\/q=2) (ch:A0K u g B)
 (b:AOj H D A R (p.r u.z) v.t U G (AKg v u.z) ABn)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))
 (AhT:∀a∈E,∀o∈b.uks M,ALf o (p.r a)≠0)
 (s:Option L) (k:List L) (hs:s∈AB9 M) (hk:k∈(b.d s).d.keys):
 ∃d e:L[X],∀a∈E,(b.d s).Agw (ρ a) k->
   (X:L[X])^(((b.d s).CBD k).card+1)∣umM ((w.P a).map μ) s-(d+C (μ (a^q))*e):=by
 have inj:Function.Injective (fun a:K=>μ (a^q)):=by
  intro a b h
  by_contra ne
  exact Jqq hq ne (N47.ι.injective h)
 let q0 a:=a∈E/\(b.d s).Agw (ρ a) k
 let n:=((b.d s).CBD k).card+1
 obtain ⟨d,e,match0⟩:=S7o _ (fun a=>umM ((w.P a).map μ) s) q0 n inj (by
  rintro a i j ⟨ha,sa⟩ ⟨hi,si⟩ ⟨hj,sj⟩ ne
  rw[<-S7p (fun y=>y^q) w.P]
  have step (l:K) (sl:(b.d s).Agw (ρ l) k):n<=(b.d s).cnt (ρ a) (ρ l):=
   (b.d s).LKV hk sa sl
  have ra:=real a ha
  have ri:=real i hi
  have rj:=real j hj
  have nn:0<n:=Nat.succ_pos _
  cases s with
  | none=>
   apply u.S7T ra.2.1
   .exact u.Mwt hq ra.2 ri.2 nn (fun h=>(step i si).trans (b.inp _ ra.1 _ ri.1 h))
   exact u.Mwt hq ra.2 rj.2 nn (fun h=>(step j sj).trans (b.inp _ ra.1 _ rj.1 h))
  | some o=>
   have hm:o∈M:=by simpa [AB9] using hs
   have rn:=AhT a ha o (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,k,hk⟩))
   have on (j:K) (hj:j∈H) (h:ρ a≠j):
    (b.d (some o)).cnt (ρ a) j+udI.ord o (p.r u.z)<=udI.ord o (dif A R (ρ a) j):=by
    by_cases oD:o∈Finset.univ.image N47.x
    .obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp oD
     exact b.atp k _ ra.1 _ hj h
    exact (b.out _ oD).2.2 _ ra.1 _ hj h
   apply u.S7q hq ch ra.2.1 ne nn rn
   .exact u.Mwr ra.2 ri.2 (fun h=>(Nat.add_le_add_right (step i si) _).trans (on _ ri.1 h))
   exact u.Mwr ra.2 rj.2 (fun h=>(Nat.add_le_add_right (step j sj) _).trans (on _ rj.1 h)))
 exact ⟨d,e,fun a ha sa=>match0 _ ⟨ha,sa⟩⟩
end
section
def ICZ (D:Mt) (t:K[X]) (k:I):Prop:=
 D.k k=2\/(t.eval (BinaryIRSProfile.domain k)≠0/\(D.k k=1\/D.k k=3))
theorem u5D (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6<=W.card)
 (b:AOj H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (AKg v u.z) ABn)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))
 (AhT:∀a∈E,∀o∈b.uks M,ALf o (p.r a)≠0):
 ∃d e:Option L->List L->L[X],
  (∀k:I,ICZ (x.d u.z u.hz.mem).D v.t k ->
    d (some (N47.x k)) [N47.y (x.d u.z u.hz.mem).D k]=C (μ (Kc k))/\
    e (some (N47.x k)) [N47.y (x.d u.z u.hz.mem).D k]=C (μ (Kl k)))/\
  ∀a∈E,b.Jss d e M (ρ a) (μ (a^q)) ((w.P a).map μ):=by
 let D:=(x.d u.z u.hz.mem).D
 have loc (s:Option L) (k:List L):
  ∃d e:L[X],(∀j:I,ICZ D v.t j→s=some (N47.x j)->k=[N47.y D j]->
    d=C (μ (Kc j))/\e=C (μ (Kl j)))/\
    (s∈AB9 M->k∈(b.d s).d.keys->∀a∈E,(b.d s).Agw (ρ a) k->
     (X:L[X])^(((b.d s).CBD k).card+1)∣umM ((w.P a).map μ) s-(d+C (μ (a^q))*e)):=by
  by_cases m:∃j:I,ICZ D v.t j/\s=some (N47.x j)/\k=[N47.y D j]
  .obtain ⟨j,hj,rfl,rfl⟩:=m
   refine ⟨C (μ (Kc j)),C (μ (Kl j)),?_,?_⟩
   .intro l _ eq _
    have:=AaR (Option.some.inj eq)
    subst l
    exact ⟨rfl,rfl⟩
   intro _ _ a ha score
   have SP:j∈uff D (A (ρ a)) (R (ρ a)*v.t) v.t:=by
    rcases hj with h2|⟨ht,h1|h3⟩
    .exact SPt b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩) (real a ha).1 score
    .exact ((b.A00 j ht).2 h1).2.2 _ (real a ha).1 score
    .exact ((b.A00 j ht).1 h3).2.2 _ (real a ha).1 score
   have K2:1<=D.k j:=by rcases hj with h2|⟨_,h1|h3⟩<;>omega
   have ht:=u.Sio x hq ch all sz (real a ha).2 K2 SP
   rw[uc7.uoA,Finset.card_empty,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,
     eval_sub,umM,taylor_eval,zero_add,u14 ht]
   simp
  have off (d e:L[X]):
   ∀j:I,ICZ D v.t j→s=some (N47.x j)->k=[N47.y D j]->
    d=C (μ (Kc j))/\e=C (μ (Kl j)):=
   fun j hj hs hk=>False.elim (m ⟨j,hj,hs,hk⟩)
  by_cases ok:s∈AB9 M/\k∈(b.d s).d.keys
  .obtain ⟨d,e,p⟩:=u.SNY hq ch b real AhT s k ok.1 ok.2
   exact ⟨d,e,off _ _,fun _ _=>p⟩
  exact ⟨0,0,off _ _,fun hs hk=>False.elim (ok ⟨hs,hk⟩)⟩
 choose d e Ya cert using loc
 exact ⟨d,e,fun k hk=>Ya _ _ k hk rfl rfl,fun a ha s hs k hk=>cert _ _ hs hk _ ha⟩
end
end
end vP.AAA.Reduced.Equiv
end
end Wz
end
section
set_option maxHeartbeats 450000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
namespace vP.AAA.Reduced.Equiv
open unc uez ube
variable (u:v.Equiv w)
variable {B:K->K[X]} {U V:K[X]} {W:Finset K}
open uc3 uc3.udI uc3.udI.AOj N47 ug2
open ugW (A19 ALf BPA)
local notation "L" => AlgebraicClosure K
variable {A R:K->K[X]} {a b c i l:K} {n:ℕ} {o:L}
local notation "μ" => N47.ι
variable {M:Finset L} {ABn:Finset I} {E H:Finset K} {G:K[X]} {ρ:K->K}
theorem SfP {z:K} {A:K[X]} {T:Finset I} (d:yK g z A T) (i:I)
 (zero:d.D.k i=0):¬upD.val d.D i (d.D.y i):=by
 intro e
 have no:=JpN d i
 rw[zero,mul_zero,zero_add,Dow,DcI,uul,uul] at no
 let a:=BinaryIRSProfile.domain i
 let b:=d.D.y i
 have ok (F:Nd K) (h:(F.map (evalRingHom a)).eval b=0):
  AE8 (VZ a b F) 1:=by
  intro j k l
  obtain rfl:j=0:=by omega
  obtain rfl:k=0:=by omega
  have v:(F.eval (C b)).comp (C a+X)=(VZ a b F).coeff 0:=by
   rw[coeff_zero_eq_eval_zero]
   unfold VZ
   rw[eval_comp,eval_add,eval_C,eval_X,add_zero]
   have g:=(Polynomial.eval_map_apply (f:=compRingHom (C a+X)) (p:=F) (C b)).symm
   simpa only [coe_compRingHom,C_comp] using g
  rw[<-v,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero,upD.Daz,eval_C,h]
 exact no.elim (fun n=>n (ok _ e.1)) (fun n=>n (ok _ e.2))
theorem SCh (D:Mt) (i:I) (P Q:K[X]) (c:K)
 (n:Q.eval (BinaryIRSProfile.domain i)≠0)
 (SP:P.eval (BinaryIRSProfile.domain i)=c*Q.eval (BinaryIRSProfile.domain i))
 (graph:AV2 D P Q=0) (UZ:0<udI.ord (N47.x i) (ATn D P Q)):
 upD.val D i c:=by
 let a:=BinaryIRSProfile.domain i
 have v:(ATn D P Q).eval a=0:=by
  by_contra ne
  have nx:ALf (N47.x i) (ATn D P Q)≠0:=by
   rw[BPA,N47.x,eval_map_apply]
   exact fun h=>ne (N47.ι.injective (h.trans (map_zero μ).symm))
  exact (Nat.ne_of_gt UZ) (udI.ord_zero nx)
 have y:(liftF D P Q).eval a=0:=by
  have h:=congrArg (Polynomial.eval a) graph
  rw[AV2,eval_add,eval_mul,eval_mul,v,mul_zero,add_zero,eval_zero] at h
  exact (mul_eq_zero.mp h).resolve_left n
 change P.eval a=c*Q.eval a at SP
 have h:(ATn D P Q).eval a=(Q.eval a)^4*(ATn D (C c) 1).eval a:=by
  simp only[ATn,eval_mul,eval_add,eval_pow,eval_C,eval_one,SP]
  ring
 have f:(liftF D P Q).eval a=(Q.eval a)^5*(liftF D (C c) 1).eval a:=by
  simp only[liftF,eval_mul,eval_add,eval_pow,eval_C,eval_one,SP]
  ring
 rw[f,F1g,upD.Daz,eval_C] at y
 rw[h,EMs,upD.Daz,eval_C] at v
 exact ⟨(mul_eq_zero.mp y).resolve_left (pow_ne_zero _ n),(mul_eq_zero.mp v).resolve_left (pow_ne_zero _ n)⟩
def u3o (x:Pin f w g P Az) (i:I) (z c:K):Prop:=
 (u.denom z).eval (BinaryIRSProfile.domain i)*c+(v.u u.z z).eval (BinaryIRSProfile.domain i)=
 (Kc i+z^q*Kl i)*(u.denom u.z).eval (BinaryIRSProfile.domain i)
theorem JrF (x:Pin f w g P Az) (hq:q=1\/q=2) (i:I) (zn:(u.denom u.z).eval (BinaryIRSProfile.domain i)≠0)
 (ha:u.u3o x i a c) (hb:u.u3o x i b c) (ne:a≠b):
 c=(x.d u.z u.hz.mem).D.y i:=by
 let k:=BinaryIRSProfile.domain i
 let A:=p.AE9.eval k*v.t.eval k*c+u.z^q*v.V.eval k-Kc i*(u.denom u.z).eval k
 let B:=p.AIo.eval k*v.t.eval k*c+v.V.eval k-Kl i*(u.denom u.z).eval k
 have id0 (t:K):u.u3o x i t c↔A+t^q*B=0:=by
  unfold u3o
  rw[<-sub_eq_zero]
  apply iff_of_eq
  apply congrArg (·=(0:K))
  unfold A B
  change ((p.AE9+C (t^q)*p.AIo)*v.t).eval k*c+((C (u.z^q)+C (t^q))*v.V).eval k-_=_
  simp only[eval_add,eval_mul,eval_C]
  ring
 have m:=(id0 a).mp ha
 have n:=(id0 b).mp hb
 have bz:B=0:=(mul_eq_zero.mp (show (a^q-b^q)*B=0 by linear_combination m-n)).resolve_left
   (sub_ne_zero.mpr (Jqq hq ne))
 have e:=(id0 u.z).mpr (by linear_combination m+(u.z^q-a^q)*bz)
 have vz:v.u u.z u.z=0:=by
  unfold Reduced.u
  rw[CharTwo.add_self_eq_zero,zero_mul]
 unfold u3o at e
 rw[vz,eval_zero,add_zero,mul_comm (Kc i+u.z^q*Kl i)] at e
 rw[(x.d u.z u.hz.mem).Atw]
 exact mul_left_cancel₀ zn e
